"""Exact Python codec for ExprVector v1 (tree) and v2 (DAG), plus lean-decl-vector/1 and /2.

Matches `lean/ExprVector.lean`, `lean/ExprVectorV2.lean`, `lean/DeclVector.lean`,
and `lean/DeclVectorV2.lean` tag-for-tag, including strict Unicode scalar checks,
canonical decimal integers, acyclic bottom-up DAG verification (`childId < i`),
and exact preorder ReferenceEdge extraction.
"""

from __future__ import annotations

from dataclasses import dataclass
import json
from typing import Any


@dataclass(frozen=True)
class Name:
    kind: str  # "anonymous" | "str" | "num"
    parent: Name | None = None
    value: str | int | None = None

    def to_display(self) -> str:
        if self.kind == "anonymous":
            return "[anonymous]"
        parts: list[str] = []
        cur: Name | None = self
        while cur is not None and cur.kind != "anonymous":
            parts.append(str(cur.value))
            cur = cur.parent
        return ".".join(reversed(parts))

    def to_packet_json(self) -> list[list[str]]:
        segs: list[list[str]] = []
        cur: Name | None = self
        while cur is not None and cur.kind != "anonymous":
            if cur.kind == "str":
                segs.append(["str", str(cur.value)])
            elif cur.kind == "num":
                segs.append(["num", str(cur.value)])
            else:
                raise ValueError(f"Unknown Name kind: {cur.kind}")
            cur = cur.parent
        segs.reverse()
        return segs


ANONYMOUS = Name("anonymous")


@dataclass(frozen=True)
class Level:
    kind: str
    args: tuple[Any, ...] = ()

    def to_packet_json(self) -> list[Any]:
        if self.kind == "zero":
            return ["zero"]
        if self.kind == "succ":
            return ["succ", self.args[0].to_packet_json()]
        if self.kind in ("max", "imax"):
            return [self.kind, self.args[0].to_packet_json(), self.args[1].to_packet_json()]
        if self.kind in ("param", "mvar"):
            return [self.kind, self.args[0].to_packet_json()]
        raise ValueError(f"Unknown Level kind: {self.kind}")


@dataclass(frozen=True)
class SubstringRaw:
    string: str
    start_pos: int
    stop_pos: int


@dataclass(frozen=True)
class SourceInfo:
    kind: str
    args: tuple[Any, ...] = ()


@dataclass(frozen=True)
class Preresolved:
    kind: str
    name: Name
    fields: tuple[str, ...] = ()


@dataclass(frozen=True)
class Syntax:
    kind: str
    args: tuple[Any, ...] = ()


@dataclass(frozen=True)
class DataValue:
    kind: str
    value: Any


@dataclass(frozen=True)
class Literal:
    kind: str
    value: int | str


@dataclass(frozen=True)
class Expr:
    kind: str
    args: tuple[Any, ...] = ()


BINDER_TAGS = ("default", "implicit", "strictImplicit", "instImplicit")
BINDER_TO_TAG = {name: idx for idx, name in enumerate(BINDER_TAGS)}

DECL_KIND_TAGS = (
    "axiom",
    "definition",
    "theorem",
    "opaque",
    "quotient",
    "inductive",
    "constructor",
    "recursor",
)


class CodecError(ValueError):
    """Raised when an ExprVector v1/v2 stream or declaration packet is malformed."""


def parse_canonical_decimal_int(value: Any) -> int:
    if not isinstance(value, str):
        raise CodecError(f"Expected decimal integer string, got {type(value).__name__}")
    if not value:
        raise CodecError("Invalid integer: empty string")
    if value.startswith("-"):
        digits = value[1:]
        if not digits.isdigit():
            raise CodecError(f"Invalid integer: {value}")
    elif not value.isdigit():
        raise CodecError(f"Invalid integer: {value}")
    parsed = int(value, 10)
    if str(parsed) != value:
        raise CodecError(f"Noncanonical integer: {value}")
    return parsed


def name_of_packet_json(data: Any) -> Name:
    if not isinstance(data, list):
        raise CodecError("Name packet JSON must be a list")
    cur = ANONYMOUS
    for seg in data:
        if not isinstance(seg, list) or len(seg) != 2:
            raise CodecError("Invalid tagged name segment")
        tag, val = seg
        if tag == "str":
            if not isinstance(val, str):
                raise CodecError("Invalid tagged name segment")
            cur = Name("str", cur, val)
        elif tag == "num":
            num = parse_canonical_decimal_int(val)
            if num < 0:
                raise CodecError("Negative name segment")
            cur = Name("num", cur, num)
        else:
            raise CodecError("Invalid tagged name segment")
    return cur


class _StreamWriter:
    def __init__(self, initial: list[int] | None = None) -> None:
        self.out: list[int] = list(initial) if initial is not None else []

    def put_int(self, val: int) -> None:
        self.out.append(val)

    def put_nat(self, val: int) -> None:
        if val < 0:
            raise CodecError(f"Expected nonnegative integer, got {val}")
        self.out.append(val)

    def put_bool(self, val: bool) -> None:
        self.put_nat(1 if val else 0)

    def put_list(self, put_item: Any, items: list[Any] | tuple[Any, ...]) -> None:
        self.put_nat(len(items))
        for item in items:
            put_item(item)

    def put_string(self, val: str) -> None:
        self.put_nat(len(val))
        for ch in val:
            code = ord(ch)
            if not (code < 0xD800 or (0xDFFF < code < 0x110000)):
                raise CodecError(f"Invalid Unicode scalar {code}")
            self.put_nat(code)

    def put_name(self, name: Name) -> None:
        if name.kind == "anonymous":
            self.put_nat(0)
        elif name.kind == "str":
            self.put_nat(1)
            assert name.parent is not None
            self.put_name(name.parent)
            self.put_string(str(name.value))
        elif name.kind == "num":
            self.put_nat(2)
            assert name.parent is not None
            self.put_name(name.parent)
            self.put_nat(int(name.value))  # type: ignore[arg-type]
        else:
            raise CodecError(f"Unknown name kind: {name.kind}")

    def put_level(self, lvl: Level) -> None:
        if lvl.kind == "zero":
            self.put_nat(0)
        elif lvl.kind == "succ":
            self.put_nat(1)
            self.put_level(lvl.args[0])
        elif lvl.kind == "max":
            self.put_nat(2)
            self.put_level(lvl.args[0])
            self.put_level(lvl.args[1])
        elif lvl.kind == "imax":
            self.put_nat(3)
            self.put_level(lvl.args[0])
            self.put_level(lvl.args[1])
        elif lvl.kind == "param":
            self.put_nat(4)
            self.put_name(lvl.args[0])
        elif lvl.kind == "mvar":
            self.put_nat(5)
            self.put_name(lvl.args[0])
        else:
            raise CodecError(f"Unknown level kind: {lvl.kind}")

    def put_binder(self, binder: str) -> None:
        if binder not in BINDER_TO_TAG:
            raise CodecError(f"Unknown binder: {binder}")
        self.put_nat(BINDER_TO_TAG[binder])

    def put_literal(self, lit: Literal) -> None:
        if lit.kind == "natVal":
            self.put_nat(0)
            self.put_nat(int(lit.value))
        elif lit.kind == "strVal":
            self.put_nat(1)
            self.put_string(str(lit.value))
        else:
            raise CodecError(f"Unknown literal kind: {lit.kind}")

    def put_substring(self, sub: SubstringRaw) -> None:
        self.put_string(sub.string)
        self.put_nat(sub.start_pos)
        self.put_nat(sub.stop_pos)

    def put_source_info(self, info: SourceInfo) -> None:
        if info.kind == "none":
            self.put_nat(0)
        elif info.kind == "original":
            self.put_nat(1)
            self.put_substring(info.args[0])
            self.put_nat(info.args[1])
            self.put_substring(info.args[2])
            self.put_nat(info.args[3])
        elif info.kind == "synthetic":
            self.put_nat(2)
            self.put_nat(info.args[0])
            self.put_nat(info.args[1])
            self.put_bool(info.args[2])
        else:
            raise CodecError(f"Unknown source info kind: {info.kind}")

    def put_preresolved(self, pr: Preresolved) -> None:
        if pr.kind == "namespace":
            self.put_nat(0)
            self.put_name(pr.name)
        elif pr.kind == "decl":
            self.put_nat(1)
            self.put_name(pr.name)
            self.put_list(self.put_string, pr.fields)
        else:
            raise CodecError(f"Unknown preresolved kind: {pr.kind}")

    def put_syntax(self, syn: Syntax) -> None:
        if syn.kind == "missing":
            self.put_nat(0)
        elif syn.kind == "node":
            self.put_nat(1)
            self.put_source_info(syn.args[0])
            self.put_name(syn.args[1])
            self.put_list(self.put_syntax, syn.args[2])
        elif syn.kind == "atom":
            self.put_nat(2)
            self.put_source_info(syn.args[0])
            self.put_string(syn.args[1])
        elif syn.kind == "ident":
            self.put_nat(3)
            self.put_source_info(syn.args[0])
            self.put_substring(syn.args[1])
            self.put_name(syn.args[2])
            self.put_list(self.put_preresolved, syn.args[3])
        else:
            raise CodecError(f"Unknown syntax kind: {syn.kind}")

    def put_data_value(self, dv: DataValue) -> None:
        if dv.kind == "ofString":
            self.put_nat(0)
            self.put_string(dv.value)
        elif dv.kind == "ofBool":
            self.put_nat(1)
            self.put_bool(dv.value)
        elif dv.kind == "ofName":
            self.put_nat(2)
            self.put_name(dv.value)
        elif dv.kind == "ofNat":
            self.put_nat(3)
            self.put_nat(dv.value)
        elif dv.kind == "ofInt":
            self.put_nat(4)
            self.put_int(dv.value)
        elif dv.kind == "ofSyntax":
            self.put_nat(5)
            self.put_syntax(dv.value)
        else:
            raise CodecError(f"Unknown metadata value kind: {dv.kind}")

    def put_metadata(self, entries: tuple[tuple[Name, DataValue], ...]) -> None:
        def _entry(kv: tuple[Name, DataValue]) -> None:
            self.put_name(kv[0])
            self.put_data_value(kv[1])

        self.put_list(_entry, entries)

    def put_expr_v1(self, expr: Expr) -> None:
        k = expr.kind
        a = expr.args
        if k == "bvar":
            self.put_nat(0)
            self.put_nat(a[0])
        elif k == "fvar":
            self.put_nat(1)
            self.put_name(a[0])
        elif k == "mvar":
            self.put_nat(2)
            self.put_name(a[0])
        elif k == "sort":
            self.put_nat(3)
            self.put_level(a[0])
        elif k == "const":
            self.put_nat(4)
            self.put_name(a[0])
            self.put_list(self.put_level, a[1])
        elif k == "app":
            self.put_nat(5)
            self.put_expr_v1(a[0])
            self.put_expr_v1(a[1])
        elif k == "lam":
            self.put_nat(6)
            self.put_name(a[0])
            self.put_expr_v1(a[1])
            self.put_expr_v1(a[2])
            self.put_binder(a[3])
        elif k == "forallE":
            self.put_nat(7)
            self.put_name(a[0])
            self.put_expr_v1(a[1])
            self.put_expr_v1(a[2])
            self.put_binder(a[3])
        elif k == "letE":
            self.put_nat(8)
            self.put_name(a[0])
            self.put_expr_v1(a[1])
            self.put_expr_v1(a[2])
            self.put_expr_v1(a[3])
            self.put_bool(a[4])
        elif k == "lit":
            self.put_nat(9)
            self.put_literal(a[0])
        elif k == "mdata":
            self.put_nat(10)
            self.put_metadata(a[0])
            self.put_expr_v1(a[1])
        elif k == "proj":
            self.put_nat(11)
            self.put_name(a[0])
            self.put_nat(a[1])
            self.put_expr_v1(a[2])
        else:
            raise CodecError(f"Unknown expr kind: {k}")


class _StreamReader:
    def __init__(self, entries: list[int], pos: int = 0) -> None:
        self.entries = entries
        self.pos = pos

    def get_int(self) -> int:
        if self.pos >= len(self.entries):
            raise CodecError("Unexpected end of expression vector")
        val = self.entries[self.pos]
        if isinstance(val, bool) or not isinstance(val, int):
            raise CodecError(f"Invalid coordinate type: {type(val).__name__}")
        self.pos += 1
        return val

    def get_nat(self) -> int:
        val = self.get_int()
        if val < 0:
            raise CodecError("Expected a nonnegative entry")
        return val

    def get_bool(self) -> bool:
        tag = self.get_nat()
        if tag == 0:
            return False
        if tag == 1:
            return True
        raise CodecError(f"Unknown Boolean tag {tag}")

    def get_list(self, get_item: Any) -> list[Any]:
        count = self.get_nat()
        return [get_item() for _ in range(count)]

    def get_char(self) -> str:
        val = self.get_nat()
        if val < 0xD800 or (0xDFFF < val < 0x110000):
            return chr(val)
        raise CodecError(f"Invalid Unicode scalar {val}")

    def get_string(self) -> str:
        return "".join(self.get_list(self.get_char))

    def get_name(self) -> Name:
        tag = self.get_nat()
        if tag == 0:
            return ANONYMOUS
        if tag == 1:
            return Name("str", self.get_name(), self.get_string())
        if tag == 2:
            return Name("num", self.get_name(), self.get_nat())
        raise CodecError(f"Unknown name tag {tag}")

    def get_level(self) -> Level:
        tag = self.get_nat()
        if tag == 0:
            return Level("zero")
        if tag == 1:
            return Level("succ", (self.get_level(),))
        if tag == 2:
            return Level("max", (self.get_level(), self.get_level()))
        if tag == 3:
            return Level("imax", (self.get_level(), self.get_level()))
        if tag == 4:
            return Level("param", (self.get_name(),))
        if tag == 5:
            return Level("mvar", (self.get_name(),))
        raise CodecError(f"Unknown level tag {tag}")

    def get_binder(self) -> str:
        tag = self.get_nat()
        if 0 <= tag < len(BINDER_TAGS):
            return BINDER_TAGS[tag]
        raise CodecError(f"Unknown binder tag {tag}")

    def get_literal(self) -> Literal:
        tag = self.get_nat()
        if tag == 0:
            return Literal("natVal", self.get_nat())
        if tag == 1:
            return Literal("strVal", self.get_string())
        raise CodecError(f"Unknown literal tag {tag}")

    def get_substring(self) -> SubstringRaw:
        return SubstringRaw(self.get_string(), self.get_nat(), self.get_nat())

    def get_source_info(self) -> SourceInfo:
        tag = self.get_nat()
        if tag == 0:
            return SourceInfo("none")
        if tag == 1:
            return SourceInfo(
                "original",
                (self.get_substring(), self.get_nat(), self.get_substring(), self.get_nat()),
            )
        if tag == 2:
            return SourceInfo("synthetic", (self.get_nat(), self.get_nat(), self.get_bool()))
        raise CodecError(f"Unknown source information tag {tag}")

    def get_preresolved(self) -> Preresolved:
        tag = self.get_nat()
        if tag == 0:
            return Preresolved("namespace", self.get_name())
        if tag == 1:
            return Preresolved("decl", self.get_name(), tuple(self.get_list(self.get_string)))
        raise CodecError(f"Unknown preresolution tag {tag}")

    def get_syntax(self) -> Syntax:
        tag = self.get_nat()
        if tag == 0:
            return Syntax("missing")
        if tag == 1:
            info = self.get_source_info()
            kind = self.get_name()
            args = tuple(self.get_list(self.get_syntax))
            return Syntax("node", (info, kind, args))
        if tag == 2:
            return Syntax("atom", (self.get_source_info(), self.get_string()))
        if tag == 3:
            return Syntax(
                "ident",
                (
                    self.get_source_info(),
                    self.get_substring(),
                    self.get_name(),
                    tuple(self.get_list(self.get_preresolved)),
                ),
            )
        raise CodecError(f"Unknown syntax tag {tag}")

    def get_data_value(self) -> DataValue:
        tag = self.get_nat()
        if tag == 0:
            return DataValue("ofString", self.get_string())
        if tag == 1:
            return DataValue("ofBool", self.get_bool())
        if tag == 2:
            return DataValue("ofName", self.get_name())
        if tag == 3:
            return DataValue("ofNat", self.get_nat())
        if tag == 4:
            return DataValue("ofInt", self.get_int())
        if tag == 5:
            return DataValue("ofSyntax", self.get_syntax())
        raise CodecError(f"Unknown metadata value tag {tag}")

    def get_metadata(self) -> tuple[tuple[Name, DataValue], ...]:
        return tuple(self.get_list(lambda: (self.get_name(), self.get_data_value())))

    def get_expr_v1(self) -> Expr:
        tag = self.get_nat()
        if tag == 0:
            return Expr("bvar", (self.get_nat(),))
        if tag == 1:
            return Expr("fvar", (self.get_name(),))
        if tag == 2:
            return Expr("mvar", (self.get_name(),))
        if tag == 3:
            return Expr("sort", (self.get_level(),))
        if tag == 4:
            return Expr("const", (self.get_name(), tuple(self.get_list(self.get_level))))
        if tag == 5:
            return Expr("app", (self.get_expr_v1(), self.get_expr_v1()))
        if tag == 6:
            return Expr("lam", (self.get_name(), self.get_expr_v1(), self.get_expr_v1(), self.get_binder()))
        if tag == 7:
            return Expr("forallE", (self.get_name(), self.get_expr_v1(), self.get_expr_v1(), self.get_binder()))
        if tag == 8:
            return Expr(
                "letE",
                (
                    self.get_name(),
                    self.get_expr_v1(),
                    self.get_expr_v1(),
                    self.get_expr_v1(),
                    self.get_bool(),
                ),
            )
        if tag == 9:
            return Expr("lit", (self.get_literal(),))
        if tag == 10:
            return Expr("mdata", (self.get_metadata(), self.get_expr_v1()))
        if tag == 11:
            return Expr("proj", (self.get_name(), self.get_nat(), self.get_expr_v1()))
        raise CodecError(f"Unknown expression tag {tag}")

    def get_node_ref(self, table: list[Expr]) -> Expr:
        idx = self.get_nat()
        if idx >= len(table):
            raise CodecError(f"DAG child index {idx} out of bounds for table size {len(table)}")
        return table[idx]

    def get_expr_v2_node(self, table: list[Expr]) -> Expr:
        tag = self.get_nat()
        if tag == 0:
            return Expr("bvar", (self.get_nat(),))
        if tag == 1:
            return Expr("fvar", (self.get_name(),))
        if tag == 2:
            return Expr("mvar", (self.get_name(),))
        if tag == 3:
            return Expr("sort", (self.get_level(),))
        if tag == 4:
            return Expr("const", (self.get_name(), tuple(self.get_list(self.get_level))))
        if tag == 5:
            return Expr("app", (self.get_node_ref(table), self.get_node_ref(table)))
        if tag == 6:
            return Expr(
                "lam",
                (self.get_name(), self.get_node_ref(table), self.get_node_ref(table), self.get_binder()),
            )
        if tag == 7:
            return Expr(
                "forallE",
                (self.get_name(), self.get_node_ref(table), self.get_node_ref(table), self.get_binder()),
            )
        if tag == 8:
            return Expr(
                "letE",
                (
                    self.get_name(),
                    self.get_node_ref(table),
                    self.get_node_ref(table),
                    self.get_node_ref(table),
                    self.get_bool(),
                ),
            )
        if tag == 9:
            return Expr("lit", (self.get_literal(),))
        if tag == 10:
            return Expr("mdata", (self.get_metadata(), self.get_node_ref(table)))
        if tag == 11:
            return Expr("proj", (self.get_name(), self.get_nat(), self.get_node_ref(table)))
        raise CodecError(f"Unknown expression tag {tag}")


def encode_expr_v1(expr: Expr) -> list[int]:
    writer = _StreamWriter([1])
    writer.put_expr_v1(expr)
    return writer.out


def encode_expr(expr: Expr) -> list[int]:
    """Alias for v1 encoding kept for backwards compatibility."""
    return encode_expr_v1(expr)


def encode_expr_v2(expr: Expr) -> list[int]:
    """Encode an Expr into a topological DAG vector (`version = 2`)."""
    memo: dict[Expr, int] = {}
    writer = _StreamWriter([])
    next_id = 0

    def intern(node: Expr) -> int:
        nonlocal next_id
        existing = memo.get(node)
        if existing is not None:
            return existing
        k = node.kind
        a = node.args
        if k == "bvar":
            nid = next_id
            next_id += 1
            writer.put_nat(0)
            writer.put_nat(a[0])
        elif k == "fvar":
            nid = next_id
            next_id += 1
            writer.put_nat(1)
            writer.put_name(a[0])
        elif k == "mvar":
            nid = next_id
            next_id += 1
            writer.put_nat(2)
            writer.put_name(a[0])
        elif k == "sort":
            nid = next_id
            next_id += 1
            writer.put_nat(3)
            writer.put_level(a[0])
        elif k == "const":
            nid = next_id
            next_id += 1
            writer.put_nat(4)
            writer.put_name(a[0])
            writer.put_list(writer.put_level, a[1])
        elif k == "app":
            fn_id = intern(a[0])
            arg_id = intern(a[1])
            nid = next_id
            next_id += 1
            writer.put_nat(5)
            writer.put_nat(fn_id)
            writer.put_nat(arg_id)
        elif k in ("lam", "forallE"):
            t_id = intern(a[1])
            b_id = intern(a[2])
            nid = next_id
            next_id += 1
            writer.put_nat(6 if k == "lam" else 7)
            writer.put_name(a[0])
            writer.put_nat(t_id)
            writer.put_nat(b_id)
            writer.put_binder(a[3])
        elif k == "letE":
            t_id = intern(a[1])
            v_id = intern(a[2])
            b_id = intern(a[3])
            nid = next_id
            next_id += 1
            writer.put_nat(8)
            writer.put_name(a[0])
            writer.put_nat(t_id)
            writer.put_nat(v_id)
            writer.put_nat(b_id)
            writer.put_bool(a[4])
        elif k == "lit":
            nid = next_id
            next_id += 1
            writer.put_nat(9)
            writer.put_literal(a[0])
        elif k == "mdata":
            b_id = intern(a[1])
            nid = next_id
            next_id += 1
            writer.put_nat(10)
            writer.put_metadata(a[0])
            writer.put_nat(b_id)
        elif k == "proj":
            b_id = intern(a[2])
            nid = next_id
            next_id += 1
            writer.put_nat(11)
            writer.put_name(a[0])
            writer.put_nat(a[1])
            writer.put_nat(b_id)
        else:
            raise CodecError(f"Unknown expr kind: {k}")
        memo[node] = nid
        return nid

    root_id = intern(expr)
    return [2, next_id] + writer.out + [root_id]


def decode_expr_v1(vector: list[int]) -> Expr:
    if not vector or vector[0] != 1 or isinstance(vector[0], bool):
        raise CodecError("Expected expression vector schema version 1")
    reader = _StreamReader(vector, pos=1)
    expr = reader.get_expr_v1()
    if reader.pos != len(reader.entries):
        raise CodecError("Trailing expression vector entries")
    return expr


def decode_expr_v2(vector: list[int]) -> Expr:
    """Iterative bottom-up DAG decoder for ExprVector schema version 2."""
    if not vector or vector[0] != 2 or isinstance(vector[0], bool):
        raise CodecError("Expected expression vector schema version 2")
    reader = _StreamReader(vector, pos=1)
    node_count = reader.get_nat()
    if node_count == 0:
        raise CodecError("Expression vector v2 must contain at least 1 node")
    table: list[Expr] = []
    for _ in range(node_count):
        table.append(reader.get_expr_v2_node(table))
    root = reader.get_node_ref(table)
    if reader.pos != len(reader.entries):
        raise CodecError("Trailing expression vector v2 entries")
    return root


def decode_expr(vector: list[int]) -> Expr:
    if not vector or isinstance(vector[0], bool) or not isinstance(vector[0], int):
        raise CodecError("Expected expression vector schema version 1 or 2")
    if vector[0] == 1:
        return decode_expr_v1(vector)
    if vector[0] == 2:
        return decode_expr_v2(vector)
    raise CodecError(f"Unsupported expression vector schema version {vector[0]}")


def convert_v1_to_v2(vector_v1: list[int]) -> list[int]:
    return encode_expr_v2(decode_expr_v1(vector_v1))


def convert_v2_to_v1(vector_v2: list[int]) -> list[int]:
    return encode_expr_v1(decode_expr_v2(vector_v2))


@dataclass(frozen=True)
class DeclPacket:
    format: str
    name: Name
    universe_parameters: list[Name]
    kind: str
    type_vec: list[int]
    value_vec: list[int] | None


@dataclass(frozen=True)
class DecodedDecl:
    format: str
    name: Name
    universe_parameters: list[Name]
    kind: str
    type_expr: Expr
    value_expr: Expr | None


def load_packet(raw: dict[str, Any]) -> DeclPacket:
    if not isinstance(raw, dict):
        raise CodecError("Packet JSON must be an object")
    fmt = raw.get("format")
    if fmt not in ("lean-decl-vector/1", "lean-decl-vector/2"):
        raise CodecError(f"Unsupported declaration vector format: {fmt}")
    expected_expr_ver = 1 if fmt == "lean-decl-vector/1" else 2
    name = name_of_packet_json(raw.get("name"))
    raw_params = raw.get("universeParameters")
    if not isinstance(raw_params, list):
        raise CodecError("universeParameters must be a list")
    universe_parameters = [name_of_packet_json(p) for p in raw_params]
    kind = raw.get("kind")
    if kind not in DECL_KIND_TAGS:
        raise CodecError(f"Unknown declaration kind: {kind}")
    raw_type = raw.get("type")
    if not isinstance(raw_type, list):
        raise CodecError("type vector must be a list")
    type_vec = [parse_canonical_decimal_int(c) for c in raw_type]
    if not type_vec or type_vec[0] != expected_expr_ver:
        raise CodecError(f"{fmt} requires ExprVector version {expected_expr_ver} in type")
    decode_expr(type_vec)

    raw_value = raw.get("value")
    if raw_value is None:
        value_vec = None
    else:
        if not isinstance(raw_value, list):
            raise CodecError("value vector must be null or a list")
        value_vec = [parse_canonical_decimal_int(c) for c in raw_value]
        if not value_vec or value_vec[0] != expected_expr_ver:
            raise CodecError(f"{fmt} requires ExprVector version {expected_expr_ver} in value")
        decode_expr(value_vec)

    return DeclPacket(
        format=fmt,
        name=name,
        universe_parameters=universe_parameters,
        kind=kind,
        type_vec=type_vec,
        value_vec=value_vec,
    )


def decode_packet(packet: DeclPacket) -> DecodedDecl:
    type_expr = decode_expr(packet.type_vec)
    value_expr = decode_expr(packet.value_vec) if packet.value_vec is not None else None
    return DecodedDecl(
        format=packet.format,
        name=packet.name,
        universe_parameters=packet.universe_parameters,
        kind=packet.kind,
        type_expr=type_expr,
        value_expr=value_expr,
    )


def dump_packet(packet: DeclPacket) -> dict[str, Any]:
    return {
        "format": packet.format,
        "name": packet.name.to_packet_json(),
        "universeParameters": [p.to_packet_json() for p in packet.universe_parameters],
        "kind": packet.kind,
        "type": [str(c) for c in packet.type_vec],
        "value": None if packet.value_vec is None else [str(c) for c in packet.value_vec],
    }


def _collect_edges(source: Name, role: str, expr: Expr, out: list[dict[str, Any]]) -> None:
    k = expr.kind
    a = expr.args
    if k == "const":
        target, levels = a
        out.append(
            {
                "source": source.to_packet_json(),
                "target": target.to_packet_json(),
                "role": role,
                "form": ["constant", [lvl.to_packet_json() for lvl in levels]],
            }
        )
    elif k == "app":
        _collect_edges(source, role, a[0], out)
        _collect_edges(source, role, a[1], out)
    elif k in ("lam", "forallE"):
        _collect_edges(source, role, a[1], out)
        _collect_edges(source, role, a[2], out)
    elif k == "letE":
        _collect_edges(source, role, a[1], out)
        _collect_edges(source, role, a[2], out)
        _collect_edges(source, role, a[3], out)
    elif k == "mdata":
        _collect_edges(source, role, a[1], out)
    elif k == "proj":
        owner, field, body = a
        out.append(
            {
                "source": source.to_packet_json(),
                "target": owner.to_packet_json(),
                "role": role,
                "form": ["projection", str(field)],
            }
        )
        _collect_edges(source, role, body, out)


def extract_references(decoded: DecodedDecl) -> list[dict[str, Any]]:
    edges: list[dict[str, Any]] = []
    _collect_edges(decoded.name, "type", decoded.type_expr, edges)
    if decoded.value_expr is not None:
        _collect_edges(decoded.name, "value", decoded.value_expr, edges)
    return edges


def load_packets_from_path(path: str) -> list[DeclPacket]:
    with open(path, "r", encoding="utf-8") as f:
        text = f.read()
    stripped = text.strip()
    if not stripped:
        raise CodecError(f"Empty input file: {path}")
    if stripped.startswith("{"):
        try:
            obj = json.loads(stripped)
            return [load_packet(obj)]
        except json.JSONDecodeError:
            pass
    if stripped.startswith("["):
        arr = json.loads(stripped)
        if not isinstance(arr, list):
            raise CodecError("Expected JSON array of declaration packets")
        return [load_packet(item) for item in arr]
    packets: list[DeclPacket] = []
    for idx, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError as exc:
            raise CodecError(f"Invalid JSON on line {idx}: {exc}") from exc
        packets.append(load_packet(obj))
    if not packets:
        raise CodecError(f"No declaration packets found in {path}")
    return packets

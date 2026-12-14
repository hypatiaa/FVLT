"""Lossless byte framing around the existing Lean declaration DAG packets."""

import argparse
import io
import json
from pathlib import Path
import zlib


FORMAT = "lean-decl-vector/2"
HEADER = b"LDAG\x01"
TOKEN_HEADER = b"TOKS\x01"
DAG_BYTE_ALPHABET = "".join(map(chr, range(0xE000, 0xE100)))


def put_nat(out, value):
    while value >= 128:
        out.append((value & 127) | 128)
        value >>= 7
    out.append(value)


def get_nat(stream):
    value = 0
    shift = 0
    while byte := stream.read(1):
        part = byte[0]
        value |= (part & 127) << shift
        if part < 128:
            return value
        shift += 7
    raise ValueError("truncated integer")


def pack_ids(ids, width):
    output = bytearray(TOKEN_HEADER)
    put_nat(output, width)
    put_nat(output, len(ids))
    buffer = 0
    pending = 0
    for token_id in ids:
        if not 0 <= token_id < (1 << width):
            raise ValueError("token ID out of range")
        buffer |= token_id << pending
        pending += width
        while pending >= 8:
            output.append(buffer & 255)
            buffer >>= 8
            pending -= 8
    if pending:
        output.append(buffer)
    return bytes(output)


def unpack_ids(payload):
    stream = io.BytesIO(payload)
    if stream.read(len(TOKEN_HEADER)) != TOKEN_HEADER:
        raise ValueError("invalid token archive")
    width, length = get_nat(stream), get_nat(stream)
    if width < 1:
        raise ValueError("invalid token bit width")
    buffer = 0
    pending = 0
    ids = []
    for _ in range(length):
        while pending < width:
            byte = stream.read(1)
            if not byte:
                raise ValueError("truncated token IDs")
            buffer |= byte[0] << pending
            pending += 8
        ids.append(buffer & ((1 << width) - 1))
        buffer >>= width
        pending -= width
    if buffer or stream.read(1):
        raise ValueError("trailing token bytes")
    return ids


def dag_bytes_to_text(payload):
    return "".join(DAG_BYTE_ALPHABET[byte] for byte in payload)


def decompress_dag_tokens(compressed, vocabulary):
    id_to_token = {token_id: token for token, token_id in vocabulary.items()}
    token_ids = unpack_ids(zlib.decompress(compressed))
    return bytes(ord(char) - 0xE000 for token_id in token_ids for char in id_to_token[token_id])


def put_vector(out, vector):
    put_nat(out, 0 if vector is None else len(vector) + 1)
    if vector is not None:
        for coordinate in vector:
            value = int(coordinate)
            put_nat(out, 2 * value if value >= 0 else -2 * value - 1)


def get_vector(stream):
    size = get_nat(stream)
    if not size:
        return None
    values = []
    for _ in range(size - 1):
        value = get_nat(stream)
        values.append(str(value // 2 if value % 2 == 0 else -1 - value // 2))
    return values


def encode(records):
    out = bytearray(HEADER)
    put_nat(out, len(records))
    for record in records:
        if record["format"] != FORMAT:
            raise ValueError("unexpected declaration packet version")
        meta = {field: record[field] for field in ("name", "universeParameters", "kind")}
        meta = json.dumps(meta, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        put_nat(out, len(meta))
        out.extend(meta)
        put_vector(out, record["type"])
        put_vector(out, record["value"])
    return bytes(out)


def decode(payload):
    stream = io.BytesIO(payload)
    if stream.read(len(HEADER)) != HEADER:
        raise ValueError("unexpected DAG byte-stream version")
    records = []
    for _ in range(get_nat(stream)):
        length = get_nat(stream)
        raw = stream.read(length)
        if len(raw) != length:
            raise ValueError("truncated declaration metadata")
        records.append({"format": FORMAT, **json.loads(raw),
                        "type": get_vector(stream), "value": get_vector(stream)})
    if stream.read(1):
        raise ValueError("trailing declaration bytes")
    return records


def read_jsonl(path):
    return [json.loads(line) for line in path.read_bytes().splitlines() if line.strip()]


def write_jsonl(path, records):
    lines = (json.dumps(record, ensure_ascii=False, separators=(",", ":")) for record in records)
    path.write_bytes(("\n".join(lines) + "\n").encode("utf-8"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--tokenizer", type=Path)
    args = parser.parse_args()
    archive = args.source.read_bytes()
    if args.tokenizer:
        model = json.loads(args.tokenizer.read_text(encoding="utf-8"))
        payload = decompress_dag_tokens(archive, model["model"]["vocab"])
    else:
        payload = zlib.decompress(archive)
    write_jsonl(args.destination, decode(payload))


if __name__ == "__main__":
    main()

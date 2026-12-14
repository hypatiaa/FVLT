"""MCP entry point for finite factor-base relations and signed fibres."""
from index_calculus import atom_readout, fail, mertens_readout, rational, signed_groups
from index_projections import phase_readout, viewer_samples

EXACT = {"type":["integer","string"]}
PAIR = {"type":"array","minItems":2,"maxItems":2,"items":EXACT}
PROPERTIES = {
    "mode":{"type":"string","enum":["atom","dual","lift","mertens","fibres"],"default":"atom"},
    "N":{"type":"integer","minimum":1,"maximum":10**12,"description":"Divisor atom. Defaults to 720."},
    "factors":{"type":"array","maxItems":64,"items":{"type":"array","minItems":2,"maxItems":2,
               "items":EXACT},"description":"Already factored atom; ordered [prime,integer cap] seats. Use instead of N."},
    "prime_certificates":{"type":"object","maxProperties":512,"description":"For primes above 2^32-1 supply a Lucas certificate keyed by decimal prime, with witness and complete factorization of prime minus one."},
    "p":{"type":"integer","minimum":2,"maximum":4093,"description":"Prime modulus; default 29."},
    "generator":{"type":"integer","minimum":1,"maximum":4092,"description":"Primitive root; default least generator."},
    "relation_steps":{"type":"integer","minimum":0,"maximum":4092,"description":"Collect from g^0 onward. Default full wheel."},
    "start":{**EXACT,"description":"Zero-based mixed-radix start, first prime varies fastest."},
    "limit":{"type":"integer","minimum":1,"maximum":512,"description":"Divisors per page; default 128."},
    "phase_steps":{"type":"array","maxItems":64,"items":PAIR,"description":"Two turns per prime step, in seat order."},
    "phase_origin":{**PAIR,"description":"Constant pair of initial turns for the atom lift."},
    "height":{**EXACT,"description":"Hopf height |z1|^2-|z2|^2 for the atom lift; default 0."},
    "compare":{"type":"array","minItems":2,"maxItems":2,"items":{"type":"array","maxItems":64,
               "items":{"type":"integer","minimum":0}},"description":"Two addresses in the full atom, including addresses outside this page."},
    "X":{"type":"integer","minimum":0,"maximum":10**12,"description":"Inclusive Mertens cutoff (up to 10^6) or divisor cutoff in dual mode."},
    "n1":{"type":"integer","minimum":1,"maximum":1000000,"description":"First dual shell; default 720."},
    "n2":{"type":"integer","minimum":1,"maximum":1000000,"description":"Second coprime dual shell; default 1001."},
    **{name:{"type":"array","maxItems":1024,"items":{"type":"array","minItems":3,"maxItems":3,"items":EXACT},
             "description":"Sparse normalized Fourier rows [bin,real,imaginary] for DualFockCRT."}
       for name in ("modes1","modes2")},
    "harmonic":{"type":"boolean","description":"Also sum mu(n) H_floor(X/n) in exact rationals for X <= 2048."},
    "spinors":{"type":"array","minItems":1,"maxItems":512,"items":{"type":"object"},
               "description":"Exact rational Cartesian input {label,z1:[re,im],z2:[re,im],weight?}. Normalized to S3."},
    "samples":{"type":"array","minItems":1,"maxItems":512,"items":{"type":"object"},
               "description":"Lift: {label,u,v,height?,weight?}, rational phases in turns. Fibres: {label,key,weight}."},
    "lift_export":{"type":"object","description":"Viewer lift JSON with rho and exact carrier/offset in pi units."},
}
MODES = {"atom":{"N","factors","prime_certificates","p","generator","relation_steps","start","limit","phase_steps","phase_origin","height","compare"},
         "dual":{"n1","n2","p","generator","modes1","modes2","X"},
         "lift":{"samples","lift_export","spinors"}, "mertens":{"X","p","generator","harmonic"}, "fibres":{"samples"}}


def index_calculus(mode="atom", **kw):
    if mode not in MODES or set(kw)-MODES[mode]:
        fail(f"Unexpected arguments for mode {mode}")
    report={"standing":"Exact finite calculation on the specified input", "mode":mode}
    if mode=="atom":
        readout=atom_readout(kw.get("N"),kw.get("factors"),kw.get("p",29),kw.get("generator"),
                             kw.get("relation_steps"),kw.get("start",0),kw.get("limit",128),kw.get("prime_certificates",{}))
        report.update(readout)
        if "compare" in kw:
            addresses=kw["compare"]
            factors=report["prime_powers"]
            if not isinstance(addresses,list) or len(addresses)!=2:
                fail("compare requires two addresses")
            for addr in addresses:
                if (not isinstance(addr,list) or len(addr)!=len(factors) or
                    any(type(e) is not int or not 0<=e<=cap for e,(_,cap) in zip(addr,factors))):
                    fail("Comparison address outside atom")
            from math import prod
            p=report["p"]
            residues=[prod(pow(q,e,p) for e,(q,_) in zip(addr,factors))%p for addr in addresses]
            delta=[b-a for a,b in zip(*addresses)]
            steps=report["calibration"].get("seat_steps")
            advance=None
            if all(residues) and steps is not None:
                advance=sum(e*steps[q] for e,(q,_) in zip(delta,factors) if e)
            report["comparison"]=dict(addresses=addresses,residues=residues,delta=delta,
                                      same_residue=residues[0]==residues[1],signed_wheel_advance=advance)
        if "phase_steps" in kw:
            steps=kw["phase_steps"]
            if not isinstance(steps,list) or len(steps)!=len(report["prime_powers"]):
                fail("Supply one phase-step pair per prime seat")
            origin=kw.get("phase_origin",[0,0])
            for pair in [*steps,origin]:
                if not isinstance(pair,list) or len(pair)!=2:
                    fail("Phase steps and origin require ordered pairs")
            slopes=[tuple(map(rational,s)) for s in steps]
            u0,v0=map(rational,origin)
            samples=[]
            for pt in report["points"]:
                exps=pt["address"]
                u=(u0+sum(e*s[0] for e,s in zip(exps,slopes)))%1
                v=(v0+sum(e*s[1] for e,s in zip(exps,slopes)))%1
                samples.append(dict(label=pt["index"],u=u,v=v,weight=pt["mobius"],
                                    height=kw.get("height",0)))
            report["projections"]=phase_readout(samples)
        elif "phase_origin" in kw or "height" in kw:
            fail("Atom phase origin and height require phase_steps")
    elif mode=="dual":
        from index_dual import dual_readout
        report.update(dual_readout(kw.get("n1",720),kw.get("n2",1001),kw.get("p",29),
                                   kw.get("generator"),kw.get("modes1"),kw.get("modes2"),kw.get("X")))
    elif mode=="lift":
        if len(kw)!=1:
            fail("Supply one of samples, spinors or lift_export")
        if "spinors" in kw:
            from index_projections import spinor_readout
            report["projections"]=spinor_readout(kw["spinors"])
        elif "lift_export" in kw:
            samples,leaf=viewer_samples(kw["lift_export"])
            report["projections"]=phase_readout(samples,common_leaf=leaf)
        else:
            report["projections"]=phase_readout(kw["samples"])
    elif mode=="mertens":
        if "X" not in kw:
            fail("Mertens mode needs an inclusive cutoff X")
        report.update(mertens_readout(kw["X"],kw.get("p",29),kw.get("generator"),kw.get("harmonic",False)))
    else:
        rows=kw.get("samples")
        if not isinstance(rows,list) or not 1<=len(rows)<=512:
            fail("Supply 1 through 512 labelled observations")
        for row in rows:
            if not isinstance(row,dict) or set(row)!={"label","key","weight"}:
                fail("Each observation requires label,key,weight")
            if any(not isinstance(row[k],str) or not 1<=len(row[k])<=128 for k in ("label","key")):
                fail("Labels and caller-supplied fibre keys must be nonempty strings of up to 128 characters")
            if type(row["weight"]) is not int or abs(row["weight"])>10**12:
                fail("Expected a signed integer weight of magnitude at most 10^12")
        labels=[r["label"] for r in rows]
        if len(set(labels))!=len(labels):
            fail("Source labels must be unique")
        report["projection"]=signed_groups((r["key"] for r in rows),(r["weight"] for r in rows),labels)
    return report

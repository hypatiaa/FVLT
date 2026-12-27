"""Local candidate registration."""
from signed_energy import energy


def install(wire,register):
    def add(name,func,modes,**schema):
        def invoke(operation=modes[0],**args):
            try:
                return func(operation,**args)
            except Exception:
                raise wire.engine.ToolError('INVALID_ARGUMENT','Check exact inputs, operation and documented limits.') from None
        invoke.__doc__=func.__doc__
        register(name,invoke,modes,**schema)
    def array(items,n):
        return dict(type='array',items=items,maxItems=n)
    obj=dict(type='object')
    num=dict(type='integer')
    rat=dict(type=['integer','string'])
    add('MultiscaleSignedEnergy',energy,['series','band','windcap'],
        values=array(rat,4096),start=num,labels=array(obj,512),detail=dict(type='boolean'),
        intervals=array(dict(type='array',items=num,minItems=3,maxItems=3,description='[lo,hi,weight] half open'),128),x=num,row=num,Y=num,policy=dict(type='string',enum=['mobius','positive','ones','alternating','zero']))

    from arithmetic_interactions import spectrum
    from proof_budget import budget
    string=dict(type='string')
    add('ArithmeticInteractionSpectrum',spectrum,['matrix','vernier'],conductors=array(num,12),detail=dict(type='object',description='Complete blocks detail page from VernierCrossSpectrum'),records=array(dict(type='object',description='value, weight (default 1), packet (default all), labels or members'),512),groupBy=array(string,4),memberships=dict(type='boolean'),normalization=dict(type='string'))
    add('ProofBudget',budget,['audit','scalar'],nodes=array(dict(type='object',description='id, op (input/transfer/multiply/sum), deps, cost, power, log, uniform (yes/no/unknown), standing, evidence, assumptions, equivalentTo'),64),target=string,parameters=obj,constraints=array(string,32),derive=array(string,32),precision=num)
    if len(wire.TOOLS)!=48 or len({t["name"] for t in wire.TOOLS})!=48:
        raise RuntimeError("Invalid candidate catalog")


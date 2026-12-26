import jepa as j,json
v='On the two already known descending-pair residuals for D=5 at N=2000000 and N=10000000, maximum vertex-disjoint new opposite-sign single prime exchanges with common cofactor. Predict remaining counts. Populations include all unhit and leaks, no reuse of already paired vertices.'
t=j.run('mask',discovery=True,definition=v,visible='Residual counts 3164,11137. Per layer absolute signed imbalance lower bounds 210,513. No residual edge search yet.',baseline=[3164,11137])['trial']
j.run('predict',t,reading=v,values=[1200,4000],method='Expect substantial but incomplete matching. Sparse cofactor overlap in higher layers may prevent reaching imbalance lower bounds.',assumptions='Informed follow-up on known populations, only new adjacency and matching are held out.')
h=j.run('fidelity',t,reading=v)
print(json.dumps(j.run('freeze',t,reading=v,fidelity_receipt=h['receipt'])))

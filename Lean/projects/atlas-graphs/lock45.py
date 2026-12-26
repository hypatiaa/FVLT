import jepa as j,json
v='D=5. X=20000,40000,80000,160000,320000,640000,1280000,2560000,5120000,10240000,20480000,40960000,81920000. Missing sites of three-live-corner squares for (7,11),(13,19). Per X bits: total signed missing sum nonzero; absolute signed sum squared <= missing count; at least one complete square of missing sites under (41,43),(71,73); at least one complete 3-cube adding (101,103).'
t=j.run('mask',discovery=True,definition=v,visible='Known X=10000 six missing sites. Look only at missing sites. Disjoint secondary pairs selected for opposite signs and close ratios. No clipping during second swaps except membership in the missing set.',baseline=[0]*52)['trial']
j.run('predict',t,reading=v,values=[i for k in range(1,14) for i in [1,1,int(k>=6),int(k>=13)]],method='Nonzero expected by chance, square root suggested by random signs. Expect products of close prime pairs to fit once the cutoff is large.',assumptions='Heuristic only. Test these fixed directions. No uniform conclusion.')
h=j.run('fidelity',t,reading=v)
print(json.dumps(j.run('freeze',t,reading=v,fidelity_receipt=h['receipt'])))

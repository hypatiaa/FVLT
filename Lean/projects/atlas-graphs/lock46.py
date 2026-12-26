import jepa as j,json
v='D=5. X=120013*2^k+37 for k=0..10. Squarefree r coprime to 30*91*209. Low missing 91r on X/266<r<=X/209, high 209r on X/182<r<=X/143. Weights mu(n)chi5(n) on missing integers. Bits per X: no exact 19r=13s between eligible low and high; L(X)=H(floor(13X/19)); L(X)*H(X)<=0. Final bit: some positive cross at these X.'
t=j.run('mask',discovery=True,definition=v,visible='Analytic expectation: 13 is excluded, interval rescaling preserves both signs; unknown finite cross terms.',baseline=[1,1,1]*11+[0])['trial']
j.run('predict',t,reading=v,values=[1,1,0]*11+[1],method='Exact arithmetic predicts first two; test reinforcement as a constant negative-control alternative to forced opposition. Expect at least one reinforcement.',assumptions='Fixed D=5 only. No principal window or RH inputs. No inference from finite success to a uniform bound.')
h=j.run('fidelity',t,reading=v)
print(json.dumps(j.run('freeze',t,reading=v,fidelity_receipt=h['receipt'])))

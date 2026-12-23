import csv,json,jepa,subprocess
rows=list(csv.reader(subprocess.check_output(['./part']).decode().splitlines()))
vis=[];target=[];guess=[];baseline=[]
for row in rows[1:]:
 h,j,b,q,B,Q=map(int,row); w=4**(j-4)
 vis.append([h,j,b,q,B])
 target.append(B-w*Q);guess.append(B-(B*w*q)//b);baseline.append(B-w*q)
r=jepa.run('mask',visible=str(vis),baseline=baseline,target=target)
t=r['trial']
jepa.run('predict',trial=t,values=guess,method='Copy weighted load fraction between the two admissible residue classes of d. Integer floor on projected charge.',assumptions='Visible height, occupied layer, Q4 and Qj for d=1 mod 6 and Q4 for d=5. Predict Q4 - weighted Qj on d=5 mod 6. Baseline copies raw demand. Exploratory same support, no universal inference.')
a=jepa.run('freeze',trial=t)
jepa.run('reveal',trial=t,commitment=a['receipt'])
rec=jepa.run('audit',trial=t)
json.dump(rec,open('trial.json','w'),indent=2)
print(t,len(vis),rec['chain_valid'],sum(abs(x-y) for x,y in zip(target,guess)),sum(abs(x-y) for x,y in zip(target,baseline)), min(target))
print(min((y/B,h,j) for (h,j,b,q,B),y in zip(vis,target)))

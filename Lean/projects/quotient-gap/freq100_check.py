from fractions import Fraction as Q
from pathlib import Path
import csv

def rows():
    for R in (Q(1),Q(17,16),Q(2),Q(3)):
        H=R**30*1024
        edge=H*(2*R**11-1)
        for M in (H,edge-1,edge,edge+1):
            for z in (1,R**9,R**30):
                y=z/H
                product=R**9*(1+y)
                factor=(1+y*M)/R**11
                hit=min(product,factor)<=2*z
                if z==1:
                    assert hit == (R**9*(H+1)<=2*H or M<=edge)
                if z>=R**9:
                    assert product<=2*z
                if M<=edge:
                    assert factor<=2*z
                yield R,H,M,z,product,factor,2*z,hit

if __name__=='__main__':
    with Path(__file__).with_name('freq100.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('R H M TH_over_X scaled_product scaled_factor target covered'.split())
        w.writerows(rows())

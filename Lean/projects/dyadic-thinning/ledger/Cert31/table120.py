rows=[list(map(int,r.split(',')[:4])) for r in open('Audit120.txt') if r.count(',')==4]
assert len(rows)==158
out=open("Witness120.lean","w")
print("""import Mathlib
namespace Neon120
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def covers (l : List ℤ) (x : List ℝ) :=
  List.Forall₂ (fun (n : ℤ) (t : ℝ) => (n:ℝ) ≤ 1000000000000 * t) l x
theorem lower {l : List ℤ} {x : List ℝ} (h : covers l x) :
    (l.sum : ℝ) ≤ 1000000000000 * x.sum := by
  change List.Forall₂ (fun (n : ℤ) (t : ℝ) => (n:ℝ) ≤ 1000000000000 * t) l x at h
  induction h with
  | nil => simp
  | cons a h ih =>
    simp only [List.sum_cons,Int.cast_add,mul_add]
    exact add_le_add a ih
""",file=out)
for i,k in enumerate(['fr','fi','kr','ki']):
 v=[r[i] for r in rows]
 print(f'def {k} : List ℤ := {v}',file=out)
 print(f'theorem {k}Total : {k}.length = 158 ∧ {k}.sum = {sum(v)} := by decide +kernel',file=out)
 print(f'#print axioms {k}Total',file=out)
for k,b in [('f','1.16449408'),('k','1.27037586')]:
 print(f"""theorem {k}Bound (x y : List ℝ) (hx : covers {k}r x) (hy : covers {k}i y) :
    {b} < 2*(x.sum^2+y.sum^2) := by
  have a := lower hx
  have c := lower hy
  rw [{k}rTotal.2] at a
  rw [{k}iTotal.2] at c
  norm_num at a c
  have u : ({sum(r[0 if k=="f" else 2] for r in rows)}/1000000000000:ℝ)^2 ≤ x.sum^2 := by gcongr; linarith
  have v : ({sum(r[1 if k=="f" else 3] for r in rows)}/1000000000000:ℝ)^2 ≤ y.sum^2 := by gcongr; linarith
  linarith
#print axioms {k}Bound""",file=out)
print('end Neon120',file=out)

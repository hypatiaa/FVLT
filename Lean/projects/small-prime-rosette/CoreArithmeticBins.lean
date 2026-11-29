import CoreArithmeticPartition

namespace Rosette.CoreArithmetic

def weight (u : Bool) (a : ℤ) : ℤ := if u then |a| else a
def getAt (u : Bool) (t : BinMap) (n : ℕ) : ℤ :=
  if u then (getBin t n).2 else (getBin t n).1
def terms (u : Bool) (x : Entry) (ys : List Entry) (n : ℕ) : ℤ :=
  (ys.map fun y => if x.1*y.1 = n then weight u (x.2*y.2) else 0).sum

private theorem get_addBin (u : Bool) (t : BinMap) (k n : ℕ) (v : ℤ) :
    getAt u (addBin t k v) n = getAt u t n + if k=n then weight u v else 0 := by
  by_cases h : k=n
  · subst k
    cases u <;> simp [getAt,addBin,getBin,weight]
  · cases u <;> simp [getAt,addBin,getBin,Std.TreeMap.getElem?_insert,h]

private theorem get_addRow (u : Bool) (x : Entry) (ys : List Entry) (t : BinMap) (n : ℕ) :
    getAt u (addRow x t ys) n = getAt u t n + terms u x ys n := by
  induction ys generalizing t with
  | nil => simp [addRow,terms]
  | cons y ys ih =>
    change getAt u (addRow x (addBin t (x.1*y.1) (x.2*y.2)) ys) n = _
    rw [ih,get_addBin]
    simp [terms, add_assoc]

private theorem inverse_spec (x y r : ℕ) (hx : x%61 ≠ 0) (hr : r<61) :
    y%61 = inverseIndex x r ↔ (x*y)%61 = r := by
  have tab : ∀ a b : Fin 61, a ≠ 0 →
      (a.val*(a.val^59*b.val%61))%61 = b.val := by decide +kernel
  have tab' : ∀ a b : Fin 61, a ≠ 0 →
      (a.val^59*(a.val*b.val%61))%61 = b.val := by decide +kernel
  let i : Fin 61 := ⟨x%61,Nat.mod_lt _ (by decide)⟩
  let j : Fin 61 := ⟨y%61,Nat.mod_lt _ (by decide)⟩
  have hi : i ≠ 0 := fun e => hx (congrArg Fin.val e)
  constructor
  · intro h
    rw [Nat.mul_mod x y 61, h]
    exact tab i ⟨r,hr⟩ hi
  · intro h
    rw [← h, Nat.mul_mod x y 61]
    exact (tab' i j hi).symm

private theorem get_column (c : List Entry) (r : ℕ) (h : r<61) :
    ((columnTable c)[r]?).getD [] = c.filter (fun x => x.1%61 == r) := by
  simp [columnTable,List.getElem?_map,List.getElem?_range h]

private theorem terms_column (u : Bool) (x : Entry) (ys : List Entry) (r n : ℕ)
    (hx : x.1%61≠0) (hr : r<61) :
    terms u x (((columnTable ys)[inverseIndex x.1 r]?).getD []) n
      = if n%61=r then terms u x ys n else 0 := by
  have hi : inverseIndex x.1 r < 61 := Nat.mod_lt _ (by decide)
  rw [get_column ys (inverseIndex x.1 r) hi]
  induction ys with
  | nil => simp [terms]
  | cons y ys ih =>
    by_cases hp : x.1*y.1=n
    · have ee : y.1%61=inverseIndex x.1 r ↔ n%61=r := by
        simpa [hp] using inverse_spec x.1 y.1 r hx hr
      by_cases hh : n%61=r
      · simp [ee.mpr hh,hh,terms,List.filter, hp] at ih ⊢
        exact ih
      · simpa [hh,terms,List.filter, hp, beq_eq_false_iff_ne.mpr (mt ee.mp hh)] using ih
    · by_cases hm : y.1%61=inverseIndex x.1 r
      · simpa [hm,terms,List.filter,hp] using ih
      · simpa [beq_eq_false_iff_ne.mpr hm,terms,List.filter,hp] using ih

theorem shard_lookup (u : Bool) (c : List Entry) (n r : ℕ)
    (hgood : ∀ x ∈ c, x.1%61≠0) (hr : r<61) :
    getAt u (binsResidue c r) n =
      if n%61 = r then (if u then unsignedBucket c n else signedBucket c n) else 0 := by
  have aux (xs : List Entry) (hg : ∀ x ∈ xs, x.1%61≠0) (t : BinMap) :
      getAt u (xs.foldl (fun acc x => addRow x acc
        (((columnTable c)[inverseIndex x.1 r]?).getD [])) t) n =
      getAt u t n + if n%61=r then (xs.map fun x => terms u x c n).sum else 0 := by
    induction xs generalizing t with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih (fun z hz => hg z (by simp [hz])),get_addRow,
        terms_column u x c r n (hg x (by simp)) hr]
      by_cases h : n%61=r <;> simp [h,add_assoc]
  rw [binsResidue,aux c hgood]
  cases u <;> simp [terms,getAt,getBin,weight,unsignedBucket,signedBucket]

def select (u : Bool) (z : ℤ × ℤ) : ℤ := if u then z.2 else z.1
def classSum (u : Bool) (c : List Entry) (n : ℕ) : ℤ :=
  if u then unsignedBucket c n else signedBucket c n

private theorem fold_select {α : Type} (u : Bool) (L : List α) (f : α → ℤ × ℤ) (acc : ℤ × ℤ) :
    select u (L.foldl (fun a z => (a.1 + (f z).1, a.2 + (f z).2)) acc) =
    select u acc + (L.map fun z => select u (f z)).sum := by
  induction L generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    cases u <;> simp [select,add_assoc]

private theorem list_to_sum {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (f : α → ℤ) :
    (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.nodup_cons] at hl
    simp [List.toFinset_cons,hl.1,ih hl.2]

private theorem sumsIn_select (u : Bool) (t : BinMap) :
    select u (sumsIn t) = ∑ n ∈ t.keys.toFinset, (getAt u t n)^2 := by
  unfold sumsIn
  rw [fold_select u t.toList (fun z => (z.2.1^2,z.2.2^2)), ← list_to_sum _ t.nodup_keys,
    ← Std.TreeMap.map_fst_toList_eq_keys, List.map_map]
  have hz : select u (0,0) = 0 := by cases u <;> rfl
  rw [hz,zero_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have hv := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp ha
  cases u <;> simp [select,getAt,getBin,hv,Function.comp]

private theorem getAt_zero (u : Bool) (t : BinMap) (n : ℕ) (hn : n ∉ t.keys.toFinset) :
    getAt u t n = 0 := by
  have hm : n ∉ t := by simpa using hn
  have he : t[n]? = none := by simpa using hm
  cases u <;> simp [getAt,getBin,he]

theorem classSum_eq_zero (u : Bool) (c : List Entry) (n : ℕ)
    (h : ∀ x ∈ c, ∀ y ∈ c, x.1*y.1 ≠ n) : classSum u c n = 0 := by
  have z (x : Entry) (hx : x ∈ c) :
      terms u x c n = 0 := by
    unfold terms
    rw [List.map_congr_left (g := fun _ => (0:ℤ)) (fun y hy => by simp [h x hx y hy])]
    simp
  have zz := List.map_congr_left (l := c) (f := fun x => terms u x c n) (g := fun _ => (0:ℤ)) z
  have zzz := congrArg List.sum zz
  cases u <;> simpa [terms,classSum,weight,signedBucket,unsignedBucket] using zzz

theorem fourthShards_eq (u : Bool) (c : List Entry) (D : Finset ℕ)
    (hgood : ∀ x ∈ c, x.1%61≠0) (hD : ∀ x ∈ c, ∀ y ∈ c, x.1*y.1 ∈ D) :
    select u (fourthShards c) = ∑ n ∈ D, (classSum u c n)^2 := by
  have one (r : ℕ) (hr : r<61) :
      select u (sumsIn (binsResidue c r)) =
      ∑ n ∈ D, if n%61=r then (classSum u c n)^2 else 0 := by
    let t := binsResidue c r
    have hx (n : ℕ) : getAt u t n = if n%61=r then classSum u c n else 0 :=
      shard_lookup u c n r hgood hr
    rw [sumsIn_select]
    calc
      _ = ∑ n ∈ D, (getAt u t n)^2 := by
        let keys := t.keys.toFinset
        calc
          _ = ∑ n ∈ keys ∪ D, (getAt u t n)^2 := by
            apply Finset.sum_subset Finset.subset_union_left
            intro n _ hnk
            change (getAt u t n)^2 = 0
            rw [getAt_zero u t n hnk]
            norm_num
          _ = _ := by
            symm
            apply Finset.sum_subset Finset.subset_union_right
            intro n _ hnd
            have hz := classSum_eq_zero u c n (fun x hx' y hy' h => hnd (h ▸ hD x hx' y hy'))
            simp [hx,hz]
      _ = _ := by apply Finset.sum_congr rfl; intro n hn; by_cases h:n%61=r <;> simp [hx,h]
  unfold fourthShards
  rw [fold_select u _ (fun z => z),List.map_map, list_to_sum _ List.nodup_range]
  have hz : select u (0,0) = 0 := by cases u <;> rfl
  simp only [hz,zero_add,List.toFinset_range,Function.comp_apply]
  calc
    _ = ∑ r ∈ Finset.range 61, ∑ n ∈ D, if n%61=r then (classSum u c n)^2 else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      exact one r (Finset.mem_range.mp hr)
    _ = _ := by rw [Finset.sum_comm]; simp [Nat.mod_lt _ (by decide : 0 < 61)]


#print axioms fourthShards_eq
#print axioms shard_lookup
end Rosette.CoreArithmetic




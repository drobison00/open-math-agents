import OMAReductions.R_oeis_a384955_R1

/-!
Every candidate is determined by its sorted nonzero decimal digits. Legendre's
formula forces divisibility of their sum by nine from 54 onward. The small
multinomial profile checks exclude sums below 54. For sums 54 through 268,
the four prime factors of the digit factorials restrict the normalized
multinomial to a finite set of powers of two, three and seven times a common
factor. The kernel checks that its digit sum is always too large in this range.

Any remaining sum is at least 269. The normalized coefficient has more than
three quarters of its digit sum in internal zeros. Equal 2-adic and 5-adic
valuations give a terminal digit in 1, 3, 7, 9. An excess 2-adic valuation
gives a terminal digit in 2, 4, 6, 8.
-/
namespace OMA.R_oeis_a384955_R1_H1_R1
open OMA.S_oeis_a384955

/-- Large profiles whose normalized coefficient is coprime to ten. -/
def H1 : Prop := ∀ L : List ℕ, L.Pairwise (·≤·) → (∀ d ∈ L, 0<d ∧ d<10) →
    269 ≤ L.sum → 9 ∣ L.sum →
    let C := L.sum.factorial / (L.map Nat.factorial).prod
    0 < C.factorization 5 → C.factorization 5 = C.factorization 2 →
    let M := C/10^(C.factorization 5)
    M%10 ∈ [1,3,7,9] →
    let Z := (Nat.digits 10 M).count 0
    L.sum.factorial < 10^(L.sum+L.sum/4+Z) → L.sum < L.sum/4+Z →
    ((Nat.digits 10 C).filter (·≠0)).mergeSort (fun a b => decide (a≤b)) ≠ L

/-- Large profiles whose normalized coefficient is even. -/
def H2 : Prop := ∀ L : List ℕ, L.Pairwise (·≤·) → (∀ d ∈ L, 0<d ∧ d<10) →
    269 ≤ L.sum → 9 ∣ L.sum →
    let C := L.sum.factorial / (L.map Nat.factorial).prod
    0 < C.factorization 5 → C.factorization 5 < C.factorization 2 →
    let M := C/10^(C.factorization 5)
    M%10 ∈ [2,4,6,8] →
    let Z := (Nat.digits 10 M).count 0
    L.sum.factorial < 10^(L.sum+L.sum/4+Z) → L.sum < L.sum/4+Z →
    ((Nat.digits 10 C).filter (·≠0)).mergeSort (fun a b => decide (a≤b)) ≠ L

section Proof
private def finite_profile : Prop := ∀ L : List ℕ, L.Pairwise (·≤·) → (∀ d ∈ L, 0<d ∧ d<10) →
    54 ≤ L.sum → L.sum < 269 → 9 ∣ L.sum →
    let C := L.sum.factorial / (L.map Nat.factorial).prod
    0 < C.factorization 5 → C.factorization 5 ≤ C.factorization 2 →
    let Z := (Nat.digits 10 (C/10^(C.factorization 5))).count 0
    L.sum.factorial < 10^(L.sum+L.sum/4+Z) →
    ((Nat.digits 10 C).filter (·≠0)).mergeSort (fun a b => decide (a≤b)) ≠ L

private def large_profile : Prop := ∀ L : List ℕ, L.Pairwise (·≤·) → (∀ d ∈ L, 0<d ∧ d<10) →
    269 ≤ L.sum → 9 ∣ L.sum →
    let C := L.sum.factorial / (L.map Nat.factorial).prod
    0 < C.factorization 5 → C.factorization 5 ≤ C.factorization 2 →
    let Z := (Nat.digits 10 (C/10^(C.factorization 5))).count 0
    L.sum.factorial < 10^(L.sum+L.sum/4+Z) → L.sum < L.sum/4+Z →
    ((Nat.digits 10 C).filter (·≠0)).mergeSort (fun a b => decide (a≤b)) ≠ L

private theorem den_pos (ds : List ℕ) : 0 < (ds.map Nat.factorial).prod := by
  induction ds with
  | nil => decide
  | cons a l ih => exact Nat.mul_pos (Nat.factorial_pos _) ih

private theorem factor_decomp (ds : List ℕ) :
    ∃ C : ℕ, ds.sum.factorial = C * (ds.map Nat.factorial).prod := by
  induction ds with
  | nil => exact ⟨1,rfl⟩
  | cons d ds ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨(ds.sum+d).choose d*C, ?_⟩
    simp only [List.sum_cons,List.map_cons,List.prod_cons]
    rw [Nat.add_comm d ds.sum, ← Nat.add_choose_mul_factorial_mul_factorial ds.sum d, hC]
    ring

private theorem coef_pos (ds : List ℕ) :
    0 < ds.sum.factorial / (ds.map Nat.factorial).prod := by
  obtain ⟨c,h⟩ := factor_decomp ds
  rw [h,Nat.mul_div_cancel _ (den_pos _)]
  have := Nat.factorial_pos ds.sum
  rw [h] at this
  exact Nat.pos_of_mul_pos_right this

private theorem denom_val (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (ds.map Nat.factorial).prod.factorization 3 ≤ ds.sum/3 + ds.sum/9 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hv : ∀ i : Fin 10, i.val.factorial.factorization 3 = i.val/3+i.val/9 := by decide +kernel
    have e := hv ⟨d,hd _ (by simp)⟩
    have h := ih (fun i hi => hd _ (by simp [hi]))
    simp only [List.map_cons,List.prod_cons,List.sum_cons,Nat.factorization_mul
      (Nat.factorial_ne_zero d) (den_pos ds).ne',Finsupp.add_apply]
    change d.factorial.factorization 3 + (ds.map Nat.factorial).prod.factorization 3 ≤ _
    simp only at e
    omega

private theorem three_power (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    ds.sum/27 ≤ (ds.sum.factorial / (ds.map Nat.factorial).prod).factorization 3 := by
  have hlo : ds.sum/3 + ds.sum/9 + ds.sum/27 ≤ ds.sum.factorial.factorization 3 := by
    rw [Nat.factorization_factorial Nat.prime_three (b:=Nat.log 3 ds.sum+4) (by omega)]
    have hsub : Finset.Ico 1 4 ⊆ Finset.Ico 1 (Nat.log 3 ds.sum+4) := by
      intro j hj
      simp only [Finset.mem_Ico] at hj ⊢
      omega
    have h := Finset.sum_le_sum_of_subset hsub (f:=fun j => ds.sum/3^j)
    have he : Finset.Ico 1 4 = {1,2,3} := by decide
    simpa [he,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h
  obtain ⟨c,h⟩ := factor_decomp ds
  have hp := coef_pos ds
  rw [h,Nat.mul_div_cancel _ (den_pos _)] at hp ⊢
  have hh := congrArg (fun x : ℕ => x.factorization 3) h
  simp only [Nat.factorization_mul hp.ne' (den_pos ds).ne',Finsupp.add_apply] at hh
  have hden := denom_val ds hd
  omega

private theorem trim_facts (ds : List ℕ) :
    (ds.filter (· ≠ 0)).sum = ds.sum ∧
    ((ds.filter (· ≠ 0)).map Nat.factorial).prod = (ds.map Nat.factorial).prod := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    by_cases hd : d=0
    · subst d; simpa using ih
    · simp_all

private theorem trim_scale (m t : ℕ) (hp : 0 < m) :
    ((Nat.digits 10 (10^t*m)).filter (·≠0)) = ((Nat.digits 10 m).filter (·≠0)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have pos : 0 < 10^t*m := Nat.mul_pos (by positivity) hp
    rw [pow_succ',mul_assoc,Nat.digits_base_mul (by decide : 1<10) pos]
    simpa using ih

private theorem den_size (L : List ℕ) (hd : ∀ d ∈ L, 0 < d ∧ d < 10) :
    (L.map Nat.factorial).prod * 10^L.length ≤ 10^L.sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have htable : ∀ x : Fin 10, 0 < x.val → x.val.factorial*10 ≤ 10^x.val := by decide +kernel
    have dd := hd d (by simp)
    have left := htable ⟨d,dd.2⟩ dd.1
    have right := ih (fun x hx => hd x (by simp [hx]))
    simp only [List.map_cons,List.prod_cons,List.length_cons,List.sum_cons,pow_succ,pow_add]
    calc
      _ = (d.factorial*10)*((L.map Nat.factorial).prod * 10^L.length) := by ring
      _ ≤ _ := Nat.mul_le_mul left right

private theorem big_factorial (n : ℕ) (hn : 269 ≤ n) : 100^n ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [pow_succ',Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private theorem nonzero_length (ds : List ℕ) :
    ds.length=(ds.filter (·≠0)).length+ds.count 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    by_cases hd : d=0
    · subst d; simpa [List.count_cons,Nat.add_assoc] using congrArg Nat.succ ih
    · simp_all [Nat.add_comm,Nat.add_left_comm]

private theorem zeros_bound (m t : ℕ) (eqn : a m = 10^t*m)
    (ht : t=(a m).factorization 5) :
    let ds := Nat.digits 10 m
    ds.sum.factorial < 10^(ds.sum+ds.sum/4+ds.count 0) ∧
      (269 ≤ ds.sum → ds.sum < ds.sum/4+ds.count 0) := by
  let ds := Nat.digits 10 m
  let L := ds.filter (·≠0)
  let D := (ds.map Nat.factorial).prod
  have dpos : 0<D := den_pos ds
  have zpos : 0<a m := coef_pos ds
  obtain ⟨c,hc⟩ := factor_decomp ds
  have value : a m=c := by change ds.sum.factorial/D=c; rw [hc,Nat.mul_div_cancel _ dpos]
  have fact : ds.sum.factorial=a m*D := value ▸ hc
  have exp : t ≤ ds.sum/4 := by
    have f := Nat.factorization_factorial_le_div_pred (p:=5) (by decide) ds.sum
    have e := congrArg (fun n : ℕ => n.factorization 5) fact
    simp only [Nat.factorization_mul zpos.ne' dpos.ne',Finsupp.add_apply] at e
    change ds.sum.factorial.factorization 5 ≤ ds.sum/4 at f
    omega
  obtain ⟨sl,dl⟩ := trim_facts ds
  have dig : ∀ d∈L,0<d ∧ d<10 := by
    intro d hd
    have hv := List.mem_filter.mp hd
    exact ⟨Nat.pos_of_ne_zero (of_decide_eq_true hv.2),Nat.digits_lt_base (by decide) hv.1⟩
  have den : D * 10^L.length ≤ 10^ds.sum := by
    have h := den_size L dig
    dsimp only [L] at h ⊢
    simpa only [sl,dl,D] using h
  have len : ds.length = L.length + ds.count 0 := nonzero_length ds
  have hlen : m<10^ds.length := Nat.lt_base_pow_length_digits (by decide)
  have less : ds.sum.factorial < 10^(ds.sum+t+ds.count 0) := calc
    ds.sum.factorial = (10^t*m)*D := by rw [fact,eqn]
    _ < (10^t*10^ds.length)*D := by gcongr
    _ = (10^t*10^(ds.count 0))*(D*10^L.length) := by rw [len,pow_add]; ring
    _ ≤ (10^t*10^(ds.count 0))*10^ds.sum := Nat.mul_le_mul_left _ den
    _ = 10^(ds.sum+t+ds.count 0) := by rw [pow_add,pow_add]; ring
  constructor
  · change ds.sum.factorial < 10^(ds.sum+ds.sum/4+ds.count 0)
    exact less.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · intro hbig
    have start : 10^(2*ds.sum) ≤ ds.sum.factorial := by
      rw [pow_mul]
      exact big_factorial ds.sum hbig
    have order := (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp (start.trans_lt less)
    change ds.sum < ds.sum/4+ds.count 0
    omega


private theorem separate (ds : List ℕ) (d : ℕ) (h : ∀ a ∈ ds, a ≤ d+1) :
    ∃ low : List ℕ, ∃ c : ℕ, (∀ a ∈ low, a ≤ d) ∧ ds.sum = low.sum+c*(d+1) ∧
      (ds.map Nat.factorial).prod = (low.map Nat.factorial).prod * (d+1).factorial^c := by
  induction ds with
  | nil => exact ⟨[],0,by simp,by simp,by simp⟩
  | cons a ds ih =>
    obtain ⟨low,c,hl,hs,hp⟩ := ih fun i hi => h i (by simp [hi])
    by_cases he : a=d+1
    · subst a
      refine ⟨low,c+1,hl,?_,?_⟩
      · simp only [List.sum_cons,hs]; ring
      · simp only [List.map_cons,List.prod_cons,hp,pow_succ]; ring
    · refine ⟨a::low,c,?_,?_,?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl|hh
        · have := h i (by simp); omega
        · exact hl _ hh
      · simp only [List.sum_cons,hs]; omega
      · simp only [List.map_cons,List.prod_cons,hp]; ring


private def mismatch : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, v, rem, den =>
    if v=0 then decide (rem≠0 ∨ den≠1) else
      let d := v%10
      if rem < d ∨ den % d.factorial ≠ 0 then true else
        mismatch fuel (v/10) (rem-d) (den/d.factorial)

private theorem matching_digits (fuel v : ℕ) :
    mismatch fuel v (Nat.digits 10 v).sum ((Nat.digits 10 v).map Nat.factorial).prod = false := by
  induction fuel generalizing v with
  | zero => rfl
  | succ f ih =>
    by_cases hv : v=0
    · simp [hv,mismatch]
    · rw [Nat.digits_def' (by decide : 1<10) (Nat.pos_of_ne_zero hv)]
      simp [mismatch,hv,Nat.factorial_pos, ih]

private def goodDen (s fac den : ℕ) : Bool :=
  let v := fac / den
  decide (v%9 ≠ s%9) || mismatch 100 v s den

private def checkDens (s fac : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, den => goodDen s fac den
  | k+1, rem, den =>
    (List.range (rem/(k+2)+1)).all fun c =>
      checkDens s fac k (rem-c*(k+2)) (den*(k+2).factorial^c)

private theorem checkDens_sound (s fac k rem den : ℕ) (ds : List ℕ)
    (hd : ∀ d ∈ ds, d ≤ k+1) (hs : ds.sum = rem)
    (h : checkDens s fac k rem den = true) :
    goodDen s fac (den * (ds.map Nat.factorial).prod) = true := by
  induction k generalizing rem den ds with
  | zero =>
    have hp : (ds.map Nat.factorial).prod = 1 := by
      clear h hs
      induction ds with
      | nil => rfl
      | cons d ds ih =>
        have hb := hd d (by simp)
        have hf : d.factorial = 1 := by interval_cases d <;> decide
        simpa [hf] using ih (fun a ha => hd a (by simp [ha]))
    simpa [hp, checkDens] using h
  | succ k ih =>
    obtain ⟨low,c,hlo,he,hp⟩ := separate ds (k+1) hd
    change ds.sum = low.sum+c*(k+2) at he
    have hc : c ≤ rem/(k+2) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hlow := List.all_eq_true.mp h c (List.mem_range.mpr (by omega))
    have hval := ih _ _ low hlo (by omega) hlow
    simpa [hp,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hval

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem small_certificate : ∀ s : Fin 11,
    checkDens (25+s.val) (25+s.val).factorial 8 (25+s.val) 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem middle_certificate : ∀ s : Fin 3,
    checkDens (36+3*s.val) (36+3*s.val).factorial 8 (36+3*s.val) 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check_45_0 : checkDens 45 (Nat.factorial 45) 7 45 (1*(Nat.factorial 9)^0) = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 6 := List.mem_range.mp hc
  interval_cases c <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check_45_1 : checkDens 45 (Nat.factorial 45) 7 36 (1*(Nat.factorial 9)^1) = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 5 := List.mem_range.mp hc
  interval_cases c <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check_45_2 : checkDens 45 (Nat.factorial 45) 7 27 (1*(Nat.factorial 9)^2) = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 4 := List.mem_range.mp hc
  interval_cases c <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check_45_3 : checkDens 45 (Nat.factorial 45) 7 18 (1*(Nat.factorial 9)^3) = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 3 := List.mem_range.mp hc
  interval_cases c <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check_45_4 : checkDens 45 (Nat.factorial 45) 7 9 (1*(Nat.factorial 9)^4) = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 2 := List.mem_range.mp hc
  interval_cases c <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check_45_5 : checkDens 45 (Nat.factorial 45) 7 0 (1*(Nat.factorial 9)^5) = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 1 := List.mem_range.mp hc
  interval_cases c
  decide +kernel

set_option maxHeartbeats 0 in
private theorem upper_45 : checkDens 45 (Nat.factorial 45) 8 45 1 = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 6 := List.mem_range.mp hc
  interval_cases c
  · exact check_45_0
  · exact check_45_1
  · exact check_45_2
  · exact check_45_3
  · exact check_45_4
  · exact check_45_5

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check_48_0 : checkDens 48 (Nat.factorial 48) 7 48 (1*(Nat.factorial 9)^0) = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 7 := List.mem_range.mp hc
  interval_cases c <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check_48_1 : checkDens 48 (Nat.factorial 48) 7 39 (1*(Nat.factorial 9)^1) = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 5 := List.mem_range.mp hc
  interval_cases c <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check_48_2 : checkDens 48 (Nat.factorial 48) 7 30 (1*(Nat.factorial 9)^2) = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 4 := List.mem_range.mp hc
  interval_cases c <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check_48_3 : checkDens 48 (Nat.factorial 48) 7 21 (1*(Nat.factorial 9)^3) = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 3 := List.mem_range.mp hc
  interval_cases c <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check_48_4 : checkDens 48 (Nat.factorial 48) 7 12 (1*(Nat.factorial 9)^4) = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 2 := List.mem_range.mp hc
  interval_cases c <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check_48_5 : checkDens 48 (Nat.factorial 48) 7 3 (1*(Nat.factorial 9)^5) = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 1 := List.mem_range.mp hc
  interval_cases c
  decide +kernel

set_option maxHeartbeats 0 in
private theorem upper_48 : checkDens 48 (Nat.factorial 48) 8 48 1 = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 6 := List.mem_range.mp hc
  interval_cases c
  · exact check_48_0
  · exact check_48_1
  · exact check_48_2
  · exact check_48_3
  · exact check_48_4
  · exact check_48_5

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check_51_0 : checkDens 51 (Nat.factorial 51) 7 51 (1*(Nat.factorial 9)^0) = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 7 := List.mem_range.mp hc
  interval_cases c <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check_51_1 : checkDens 51 (Nat.factorial 51) 7 42 (1*(Nat.factorial 9)^1) = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 6 := List.mem_range.mp hc
  interval_cases c <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check_51_2 : checkDens 51 (Nat.factorial 51) 7 33 (1*(Nat.factorial 9)^2) = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 5 := List.mem_range.mp hc
  interval_cases c <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check_51_3 : checkDens 51 (Nat.factorial 51) 7 24 (1*(Nat.factorial 9)^3) = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 4 := List.mem_range.mp hc
  interval_cases c <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check_51_4 : checkDens 51 (Nat.factorial 51) 7 15 (1*(Nat.factorial 9)^4) = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 2 := List.mem_range.mp hc
  interval_cases c <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check_51_5 : checkDens 51 (Nat.factorial 51) 7 6 (1*(Nat.factorial 9)^5) = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 1 := List.mem_range.mp hc
  interval_cases c
  decide +kernel

set_option maxHeartbeats 0 in
private theorem upper_51 : checkDens 51 (Nat.factorial 51) 8 51 1 = true := by
  rw [checkDens]
  apply List.all_eq_true.mpr
  intro c hc
  have hb : c < 6 := List.mem_range.mp hc
  interval_cases c
  · exact check_51_0
  · exact check_51_1
  · exact check_51_2
  · exact check_51_3
  · exact check_51_4
  · exact check_51_5

private theorem upper_certificate (s : Fin 3) :
    checkDens (45+3*s.val) (45+3*s.val).factorial 8 (45+3*s.val) 1 = true := by
  fin_cases s
  · exact upper_45
  · exact upper_48
  · exact upper_51

private theorem medium_profile (ds : List ℕ) (hds : ∀ d ∈ ds, d<10)
    (hlo : 25 ≤ ds.sum) (hhi : ds.sum < 54) (hm : 36 ≤ ds.sum → 3 ∣ ds.sum) :
    let C := ds.sum.factorial / (ds.map Nat.factorial).prod
    (Nat.digits 10 C).sum ≠ ds.sum ∨
      ((Nat.digits 10 C).map Nat.factorial).prod ≠ (ds.map Nat.factorial).prod := by
  have hh : checkDens ds.sum ds.sum.factorial 8 ds.sum 1 = true := by
    by_cases hs : ds.sum < 36
    · simpa only [show 25+(ds.sum-25)=ds.sum by omega] using small_certificate ⟨ds.sum-25,by omega⟩
    obtain ⟨m, hm'⟩ := hm (by omega)
    by_cases hu : ds.sum < 45
    · simpa only [show 36+3*(m-12)=ds.sum by omega] using middle_certificate ⟨m-12,by omega⟩
    · simpa only [show 45+3*(m-15)=ds.sum by omega] using upper_certificate ⟨m-15,by omega⟩
  have hg := checkDens_sound _ _ _ _ _ ds (fun d hd => by have := hds d hd; omega) rfl hh
  simp only [one_mul,goodDen,Bool.or_eq_true,decide_eq_true_eq] at hg
  rcases hg with h|h
  · left
    intro he
    exact h ((Nat.modEq_digits_sum 9 10 (by decide) _).trans (congrArg (fun x => x % 9) he))
  · let v := ds.sum.factorial / (List.map Nat.factorial ds).prod
    change (Nat.digits 10 v).sum ≠ ds.sum ∨ _ 
    by_cases hs : (Nat.digits 10 v).sum = ds.sum
    · right
      intro hp
      have he := matching_digits 100 v
      rw [hs,hp] at he
      exact Bool.noConfusion (he.symm.trans h)
    · exact Or.inl hs

private theorem derive_parent : finite_profile → large_profile → OMA.R_oeis_a384955_R1.H1 := by
  intro lo hi m hm _hpr _h5 hsum hv eqn
  let ds := Nat.digits 10 m
  let t := (a m).factorization 5
  let L := (ds.filter (· ≠ 0)).mergeSort (fun a b => decide (a≤b))
  let C := L.sum.factorial / (L.map Nat.factorial).prod
  have digs : ∀ d ∈ ds, d < 10 := fun _ hd => Nat.digits_lt_base (by decide) hd
  have perm : L.Perm (ds.filter (·≠0)) := List.mergeSort_perm _ _
  have sorted : L.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) _
  have posDigits : ∀ d ∈ L, 0<d ∧ d<10 := by
    intro d hd
    have h := List.mem_filter.mp (perm.mem_iff.mp hd)
    exact ⟨Nat.pos_of_ne_zero (of_decide_eq_true h.2),digs _ h.1⟩
  obtain ⟨es,ed⟩ := trim_facts ds
  have sEq : L.sum = ds.sum := perm.sum_eq.trans es
  have dEq : (L.map Nat.factorial).prod = (ds.map Nat.factorial).prod :=
    (perm.map Nat.factorial).prod_eq.trans ed
  have cEq : C = a m := by simp only [C,sEq,dEq,a,ds]
  have cpos : 0 < C := coef_pos L
  have scale : C=10^t*m := cEq.trans eqn
  have same := trim_scale m t hm
  rw [← scale] at same
  have sameL : ((Nat.digits 10 C).filter (·≠0)).mergeSort (fun a b => decide (a≤b)) = L :=
    congrArg (fun l : List ℕ => l.mergeSort (fun a b => decide (a≤b))) same
  have v3 : ds.sum/27 ≤ C.factorization 3 := by
    rw [cEq]
    exact three_power ds digs
  have smallDiv (e : ℕ) (he : e≤ds.sum/27) : 3^e ∣ m := by
    have power : 3^e ∣ C := (Nat.prime_three.pow_dvd_iff_le_factorization cpos.ne').2 (he.trans v3)
    rw [scale] at power
    exact (((by decide : Nat.Coprime 3 10).pow_left e).pow_right t).dvd_of_dvd_mul_left power
  have d3 (hs : 27≤ds.sum) : 3∣ds.sum := by
    exact (Nat.three_dvd_iff m).1 (by simpa using smallDiv 1 (by omega))
  have d9 (hs : 54≤ds.sum) : 9∣ds.sum := by
    exact (Nat.nine_dvd_iff m).1 (by simpa using smallDiv 2 (by omega))
  have range : t ≤ C.factorization 2 := by
    rw [scale,Nat.factorization_mul (pow_ne_zero _ (by decide)) hm.ne',Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply]
    have e : (10:ℕ).factorization 2=1 := by decide +kernel
    simp [e]
  have hvC : 0<C.factorization 5 := cEq ▸ hv
  have order : C.factorization 5≤C.factorization 2 := by
    change (a m).factorization 5 ≤ C.factorization 2 at range
    rw [cEq] at range ⊢
    exact range
  have zeros :
      let Z := (Nat.digits 10 (C/10^(C.factorization 5))).count 0
      L.sum.factorial < 10^(L.sum+L.sum/4+Z) ∧
        (269≤L.sum → L.sum < L.sum/4+Z) := by
    have e : C/10^(C.factorization 5)=m := by
      have hct : C.factorization 5 = t := congrArg (fun x : ℕ => x.factorization 5) cEq
      rw [hct,scale,Nat.mul_div_cancel_left _ (by positivity)]
    dsimp only
    rw [sEq,e]
    exact zeros_bound m t eqn rfl
  by_cases hsmall : ds.sum<54
  · have checks := medium_profile ds digs hsum hsmall (fun hh => d3 (by omega))
    change (Nat.digits 10 (a m)).sum ≠ ds.sum ∨
      ((Nat.digits 10 (a m)).map Nat.factorial).prod ≠ (ds.map Nat.factorial).prod at checks
    rw [← cEq] at checks
    obtain ⟨sc,dc⟩ := trim_facts (Nat.digits 10 C)
    rw [same] at sc dc
    exact checks.elim (fun h => h (sc.symm.trans es)) (fun h => h (dc.symm.trans ed))
  · have lower : 54 ≤ L.sum := by omega
    have nine : 9 ∣ L.sum := sEq ▸ d9 (by omega)
    by_cases h : L.sum < 269
    · exact (lo L sorted posDigits lower h nine hvC order zeros.1) sameL
    · have large : 269 ≤ L.sum := by omega
      exact (hi L sorted posDigits large nine hvC order zeros.1 (zeros.2 large)) sameL

namespace SmoothBox
private def packDigits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w+1, n => n%10+65536*packDigits w (n/10)

private theorem packDigits_sound (w n : ℕ) :
    packDigits w n % 65535 ≤ (Nat.digits 10 n).sum := by
  induction w generalizing n with
  | zero => simp [packDigits]
  | succ w ih =>
    have hd : n%10 < 65535 := (Nat.mod_lt _ (by decide : 0<10)).trans (by decide)
    have split : (Nat.digits 10 n).sum=n%10+(Nat.digits 10 (n/10)).sum := by
      by_cases h : n=0
      · simp [h]
      · rw [Nat.digits_def' (by decide : 1<10) (Nat.pos_of_ne_zero h),List.sum_cons]
    rw [split,packDigits]
    calc
      _ = (n%10 + packDigits w (n/10)%65535)%65535 := by
        conv_lhs => rw [Nat.add_mod,Nat.mul_mod]
        simp only [show (65536:ℕ)%65535=1 by decide,one_mul,Nat.mod_mod,Nat.mod_eq_of_lt hd]
      _ ≤ n%10 + packDigits w (n/10)%65535 := Nat.mod_le _ _
      _ ≤ _ := Nat.add_le_add_left (ih (n/10)) _


private def ones : ℕ → ℕ
  | 0 => 0
  | w+1 => 1+65536*ones w
private def flags : ℕ → ℕ → ℕ
  | 0,_ => 0
  | w+1,n => (if 5≤n%10 then 1 else 0)+65536*flags w (n/10)
private theorem field_extract (d X Y : ℕ) (hd : d<10) :
    ((d+32763+65536*X) &&& (32768+65536*Y)) =
      (if 5≤d then 32768 else 0)+65536*(X&&&Y) := by
  have single : ∀ z : Fin 10, (z.val+32763) &&& 32768 = (if 5≤z.val then 32768 else 0) := by decide +kernel
  have rem := Nat.and_mod_two_pow (a:=d+32763+65536*X) (b:=32768+65536*Y) (n:=16)
  have quo := Nat.and_div_two_pow (a:=d+32763+65536*X) (b:=32768+65536*Y) (n:=16)
  norm_num only [show 2^16=65536 by decide] at rem quo
  have a : (d+32763+65536*X)%65536=d+32763 := by omega
  have b : (32768+65536*Y)%65536=32768 := by omega
  have c : (d+32763+65536*X)/65536=X := by omega
  have e : (32768+65536*Y)/65536=Y := by omega
  rw [a,b,single ⟨d,hd⟩] at rem
  change _ % 65536 = (if 5≤d then 32768 else 0) at rem
  rw [c,e] at quo
  omega
private theorem extract (w n : ℕ) :
    ((packDigits w n + 32763*ones w) &&& (32768*ones w)) = 32768*flags w n := by
  induction w generalizing n with
  | zero => simp [packDigits,ones,flags]
  | succ w ih =>
    have top : n%10+65536*packDigits w (n/10)+32763*(1+65536*ones w) =
        n%10+32763+65536*(packDigits w (n/10)+32763*ones w) := by ring
    have mask : 32768*(1+65536*ones w) = 32768+65536*(32768*ones w) := by ring
    simp only [packDigits,ones,flags]
    rw [top,mask,field_extract _ _ _ (Nat.mod_lt _ (by decide)), ih]
    split <;> ring
private theorem pack_bound (w n : ℕ) : packDigits w n < 65536^w := by
  induction w generalizing n with
  | zero => simp [packDigits]
  | succ w ih => rw [packDigits,pow_succ']; have h:=ih (n/10); omega
private theorem dbl_congr (w n e : ℕ) (he : e≤1) :
    packDigits w (2*n+e) ≡ e + 2*packDigits w n + 65526*flags w n [MOD 65536^w] := by
  induction w generalizing n e with
  | zero => simp [packDigits,flags,Nat.ModEq]; omega
  | succ w ih =>
    let f := if 5≤n%10 then 1 else 0
    have hf : f≤1 := by simp [f]; split <;> decide
    have dec : (2*n+e)%10+10*f = 2*(n%10)+e := by dsimp [f]; split <;> omega
    have hi : (2*n+e)/10 = 2*(n/10)+f := by dsimp [f]; split <;> omega
    have same := ((ih (n/10) f hf).mul_left' 65536).add_left ((2*n+e)%10)
    rw [pow_succ',packDigits,hi,packDigits,flags]
    convert same using 1
    dsimp [f] at *
    omega
private def packedDouble (w x : ℕ) : ℕ :=
  (2*x + 65526*(((x+32763*ones w) &&& (32768*ones w)) >>> 15)) % 65536^w
private theorem double_ok (w n : ℕ) :
    packedDouble w (packDigits w n) = packDigits w (2*n) := by
  have h := dbl_congr w n 0 (by decide)
  simp only [Nat.zero_add,Nat.add_zero,Nat.ModEq,Nat.mod_eq_of_lt (pack_bound w (2*n))] at h
  unfold packedDouble
  rw [extract,Nat.shiftRight_eq_div_pow]
  norm_num only [show 2^15=32768 by decide]
  rw [Nat.mul_div_cancel_left _ (by decide)]
  exact h.symm

private def bcdStep (bias mask cap x : ℕ) : ℕ :=
  (2*x+65526*(((x+bias) &&& mask) >>> 15)) % cap
private def bcdRow (bias mask cap s : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,x => decide (s < x%65535) && bcdRow bias mask cap s n (bcdStep bias mask cap x)
private theorem bcdRow_ok (w s n m i : ℕ)
    (h : bcdRow (32763*ones w) (32768*ones w) (65536^w) s n (packDigits w m) = true)
    (hi : i<n) : s < (Nat.digits 10 (m*2^i)).sum := by
  induction n generalizing m i with
  | zero => omega
  | succ n ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
    cases i with
    | zero =>
      simp only [pow_zero,Nat.mul_one]
      exact lt_of_lt_of_le (of_decide_eq_true head) (packDigits_sound w m)
    | succ i =>
      change bcdRow _ _ _ _ _ (packedDouble w (packDigits w m))=true at tail
      rw [double_ok] at tail
      have q := ih (2*m) i tail (by omega)
      have e : (2*m)*2^i = m*2^(i+1) := by ring
      rwa [e] at q
private def smooth (a b c d : ℕ) := 2^a * 3^b * 5^c * 7^d
private theorem smooth_pos (a b c d : ℕ) : 0 < smooth a b c d := by unfold smooth; positivity
private theorem smooth_mul (a b c d e f g h : ℕ) :
    smooth a b c d * smooth e f g h = smooth (a+e) (b+f) (c+g) (d+h) := by
  unfold smooth
  simp only [pow_add]
  ring
private theorem smooth_val (a b c d p : ℕ) :
    (smooth a b c d).factorization p =
    (if 2=p then a else 0) + (if 3=p then b else 0) +
    (if 5=p then c else 0) + (if 7=p then d else 0) := by
  simp (disch := positivity) [smooth, Nat.factorization_mul, Nat.factorization_pow,
    Nat.prime_two.factorization, Nat.prime_three.factorization,
    (show Nat.Prime 5 by decide).factorization, (show Nat.Prime 7 by decide).factorization,
    Finsupp.single_apply]
private theorem denominator (L : List ℕ) (hd : ∀ i∈L, i<10) :
    ∃ a b c d : ℕ, (L.map Nat.factorial).prod = smooth a b c d ∧ b+d+c≤a ∧ 2*d≤b ∧ 3*b≤L.sum+3*d := by
  have oneDigit : ∀ z : Fin 10,
      let f := z.val.factorial.factorization
      z.val.factorial = smooth (f 2) (f 3) (f 5) (f 7) ∧ f 3+f 7+f 5≤f 2 ∧ 2*f 7≤f 3 ∧ 3*f 3≤z.val+3*f 7 := by decide +kernel
  induction L with
  | nil => exact ⟨0,0,0,0,by decide,by decide⟩
  | cons i L ih =>
    obtain ⟨a,b,c,d,e,h,h2,h3⟩ := ih (fun x hx => hd x (by simp [hx]))
    obtain ⟨u,hu,hu2,hu3⟩ := oneDigit ⟨i,hd i (by simp)⟩
    let f := i.factorial.factorization
    refine ⟨f 2 + a, f 3 + b, f 5 + c, f 7 + d, ?_, ?_, ?_, ?_⟩
    · change i.factorial * (L.map Nat.factorial).prod = _
      exact (congrArg₂ (· * ·) u e).trans (smooth_mul _ _ _ _ _ _ _ _)
    · change f 3+f 7+f 5≤f 2 at hu; omega
    · change 2*f 7≤f 3 at hu2; omega
    · change 3*f 3 ≤ i+3*f 7 at hu3; simp only [List.sum_cons]; omega
private theorem strip_core {u A B C D x a b c d : ℕ}
    (upos : 0<u) (xpos : 0<x)
    (hu : ∀ p ∈ [2,3,5,7], u.factorization p=0)
    (e : u*smooth A B C D = x*smooth a b c d)
    (hca : c≤a) (ht : x.factorization 5≤x.factorization 2) :
    ∃ i≤A-C, ∃ j≤B, ∃ k≤D, D=k+d ∧ B=j+b ∧ A-C+c=i+a ∧
      x = 10^(x.factorization 5)*(u * 2^i * 3^j * 7^k) := by
  have hv (p : ℕ) (hp : p∈[2,3,5,7]) :
      (smooth A B C D).factorization p =
      x.factorization p + (smooth a b c d).factorization p := by
    have eqn := congrArg (fun n : ℕ => n.factorization p) e
    simpa [Nat.factorization_mul upos.ne' (smooth_pos A B C D).ne',
      Nat.factorization_mul xpos.ne' (smooth_pos a b c d).ne',
      Finsupp.add_apply, hu p hp] using eqn
  have ea : A=x.factorization 2+a := by simpa [smooth_val] using hv 2 (by decide)
  have eb : B=x.factorization 3+b := by simpa [smooth_val] using hv 3 (by decide)
  have ec : C=x.factorization 5+c := by simpa [smooth_val] using hv 5 (by decide)
  have ed : D=x.factorization 7+d := by simpa [smooth_val] using hv 7 (by decide)
  refine ⟨x.factorization 2-x.factorization 5,by omega,x.factorization 3,by omega,
    x.factorization 7,by omega,ed,eb,by omega,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (smooth_pos a b c d)
  rw [←e,ea,eb,ec,ed]
  have q : x.factorization 2+a =
      (x.factorization 2-x.factorization 5)+x.factorization 5+a := by omega
  rw [q]
  unfold smooth
  rw [show 10=2*5 by decide, mul_pow]
  simp only [pow_add]
  ring

private structure Datum where
  u : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
private def arithmeticOK (s : ℕ) (v : Datum) : Prop :=
  0<v.u ∧ s.factorial = v.u*smooth v.a v.b v.c v.d ∧
  v.u%2≠0 ∧ v.u%3≠0 ∧ v.u%5≠0 ∧ v.u%7≠0
private instance (s : ℕ) (v : Datum) : Decidable (arithmeticOK s v) := by
  unfold arithmeticOK
  infer_instance
private def indexedPowers (P : ℕ → ℕ → Bool) (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | n+1,j,x => P j x && indexedPowers P r n (j+1) (x*r)
private theorem indexedPowers_ok {P : ℕ → ℕ → Bool} {r n j m : ℕ}
    (h : indexedPowers P r n j m=true) (i : ℕ) (hi : i<n) : P (j+i) (m*r^i)=true := by
  induction n generalizing j m i with
  | zero => omega
  | succ n ih =>
    obtain ⟨head,tail⟩:=Bool.and_eq_true_iff.mp h
    cases i with
    | zero => simpa using head
    | succ i =>
      have t:=ih tail i (by omega)
      simpa only [pow_succ',Nat.mul_assoc,show j+1+i=j+(i+1) by omega] using t
private def tightCheck (s : ℕ) (v : Datum) (k : ℕ) : Bool :=
  let d := v.d-k
  let low := v.b-(s/3+d)
  let high := v.b-2*d
  let u := ones 96
  indexedPowers (fun j z => bcdRow (32763*u) (32768*u) (65536^96) s
      ((v.a-v.c)-((v.b-j)+d)+1) (packDigits 96 z)) 3
      (high+1-low) low (v.u*7^k*3^low)
private theorem tight_ok {s : ℕ} {v : Datum} {i j k : ℕ} (h : tightCheck s v k = true)
    {b d : ℕ} (eb : v.b=j+b) (ed : v.d=k+d)
    (h₂ : 2*d≤b) (h₃ : 3*b ≤ s+3*d) (hᵢ : i≤(v.a-v.c)-(b+d)) :
    s < (Nat.digits 10 (v.u*2^i*3^j*7^k)).sum := by
  let lo := v.b-(s/3+(v.d-k))
  let hi := v.b-2*(v.d-k)
  have low : lo≤j := by dsimp [lo]; omega
  have high : j≤hi := by dsimp [hi]; omega
  have hr := indexedPowers_ok h (j-lo) (by change j-lo < hi+1-lo; omega)
  change bcdRow _ _ _ _ _ (packDigits 96 ((v.u*7^k*3^lo)*3^(j-lo)))=true at hr
  have e₁ : (v.u*7^k*3^lo)*3^(j-lo)=v.u*7^k*3^j := by
    rw [Nat.mul_assoc,←pow_add,show lo+(j-lo)=j by omega]
  rw [e₁] at hr
  have hh : lo+(j-lo)=j := by omega
  change bcdRow _ _ _ _ ((v.a-v.c)-((v.b-(lo+(j-lo)))+(v.d-k))+1) _=true at hr
  rw [hh] at hr
  have st := bcdRow_ok 96 s _ _ i hr (by omega)
  have en : (v.u*7^k*3^j)*2^i=v.u*2^i*3^j*7^k := by ring
  rwa [en] at st

private def Verified (s : ℕ) : Prop := ∃ v : Datum, arithmeticOK s v ∧
    ∀ k≤v.d, tightCheck s v k = true
private theorem verified_shape {s : ℕ} (h : Verified s) {x a b c d : ℕ}
    (xpos : 0<x) (e : s.factorial=x*smooth a b c d) (hca : b+d+c≤a) (h₂ : 2*d≤b) (h₃ : 3*b ≤ s+3*d)
    (ht : x.factorization 5≤x.factorization 2) :
    ∃ m, x=10^(x.factorization 5)*m ∧ s < (Nat.digits 10 m).sum := by
  obtain ⟨v,⟨upos,hh,u2,u3,u5,u7⟩,chk⟩ := h
  have hu : ∀ p∈[2,3,5,7], v.u.factorization p=0 := by
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have dz := Nat.mod_eq_zero_of_dvd hd
    simp at hp
    rcases hp with rfl|rfl|rfl|rfl <;> contradiction
  obtain ⟨i,hi,j,hj,k,hk,ed,eb,et,ex⟩ := strip_core upos xpos hu (hh.symm.trans e) (by omega) ht
  exact ⟨_,ex,tight_ok (chk k hk) eb ed h₂ h₃ (by omega)⟩

private theorem solve_target
    (allData : ∀ s : ℕ, 54 ≤ s → s < 269 → 9 ∣ s → Verified s) : finite_profile := by
  intro L _ hD lo hi nine
  dsimp only
  intro _ pv _ eqL
  let C := L.sum.factorial / (L.map Nat.factorial).prod
  change C.factorization 5≤C.factorization 2 at pv
  change ((Nat.digits 10 C).filter (·≠0)).mergeSort (fun a b => decide (a≤b))=L at eqL
  obtain ⟨a,b,c,d,he,ha,h₂,h₃⟩ := denominator L (fun z hz => (hD z hz).2)
  obtain ⟨q,hq⟩ := factor_decomp L
  have qq : C=q := by dsimp [C]; rw [hq,Nat.mul_div_cancel _ (den_pos _)]
  have fc : L.sum.factorial=C*smooth a b c d := by rw [qq,←he]; exact hq
  have cp : 0<C := coef_pos L
  obtain ⟨m,em,strict⟩ := verified_shape (allData _ lo hi nine) cp fc ha h₂ h₃ pv
  have mp : 0 < m := by
    by_contra! h
    have z : m=0 := by omega
    simp [z] at em
    omega
  have sorted : ((Nat.digits 10 C).filter (·≠0)).sum=L.sum := by
    have p : (((Nat.digits 10 C).filter (·≠0)).mergeSort (fun a b => decide (a≤b))).Perm
        ((Nat.digits 10 C).filter (·≠0)) := List.mergeSort_perm _ _
    rw [eqL] at p
    exact p.sum_eq.symm
  rw [em,trim_scale m _ mp] at sorted
  rw [(trim_facts _).1] at sorted
  omega


private def data54 : Datum := ⟨57311429831986656627653300663,50,26,12,8⟩
private def data63 : Datum := ⟨38755118403359935836634636327223367067,57,30,14,10⟩
private def data72 : Datum := ⟨10308014347160563887707360266525938864241282447,70,34,16,11⟩
private def data81 : Datum := ⟨5976078976620996854197310681087091085316459629921108121,78,40,19,12⟩
private def data90 : Datum := ⟨422062088853116168142812609746346559625588067739109661786787800423,86,44,21,13⟩
private def data99 : Datum := ⟨3727563963203528734471625607607682735116468078969559831252042330976471597997,95,48,22,16⟩
private def data108 : Datum := ⟨48599927783977084745202116579984251869787605869847801064716324314486159380659260295181,104,53,25,17⟩
private def data117 : Datum := ⟨40138187904945022569361411526503377568809749312017956687515865526769311260879781674437705959113811,112,57,27,18⟩
private def data126 : Datum := ⟨377676054667717758117615844178154601332736351631747121497293045691836738419546031851239704677042325753233683,120,61,31,20⟩
private def data135 : Datum := ⟨49184398433278942932661718834945579822906700698155948610097542132397007878784190060276032208206921481725605116450533067,131,66,33,21⟩
private def data144 : Datum := ⟨174755854067206241686416773798993309547230413350554709195758976073944538704926103267685875971707346456465610573906173318910405574961,142,70,34,22⟩
private def data153 : Datum := ⟨99476398403782748467630946759195145777005259207943182268360530594779375471023027664067623494660093921915675952527774053708045018397916026392913,149,74,37,24⟩
private def data162 : Datum := ⟨6667272929450936021319460706256373918713146936735086232763752787576583302391444591822699372122853120550592737264758326559498579918026429018820189095466553,159,80,39,26⟩
private def data171 : Datum := ⟨370848195717597461685238405747857710347196307772640263469613112733676574342182297376246479338615956043888850341868587130601353117751540605184218444525663316726931320423,166,84,41,27⟩
private def data180 : Datum := ⟨827173212124952020483436516729399272848193587493297472380676562629241916956326422069042292483785324742732088256938491050265021422710222590520427192139238217274856179333285460359647,176,88,44,28⟩
private def data189 : Datum := ⟨27528271442640880318529913763914526827017775655986028869982643681575678176731921421234963593255827068608858762997986974036580754955535308700070196089173157517457368202824918284901739730997188259,183,93,45,30⟩
private def data198 : Datum := ⟨52686241362122823449824598392156303963394123797467732436402164132086999008912608448813123031910692957156678562612686100947063080953067301317309236935125315674968913225806799822756962948150213217395442225101,194,97,47,32⟩
private def data207 : Datum := ⟨3397365769626595697324959128768912062576060245326803612453936850808459272557200414188803916133877005079204681767486373248271875574611396026319527156116388854239659801555870554424967777201497429713661814499403101249427001,201,101,50,33⟩
private def data216 : Datum := ⟨33721031587453562678667616546070510681029213504233830998593101622970891832183795637750137928361864467089449699299618290459333431664310281158862424167967268409684771692667196074046095625379133552902161219905625281256748658442914678581,212,106,52,34⟩
private def data225 : Datum := ⟨166841255715857381981841207761484201586334917758783309150469988230945398486305202669753388838604784057096345013448757818005124815507257716668140105438851948340426973890049282996871349039962969813015016604753479268985466983354293846718778731220387,221,110,55,36⟩
private def data234 : Datum := ⟨413823001381858707777670668171570386477986294194031333254883288629934796400164920088674629796725071185608737875584617884255982460165150056622069853854680850388846959098133917389554746903011275154757723053672149292133708049063950012363173399736612516545196392651,229,114,56,37⟩
private def data243 : Datum := ⟨10740903687435119300822163025229612381801275602454825742507197755014401463531506277696633955768566851445261591052535159152180728580495226866527196149215280480272522427363756515596521561156810119430369078682696251674194446884204169776360485241588790543179361813352005748133231,237,121,58,38⟩
private def data252 : Datum := ⟨4285139602008135036272580404548454881000579174444793789680841336833398085717781606967948095964189976758302366994663498589323235348444909964852040358451075243905963900056681516477337529346941974959037873742170643731039386437011852094608704784202348054368887205928529966915674252207873411,246,125,62,41⟩
private def data261 : Datum := ⟨360813510970787746463943383785377655909682212491945127632521490398658077954317506633094563321556261977125602012710723712024411758286040994654592257567126393205088910656023980518267499225747578625377339403027923470769297708186992279328214637174706729920334509312920853015988916303871527778954080998503,258,129,64,42⟩
-- Each case checks the prime factorization of s! and one finite slice per
-- power of seven. The base-65536 digit packing updates a whole row by doubling.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_data (s : ℕ) (hs : 54 ≤ s) (ht : s < 269) (hn : 9 ∣ s) : Verified s := by
  obtain ⟨q,rfl⟩ := hn
  have lo : 6 ≤ q := by omega
  have hi : q ≤ 29 := by omega
  interval_cases q
  · refine ⟨data54,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 8 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data63,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 10 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data72,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 11 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data81,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 12 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data90,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 13 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data99,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 16 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data108,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 17 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data117,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 18 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data126,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 20 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data135,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 21 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data144,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 22 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data153,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 24 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data162,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 26 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data171,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 27 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data180,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 28 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data189,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 30 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data198,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 32 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data207,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 33 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data216,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 34 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data225,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 36 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data234,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 37 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data243,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 38 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data252,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 41 at hk
    interval_cases k <;> decide +kernel
  · refine ⟨data261,by decide +kernel,?_⟩
    intro k hk
    change k ≤ 42 at hk
    interval_cases k <;> decide +kernel

private theorem exact_finite : finite_profile := solve_target all_data
end SmoothBox
private theorem cofactor_ends (C : ℕ) (hc : 0<C) (hv : C.factorization 5 ≤ C.factorization 2) :
    let M:=C/10^(C.factorization 5)
    (C.factorization 5=C.factorization 2 → M%10∈[1,3,7,9]) ∧
    (C.factorization 5<C.factorization 2 → M%10∈[2,4,6,8]) := by
  let t := C.factorization 5
  have hd2 : 2^t ∣ C := (Nat.prime_two.pow_dvd_iff_le_factorization hc.ne').2 hv
  have hd5 : 5^t ∣ C := ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization hc.ne').2 le_rfl
  have h10 : 10^t ∣ C := by
    change (2*5)^t ∣ C
    rw [mul_pow]
    exact (((by decide : Nat.Coprime 2 5).pow_left t).pow_right t).mul_dvd_of_dvd_of_dvd hd2 hd5
  obtain ⟨m,hm⟩ := h10
  have mp : 0 < m := by
    by_contra! z
    have h : m=0 := by omega
    simp [h] at hm
    omega
  have div : C/10^t=m := by
    conv_lhs => rw [hm]
    exact Nat.mul_div_cancel_left _ (by positivity)
  have val2 : C.factorization 2=t+m.factorization 2 := by
    conv_lhs => rw [hm,Nat.factorization_mul (by positivity) mp.ne',Nat.factorization_pow]
    simp [Finsupp.add_apply,Finsupp.smul_apply,show (10:ℕ).factorization 2=1 by decide +kernel]
  have val5 : C.factorization 5=t+m.factorization 5 := by
    conv_lhs => rw [hm,Nat.factorization_mul (by positivity) mp.ne',Nat.factorization_pow]
    simp [Finsupp.add_apply,Finsupp.smul_apply,show (10:ℕ).factorization 5=1 by decide +kernel]
  have n5 : ¬5∣m := by
    intro hd
    have h := (show Nat.Prime 5 by decide).factorization_pos_of_dvd mp.ne' hd
    change t=t+m.factorization 5 at val5
    omega
  change (_ → C/10^t%10∈[1,3,7,9]) ∧ (_ → C/10^t%10∈[2,4,6,8])
  rw [div]
  constructor
  · intro he
    have n2 : ¬2∣m := by
      intro h
      have z:=Nat.prime_two.factorization_pos_of_dvd mp.ne' h
      change t=_ at he
      omega
    simp
    omega
  · intro he
    have yes2 : 2∣m := Nat.dvd_of_factorization_pos (by change t<_ at he; omega)
    simp
    omega
theorem main : H1 → H2 → OMA.R_oeis_a384955_R1.H1 := by
  intro odd_tail even_tail
  apply derive_parent SmoothBox.exact_finite
  intro L sorted digits large nine
  dsimp only
  intro hv order growth zeros
  let C := L.sum.factorial / (L.map Nat.factorial).prod
  have pos : 0<C := coef_pos L
  change C.factorization 5≤C.factorization 2 at order
  obtain ⟨odd,even⟩ := cofactor_ends C pos order
  by_cases h : C.factorization 5=C.factorization 2
  · exact odd_tail L sorted digits large nine hv h (odd h) growth zeros
  · have hs : C.factorization 5<C.factorization 2 := lt_of_le_of_ne order h
    exact even_tail L sorted digits large nine hv hs (even hs) growth zeros
end Proof
end OMA.R_oeis_a384955_R1_H1_R1

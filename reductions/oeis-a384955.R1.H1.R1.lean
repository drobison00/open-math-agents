import OMAReductions.R_oeis_a384955_R1

/-!
A putative fixed point is determined by its multiset of nonzero digits. Its
multinomial coefficient is unchanged by permutations and zero insertions, and
stripping the coefficient's trailing zeros must recover the original cofactor.

Legendre's formula forces one factor of three for every 27 units of digit sum.
At digit sum at least 54 this implies the digit sum is a multiple of nine.
The factorial growth bound forces more than three quarters of the digit sum
in zero digits after stripping trailing zeros whenever the sum is at least 269.
The finite check excludes every remaining digit sum below 54. It groups
candidate denominators by digit multiplicity. Its digit separation argument follows the parent reduction.
-/
namespace OMA.R_oeis_a384955_R1_H1_R1
open OMA.S_oeis_a384955

/-- The remaining bounded digit sums are multiples of nine from 54 to 261. -/
def H1 : Prop := ∀ L : List ℕ, L.Pairwise (·≤·) → (∀ d ∈ L, 0<d ∧ d<10) →
    54 ≤ L.sum → L.sum < 269 → 9 ∣ L.sum →
    let C := L.sum.factorial / (L.map Nat.factorial).prod
    0 < C.factorization 5 → C.factorization 5 ≤ C.factorization 2 →
    let Z := (Nat.digits 10 (C/10^(C.factorization 5))).count 0
    L.sum.factorial < 10^(L.sum+L.sum/4+Z) →
    ((Nat.digits 10 C).filter (·≠0)).mergeSort (fun a b => decide (a≤b)) ≠ L

/-- Above the cutoff the cofactor's internal zeros outnumber three quarters of the digit sum. -/
def H2 : Prop := ∀ L : List ℕ, L.Pairwise (·≤·) → (∀ d ∈ L, 0<d ∧ d<10) →
    269 ≤ L.sum → 9 ∣ L.sum →
    let C := L.sum.factorial / (L.map Nat.factorial).prod
    0 < C.factorization 5 → C.factorization 5 ≤ C.factorization 2 →
    let Z := (Nat.digits 10 (C/10^(C.factorization 5))).count 0
    L.sum.factorial < 10^(L.sum+L.sum/4+Z) → L.sum < L.sum/4+Z →
    ((Nat.digits 10 C).filter (·≠0)).mergeSort (fun a b => decide (a≤b)) ≠ L

section Proof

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

theorem main : H1 → H2 → OMA.R_oeis_a384955_R1.H1 := by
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
end Proof
end OMA.R_oeis_a384955_R1_H1_R1


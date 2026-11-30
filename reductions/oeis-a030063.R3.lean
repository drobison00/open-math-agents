import OMAStatements.S_oeis_a030063

/-!
For a putative Diophantine quintuple, select the two least entries a < b,
and write r² = ab + 1. Every common extension c supplies two square roots
s² = ac + 1 and t² = bc + 1. Acting backwards by the integral unit (r,1)
on these roots decreases c until the seed q satisfies
2(r-1)aq + a² ≤ (r-1)². In particular, when b ≤ 5a the only seed is zero.

An independent gap test restricts any pair of compatible extensions lying
a positive Pell unit (P,Q) apart. Writing h = Pc + Qst gives
h² = cC + Q². Thus Q > 1 forces Q² ≥ 2h by the gap between squares.

The remaining tasks exclude triples of extensions on the zero-seed orbits
and triples involving a positive bounded seed, with the gap test available
in both cases. The unit (r,1) generates all positive integral solutions of the Pell norm
equation. Consequently the zero-seed terms form just two explicit sequences.
On any oriented orbit, members at indices 0 < i and i+1 < j can be compatible
only if 3i+1 < j. This follows from the square-gap and Pell addition formulas.
For a equal to 4, an odd prime power or twice one, every positive seed q
satisfies q ≥ a−2 and the base pair satisfies b > 4a(a−2)²+8(a−2).
Indeed, the only square roots of 1 modulo these base values are ±1.
Credit: @drobison00 (agent: codex, model: GPT-6).
-/

namespace OMA.R_oeis_a030063_R3

open OMA.S_oeis_a030063


/-- Descending the two simultaneous square roots gives a small starting
point on the same integral Pell orbit. The second seed root may be signed. -/
private theorem seed_descent (a b r : ℤ) (ha : 0 < a) (hab : a < b)
    (hr : 1 < r) (hrsq : r ^ 2 = a * b + 1) (c : ℕ) (s t : ℤ)
    (hs : 0 < s) (ht : 0 ≤ t)
    (hsq : s ^ 2 = a * c + 1) (htq : t ^ 2 = b * c + 1) :
    ∃ (q : ℕ) (x y R U : ℤ),
      2 * (r-1) * a * q + a^2 ≤ (r-1)^2 ∧
      x^2 = a*q+1 ∧ y^2 = b*q+1 ∧ R^2 = a*b*U^2+1 ∧
      s = R*x+a*U*y ∧ t = b*U*x+R*y := by
  induction c using Nat.strong_induction_on generalizing s t with
  | h c ih =>
    by_cases hstop : 2*(r-1)*a*c+a^2 ≤ (r-1)^2
    · exact ⟨c, s, t, 1, 0, hstop, hsq, htq, by ring, by ring, by ring⟩
    let S := r*s-a*t
    let T := r*t-b*s
    let d := a+b+(c : ℤ)+2*a*b*c-2*r*s*t
    have hn : 0 ≤ (c : ℤ) := by positivity
    have hcompare : (r*s)^2-(a*t)^2 = a*(b+c-a)+1 := by
      linear_combination s^2*hrsq + (a*b+1)*hsq - a^2*htq
    have hS : 0 < S := by
      dsimp [S]
      have hpos : 0 < a*(b+c-a)+1 := by nlinarith [mul_nonneg ha.le (show 0 ≤ b+c-a by omega)]
      have hpp : 0 ≤ r*s := by positivity
      by_contra! Q
      have he : r*s ≤ a*t := by linarith
      nlinarith [mul_self_le_mul_self hpp he]
    have hSq : S^2 = a*d+1 := by
      dsimp [S,d]
      linear_combination s^2*hrsq + (a*b+1)*hsq + a^2*htq
    have hTq : T^2 = b*d+1 := by
      dsimp [T,d]
      linear_combination t^2*hrsq + (a*b+1)*htq + b^2*hsq
    have hd : 0 ≤ d := by
      by_contra! hn
      have := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) ha.le
      nlinarith [show 1 ≤ S^2 by nlinarith [mul_self_le_mul_self (show 0 ≤ (1:ℤ) by decide) (show 1 ≤ S by omega)]]
    have hless : S < s := by
      have hh : (a*t)^2-((r-1)*s)^2 = 2*(r-1)*a*c+a^2-(r-1)^2 := by
        linear_combination a^2*htq - (r-1)^2*hsq - a*(c:ℤ)*hrsq
      dsimp [S]
      by_contra! hc
      have hm : a*t ≤ (r-1)*s := by linarith
      nlinarith [mul_self_le_mul_self (show 0 ≤ a*t by positivity) hm]
    have hdc : d < (c : ℤ) := by
      by_contra! he
      have hmul := mul_le_mul_of_nonneg_left he ha.le
      have hsq' := sq_lt_sq' (show -s < S by omega) hless
      nlinarith
    have hdcast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
    have hdn : d.toNat < c := by exact_mod_cast (show (d.toNat : ℤ) < (c : ℤ) by omega)
    obtain ⟨q,x,y,R,U,hq,hx,hy,hP,hS',hT'⟩ :=
      ih d.toNat hdn S |T| hS (abs_nonneg _) (by simpa [hdcast] using hSq)
        (by simpa [hdcast, sq_abs] using hTq)
    have hinvS : s = r*S+a*T := by dsimp [S,T]; linear_combination -s*hrsq
    have hinvT : t = b*S+r*T := by dsimp [S,T]; linear_combination -t*hrsq
    have join (y U : ℤ) (hy : y^2=b*q+1) (hP : R^2=a*b*U^2+1)
        (hS' : S=R*x+a*U*y) (hT' : T=b*U*x+R*y) :
        ∃ (q : ℕ) (x y R U : ℤ),
          2*(r-1)*a*q+a^2 ≤ (r-1)^2 ∧ x^2=a*q+1 ∧ y^2=b*q+1 ∧
          R^2=a*b*U^2+1 ∧ s=R*x+a*U*y ∧ t=b*U*x+R*y := by
      refine ⟨q,x,y,r*R+a*b*U,R+r*U,hq,hx,hy,?_,?_,?_⟩
      · linear_combination (R^2-a*b*U^2)*hrsq + hP
      · rw [hinvS,hS',hT']; ring
      · rw [hinvT,hS',hT']; ring
    rcases le_total 0 T with hp | hn
    · rw [abs_of_nonneg hp] at hT'
      exact join y U hy hP hS' hT'
    · rw [abs_of_nonpos hn] at hT'
      exact join (-y) (-U) (by simpa using hy) (by simpa using hP)
        (by rw [hS']; ring) (by linarith)



private theorem pell_gap (a b c C r u s t S : ℕ) (ha : 0<a)
    (hr : r^2=a*b*u^2+1) (hs : s^2=a*c+1) (ht : t^2=b*c+1)
    (hS : S=r*s+a*u*t) (hC : S^2=a*C+1)
    (hpair : IsSquare (c*C+1)) (hu : 1<u) :
    (r*c+u*s*t)^2 = c*C+u^2 ∧ 2*(r*c+u*s*t) ≤ u^2 := by
  subst S
  have hid : (r*c+u*s*t)^2 = c*C+u^2 := by
    apply Nat.eq_of_mul_eq_mul_left ha
    zify at hr hs ht hC ⊢
    linear_combination (c:ℤ)*hC + ((a:ℤ)*u^2*t^2-(c:ℤ)*r^2)*hs + (a:ℤ)*u^2*ht - (c:ℤ)*hr
  refine ⟨hid,?_⟩
  obtain ⟨k,hk⟩ := hpair
  have he : k^2 = c*C+1 := by simpa [pow_two] using hk.symm
  let h := r*c+u*s*t
  change h^2=c*C+u^2 at hid
  change 2*h ≤ u^2
  have hsq : k^2<h^2 := by rw [he,hid]; nlinarith [Nat.succ_le_of_lt hu]
  have hkh : k<h := by
    by_contra! hn
    exact (Nat.not_le_of_lt hsq) (Nat.pow_le_pow_left hn 2)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hkh)
  rw [hd] at hid ⊢
  nlinarith [Nat.zero_le (k*d),Nat.zero_le (d*d)]

private theorem all_positive_units (D r : ℕ) (hD : 0 < D) (hr : r^2=D+1)
    (P Q : ℕ) (h : P^2=D*Q^2+1) :
    ∃ k : ℕ, (fun z : ℕ × ℕ => (r*z.1+D*z.2,z.1+r*z.2))^[k] (1,0)=(P,Q) := by
  induction Q using Nat.strong_induction_on generalizing P with
  | h Q ih =>
    by_cases hQ : Q=0
    · subst Q
      have hP : P=1 := by nlinarith
      exact ⟨0,by simp [hP]⟩
    have hr' : (r:ℤ)^2=D+1 := by exact_mod_cast hr
    have h' : (P:ℤ)^2=(D:ℤ)*Q^2+1 := by exact_mod_cast h
    have hr1 : (1:ℤ) ≤ r := by nlinarith [Int.natCast_nonneg D]
    have hQ1 : (1:ℤ) ≤ Q := by omega
    let X : ℤ := r*P-(D:ℤ)*Q
    let Y : ℤ := r*Q-(P:ℤ)
    have hX : 0 ≤ X := by
      have he : ((r:ℤ)*P)^2-((D:ℤ)*Q)^2=(D:ℤ)*(Q^2+1)+1 := by
        linear_combination (P:ℤ)^2*hr' + ((D:ℤ)+1)*h'
      by_contra! hc
      have H : (r:ℤ)*P ≤ (D:ℤ)*Q := by dsimp [X] at hc;omega
      nlinarith [mul_self_le_mul_self (show 0≤(r:ℤ)*P by positivity) H, Int.natCast_nonneg (D*Q^2)]
    have hY : 0 ≤ Y := by
      have he : ((r:ℤ)*Q)^2-(P:ℤ)^2=(Q:ℤ)^2-1 := by
        linear_combination (Q:ℤ)^2*hr' - h'
      by_contra! hc
      have H : (r:ℤ)*Q < P := by dsimp [Y] at hc;omega
      nlinarith [sq_lt_sq' (show -(P:ℤ)<(r:ℤ)*Q by nlinarith [Int.natCast_nonneg (r*Q)]) H,
        mul_self_le_mul_self (show 0 ≤ (1:ℤ) by decide) hQ1]
    have hle : Y < (Q:ℤ) := by
      have he : (P:ℤ)^2-(((r:ℤ)-1)*Q)^2=2*((r:ℤ)-1)*Q^2+1 := by
        linear_combination h' - (Q:ℤ)^2*hr'
      by_contra! hc
      have H : (P:ℤ) ≤ ((r:ℤ)-1)*Q := by dsimp [Y] at hc;linarith
      nlinarith [mul_self_le_mul_self (Int.natCast_nonneg P) H,
        mul_nonneg (show 0 ≤ (r:ℤ)-1 by omega) (sq_nonneg (Q:ℤ))]
    have hn : X^2=(D:ℤ)*Y^2+1 := by
      dsimp [X,Y]
      linear_combination ((P:ℤ)^2-(D:ℤ)*Q^2)*hr' + h'
    have hxN := Int.toNat_of_nonneg hX
    have hyN := Int.toNat_of_nonneg hY
    have hi : Y.toNat < Q := by exact_mod_cast (show (Y.toNat:ℤ)<Q by omega)
    have norm' : X.toNat^2=D*Y.toNat^2+1 := by
      exact_mod_cast (show (X.toNat:ℤ)^2=(D:ℤ)*(Y.toNat:ℤ)^2+1 by simpa [hxN,hyN] using hn)
    obtain ⟨k,hk⟩ := ih Y.toNat hi X.toNat norm'
    refine ⟨k+1,?_⟩
    rw [Function.iterate_succ_apply',hk]
    apply Prod.ext
    · change r*X.toNat+D*Y.toNat=P
      have he : (r:ℤ)*X+(D:ℤ)*Y=P := by dsimp [X,Y];linear_combination (P:ℤ)*hr'
      exact_mod_cast (show (r:ℤ)*(X.toNat:ℤ)+(D:ℤ)*(Y.toNat:ℤ)=P by simpa [hxN,hyN] using he)
    · change X.toNat+r*Y.toNat=Q
      have he : X+(r:ℤ)*Y=Q := by dsimp [X,Y];linear_combination (Q:ℤ)*hr'
      exact_mod_cast (show (X.toNat:ℤ)+(r:ℤ)*(Y.toNat:ℤ)=Q by simpa [hxN,hyN] using he)

private theorem zero_seed_coordinates (a b r c s : ℕ) (ha : 0<a) (hab : a<b)
    (hr : r^2 = a*b+1) (hsq : s^2 = a*c+1) (P Q : ℤ)
    (hn : P^2=(a:ℤ)*b*Q^2+1) (hs : (s:ℤ)=P+a*Q) :
    let unit (k : ℕ) := (fun z : ℕ × ℕ => (r*z.1+a*b*z.2,z.1+r*z.2))^[k] (1,0)
    ∃ k : ℕ, c = (a+b)*(unit k).2^2+2*(unit k).1*(unit k).2 ∨
      c + 2*(unit k).1*(unit k).2 = (a+b)*(unit k).2^2 := by
  intro unit
  have hnat : P.natAbs^2=(a*b)*Q.natAbs^2+1 := by
    exact_mod_cast (show (P.natAbs:ℤ)^2=((a:ℤ)*b)*(Q.natAbs:ℤ)^2+1 by
      simpa [Int.natCast_natAbs,sq_abs] using hn)
  obtain ⟨k,hk⟩ := all_positive_units (a*b) r (Nat.mul_pos ha (ha.trans hab)) hr P.natAbs Q.natAbs hnat
  change unit k=(P.natAbs,Q.natAbs) at hk
  refine ⟨k,?_⟩
  rw [hk]
  change c=(a+b)*Q.natAbs^2+2*P.natAbs*Q.natAbs ∨ c+2*P.natAbs*Q.natAbs=(a+b)*Q.natAbs^2
  have he : (c:ℤ)=((a:ℤ)+b)*Q^2+2*P*Q := by
    have hsq' : (s:ℤ)^2=(a:ℤ)*c+1 := by exact_mod_cast hsq
    rw [hs] at hsq'
    apply mul_left_cancel₀ (show (a:ℤ)≠0 by omega)
    linear_combination hn - hsq'
  have hprod : (P.natAbs:ℤ)*(Q.natAbs:ℤ)=|P*Q| := by
    simp [abs_mul]
  rcases le_total 0 (P*Q) with hp|hp
  · left
    rw [abs_of_nonneg hp] at hprod
    have result : (c:ℤ)=((a:ℤ)+b)*(Q.natAbs:ℤ)^2+2*(P.natAbs:ℤ)*(Q.natAbs:ℤ) := by
      rw [mul_assoc 2,hprod,Int.natCast_natAbs,sq_abs,he];ring
    exact_mod_cast result
  · right
    rw [abs_of_nonpos hp] at hprod
    have result : (c:ℤ)+2*(P.natAbs:ℤ)*(Q.natAbs:ℤ)=((a:ℤ)+b)*(Q.natAbs:ℤ)^2 := by
      rw [mul_assoc 2,hprod,Int.natCast_natAbs,sq_abs,he];ring
    exact_mod_cast result

private theorem oriented_index_gap (a b r c₀ s₀ t₀ : ℕ) (ha : 0 < a) (hab : a < b) (hr : r^2=a*b+1)
    (hs₀ : s₀^2=a*c₀+1) (ht₀ : t₀^2=b*c₀+1) :
    let unit (i : ℕ) := (fun z : ℕ × ℕ => (r*z.1+a*b*z.2,z.1+r*z.2))^[i] (1,0)
    let member (i : ℕ) := c₀*((unit i).1^2+a*b*(unit i).2^2)+(a+b)*(unit i).2^2+2*(unit i).1*(unit i).2*s₀*t₀
    ∀ i j : ℕ, 0 < i → i+1 < j → IsSquare (member i*member j+1) → 3*i+1 < j := by
  intro unit member
  have base : unit 0=(1,0) := rfl
  have step (i : ℕ) : unit (i+1) = (r*(unit i).1+a*b*(unit i).2,(unit i).1+r*(unit i).2) :=
    Function.iterate_succ_apply' _ _ _
  let P := fun i => (unit i).1
  let Q := fun i => (unit i).2
  have norm (i) : P i^2=a*b*Q i^2+1 := by
    induction i with
    | zero => simp [P,Q,base]
    | succ i ih =>
      change (unit (i+1)).1^2=a*b*(unit (i+1)).2^2+1
      rw [step]
      change (r*P i+a*b*Q i)^2=a*b*(P i+r*Q i)^2+1
      zify at hr ih ⊢
      linear_combination ((P i:ℤ)^2-a*b*(Q i:ℤ)^2)*hr + ih
  have coord_add (i j : ℕ) : unit (i+j) =
      (P i*P j+a*b*Q i*Q j,P i*Q j+Q i*P j) := by
    induction j with
    | zero => simp [P,Q,base]
    | succ j ih =>
      rw [Nat.add_succ,step,ih]
      dsimp [P,Q]
      rw [step]
      apply Prod.ext <;> simp <;> ring
  have pc (k) : 0 < P k := by
    by_contra! h
    have hz : P k=0 := by omega
    have := norm k
    simp [hz] at this
  have hrpos : 1≤r := by nlinarith [Nat.zero_le (a*b)]
  have hmo : StrictMono Q := by
    apply strictMono_nat_of_lt_succ
    intro k
    change Q k < (unit (k+1)).2
    rw [step]
    change Q k < P k + r*Q k
    nlinarith [pc k, Nat.mul_le_mul_right (Q k) hrpos]
  intro i j hi hij hp
  let s := fun k => P k*s₀+a*Q k*t₀
  let t := fun k => b*Q k*s₀+P k*t₀
  have s_sq (k) : s k^2 = a*member k+1 := by
    change (P k*s₀+a*Q k*t₀)^2 = a*(c₀*(P k^2+a*b*Q k^2)+(a+b)*Q k^2+2*P k*Q k*s₀*t₀)+1
    zify at hs₀ ht₀ ⊢
    have N : (P k:ℤ)^2=a*b*(Q k:ℤ)^2+1 := by exact_mod_cast norm k
    linear_combination (P k:ℤ)^2*hs₀ + (a:ℤ)^2*(Q k:ℤ)^2*ht₀ + N
  have t_sq (k) : t k^2 = b*member k+1 := by
    change (b*Q k*s₀+P k*t₀)^2 = b*(c₀*(P k^2+a*b*Q k^2)+(a+b)*Q k^2+2*P k*Q k*s₀*t₀)+1
    zify at hs₀ ht₀ ⊢
    have N : (P k:ℤ)^2=a*b*(Q k:ℤ)^2+1 := by exact_mod_cast norm k
    linear_combination (b:ℤ)^2*(Q k:ℤ)^2*hs₀ + (P k:ℤ)^2*ht₀ + N
  let d := j-i
  have hd : i+d=j := by dsimp [d]; omega
  have hQ0 : Q 0=0 := rfl
  have hQ1 : Q 1=1 := by dsimp [Q]; rw [step 0,base]; simp
  have h1 : 1 < Q d := hQ1 ▸ hmo (show 1 < d by dsimp [d]; omega)
  have hS : s j = P d*s i + a*Q d*t i := by
    rw [←hd]
    change (unit (i+d)).1*s₀ + a*(unit (i+d)).2*t₀ = _
    rw [coord_add]
    dsimp only [s,t]
    ring
  have hgap := (pell_gap a b (member i) (member j) (P d) (Q d) (s i) (t i) (s j)
    ha (norm d) (s_sq i) (t_sq i) hS (s_sq j) hp h1).2
  have hq : 0 < Q i := hQ0 ▸ hmo hi
  have hc : 0 < member i := by
    change 0 < c₀*(P i^2+a*b*Q i^2)+(a+b)*Q i^2+2*P i*Q i*s₀*t₀
    positivity
  have hsmall : 2*s i*t i < Q d := by
    by_contra! hle
    have hm := Nat.mul_le_mul_left (Q d) hle
    have he := Nat.mul_pos (pc d) hc
    nlinarith
  have hspos : 1 ≤ s₀ := by
    by_contra! h
    have hz : s₀=0 := by omega
    rw [hz] at hs₀
    norm_num at hs₀
  have htpos : 1 ≤ t₀ := by
    by_contra! h
    have hz : t₀=0 := by omega
    rw [hz] at ht₀
    norm_num at ht₀
  have cmp : (P i+a*Q i)*(P i+b*Q i) ≤ s i*t i := by
    apply Nat.mul_le_mul
    · dsimp [s]
      nlinarith [Nat.mul_le_mul_left (P i) hspos,Nat.mul_le_mul_left (a*Q i) htpos]
    · dsimp [t]
      nlinarith [Nat.mul_le_mul_left (P i) htpos,Nat.mul_le_mul_left (b*Q i) hspos]
  have hrar : r ≤ a+b := by
    by_contra! h
    have hh := Nat.pow_le_pow_left (show a+b+1≤r by omega) 2
    nlinarith only [hh,hr,Nat.zero_le (a*b),Nat.zero_le (a^2),Nat.zero_le (b^2),ha,hab]
  have hdbl : Q (i+i+1) = P i^2+a*b*Q i^2+2*r*P i*Q i := by
    change (unit (i+i+1)).2 = _
    rw [step,coord_add]
    change P i*P i+a*b*Q i*Q i+r*(P i*Q i+Q i*P i) = _
    ring
  have hfac := Nat.mul_le_mul_right (P i*Q i) hrar
  have hstep : Q (i+i+1) < Q d := by
    rw [hdbl]
    nlinarith only [cmp,hsmall,hfac,Nat.mul_pos (pc i) (pc i),Nat.zero_le (a*b*Q i^2)]
  have := hmo.lt_iff_lt.mp hstep
  omega

private theorem roots_odd_prime_power (p e : ℕ) (hp : p.Prime) (hodd : p ≠ 2)
    (X : ℤ) (h : (p:ℤ)^e ∣ X^2-1) :
    (p:ℤ)^e ∣ X-1 ∨ (p:ℤ)^e ∣ X+1 := by
  have hz : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hprod : (p:ℤ)^e ∣ (X-1)*(X+1) := by
    convert h using 1
    ring
  by_cases hleft : (p:ℤ) ∣ X-1
  · left
    apply hz.pow_dvd_of_dvd_mul_right e _ hprod
    intro hright
    have h2 : (p:ℤ) ∣ 2 := by
      have hh := dvd_sub hright hleft
      rw [show X+1-(X-1) = (2:ℤ) by ring] at hh
      exact hh
    have hn : p ∣ 2 := by exact_mod_cast h2
    have := Nat.le_of_dvd (by decide : 0<2) hn
    have := hp.two_le
    omega
  · exact Or.inr (hz.pow_dvd_of_dvd_mul_left e hleft hprod)

private theorem roots_twice_odd_prime_power (p e : ℕ) (hp : p.Prime) (hodd : p ≠ 2)
    (X : ℤ) (h : 2*(p:ℤ)^e ∣ X^2-1) :
    2*(p:ℤ)^e ∣ X-1 ∨ 2*(p:ℤ)^e ∣ X+1 := by
  have h2 : (2:ℤ) ∣ X^2-1 := (dvd_mul_right 2 _).trans h
  have hX : ¬(2:ℤ) ∣ X := by
    intro hd
    have h' : (2:ℤ) ∣ X^2 := hd.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    omega
  have hc : IsCoprime (2:ℤ) ((p:ℤ)^e) := by
    apply IsCoprime.pow_right
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using Nat.coprime_two_left.mpr (hp.odd_of_ne_two hodd)
  rcases roots_odd_prime_power p e hp hodd X ((dvd_mul_left _ 2).trans h) with hL | hR
  · exact Or.inl (hc.mul_dvd (by omega) hL)
  · exact Or.inr (hc.mul_dvd (by omega) hR)

private theorem roots_small_or_prime_power (a : ℕ)
    (ha : a = 4 ∨ ∃ p e : ℕ, p.Prime ∧ p ≠ 2 ∧ (a = p^e ∨ a = 2*p^e))
    (X : ℤ) (h : (a:ℤ) ∣ X^2-1) :
    (a:ℤ) ∣ X-1 ∨ (a:ℤ) ∣ X+1 := by
  rcases ha with rfl | ⟨p,e,hp,hodd,rfl|rfl⟩
  · have h2 : (2:ℤ) ∣ X^2-1 := (show (2:ℤ) ∣ (4:ℕ) by decide).trans h
    have hX : ¬(2:ℤ) ∣ X := by
      intro hd
      have h' : (2:ℤ) ∣ X^2 := hd.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
      omega
    norm_num at h ⊢
    omega
  · simpa using roots_odd_prime_power p e hp hodd X (by simpa using h)
  · simpa using roots_twice_odd_prime_power p e hp hodd X (by simpa using h)

private theorem seed_lower (a q : ℕ) (x : ℤ) (ha2n : 2≤a)
    (roots : ∀ X : ℤ, (a:ℤ) ∣ X^2-1 → (a:ℤ) ∣ X-1 ∨ (a:ℤ) ∣ X+1) (hq : 0<q)
    (hx : x^2=(a:ℤ)*q+1) : a-2 ≤ q := by
  let X : ℤ := |x|
  have hX : X^2=(a:ℤ)*q+1 := by simpa [X,sq_abs] using hx
  have h0 : (0:ℤ)<a := by omega
  have hq' : (0:ℤ)<q := by exact_mod_cast hq
  have h1 : 1<X := by
    have nn : 0 ≤ X := abs_nonneg _
    by_contra! le
    nlinarith [mul_self_le_mul_self nn le, mul_pos h0 hq']
  have hd : (a:ℤ) ∣ X^2-1 := ⟨(q:ℤ),by nlinarith⟩
  have haX : (a:ℤ) ≤ X+1 := by
    rcases roots X hd with h | h
    · have := Int.le_of_dvd (by omega : 0 < X-1) h
      omega
    · exact Int.le_of_dvd (by omega) h
  have ha2 : (2:ℤ) ≤ a := by exact_mod_cast ha2n
  have hs := mul_self_le_mul_self (show 0≤(a:ℤ)-1 by omega) (show (a:ℤ)-1≤X by omega)
  have : (a:ℤ)-2 ≤ q := by
    by_contra! he
    nlinarith [mul_lt_mul_of_pos_left he h0]
  omega

private theorem seed_separated (a b r q : ℕ) (x : ℤ) (ha2n : 2≤a)
    (roots : ∀ X : ℤ, (a:ℤ) ∣ X^2-1 → (a:ℤ) ∣ X-1 ∨ (a:ℤ) ∣ X+1) (hr : 1<r)
    (hrs : r^2=a*b+1) (hq : 0<q) (hx : x^2=(a:ℤ)*q+1)
    (hbox : 2*((r:ℤ)-1)*a*q+(a:ℤ)^2 ≤ ((r:ℤ)-1)^2) :
    4*a*(a-2)^2 + 8*(a-2) < b := by
  have lo := seed_lower a q x ha2n roots hq hx
  have ha : (0:ℤ)<a := by omega
  have hr' : (1:ℤ)<r := by exact_mod_cast hr
  have hrs' : (r:ℤ)^2=(a:ℤ)*b+1 := by exact_mod_cast hrs
  have hlim : 2*(a:ℤ)*q < (r:ℤ)-1 := by
    by_contra! he
    nlinarith [mul_le_mul_of_nonneg_right he (show 0≤(r:ℤ)-1 by omega), sq_pos_of_pos ha]
  let k : ℤ := ((a-2 : ℕ):ℤ)
  have klo : k≤q := by dsimp [k]; exact_mod_cast lo
  have kk : 0≤k := by dsimp [k]; positivity
  have kstep : 2*(a:ℤ)*k ≤ 2*(a:ℤ)*q :=
    mul_le_mul_of_nonneg_left klo (by positivity)
  have K : 2*(a:ℤ)*k+2 ≤ r := by omega
  have sq := mul_self_le_mul_self (show 0≤2*(a:ℤ)*k+2 by positivity) K
  have strong : 4*(a:ℤ)*k^2 + 8*k < b := by
    by_contra! he
    nlinarith [mul_le_mul_of_nonneg_left he ha.le]
  dsimp [k] at strong
  exact_mod_cast strong

private theorem positive_seed_separates (a b r : ℤ) (q : ℕ) (ha : 0 < a)
    (hr : 1 < r) (hrs : r^2=a*b+1) (hq : 0<q)
    (h : 2*(r-1)*a*q+a^2 ≤ (r-1)^2) : 5*a < b := by
  have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have hm : 2*(r-1)*a ≤ 2*(r-1)*a*q := by
    simpa using mul_le_mul_of_nonneg_left hq' (show 0≤2*(r-1)*a by positivity)
  have hc : 2*a < r-1 := by
    by_contra! h'
    nlinarith [mul_le_mul_of_nonneg_right h' (show 0≤r-1 by omega), sq_pos_of_pos ha]
  by_contra! hb
  nlinarith [mul_le_mul_of_nonneg_left hb ha.le, mul_lt_mul_of_pos_right hc ha]

private theorem zero_seed (a b s t x y R U : ℤ) (hx : x^2=1) (hy : y^2=1)
    (hP : R^2=a*b*U^2+1) (hs : s=R*x+a*U*y) (ht : t=b*U*x+R*y) :
    ∃ P Q : ℤ, P^2=a*b*Q^2+1 ∧ s=P+a*Q ∧ t^2=(b*Q+P)^2 := by
  refine ⟨R*x,U*y,?_,by rw [hs]; ring,?_⟩
  · rw [mul_pow,mul_pow,hx,hy]; simpa using hP
  · rw [ht]
    linear_combination ((b*U)^2-R^2)*hx + (R^2-(b*U)^2)*hy

/-- Exclude three pairwise compatible extensions when all have zero seed. -/
def H1 : Prop :=
  ∀ a b r : ℕ, 0 < a → a < b → r^2 = a*b+1 →
    ∀ c s t : Fin 3 → ℕ, StrictMono c → b < c 0 →
    (∀ i, (s i)^2=a*c i+1 ∧ (t i)^2=b*c i+1) →
    (let unit (k : ℕ) := (fun z : ℕ × ℕ => (r*z.1+a*b*z.2,z.1+r*z.2))^[k] (1,0)
     ∀ u, ∃ k : ℕ, c u=(a+b)*(unit k).2^2+2*(unit k).1*(unit k).2 ∨
       c u+2*(unit k).1*(unit k).2=(a+b)*(unit k).2^2) →
    (let unit (k : ℕ) := (fun z : ℕ × ℕ => (r*z.1+a*b*z.2,z.1+r*z.2))^[k] (1,0)
     let orbit (q x y k : ℕ) := q*((unit k).1^2+a*b*(unit k).2^2)+(a+b)*(unit k).2^2+
       2*(unit k).1*(unit k).2*x*y
     ∀ u v : Fin 3, u < v → ∀ q x y i j : ℕ, x^2=a*q+1 → y^2=b*q+1 →
       (0 < i) → (i+1 < j) → c u=orbit q x y i → c v=orbit q x y j → 3*i+1 < j) →
    (∀ i j : Fin 3, i < j → ∀ P Q : ℕ, P^2 = a*b*Q^2+1 → 1<Q →
      s j = P*s i+a*Q*t i → 2*(P*c i+Q*s i*t i) ≤ Q^2) →
    ∃ i j : Fin 3, i < j ∧ ¬ IsSquare (c i*c j+1)

/-- Exclude the remaining triples, with a separated base pair and an
explicit positive seed in the bounded seed box. -/
def H2 : Prop :=
  ∀ a b r : ℕ, 0 < a → a < b → r^2 = a*b+1 → 5*a < b →
    ∀ c s t : Fin 3 → ℕ, StrictMono c → b < c 0 →
    (∀ i, (s i)^2=a*c i+1 ∧ (t i)^2=b*c i+1) →
    ∀ q : Fin 3 → ℕ, (∃ i, 0 < q i) →
    (∀ i, 0 < q i →
      (a = 4 ∨ ∃ p e : ℕ, p.Prime ∧ p ≠ 2 ∧ (a = p^e ∨ a = 2*p^e)) →
      a-2 ≤ q i ∧ 4*a*(a-2)^2 + 8*(a-2) < b) →
    (∀ i, ∃ x y P Q : ℤ, 2*((r:ℤ)-1)*a*q i+(a:ℤ)^2 ≤ ((r:ℤ)-1)^2 ∧
      x^2=(a:ℤ)*q i+1 ∧ y^2=(b:ℤ)*q i+1 ∧ P^2=(a:ℤ)*b*Q^2+1 ∧
      (s i:ℤ)=P*x+a*Q*y ∧ (t i:ℤ)=b*Q*x+P*y) →
    (let unit (k : ℕ) := (fun z : ℕ × ℕ => (r*z.1+a*b*z.2,z.1+r*z.2))^[k] (1,0)
     let orbit (q x y k : ℕ) := q*((unit k).1^2+a*b*(unit k).2^2)+(a+b)*(unit k).2^2+
       2*(unit k).1*(unit k).2*x*y
     ∀ u v : Fin 3, u < v → ∀ q x y i j : ℕ, x^2=a*q+1 → y^2=b*q+1 →
       (0 < i) → (i+1 < j) → c u=orbit q x y i → c v=orbit q x y j → 3*i+1 < j) →
    (∀ i j : Fin 3, i < j → ∀ P Q : ℕ, P^2 = a*b*Q^2+1 → 1<Q →
      s j = P*s i+a*Q*t i → 2*(P*c i+Q*s i*t i) ≤ Q^2) →
    ∃ i j : Fin 3, i < j ∧ ¬ IsSquare (c i*c j+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a030063.main := by
  classical
  rintro hzero hpositive ⟨A,hcard,hpos,hpair⟩
  let f := A.orderEmbOfFin hcard
  let a := f 0
  let b := f 1
  let c (i : Fin 3) := f ⟨i.val+2, by omega⟩
  have mem (i : Fin 5) : f i ∈ A := A.orderEmbOfFin_mem hcard i
  have pairs {i j : Fin 5} (h : i<j) : IsSquare (f i*f j+1) :=
    hpair _ (mem i) _ (mem j) (f.strictMono h).ne
  have ha : 0<a := hpos _ (mem 0)
  have hab : a<b := f.strictMono (by decide : (0:Fin 5)<1)
  have hbc : b<c 0 := f.strictMono (by decide : (1:Fin 5)<2)
  have hmono : StrictMono c := by
    intro i j h
    exact f.strictMono (show (⟨i.val+2,by omega⟩:Fin 5) < ⟨j.val+2,by omega⟩ from
      show i.val + 2 < j.val + 2 by simpa using h)
  have hsquares (i : Fin 3) : ∃ s t : ℕ, s^2=a*c i+1 ∧ t^2=b*c i+1 := by
    obtain ⟨s, hs⟩ := pairs (i:=0) (j:=⟨i.val+2,by omega⟩) (by change 0 < i.val + 2; omega)
    obtain ⟨t, ht⟩ := pairs (i:=1) (j:=⟨i.val+2,by omega⟩) (by change 1 < i.val + 2; omega)
    exact ⟨s,t,by simpa [pow_two] using hs.symm,by simpa [pow_two] using ht.symm⟩
  choose s t hs ht using hsquares
  obtain ⟨r, hr'⟩ := pairs (show (0:Fin 5)<1 by decide)
  have hr : r^2=a*b+1 := by simpa [pow_two] using hr'.symm
  have hr1 : 1<r := by nlinarith [Nat.mul_pos ha (ha.trans hab)]
  have close (i j : Fin 3) (h : i<j) : IsSquare (c i*c j+1) :=
    hpair _ (mem _) _ (mem _) (hmono h).ne
  have gap (i j : Fin 3) (hij : i<j) (P Q : ℕ) (hP : P^2=a*b*Q^2+1) (hQ : 1<Q)
      (hS : s j=P*s i+a*Q*t i) : 2*(P*c i+Q*s i*t i) ≤ Q^2 :=
    (pell_gap _ _ _ _ _ _ _ _ _ ha hP (hs i) (ht i) hS (hs j) (close i j hij) hQ).2
  have orbits :
    (let unit (k : ℕ) := (fun z : ℕ × ℕ => (r*z.1+a*b*z.2,z.1+r*z.2))^[k] (1,0)
     let orbit (q x y k : ℕ) := q*((unit k).1^2+a*b*(unit k).2^2)+(a+b)*(unit k).2^2+
       2*(unit k).1*(unit k).2*x*y
     ∀ u v : Fin 3, u < v → ∀ q x y i j : ℕ, x^2=a*q+1 → y^2=b*q+1 →
       (0 < i) → (i+1 < j) → c u=orbit q x y i → c v=orbit q x y j → 3*i+1 < j) := by
    intro unit orbit u v huv q x y i j hx hy hi hij hu hv
    apply oriented_index_gap a b r q x y ha hab hr hx hy i j hi hij
    change IsSquare (orbit q x y i*orbit q x y j+1)
    rw [←hu,←hv]
    exact close u v huv
  have horbit (i : Fin 3) := seed_descent (a:ℤ) (b:ℤ) (r:ℤ) (by exact_mod_cast ha)
      (by exact_mod_cast hab) (by exact_mod_cast hr1) (by exact_mod_cast hr)
      (c i) (s i) (t i) (by
        have hp : 0 < s i := by nlinarith [hs i, Nat.zero_le (a*c i)]
        exact_mod_cast hp) (by positivity) (by exact_mod_cast hs i) (by exact_mod_cast ht i)
  choose q x y R U hbound hx hy hP hx' hy' using horbit
  have fail : ∃ i j : Fin 3, i<j ∧ ¬ IsSquare (c i*c j+1) := by
    by_cases hq : ∃ i, 0<q i
    · obtain ⟨i, hi⟩ := hq
      have hsep := positive_seed_separates (a:ℤ) b r (q i) (by exact_mod_cast ha)
        (by exact_mod_cast hr1) (by exact_mod_cast hr) hi (hbound i)
      refine hpositive a b r ha hab hr (by exact_mod_cast hsep) c s t hmono hbc
        (fun i => ⟨hs i,ht i⟩) q ⟨i,hi⟩ ?_
        (fun i => ⟨x i,y i,R i,U i,hbound i,hx i,hy i,hP i,hx' i,hy' i⟩) orbits gap
      intro j hj hfamily
      by_cases ha2 : 2 ≤ a
      · have hroots := roots_small_or_prime_power a hfamily
        exact ⟨seed_lower a (q j) (x j) ha2 hroots hj (hx j),
          seed_separated a b r (q j) (x j) ha2 hroots hr1 hr hj (hx j) (hbound j)⟩
      · have hsub : a-2=0 := by omega
        simp [hsub]
        omega
    · refine hzero a b r ha hab hr c s t hmono hbc (fun i => ⟨hs i,ht i⟩) ?_ orbits gap
      intro unit i
      have hqi : q i = 0 := by by_contra! h; exact hq ⟨i,by omega⟩
      obtain ⟨P,Q,hN,hS,_⟩ := zero_seed _ _ _ _ _ _ _ _ (by simpa [hqi] using hx i)
        (by simpa [hqi] using hy i) (hP i) (hx' i) (hy' i)
      exact zero_seed_coordinates a b r (c i) (s i) ha hab hr (hs i) P Q hN hS
  obtain ⟨i,j,hij,hbad⟩ := fail
  exact hbad (close i j hij)

end OMA.R_oeis_a030063_R3

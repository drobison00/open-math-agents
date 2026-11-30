import OMAReductions.R_oeis_a008848_R1

/-!
If the square divisor sum is a power of the odd prime q, every prime-power
component is a repunit in the same prime q. Its length is an odd prime and
equals the multiplicative order of its base modulo q. The two residuals
are the single-base square-repunit equation and the simultaneous repunit
power equations for distinct prime bases. Square repunits of prime lengths
3, 5, 7, 11, and 13 give only the base-three, length-five example. For
lengths 5 through 13 the square-root bounds use explicit integer
polynomials and finite kernel checks below the corresponding base cutoffs.
The common prime eleven forces every base to be three, excluding it from
the distinct-base equations.
-/
namespace OMA.R_oeis_a008848_R1_H2_R1
open Finset ArithmeticFunction

/-- The unresolved square repunit equation in one odd prime base. -/
def H1 : Prop := ∀ p q r k : ℕ, p.Prime → 3≤p → q.Prime → Odd q →
    r.Prime → 17≤r → orderOf (p:ZMod q)=r → r∣q-1 → 0<k →
    (∑ i ∈ range r,p^i) ≠ q^(2*k)

/-- Distinct prime bases with repunits that are powers of a common prime. -/
def H2 : Prop := ∀ (S : Finset ℕ) (q : ℕ) (r t : ℕ → ℕ),
    2≤S.card → q.Prime → Odd q → q≠11 → Even (∑ p∈S,t p) →
    (∀ p∈S, p.Prime ∧ (r p).Prime ∧ Odd (r p) ∧
      orderOf (p:ZMod q)=r p ∧ r p∣q-1 ∧ 0<t p ∧
      (∑ i ∈ range (r p),p^i)=q^(t p) ∧
      (p=2 → Odd (t p) ∧ q%8=7) ∧
      (Even (t p) → 17≤r p)) →
    ∏ p∈S,p^(r p-1)=400

section Proof

private def geom (p n : ℕ) := ∑ i ∈ range n, p^i
private theorem geom_add (p m n : ℕ) :
    geom p (m+n) = geom p m + p^m*geom p n := by
  simp [geom,sum_range_add,pow_add,mul_sum]
private theorem geom_mul (p m n : ℕ) :
    geom p (m*n)=geom p m*geom (p^m) n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [Nat.mul_succ,geom_add,ih]
    simp only [geom,sum_range_succ,pow_mul]
    ring
private theorem one_lt_geom (p k : ℕ) (hp : 1<p) (hk : 1<k) : 1<geom p k := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 2≤k by omega)
  rw [hj,geom_add]
  have v : geom p 2=1+p := by simp [geom,sum_range_succ]
  rw [v]
  omega
private theorem q_dvd_geom {q p k A : ℕ} (hq : q.Prime) (hp : 1<p) (hk : 1<k)
    (h : geom p k ∣ q^A) : q ∣ geom p k := by
  obtain ⟨z,-,hz⟩ := (Nat.dvd_prime_pow hq).1 h
  have gt:=one_lt_geom p k hp hk
  cases z with
  | zero => simp [hz] at gt
  | succ z => rw [hz,pow_succ]; exact dvd_mul_left _ _
private theorem pow_mod {q p k : ℕ} (hd : q ∣ geom p k) : (p : ZMod q)^k=1 := by
  have z : (∑ i ∈ range k,(p: ZMod q)^i)=0 := by
    simpa [geom,Nat.cast_sum] using (ZMod.natCast_eq_zero_iff _ _).2 hd
  have t:=geom_sum_mul (p:ZMod q) k
  rw [z,zero_mul] at t
  exact sub_eq_zero.mp t.symm
private theorem base_one_dvd {q p k : ℕ} (h : (p:ZMod q)=1) (hd : q∣geom p k) : q∣k := by
  apply (ZMod.natCast_eq_zero_iff _ _).1
  simpa [geom,Nat.cast_sum,h] using (ZMod.natCast_eq_zero_iff _ _).2 hd
private theorem index_order {q p L A : ℕ} (hq : q.Prime) (hp : 1<p)
    (hl : 1<L) (hfac : geom p L∣q^A)
    (exception : q∣p-1 → geom p q∣q^A → False) :
    L.Prime ∧ orderOf (p : ZMod q)=L ∧ L∣q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hL := q_dvd_geom hq hp hl hfac
  have powL := pow_mod hL
  have qn : ¬q∣L := by
    rintro ⟨s,hs⟩
    have f : geom p q∣q^A := (show geom p q∣geom p L by rw [hs,geom_mul]; exact dvd_mul_right _ _).trans hfac
    have f' := q_dvd_geom hq hp hq.one_lt f
    have one : (p:ZMod q)=1 := (ZMod.pow_card (p:ZMod q)).symm.trans (pow_mod f')
    apply exception _ f
    apply (ZMod.natCast_eq_zero_iff _ _).1
    rw [Nat.cast_sub (show 1≤p by omega),one]
    simp
  have prime : L.Prime := by
    refine Nat.prime_def_lt'.2 ⟨by omega,?_⟩
    intro m hm hml hmd
    obtain ⟨n,hn⟩:=hmd
    have n2 : 1<n := by by_contra! h; interval_cases n <;> simp_all
    have factor : geom p L=geom p m*geom (p^m) n := by rw [hn,geom_mul]
    have left : geom p m∣q^A := (show geom p m∣geom p L by rw [factor]; exact dvd_mul_right _ _).trans hfac
    have right : geom (p^m) n∣q^A := (show geom (p^m) n∣geom p L by rw [factor]; exact dvd_mul_left _ _).trans hfac
    have lq:=q_dvd_geom hq hp (by omega) left
    have rq:=q_dvd_geom hq (one_lt_pow₀ hp (by omega)) n2 right
    have z : ((p^m:ℕ):ZMod q)=1 := by simpa using pow_mod lq
    have qdn:=base_one_dvd z rq
    exact qn (hn ▸ dvd_mul_of_dvd_right qdn m)
  have p1 : (p:ZMod q)≠1 := fun he=>qn (base_one_dvd he hL)
  have orn : orderOf (p:ZMod q)=L := by
    refine (prime.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one powL)).resolve_left ?_
    simpa [orderOf_eq_one_iff] using p1
  have p0 : (p:ZMod q)≠0 := by
    intro z
    simp [z,zero_pow (by omega : L≠0)] at powL
  exact ⟨prime,orn,orn ▸ ZMod.orderOf_dvd_card_sub_one p0⟩



private theorem geom_prime_exception (p q A : ℕ) (hp : 2 ≤ p) (hq : q.Prime) (hodd : Odd q)
    (hd : q ∣ p-1) (hpow : (∑ i ∈ range q, p^i) ∣ q^A) : False := by
  let G := ∑ i ∈ range q, p^i
  obtain ⟨b,hb⟩ := hd
  have hpz : (1:ℤ)+q*b=p := by exact_mod_cast (show 1+q*b=p by omega)
  have hgeom := odd_sq_dvd_geom_sum₂_sub (1:ℤ) (b:ℤ) hodd
  have hGz : (q:ℤ)^2 ∣ (G:ℤ)-q := by
    simpa [G,hpz] using hgeom
  have hlarge : q<G := by
    have small := Finset.sum_lt_sum (s:=range q) (f:=fun _ => (1:ℕ)) (g:=fun i => p^i)
      (fun i _ => Nat.one_le_pow _ _ (by omega))
      ⟨1,Finset.mem_range.mpr hq.one_lt,by simpa using (show 1<p by omega)⟩
    simpa [G] using small
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hq).mp hpow
  change G=q^k at hk
  have hk2 : 2≤k := by
    by_contra! h
    interval_cases k <;> simp_all
  have d2 : q^2 ∣ G := hk ▸ Nat.pow_dvd_pow q hk2
  have hcast : (q:ℤ)^2 ∣ (G:ℤ) := by exact_mod_cast d2
  have dq : (q:ℤ)^2 ∣ (q:ℤ) := by simpa using dvd_sub hcast hGz
  have dq' : q^2 ∣ q := by exact_mod_cast dq
  have le := Nat.le_of_dvd hq.pos dq'
  nlinarith [hq.two_le]

private theorem even_power_square {a t : ℕ} (h : Even t) : IsSquare (a^t) := by
  obtain ⟨k,hk⟩:=h
  exact ⟨a^k,by rw [hk,pow_add]⟩
private theorem length_three_not_square (p : ℕ) (hp : 1<p) : ¬ IsSquare (geom p 3) := by
  rintro ⟨k,hk⟩
  have form : geom p 3=1+p+p^2 := by simp [geom,sum_range_succ]
  rw [form] at hk
  by_cases h : k≤p
  · nlinarith [Nat.mul_self_le_mul_self h]
  · have h' : p+1≤k := by omega
    nlinarith [Nat.mul_self_le_mul_self h']
private theorem base_two_mod {r q t : ℕ} (hr : 3≤r) (hq : Odd q)
    (eqn : geom 2 r=q^t) : Odd t ∧ q%8=7 := by
  have hsum := geom_sum_mul_add (1:ℕ) r
  change geom 2 r*1+1=2^r at hsum
  have d8 : 8∣2^r := Nat.pow_dvd_pow 2 hr
  have seven : q^t%8=7 := by rw [←eqn]; omega
  have qsq : q^2%8=1 := by
    have qo : q%2=1 := Nat.odd_iff.mp hq
    have eq : q^2%8=(q%8)^2%8 := (Nat.pow_mod q 2 8)
    have table : ∀ v : Fin 8, v.val%2=1 → v.val^2%8=1 := by decide +kernel
    rw [eq]
    apply table ⟨q%8,Nat.mod_lt _ (by decide)⟩
    change (q%8)%2=1
    simpa [Nat.mod_mod_of_dvd q (by decide : 2∣8)] using qo
  have evenMod {n:ℕ} (h : Even n) : q^n%8=1 := by
    obtain ⟨k,hk⟩:=h
    rw [show n=2*k by omega,pow_mul,Nat.pow_mod,qsq]
    simp
  have odd : Odd t := by
    rcases Nat.even_or_odd t with e|o
    · have tm:=evenMod e; omega
    · exact o
  obtain ⟨k,hk⟩:=odd
  have even : Even (2*k) := ⟨k,by omega⟩
  refine ⟨⟨k,hk⟩,?_⟩
  rw [hk,pow_succ,Nat.mul_mod,evenMod even] at seven
  simpa using seven

private theorem eleven_five_even (p t : ℕ) (o : Odd p) (e : geom p 5=11^t) : Even t := by
  have hmod : p%4=1 ∨ p%4=3 := by
    have h := Nat.odd_iff.mp o
    omega
  have hcast (k : ℕ) (hk : p%4=k) (hl : k<4) : (p:ZMod 4)=(k:ℕ) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).2 (hk.trans (Nat.mod_eq_of_lt hl).symm)
  have rem : (geom p 5:ZMod 4)=1 := by
    rcases hmod with h|h
    · have u : (p:ZMod 4)=1 := by simpa using hcast 1 h (by decide)
      simp [geom,Finset.sum_range_succ,u]
      decide
    · have u : (p:ZMod 4)=3 := by simpa using hcast 3 h (by decide)
      simp [geom,Finset.sum_range_succ,u]
      decide
  rcases Nat.even_or_odd t with he|ho
  · exact he
  · obtain ⟨k,hk⟩:=ho
    have ne : (3:ZMod 4)≠1 := by decide
    exfalso
    apply ne
    rw [e,Nat.cast_pow] at rem
    change (11:ZMod 4)^t=1 at rem
    rw [hk,pow_succ,pow_mul,show (11:ZMod 4)^2=1 by decide,one_pow,one_mul] at rem
    exact (show (3:ZMod 4)=11 by decide).trans rem
private theorem length_of_eleven {r : ℕ} (hp : r.Prime) (ho : Odd r) (h : r∣11-1) : r=5 := by
  have table : ∀ z : Fin 11, z.val.Prime → Odd z.val → z.val∣10 → z.val=5 := by decide +kernel
  exact table ⟨r,by have b:=Nat.le_of_dvd (by decide : 0<10) h; omega⟩ hp ho h
private theorem five_exception_modulus {q t : ℕ} (hq : q.Prime) (ht : 0<t)
    (e : geom 3 5=q^t) : q=11 := by
  have prime11 : Nat.Prime 11 := by decide
  have fromGeom : q∣geom 3 5 := by rw [e]; exact dvd_pow_self q ht.ne'
  have toEleven : q∣11^2 := by exact (show geom 3 5=11^2 by decide) ▸ fromGeom
  exact (prime11.eq_one_or_self_of_dvd _ (hq.dvd_of_dvd_pow toEleven)).resolve_left hq.ne_one

open ArithmeticFunction
private theorem square_even (x : ℕ) (hx : 0<x) (hs : IsSquare x) (p : ℕ) : Even (x.factorization p) := by
  obtain ⟨w,hw⟩ := hs
  have wn : w≠0 := by rintro rfl; simp at hw; omega
  exact ⟨w.factorization p,by rw [hw,Nat.factorization_mul wn wn,Finsupp.add_apply]⟩
private theorem geom_odd (p n : ℕ) (hn : Odd n) : Odd (geom p n) := by
  apply ZMod.natCast_eq_one_iff_odd.mp
  by_cases he : Even p
  · have h0 := ZMod.natCast_eq_zero_iff_even.mpr he
    obtain ⟨k,hk⟩:=hn
    simp [geom,hk,Nat.cast_sum,sum_range_succ',h0,pow_succ]
  · have h1:=ZMod.natCast_eq_one_iff_odd.mpr (Nat.not_even_iff_odd.mp he)
    simpa [geom,Nat.cast_sum,h1] using ZMod.natCast_eq_one_iff_odd.mpr hn
private theorem sigma_geom (x : ℕ) (hx : 0<x) :
    sigma 1 x = ∏ p ∈ x.primeFactors, geom p (x.factorization p+1) := by
  simpa [geom] using (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) hx.ne')
private theorem index_pos (x p : ℕ) (hx : 0<x) (hp : p∈x.primeFactors) :
    1<x.factorization p+1 := by
  exact Nat.succ_lt_succ ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hx.ne' (Nat.dvd_of_mem_primeFactors hp))
private theorem index_odd (x p : ℕ) (hx : 0<x) (hs : IsSquare x) :
    Odd (x.factorization p+1) := by
  obtain ⟨z,hz⟩:=square_even x hx hs p
  exact ⟨z,by omega⟩
private theorem classification {x q A : ℕ} (hx : 0<x) (xsq : IsSquare x)
    (ssq : IsSquare (sigma 1 x)) (hq : q.Prime) (hA : 0<A) (hS : q^A=sigma 1 x)
    (ex : ∀ p, 1<p → Odd q → q∣p-1 → geom p q∣q^A → False) :
    ∃ t : ℕ → ℕ, x.primeFactors.Nonempty ∧ Odd q ∧ Even (∑ p ∈ x.primeFactors,t p) ∧
      (∀ p∈x.primeFactors, (x.factorization p+1).Prime ∧ Odd (x.factorization p+1) ∧
        orderOf (p:ZMod q)=x.factorization p+1 ∧ x.factorization p+1∣q-1 ∧
        0<t p ∧ geom p (x.factorization p+1)=q^(t p)) := by
  have sig := sigma_geom x hx
  have gt : 1<sigma 1 x := hS ▸ one_lt_pow₀ hq.one_lt hA.ne'
  have nonempty : x.primeFactors.Nonempty := by
    by_contra he
    have emp : x.primeFactors=∅ := not_nonempty_iff_eq_empty.mp he
    rw [emp,Finset.prod_empty] at sig
    omega
  have div (p : ℕ) (hp : p∈x.primeFactors) : geom p (x.factorization p+1)∣q^A := by
    rw [hS,sig]
    exact Finset.dvd_prod_of_mem _ hp
  have qo : Odd q := by
    rcases hq.eq_two_or_odd with e|o
    · obtain ⟨p,hp⟩:=nonempty
      have z:=q_dvd_geom hq (Nat.prime_of_mem_primeFactors hp).one_lt (index_pos x p hx hp) (div p hp)
      obtain ⟨w,hw⟩ := geom_odd p _ (index_odd x p hx xsq)
      rw [e] at z
      omega
    · exact Nat.odd_iff.mpr o
  let t := fun p => (geom p (x.factorization p+1)).factorization q
  have gtGeom p (hp : p∈x.primeFactors) := one_lt_geom p _ (Nat.prime_of_mem_primeFactors hp).one_lt (index_pos x p hx hp)
  have eqp p (hp : p∈x.primeFactors) : geom p (x.factorization p+1)=q^(t p) := by
    obtain ⟨e,-,h⟩ := (Nat.dvd_prime_pow hq).1 (div p hp)
    have u : t p=e := by dsimp [t]; rw [h,hq.factorization_pow]; simp
    rwa [u]
  have aggregate : sigma 1 x=q^(∑ p∈x.primeFactors,t p) := by
    rw [sig,←Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl eqp
  have parity := square_even _ (by omega : 0 < sigma 1 x) ssq q
  rw [aggregate,hq.factorization_pow] at parity
  refine ⟨t,nonempty,qo,by simpa using parity,?_⟩
  intro p hp
  have pp: 1<p := (Nat.prime_of_mem_primeFactors hp).one_lt
  obtain ⟨lprime,o,dd⟩ := index_order hq pp (index_pos x p hx hp) (div p hp) (ex p pp qo)
  refine ⟨lprime,index_odd x p hx xsq,o,dd,?_,eqp p hp⟩
  by_contra! h; have t0 : t p=0 := by omega
  have ha:=eqp p hp; rw [t0,pow_zero] at ha
  exact (ne_of_gt (gtGeom p hp)) ha

private theorem derive
    (short : ∀ p r : ℕ, 1<p → r.Prime → Odd r → IsSquare (geom p r) →
      (p=3 ∧ r=5) ∨ 17≤r)
    (exc : ∀ p q A : ℕ, 2≤p → q.Prime → Odd q → q∣p-1 → geom p q∣q^A → False) :
    H1 → H2 → OMA.R_oeis_a008848_R1.H2 := by
  intro single multi x hx
  obtain ⟨⟨xpos,xsq,ssq⟩,hPow⟩ := hx
  obtain ⟨q,A,hq,hA,hS⟩ := (isPrimePow_nat_iff _).1 hPow
  obtain ⟨t,nonempty,qo,es,localData⟩ := classification xpos xsq ssq hq hA hS
    (fun p pp => exc p q A pp hq)
  let r := fun p => x.factorization p+1
  have identity : ∏ p∈x.primeFactors,p^(r p-1)=x := by
    simpa [r] using (Nat.prod_primeFactors_pow_factorization xpos.ne').symm
  have facts p (hp : p∈x.primeFactors) :
      p.Prime ∧ (r p).Prime ∧ Odd (r p) ∧ orderOf (p:ZMod q)=r p ∧ r p∣q-1 ∧
      0<t p ∧ geom p (r p)=q^(t p) ∧
      (p=2 → Odd (t p) ∧ q%8=7) ∧
      (Even (t p) → (p=3 ∧ r p=5) ∨ 17≤r p) := by
    obtain ⟨lr,lo,od,dd,pt,eqp⟩ := localData p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have orr : Odd (r p) := lo
    have rr : 3≤r p := by obtain ⟨a,ha⟩:=orr; have two : 2≤r p := lr.two_le; omega
    refine ⟨pp,lr,lo,od,dd,pt,eqp,?_,?_⟩
    · rintro rfl
      exact base_two_mod rr qo eqp
    · intro even
      apply short p (r p) pp.one_lt lr lo
      change IsSquare (geom p (x.factorization p+1))
      rw [eqp]
      exact even_power_square even
  obtain ⟨p,hp⟩:=nonempty
  change x=81 ∨ x=400
  by_cases one : x.primeFactors={p}
  · obtain ⟨pp,lr,lo,ord,dd,pt,eqp,base2,small⟩:=facts p hp
    have even : Even (t p) := by simpa [one] using es
    rcases small even with ⟨p3,r5⟩|large
    · left
      have hxid : p^(r p-1)=x := by simpa [one] using identity
      rw [r5,p3] at hxid
      exact hxid.symm
    · exfalso
      have pmin : 3≤p := by
        by_contra! tiny
        have p2 : p=2 := by have h:=pp.two_le; omega
        have ⟨u,hu⟩ := (base2 p2).1
        have ⟨v,hv⟩ := even
        omega
      obtain ⟨k,hk⟩:=even
      exact single p q (r p) k pp pmin hq qo lr large ord dd (by omega)
        (by simpa only [geom,hk,two_mul] using eqp)
  · right
    have two : 2≤x.primeFactors.card := by
      by_contra! h
      have c : x.primeFactors.card=1 := by have pos:=Finset.card_pos.mpr ⟨p,hp⟩; omega
      obtain ⟨z,hz⟩:=Finset.card_eq_one.mp c
      have ep : p=z := by simpa [hz] using hp
      exact one (ep ▸ hz)
    have q11 : q≠11 := by
      intro eq
      have base (z : ℕ) (hz : z∈x.primeFactors) : z=3 := by
        obtain ⟨zp,lr,lo,_ord,dl,pt,ep,binary,sh⟩:=facts z hz
        have l5 : r z=5 := length_of_eleven lr lo (eq ▸ dl)
        have z2 : z≠2 := by
          intro zz
          have bad := (binary zz).2
          rw [eq] at bad
          omega
        have zo : Odd z := Nat.odd_iff.mpr (zp.eq_two_or_odd.resolve_left z2)
        have e : geom z 5=11^(t z) := by simpa only [eq,l5] using ep
        rcases sh (eleven_five_even z (t z) zo e) with hh|large
        · exact hh.1
        · omega
      apply one
      ext z
      simp only [Finset.mem_singleton]
      constructor
      · intro hz
        exact (base z hz).trans (base p hp).symm
      · rintro rfl
        exact hp
    rw [←identity]
    apply multi x.primeFactors q r t two hq qo q11 es
    intro z hz
    obtain ⟨zp,lr,lo,ord,dd,pt,ep,binary,sh⟩:=facts z hz
    refine ⟨zp,lr,lo,ord,dd,pt,ep,binary,?_⟩
    intro ev
    rcases sh ev with ⟨z3,r5⟩|large
    · exfalso
      apply q11
      apply five_exception_modulus hq pt
      rw [←r5,←z3]
      exact ep
    · exact large



private theorem geom_length_5 (p : ℕ) (hp : 2 ≤ p)
    (hs : IsSquare (∑ i ∈ Finset.range 5, p^i)) : p=3 := by
  by_cases small : p < 4
  · have finite : ∀ b : Fin 4, 2 ≤ b.val → IsSquare (∑ i ∈ Finset.range 5, b.val^i) → b.val=3 := by decide +kernel
    exact finite ⟨p,small⟩ hp hs
  · obtain ⟨k,hk⟩ := hs
    let P : ℕ := 8*p^2+4*p+3
    let G : ℕ := p^4+p^3+p^2+p+1
    have eqG : k^2=G := by
      change (∑ i ∈ Finset.range 5, p^i)=k*k at hk
      dsimp [G]; rw [pow_two,←hk]; norm_num [Finset.sum_range_succ]; ring
    have square : (8*k)^2=64*G := by rw [mul_pow,eqG]; norm_num
    have below : P^2 < 64*G := by
      calc P^2 < P^2 + (40*p+55) := lt_add_of_pos_right _ (by positivity)
           _ = _ := by dsimp [P,G]; ring
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 4 ≤ p by omega)
    have above : 64*G < (P+1)^2 := by
      calc 64*G < 64*G + (16*t^2+96*t+80) := lt_add_of_pos_right _ (by positivity)
           _ = _ := by dsimp [P,G]; rw [ht]; ring
    have left : P < 8*k := by
      by_contra! h
      exact (Nat.not_le_of_lt below) (square ▸ Nat.pow_le_pow_left h 2)
    have right : 8*k < P+1 := by
      by_contra! h
      exact (Nat.not_le_of_lt above) (square ▸ Nat.pow_le_pow_left h 2)
    omega

private theorem geom_length_7 (p : ℕ) (hp : 2 ≤ p)
    (hs : IsSquare (∑ i ∈ Finset.range 7, p^i)) : False := by
  by_cases small : p < 6
  · have finite : ∀ b : Fin 6, 2 ≤ b.val → IsSquare (∑ i ∈ Finset.range 7, b.val^i) → False := by decide +kernel
    exact finite ⟨p,small⟩ hp hs
  · obtain ⟨k,hk⟩ := hs
    let P : ℕ := 16*p^3+8*p^2+6*p+5
    let G : ℕ := p^6+p^5+p^4+p^3+p^2+p+1
    have eqG : k^2=G := by
      change (∑ i ∈ Finset.range 7, p^i)=k*k at hk
      dsimp [G]; rw [pow_two,←hk]; norm_num [Finset.sum_range_succ]; ring
    have square : (16*k)^2=256*G := by rw [mul_pow,eqG]; norm_num
    have below : P^2 < 256*G := by
      calc P^2 < P^2 + (140*p^2+196*p+231) := lt_add_of_pos_right _ (by positivity)
           _ = _ := by dsimp [P,G]; ring
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 6 ≤ p by omega)
    have above : 256*G < (P+1)^2 := by
      calc 256*G < 256*G + (32*t^3+452*t^2+1784*t+1124) := lt_add_of_pos_right _ (by positivity)
           _ = _ := by dsimp [P,G]; rw [ht]; ring
    have left : P < 16*k := by
      by_contra! h
      exact (Nat.not_le_of_lt below) (square ▸ Nat.pow_le_pow_left h 2)
    have right : 16*k < P+1 := by
      by_contra! h
      exact (Nat.not_le_of_lt above) (square ▸ Nat.pow_le_pow_left h 2)
    omega




private theorem geom_length_11 (p : ℕ) (hp : 2 ≤ p)
    (hs : IsSquare (∑ i ∈ Finset.range 11, p^i)) : False := by
  by_cases small : p < 59
  · have finite : ∀ b : Fin 59, 2 ≤ b.val → IsSquare (∑ i ∈ Finset.range 11, b.val^i) → False := by decide +kernel
    exact finite ⟨p,small⟩ hp hs
  · obtain ⟨k,hk⟩ := hs
    let P : ℕ := 256*p^5+128*p^4+96*p^3+80*p^2+70*p+63
    let G : ℕ := p^10+p^9+p^8+p^7+p^6+p^5+p^4+p^3+p^2+p+1
    have eqG : k^2=G := by
      change (∑ i ∈ Finset.range 11, p^i)=k*k at hk
      dsimp [G]; rw [pow_two,←hk]; norm_num [Finset.sum_range_succ]; ring
    have square : (256*k)^2=65536*G := by rw [mul_pow,eqG]; norm_num
    have below : P^2 < 65536*G := by
      calc P^2 < P^2 + (29568*p^4+42240*p^3+50556*p^2+56716*p+61567) := lt_add_of_pos_right _ (by positivity)
           _ = _ := by dsimp [P,G]; ring
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 59 ≤ p by omega)
    have above : 65536*G < (P+1)^2 := by
      calc 65536*G < 65536*G + (512*t^5+121728*t^4+10863040*t^3+431837156*t^2+6495056600*t+2042551364) := lt_add_of_pos_right _ (by positivity)
           _ = _ := by dsimp [P,G]; rw [ht]; ring
    have left : P < 256*k := by
      by_contra! h
      exact (Nat.not_le_of_lt below) (square ▸ Nat.pow_le_pow_left h 2)
    have right : 256*k < P+1 := by
      by_contra! h
      exact (Nat.not_le_of_lt above) (square ▸ Nat.pow_le_pow_left h 2)
    omega

set_option maxHeartbeats 2000000 in
private theorem geom_length_13 (p : ℕ) (hp : 2 ≤ p)
    (hs : IsSquare (∑ i ∈ Finset.range 13, p^i)) : False := by
  by_cases small : p < 216
  · have finite : ∀ b : Fin 216, 2 ≤ b.val → IsSquare (∑ i ∈ Finset.range 13, b.val^i) → False := by decide +kernel
    exact finite ⟨p,small⟩ hp hs
  · obtain ⟨k,hk⟩ := hs
    let P : ℕ := 1024*p^6+512*p^5+384*p^4+320*p^3+280*p^2+252*p+231
    let G : ℕ := p^12+p^11+p^10+p^9+p^8+p^7+p^6+p^5+p^4+p^3+p^2+p+1
    have eqG : k^2=G := by
      change (∑ i ∈ Finset.range 13, p^i)=k*k at hk
      dsimp [G]; rw [pow_two,←hk]; norm_num [Finset.sum_range_succ]; ring
    have square : (1024*k)^2=1048576*G := by rw [mul_pow,eqG]; norm_num
    have below : P^2 < 1048576*G := by
      calc P^2 < P^2 + (439296*p^5+631488*p^4+759616*p^3+855712*p^2+932152*p+995215) := lt_add_of_pos_right _ (by positivity)
           _ = _ := by dsimp [P,G]; ring
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 216 ≤ p by omega)
    have above : 1048576*G < (P+1)^2 := by
      calc 1048576*G < 1048576*G + (2048*t^6+2215936*t^5+959307840*t^4+207756542784*t^3+22525979643280*t^2+981987930258368*t+545248712259648) := lt_add_of_pos_right _ (by positivity)
           _ = _ := by dsimp [P,G]; rw [ht]; ring
    have left : P < 1024*k := by
      by_contra! h
      exact (Nat.not_le_of_lt below) (square ▸ Nat.pow_le_pow_left h 2)
    have right : 1024*k < P+1 := by
      by_contra! h
      exact (Nat.not_le_of_lt above) (square ▸ Nat.pow_le_pow_left h 2)
    omega


private theorem short_index (p r : ℕ) (hp : 1<p) (hr : r.Prime) (ho : Odd r)
    (hs : IsSquare (geom p r)) : (p=3 ∧ r=5) ∨ 17≤r := by
  by_cases large : 17≤r
  · exact Or.inr large
  have small : ∀ z : Fin 17, z.val.Prime → Odd z.val →
      z.val=3 ∨ z.val=5 ∨ z.val=7 ∨ z.val=11 ∨ z.val=13 := by decide +kernel
  rcases small ⟨r,by omega⟩ hr ho with h|h|h|h|h
  · change r=3 at h
    subst r
    exact (length_three_not_square p hp hs).elim
  · change r=5 at h
    subst r
    exact Or.inl ⟨geom_length_5 p hp hs,rfl⟩
  · change r=7 at h
    subst r
    exact (geom_length_7 p hp hs).elim
  · change r=11 at h
    subst r
    exact (geom_length_11 p hp hs).elim
  · change r=13 at h
    subst r
    exact (geom_length_13 p hp hs).elim
theorem main : H1 → H2 → OMA.R_oeis_a008848_R1.H2 :=
  derive short_index geom_prime_exception
end Proof
end OMA.R_oeis_a008848_R1_H2_R1

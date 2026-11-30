import OMAReductions.R_mo_513787_R1

/-!
A shortest missing prime progression of length at least three has arbitrarily
large translates with a prime prefix and an endpoint avoiding every prime below
any prescribed bound. The same conclusion holds for a prime suffix. We prove
this by lifting the residue class along a finite CRT sieve, then applying the
shorter progression theorem to either end of the lifted progression.
-/

namespace OMA.R_mo_513787_R1_H1_R1

private def Local (l d m a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ x : ℕ, x ≡ a [MOD m] ∧ ∀ i < l, ¬ p ∣ x + i * d

private theorem reduced {l d m a : ℕ} (h : Local l d m a) (i : ℕ) (hi : i < l) :
    (a + i * d).Coprime m := by
  apply Nat.coprime_of_dvd
  intro p hp hdiv hpm
  obtain ⟨x, hx, havoid⟩ := h p hp
  exact havoid i hi (((hx.add_right (i*d)).dvd_iff hpm).2 hdiv)

private theorem small {l d m a p : ℕ} (h : Local l d m a) (hp : p.Prime) (hpl : p ≤ l) :
    p ∣ d := by
  by_contra hn
  have : Fact p.Prime := ⟨hp⟩
  have hd : (d : ZMod p) ≠ 0 := fun hz => hn ((ZMod.natCast_eq_zero_iff d p).1 hz)
  obtain ⟨x, _, hx⟩ := h p hp
  let z : ZMod p := -(x : ZMod p) / d
  apply hx z.val (lt_of_lt_of_le z.val_lt hpl)
  apply (ZMod.natCast_eq_zero_iff _ _).1
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp [z]
  field_simp
  ring

private theorem sieve {l d m a : ℕ} (hm : 0 < m) (h : Local l d m a) (B : ℕ) :
    ∃ M A : ℕ, 0 < M ∧ m ∣ M ∧ A ≡ a [MOD m] ∧
      (∀ i < l, (A + i*d).Coprime M) ∧ ∀ p ≤ B, p.Prime → p ∣ M := by
  induction B with
  | zero =>
    refine ⟨m, a, hm, dvd_rfl, Nat.ModEq.rfl, reduced h, ?_⟩
    intro p hp hprime
    have := hprime.pos
    omega
  | succ b ih =>
    obtain ⟨M, A, hM, hmM, hA, hc, hb⟩ := ih
    by_cases new : (b+1).Prime ∧ ¬ b+1 ∣ M
    · obtain ⟨y, _, hy⟩ := h (b+1) new.1
      obtain ⟨z, hzM, hzp⟩ :=
        Nat.chineseRemainder (new.1.coprime_iff_not_dvd.mpr new.2).symm A y
      refine ⟨M*(b+1), z, Nat.mul_pos hM (by omega), hmM.trans (dvd_mul_right _ _),
        (hzM.of_dvd hmM).trans hA, ?_, ?_⟩
      · intro i hi
        exact Nat.coprime_mul_iff_right.mpr ⟨((hzM.add_right (i*d)).gcd_eq).trans (hc i hi),
          (new.1.coprime_iff_not_dvd.mpr
            (fun hh => hy i hi (((hzp.add_right (i*d)).dvd_iff dvd_rfl).1 hh))).symm⟩
      · intro p hp hprime
        rcases eq_or_lt_of_le hp with rfl | hlt
        · exact dvd_mul_left _ _
        · exact (hb p (by omega) hprime).trans (dvd_mul_right _ _)
    · refine ⟨M, A, hM, hmM, hA, hc, ?_⟩
      intro p hp hprime
      rcases eq_or_lt_of_le hp with rfl | hlt
      · by_contra hbad
        exact new ⟨hprime, hbad⟩
      · exact hb p (by omega) hprime

private theorem liftLocal {l d m a M A : ℕ} (h : Local l d m a)
    (hc : ∀ i < l, (A + i*d).Coprime M) : Local l d M A := by
  intro p hp
  by_cases hpm : p ∣ M
  · exact ⟨A, Nat.ModEq.rfl, fun i hi =>
      hp.coprime_iff_not_dvd.mp ((hc i hi).of_dvd_right hpm).symm⟩
  obtain ⟨y, _, hy⟩ := h p hp
  obtain ⟨z, hzM, hzp⟩ := Nat.chineseRemainder (hp.coprime_iff_not_dvd.mpr hpm).symm A y
  exact ⟨z, hzM, fun i hi hh => hy i hi (((hzp.add_right (i*d)).dvd_iff dvd_rfl).1 hh)⟩

private theorem partialTuple {k d m a : ℕ} (hk : 1 ≤ k) (hm : 0 < m)
    (h : Local (k+1) d m a) (B s : ℕ) (hs : s ≤ 1)
    (prev : ∀ M A : ℕ, 0 < M → Local k d M A →
      ∃ y : ℕ, y ≡ A [MOD M] ∧ ∀ i < k, (y + i*d).Prime) :
    ∃ x > B, x ≡ a [MOD m] ∧ (∀ i < k, (x + (i+s)*d).Prime) ∧
      ∀ i < k+1, ∀ p ≤ B, p.Prime → ¬ p ∣ x + i*d := by
  obtain ⟨M, A, hM, hmM, hA, hc, hB⟩ := sieve hm h (B+s*d)
  have lifted := liftLocal h hc
  have shifted : Local k d M (A+s*d) := by
    intro p hp
    obtain ⟨z, hz, havoid⟩ := lifted p hp
    refine ⟨z+s*d, hz.add_right _, ?_⟩
    intro i hi
    simpa only [Nat.add_mul, Nat.add_assoc, Nat.add_comm (i*d) (s*d)] using
      havoid (i+s) (by omega)
  obtain ⟨y, hy, hprime⟩ := prev M (A+s*d) hM shifted
  have yp : y.Prime := by simpa using hprime 0 (by omega)
  have cy : y.Coprime M := hy.gcd_eq.trans (hc s (by omega))
  have big : B+s*d < y := by
    by_contra! small
    exact (yp.coprime_iff_not_dvd.mp cy) (hB y small yp)
  let x := y - s*d
  have hxy : x+s*d = y := by dsimp [x]; omega
  have hx : x ≡ A [MOD M] :=
    Nat.ModEq.add_right_cancel' (s*d) (hxy.symm ▸ hy)
  refine ⟨x, by dsimp [x]; omega, (hx.of_dvd hmM).trans hA, ?_, ?_⟩
  · intro i hi
    rw [show x+(i+s)*d = y+i*d by rw [← hxy]; ring]
    exact hprime i hi
  · intro i hi p hp hprime
    have cp : (x+i*d).Coprime M := (hx.add_right (i*d)).gcd_eq.trans (hc i hi)
    exact hprime.coprime_iff_not_dvd.mp (cp.of_dvd_right (hB p (by omega) hprime)).symm

/-- The length-two case in reduced residue classes, with explicit parity. -/
def H1 : Prop :=
  ∀ d m a : ℕ, 0 < d → 0 < m → 2 ∣ d → a.Coprime m → (a+d).Coprime m →
    ∃ x : ℕ, x ≡ a [MOD m] ∧ x.Prime ∧ (x+d).Prime

/-- If no prime prefix extends to a prime endpoint, one of the two possible
endpoints has a bounded prime divisor at every sufficiently large translate
whose other terms are prime. The bound may depend on the progression. -/
def H2 : Prop :=
  ∀ k d m a : ℕ, 2 ≤ k → 0 < d → 0 < m →
    (∀ p ≤ k+1, p.Prime → p ∣ d) → (∀ i < k+1, (a+i*d).Coprime m) →
    (∀ x : ℕ, x ≡ a [MOD m] → (∀ i < k, (x+i*d).Prime) → ¬ (x+k*d).Prime) →
    ∃ B : ℕ,
      (∀ x > B, x ≡ a [MOD m] → (∀ i < k, (x+i*d).Prime) →
        ∃ p ≤ B, p.Prime ∧ p ∣ x+k*d) ∨
      (∀ x > B, x ≡ a [MOD m] → (∀ i < k, (x+(i+1)*d).Prime) →
        ∃ p ≤ B, p.Prime ∧ p ∣ x)

theorem main : H1 → H2 → OMA.R_mo_513787_R1.H1 := by
  intro pair obstruction l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro d m a hd hm loc
    change Local l d m a at loc
    match l with
    | 0 => exact ⟨a, Nat.ModEq.rfl, by simp⟩
    | 1 =>
      have ha : a.Coprime m := by simpa using reduced loc 0 (by decide)
      obtain ⟨p, _, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_modEq 0 hm.ne' ha
      refine ⟨p, hpa, ?_⟩
      intro i hi
      have : i = 0 := by omega
      simpa [this] using hp
    | 2 =>
      obtain ⟨x, hx, hp, hq⟩ := pair d m a hd hm (small loc Nat.prime_two (by decide))
        (by simpa using reduced loc 0 (by decide)) (by simpa using reduced loc 1 (by decide))
      refine ⟨x, hx, ?_⟩
      intro i hi
      interval_cases i
      · simpa using hp
      · simpa using hq
    | k+3 =>
      let n := k+2
      change Local (n+1) d m a at loc
      by_contra no
      have stuck : ∀ x : ℕ, x ≡ a [MOD m] → (∀ i < n, (x+i*d).Prime) →
          ¬ (x+n*d).Prime := by
        intro x hx hprefix endpoint
        apply no
        refine ⟨x, hx, ?_⟩
        intro i hi
        by_cases heq : i = n
        · simpa [heq] using endpoint
        · exact hprefix i (by change i < n+1 at hi; omega)
      obtain ⟨B, hleft | hright⟩ := obstruction n d m a (by dsimp [n]; omega) hd hm
        (fun p hp hpr => small loc hpr hp) (reduced loc) stuck
      · obtain ⟨x, hxB, hx, hprefix, avoid⟩ := partialTuple (by dsimp [n]; omega) hm loc B 0
          (by decide) (fun M A hM hL => ih n (by dsimp [n]; omega) d M A hd hM hL)
        obtain ⟨p, hp, hpr, hdvd⟩ := hleft x hxB hx (by simpa using hprefix)
        exact avoid n (by omega) p hp hpr hdvd
      · obtain ⟨x, hxB, hx, suffix, avoid⟩ := partialTuple (by dsimp [n]; omega) hm loc B 1
          (by decide) (fun M A hM hL => ih n (by dsimp [n]; omega) d M A hd hM hL)
        obtain ⟨p, hp, hpr, hdvd⟩ := hright x hxB hx suffix
        exact avoid 0 (by omega) p hp hpr (by simpa using hdvd)

end OMA.R_mo_513787_R1_H1_R1

import OMAReductions.R_oeis_a373611_R1

/-! For each possible nonagonal summand, find a number larger than the sum of all
divisors of the remainder small enough to represent it. -/

open OMA.S_oeis_a373611

private def gap (k m : ℕ) : Prop :=
  m ≤ 325808 - polygonal k ∧
    (∑ d ∈ (Finset.range (m + 1)).filter (· ∣ 325808 - polygonal k), d) < m

private instance (k m : ℕ) : Decidable (gap k m) := inferInstanceAs (Decidable (_ ∧ _))

private def gaps : List ℕ := [2, 4, 8, 16, 32, 64, 128, 256, 512, 57, 121, 249, 400, 505]

set_option maxRecDepth 8192 in
private theorem certificate : ∀ k : Fin 306, gaps.any (fun m => decide (gap k m)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a373611_R1.H2 := by
  intro k hk
  obtain ⟨m, _, hm⟩ := List.any_eq_true.mp (certificate ⟨k, hk⟩)
  exact ⟨m, of_decide_eq_true hm⟩

import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3
-- Credit: @drobison00

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3.H1 := by
  intro k n p m hp hkn hkp hle
  by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
  · obtain ⟨i0, hi0, hd0⟩ := hex
    have hi0_le : i0 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi0)
    have hsum : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = padicValNat p (n - i0) := by
      refine Finset.sum_eq_single_of_mem i0 hi0 fun i hi hne => ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine padicValNat.eq_zero_of_not_dvd fun hdi => ?_
      rcases lt_trichotomy i i0 with hlt | rfl | hgt
      · have hdvd : p ∣ i0 - i := by
          have hsub : (n - i) - (n - i0) = i0 - i := by omega
          rw [← hsub]
          exact Nat.dvd_sub hdi hd0
        have hle_p : p ≤ i0 - i := Nat.le_of_dvd (by omega) hdvd
        omega
      · exact hne rfl
      · have hdvd : p ∣ i - i0 := by
          have hsub : (n - i0) - (n - i) = i - i0 := by omega
          rw [← hsub]
          exact Nat.dvd_sub hd0 hdi
        have hle_p : p ≤ i - i0 := Nat.le_of_dvd (by omega) hdvd
        omega
    rw [hsum]
    exact hle i0 hi0_le
  · have hzero : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      exact padicValNat.eq_zero_of_not_dvd fun hd => hex ⟨i, hi, hd⟩
    rw [hzero]
    exact Nat.zero_le m

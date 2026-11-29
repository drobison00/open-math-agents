import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1
-- Credit: @drobison00

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1.H1 := by
  intro m p hp _
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
  refine ⟨hj.1, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hhd : p ≤ 2 * ((m / p ^ k) % p) := by simpa using hj.2
  have hP : 0 < p ^ k := pow_pos hp.pos k
  have hd_lt : (m / p ^ k) % p < p := Nat.mod_lt _ hp.pos
  have hr_lt : m % p ^ k < p ^ k := Nat.mod_lt _ hP
  have hm1 : p ^ k * (m / p ^ k) + m % p ^ k = m := Nat.div_add_mod m (p ^ k)
  have hm2 : p * ((m / p ^ k) / p) + (m / p ^ k) % p = m / p ^ k := Nat.div_add_mod (m / p ^ k) p
  have hm_eq : m = p ^ (k + 1) * ((m / p ^ k) / p) + (p ^ k * ((m / p ^ k) % p) + m % p ^ k) := by
    calc m = p ^ k * (m / p ^ k) + m % p ^ k := hm1.symm
      _ = p ^ k * (p * ((m / p ^ k) / p) + (m / p ^ k) % p) + m % p ^ k := by rw [hm2]
      _ = (p ^ k * p) * ((m / p ^ k) / p) + (p ^ k * ((m / p ^ k) % p) + m % p ^ k) := by ring
      _ = p ^ (k + 1) * ((m / p ^ k) / p) + (p ^ k * ((m / p ^ k) % p) + m % p ^ k) := by rw [pow_succ]
  have hrem_lt : p ^ k * ((m / p ^ k) % p) + m % p ^ k < p ^ (k + 1) := by
    rw [pow_succ]
    nlinarith
  have hmod : m % p ^ (k + 1) = p ^ k * ((m / p ^ k) % p) + m % p ^ k := by
    calc m % p ^ (k + 1)
        = (p ^ (k + 1) * ((m / p ^ k) / p) + (p ^ k * ((m / p ^ k) % p) + m % p ^ k)) % p ^ (k + 1) := by
          rw [← hm_eq]
      _ = (p ^ k * ((m / p ^ k) % p) + m % p ^ k) % p ^ (k + 1) := Nat.mul_add_mod _ _ _
      _ = p ^ k * ((m / p ^ k) % p) + m % p ^ k := Nat.mod_eq_of_lt hrem_lt
  calc p ^ (k + 1)
      = p ^ k * p := pow_succ p k
    _ ≤ p ^ k * (2 * ((m / p ^ k) % p)) := Nat.mul_le_mul_left (p ^ k) hhd
    _ = 2 * (p ^ k * ((m / p ^ k) % p)) := by ring
    _ ≤ 2 * (p ^ k * ((m / p ^ k) % p) + m % p ^ k) := Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
    _ = 2 * (m % p ^ (k + 1)) := by rw [hmod]

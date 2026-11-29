import OMAStatements.S_oeis_a208284

namespace Proof_oeis_a208284

open OMA.S_oeis_a208284

private def rowMaskArr : Array ℕ := #[5, 6, 7, 10, 11, 13, 14, 15, 21, 22, 23, 26, 27, 29, 30, 31]
private def rowMask (i : Fin 16) : ℕ := rowMaskArr[i.val]!
private def rowOf (i : Fin 16) (j : Fin 5) : Fin 2 :=
  ⟨(rowMask i >>> j.val) % 2, Nat.mod_lt _ (by decide)⟩
private def rowCodeVal (u : Fin 5 → Fin 2) : ℕ := (u 0).val * 1 + (u 1).val * 2 + (u 2).val * 4 + (u 3).val * 8 + (u 4).val * 16
private lemma rowCodeVal_lt (u : Fin 5 → Fin 2) : rowCodeVal u < 32 := by
  have h0 : (u 0).val < 2 := (u 0).isLt
  have h1 : (u 1).val < 2 := (u 1).isLt
  have h2 : (u 2).val < 2 := (u 2).isLt
  have h3 : (u 3).val < 2 := (u 3).isLt
  have h4 : (u 4).val < 2 := (u 4).isLt
  simp only [rowCodeVal]; omega
private def codeToIdxArr : Array (Option (Fin 16)) := #[none, none, none, none, none, some ⟨0, by decide⟩, some ⟨1, by decide⟩, some ⟨2, by decide⟩, none, none, some ⟨3, by decide⟩, some ⟨4, by decide⟩, none, some ⟨5, by decide⟩, some ⟨6, by decide⟩, some ⟨7, by decide⟩, none, none, none, none, none, some ⟨8, by decide⟩, some ⟨9, by decide⟩, some ⟨10, by decide⟩, none, none, some ⟨11, by decide⟩, some ⟨12, by decide⟩, none, some ⟨13, by decide⟩, some ⟨14, by decide⟩, some ⟨15, by decide⟩]
private def codeToIdx (c : Fin 32) : Option (Fin 16) := codeToIdxArr[c.val]!
private lemma codeToIdx_rowOf (i : Fin 16) :
    codeToIdx ⟨rowCodeVal (rowOf i), rowCodeVal_lt _⟩ = some i := by
  fin_cases i <;> decide
private lemma rowOf_injective : Function.Injective rowOf := by
  intro i j hij
  have h1 := codeToIdx_rowOf i
  have h2 := codeToIdx_rowOf j
  simp only [hij] at h1
  rw [h1] at h2
  exact Option.some.inj h2
private def lineOKBool (u : Fin 5 → Fin 2) : Bool :=
  (List.finRange (5 - 2)).all fun i =>
    let t := (u ⟨i.val, by have := i.isLt; omega⟩, u ⟨i.val + 1, by have := i.isLt; omega⟩, u ⟨i.val + 2, by have := i.isLt; omega⟩)
    t != (0, 0, 0) && t != (0, 0, 1)
private lemma lineOK_iff_lineOKBool (u : Fin 5 → Fin 2) :
    LineOK u ↔ lineOKBool u = true := by
  simp only [LineOK, lineOKBool, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.and_eq_true, bne_iff_ne, List.mem_cons, List.not_mem_nil, or_false, not_or]
  constructor
  · intro h i
    exact h ⟨i.val, by have := i.isLt; omega⟩ ⟨i.val + 1, by have := i.isLt; omega⟩ ⟨i.val + 2, by have := i.isLt; omega⟩ rfl rfl
  · intro h i j l hij hjl
    have hij' : j.val = i.val + 1 := hij
    have hjl' : l.val = j.val + 1 := hjl
    have hl : l.val < 5 := l.isLt
    have hi_lt : i.val < 5 - 2 := by omega
    have h1 : i.val + 1 < 5 := by omega
    have h2 : i.val + 2 < 5 := by omega
    have hi' := h ⟨i.val, hi_lt⟩
    dsimp only at hi'
    have h0_eq : (⟨i.val, by omega⟩ : Fin 5) = i := Fin.ext rfl
    have hj_eq : (⟨i.val + 1, by omega⟩ : Fin 5) = j := Fin.ext hij'.symm
    have hl_eq : (⟨i.val + 2, by omega⟩ : Fin 5) = l := Fin.ext (by dsimp; omega)
    rwa [h0_eq, hj_eq, hl_eq] at hi'
private def maskToRow (m : ℕ) (j : Fin 5) : Fin 2 :=
  ⟨(m >>> j.val) % 2, Nat.mod_lt _ (by decide)⟩
private lemma maskToRow_rowCodeVal (u : Fin 5 → Fin 2) :
    maskToRow (rowCodeVal u) = u := by
  funext j
  have h0 : (u 0).val < 2 := (u 0).isLt
  have h1 : (u 1).val < 2 := (u 1).isLt
  have h2 : (u 2).val < 2 := (u 2).isLt
  have h3 : (u 3).val < 2 := (u 3).isLt
  have h4 : (u 4).val < 2 := (u 4).isLt
  fin_cases j
  · apply Fin.ext
    change ((rowCodeVal u >>> 0) % 2) = (u 0).val
    simp only [rowCodeVal, Nat.shiftRight_eq_div_pow]
    norm_num
    omega
  · apply Fin.ext
    change ((rowCodeVal u >>> 1) % 2) = (u 1).val
    simp only [rowCodeVal, Nat.shiftRight_eq_div_pow]
    norm_num
    omega
  · apply Fin.ext
    change ((rowCodeVal u >>> 2) % 2) = (u 2).val
    simp only [rowCodeVal, Nat.shiftRight_eq_div_pow]
    norm_num
    omega
  · apply Fin.ext
    change ((rowCodeVal u >>> 3) % 2) = (u 3).val
    simp only [rowCodeVal, Nat.shiftRight_eq_div_pow]
    norm_num
    omega
  · apply Fin.ext
    change ((rowCodeVal u >>> 4) % 2) = (u 4).val
    simp only [rowCodeVal, Nat.shiftRight_eq_div_pow]
    norm_num
    omega
private lemma rowOf_lineOK (i : Fin 16) : LineOK (rowOf i) :=
  (lineOK_iff_lineOKBool _).mpr (by fin_cases i <;> decide)
private lemma codeToIdx_sound (c : Fin 32) :
    LineOK (maskToRow c.val) → ∃ i : Fin 16, rowMask i = c.val := by
  intro h
  have hchk : (List.finRange 32).all (fun d =>
      if lineOKBool (maskToRow d.val) then
        match codeToIdx d with | some i => rowMask i == d.val | none => false
      else true) = true := by decide
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk
  have h0 := hchk c
  rw [(lineOK_iff_lineOKBool _).mp h, if_pos rfl] at h0
  cases hm : codeToIdx c with
  | none => simp [hm] at h0
  | some i => exact ⟨i, by simpa [hm, beq_iff_eq] using h0⟩
private lemma exists_rowOf_of_lineOK (u : Fin 5 → Fin 2) (h : LineOK u) :
    ∃ i : Fin 16, rowOf i = u := by
  have h' : LineOK (maskToRow (rowCodeVal u)) := by rwa [maskToRow_rowCodeVal]
  rcases codeToIdx_sound ⟨rowCodeVal u, rowCodeVal_lt u⟩ h' with ⟨i, hi⟩
  change rowMask i = rowCodeVal u at hi
  refine ⟨i, ?_⟩
  rw [← maskToRow_rowCodeVal u, ← hi]
  rfl
private def stepOK (u v w : Fin 16) : Bool :=
  (((rowMask w &&& (31 ^^^ (rowMask u ||| rowMask v))) |||
    ((rowMask u &&& rowMask v) &&& (31 ^^^ rowMask w))) == 0)
private lemma rowMask_lt (i : Fin 16) : rowMask i < 32 := by
  fin_cases i <;> decide
private lemma stepOK_bit_aux (mU mV mW : ℕ) (hU : mU < 32) (hV : mV < 32) (hW : mW < 32) :
    (((mW &&& (31 ^^^ (mU ||| mV))) ||| ((mU &&& mV) &&& (31 ^^^ mW))) == 0) = true ↔
    ∀ j : Fin 5, ¬(((mU >>> j.val) % 2 = 0 ∧ (mV >>> j.val) % 2 = 0 ∧ (mW >>> j.val) % 2 = 1) ∨
      ((mU >>> j.val) % 2 = 1 ∧ (mV >>> j.val) % 2 = 1 ∧ (mW >>> j.val) % 2 = 0)) := by
  rw [beq_iff_eq]
  have h1 : ∀ k < 5, Nat.testBit 31 k = true := by
    intro k hk
    have : ∀ x : Fin 5, Nat.testBit 31 x.val = true := by decide
    exact this ⟨k, hk⟩
  constructor
  · intro heq j hbad
    have hbit := congrArg (fun n => Nat.testBit n j.val) heq
    rw [Nat.zero_testBit, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and,
      Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and,
      h1 j.val j.isLt,
      Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow] at hbit
    rcases hbad with ⟨huj, hvj, hwj⟩ | ⟨huj, hvj, hwj⟩ <;> simp [huj, hvj, hwj] at hbit
  · intro hj
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 5
    · have hjk := hj ⟨k, hk⟩
      rw [Nat.zero_testBit, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and,
        Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and,
        h1 k hk,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
      rcases Nat.mod_two_eq_zero_or_one (mU >>> k) with hu0 | hu1 <;>
      rcases Nat.mod_two_eq_zero_or_one (mV >>> k) with hv0 | hv1 <;>
      rcases Nat.mod_two_eq_zero_or_one (mW >>> k) with hw0 | hw1 <;>
      simp_all
    · have hpow : 32 ≤ 2 ^ k := @Nat.pow_le_pow_right 2 (by decide) 5 k (by omega)
      have hU0 : Nat.testBit mU k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hU hpow)
      have hV0 : Nat.testBit mV k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hV hpow)
      have hW0 : Nat.testBit mW k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hW hpow)
      have hA0 : Nat.testBit 31 k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 31 < 32) hpow)
      simp [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hU0, hV0, hW0, hA0]
private lemma stepOK_iff_triOK (u v w : Fin 16) :
    stepOK u v w = true ↔ TriOK (rowOf u) (rowOf v) (rowOf w) := by
  rw [stepOK, stepOK_bit_aux _ _ _ (rowMask_lt u) (rowMask_lt v) (rowMask_lt w)]
  refine forall_congr' fun j => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun ⟨hu, hv, hw⟩ => h1 ⟨by simpa [rowOf] using congrArg Fin.val hu, by simpa [rowOf] using congrArg Fin.val hv, by simpa [rowOf] using congrArg Fin.val hw⟩,
           fun ⟨hu, hv, hw⟩ => h2 ⟨by simpa [rowOf] using congrArg Fin.val hu, by simpa [rowOf] using congrArg Fin.val hv, by simpa [rowOf] using congrArg Fin.val hw⟩⟩
  · rintro ⟨h0, h1⟩
    exact ⟨fun ⟨hu, hv, hw⟩ => h0 ⟨Fin.ext (by simpa [rowOf] using hu), Fin.ext (by simpa [rowOf] using hv), Fin.ext (by simpa [rowOf] using hw)⟩,
           fun ⟨hu, hv, hw⟩ => h1 ⟨Fin.ext (by simpa [rowOf] using hu), Fin.ext (by simpa [rowOf] using hv), Fin.ext (by simpa [rowOf] using hw)⟩⟩

private def adj (u v : Fin 16) : List (Fin 16) := (List.finRange 16).filter (stepOK u v)
private def adjTbl : Array (Array (List (Fin 16))) := #[
  #[[⟨0, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], [⟨0, by decide⟩, ⟨2, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩], [⟨0, by decide⟩, ⟨5, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩], [⟨0, by decide⟩, ⟨8, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩], [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨0, by decide⟩, ⟨5, by decide⟩, ⟨8, by decide⟩, ⟨13, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], [⟨1, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩], [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨1, by decide⟩, ⟨6, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩], [⟨1, by decide⟩, ⟨9, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩], [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨14, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨1, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩, ⟨14, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨2, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩], [⟨2, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩], [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨2, by decide⟩, ⟨7, by decide⟩], [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩], [⟨2, by decide⟩, ⟨10, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨15, by decide⟩], [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨2, by decide⟩, ⟨7, by decide⟩, ⟨10, by decide⟩, ⟨15, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨3, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨3, by decide⟩, ⟨6, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨14, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨3, by decide⟩, ⟨11, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨3, by decide⟩, ⟨6, by decide⟩, ⟨11, by decide⟩, ⟨14, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩], [⟨4, by decide⟩], [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨4, by decide⟩, ⟨7, by decide⟩], [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨15, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩], [⟨4, by decide⟩, ⟨12, by decide⟩], [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨4, by decide⟩, ⟨7, by decide⟩, ⟨12, by decide⟩, ⟨15, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨5, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩], [⟨5, by decide⟩], [⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨5, by decide⟩, ⟨7, by decide⟩], [⟨0, by decide⟩, ⟨5, by decide⟩, ⟨8, by decide⟩, ⟨13, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨5, by decide⟩, ⟨13, by decide⟩], [⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨1, by decide⟩, ⟨6, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨3, by decide⟩, ⟨6, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨6, by decide⟩], [⟨6, by decide⟩, ⟨7, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨1, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩, ⟨14, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨3, by decide⟩, ⟨6, by decide⟩, ⟨11, by decide⟩, ⟨14, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨6, by decide⟩, ⟨14, by decide⟩], [⟨6, by decide⟩, ⟨7, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨2, by decide⟩, ⟨7, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩], [⟨4, by decide⟩, ⟨7, by decide⟩], [⟨5, by decide⟩, ⟨7, by decide⟩], [⟨6, by decide⟩, ⟨7, by decide⟩], [⟨7, by decide⟩], [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨2, by decide⟩, ⟨7, by decide⟩, ⟨10, by decide⟩, ⟨15, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨4, by decide⟩, ⟨7, by decide⟩, ⟨12, by decide⟩, ⟨15, by decide⟩], [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨6, by decide⟩, ⟨7, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨7, by decide⟩, ⟨15, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨8, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩], [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨0, by decide⟩, ⟨5, by decide⟩, ⟨8, by decide⟩, ⟨13, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨8, by decide⟩], [⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩], [⟨8, by decide⟩, ⟨10, by decide⟩], [⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨8, by decide⟩, ⟨13, by decide⟩], [⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩], [⟨1, by decide⟩, ⟨9, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩], [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨14, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨1, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩, ⟨14, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩], [⟨9, by decide⟩], [⟨9, by decide⟩, ⟨10, by decide⟩], [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨14, by decide⟩], [⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨9, by decide⟩, ⟨14, by decide⟩], [⟨9, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩], [⟨2, by decide⟩, ⟨10, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨15, by decide⟩], [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨2, by decide⟩, ⟨7, by decide⟩, ⟨10, by decide⟩, ⟨15, by decide⟩], [⟨8, by decide⟩, ⟨10, by decide⟩], [⟨9, by decide⟩, ⟨10, by decide⟩], [⟨10, by decide⟩], [⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨15, by decide⟩], [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨9, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨10, by decide⟩, ⟨15, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨14, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨3, by decide⟩, ⟨11, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨3, by decide⟩, ⟨6, by decide⟩, ⟨11, by decide⟩, ⟨14, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨14, by decide⟩], [⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨11, by decide⟩], [⟨11, by decide⟩, ⟨12, by decide⟩], [⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨11, by decide⟩, ⟨14, by decide⟩], [⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨15, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩], [⟨4, by decide⟩, ⟨12, by decide⟩], [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨4, by decide⟩, ⟨7, by decide⟩, ⟨12, by decide⟩, ⟨15, by decide⟩], [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨15, by decide⟩], [⟨11, by decide⟩, ⟨12, by decide⟩], [⟨12, by decide⟩], [⟨12, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨12, by decide⟩, ⟨15, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨5, by decide⟩, ⟨8, by decide⟩, ⟨13, by decide⟩], [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨5, by decide⟩, ⟨13, by decide⟩], [⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨8, by decide⟩, ⟨13, by decide⟩], [⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨12, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨13, by decide⟩], [⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨13, by decide⟩, ⟨15, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨1, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩, ⟨14, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨3, by decide⟩, ⟨6, by decide⟩, ⟨11, by decide⟩, ⟨14, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨6, by decide⟩, ⟨14, by decide⟩], [⟨6, by decide⟩, ⟨7, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨9, by decide⟩, ⟨14, by decide⟩], [⟨9, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨11, by decide⟩, ⟨14, by decide⟩], [⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨14, by decide⟩], [⟨14, by decide⟩, ⟨15, by decide⟩]],
  #[[⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨2, by decide⟩, ⟨7, by decide⟩, ⟨10, by decide⟩, ⟨15, by decide⟩], [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨4, by decide⟩, ⟨7, by decide⟩, ⟨12, by decide⟩, ⟨15, by decide⟩], [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨6, by decide⟩, ⟨7, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨7, by decide⟩, ⟨15, by decide⟩], [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩], [⟨9, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨10, by decide⟩, ⟨15, by decide⟩], [⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩], [⟨12, by decide⟩, ⟨15, by decide⟩], [⟨13, by decide⟩, ⟨15, by decide⟩], [⟨14, by decide⟩, ⟨15, by decide⟩], [⟨15, by decide⟩]]
]
private def adjFast (u v : Fin 16) : List (Fin 16) := (adjTbl[u.val]!)[v.val]!
private lemma adj_eq_adjFast : ∀ u v : Fin 16, adj u v = adjFast u v := by decide
private lemma adj_nodup (u v : Fin 16) : (adj u v).Nodup := (List.nodup_finRange 16).filter _
private lemma mem_adj_iff (u v w : Fin 16) : w ∈ adj u v ↔ stepOK u v w = true := by
  simp [adj, List.mem_filter, List.mem_finRange]

private def dp : ℕ → Fin 16 → Fin 16 → ℤ
  | 0, _, _ => 1
  | k + 1, u, v => ((adj u v).map (fun w => dp k v w)).sum
private lemma good_fin2 (u v : Fin 16) (x : Fin 2 → Fin 5 → Fin 2)
    (hx0 : x 0 = rowOf u) (hx1 : x 1 = rowOf v) : Good x := by
  refine ⟨fun i => ?_, fun i j l hij hjl => ?_⟩
  · fin_cases i
    · simpa [hx0] using rowOf_lineOK u
    · simpa [hx1] using rowOf_lineOK v
  · omega
private lemma card_good_start (k : ℕ) (u v : Fin 16) :
    (Nat.card {x : Fin (k + 2) → Fin 5 → Fin 2 // Good x ∧ x 0 = rowOf u ∧ x 1 = rowOf v} : ℤ) = dp k u v := by
  induction k generalizing u v with
  | zero =>
    have heq : {x : Fin 2 → Fin 5 → Fin 2 // Good x ∧ x 0 = rowOf u ∧ x 1 = rowOf v} ≃ Unit := {
      toFun := fun _ => ()
      invFun := fun _ => ⟨![rowOf u, rowOf v], good_fin2 u v _ rfl rfl, rfl, rfl⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; funext i; fin_cases i <;> simp [hx.2.1, hx.2.2]
      right_inv := fun () => rfl }
    rw [Nat.card_congr heq, Nat.card_unique]; rfl
  | succ k ih =>
    let S := {w : Fin 16 // stepOK u v w = true}
    have heqv : {x : Fin (k + 3) → Fin 5 → Fin 2 // Good x ∧ x 0 = rowOf u ∧ x 1 = rowOf v} ≃
        Sigma (fun w : S => {y : Fin (k + 2) → Fin 5 → Fin 2 // Good y ∧ y 0 = rowOf v ∧ y 1 = rowOf w.1}) := {
      toFun := fun ⟨x, hxG, hx0, hx1⟩ =>
        have hline2 : LineOK (x 2) := hxG.1 2
        let w := (exists_rowOf_of_lineOK (x 2) hline2).choose
        have hw_eq : rowOf w = x 2 := (exists_rowOf_of_lineOK (x 2) hline2).choose_spec
        have htri : TriOK (rowOf u) (rowOf v) (rowOf w) := by
          rw [← hx0, ← hx1, hw_eq]; exact hxG.2 0 1 2 rfl rfl
        have hstep : stepOK u v w = true := (stepOK_iff_triOK u v w).mpr htri
        let y : Fin (k + 2) → Fin 5 → Fin 2 := fun i => x i.succ
        have hyG : Good y := ⟨fun i => hxG.1 i.succ, fun i j l hij hjl =>
          hxG.2 i.succ j.succ l.succ (by simpa [Fin.val_succ] using congrArg Nat.succ hij)
            (by simpa [Fin.val_succ] using congrArg Nat.succ hjl)⟩
        ⟨⟨w, hstep⟩, ⟨y, hyG, hx1, hw_eq.symm⟩⟩
      invFun := fun ⟨⟨w, hw⟩, ⟨y, hyG, hy0, hy1⟩⟩ =>
        let x : Fin (k + 3) → Fin 5 → Fin 2 := Fin.cons (rowOf u) y
        have hx0 : x 0 = rowOf u := rfl
        have hx1 : x 1 = y 0 := rfl
        have hx2 : x 2 = y 1 := rfl
        have hxG : Good x := by
          refine ⟨fun i => ?_, fun i j l hij hjl => ?_⟩
          · refine Fin.cases (rowOf_lineOK u) (fun i' => hyG.1 i') i
          · induction i using Fin.cases with
            | zero =>
              have hj1 : j = 1 := Fin.ext (by simpa using hij)
              have hl2 : l = 2 := Fin.ext (by simp [hj1] at hjl; exact hjl)
              subst hj1; subst hl2
              rw [hx0, hx1, hx2, hy0, hy1]
              exact (stepOK_iff_triOK u v w).mp hw
            | succ i' =>
              induction j using Fin.cases with
              | zero => simp [Fin.val_succ] at hij
              | succ j' =>
                induction l using Fin.cases with
                | zero => simp [Fin.val_succ] at hjl
                | succ l' =>
                  exact hyG.2 i' j' l' (by simpa [Fin.val_succ] using hij) (by simpa [Fin.val_succ] using hjl)
        ⟨x, hxG, hx0, hx1.trans hy0⟩
      left_inv := fun ⟨x, hxG, hx0, hx1⟩ => by
        apply Subtype.ext; funext i
        induction i using Fin.cases with
        | zero => exact hx0.symm
        | succ i' => rfl
      right_inv := fun ⟨⟨w, hw⟩, ⟨y, hyG, hy0, hy1⟩⟩ => by
        let x : Fin (k + 3) → Fin 5 → Fin 2 := Fin.cons (rowOf u) y
        have hcons2 : x 2 = y 1 := rfl
        have hline2 : LineOK (x 2) := by rw [hcons2]; exact hyG.1 1
        have hw_spec := (exists_rowOf_of_lineOK (x 2) hline2).choose_spec
        have hw_uniq : (exists_rowOf_of_lineOK (x 2) hline2).choose = w := by
          apply rowOf_injective
          exact hw_spec.trans (hcons2.trans hy1)
        have hsigma : ∀ w' : S, w'.1 = w → ∀ z : {y : Fin (k + 2) → Fin 5 → Fin 2 // Good y ∧ y 0 = rowOf v ∧ y 1 = rowOf w'.1},
            z.1 = y → (⟨w', z⟩ : Sigma fun ww : S => {yy : Fin (k + 2) → Fin 5 → Fin 2 // Good yy ∧ yy 0 = rowOf v ∧ yy 1 = rowOf ww.1}) = ⟨⟨w, hw⟩, ⟨y, hyG, hy0, hy1⟩⟩ := by
          rintro ⟨w', hw'⟩ rfl ⟨z, hz⟩ rfl; rfl
        exact hsigma _ hw_uniq _ rfl }
    have hcard := Nat.card_congr heqv
    rw [Nat.card_sigma] at hcard
    have hz := congrArg (Nat.cast : ℕ → ℤ) hcard
    push_cast at hz
    rw [hz]
    simp_rw [ih v]
    simp only [dp]
    have hadj_sum : ∀ f : Fin 16 → ℤ,
        ∑ w : S, f w.1 = ((adj u v).map f).sum := by
      intro f
      rw [← List.sum_toFinset _ (adj_nodup u v)]
      symm
      refine Finset.sum_subtype (adj u v).toFinset (fun w => by simp [mem_adj_iff]) f
    exact hadj_sum (fun w => dp k v w)
private lemma a_eq_sum_dp (k : ℕ) :
    (a (k + 2) : ℤ) = ∑ u : Fin 16, ∑ v : Fin 16, dp k u v := by
  have hcard_a : (a (k + 2) : ℤ) = (Nat.card {x : Fin (k + 2) → Fin 5 → Fin 2 // Good x} : ℤ) := rfl
  have heqv : {x : Fin (k + 2) → Fin 5 → Fin 2 // Good x} ≃
      Sigma (fun p : Fin 16 × Fin 16 => {x : Fin (k + 2) → Fin 5 → Fin 2 // Good x ∧ x 0 = rowOf p.1 ∧ x 1 = rowOf p.2}) := {
    toFun := fun ⟨x, hx⟩ =>
      let u := (exists_rowOf_of_lineOK (x 0) (hx.1 0)).choose
      let v := (exists_rowOf_of_lineOK (x 1) (hx.1 1)).choose
      have hu : rowOf u = x 0 := (exists_rowOf_of_lineOK (x 0) (hx.1 0)).choose_spec
      have hv : rowOf v = x 1 := (exists_rowOf_of_lineOK (x 1) (hx.1 1)).choose_spec
      ⟨(u, v), ⟨x, hx, hu.symm, hv.symm⟩⟩
    invFun := fun ⟨_, ⟨x, hx, _, _⟩⟩ => ⟨x, hx⟩
    left_inv := fun ⟨_, _⟩ => rfl
    right_inv := fun ⟨⟨u, v⟩, ⟨x, hx, hx0, hx1⟩⟩ => by
      have hu : (exists_rowOf_of_lineOK (x 0) (hx.1 0)).choose = u := by
        apply rowOf_injective
        exact (exists_rowOf_of_lineOK (x 0) (hx.1 0)).choose_spec.trans hx0
      have hv : (exists_rowOf_of_lineOK (x 1) (hx.1 1)).choose = v := by
        apply rowOf_injective
        exact (exists_rowOf_of_lineOK (x 1) (hx.1 1)).choose_spec.trans hx1
      have hsig : ∀ p1 p2 : Fin 16, p1 = u → p2 = v →
          ∀ z : {x' : Fin (k + 2) → Fin 5 → Fin 2 // Good x' ∧ x' 0 = rowOf p1 ∧ x' 1 = rowOf p2},
          z.1 = x → (⟨(p1, p2), z⟩ : Sigma fun q : Fin 16 × Fin 16 => {x' : Fin (k + 2) → Fin 5 → Fin 2 // Good x' ∧ x' 0 = rowOf q.1 ∧ x' 1 = rowOf q.2}) = ⟨(u, v), ⟨x, hx, hx0, hx1⟩⟩ := by
        rintro p1 p2 rfl rfl ⟨z, hz⟩ rfl; rfl
      exact hsig _ _ hu hv _ rfl }
  have hcard := Nat.card_congr heqv
  rw [Nat.card_sigma, Fintype.sum_prod_type] at hcard
  rw [hcard_a, hcard]
  push_cast
  simp_rw [card_good_start k]
private lemma a_one : a 1 = 16 := by
  have heqv : {x : Fin 1 → Fin 5 → Fin 2 // Good x} ≃ Fin 16 := {
    toFun := fun ⟨x, hx⟩ => (exists_rowOf_of_lineOK (x 0) (hx.1 0)).choose
    invFun := fun i => ⟨fun _ => rowOf i, fun _ => rowOf_lineOK i, fun a b c hab hbc => by omega⟩
    left_inv := fun ⟨x, hx⟩ => by
      apply Subtype.ext; funext i; fin_cases i
      exact (exists_rowOf_of_lineOK (x 0) (hx.1 0)).choose_spec
    right_inv := fun i => by
      apply rowOf_injective
      exact (exists_rowOf_of_lineOK (rowOf i) (rowOf_lineOK i)).choose_spec }
  simpa [a] using (Nat.card_congr heqv).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])

private def tbl0 : Array (Array ℤ) := #[
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
]
private def tbl1 : Array (Array ℤ) := #[
  #[1, 3, 2, 8, 5, 2, 6, 4, 2, 6, 4, 16, 10, 4, 12, 8],
  #[3, 1, 2, 3, 6, 6, 2, 4, 6, 2, 4, 6, 12, 12, 4, 8],
  #[2, 2, 1, 6, 3, 4, 4, 2, 4, 4, 2, 12, 6, 8, 8, 4],
  #[8, 3, 6, 1, 2, 5, 2, 4, 16, 6, 12, 2, 4, 10, 4, 8],
  #[5, 6, 3, 2, 1, 3, 4, 2, 10, 12, 6, 4, 2, 6, 8, 4],
  #[2, 6, 4, 5, 3, 1, 3, 2, 4, 12, 8, 10, 6, 2, 6, 4],
  #[6, 2, 4, 2, 4, 3, 1, 2, 12, 4, 8, 4, 8, 6, 2, 4],
  #[4, 4, 2, 4, 2, 2, 2, 1, 8, 8, 4, 8, 4, 4, 4, 2],
  #[2, 6, 4, 16, 10, 4, 12, 8, 1, 3, 2, 8, 5, 2, 6, 4],
  #[6, 2, 4, 6, 12, 12, 4, 8, 3, 1, 2, 3, 6, 6, 2, 4],
  #[4, 4, 2, 12, 6, 8, 8, 4, 2, 2, 1, 6, 3, 4, 4, 2],
  #[16, 6, 12, 2, 4, 10, 4, 8, 8, 3, 6, 1, 2, 5, 2, 4],
  #[10, 12, 6, 4, 2, 6, 8, 4, 5, 6, 3, 2, 1, 3, 4, 2],
  #[4, 12, 8, 10, 6, 2, 6, 4, 2, 6, 4, 5, 3, 1, 3, 2],
  #[12, 4, 8, 4, 8, 6, 2, 4, 6, 2, 4, 2, 4, 3, 1, 2],
  #[8, 8, 4, 8, 4, 4, 4, 2, 4, 4, 2, 4, 2, 2, 2, 1]
]
private def tbl2 : Array (Array ℤ) := #[
  #[1, 6, 3, 31, 14, 3, 18, 9, 3, 18, 9, 93, 42, 9, 54, 27],
  #[6, 1, 3, 6, 18, 18, 3, 9, 18, 3, 9, 18, 54, 54, 9, 27],
  #[3, 3, 1, 18, 6, 9, 9, 3, 9, 9, 3, 54, 18, 27, 27, 9],
  #[31, 6, 18, 1, 3, 14, 3, 9, 93, 18, 54, 3, 9, 42, 9, 27],
  #[14, 18, 6, 3, 1, 6, 9, 3, 42, 54, 18, 9, 3, 18, 27, 9],
  #[3, 18, 9, 14, 6, 1, 6, 3, 9, 54, 27, 42, 18, 3, 18, 9],
  #[18, 3, 9, 3, 9, 6, 1, 3, 54, 9, 27, 9, 27, 18, 3, 9],
  #[9, 9, 3, 9, 3, 3, 3, 1, 27, 27, 9, 27, 9, 9, 9, 3],
  #[3, 18, 9, 93, 42, 9, 54, 27, 1, 6, 3, 31, 14, 3, 18, 9],
  #[18, 3, 9, 18, 54, 54, 9, 27, 6, 1, 3, 6, 18, 18, 3, 9],
  #[9, 9, 3, 54, 18, 27, 27, 9, 3, 3, 1, 18, 6, 9, 9, 3],
  #[93, 18, 54, 3, 9, 42, 9, 27, 31, 6, 18, 1, 3, 14, 3, 9],
  #[42, 54, 18, 9, 3, 18, 27, 9, 14, 18, 6, 3, 1, 6, 9, 3],
  #[9, 54, 27, 42, 18, 3, 18, 9, 3, 18, 9, 14, 6, 1, 6, 3],
  #[54, 9, 27, 9, 27, 18, 3, 9, 18, 3, 9, 3, 9, 6, 1, 3],
  #[27, 27, 9, 27, 9, 9, 9, 3, 9, 9, 3, 9, 3, 3, 3, 1]
]
private def tbl3 : Array (Array ℤ) := #[
  #[1, 10, 4, 85, 30, 4, 40, 16, 4, 40, 16, 340, 120, 16, 160, 64],
  #[10, 1, 4, 10, 40, 40, 4, 16, 40, 4, 16, 40, 160, 160, 16, 64],
  #[4, 4, 1, 40, 10, 16, 16, 4, 16, 16, 4, 160, 40, 64, 64, 16],
  #[85, 10, 40, 1, 4, 30, 4, 16, 340, 40, 160, 4, 16, 120, 16, 64],
  #[30, 40, 10, 4, 1, 10, 16, 4, 120, 160, 40, 16, 4, 40, 64, 16],
  #[4, 40, 16, 30, 10, 1, 10, 4, 16, 160, 64, 120, 40, 4, 40, 16],
  #[40, 4, 16, 4, 16, 10, 1, 4, 160, 16, 64, 16, 64, 40, 4, 16],
  #[16, 16, 4, 16, 4, 4, 4, 1, 64, 64, 16, 64, 16, 16, 16, 4],
  #[4, 40, 16, 340, 120, 16, 160, 64, 1, 10, 4, 85, 30, 4, 40, 16],
  #[40, 4, 16, 40, 160, 160, 16, 64, 10, 1, 4, 10, 40, 40, 4, 16],
  #[16, 16, 4, 160, 40, 64, 64, 16, 4, 4, 1, 40, 10, 16, 16, 4],
  #[340, 40, 160, 4, 16, 120, 16, 64, 85, 10, 40, 1, 4, 30, 4, 16],
  #[120, 160, 40, 16, 4, 40, 64, 16, 30, 40, 10, 4, 1, 10, 16, 4],
  #[16, 160, 64, 120, 40, 4, 40, 16, 4, 40, 16, 30, 10, 1, 10, 4],
  #[160, 16, 64, 16, 64, 40, 4, 16, 40, 4, 16, 4, 16, 10, 1, 4],
  #[64, 64, 16, 64, 16, 16, 16, 4, 16, 16, 4, 16, 4, 4, 4, 1]
]
private def tbl4 : Array (Array ℤ) := #[
  #[1, 15, 5, 190, 55, 5, 75, 25, 5, 75, 25, 950, 275, 25, 375, 125],
  #[15, 1, 5, 15, 75, 75, 5, 25, 75, 5, 25, 75, 375, 375, 25, 125],
  #[5, 5, 1, 75, 15, 25, 25, 5, 25, 25, 5, 375, 75, 125, 125, 25],
  #[190, 15, 75, 1, 5, 55, 5, 25, 950, 75, 375, 5, 25, 275, 25, 125],
  #[55, 75, 15, 5, 1, 15, 25, 5, 275, 375, 75, 25, 5, 75, 125, 25],
  #[5, 75, 25, 55, 15, 1, 15, 5, 25, 375, 125, 275, 75, 5, 75, 25],
  #[75, 5, 25, 5, 25, 15, 1, 5, 375, 25, 125, 25, 125, 75, 5, 25],
  #[25, 25, 5, 25, 5, 5, 5, 1, 125, 125, 25, 125, 25, 25, 25, 5],
  #[5, 75, 25, 950, 275, 25, 375, 125, 1, 15, 5, 190, 55, 5, 75, 25],
  #[75, 5, 25, 75, 375, 375, 25, 125, 15, 1, 5, 15, 75, 75, 5, 25],
  #[25, 25, 5, 375, 75, 125, 125, 25, 5, 5, 1, 75, 15, 25, 25, 5],
  #[950, 75, 375, 5, 25, 275, 25, 125, 190, 15, 75, 1, 5, 55, 5, 25],
  #[275, 375, 75, 25, 5, 75, 125, 25, 55, 75, 15, 5, 1, 15, 25, 5],
  #[25, 375, 125, 275, 75, 5, 75, 25, 5, 75, 25, 55, 15, 1, 15, 5],
  #[375, 25, 125, 25, 125, 75, 5, 25, 75, 5, 25, 5, 25, 15, 1, 5],
  #[125, 125, 25, 125, 25, 25, 25, 5, 25, 25, 5, 25, 5, 5, 5, 1]
]
private def tbl5 : Array (Array ℤ) := #[
  #[1, 21, 6, 371, 91, 6, 126, 36, 6, 126, 36, 2226, 546, 36, 756, 216],
  #[21, 1, 6, 21, 126, 126, 6, 36, 126, 6, 36, 126, 756, 756, 36, 216],
  #[6, 6, 1, 126, 21, 36, 36, 6, 36, 36, 6, 756, 126, 216, 216, 36],
  #[371, 21, 126, 1, 6, 91, 6, 36, 2226, 126, 756, 6, 36, 546, 36, 216],
  #[91, 126, 21, 6, 1, 21, 36, 6, 546, 756, 126, 36, 6, 126, 216, 36],
  #[6, 126, 36, 91, 21, 1, 21, 6, 36, 756, 216, 546, 126, 6, 126, 36],
  #[126, 6, 36, 6, 36, 21, 1, 6, 756, 36, 216, 36, 216, 126, 6, 36],
  #[36, 36, 6, 36, 6, 6, 6, 1, 216, 216, 36, 216, 36, 36, 36, 6],
  #[6, 126, 36, 2226, 546, 36, 756, 216, 1, 21, 6, 371, 91, 6, 126, 36],
  #[126, 6, 36, 126, 756, 756, 36, 216, 21, 1, 6, 21, 126, 126, 6, 36],
  #[36, 36, 6, 756, 126, 216, 216, 36, 6, 6, 1, 126, 21, 36, 36, 6],
  #[2226, 126, 756, 6, 36, 546, 36, 216, 371, 21, 126, 1, 6, 91, 6, 36],
  #[546, 756, 126, 36, 6, 126, 216, 36, 91, 126, 21, 6, 1, 21, 36, 6],
  #[36, 756, 216, 546, 126, 6, 126, 36, 6, 126, 36, 91, 21, 1, 21, 6],
  #[756, 36, 216, 36, 216, 126, 6, 36, 126, 6, 36, 6, 36, 21, 1, 6],
  #[216, 216, 36, 216, 36, 36, 36, 6, 36, 36, 6, 36, 6, 6, 6, 1]
]
private def tbl6 : Array (Array ℤ) := #[
  #[1, 28, 7, 658, 140, 7, 196, 49, 7, 196, 49, 4606, 980, 49, 1372, 343],
  #[28, 1, 7, 28, 196, 196, 7, 49, 196, 7, 49, 196, 1372, 1372, 49, 343],
  #[7, 7, 1, 196, 28, 49, 49, 7, 49, 49, 7, 1372, 196, 343, 343, 49],
  #[658, 28, 196, 1, 7, 140, 7, 49, 4606, 196, 1372, 7, 49, 980, 49, 343],
  #[140, 196, 28, 7, 1, 28, 49, 7, 980, 1372, 196, 49, 7, 196, 343, 49],
  #[7, 196, 49, 140, 28, 1, 28, 7, 49, 1372, 343, 980, 196, 7, 196, 49],
  #[196, 7, 49, 7, 49, 28, 1, 7, 1372, 49, 343, 49, 343, 196, 7, 49],
  #[49, 49, 7, 49, 7, 7, 7, 1, 343, 343, 49, 343, 49, 49, 49, 7],
  #[7, 196, 49, 4606, 980, 49, 1372, 343, 1, 28, 7, 658, 140, 7, 196, 49],
  #[196, 7, 49, 196, 1372, 1372, 49, 343, 28, 1, 7, 28, 196, 196, 7, 49],
  #[49, 49, 7, 1372, 196, 343, 343, 49, 7, 7, 1, 196, 28, 49, 49, 7],
  #[4606, 196, 1372, 7, 49, 980, 49, 343, 658, 28, 196, 1, 7, 140, 7, 49],
  #[980, 1372, 196, 49, 7, 196, 343, 49, 140, 196, 28, 7, 1, 28, 49, 7],
  #[49, 1372, 343, 980, 196, 7, 196, 49, 7, 196, 49, 140, 28, 1, 28, 7],
  #[1372, 49, 343, 49, 343, 196, 7, 49, 196, 7, 49, 7, 49, 28, 1, 7],
  #[343, 343, 49, 343, 49, 49, 49, 7, 49, 49, 7, 49, 7, 7, 7, 1]
]
private def getT (tbl : Array (Array ℤ)) (u v : Fin 16) : ℤ := (tbl[u.val]!)[v.val]!
private def stepCheck (tPrev tCur : Array (Array ℤ)) : Bool :=
  (List.finRange 16).all fun u => (List.finRange 16).all fun v =>
    ((adjFast u v).map (fun w => getT tPrev v w)).sum == getT tCur u v
private lemma stepCheck_sound (tPrev tCur : Array (Array ℤ)) (k : ℕ)
    (hprev : ∀ u v, dp k u v = getT tPrev u v)
    (hchk : stepCheck tPrev tCur = true) : ∀ u v, dp (k + 1) u v = getT tCur u v := by
  intro u v
  simp only [stepCheck, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hchk
  have h := hchk u v
  simp only [dp, adj_eq_adjFast]
  rw [← h]
  congr 1
  exact List.map_congr_left fun w _ => hprev v w
private lemma dp_0_eq (u v : Fin 16) : dp 0 u v = getT tbl0 u v := by fin_cases u <;> fin_cases v <;> decide
private lemma dp_1_eq (u v : Fin 16) : dp 1 u v = getT tbl1 u v :=
  stepCheck_sound tbl0 tbl1 0 dp_0_eq (by decide) u v
private lemma dp_2_eq (u v : Fin 16) : dp 2 u v = getT tbl2 u v :=
  stepCheck_sound tbl1 tbl2 1 dp_1_eq (by decide) u v
private lemma dp_3_eq (u v : Fin 16) : dp 3 u v = getT tbl3 u v :=
  stepCheck_sound tbl2 tbl3 2 dp_2_eq (by decide) u v
private lemma dp_4_eq (u v : Fin 16) : dp 4 u v = getT tbl4 u v :=
  stepCheck_sound tbl3 tbl4 3 dp_3_eq (by decide) u v
private lemma dp_5_eq (u v : Fin 16) : dp 5 u v = getT tbl5 u v :=
  stepCheck_sound tbl4 tbl5 4 dp_4_eq (by decide) u v
private lemma dp_6_eq (u v : Fin 16) : dp 6 u v = getT tbl6 u v :=
  stepCheck_sound tbl5 tbl6 5 dp_5_eq (by decide) u v
private lemma sumT_eq (tbl : Array (Array ℤ)) (s : ℤ)
    (hs : (∑ u : Fin 16, ∑ v : Fin 16, getT tbl u v) = s) (k : ℕ)
    (hk : ∀ u v, dp k u v = getT tbl u v) : (a (k + 2) : ℤ) = s := by
  rw [a_eq_sum_dp k]; simp_rw [hk]; exact hs
private lemma a_val_2 : (a 2 : ℤ) = 256 :=
  sumT_eq tbl0 256 (by decide) 0 dp_0_eq
private lemma a_qval_2 : (a 2 : ℚ) = (256 : ℚ) := by
  have h := congrArg (Int.cast : ℤ → ℚ) a_val_2
  push_cast at h; exact h
private lemma a_val_3 : (a 3 : ℤ) = 1260 :=
  sumT_eq tbl1 1260 (by decide) 1 dp_1_eq
private lemma a_qval_3 : (a 3 : ℚ) = (1260 : ℚ) := by
  have h := congrArg (Int.cast : ℤ → ℚ) a_val_3
  push_cast at h; exact h
private lemma a_val_4 : (a 4 : ℤ) = 3984 :=
  sumT_eq tbl2 3984 (by decide) 2 dp_2_eq
private lemma a_qval_4 : (a 4 : ℚ) = (3984 : ℚ) := by
  have h := congrArg (Int.cast : ℤ → ℚ) a_val_4
  push_cast at h; exact h
private lemma a_val_5 : (a 5 : ℤ) = 9900 :=
  sumT_eq tbl3 9900 (by decide) 3 dp_3_eq
private lemma a_qval_5 : (a 5 : ℚ) = (9900 : ℚ) := by
  have h := congrArg (Int.cast : ℤ → ℚ) a_val_5
  push_cast at h; exact h
private lemma a_val_6 : (a 6 : ℤ) = 21096 :=
  sumT_eq tbl4 21096 (by decide) 4 dp_4_eq
private lemma a_qval_6 : (a 6 : ℚ) = (21096 : ℚ) := by
  have h := congrArg (Int.cast : ℤ → ℚ) a_val_6
  push_cast at h; exact h
private lemma a_val_7 : (a 7 : ℤ) = 40376 :=
  sumT_eq tbl5 40376 (by decide) 5 dp_5_eq
private lemma a_qval_7 : (a 7 : ℚ) = (40376 : ℚ) := by
  have h := congrArg (Int.cast : ℤ → ℚ) a_val_7
  push_cast at h; exact h
private lemma a_val_8 : (a 8 : ℤ) = 71360 :=
  sumT_eq tbl6 71360 (by decide) 6 dp_6_eq
private lemma a_qval_8 : (a 8 : ℚ) = (71360 : ℚ) := by
  have h := congrArg (Int.cast : ℤ → ℚ) a_val_8
  push_cast at h; exact h
private lemma a_qone : (a 1 : ℚ) = (16 : ℚ) := by simp [a_one]
private def L (n : ℕ) (u v : Fin 16) : ℤ := dp (n + 6) u v - ((6 : ℤ) * (dp (n + 5) u v) - (15 : ℤ) * (dp (n + 4) u v) + (20 : ℤ) * (dp (n + 3) u v) - (15 : ℤ) * (dp (n + 2) u v) + (6 : ℤ) * (dp (n + 1) u v) - (dp (n + 0) u v))
private lemma L_base (u v : Fin 16) : L 0 u v = 0 := by
  simp only [L]
  rw [dp_6_eq, dp_5_eq, dp_4_eq, dp_3_eq, dp_2_eq, dp_1_eq, dp_0_eq]
  revert u v; decide
private lemma L_succ (n : ℕ) (h : ∀ u v : Fin 16, L n u v = 0) (u v : Fin 16) :
    L (n + 1) u v = 0 := by
  have hdp : ∀ m : ℕ, dp (n + 1 + m) u v = ((adj u v).map (fun w => dp (n + m) v w)).sum := by
    intro m
    rw [show n + 1 + m = (n + m) + 1 by omega, dp]
  simp only [L, hdp]
  have hlist : ∀ l : List (Fin 16),
      (∀ w ∈ l, dp (n + 6) v w - ((6 : ℤ) * (dp (n + 5) v w) - (15 : ℤ) * (dp (n + 4) v w) + (20 : ℤ) * (dp (n + 3) v w) - (15 : ℤ) * (dp (n + 2) v w) + (6 : ℤ) * (dp (n + 1) v w) - (dp (n + 0) v w)) = 0) →
      (l.map (fun w => dp (n + 6) v w)).sum - ((6 : ℤ) * ((l.map (fun w => dp (n + 5) v w)).sum) - (15 : ℤ) * ((l.map (fun w => dp (n + 4) v w)).sum) + (20 : ℤ) * ((l.map (fun w => dp (n + 3) v w)).sum) - (15 : ℤ) * ((l.map (fun w => dp (n + 2) v w)).sum) + (6 : ℤ) * ((l.map (fun w => dp (n + 1) v w)).sum) - ((l.map (fun w => dp (n + 0) v w)).sum)) = 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ihas =>
      have ha := hl a (by simp)
      have has := ihas (fun w hw => hl w (by simp [hw]))
      simp only [List.map_cons, List.sum_cons]
      linarith
  exact hlist (adj u v) (fun w _ => by simpa [L] using h v w)
private lemma L_shift (m : ℕ) (u v : Fin 16) : L (0 + m) u v = 0 := by
  induction m generalizing u v with
  | zero => exact L_base u v
  | succ m ih => exact L_succ (0 + m) ih u v
private lemma dp_rec_ge (k : ℕ) (hk : 6 ≤ k) (u v : Fin 16) :
    dp k u v = (6 : ℤ) * (dp (k - 1) u v) - (15 : ℤ) * (dp (k - 2) u v) + (20 : ℤ) * (dp (k - 3) u v) - (15 : ℤ) * (dp (k - 4) u v) + (6 : ℤ) * (dp (k - 5) u v) - (dp (k - 6) u v) := by
  have hk0 : k = (0 + (k - 6)) + 6 := by omega
  have hL := L_shift (k - 6) u v
  simp only [L] at hL
  have h0 : (0 + (k - 6) + 5) = k - 1 := by omega
  have h1 : (0 + (k - 6) + 4) = k - 2 := by omega
  have h2 : (0 + (k - 6) + 3) = k - 3 := by omega
  have h3 : (0 + (k - 6) + 2) = k - 4 := by omega
  have h4 : (0 + (k - 6) + 1) = k - 5 := by omega
  have h5 : (0 + (k - 6) + 0) = k - 6 := by omega
  rw [← hk0, h0, h1, h2, h3, h4, h5] at hL
  exact sub_eq_zero.mp hL
private lemma a_rec_ge (n : ℕ) (hn : 8 ≤ n) :
    (a n : ℤ) = (6 : ℤ) * ((a (n - 1) : ℤ)) - (15 : ℤ) * ((a (n - 2) : ℤ)) + (20 : ℤ) * ((a (n - 3) : ℤ)) - (15 : ℤ) * ((a (n - 4) : ℤ)) + (6 : ℤ) * ((a (n - 5) : ℤ)) - ((a (n - 6) : ℤ)) := by
  have ha0 : (a n : ℤ) = ∑ u : Fin 16, ∑ v : Fin 16, dp (n - 2) u v := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega, a_eq_sum_dp]
  have ha1 : (a (n - 1) : ℤ) = ∑ u : Fin 16, ∑ v : Fin 16, dp (n - 3) u v := by
    conv_lhs => rw [show n - 1 = (n - 3) + 2 by omega, a_eq_sum_dp]
  have ha2 : (a (n - 2) : ℤ) = ∑ u : Fin 16, ∑ v : Fin 16, dp (n - 4) u v := by
    conv_lhs => rw [show n - 2 = (n - 4) + 2 by omega, a_eq_sum_dp]
  have ha3 : (a (n - 3) : ℤ) = ∑ u : Fin 16, ∑ v : Fin 16, dp (n - 5) u v := by
    conv_lhs => rw [show n - 3 = (n - 5) + 2 by omega, a_eq_sum_dp]
  have ha4 : (a (n - 4) : ℤ) = ∑ u : Fin 16, ∑ v : Fin 16, dp (n - 6) u v := by
    conv_lhs => rw [show n - 4 = (n - 6) + 2 by omega, a_eq_sum_dp]
  have ha5 : (a (n - 5) : ℤ) = ∑ u : Fin 16, ∑ v : Fin 16, dp (n - 7) u v := by
    conv_lhs => rw [show n - 5 = (n - 7) + 2 by omega, a_eq_sum_dp]
  have ha6 : (a (n - 6) : ℤ) = ∑ u : Fin 16, ∑ v : Fin 16, dp (n - 8) u v := by
    conv_lhs => rw [show n - 6 = (n - 8) + 2 by omega, a_eq_sum_dp]
  rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6]
  have hsum : ∀ u v : Fin 16, dp (n - 2) u v = (6 : ℤ) * (dp (n - 3) u v) - (15 : ℤ) * (dp (n - 4) u v) + (20 : ℤ) * (dp (n - 5) u v) - (15 : ℤ) * (dp (n - 6) u v) + (6 : ℤ) * (dp (n - 7) u v) - (dp (n - 8) u v) := by
    intro u v
    have := dp_rec_ge (n - 2) (by omega) u v
    simpa only [show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega, show n - 2 - 3 = n - 5 by omega, show n - 2 - 4 = n - 6 by omega, show n - 2 - 5 = n - 7 by omega, show n - 2 - 6 = n - 8 by omega] using this
  simp only [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  try ring
private lemma a_rec (n : ℕ) (hn : 7 ≤ n) :
    (a n : ℤ) = (6 : ℤ) * ((a (n - 1) : ℤ)) - (15 : ℤ) * ((a (n - 2) : ℤ)) + (20 : ℤ) * ((a (n - 3) : ℤ)) - (15 : ℤ) * ((a (n - 4) : ℤ)) + (6 : ℤ) * ((a (n - 5) : ℤ)) - ((a (n - 6) : ℤ)) := by
  by_cases hge : 8 ≤ n
  · exact a_rec_ge n hge
  · interval_cases n
    norm_num [a_val_7, a_val_6, a_val_5, a_val_4, a_val_3, a_val_2, a_one]

private lemma coeff_mul_X_pow_exact (p : PowerSeries ℚ) (m k : ℕ) :
    PowerSeries.coeff k (p * PowerSeries.X ^ m) =
      if m ≤ k then PowerSeries.coeff (k - m) p else 0 := by
  rw [PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_X_pow]
  split_ifs with hm
  · rw [Finset.sum_eq_single (k - m, m)]
    · simp
    · rintro ⟨a, b⟩ hab hne
      have hab' : a + b = k := by simpa using hab
      have hb : b ≠ m := by intro heq; subst heq; exact hne (Prod.ext (by omega) rfl)
      simp [hb]
    · intro hmem; exfalso; apply hmem; simp [Nat.sub_add_cancel hm]
  · refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
    have hab' : a + b = k := by simpa using hab
    have hb : b ≠ m := by omega
    simp [hb]
private lemma coeff_mul_X_exact (p : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (p * PowerSeries.X) =
      if 1 ≤ k then PowerSeries.coeff (k - 1) p else 0 := by
  have h := coeff_mul_X_pow_exact p 1 k
  rwa [pow_one] at h
private noncomputable def A_ps : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
private noncomputable def D_ps : PowerSeries ℚ := 1 - (6 : PowerSeries ℚ) * PowerSeries.X + (15 : PowerSeries ℚ) * PowerSeries.X ^ 2 - (20 : PowerSeries ℚ) * PowerSeries.X ^ 3 + (15 : PowerSeries ℚ) * PowerSeries.X ^ 4 - (6 : PowerSeries ℚ) * PowerSeries.X ^ 5 + PowerSeries.X ^ 6
private noncomputable def N_ps : PowerSeries ℚ := (16 : PowerSeries ℚ) * PowerSeries.X + (160 : PowerSeries ℚ) * PowerSeries.X ^ 2 - (36 : PowerSeries ℚ) * PowerSeries.X ^ 3 - (56 : PowerSeries ℚ) * PowerSeries.X ^ 4 + (16 : PowerSeries ℚ) * PowerSeries.X ^ 5
private lemma A_mul_D_expand : A_ps * D_ps = A_ps - PowerSeries.C (6 : ℚ) * (A_ps * PowerSeries.X) + PowerSeries.C (15 : ℚ) * (A_ps * PowerSeries.X ^ 2) - PowerSeries.C (20 : ℚ) * (A_ps * PowerSeries.X ^ 3) + PowerSeries.C (15 : ℚ) * (A_ps * PowerSeries.X ^ 4) - PowerSeries.C (6 : ℚ) * (A_ps * PowerSeries.X ^ 5) + A_ps * PowerSeries.X ^ 6 := by
  simp only [D_ps, map_ofNat]
  ring
private lemma N_ps_expand : N_ps = PowerSeries.C (16 : ℚ) * PowerSeries.X + PowerSeries.C (160 : ℚ) * PowerSeries.X ^ 2 - PowerSeries.C (36 : ℚ) * PowerSeries.X ^ 3 - PowerSeries.C (56 : ℚ) * PowerSeries.X ^ 4 + PowerSeries.C (16 : ℚ) * PowerSeries.X ^ 5 := by
  simp only [N_ps, map_ofNat]
  try ring
private lemma coeff_A_mul_D (k : ℕ) :
    PowerSeries.coeff k (A_ps * D_ps) = PowerSeries.coeff k A_ps - (6 : ℚ) * (if 1 ≤ k then PowerSeries.coeff (k - 1) A_ps else 0) + (15 : ℚ) * (if 2 ≤ k then PowerSeries.coeff (k - 2) A_ps else 0) - (20 : ℚ) * (if 3 ≤ k then PowerSeries.coeff (k - 3) A_ps else 0) + (15 : ℚ) * (if 4 ≤ k then PowerSeries.coeff (k - 4) A_ps else 0) - (6 : ℚ) * (if 5 ≤ k then PowerSeries.coeff (k - 5) A_ps else 0) + (if 6 ≤ k then PowerSeries.coeff (k - 6) A_ps else 0) := by
  rw [A_mul_D_expand]
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul,
    coeff_mul_X_exact, coeff_mul_X_pow_exact]
private lemma coeff_N_ps (k : ℕ) :
    PowerSeries.coeff k N_ps = (16 : ℚ) * (if k = 1 then (1 : ℚ) else 0) + (160 : ℚ) * (if k = 2 then (1 : ℚ) else 0) - (36 : ℚ) * (if k = 3 then (1 : ℚ) else 0) - (56 : ℚ) * (if k = 4 then (1 : ℚ) else 0) + (16 : ℚ) * (if k = 5 then (1 : ℚ) else 0) := by
  rw [N_ps_expand]
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
private lemma coeff_A_ps (n : ℕ) :
    PowerSeries.coeff n A_ps = if n = 0 then (0 : ℚ) else (a n : ℚ) := by simp [A_ps]
private lemma A_mul_D_eq_N : A_ps * D_ps = N_ps := by
  apply PowerSeries.ext
  intro k
  rw [coeff_A_mul_D, coeff_N_ps]
  simp only [coeff_A_ps]
  by_cases hk : k < 7
  · interval_cases k <;> norm_num [a_qone, a_qval_2, a_qval_3, a_qval_4, a_qval_5, a_qval_6, a_qval_7]
  · have hk_ge : 7 ≤ k := by omega
    have hle1 : 1 ≤ k := by omega
    have hle2 : 2 ≤ k := by omega
    have hle3 : 3 ≤ k := by omega
    have hle4 : 4 ≤ k := by omega
    have hle5 : 5 ≤ k := by omega
    have hle6 : 6 ≤ k := by omega
    have hne1 : k ≠ 1 := by omega
    have hne2 : k ≠ 2 := by omega
    have hne3 : k ≠ 3 := by omega
    have hne4 : k ≠ 4 := by omega
    have hne5 : k ≠ 5 := by omega
    simp only [hle1, hle2, hle3, hle4, hle5, hle6, hne1, hne2, hne3, hne4, hne5, ite_true, ite_false]

    have hnz0 : k ≠ 0 := by omega
    have hnz1 : k - 1 ≠ 0 := by omega
    have hnz2 : k - 2 ≠ 0 := by omega
    have hnz3 : k - 3 ≠ 0 := by omega
    have hnz4 : k - 4 ≠ 0 := by omega
    have hnz5 : k - 5 ≠ 0 := by omega
    have hnz6 : k - 6 ≠ 0 := by omega
    simp only [hnz0, hnz1, hnz2, hnz3, hnz4, hnz5, hnz6, ite_false]
    have hrec := congrArg (Int.cast : ℤ → ℚ) (a_rec k hk_ge)
    push_cast at hrec
    rw [hrec]
    ring
private lemma gf_eq : A_ps = G := by
  have hN : N_ps = (4 * PowerSeries.X * (2 - PowerSeries.X) * (2 + 21 * PowerSeries.X + 6 * PowerSeries.X ^ 2 - 4 * PowerSeries.X ^ 3)) := by rw [N_ps_expand]; simp only [map_ofNat]; ring
  have hD : D_ps = (1 - PowerSeries.X) ^ 6 := by simp only [D_ps]; ring
  have hcc : PowerSeries.constantCoeff D_ps = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [D_ps]
  have hinv : D_ps * D_ps⁻¹ = 1 := PowerSeries.mul_inv_cancel D_ps (by rw [hcc]; exact one_ne_zero)
  calc A_ps = A_ps * (D_ps * D_ps⁻¹) := by rw [hinv, mul_one]
    _ = (A_ps * D_ps) * D_ps⁻¹ := by rw [mul_assoc]
    _ = N_ps * D_ps⁻¹ := by rw [A_mul_D_eq_N]
    _ = G := by rw [hN, hD]; rfl
private lemma closed_form (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = (5 / 6) * (n : ℚ) ^ 5 + 9 * (n : ℚ) ^ 4 + (91 / 6) * (n : ℚ) ^ 3 - 9 * (n : ℚ) ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 7
    · interval_cases n <;> norm_num [a_qone, a_qval_2, a_qval_3, a_qval_4, a_qval_5, a_qval_6]
    · have hn_rec : 7 ≤ n := by omega
      have hrec := congrArg (Int.cast : ℤ → ℚ) (a_rec n hn_rec)
      push_cast at hrec
      have ih1 := ih (n - 1) (by omega) (by omega)
      have ih2 := ih (n - 2) (by omega) (by omega)
      have ih3 := ih (n - 3) (by omega) (by omega)
      have ih4 := ih (n - 4) (by omega) (by omega)
      have ih5 := ih (n - 5) (by omega) (by omega)
      have ih6 := ih (n - 6) (by omega) (by omega)
      rw [ih1, ih2, ih3, ih4, ih5, ih6] at hrec
      have hc1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hc2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hc3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hc4 : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hc5 : ((n - 5 : ℕ) : ℚ) = (n : ℚ) - 5 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hc6 : ((n - 6 : ℕ) : ℚ) = (n : ℚ) - 6 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc1, hc2, hc3, hc4, hc5, hc6] at hrec
      rw [hrec]; ring

end Proof_oeis_a208284

theorem OMA.solution : type_of% @OMA.S_oeis_a208284.main :=
  ⟨Proof_oeis_a208284.a_rec, Proof_oeis_a208284.gf_eq, Proof_oeis_a208284.closed_form⟩

import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1
import Mathlib

-- Reduction Erdos101.erdos_101.R1.H2.R1.H1.R3.H2.R1.H2.R1
-- Credit: @drobison00

/-!
# Singularity, Complex Reducibility, and Horizontal-Line Reduction

We reduce `OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1.H2` by isolating:
- `H1`: boundedness of points on `F = 0` where `∂F/∂y = 0`, and finiteness of `S` when `F` fails to
  remain irreducible over `ℂ`.
- `H2`: the rigidity statement restricted to smooth, geometrically irreducible curves `F` with a
  dense family of four-point lines that are neither vertical nor horizontal.

In `main`, `ℂ`-reducibility gives `S.card ≤ K`, contradicting `ε n^2 < A.card ≤ S.card^2` for large `n`.
Deleting at most `K` bad points removes at most `K * n` lines, and deleting horizontal four-point
lines removes at most `n` lines, leaving `> (ε / 2) n^2` lines to invoke `H2`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators

/-- Bounded vertical-tangent locus and finiteness when `F` is reducible over `ℂ`. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ K : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ,
    Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
    ∀ S : Finset ℝ², (∀ p ∈ S, eval (fun i => p i) F = 0) →
      (S.filter (fun p => eval (fun i => p i) (pderiv 1 F) = 0)).card ≤ K ∧
      (¬ Irreducible (F.map (algebraMap ℝ ℂ)) → S.card ≤ K)

/-- Elekes-Szabó rigidity on smooth geometrically irreducible curves with non-vertical and
non-horizontal four-point lines. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ,
        Irreducible F → Irreducible (F.map (algebraMap ℝ ℂ)) →
        4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0 ∧ eval (fun i => p i) (pderiv 1 F) ≠ 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
          ε * (n : ℝ) ^ 2 < (A.card : ℝ) →
          ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
            {p : ℝ² | eval (fun i => p i) F = 0 ∧ eval (fun i => p i) P = 0}.Infinite

lemma card_lines_le_sq {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    A.card ≤ S.card * S.card := by
  have hsub : A ⊆ (S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2]) := by
    intro L hL
    obtain ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩ := hA L hL
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩
  calc
    A.card ≤ ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2])).card := Finset.card_le_card hsub
    _ ≤ (S ×ˢ S).card := Finset.card_image_le
    _ = S.card * S.card := Finset.card_product S S

lemma card_lines_hitting_le {S B : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (A.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * S.card := by
  have hsub : A.filter (fun L => ∃ b ∈ B, b ∈ L) ⊆
      (B ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2]) := by
    intro L hL
    obtain ⟨hLA, b, hbB, hbL⟩ := Finset.mem_filter.mp hL
    have h4 : (S.filter (fun p => p ∈ L)).card = 4 :=
      OMA.R_Erdos101_erdos_101_R1.four_points (hA L hLA)
    obtain ⟨q, hqF, hqb⟩ := Finset.exists_mem_ne (by omega : 1 < (S.filter (fun p => p ∈ L)).card) b
    obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp hqF
    have hline : line[ℝ, b, q] = L :=
      OMA.R_Erdos101_erdos_101_R1.line_through (hA L hLA) hbL hqL hqb.symm
    exact Finset.mem_image.mpr ⟨(b, q), Finset.mem_product.mpr ⟨hbB, hqS⟩, hline⟩
  calc
    (A.filter (fun L => ∃ b ∈ B, b ∈ L)).card
        ≤ ((B ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2])).card := Finset.card_le_card hsub
    _ ≤ (B ×ˢ S).card := Finset.card_image_le
    _ = B.card * S.card := Finset.card_product B S

lemma horiz_mem_iff {p q : ℝ²} (hne : p ≠ q) (hy : p 1 = q 1) (r : ℝ²) :
    r ∈ line[ℝ, p, q] ↔ r 1 = p 1 := by
  have hx : q 0 - p 0 ≠ 0 := by
    intro h0
    apply hne
    ext i
    fin_cases i
    · exact sub_eq_zero.mp h0 |>.symm
    · exact hy
  constructor
  · intro hr
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
    rw [← ht]
    simp [AffineMap.lineMap_apply, hy]
  · intro hr1
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply]
      field_simp [hx]
      ring
    · simp [AffineMap.lineMap_apply, hy, hr1]

lemma card_horiz_lines_le {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)).card ≤ S.card := by
  let Ah := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let ycoord : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    if h : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1 then h.choose 1 else 0
  have hchar : ∀ L ∈ Ah, ∃ p ∈ S, ycoord L = p 1 ∧ ∀ r : ℝ², r ∈ L ↔ r 1 = ycoord L := by
    intro L hL
    have hL' := Finset.mem_filter.mp hL
    have hex : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1 := hL'.2
    let p := hex.choose
    have hpS : p ∈ S := hex.choose_spec.1
    obtain ⟨q, hqS, hpL, hqL, hpq, hy⟩ := hex.choose_spec.2
    have hyc : ycoord L = p 1 := by simp [ycoord, hex, p]
    refine ⟨p, hpS, hyc, fun r => ?_⟩
    have hline : line[ℝ, p, q] = L :=
      OMA.R_Erdos101_erdos_101_R1.line_through (hA L hL'.1) hpL hqL hpq
    rw [← hline, horiz_mem_iff hpq hy r, ← hyc, hline]
  have hmap : Set.MapsTo ycoord (Ah : Set (AffineSubspace ℝ ℝ²)) (S.image (fun p => p 1) : Set ℝ) := by
    intro L hL
    obtain ⟨p, hpS, hyc, _⟩ := hchar L hL
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hpS, hyc.symm⟩)
  have hinj : Set.InjOn ycoord (Ah : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    obtain ⟨_, _, _, hc1⟩ := hchar L1 hL1
    obtain ⟨_, _, _, hc2⟩ := hchar L2 hL2
    ext r
    rw [hc1 r, hc2 r, heq]
  calc
    Ah.card ≤ (S.image (fun p => p 1)).card := Finset.card_le_card_of_injOn ycoord hmap hinj
    _ ≤ S.card := Finset.card_image_le

lemma linesWithPointsFor_sdiff {S B : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hno : ∀ b ∈ B, b ∉ L) :
    L ∈ linesWithPointsFor 4 ((S \ B : Finset ℝ²) : Set ℝ²) := by
  obtain ⟨⟨p, hp, q, hq, hpq, hline⟩, h4⟩ := hL
  have hset : (L : Set ℝ²) ∩ ((S \ B : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext r
    simp only [Set.mem_inter_iff, Finset.mem_sdiff, SetLike.mem_coe]
    constructor
    · rintro ⟨hrL, hrS, _⟩
      exact ⟨hrL, hrS⟩
    · rintro ⟨hrL, hrS⟩
      exact ⟨hrL, hrS, fun hrB => hno r hrB hrL⟩
  refine ⟨⟨p, ?_, q, ?_, hpq, hline⟩, ?_⟩
  · have hpL : p ∈ L := by rw [← hline]; exact left_mem_affineSpan_pair ℝ p q
    exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hp, fun hpB => hno p hpB hpL⟩)
  · have hqL : q ∈ L := by rw [← hline]; exact right_mem_affineSpan_pair ℝ p q
    exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hq, fun hqB => hno q hqB hqL⟩)
  · rw [hset]
    exact h4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1.H2 := by
  intro h1 h2 d ε hε
  obtain ⟨K, hK⟩ := h1 d
  obtain ⟨N₀, hN₀⟩ := h2 d (ε / 2) (half_pos hε)
  let N₁ : ℕ := Nat.ceil (((K : ℝ) ^ 2) / ε) + 1
  let N₂ : ℕ := Nat.ceil ((2 * ((K : ℝ) + 1)) / ε) + 1
  refine ⟨max N₀ (max N₁ N₂), ?_⟩
  intro n hn S hSn hcap F hF hF4 hFd hvan A hA hdense
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (by omega) hn₁
    exact_mod_cast (show 0 < n by omega)
  have hK_all := hK F hF hF4 hFd S hvan
  have hC_irr : Irreducible (F.map (algebraMap ℝ ℂ)) := by
    by_contra hred
    have hSK : S.card ≤ K := hK_all.2 hred
    have hAc : A.card ≤ K * K := (card_lines_le_sq (fun L hL => (hA L hL).1)).trans
      (Nat.mul_le_mul hSK hSK)
    have hAcR : (A.card : ℝ) ≤ (K : ℝ) ^ 2 := by
      have : (A.card : ℝ) ≤ (K * K : ℕ) := by exact_mod_cast hAc
      push_cast at this
      nlinarith
    have hc1 : ((K : ℝ) ^ 2) / ε < (n : ℝ) := by
      have hceil : ((K : ℝ) ^ 2) / ε ≤ (Nat.ceil (((K : ℝ) ^ 2) / ε) : ℝ) := Nat.le_ceil _
      have hlt_nat : Nat.ceil (((K : ℝ) ^ 2) / ε) < n := by dsimp [N₁] at hn₁; omega
      have hlt : (Nat.ceil (((K : ℝ) ^ 2) / ε) : ℝ) < (n : ℝ) := by exact_mod_cast hlt_nat
      exact lt_of_le_of_lt hceil hlt
    have hK2 : (K : ℝ) ^ 2 < ε * (n : ℝ) := by
      have := (div_lt_iff₀ hε).mp hc1
      linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := le_trans (by omega) hn₁
      exact_mod_cast this
    have hK2n : (K : ℝ) ^ 2 < ε * (n : ℝ) ^ 2 := by nlinarith
    linarith
  let B := S.filter (fun p => eval (fun i => p i) (pderiv 1 F) = 0)
  have hBK : B.card ≤ K := hK_all.1
  let S' := S \ B
  have hS'n : S'.card ≤ n := (Finset.card_le_card Finset.sdiff_subset).trans hSn
  have hS'cap : NonCollinearFor 5 (S' : Set ℝ²) := by
    intro P hP hPfin hPcard
    exact hcap P (hP.trans (Finset.coe_subset.mpr Finset.sdiff_subset)) hPfin hPcard
  have hS'van : ∀ p ∈ S', eval (fun i => p i) F = 0 ∧ eval (fun i => p i) (pderiv 1 F) ≠ 0 := by
    intro p hp
    obtain ⟨hpS, hpB⟩ := Finset.mem_sdiff.mp hp
    refine ⟨hvan p hpS, fun h0 => hpB (Finset.mem_filter.mpr ⟨hpS, h0⟩)⟩
  let Abad := A.filter (fun L => ∃ b ∈ B, b ∈ L)
  let Ahoriz := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let A' := (A \ Abad) \ Ahoriz
  have hAbad : Abad.card ≤ K * n := (card_lines_hitting_le (fun L hL => (hA L hL).1)).trans
    (Nat.mul_le_mul hBK hSn)
  have hAhoriz : Ahoriz.card ≤ n := (card_horiz_lines_le (fun L hL => (hA L hL).1)).trans hSn
  have hAcov : A ⊆ A' ∪ (Abad ∪ Ahoriz) := by
    intro L hL
    by_cases hb : L ∈ Abad
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hb)
    · by_cases hh : L ∈ Ahoriz
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hh)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hL, hb⟩, hh⟩)
  have hAcard_nat : A.card ≤ A'.card + (Abad.card + Ahoriz.card) :=
    (Finset.card_le_card hAcov).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have hAcard_R : (A.card : ℝ) ≤ (A'.card : ℝ) + ((K : ℝ) + 1) * (n : ℝ) := by
    have h1' : (A.card : ℝ) ≤ (A'.card : ℝ) + ((Abad.card : ℝ) + (Ahoriz.card : ℝ)) := by
      exact_mod_cast hAcard_nat
    have h2' : (Abad.card : ℝ) ≤ (K : ℝ) * (n : ℝ) := by exact_mod_cast hAbad
    have h3' : (Ahoriz.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hAhoriz
    linarith
  have hc2 : (2 * ((K : ℝ) + 1)) / ε < (n : ℝ) := by
    have hceil : (2 * ((K : ℝ) + 1)) / ε ≤ (Nat.ceil ((2 * ((K : ℝ) + 1)) / ε) : ℝ) := Nat.le_ceil _
    have hlt_nat : Nat.ceil ((2 * ((K : ℝ) + 1)) / ε) < n := by dsimp [N₂] at hn₂; omega
    have hlt : (Nat.ceil ((2 * ((K : ℝ) + 1)) / ε) : ℝ) < (n : ℝ) := by exact_mod_cast hlt_nat
    exact lt_of_le_of_lt hceil hlt
  have hlin : ((K : ℝ) + 1) * (n : ℝ) < (ε / 2) * (n : ℝ) ^ 2 := by
    have hkn : 2 * ((K : ℝ) + 1) < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hc2
    nlinarith
  have hA'dense : (ε / 2) * (n : ℝ) ^ 2 < (A'.card : ℝ) := by linarith
  have hA'lines : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (S' : Set ℝ²) ∧
      ∀ p ∈ S', ∀ q ∈ S', p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1 := by
    intro L hL
    obtain ⟨hL1, hnh⟩ := Finset.mem_sdiff.mp hL
    obtain ⟨hLA, hnb⟩ := Finset.mem_sdiff.mp hL1
    have hnoB : ∀ b ∈ B, b ∉ L := fun b hbB hbL => hnb (Finset.mem_filter.mpr ⟨hLA, b, hbB, hbL⟩)
    refine ⟨linesWithPointsFor_sdiff (hA L hLA).1 hnoB, ?_⟩
    intro p hp q hq hpL hqL hpq
    have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
    have hqS : q ∈ S := (Finset.mem_sdiff.mp hq).1
    refine ⟨(hA L hLA).2 p hpS q hqS hpL hqL hpq, ?_⟩
    intro hy
    exact hnh (Finset.mem_filter.mpr ⟨hLA, p, hpS, q, hqS, hpL, hqL, hpq, hy⟩)
  exact hN₀ n hn₀ S' hS'n hS'cap F hF hC_irr hF4 hFd hS'van A' hA'lines hA'dense

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1_H2_R1

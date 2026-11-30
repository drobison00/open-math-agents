import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R1

/-! Two distinct lines intersect in at most one point. Count their ordered endpoint choices. -/

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R1.H1 := by
  classical
  intro T B h
  let U := T \ B
  have witnesses (p : U) := h p p.property
  choose a ha b hb c hc d hd hab hcd distinct on₁ on₂ using witnesses
  let f (p : U) : (B × B) × (B × B) :=
    ((⟨a p, ha p⟩, ⟨b p, hb p⟩), (⟨c p, hc p⟩, ⟨d p, hd p⟩))
  have inj : Function.Injective f := by
    intro p q e
    by_contra ne
    have hne : (p : ℝ²) ≠ q := fun eq => ne (Subtype.ext eq)
    have ea := congrArg (fun v : (B × B) × (B × B) => (v.1.1 : ℝ²)) e
    have eb := congrArg (fun v : (B × B) × (B × B) => (v.1.2 : ℝ²)) e
    have ec := congrArg (fun v : (B × B) × (B × B) => (v.2.1 : ℝ²)) e
    have ed := congrArg (fun v : (B × B) × (B × B) => (v.2.2 : ℝ²)) e
    change a p = a q at ea
    change b p = b q at eb
    change c p = c q at ec
    change d p = d q at ed
    have first := affineSpan_pair_eq_of_mem_of_mem_of_ne (on₁ p)
      (show (q : ℝ²) ∈ line[ℝ, a p, b p] by simpa only [ea, eb] using on₁ q) hne
    have second := affineSpan_pair_eq_of_mem_of_mem_of_ne (on₂ p)
      (show (q : ℝ²) ∈ line[ℝ, c p, d p] by simpa only [ec, ed] using on₂ q) hne
    exact distinct p (first.symm.trans second)
  simpa [U, Fintype.card_prod, pow_succ, mul_assoc] using Fintype.card_le_of_injective f inj

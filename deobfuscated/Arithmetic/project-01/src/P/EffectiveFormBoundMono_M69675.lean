module
public import P.SelectedMinor_M87471

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_polynomial_condition_2

open MvPolynomial Matrix w_arith.V.EffectiveForm_1

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional_1 e t) (he : e ≤ e') :
    Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, effective_form_bound_mono hb he, hz⟩

theorem alg_111 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : Alg_102 g y x)
    (hg : g ≤ g') : Alg_102 g' y x :=
  exceptional_mono_1 h hg

theorem valuation_condition_mono_1 {s s' ρ b : ℕ} {ι α β γ K : Type} [Field K] [CharZero K] {w : ι → K} {θ : α → ι}
    {u : β → ι} {v : γ → ι} (h : weighted_index_condition s ρ b w θ u v) (hs : s ≤ s') : weighted_index_condition s' ρ b w θ u v :=
  fun p _ hp => h p (lt_of_le_of_lt hs hp)

section Maps
variable {R S Q : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g k : ℕ} (A : Fin g → Q → R) (col : Fin k → Q)
  (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)

theorem map_selected_minor : (selected_minor A col σ).map φ = selected_minor (fun j q => φ (A j q)) col σ := by
  ext i j
  simp [selected_minor]

theorem map_selected_minor_det : φ (selected_minor A col σ).det = (selected_minor (fun j q => φ (A j q)) col σ).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_selected_minor]

theorem map_complementary_minor_entry (i : Fin (g - k)) (j : Fin g) :
    φ (complementary_minor_entry A col σ i j) = complementary_minor_entry (fun j q => φ (A j q)) col σ i j := by
  unfold complementary_minor_entry
  rcases σ.symm j with i' | s
  · simp only [Sum.elim_inl]
    split_ifs
    · exact map_selected_minor_det φ A col σ
    · exact map_zero φ
  · have h : (selected_minor (fun j q => φ (A j q)) col σ).adjugate = (selected_minor A col σ).adjugate.map φ := by
      rw [← map_selected_minor, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply]
    simp [h, vecMul, dotProduct, map_sum]

end Maps

theorem det_div_rows_mul_pow {K : Type} [Field K] {r k g : ℕ} (σ : Fin r ⊕ Fin k ≃ Fin g) (ν : Fin r → Fin g → K)
    (C : Fin k → Fin g → K) {μ : K} (hμ : μ ≠ 0) :
    (Matrix.of fun a b => Sum.elim (fun i j => ν i j / μ) C a (σ b)).det * μ ^ r =
      (Matrix.of fun a b => Sum.elim ν C a (σ b)).det := by
  have h : (Matrix.of fun a b => Sum.elim (fun i j => ν i j / μ) C a (σ b)) =
      Matrix.diagonal (Sum.elim (fun _ => μ⁻¹) fun _ => 1) * Matrix.of fun a b => Sum.elim ν C a (σ b) := by
    ext a b
    rcases a with i | i <;> simp [Matrix.diagonal_mul, div_eq_inv_mul]
  rw [h, det_mul, det_diagonal, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_const_one,
    mul_one]
  rw [one_pow, mul_one, mul_comm, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hμ, one_pow, one_mul]

end w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_polynomial_condition_2

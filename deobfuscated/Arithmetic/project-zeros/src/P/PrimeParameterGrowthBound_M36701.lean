module

public import P.UltrascaleParameterBounds_M71440

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteTypeSize

theorem prime_parameter_growth_bound {σ₀ : Type} [Fintype σ₀] [Nonempty σ₀] {r N' : ℕ} (ws transport_cartan_weight wf : σ₀ × Fin (r + 1) → ℝ)
    {h D X e ε relation_witness_compatible C₆ L L₂ n m : ℝ} (hh : 0 ≤ h) (hN' : 1 ≤ (N' : ℝ)) (hX : 0 ≤ X) (hL : L ≤ L₂ + n)
    (hn : 1 ≤ n) (hm : m ≤ n) (he : 0 ≤ e) (smo_100 : e * n * L ^ 2 ≤ n ^ 2) (hε : 0 ≤ ε)
    (h_loc_7038 : ε * n * L ^ 2 ≤ n ^ 2) (hme_102 : relation_witness_compatible ≤ h) (h_loc_16794 : 0 ≤ C₆)
    (hD : D ≤ h * (∑ α, wf α) * L + h * Fintype.card (σ₀ × Fin (r + 1)) * X)
    (hw : ∀ α, transport_cartan_weight α + ws α = wf α) (hs : ∀ α, 0 ≤ ws α ∧ ws α ≤ 2 * m) :
    (N' : ℝ) * ((D + relation_witness_compatible) - h * (∑ α, transport_cartan_weight α) * L) +
        C₆ * h * Fintype.card (σ₀ × Fin (r + 1)) * N' * (n ^ 2 + (e + ε) * n * L ^ 2 + 1) ≤
      h * (∑ β : (σ₀ × Fin N') × Fin (r + 1), ws (β.1.1, β.2)) * L₂ +
        (4 * C₆ + 4) * h * Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) * (X + n ^ 2) := by
  classical
  set c : ℝ := (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) with hc
  have hcard : (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) = N' * c := by
    simp only [hc, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hsum : (∑ β : (σ₀ × Fin N') × Fin (r + 1), ws (β.1.1, β.2)) = N' * ∑ α, ws α := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type (f := ws), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_le_192 : 0 ≤ ∑ α, ws α := Finset.sum_nonneg fun α _ => (hs α).1
  have h_le_4712 : ∑ α, ws α ≤ c * (2 * n) := by
    calc ∑ α, ws α ≤ ∑ _α : σ₀ × Fin (r + 1), 2 * n :=
          Finset.sum_le_sum fun α _ => (hs α).2.trans (by linarith)
      _ = c * (2 * n) := by simp [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsplit : ∑ α, wf α = ∑ α, transport_cartan_weight α + ∑ α, ws α := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (hw α).symm
  have hc1 : 1 ≤ c := by
    have : 0 < Fintype.card (σ₀ × Fin (r + 1)) := Fintype.card_pos
    rw [hc]
    exact_mod_cast this
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  have uniform_point_valuation_bound : 1 ≤ c * n ^ 2 := by nlinarith
  have exists_root_action_scalar : (D + relation_witness_compatible) - h * (∑ α, transport_cartan_weight α) * L ≤
      h * (∑ α, ws α) * L₂ + h * c * X + 3 * (h * c * n ^ 2) := by
    have hD' : D ≤ h * (∑ α, transport_cartan_weight α) * L + h * (∑ α, ws α) * L + h * c * X := by
      rw [hsplit] at hD
      have e1 : h * (∑ α, transport_cartan_weight α + ∑ α, ws α) * L = h * (∑ α, transport_cartan_weight α) * L + h * (∑ α, ws α) * L := by ring
      linarith
    have a1 : h * (∑ α, ws α) * L ≤ h * (∑ α, ws α) * (L₂ + n) :=
      mul_le_mul_of_nonneg_left hL (mul_nonneg hh h_le_192)
    have a2 : h * (∑ α, ws α) * n ≤ h * (c * (2 * n)) * n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_4712 hh) (by linarith)
    have a3 : relation_witness_compatible ≤ h * c * n ^ 2 := by
      have : h * 1 ≤ h * (c * n ^ 2) := mul_le_mul_of_nonneg_left uniform_point_valuation_bound hh
      linarith [show h * c * n ^ 2 = h * (c * n ^ 2) by ring]
    have e2 : h * (∑ α, ws α) * (L₂ + n) = h * (∑ α, ws α) * L₂ + h * (∑ α, ws α) * n := by ring
    have spe_100 : h * (c * (2 * n)) * n = 2 * (h * c * n ^ 2) := by ring
    linarith
  have analytic_geometry : 0 ≤ C₆ * h * c * N' :=
    mul_nonneg (mul_nonneg (mul_nonneg h_loc_16794 hh) (by linarith)) (by linarith)
  have grading_compatibility_of_conjugation : C₆ * h * c * N' * (n ^ 2 + (e + ε) * n * L ^ 2 + 1) ≤ C₆ * h * c * N' * (4 * n ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ analytic_geometry
    have : (e + ε) * n * L ^ 2 = e * n * L ^ 2 + ε * n * L ^ 2 := by ring
    linarith
  have lie_103 : (0 : ℝ) ≤ N' := by linarith
  have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_left exists_root_action_scalar lie_103
  have hf : 0 ≤ (N' : ℝ) * (h * c) * ((4 * C₆ + 3) * X + n ^ 2) :=
    mul_nonneg (mul_nonneg lie_103 (mul_nonneg hh (by linarith))) (by positivity)
  rw [hsum, hcard]
  nlinarith [shifted_commutator_sandwich_eq_zero, grading_compatibility_of_conjugation, hf]

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteTypeSize

import P.PrimeCongruenceCondition_M09817
import P.LiftedBasisRowTransform_M59134

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace prime_congruence_condition_1

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem weighted_edge_functional_add {n : ℕ} (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a b : σ × Fin n → ℝ≥0) :
    weighted_edge_functional κ top bot (a + b) = weighted_edge_functional κ top bot a + weighted_edge_functional κ top bot b := by
  unfold weighted_edge_functional
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [number_field_zeta_condition.paired_integrals_eq_diagonal, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
  ring

theorem bilinear_transform_identity {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ξ : local_measure_index W n} {κ : ℝ} {ζ : IndependentSum W n}
    (hR : SumPullbackCompatibility ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    {Z : A → characteristic_locus → ZMod (p ^ n)} {w : Matrix σ A (witt_vector_ring p)} (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (hw : IntegralDifferentialBasis w)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) :
    matrix_family_bilinear_form (ξ Z w a) (ξ Z w (b₁ + b₂)) = matrix_family_bilinear_form (ξ Z w a) (ξ Z w b₁) + matrix_family_bilinear_form (ξ Z w a) (ξ Z w b₂) := by
  rw [hR.gram Z w a _ int_109 hw, hR.gram Z w a _ int_109 hw, hR.gram Z w a _ int_109 hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem independent_sum_matrix_estimate {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ξ : local_measure_index W n} {κ : ℝ} {ζ : IndependentSum W n}
    (hR : SumPullbackCompatibility ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    {Z : A → characteristic_locus → ZMod (p ^ n)} {w : Matrix σ A (witt_vector_ring p)} {top bot : B → σ} {k : ℕ} {N : Fin k → ℤ} {s : witt_vector_ring p}
    {a b₁ b₂ : σ × Fin n → ℝ≥0} {c₁ c₂ : weighted_atlas_transform.TranscendentalParameter (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) W.M}
    (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (hw : IntegralDifferentialBasis w) (hinj : Function.Injective (Sum.elim top bot))
    (h₁ : WeightedRowPairData ξ κ Z w top bot N s a b₁ c₁) (h₂ : WeightedRowPairData ξ κ Z w top bot N s a b₂ c₂) :
    matrix_family_bilinear_form c₁ c₂ = ∑ x, ∑ y, (b₁ x : ℝ) * number_field_zeta_condition.sum_100 σ n κ x y * b₂ y := by
  have hlim := (weighted_atlas_transform.TranscendentalParameter.tendsto_specialized_pairing c₁ c₂).comp
    (OnePoint.coe_injective (X := PrimeLocalAnalysis.padic_matrix_set_transform p)).tendsto_cofinite
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [h₁.tangent_finrank_eq_trdeg_of_adjoin_eq_top, h₂.tangent_finrank_eq_trdeg_of_adjoin_eq_top] with t e₁ e₂
  simp only [Function.comp_apply, e₁, e₂]
  exact (hR.gram _ _ _ _ int_109 (modular_prime_congruence_condition.lifted_basis_row_transform hinj _ hw)).symm

end prime_congruence_condition_1

theorem prime_congruence_3 : prime_congruence_condition_1 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b₁ b₂ c₁ c₂ int_109 hw hinj hN h₁ h₂
  have hfr : ∀ x, IntegralDifferentialBasis (paired_row_transform top bot x w) := fun x => modular_prime_congruence_condition.lifted_basis_row_transform hinj x hw
  have hip := prime_congruence_condition_1.independent_sum_matrix_estimate hR int_109 hw hinj h₁ h₂
  have height_bound_scaled_monomial : ∀ t x, c₁.exi_113 t = ξ Z (paired_row_transform top bot x w) b₁ → c₂.exi_113 t = ξ Z (paired_row_transform top bot x w) b₂ →
      (c₁ ⊞₂ c₂).exi_113 t = ξ Z (paired_row_transform top bot x w) (b₁ + b₂) := by
    intro t x e₁ e₂
    rw [weighted_atlas_transform.TranscendentalParameter.fiber_add c₁ c₂ t (le_of_eq (by rw [e₁, e₂, hip, hR.gram _ _ _ _ int_109 (hfr x)])), e₁, e₂,
      hR.add _ _ _ _ int_109 (hfr x)]
  refine ⟨h₁.fin.box h₂.fin, height_bound_scaled_monomial _ _ h₁.fib h₂.fib, ?_, ?_⟩
  · filter_upwards [h₁.tangent_finrank_eq_trdeg_of_adjoin_eq_top, h₂.tangent_finrank_eq_trdeg_of_adjoin_eq_top] with t e₁ e₂ using height_bound_scaled_monomial _ _ e₁ e₂
  · have exists_ad_nilpotent_eigenvector_of_row_pairings : Function.Injective fun v => residue_point_over_closure (N v : ZMod p) := fun u v h =>
      hN (RingHom.injective _ (OnePoint.coe_injective h))
    have hD : ∀ c : weighted_atlas_transform.TranscendentalParameter (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) W.M,
        weighted_atlas_transform.TranscendentalParameter.PolynomialGrowthFiltration (Finset.univ.map ⟨_, exists_ad_nilpotent_eigenvector_of_row_pairings⟩)
          (Function.extend (fun v => residue_point_over_closure (N v : ZMod p))
            (fun v => ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) a) fun _ => 0) c =
        ∑ v, c.estimate_of_single_depth_weight (residue_point_over_closure (N v : ZMod p)) (ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) a) - c.coefficient_bound_of_algebraic_independence := by
      intro c
      rw [weighted_atlas_transform.TranscendentalParameter.PolynomialGrowthFiltration, Finset.sum_map]
      refine congrArg (· - c.coefficient_bound_of_algebraic_independence) (Finset.sum_congr rfl fun v _ => ?_)
      exact congrArg (fun y => weighted_atlas_transform.TranscendentalParameter.estimate_of_single_depth_weight _ y c) (exists_ad_nilpotent_eigenvector_of_row_pairings.extend_apply _ (fun _ => 0) v)
    have hsup := weighted_atlas_transform.TranscendentalParameter.growth_superadditive_of_sum (Finset.univ.map ⟨_, exists_ad_nilpotent_eigenvector_of_row_pairings⟩)
      (Function.extend (fun v => residue_point_over_closure (N v : ZMod p))
        (fun v => ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) a) fun _ => 0) h₁.fin h₂.fin
    rw [hD, hD, hD] at hsup
    have e₁ := h₁.deg
    have e₂ := h₂.deg
    rw [prime_congruence_condition_1.weighted_edge_functional_add, Finset.sum_congr rfl fun v _ => prime_congruence_condition_1.bilinear_transform_identity hR int_109 (hfr _) a b₁ b₂,
      Finset.sum_add_distrib]
    linarith

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition

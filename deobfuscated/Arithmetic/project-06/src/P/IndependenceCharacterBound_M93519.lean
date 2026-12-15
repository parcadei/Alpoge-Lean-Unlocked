import P.PrimeCongruenceCondition_M78966
import P.LiftedBasisRowTransform_M90449

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace residue_approximation_transfer

theorem independence_character_bound {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n}
    {ξ : local_measure_index W n} {κ : ℝ} (hR : SumPullbackCompatibility ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] {Z : A → characteristic_locus → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) {w w' : Matrix σ A (witt_vector_ring p)}
    (hw : IntegralDifferentialBasis w) (hw' : IntegralDifferentialBasis w') (a : σ × Fin n → ℝ≥0) :
    matrix_family_bilinear_form (ξ Z w' a) (ξ Z w' a) = isi_100 (ξ Z w a) ^ 2 := by
  rw [← pairing_self_eq_norm_sq, hR.gram Z w' a a int_109 hw', hR.gram Z w a a int_109 hw]

theorem frobenius_transport_property {p : ℕ} [Fact p.Prime] (W : PrimeLocalAnalysis.prime_measure_space_2 p) {k : ℕ}
    {N : Fin k → OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)} (hN : Function.Injective N) (u : Fin k → W.M.F)
    (c : weighted_atlas_transform.TranscendentalParameter (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) W.M) (hc : c.transcendental_parameter_condition) (s : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    ∑ v, c.estimate_of_single_depth_weight (N v) (u v) - c.coefficient_bound_of_algebraic_independence ≤ matrix_family_bilinear_form (perfect_field_interpolant p N u s) (c.exi_113 s) := by
  classical
  have hle := (PrimeLocalAnalysis.transcendental_submodule_condition p (Finset.univ.image N) (Function.extend N u 0)).le c hc
  rw [weighted_atlas_transform.TranscendentalParameter.PolynomialGrowthFiltration, Finset.sum_image hN.injOn] at hle
  simp only [hN.extend_apply] at hle
  have hlo_133 := weighted_atlas_transform.TranscendentalParameter.bilinear_form_le_specialization c (PrimeLocalAnalysis.linear_relation_space p (Finset.univ.image N) (Function.extend N u 0)) s
  rw [PrimeLocalAnalysis.finite_fiber_map_eq_modification] at hlo_133
  unfold perfect_field_interpolant
  rw [matrix_family_pairing_comm]
  linarith

end residue_approximation_transfer

open residue_approximation_transfer in
theorem transfer_residue_approximation : residue_approximation_transfer := by
  intro p _ _ W n ξ κ ζ hR hW A σ B _ _ _ _ _ Z w a top bot k N s int_109 hw hinj hI hN hs
  obtain ⟨c, hc⟩ := hW Z w a top bot k N s int_109 hw hinj hI hN hs
  have hK : Function.Injective (fun v => residue_point_over_closure (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  have key := frobenius_transport_property W hK (fun v => ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) a) c hc.fin (witt_to_projective_point s)
  rw [hc.fib] at key
  have exists_weighted_homogeneous_monic_relation := hc.deg
  simp only [independence_character_bound hR int_109 hw (NumberFieldPrimeSets.prime_ramification_condition_2.lifted_basis_row_transform hinj _ hw), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at exists_weighted_homogeneous_monic_relation
  linarith

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition

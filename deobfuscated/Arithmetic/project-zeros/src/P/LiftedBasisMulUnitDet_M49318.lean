module

public import P.FiniteMatrixCondition_M52442
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.InvFunApplyProjectiveLift_M51185
public import P.AdjointRelationOfTraceSqEq_M13756
public import P.EtaleSolutionProductRatio_M96269
public import P.ExistsBoundAfterMatrixMap_M80787
public import P.SquareCornerBounds_M94311

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

namespace translated_frame_mul_1

variable {p : ℕ} [Fact p.Prime] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ}

theorem lifted_basis_mul_unit_det {σ B : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (witt_vector_ring p)} {g : Matrix B B (witt_vector_ring p)}
    (hL : IntegralDifferentialBasis L) (hg : IsUnit g.det) : IntegralDifferentialBasis (L * g) := by
  set r : witt_vector_ring p →+* PrimeLocalAnalysis.padic_matrix_set_transform p := WittVector.constantCoeff with hr
  have hu : IsUnit (g.map r) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [RingHom.map_det] using hg.map r
  have hinj : LinearMap.ker (Matrix.vecMulLinear (g.map r)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_of_isUnit hu)
  have key := hL.map' _ hinj
  unfold IntegralDifferentialBasis
  convert key using 1
  ext α l
  simp only [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Function.comp_apply, Matrix.map_apply]
  simp only [hr, ← WittVector.constantCoeff_apply, map_sum, map_mul]

theorem measure_projection_identity (x : W.M.F) : induced_element_map (Fin_101.is_measure_preserving.analytic_at_matrix_of W.M) x = x := Mri_100.ext (funext fun _ => rfl)

theorem induced_map_comp {φ ψ : W.M.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ) (hψ : Fin_101.is_measure_preserving ψ) (x : W.M.F) :
    induced_element_map (hφ.comp hψ) x = induced_element_map hψ (induced_element_map hφ x) := Mri_100.ext (funext fun _ => rfl)

theorem square_corner_bounds_self (x : W.M.F) {c : ℝ} (hc : 0 ≤ c) : SquareCornerBounds x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩

theorem valuation_sub_mul_lt_of_close {x y z : W.M.F} {c c' : ℝ} (h : SquareCornerBounds x y c) (h' : SquareCornerBounds y z c') : SquareCornerBounds x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 (a - c)).trans_eq (congrArg z.step (by ring))),
    fun a => (h'.2 a).trans ((h.2 (a - c')).trans_eq (congrArg x.step (by ring)))⟩

theorem translated_frame_one (ξ : local_measure_index W n) {B : Type} [Fintype B] [DecidableEq B] :
    TranslatedFrame ξ (1 : Matrix B B (witt_vector_ring p)) := by
  refine ⟨by simp, fun Z I τ _ _ L a int_109 _ => ⟨Z, int_109, fun ε hε => ?_⟩⟩
  refine ⟨int_102.Hom.analytic_at_matrix_of _, int_102.Hom.analytic_at_matrix_of _, Fin_101.is_measure_preserving.analytic_at_matrix_of W.M, Fin_101.is_measure_preserving.analytic_at_matrix_of W.M, fun y => by rw [measure_projection_identity, measure_projection_identity],
    fun i => ?_⟩
  rw [measure_projection_identity, Matrix.mul_one]
  exact square_corner_bounds_self _ hε.le

theorem translated_frame_mul (ξ : local_measure_index W n) {B : Type} [Fintype B] [DecidableEq B] {g h : Matrix B B (witt_vector_ring p)}
    (hg : TranslatedFrame ξ g) (hh : TranslatedFrame ξ h) : TranslatedFrame ξ (g * h) := by
  refine ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun Z I τ _ _ L a int_109 hL => ?_⟩
  obtain ⟨h_loc_18442, h_loc_13119, arithmetic_lie_lift⟩ := hh.2 Z (fun i => L i * g) a int_109 (fun i => lifted_basis_mul_unit_det (hL i) hg.1)
  obtain ⟨period_growth_condition_1, h_le_943, polynomial_family_relation_of_det_bound⟩ := hg.2 h_loc_18442 L a h_loc_13119 hL
  refine ⟨period_growth_condition_1, h_le_943, fun ε hε => ?_⟩
  obtain ⟨h_arg_368, h_arg_11143, h_loc_8411, h_arg_1562, h_arg_7801, h_arg_11337⟩ := arithmetic_lie_lift (ε / 2) (half_pos hε)
  obtain ⟨h_arg_2156, h_loc_9646, h_le_4314, h_arg_11744, h_arg_4733, h_arg_9704⟩ := polynomial_family_relation_of_det_bound (ε / 2) (half_pos hε)
  refine ⟨h_arg_368.comp h_arg_2156, h_loc_9646.comp h_arg_11143, h_le_4314.comp h_loc_8411, h_arg_1562.comp h_arg_11744, fun y => ?_, fun i => ?_⟩
  · rw [induced_map_comp h_arg_1562 h_arg_11744, induced_map_comp h_le_4314 h_loc_8411, h_arg_4733, h_arg_7801]
  · have step := valuation_sub_mul_lt_of_close ((Pri_101.square_corner_bounds_map_iff h_loc_8411).2 (h_arg_9704 i)) (h_arg_11337 i)
    rw [add_halves, ← induced_map_comp h_le_4314 h_loc_8411, Matrix.mul_assoc] at step
    exact step

end translated_frame_mul_1

theorem translated_frame_mul_holds : translated_frame_mul_1 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ B _ _
  exact ⟨translated_frame_mul_1.translated_frame_one ξ, fun _ _ hg hh => translated_frame_mul_1.translated_frame_mul ξ hg hh⟩

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100

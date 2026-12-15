module
public import P.IntegralBlockFormInjective_M89237
public import P.ExistsBoundedIndexSpanningFamily_M49599

namespace Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition
export _root_.Ari_102.number_field_zeta_condition (exi_200)
end Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition.PrimeSet
open _root_.Ari_102 _root_.Ari_102.number_field_zeta_condition
open MetricCone Ari_102.PrimeLocalAnalysis
open _root_.Ari_102.PrimeLocalAnalysis
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem interpolant_at_infinity (x y z : M.F) : exi_200 p x y z = perfect_field_interpolant p (integral_block_form K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (integral_block_form K) =
      {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    ext v
    simp [integral_block_form, Fin.exists_fin_succ, eq_comm]
  unfold exi_200 perfect_field_interpolant
  convert (finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_).symm using 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at wed_100
  have e := fun i => integral_block_form_injective.extend_apply (f := integral_block_form K) ![x, y, z] (0 : OnePoint K → M.F) i
  rcases wed_100 with rfl | rfl | rfl
  · simpa [integral_block_form] using e 0
  · simpa [integral_block_form] using e 1
  · simpa [integral_block_form] using e 2

theorem cone_norm_eq (hM : M.paired_integrals_eq_diagonal = 1) (x y z : M.F) (s : OnePoint K) :
    MetricCone.isi_100 (perfect_field_interpolant p (integral_block_form K) ![x, y, z] s) = MetricCone.isi_100 (exi_200 p x y z) := by
  rw [interpolant_at_infinity]
  exact interpolant_norm_independent hM p integral_block_form_injective _ s _

theorem spanning_family_smul_invariant (W : NormalizedMeasureAction K) (g : configuration_permutation_subgroup) (x y z : W.M.F) : g • exi_200 p x y z = exi_200 p (g • x) (g • y) (g • z) := by
  rw [interpolant_at_infinity, interpolant_at_infinity, smul_perfect_field_interpolant p W g integral_block_form_injective]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem spanning_family_zero : exi_200 p (0 : M.F) 0 0 = 0 := by
  unfold exi_200
  simp only [ite_self]
  exact finite_point_modification_zero p _ _

theorem triple_invariant_under_translation {n n' x y z : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (hx : Mri_100.weighted_witt_matrix_condition n n' x) (hy : Mri_100.weighted_witt_matrix_condition n n' y)
    (hz : Mri_100.weighted_witt_matrix_condition n n' z) (a b c : ℝ≥0) :
    exi_200 p (x ⊞₂ a • n) (y ⊞₂ b • n) (z ⊞₂ c • n) = exi_200 p x y z ⊞₂ (a + b + c) • n := by
  classical
  unfold exi_200
  let w : OnePoint K → ℝ≥0 := fun v =>
    if v = ((0 : K) : OnePoint K) then a else if v = ((1 : K) : OnePoint K) then b else c
  have filtration_pair_component := finite_modification_add_smul p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = ((0 : K) : OnePoint K) then x else if v = ((1 : K) : OnePoint K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs <;> assumption) w
  have sum :
      ∑ v ∈ {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}, w v = a + b + c := by
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    simp [w, add_assoc]
  rw [sum] at filtration_pair_component
  rw [← filtration_pair_component]
  congr 1
  funext v
  simp only [w]
  split_ifs <;> rfl

omit [Infinite K] in
private theorem weighted_matrix_condition_zero {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') : Mri_100.weighted_witt_matrix_condition n n' 0 := h.weighted_condition_iff_elimination.2 (vanishes_iff_of_homogeneous_elimination n n')

theorem weighted_matrix_cycle_condition {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : Mri_100.compatible_ring_filtrations x₁ y₁) (o₂ : Mri_100.compatible_ring_filtrations x₂ y₂) (residue_measure_scale : Mri_100.compatible_ring_filtrations x₃ y₃)
    (h_arg_2596 : Mri_100.weighted_witt_matrix_condition x₂ y₂ x₁) (h_arg_11888 : Mri_100.weighted_witt_matrix_condition x₃ y₃ x₁) (h_arg_12206 : Mri_100.weighted_witt_matrix_condition x₃ y₃ x₂) :
    exi_200 p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂) = (2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂ ⊞₂ (2 : ℝ≥0) • x₃ := by
  have k₃ : Mri_100.weighted_witt_matrix_condition x₃ y₃ (x₁ ⊞₂ x₂) :=
    residue_measure_scale.weighted_condition_iff_elimination.2 (HomogeneousEliminationData.box residue_measure_scale (residue_measure_scale.weighted_condition_iff_elimination.1 h_arg_11888) (residue_measure_scale.weighted_condition_iff_elimination.1 h_arg_12206))
  have s₃ := triple_invariant_under_translation p residue_measure_scale h_arg_11888 h_arg_12206 k₃ 1 1 0
  have s₂ := triple_invariant_under_translation p o₂ h_arg_2596 (weighted_matrix_condition_zero o₂) h_arg_2596 0 1 1
  have s₁ := triple_invariant_under_translation p o₁ (weighted_matrix_condition_zero o₁) (weighted_matrix_condition_zero o₁) (weighted_matrix_condition_zero o₁) 1 0 1
  simp only [one_smul, MetricCone.nnreal_zero_smul, box_zero_eq_top, zero_box_add_1, spanning_family_zero, add_zero, zero_add] at s₁ s₂ s₃
  rw [s₃, s₂, s₁, one_add_one_eq_two]

theorem cyclic_weighted_matrix_condition {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : Mri_100.compatible_ring_filtrations x₁ y₁) (o₂ : Mri_100.compatible_ring_filtrations x₂ y₂) (residue_measure_scale : Mri_100.compatible_ring_filtrations x₃ y₃)
    (h_arg_2596 : Mri_100.weighted_witt_matrix_condition x₂ y₂ x₁) (h_arg_11888 : Mri_100.weighted_witt_matrix_condition x₃ y₃ x₁) (h_arg_12206 : Mri_100.weighted_witt_matrix_condition x₃ y₃ x₂)
    (i₁₂ : MetricCone.matrix_family_bilinear_form x₁ x₂ = 0) (h_arg_890 : MetricCone.matrix_family_bilinear_form x₃ x₁ = 0) (h_arg_9427 : MetricCone.matrix_family_bilinear_form x₃ x₂ = 0) :
    MetricCone.isi_100 (exi_200 p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂)) ^ 2 =
      4 * (MetricCone.isi_100 x₁ ^ 2 + MetricCone.isi_100 x₂ ^ 2 + MetricCone.isi_100 x₃ ^ 2) := by
  rw [weighted_matrix_cycle_condition p o₁ o₂ residue_measure_scale h_arg_2596 h_arg_11888 h_arg_12206]
  have e : MetricCone.matrix_family_bilinear_form x₃ ((2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂) = 0 := by
    rw [HomogeneousEliminationData.pairing_add_of_complementary residue_measure_scale ((residue_measure_scale.weighted_condition_iff_elimination.1 h_arg_11888).smul 2) ((residue_measure_scale.weighted_condition_iff_elimination.1 h_arg_12206).smul 2),
      matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, h_arg_890, h_arg_9427]
    simp
  rw [norm_add_sq_1, norm_add_sq_1, matrix_family_pairing_comm _ ((2 : ℝ≥0) • x₃), bilinear_form_smul_left 2 x₃, e, bilinear_form_smul_invariant, i₁₂,
    gauss_valuation_smul, gauss_valuation_smul, gauss_valuation_smul]
  push_cast
  ring

end Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition.PrimeSet

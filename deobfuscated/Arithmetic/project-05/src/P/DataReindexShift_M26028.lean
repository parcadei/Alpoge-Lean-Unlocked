module

public import P.LocalizedIndicatorWeightSubEq_M07097
import P.MapWeightedDerivativeSum_M18764
import P.ProjectionRangeLeScaledStep_M53909
import P.InfStepLeSumStep_M77897
import P.FiltrationSumProjection_M65838

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {k : ℕ}

theorem measure_data_reindex {k' : ℕ} (D : Data_1 M k) (D' : Data_1 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).represents_ultralimit_scalar_action (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (a : ℝ) : D'.exi_107.step (a + (∑ v, q v : ℤ)) = D.exi_107.step a := by
  let R : Fin k → ℕ := fun v => D.R v + 2 * (q v).natAbs
  let R' : Fin k' → ℕ := Function.extend e (fun v => (R v + q v).toNat) 0
  have hR : ∀ v, (R' (e v) : ℤ) = R v + q v := fun v => by
    simp only [R', R, e.injective.extend_apply]
    omega
  have hlo_118 : ∀ w ∉ Set.range e, R' w = 0 := fun w hw => Function.extend_apply' _ _ _ hw
  have int : ∀ v, is_bounded_integral_filtration (D.z v) (R v) := fun v => (D.int v).mono le_self_add
  have is_integral_of_jet_coordinates : ∀ w, is_bounded_integral_filtration (D'.z w) (R' w) := fun w => by
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      have := hR v
      rw [hz]
      exact ((D.int v).represents_ultralimit_scalar_action (q v)).mono (by simp only [R] at this; omega)
    · rw [h0 w hw, hlo_118 w hw]
      exact is_bounded_integral_filtration.exists_bounded_local_ideal_expansion
  have sum : ((∑ w, R' w : ℕ) : ℤ) = (∑ v, R v : ℕ) + ∑ v, q v := by
    rw [← Fintype.sum_of_injective e e.injective (fun v => R' (e v)) R' hlo_118 fun _ => rfl]
    simp only [Nat.cast_sum, hR, Finset.sum_add_distrib]
  rw [← PolynomialMatrix_10.replace_filtration_step_eq D R int, ← PolynomialMatrix_10.replace_filtration_step_eq D' R' is_integral_of_jet_coordinates]
  exact PolynomialMatrix_10.step_add_period (PolynomialMatrix_10.model_bound_of_reindex (D := PolynomialMatrix_10.replace_filtration_bounds D R int) (D' := PolynomialMatrix_10.replace_filtration_bounds D' R' is_integral_of_jet_coordinates) hg hz h0 hR hlo_118) sum a
theorem data_reindex_shift {k' : ℕ} (D : Data_1 M k) (D' : Data_1 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).represents_ultralimit_scalar_action (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) (c : K) (hc : c ≠ 0) :
    D'.exi_107.exi_113 (c • p) = (D.exi_107.exi_113 p).represents_ultralimit_scalar_action (∑ v, q v : ℤ) := by
  refine Mri_100.ext (funext fun a => ?_)
  change (D'.exi_107.step a).exi_113 (c • p) = (D.exi_107.step (a - (∑ v, q v : ℤ))).exi_113 p
  rw [SaturatedSiegelFamilyData.polynomial_criterion_smul _ p hc, ← weighted_atlas_transform.measure_data_reindex D D' e q hg hz h0, sub_add_cancel]
theorem aggregate_step_mono (D D' : Data_1 M k) (hg : D.g = D'.g) (hz : ∀ v a, (D.z v).step a ≤ (D'.z v).step a) (a : ℝ) :
    D.exi_107.step a ≤ D'.exi_107.step a := fun e => by
  simpa only [int_102.Sub.transform_submodule_one] using
    PolynomialMatrix_10.map_step_le_step (f := 1) hg.symm (fun v b => (int_102.Sub.transform_submodule_one _).trans_le (hz v b)) a e
theorem aggregate_step_transform (D D' : Data_1 M k) (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (a : ℝ) :
    D'.exi_107.step a = (D.exi_107.step a).exists_polynomial_mobius_transform γ := by
  have int : ∀ v, is_bounded_integral_filtration (D'.z v) (D.R v) := fun v => hz ▸ D.int v
  rw [← PolynomialMatrix_10.replace_filtration_step_eq D' D.R int]
  exact PolynomialMatrix_10.model_at_level_transform (D' := PolynomialMatrix_10.replace_filtration_bounds D' D.R int) γ hg hz rfl _
theorem matrix_action_on_pair (D D' : Data_1 M k) (γ : Matrix (Fin 2) (Fin 2) K) (hγ : γ.det ≠ 0)
    (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (p : K × K) :
    D'.exi_107.exi_113 p = D.exi_107.exi_113 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  Mri_100.ext (funext fun a => (congrArg (SaturatedSiegelFamilyData.exi_113 · p)
    (aggregate_step_transform D D' (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) hg hz a)).trans (SaturatedSiegelFamilyData.finite_fiber_matrix_action _ _ p))
theorem measure_hom_comparison_1 {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (D : Data_1 M k) (D' : Data_1 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = Fin_101.map_mem_cone_of_maps_generators φ hφ (D.z v)) (a : ℝ) :
    D'.exi_107.step a = (D.exi_107.step a).hom φ := by
  obtain ⟨R, h, h'⟩ := PolynomialMatrix_10.exists_common_filtration_bound D D'
  rw [← PolynomialMatrix_10.replace_filtration_step_eq D R h, ← PolynomialMatrix_10.replace_filtration_step_eq D' R h']
  exact SaturatedSiegelFamilyData.ext (funext (PolynomialMatrix_10.product_bound_of_measure_preserving (fun ι _ => exists_bounded_ratio_on_subspace φ hφ ι) (D := PolynomialMatrix_10.replace_filtration_bounds D R h) (D' := PolynomialMatrix_10.replace_filtration_bounds D' R h') hg
    (fun v b => congrArg (Mri_100.step · b) (hz v)) rfl _))
theorem finite_rank_multiplier_criterion {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (D : Data_1 M k) (D' : Data_1 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = Fin_101.map_mem_cone_of_maps_generators φ hφ (D.z v)) (p : K × K) :
    D'.exi_107.exi_113 p = Fin_101.map_mem_cone_of_maps_generators φ hφ (D.exi_107.exi_113 p) :=
  Mri_100.ext (funext fun a => (congrArg (SaturatedSiegelFamilyData.exi_113 · p) (measure_hom_comparison_1 φ hφ D D' hg hz a)).trans (SaturatedSiegelFamilyData.hom_apply_fiber _ φ hφ p))
theorem integral_weight_le {N : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M N) (D : Data_1 M k) (D' : Data_1 N k) (hg : D'.g = D.g)
    (hz : ∀ v, D'.z v = d.adjoint_sub_eq_smul_imaginary_unit (D.z v)) (p p' : K × K) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    isi_100 (D.exi_107.exi_113 p) ≤ isi_100 (D'.exi_107.exi_113 p') := by
  obtain ⟨R, h, h'⟩ := PolynomialMatrix_10.exists_common_filtration_bound D D'
  rw [← PolynomialMatrix_10.form_specialization_eq D R h, ← PolynomialMatrix_10.form_specialization_eq D' R h']
  set D₁ := PolynomialMatrix_10.replace_filtration_bounds D R h
  set D₁' := PolynomialMatrix_10.replace_filtration_bounds D' R h'
  have range : D₁'.arithmetic_compatibility_of_three_comparisons = D₁.arithmetic_compatibility_of_three_comparisons := rfl
  have valuation_matrix_of_block_normal_form : ∑ v, (D₁'.z v).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (D₁.z v).mul_volume_ball_le_lintegral_of_circle_average :=
    Finset.sum_congr rfl fun v _ => (congrArg Mri_100.mul_volume_ball_le_lintegral_of_circle_average (hz v)).trans (d.projection_coloring_unit_invariant _)
  have auxiliary_scale_bounds_1 := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * D₁.arithmetic_compatibility_of_three_comparisons)) =>
    (d.rank_transport_eq _ _).ge.trans (Fin_101.ratio_multiplier_mono (degree_filtration_map_le d D₁ D₁' hg rfl hz (e + 1)))
  rw [D₁.sum_bound_of_nonzero_pair hp, ← range, D₁'.sum_bound_of_nonzero_pair hp', valuation_matrix_of_block_normal_form, d.paired_integrals_eq_diagonal] at auxiliary_scale_bounds_1
  exact (sq_le_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 (by linarith)
theorem exists_invariant_product_filtration (D : Data_1 M k) (f : M.toint_102.admissible_endomorphisms) (hf : ∀ v a, ((D.z v).step a).transform_submodule f ≤ (D.z v).step a) :
    (∀ e, (D.map_111 e).transform_submodule f ≤ D.map_111 e) ∧ (∀ e e', (D.map_product_le_add_degree_1 e e').transform_submodule f ≤ D.map_product_le_add_degree_1 e e') ∧
      ∀ p ≠ 0, ∀ a, ((D.exi_107.exi_113 p).step a).transform_submodule f ≤ (D.exi_107.exi_113 p).step a :=
  ⟨PolynomialMatrix_10.transform_product_filtration_le rfl rfl hf, PolynomialMatrix_10.transform_add_degree_le rfl rfl hf, fun p _ a => PolynomialMatrix_10.transform_exceptional_fiber_le (PolynomialMatrix_10.map_step_le_step rfl hf a) p⟩
theorem weighted_pair_property (n n' : M.F) (hn : Mri_100.compatible_ring_filtrations n n') (D : Data_1 M k) (hk : ∀ v, Mri_100.weighted_witt_matrix_condition n n' (D.z v))
    (p : K × K) (hp : p ≠ 0) : Mri_100.weighted_witt_matrix_condition n n' (D.exi_107.exi_113 p) := fun a => by
  have word : int_102.GeneratedSublattice {U | Mri_100.filtration_pair_compatible_1 n n' U} Unit ((D.exi_107.exi_113 p).step a) := by
    rw [D.binary_monomial_pushforward, D.fiber_eq_map_binary_monomial_1 _ hp]
    exact (D.generated_polynomial_filtrations (fun v b => .gen (hk v b)) _ _).1.map _
  simpa only [Fin_101.submodule_filtration_unit] using Fin_101.compatible_of_generated_sublattice hn (fun _ hU => hU) word
theorem finite_fiber_data_eq (c : CoreHypotheses M) (D D' : Data_1 M k) (hg : D'.g = D.g)
    (hk : ∀ v, Mri_100.weighted_witt_matrix_condition c.z c.z' (D.z v)) (a : Fin k → ℕ) (hz : ∀ v, D'.z v = D.z v ⊞₂ (a v : ℝ≥0) • c.z)
    (p : K × K) (hp : p ≠ 0) : D'.exi_107.exi_113 p = D.exi_107.exi_113 p ⊞₂ ((∑ v, a v : ℕ) : ℝ≥0) • c.z := by
  obtain ⟨π, -, ske_100, total, prime_degree_bounds_map_cast_int_matrix, steps, -, the_104⟩ := c.exists_orthogonal_filtration_projections
  refine (Mri_100.sum_eq_of_projection_add (PolynomialMatrix_10.step_transform_comparison ske_100 total steps fun m b => ?_) (le_of_eq ?_)).symm
  ·
    let auxiliary_matrix_minor : Data_1 M k :=
      { D with z := fun v => (D.z v).represents_ultralimit_scalar_action (a v * m : ℤ), R := _, int := fun v => (D.int v).represents_ultralimit_scalar_action _ }
    have shift := measure_data_reindex D auxiliary_matrix_minor (.refl _) (fun v => a v * m) (fun v => ⟨1, (one_smul _ _).symm⟩) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) b
    rw [← Finset.sum_mul, ← Nat.cast_sum, Int.cast_mul, Int.cast_natCast] at shift
    change ((D.exi_107.step b).exi_113 p).transform_submodule (π m) ≤ _
    rw [← shift]
    refine PolynomialMatrix_10.transform_exceptional_fiber_le (PolynomialMatrix_10.map_step_le_step (D := auxiliary_matrix_minor) hg (fun v b' => ?_) _) p
    rw [hz]
    exact PolynomialMatrix_10.scaled_step_le_convolution prime_degree_bounds_map_cast_int_matrix (fun b'' => (the_104 _).1 (hk v b'')) (a v) m b'
  · simp only [D.projection_weight_eq_sum_1 hp, D'.projection_weight_eq_sum_1 hp, hz, Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, Finset.sum_add_distrib,
      ← Finset.sum_mul, NNReal.coe_natCast, NNReal.coe_sum, Nat.cast_sum]
end weighted_atlas_transform
end Ari_102

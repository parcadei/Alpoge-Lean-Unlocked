module

public import P.EstimateOfSingleDepthWeight_M84529
import P.SemilinearDegreeTransfer_M75643

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

namespace IterateGrowthBounds
set_option linter.unusedSectionVars false
section Hom
variable {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
  (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A)
include hφ in
theorem iterate_growth_condition (x : IterateGrowthBounds Λ M) : projective_family_condition_1 Λ (M := N) fun s => φ.app Unit (x.1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, ExtendedMatrixNorm.square_corner_bounds_translate_1 φ hφ h⟩
def hom : IterateGrowthBounds Λ M →o IterateGrowthBounds Λ N := ⟨fun x => ⟨_, iterate_growth_condition φ hφ x⟩, fun _ _ h s => OrderHomClass.mono (φ.app Unit) (h s)⟩
theorem map_mem_valuation_subring_of_integral (x : IterateGrowthBounds Λ M) : val (hom φ hφ x) = val x := hφ _
theorem theta_hom_of_hom_top : hom φ hφ (⊤ : IterateGrowthBounds Λ M) = ⊤ :=
  IterateGrowthBounds.ext fun s => (congrArg (φ.app Unit) (top_filtration_apply s)).trans (φ.app_top.trans (top_filtration_apply s).symm)
theorem map_inf_3 (x y : IterateGrowthBounds Λ M) : hom φ hφ (x ⊓ y) = hom φ hφ x ⊓ hom φ hφ y := by
  refine Con_101.eq_of_le_of_val_ge ((hom φ hφ).monotone.map_inf_le x y) (le_of_eq ?_)
  rw [map_mem_valuation_subring_of_integral]
  exact tendsto_nhds_unique (tendsto_inf_1 _ _)
    ((tendsto_inf_1 x y).congr fun s => ((congrArg val (φ.app_inf _ _)).symm.trans (hφ _)).symm)
theorem hom_ext_sup (x y : IterateGrowthBounds Λ M) : hom φ hφ (x ⊔ y) = hom φ hφ x ⊔ hom φ hφ y := by
  refine (Con_101.eq_of_le_of_val_ge ((hom φ hφ).monotone.le_map_sup x y) ?_).symm
  have := Con_101.sym_101 (hom φ hφ x) (hom φ hφ y)
  rw [← map_inf_3, map_mem_valuation_subring_of_integral, map_mem_valuation_subring_of_integral, map_mem_valuation_subring_of_integral] at this
  rw [map_mem_valuation_subring_of_integral]
  linarith [Con_101.sym_101 x y]
theorem coefficient_bound_hom_le (x : IterateGrowthBounds Λ M) : coefficient_bound_of_algebraic_independence (hom φ hφ x) ≤ coefficient_bound_of_algebraic_independence x :=
  ExtendedMatrixNorm.index_le_of_coeff_not_dvd fun _ _ 𝔟 h => ⟨_, ExtendedMatrixNorm.square_corner_bounds_translate_1 φ hφ h, (𝔟.coefficient_bound_invariant_1 φ hφ).2.2.le⟩
private theorem hom_generator (f : ℕ) {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) :
    hom φ hφ (gen Λ f 𝔟 h) = gen Λ f (𝔟.hom φ) ((𝔟.coefficient_bound_invariant_1 φ hφ).2.1.2 h) :=
  IterateGrowthBounds.ext fun s => (ExtendedMatrixNorm.holds_of_eventually_generic φ hφ 𝔟 f s).symm
theorem depth_weight_map (s : OnePoint K) (z : M.F) (x : IterateGrowthBounds Λ M) : estimate_of_single_depth_weight s (Fin_101.map_mem_cone_of_maps_generators φ hφ z) (hom φ hφ x) = estimate_of_single_depth_weight s z x := by
  simpa using ExtendedMatrixNorm.generator_weight_eq (hom φ hφ).monotone (map_mem_valuation_subring_of_integral φ hφ) zero_le_one
    (fun f 𝔟 h => by rw [hom_generator, single_depth_weight_gen, ExtendedMatrixNorm.backward_orbit_weight_map, one_mul]) x
end Hom
section h_arg_11298
variable [DecidableEq K] (γ : GL (Fin 2) K)
theorem iterate_growth_smul (x : IterateGrowthBounds Λ M) : projective_family_condition_1 Λ fun s => x.1 (γ • s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, ExtendedMatrixNorm.square_corner_bounds_mobius γ h⟩
def iterate_growth_step (x : IterateGrowthBounds Λ M) : IterateGrowthBounds Λ M := ⟨fun s => x.1 (γ • s), iterate_growth_smul γ x⟩
def exists_polynomial_mobius_transform : IterateGrowthBounds Λ M ≃o IterateGrowthBounds Λ M where
  toFun := iterate_growth_step γ
  invFun := iterate_growth_step γ⁻¹
  left_inv x := IterateGrowthBounds.ext fun s => by simp [iterate_growth_step]
  right_inv x := IterateGrowthBounds.ext fun s => by simp [iterate_growth_step]
  map_rel_iff' := fun {x y} => ⟨fun h s => by
    have := h (γ⁻¹ • s)
    simpa [iterate_growth_step] using this, fun h s => h _⟩
theorem val_mobius_transform (x : IterateGrowthBounds Λ M) : val (exists_polynomial_mobius_transform γ x) = val x := eval_aeval_eq _ x
theorem mobius_preserves_coefficient_bound_1 (x : IterateGrowthBounds Λ M) : coefficient_bound_of_algebraic_independence (exists_polynomial_mobius_transform γ x) = coefficient_bound_of_algebraic_independence x := by
  have le : ∀ (γ : GL (Fin 2) K) (x : IterateGrowthBounds Λ M), coefficient_bound_of_algebraic_independence (exists_polynomial_mobius_transform γ x) ≤ coefficient_bound_of_algebraic_independence x := fun γ x =>
    ExtendedMatrixNorm.index_le_of_coeff_not_dvd fun _ _ 𝔟 h => ⟨_, ExtendedMatrixNorm.square_corner_bounds_mobius γ h, (𝔟.mobius_preserves_coefficient_bound _).2.2.le⟩
  exact (le γ x).antisymm ((congrArg coefficient_bound_of_algebraic_independence ((exists_polynomial_mobius_transform γ).left_inv x)).ge.trans (le γ⁻¹ _))
theorem depth_weight_mobius_action (s : OnePoint K) (z : M.F) (x : IterateGrowthBounds Λ M) : estimate_of_single_depth_weight s z (exists_polynomial_mobius_transform γ x) = estimate_of_single_depth_weight (γ • s) z x := by
  refine (ExtendedMatrixNorm.generator_weight_eq (exists_polynomial_mobius_transform γ).monotone (val_mobius_transform γ) zero_le_one (fun f 𝔟 h => ?_) x).trans (one_mul _)
  have e : exists_polynomial_mobius_transform γ (gen Λ f 𝔟 h) = gen Λ f (𝔟.exists_polynomial_mobius_transform (ExtendedMatrixNorm.semilinear_degree_transfer Λ f γ)) ((𝔟.mobius_preserves_coefficient_bound _).2.1.2 h) :=
    IterateGrowthBounds.ext fun s => (ExtendedMatrixNorm.mobius_transform_at γ 𝔟 f s).symm
  rw [e, single_depth_weight_gen, ExtendedMatrixNorm.backward_orbit_weight_transfer, one_mul]
end h_arg_11298
theorem iterate_growth_up (x : IterateGrowthBounds Λ M) : projective_family_condition_1 Λ fun s => x.1 (Λ.up 1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, ExtendedMatrixNorm.square_corner_bounds_of_form h⟩
theorem iterate_growth_specialization (x : IterateGrowthBounds Λ M) : projective_family_condition_1 Λ fun s => x.1 (Λ.coordinate_derivative_of_simple_root 1 s) := fun ε hε =>
  let ⟨_, 𝔟, h⟩ := x.2 ε hε
  ⟨_, 𝔟, ExtendedMatrixNorm.square_corner_bound_shift h⟩
def iterate_growth_transform_1 (x : IterateGrowthBounds Λ M) : IterateGrowthBounds Λ M := ⟨fun s => x.1 (Λ.up 1 s), iterate_growth_up x⟩
def iterate_growth_step_1 (x : IterateGrowthBounds Λ M) : IterateGrowthBounds Λ M := ⟨fun s => x.1 (Λ.coordinate_derivative_of_simple_root 1 s), iterate_growth_specialization x⟩
def frobenius_scaling_of_pow_mem_subring : IterateGrowthBounds Λ M ≃o IterateGrowthBounds Λ M where
  toFun := iterate_growth_transform_1
  invFun := iterate_growth_step_1
  left_inv x := IterateGrowthBounds.ext fun s => by simp [iterate_growth_transform_1, iterate_growth_step_1, ThresholdIndexedPath.up_specialization]
  right_inv x := IterateGrowthBounds.ext fun s => by simp [iterate_growth_transform_1, iterate_growth_step_1, ThresholdIndexedPath.specialization_up]
  map_rel_iff' := fun {x y} => ⟨fun h s => by
    have := h (Λ.coordinate_derivative_of_simple_root 1 s)
    simpa [iterate_growth_transform_1, ThresholdIndexedPath.up_specialization] using this, fun h s => h _⟩
theorem frobenius_scaling_apply (x : IterateGrowthBounds Λ M) (s : OnePoint K) : (frobenius_scaling_of_pow_mem_subring x).1 s = x.1 (Λ.up 1 s) := rfl
theorem val_frobenius_scaling (x : IterateGrowthBounds Λ M) : val (frobenius_scaling_of_pow_mem_subring x) = val x := eval_aeval_eq _ x
theorem frobenius_coefficient_bound (x : IterateGrowthBounds Λ M) : coefficient_bound_of_algebraic_independence (frobenius_scaling_of_pow_mem_subring x) = Λ.q * coefficient_bound_of_algebraic_independence x := by
  rw [← one_mul (coefficient_bound_of_algebraic_independence (frobenius_scaling_of_pow_mem_subring x)), ← Nat.cast_one]
  refine le_antisymm (ExtendedMatrixNorm.coefficient_bound_le_mul one_ne_zero Λ.q_pos.ne' fun ε f 𝔟 h => ⟨f, _, ExtendedMatrixNorm.square_corner_bounds_of_form h, ?_⟩)
    (ExtendedMatrixNorm.coefficient_bound_le_mul Λ.q_pos.ne' one_ne_zero fun ε f 𝔟 h => ⟨f + 1, 𝔟, ?_, ?_⟩)
  · rw [(𝔟.pull_invariants_and_degree Λ).2.2, Nat.cast_one, one_mul, mul_div_assoc]
  · simpa only [frobenius_scaling_apply, ThresholdIndexedPath.up_specialization] using ExtendedMatrixNorm.square_corner_bound_shift h
  · rw [ExtendedMatrixNorm.mul_div_degree_succ, Nat.cast_one, one_mul]
private theorem frobenius_gen (f : ℕ) {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) :
    frobenius_scaling_of_pow_mem_subring (gen Λ f 𝔟 h) = gen Λ f (𝔟.pull Λ) ((𝔟.pull_invariants_and_degree Λ).2.1.2 h) :=
  IterateGrowthBounds.ext fun s => (ExtendedMatrixNorm.pull_at 𝔟 f s).symm
theorem frobenius_depth_weight (s : OnePoint K) (z : M.F) (x : IterateGrowthBounds Λ M) :
    estimate_of_single_depth_weight s ((Λ.q : ℝ≥0) • z) (frobenius_scaling_of_pow_mem_subring x) = Λ.q * estimate_of_single_depth_weight (Λ.up 1 s) z x :=
  ExtendedMatrixNorm.generator_weight_eq frobenius_scaling_of_pow_mem_subring.monotone val_frobenius_scaling Λ.q.cast_nonneg (fun f 𝔟 h => by rw [frobenius_gen, single_depth_weight_gen, ExtendedMatrixNorm.backward_weight_smul]) x
section MeasurePreservingSubmoduleMap
variable {N : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M N)
theorem exists_ultraproduct_submodule_map : ∃ F : IterateGrowthBounds Λ M →o IterateGrowthBounds Λ N, (∀ x, val (F x) = val x) ∧ F ⊤ = ⊤ ∧
    ∀ x, Tendsto (fun s => Con_101.is_term_conditional_prod ((F x).1 s) (d.transfer_invariant_valuation_predicate Unit (x.1 s))) cofinite (𝓝 0) := by
  choose F hF using ExtendedMatrixNorm.indicator_weight_tendsto_zero (Λ := Λ) d
  refine ⟨⟨F, fun x y h => ExtendedMatrixNorm.le_of_cofinite_control (hF x) (hF y) fun s => (d.transfer_invariant_valuation_predicate Unit).monotone (h s)⟩,
    fun x => ExtendedMatrixNorm.val_eq_of_constant_val (hF x) fun s => (d.rank_transport_eq Unit _).trans (eval_aeval_eq s x),
    ExtendedMatrixNorm.generic_point_factorization (hF ⊤) ?_, hF⟩
  simp only [top_filtration_apply, d.top_valuation_decomposition, Con_101.controlled_product_self, tendsto_const_nhds]
def siegel_value_le_of_polynomial_map : IterateGrowthBounds Λ M →o IterateGrowthBounds Λ N := (exists_ultraproduct_submodule_map d).choose
theorem val_siegel_value (x : IterateGrowthBounds Λ M) : val (siegel_value_le_of_polynomial_map d x) = val x := (exists_ultraproduct_submodule_map d).choose_spec.1 x
theorem siegel_map_top : siegel_value_le_of_polynomial_map d (⊤ : IterateGrowthBounds Λ M) = ⊤ := (exists_ultraproduct_submodule_map d).choose_spec.2.1
theorem transfer_error_tendsto_zero (x : IterateGrowthBounds Λ M) :
    Tendsto (fun s => Con_101.is_term_conditional_prod ((siegel_value_le_of_polynomial_map d x).1 s) (d.transfer_invariant_valuation_predicate Unit (x.1 s))) cofinite (𝓝 0) :=
  (exists_ultraproduct_submodule_map d).choose_spec.2.2 x
theorem transfer_gen_eq (f : ℕ) {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) :
    siegel_value_le_of_polynomial_map d (gen Λ f 𝔟 h) = gen Λ f (𝔟.siegel_value_le_of_polynomial_map d) (𝔟.controlled_indicator_product_1 d h).1 :=
  ExtendedMatrixNorm.generic_point_factorization (transfer_error_tendsto_zero d _) (ExtendedMatrixNorm.tendsto_valuation_cofinite d h f)
theorem coefficient_bound_transfer_le (x : IterateGrowthBounds Λ M) : coefficient_bound_of_algebraic_independence (siegel_value_le_of_polynomial_map d x) ≤ coefficient_bound_of_algebraic_independence x := by
  refine ExtendedMatrixNorm.index_le_of_coeff_not_dvd fun ε f 𝔟 h => ?_
  obtain ⟨fin, -, le, -⟩ := 𝔟.controlled_indicator_product_1 d h.1
  have mab_100 := (product_bound_iff x (gen Λ f 𝔟 h.1) ε).2 h.2
  have valuation_aeval_lt_one_iff_specialize := (Con_101.controlled_product_le_of_monotone_val_preserving (siegel_value_le_of_polynomial_map d).monotone (val_siegel_value d) x (gen Λ f 𝔟 h.1)).trans mab_100
  rw [transfer_gen_eq] at valuation_aeval_lt_one_iff_specialize
  exact ⟨𝔟.siegel_value_le_of_polynomial_map d, ⟨fin, (product_bound_iff (siegel_value_le_of_polynomial_map d x) (gen Λ f _ fin) ε).1 valuation_aeval_lt_one_iff_specialize⟩, le⟩
end MeasurePreservingSubmoduleMap
end IterateGrowthBounds
end weighted_atlas_transform
end Ari_102

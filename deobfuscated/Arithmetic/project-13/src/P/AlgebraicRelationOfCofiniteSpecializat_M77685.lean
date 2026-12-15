module

public import P.InterpolationBoundOfHeight_M88264
public import P.AlgebraicRelationOfCofiniteSpecializat_M82466
public import P.LeOfDenseBound_M33202

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 int_102 int_102.Sub
namespace weighted_atlas_transform.PolynomialDistribution_1
variable {K : Type} [Field K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

theorem smul_smul_z (c : CoreHypotheses M) (a b : ℕ) : ((c.smul a).smul b).z = (c.smul (b * a)).z := by
  rw [smul_z, smul_z, smul_z, ← mul_smul, Nat.cast_mul]
theorem smul_smul_z_prime (c : CoreHypotheses M) (a b : ℕ) : ((c.smul a).smul b).z' = (c.smul (b * a)).z' := by
  rw [scaled_core_coordinate, scaled_core_coordinate, scaled_core_coordinate, ← mul_smul, Nat.cast_mul]

def backward_orbit_subspace (Λ : ThresholdIndexedPath K) (f : ℕ) (s : OnePoint K) (c : CoreHypotheses M) (𝔟 : SaturatedSiegelFamilyData M) : M.Sub Unit :=
  𝔟.matrix_action_value (projective_point_matrix (Λ.coordinate_derivative_of_simple_root f s)) c

theorem backward_orbit_subspace_congr {f : ℕ} {s : OnePoint K} {c c' : CoreHypotheses M} (𝔟 : SaturatedSiegelFamilyData M) (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    backward_orbit_subspace Λ f s c' 𝔟 = backward_orbit_subspace Λ f s c 𝔟 := matrix_action_congr_coordinates (interpolation_bound_of_height _) 𝔟 hz hz'

theorem backward_orbit_smul_pow_zero (f : ℕ) (s : OnePoint K) (c : CoreHypotheses M) (𝔟 : SaturatedSiegelFamilyData M) :
    backward_orbit_subspace Λ f s (c.smul (Λ.q ^ 0)) 𝔟 = backward_orbit_subspace Λ f s c 𝔟 :=
  backward_orbit_subspace_congr 𝔟 (by simp [smul_z]) (by simp [scaled_core_coordinate])

theorem backward_orbit_subspace_succ_pull (f : ℕ) (s : OnePoint K) (c : CoreHypotheses M) (𝔟 : SaturatedSiegelFamilyData M) :
    backward_orbit_subspace Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = backward_orbit_subspace Λ f s c 𝔟 := by
  rw [backward_orbit_subspace, SaturatedSiegelFamilyData.pullback_matrix_action, Λ.specialization_succ_compatibility, backward_orbit_subspace]

variable [Infinite K]

theorem exists_common_number_field (f k : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) : ∃ h_loc_9128 h', IterateGrowthBounds.gen Λ (f + k) h_loc_9128 h' = IterateGrowthBounds.gen Λ f 𝔟 h ∧
    ∀ s c, backward_orbit_subspace Λ (f + k) s (c.smul (Λ.q ^ k)) h_loc_9128 = backward_orbit_subspace Λ f s c 𝔟 := by
  induction k with
  | zero => exact ⟨𝔟, h, rfl, fun s c => backward_orbit_smul_pow_zero f s c 𝔟⟩
  | succ k ih =>
    obtain ⟨h_loc_9128, h', e, e'⟩ := ih
    rw [← Nat.add_assoc]
    refine ⟨h_loc_9128.pull Λ, (h_loc_9128.pull_invariants_and_degree Λ).2.1.2 h', by rw [IterateGrowthBounds.gen_pull_succ _ h', e], fun s c => ?_⟩
    rw [← e', ← backward_orbit_subspace_succ_pull (f + k) s]
    exact backward_orbit_subspace_congr _ (by rw [smul_smul_z, pow_succ']) (by rw [smul_smul_z_prime, pow_succ'])

def exists_field_extension_of_integral (Λ : ThresholdIndexedPath K) (M : Fin_101.{0} K) (j : ℕ) : Set (IterateGrowthBounds Λ M) := {x | ∃ i 𝔟 h, x = IterateGrowthBounds.gen Λ (j + i) 𝔟 h}

theorem mem_growth_lift (j : ℕ) (x : IterateGrowthBounds Λ M) : x ∈ Con_101.is_algebraic_of_mem_adjoin_1 (exists_field_extension_of_integral Λ M j) := fun ε hε => by
  obtain ⟨f, 𝔟, h, mab_100⟩ := x.2 _ (half_pos hε)
  obtain ⟨h_loc_9128, h', e, -⟩ := exists_common_number_field (Λ := Λ) f j 𝔟 h
  rw [Nat.add_comm] at e
  exact ⟨IterateGrowthBounds.gen Λ f 𝔟 h, ⟨f, h_loc_9128, h', e.symm⟩,
    ((IterateGrowthBounds.product_bound_iff x (IterateGrowthBounds.gen Λ f 𝔟 h) _).2 mab_100).trans_lt (half_lt_self hε)⟩

private theorem generated_subspace_relation_bound (f : ℕ) (s : OnePoint K) (c : CoreHypotheses M) {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) :
    Con_101.rel (backward_orbit_subspace Λ f s c 𝔟) (backward_orbit_subspace Λ f s c h_loc_9128) ≤ Con_101.rel (IterateGrowthBounds.gen Λ f 𝔟 h) (IterateGrowthBounds.gen Λ f h_loc_9128 h') := by
  have le : backward_orbit_subspace Λ f s c (𝔟.log_quadratic_bound h_loc_9128) ≤ backward_orbit_subspace Λ f s c 𝔟 ⊓ backward_orbit_subspace Λ f s c h_loc_9128 :=
    le_inf (SaturatedSiegelFamilyData.matrix_action_value_le c (SaturatedSiegelFamilyData.le_iff_pointwise.2 fun _ => inf_le_left)) (SaturatedSiegelFamilyData.matrix_action_value_le c (SaturatedSiegelFamilyData.le_iff_pointwise.2 fun _ => inf_le_right))
  have := Fin_101.ratio_multiplier_mono le
  rw [backward_orbit_subspace, SaturatedSiegelFamilyData.multiplier_eq_minor_criterion (interpolation_bound_of_height _)] at this
  rw [Con_101.rel, Con_101.rel, ← IterateGrowthBounds.gen_eq_inf, IterateGrowthBounds.column_weight_eq_exp, IterateGrowthBounds.column_weight_eq_exp, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier]
  rw [backward_orbit_subspace, SaturatedSiegelFamilyData.multiplier_eq_minor_criterion (interpolation_bound_of_height _), ← backward_orbit_subspace]
  linarith

structure GeneratorPreservingMap (j : ℕ) (s : OnePoint K) (c : CoreHypotheses M) (F : IterateGrowthBounds Λ M →o M.Sub Unit) : Prop where
  val : ∀ x, val (F x) = val x
  gen : ∀ i 𝔟 h, F (IterateGrowthBounds.gen Λ (j + i) 𝔟 h) = backward_orbit_subspace Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟

theorem exists_generator_preserving_order_hom (j : ℕ) (s : OnePoint K) (c : CoreHypotheses M) : ∃ F : IterateGrowthBounds Λ M →o M.Sub Unit, GeneratorPreservingMap j s c F := by
  let P : IterateGrowthBounds Λ M → M.Sub Unit → Prop := fun x S =>
    ∃ i 𝔟 h, x = IterateGrowthBounds.gen Λ (j + i) 𝔟 h ∧ S = backward_orbit_subspace Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟
  have lift : ∀ {i 𝔟 h} (k : ℕ), ∃ h_loc_9128 h', IterateGrowthBounds.gen Λ (j + i) 𝔟 h = IterateGrowthBounds.gen Λ (j + (i + k)) h_loc_9128 h' ∧
      backward_orbit_subspace Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟 = backward_orbit_subspace Λ (j + (i + k)) s (c.smul (Λ.q ^ (i + k))) h_loc_9128 := by
    intro i 𝔟 h k
    obtain ⟨h_loc_9128, h', e, e'⟩ := exists_common_number_field (Λ := Λ) (j + i) k 𝔟 h
    refine ⟨h_loc_9128, h', by rw [← e, Nat.add_assoc], ?_⟩
    rw [← e', Nat.add_assoc]
    exact backward_orbit_subspace_congr _ (by rw [smul_smul_z, pow_add, mul_comm]) (by rw [smul_smul_z_prime, pow_add, mul_comm])
  refine (Con_101.exists_order_hom_preserving_value (P := P) ?_ ?_ ?_).imp fun F hF =>
    ⟨hF.2, fun i 𝔟 h => hF.1 _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩
  · rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨k, h_loc_9128, h', rfl, rfl⟩
    obtain ⟨𝔠, _, e₁, e₂⟩ := lift (i := i) (h := h) k
    obtain ⟨h_arg_7526, _, e₁', e₂'⟩ := lift (i := k) (h := h') i
    rw [e₁, e₂, e₁', e₂', Nat.add_comm k i]
    exact generated_subspace_relation_bound _ _ _ _ _
  · intro x ε hε
    obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, mab_100⟩ := mem_growth_lift j x ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, mab_100⟩
  · rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    rw [IterateGrowthBounds.column_weight_eq_exp, Fin_101.val_eq_ratio_multiplier, backward_orbit_subspace, SaturatedSiegelFamilyData.multiplier_eq_minor_criterion (interpolation_bound_of_height _)]

theorem equality_of_agreement_on_generators (j : ℕ) {L : Type*} [CompleteValuedLattice L] {F G : IterateGrowthBounds Λ M → L} (hF : Monotone F) (hG : Monotone G)
    (weighted_residue_average : ∀ x, val (F x) = val x) (h_loc_13291 : ∀ x, val (G x) = val x)
    (h : ∀ i 𝔟 h, F (IterateGrowthBounds.gen Λ (j + i) 𝔟 h) = G (IterateGrowthBounds.gen Λ (j + i) 𝔟 h)) (x : IterateGrowthBounds Λ M) : F x = G x :=
  Con_101.lattice_lipschitz_estimate (mem_growth_lift j) (Con_101.controlled_product_le_of_monotone_val_preserving hF weighted_residue_average) (Con_101.controlled_product_le_of_monotone_val_preserving hG h_loc_13291)
    (by rintro _ ⟨i, 𝔟, h', rfl⟩; exact h i 𝔟 h') x

theorem specialization_eq_const_model (f : ℕ) (S : M.Sub Unit) : IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S = IterateGrowthBounds.gen Λ f (SaturatedSiegelFamilyData.const S) (SaturatedSiegelFamilyData.const_condition_and_bound S).1 :=
  IterateGrowthBounds.ext fun _ => (SaturatedSiegelFamilyData.const_fiber S _).symm

namespace GeneratorPreservingMap
variable {j : ℕ} {s : OnePoint K} {c : CoreHypotheses M} {F : IterateGrowthBounds Λ M →o M.Sub Unit} (hF : GeneratorPreservingMap j s c F)
include hF

theorem log_estimate_of_parameter_bounds (x y : IterateGrowthBounds Λ M) : Con_101.is_term_conditional_prod (F x) (F y) ≤ Con_101.is_term_conditional_prod x y := Con_101.controlled_product_le_of_monotone_val_preserving F.mono hF.val x y

theorem top : F ⊤ = ⊤ := CompleteValuedLattice.eq_top_of_le_val ((hF.val ⊤).trans IterateGrowthBounds.weight_integral_eq_double_sum).ge

theorem box_parametrization_bot : F ⊥ = ⊥ := Mri_100.map_bot_eq_bot F hF.val

theorem map_generator_eq_backward_orbit (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) : F (IterateGrowthBounds.gen Λ j 𝔟 h) = backward_orbit_subspace Λ j s c 𝔟 :=
  (hF.gen 0 𝔟 h).trans (backward_orbit_smul_pow_zero j s c 𝔟)

theorem algebraic_relation_of_cofinite_specializations (S : M.Sub Unit) : F (IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S) = c.submodule_value_eq_limit Unit S := by
  rw [specialization_eq_const_model j, hF.map_generator_eq_backward_orbit, backward_orbit_subspace, SaturatedSiegelFamilyData.constant_model_value_of_det_ne_zero (interpolation_bound_of_height _)]

theorem submodule_value_smul_pow (i : ℕ) (S : M.Sub Unit) : (c.smul (Λ.q ^ i)).submodule_value_eq_limit Unit S = c.submodule_value_eq_limit Unit S := by
  rw [← hF.algebraic_relation_of_cofinite_specializations, specialization_eq_const_model (j + i), hF.gen, backward_orbit_subspace, SaturatedSiegelFamilyData.constant_model_value_of_det_ne_zero (interpolation_bound_of_height _)]

theorem iterate_le_of_le_cutoff {A : M.Sub Unit} (hA : Mri_100.filtration_pair_compatible_1 c.z c.z' A) {x : IterateGrowthBounds Λ M} (hx : x ≤ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A) : F x ≤ A :=
  (F.mono hx).trans_eq ((hF.algebraic_relation_of_cofinite_specializations A).trans (c.compatible_submodule_fixed hA))
end GeneratorPreservingMap

end weighted_atlas_transform.PolynomialDistribution_1
end Ari_102

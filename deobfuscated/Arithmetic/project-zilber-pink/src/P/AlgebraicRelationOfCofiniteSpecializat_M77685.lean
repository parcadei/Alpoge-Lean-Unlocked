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
  rw [smul_z, smul_z, smul_z, smul_smul, Nat.cast_mul]
theorem smul_smul_z_prime (c : CoreHypotheses M) (a b : ℕ) : ((c.smul a).smul b).z' = (c.smul (b * a)).z' := by
  rw [scaled_core_coordinate, scaled_core_coordinate, scaled_core_coordinate, smul_smul, Nat.cast_mul]

def backward_orbit_subspace (Λ : ThresholdIndexedPath K) (f : ℕ) (s : OnePoint K) (c : CoreHypotheses M) (𝔟 : SaturatedSiegelFamilyData M) : M.Sub Unit :=
  𝔟.matrix_action_value (projective_point_matrix (Λ.coordinate_derivative_of_simple_root f s)) c

theorem backward_orbit_subspace_congr {f : ℕ} {s : OnePoint K} {c c' : CoreHypotheses M} (𝔟 : SaturatedSiegelFamilyData M) (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    backward_orbit_subspace Λ f s c' 𝔟 = backward_orbit_subspace Λ f s c 𝔟 := matrix_action_congr_coordinates (interpolation_bound_of_height _) 𝔟 hz hz'

theorem backward_orbit_smul_pow_zero (f : ℕ) (s : OnePoint K) (c : CoreHypotheses M) (𝔟 : SaturatedSiegelFamilyData M) :
    backward_orbit_subspace Λ f s (c.smul (Λ.q ^ 0)) 𝔟 = backward_orbit_subspace Λ f s c 𝔟 := backward_orbit_subspace_congr 𝔟 (by simp [smul_z]) (by simp [scaled_core_coordinate])

theorem backward_orbit_subspace_succ_pull (f : ℕ) (s : OnePoint K) (c : CoreHypotheses M) (𝔟 : SaturatedSiegelFamilyData M) :
    backward_orbit_subspace Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = backward_orbit_subspace Λ f s c 𝔟 := by
  unfold backward_orbit_subspace
  rw [SaturatedSiegelFamilyData.pullback_matrix_action, ThresholdIndexedPath.specialization_succ_compatibility]

private theorem val_backward_orbit_subspace (f : ℕ) (s : OnePoint K) (c : CoreHypotheses M) (𝔟 : SaturatedSiegelFamilyData M) : val (backward_orbit_subspace Λ f s c 𝔟) = 𝔟.exi_111 :=
  (Fin_101.val_eq_ratio_multiplier _).trans (SaturatedSiegelFamilyData.multiplier_eq_minor_criterion (interpolation_bound_of_height _) 𝔟 c)

variable [Infinite K]

private theorem generated_subspace_relation_bound (f : ℕ) (s : OnePoint K) (c : CoreHypotheses M) {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) :
    Con_101.rel (backward_orbit_subspace Λ f s c 𝔟) (backward_orbit_subspace Λ f s c h_loc_9128) ≤ Con_101.rel (IterateGrowthBounds.gen Λ f 𝔟 h) (IterateGrowthBounds.gen Λ f h_loc_9128 h') := by
  have wed_100 := Con_101.val_mono (le_inf (SaturatedSiegelFamilyData.matrix_action_value_le c (SaturatedSiegelFamilyData.le_iff_pointwise.2 fun _ => inf_le_left))
    (SaturatedSiegelFamilyData.matrix_action_value_le c (SaturatedSiegelFamilyData.le_iff_pointwise.2 fun _ => inf_le_right)) :
    backward_orbit_subspace Λ f s c (𝔟.log_quadratic_bound h_loc_9128) ≤ backward_orbit_subspace Λ f s c 𝔟 ⊓ backward_orbit_subspace Λ f s c h_loc_9128)
  rw [val_backward_orbit_subspace] at wed_100
  rw [Con_101.rel, Con_101.rel, ← IterateGrowthBounds.gen_eq_inf, IterateGrowthBounds.column_weight_eq_exp, IterateGrowthBounds.column_weight_eq_exp, val_backward_orbit_subspace]
  linarith

theorem exists_common_number_field (f k : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) : ∃ h_loc_9128 h', IterateGrowthBounds.gen Λ (f + k) h_loc_9128 h' = IterateGrowthBounds.gen Λ f 𝔟 h ∧
    ∀ s c, backward_orbit_subspace Λ (f + k) s (c.smul (Λ.q ^ k)) h_loc_9128 = backward_orbit_subspace Λ f s c 𝔟 := by
  induction k with
  | zero => exact ⟨𝔟, h, rfl, fun s c => backward_orbit_smul_pow_zero f s c 𝔟⟩
  | succ k ih =>
    obtain ⟨h_loc_9128, h', hg, ht⟩ := ih
    refine ⟨h_loc_9128.pull Λ, (h_loc_9128.pull_invariants_and_degree Λ).2.1.2 h', (IterateGrowthBounds.gen_pull_succ (f + k) h').trans hg, fun s c => ?_⟩
    refine ((backward_orbit_subspace_congr _ ?_ ?_).trans (backward_orbit_subspace_succ_pull (f + k) s (c.smul (Λ.q ^ k)) h_loc_9128)).trans (ht s c) <;>
      simp only [smul_smul_z, smul_smul_z_prime, pow_succ']

private theorem backward_orbit_smul_pow (j : ℕ) (s : OnePoint K) (c : CoreHypotheses M) {i m : ℕ} (hm : i ≤ m) (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) :
    ∃ 𝔞 ha, IterateGrowthBounds.gen Λ (j + m) 𝔞 ha = IterateGrowthBounds.gen Λ (j + i) 𝔟 h ∧
      backward_orbit_subspace Λ (j + m) s (c.smul (Λ.q ^ m)) 𝔞 = backward_orbit_subspace Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨𝔞, ha, hg, ht⟩ := exists_common_number_field (Λ := Λ) (j + i) k 𝔟 h
  refine ⟨𝔞, ha, by rw [← Nat.add_assoc]; exact hg, ?_⟩
  rw [← ht s (c.smul (Λ.q ^ i)), ← Nat.add_assoc]
  exact backward_orbit_subspace_congr _ (by rw [smul_smul_z, ← pow_add, Nat.add_comm k i])
    (by rw [smul_smul_z_prime, ← pow_add, Nat.add_comm k i])

def exists_field_extension_of_integral (Λ : ThresholdIndexedPath K) (M : Fin_101.{0} K) (j : ℕ) : Set (IterateGrowthBounds Λ M) := {x | ∃ i 𝔟 h, x = IterateGrowthBounds.gen Λ (j + i) 𝔟 h}

theorem mem_growth_lift (j : ℕ) (x : IterateGrowthBounds Λ M) : x ∈ Con_101.is_algebraic_of_mem_adjoin_1 (exists_field_extension_of_integral Λ M j) := fun ε hε => by
  obtain ⟨f, 𝔟, h, hn⟩ := x.2 (ε / 2) (half_pos hε)
  obtain ⟨h_loc_9128, h', he, -⟩ := exists_common_number_field (Λ := Λ) f j 𝔟 h
  have mab_100 : Con_101.is_term_conditional_prod x (IterateGrowthBounds.gen Λ f 𝔟 h) ≤ ε / 2 := (IterateGrowthBounds.product_bound_iff _ _ _).2 hn
  refine ⟨_, ⟨f, h_loc_9128, h', rfl⟩, ?_⟩
  rw [Nat.add_comm, he]
  linarith

structure GeneratorPreservingMap (j : ℕ) (s : OnePoint K) (c : CoreHypotheses M) (F : IterateGrowthBounds Λ M →o M.Sub Unit) : Prop where
  val : ∀ x, val (F x) = val x
  gen : ∀ i 𝔟 h, F (IterateGrowthBounds.gen Λ (j + i) 𝔟 h) = backward_orbit_subspace Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟

theorem exists_generator_preserving_order_hom (j : ℕ) (s : OnePoint K) (c : CoreHypotheses M) : ∃ F : IterateGrowthBounds Λ M →o M.Sub Unit, GeneratorPreservingMap j s c F := by
  let P : IterateGrowthBounds Λ M → M.Sub Unit → Prop := fun x S =>
    ∃ i 𝔟 h, x = IterateGrowthBounds.gen Λ (j + i) 𝔟 h ∧ S = backward_orbit_subspace Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟
  have short : ∀ {a a' b b'}, P a a' → P b b' → Con_101.rel a' b' ≤ Con_101.rel a b := by
    rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨i', h_loc_9128, h', rfl, rfl⟩
    obtain ⟨𝔞, ha, ga, ta⟩ := backward_orbit_smul_pow (Λ := Λ) j s c (le_max_left i i') 𝔟 h
    obtain ⟨h_arg_5467, ha', coordinate_mem_of_residue_derivation, h_loc_5229⟩ := backward_orbit_smul_pow (Λ := Λ) j s c (le_max_right i i') h_loc_9128 h'
    rw [← ga, ← coordinate_mem_of_residue_derivation, ← ta, ← h_loc_5229]
    exact generated_subspace_relation_bound _ _ _ ha ha'
  have dense : ∀ a, a ∈ Con_101.is_algebraic_of_mem_adjoin_1 {b | ∃ b', P b b'} := fun a ε hε => by
    obtain ⟨b, ⟨i, 𝔟, h, rfl⟩, hb⟩ := mem_growth_lift j a ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, hb⟩
  have val_eq : ∀ {a a'}, P a a' → val a' = val a := by
    rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    rw [val_backward_orbit_subspace, IterateGrowthBounds.column_weight_eq_exp]
  obtain ⟨F, hP, wed_100⟩ := Con_101.exists_order_hom_preserving_value short dense val_eq
  exact ⟨F, ⟨wed_100, fun i 𝔟 h => hP _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩⟩

theorem equality_of_agreement_on_generators (j : ℕ) {L : Type*} [CompleteValuedLattice L] {F G : IterateGrowthBounds Λ M → L} (hF : Monotone F) (hG : Monotone G)
    (weighted_residue_average : ∀ x, val (F x) = val x) (h_loc_13291 : ∀ x, val (G x) = val x)
    (h : ∀ i 𝔟 h, F (IterateGrowthBounds.gen Λ (j + i) 𝔟 h) = G (IterateGrowthBounds.gen Λ (j + i) 𝔟 h)) (x : IterateGrowthBounds Λ M) : F x = G x := by
  refine Con_101.lattice_lipschitz_estimate (mem_growth_lift j) (f := F) (g := G)
    (Con_101.controlled_product_with_indicator_map_le hF fun a b _ => by rw [weighted_residue_average, weighted_residue_average])
    (Con_101.controlled_product_with_indicator_map_le hG fun a b _ => by rw [h_loc_13291, h_loc_13291]) ?_ x
  rintro _ ⟨i, 𝔟, h', rfl⟩
  exact h i 𝔟 h'

theorem specialization_eq_const_model (f : ℕ) (S : M.Sub Unit) : IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S = IterateGrowthBounds.gen Λ f (SaturatedSiegelFamilyData.const S) (SaturatedSiegelFamilyData.const_condition_and_bound S).1 :=
  IterateGrowthBounds.ext fun _ => (SaturatedSiegelFamilyData.const_fiber S _).symm

namespace GeneratorPreservingMap
variable {j : ℕ} {s : OnePoint K} {c : CoreHypotheses M} {F : IterateGrowthBounds Λ M →o M.Sub Unit} (hF : GeneratorPreservingMap j s c F)
include hF

theorem log_estimate_of_parameter_bounds (x y : IterateGrowthBounds Λ M) : Con_101.is_term_conditional_prod (F x) (F y) ≤ Con_101.is_term_conditional_prod x y :=
  Con_101.controlled_product_with_indicator_map_le F.monotone (fun a b _ => by rw [hF.val, hF.val]) x y

theorem top : F ⊤ = ⊤ := CompleteValuedLattice.eq_top_of_le_val (by rw [hF.val, Fin_101.weight_integral_eq_double_sum, ← IterateGrowthBounds.weight_integral_eq_double_sum (Λ := Λ)]; rfl)
theorem box_parametrization_bot : F ⊥ = ⊥ := CompleteValuedLattice.eq_bot_of_val_nonpos_1 ((hF.val ⊥).trans_le (CompleteValuedLattice.val_bot (L := IterateGrowthBounds Λ M)).le)

theorem map_generator_eq_backward_orbit (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) : F (IterateGrowthBounds.gen Λ j 𝔟 h) = backward_orbit_subspace Λ j s c 𝔟 :=
  (hF.gen 0 𝔟 h).trans (backward_orbit_smul_pow_zero j s c 𝔟)

theorem algebraic_relation_of_cofinite_specializations (S : M.Sub Unit) : F (IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S) = c.submodule_value_eq_limit Unit S := by
  rw [specialization_eq_const_model j S, hF.map_generator_eq_backward_orbit]
  exact SaturatedSiegelFamilyData.constant_model_value_of_det_ne_zero (interpolation_bound_of_height _) c S

theorem submodule_value_smul_pow (i : ℕ) (S : M.Sub Unit) : (c.smul (Λ.q ^ i)).submodule_value_eq_limit Unit S = c.submodule_value_eq_limit Unit S := by
  have e := hF.gen i (SaturatedSiegelFamilyData.const S) (SaturatedSiegelFamilyData.const_condition_and_bound S).1
  rw [← specialization_eq_const_model, hF.algebraic_relation_of_cofinite_specializations] at e
  exact (SaturatedSiegelFamilyData.constant_model_value_of_det_ne_zero (interpolation_bound_of_height _) _ S).symm.trans e.symm

theorem iterate_le_of_le_cutoff {A : M.Sub Unit} (hA : Mri_100.filtration_pair_compatible_1 c.z c.z' A) {x : IterateGrowthBounds Λ M} (hx : x ≤ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A) : F x ≤ A :=
  (F.monotone hx).trans (by rw [hF.algebraic_relation_of_cofinite_specializations, c.compatible_submodule_fixed hA])
end GeneratorPreservingMap

end weighted_atlas_transform.PolynomialDistribution_1
end Ari_102

module
public import P.TendstoSingleDepthWeight_M75561
public import P.BoundedAevalOfCommonDenominator_M52795

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 int_102 int_102.Sub
namespace weighted_atlas_transform.PolynomialMatrixIntegration
variable {K : Type} [Field K] {M : Fin_101.{0} K}

def optional_place_transition (z : M.F) (m : ℤ) : M.Sub Unit := z.step m

theorem optional_place_transition_antitone (z : M.F) : Antitone (optional_place_transition z) := fun _ _ h => z.anti (Int.cast_le.2 h)

theorem step_of_eq_int (z : M.F) {a : ℝ} {m : ℤ} (h : a = m) : z.step a = optional_place_transition z m := by rw [h]; rfl
theorem transition_eq_top_of_le_neg {z : M.F} {R : ℕ} (h : is_bounded_integral_filtration z R) {m : ℤ} (hm : m ≤ -R) : optional_place_transition z m = ⊤ :=
  top_unique (h.2.1.symm.le.trans (z.anti (by exact_mod_cast hm)))
theorem transition_eq_bot_of_lt_index {z : M.F} {R : ℕ} (h : is_bounded_integral_filtration z R) {m : ℤ} (hm : (R : ℤ) < m) : optional_place_transition z m = ⊥ := by
  have hm' : (R : ℤ) + 1 ≤ m := Int.add_one_le_iff.2 hm
  exact eq_bot_iff.2 ((z.anti (by exact_mod_cast hm')).trans h.2.2.le)

private theorem unit_subobject_sum (A : M.Sub Unit) : (deriv_eq_sum_of_weighted_sum fun _ : Unit => A) = A :=
  Subtype.ext (Submodule.ext fun x => (mem_coordinate_product_iff _ x).trans ⟨fun h => h (), fun h _ => h⟩)

variable (c : CoreHypotheses M)

def swap : CoreHypotheses M := ⟨c.z', c.z, c.R, (binary_sum_comm _ _).trans c.adj_100, c.is_integral_of_jet_coordinates⟩

def exists_idempotent_of_prime_components (m : ℤ) : M.toint_102.admissible_endomorphisms := c.exists_orthogonal_filtration_projections.choose m

def thi_100 (m : ℤ) : M.W →ₗ[K] M.W := (exists_idempotent_of_prime_components c m).1
theorem idempotent_apply_apply (m : ℤ) (w : M.W) : (exists_idempotent_of_prime_components c m).1 w = thi_100 c m w := rfl
theorem frame_projection_idempotent (m : ℤ) (w : M.W) : thi_100 c m (thi_100 c m w) = thi_100 c m w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.exists_orthogonal_filtration_projections.choose_spec.1 m)) w
theorem frame_action_comp_eq_zero_of_ne {l m : ℤ} (h : l ≠ m) (w : M.W) : thi_100 c l (thi_100 c m w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.exists_orthogonal_filtration_projections.choose_spec.2.1 l m h)) w
theorem sum_fiber_measures_eq_one (w : M.W) : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, thi_100 c m w = w := by
  have h := LinearMap.congr_fun (congrArg Subtype.val c.exists_orthogonal_filtration_projections.choose_spec.2.2.1) w
  simpa [thi_100, exists_idempotent_of_prime_components, LinearMap.sum_apply] using h

private theorem frame_matrix_mul_mem_inf (m : ℤ) (w : M.W) : thi_100 c m w ∈ (c.z.step m ⊓ c.z'.step (-m)).bounded_aeval_of_common_denominator := by
  rw [← c.exists_orthogonal_filtration_projections.choose_spec.2.2.2.1 m]
  exact image_membership_criterion.2 ⟨w, mem_top_evaluation w, rfl⟩
theorem lie_action_mem (m : ℤ) (w : M.W) : thi_100 c m w ∈ (optional_place_transition c.z m).bounded_aeval_of_common_denominator := (mem_inf_iff_2.1 (frame_matrix_mul_mem_inf c m w)).1
theorem transition_denominator_bound (m : ℤ) (w : M.W) : thi_100 c m w ∈ (optional_place_transition c.z' (-m)).bounded_aeval_of_common_denominator := by
  simpa [optional_place_transition] using (mem_inf_iff_2.1 (frame_matrix_mul_mem_inf c m w)).2

private theorem submodule_le_idempotent_kernel {l m : ℤ} (h : l ≠ m) :
    Sub.transform_submodule (c.exists_orthogonal_filtration_projections.choose m) (⊤ : M.Sub Unit) ≤ Sub.transform_submodule_2 (exists_idempotent_of_prime_components c l) ⊥ :=
  le_of_test_set_subset fun _ hw => by
    obtain ⟨v, -, rfl⟩ := image_membership_criterion.1 hw
    exact mem_bot_iff_eq_zero_1.2 (frame_action_comp_eq_zero_of_ne c h v)

variable {c} {m : ℤ} {w : M.W}
theorem denominator_membership_via_vanishing : w ∈ (optional_place_transition c.z m).bounded_aeval_of_common_denominator ↔ ∀ l < m, thi_100 c l w = 0 := by
  refine ⟨fun h l hl => ?_, fun h => ?_⟩
  · have hle : optional_place_transition c.z m ≤ Sub.transform_submodule_2 (exists_idempotent_of_prime_components c l) ⊥ := by
      rw [optional_place_transition, c.exists_orthogonal_filtration_projections.choose_spec.2.2.2.2.1 m]
      exact iSup₂_le fun i hi => submodule_le_idempotent_kernel c (by omega)
    exact mem_bot_iff_eq_zero_1.1 (complexity_bound_mono hle h)
  · rw [← sum_fiber_measures_eq_one c w]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_or_ge i m with hi | hi
    · rw [h i hi]
      exact Submodule.zero_mem _
    · exact complexity_bound_mono (optional_place_transition_antitone c.z hi) (lie_action_mem c i w)
theorem mem_negative_step_iff : w ∈ (optional_place_transition c.z' (-m)).bounded_aeval_of_common_denominator ↔ ∀ l > m, thi_100 c l w = 0 := by
  refine ⟨fun h l hl => ?_, fun h => ?_⟩
  · have hle : optional_place_transition c.z' (-m) ≤ Sub.transform_submodule_2 (exists_idempotent_of_prime_components c l) ⊥ := by
      rw [optional_place_transition, Int.cast_neg, c.exists_orthogonal_filtration_projections.choose_spec.2.2.2.2.2.1 m]
      exact iSup₂_le fun i hi => submodule_le_idempotent_kernel c (by omega)
    exact mem_bot_iff_eq_zero_1.1 (complexity_bound_mono hle h)
  · rw [← sum_fiber_measures_eq_one c w]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_or_ge m i with hi | hi
    · rw [h i hi]
      exact Submodule.zero_mem _
    · exact complexity_bound_mono (optional_place_transition_antitone c.z' (neg_le_neg hi)) (transition_denominator_bound c i w)

theorem eq_of_frame_eq {w' : M.W} (h : ∀ l, -(c.R : ℤ) ≤ l → l ≤ c.R → thi_100 c l w = thi_100 c l w') : w = w' := by
  rw [← sum_fiber_measures_eq_one c w, ← sum_fiber_measures_eq_one c w']
  exact Finset.sum_congr rfl fun l hl => h l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2
theorem frame_eq_zero_of_lt (h : (c.R : ℤ) < m) (w : M.W) : thi_100 c m w = 0 := by
  have hw := lie_action_mem c m w
  rwa [transition_eq_bot_of_lt_index c.int h, mem_bot_iff_eq_zero_1] at hw
theorem frame_matrix_mul_eq_zero_below_range (h : m < -(c.R : ℤ)) (w : M.W) : thi_100 c m w = 0 := by
  have hw := transition_denominator_bound c m w
  rwa [transition_eq_bot_of_lt_index c.is_integral_of_jet_coordinates (by omega), mem_bot_iff_eq_zero_1] at hw

theorem vanishes_on_multiples_closure (h : w ∈ (optional_place_transition c.z (m + 1)).bounded_aeval_of_common_denominator) (h' : w ∈ (optional_place_transition c.z' (-m)).bounded_aeval_of_common_denominator) : w = 0 :=
  eq_of_frame_eq (c := c) fun l _ _ => by
    rw [map_zero]
    rcases lt_or_ge l (m + 1) with hl | hl
    exacts [denominator_membership_via_vanishing.1 h l hl, mem_negative_step_iff.1 h' l (by omega)]
theorem mem_transition_succ (h : w ∈ (optional_place_transition c.z m).bounded_aeval_of_common_denominator) : w - thi_100 c m w ∈ (optional_place_transition c.z (m + 1)).bounded_aeval_of_common_denominator :=
  denominator_membership_via_vanishing.2 fun l hl => by
    rw [map_sub]
    rcases eq_or_ne l m with rfl | eva_108
    · rw [frame_projection_idempotent, sub_self]
    · rw [frame_action_comp_eq_zero_of_ne c eva_108, denominator_membership_via_vanishing.1 h l (by omega), sub_zero]
theorem filtered_coordinate_membership (h : w ∈ (optional_place_transition c.z' (-m)).bounded_aeval_of_common_denominator) : w - thi_100 c m w ∈ (optional_place_transition c.z' (-(m - 1))).bounded_aeval_of_common_denominator :=
  mem_negative_step_iff.2 fun l hl => by
    rw [map_sub]
    rcases eq_or_ne l m with rfl | eva_108
    · rw [frame_projection_idempotent, sub_self]
    · rw [frame_action_comp_eq_zero_of_ne c eva_108, mem_negative_step_iff.1 h l (by omega), sub_zero]

theorem frame_matrix_fixes_intersection (h : w ∈ (optional_place_transition c.z m).bounded_aeval_of_common_denominator) (h' : w ∈ (optional_place_transition c.z' (-m)).bounded_aeval_of_common_denominator) : thi_100 c m w = w :=
  eq_of_frame_eq (c := c) fun l _ _ => by
    rcases lt_trichotomy l m with hl | rfl | hl
    · rw [frame_action_comp_eq_zero_of_ne c hl.ne, denominator_membership_via_vanishing.1 h l hl]
    · exact frame_projection_idempotent c _ w
    · rw [frame_action_comp_eq_zero_of_ne c hl.ne', mem_negative_step_iff.1 h' l hl]
theorem pair_compatible_swap_iff {S : M.Sub Unit} : Mri_100.filtration_pair_compatible_1 (swap c).z (swap c).z' S ↔ Mri_100.filtration_pair_compatible_1 c.z c.z' S :=
  Iff.of_eq (congrArg (· = (0 : ℝ)) (add_comm _ _))

theorem submodule_value_eq_sup_layers (c : CoreHypotheses M) (S : M.Sub Unit) :
    c.submodule_value_eq_limit Unit S = ⨆ m : ℤ, ((S ⊓ optional_place_transition c.z m) ⊔ optional_place_transition c.z (m + 1)) ⊓ optional_place_transition c.z' (-m) := by
  delta CoreHypotheses.submodule_value_eq_limit
  simp only [unit_subobject_sum, optional_place_transition, Int.cast_add, Int.cast_one, Int.cast_neg]

theorem matrix_mul_mem_bounded_submodule {S : M.Sub Unit} (h : w ∈ S.bounded_aeval_of_common_denominator) (h' : w ∈ (optional_place_transition c.z m).bounded_aeval_of_common_denominator) : thi_100 c m w ∈ (c.submodule_value_eq_limit Unit S).bounded_aeval_of_common_denominator := by
  rw [submodule_value_eq_sup_layers]
  refine complexity_bound_mono (le_iSup (fun m : ℤ => ((S ⊓ optional_place_transition c.z m) ⊔ optional_place_transition c.z (m + 1)) ⊓ optional_place_transition c.z' (-m)) m)
    (mem_inf_iff_2.2 ⟨sub_mem_bounded_aeval.2 ⟨w, mem_inf_iff_2.2 ⟨h, h'⟩, ?_⟩, transition_denominator_bound c m w⟩)
  rw [← neg_sub]
  exact Submodule.neg_mem _ (mem_transition_succ h')

end weighted_atlas_transform.PolynomialMatrixIntegration
end Ari_102

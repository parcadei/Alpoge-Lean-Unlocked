module

public import P.SmallRangeSequence_M77340
public import P.HomogeneousEliminationData_M96691

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteProduct_1
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] {D : FiniteFamilyData B} {ε γ₀ G : ℝ} {R : Set double_block_equiv}

def valuation_transfer_of_weights (D : FiniteFamilyData B) (t : D.J → ℝ) : finite_index_type_2 D → double_block_equiv := Sum.elim (fun a => D.pos a) fun j => D.map_of_equiv_add_smul j (t j)

theorem recursive_specialization_eq_block_position (t : D.J → ℝ) (b : B) : recursive_specialization (ind_103 D) (valuation_transfer_of_weights D t) b = D.block_position_set t b := by
  ext p
  simp [recursive_specialization, FiniteFamilyData.block_position_set, ind_103, valuation_transfer_of_weights, and_assoc]

theorem weight_eq_sum_over_fiber (t : D.J → ℝ) (b : B) : witt_lift_binary_variable_weight (D.block_position_set t b) = Flat.half_support_integral fun h : {h // ind_103 D h = b} => valuation_transfer_of_weights D t h := by
  rw [half_support_integral_eq_range, ← recursive_specialization_eq_block_position, recursive_specialization, Set.image_eq_range]
  rfl

theorem index_to_base_surjective (hD : D.Num_100 ε γ₀) (hγ : 0 < γ₀) : Function.Surjective (ind_103 D) := fun b => by
  obtain ⟨a, rfl⟩ := hD.exists_theta_mem_mul_with_smul_identity b
  rcases hc : D.partial_map a with _ | i
  · exact ⟨.inl ⟨a, hc⟩, rfl⟩
  · obtain ⟨j, hj⟩ := nonempty_of_sum_ne_zero (hγ.trans_le (hD.gamma_le_weight i)).ne'
    refine ⟨.inr j, (hD.node_eq_of_some _ _ (hD.lookup_eq_some j)).trans ?_⟩
    rw [(mem_filter.1 hj).2, hD.node_eq_of_some a i hc]

section mem
variable (hD : D.Num_100 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.exists_finite_valuation_test b ⊆ R)

include hR in
theorem indicator_difference_mem (a : D.A) : D.pos a ∈ R := hR (D.node a) ⟨a, rfl, rfl⟩

include hD hc hR in
theorem coordinate_mem_1 (j : D.J) : D.tripotent_period_estimate j ∈ R := convexHull_min (hR _) hc (hD.coordinate_mem_1 j)

include hD hc hR in
theorem cube_term_mem (t : D.J → Set.Icc (0 : ℝ) 1) : ∀ h, valuation_transfer_of_weights D (fun j => t j) h ∈ R
  | .inl a => indicator_difference_mem hR a
  | .inr j => hc.lineMap_mem (indicator_difference_mem hR _) (coordinate_mem_1 hD hc hR j) (t j).2

def cube_term (t : D.J → Set.Icc (0 : ℝ) 1) (h : finite_index_type_2 D) : R := ⟨valuation_transfer_of_weights D (fun j => t j) h, cube_term_mem hD hc hR t h⟩

def exists_large_parameter_threshold (ψ : LabelledConfigurationFunctional R B G) (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : ℝ :=
  (ψ.I b fun h : {h // ind_103 D h = b} => cube_term hD hc hR t h) - witt_lift_binary_variable_weight (D.block_position_set (fun j => t j) b)

end mem

def tensor_functional_bound_1 (D : FiniteFamilyData B) (t : D.J → ℝ) : ℝ := ∑ b, (witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) - witt_lift_binary_variable_weight (D.block_position_set t b))

def shift (D : FiniteFamilyData B) (t t' : D.J → ℝ) : ℝ := ∑ h, dist (valuation_transfer_of_weights D t h) (valuation_transfer_of_weights D t' h)

theorem shift_nonneg (t t' : D.J → ℝ) : 0 ≤ shift D t t' := sum_nonneg fun _ _ => dist_nonneg

theorem continuous_shift_left (t' : D.J → ℝ) : Continuous fun t => shift D t t' := by
  refine continuous_finsetSum _ fun h _ => Continuous.dist ?_ continuous_const
  rcases h with a | j
  · exact continuous_const
  · exact (AffineMap.lineMap_continuous).comp (continuous_apply j)

theorem shift_apply_eq_zero (t : D.J → ℝ) : shift D t t = 0 := by simp [shift]

theorem block_width_sub_le (t t' : D.J → ℝ) (b : B) :
    |witt_lift_binary_variable_weight (D.block_position_set t b) - witt_lift_binary_variable_weight (D.block_position_set t' b)| ≤ Real.pi * shift D t t' := by
  have h : ∀ h, dist (valuation_transfer_of_weights D t h) (valuation_transfer_of_weights D t' h) ≤ shift D t t' := fun h =>
    single_le_sum (f := fun h => dist (valuation_transfer_of_weights D t h) (valuation_transfer_of_weights D t' h)) (fun _ _ => dist_nonneg) (mem_univ h)
  rw [weight_eq_sum_over_fiber, weight_eq_sum_over_fiber, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨half_support_integral_le_add_pi_mul _ _ (shift_nonneg t t') fun v => h v,
    half_support_integral_le_add_pi_mul _ _ (shift_nonneg t t') fun v => dist_comm (valuation_transfer_of_weights D t v) _ ▸ h v⟩

theorem continuous_block_position_value (b : B) : Continuous fun t : D.J → ℝ => witt_lift_binary_variable_weight (D.block_position_set t b) := by
  refine continuous_iff_continuousAt.2 fun t' => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => block_width_sub_le t t' b) ?_
  simpa [shift_apply_eq_zero] using ((continuous_shift_left t').tendsto t').const_mul Real.pi

theorem continuous_tensor_functional : Continuous (tensor_functional_bound_1 D) :=
  continuous_finsetSum _ fun b _ => continuous_const.sub (continuous_block_position_value b)

theorem tensor_functional_le_sum_widths (t : D.J → ℝ) : tensor_functional_bound_1 D t ≤ ∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) :=
  sum_le_sum fun b _ => sub_le_self _ (weight_eq_sum_over_fiber t b ▸ half_support_integral_nonneg _)

variable (F : Flat) (hD : D.Num_100 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.exists_finite_valuation_test b ⊆ R)

theorem edge_embedding_restrict {ψ : LabelledConfigurationFunctional R B G} (hψ : ψ.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id) :
    ψ.edge_embedding_compatible (F.toMonotoneTensorFunctional.exi_108 Subtype.val) id id := fun T y => hψ T y

theorem parameter_threshold_nonneg (hγ : 0 < γ₀) {ψ : LabelledConfigurationFunctional R B G} (hψ : ψ.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id)
    (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : 0 ≤ exists_large_parameter_threshold hD hc hR ψ t b := by
  obtain ⟨h, hh⟩ := index_to_base_surjective hD hγ b
  have : Nonempty {h // ind_103 D h = b} := ⟨⟨h, hh⟩⟩
  have h1 := ψ.functional_le_labelled_value (edge_embedding_restrict F hψ) b fun h : {h // ind_103 D h = b} => cube_term hD hc hR t h
  rw [MonotoneTensorFunctional.pullback_function_apply, F.eval_eq_half_support_integral] at h1
  rw [exists_large_parameter_threshold, weight_eq_sum_over_fiber, sub_nonneg]
  exact h1

theorem cube_fiber_comparison (hG : 0 < G) {ψ : LabelledConfigurationFunctional R B G} (hψ : ψ.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id)
    (t t' : D.J → Set.Icc (0 : ℝ) 1) (b : B) :
    (ψ.I b fun h : {h // ind_103 D h = b} => cube_term hD hc hR t' h) ≤
      (ψ.I b fun h : {h // ind_103 D h = b} => cube_term hD hc hR t h) + shift D (fun j => t j) fun j => t' j := by
  refine (ψ.functional_le_add_sum_dist hG (edge_embedding_restrict F hψ) b _ _).trans (add_le_add le_rfl ?_)
  simp only [MonotoneTensorFunctional.pullback_distance, F.distance_eq_dist]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset (ind_103 D · = b) univ)
    fun _ _ _ => dist_nonneg)
  exact (sum_subtype _ (by simp) fun h => dist (valuation_transfer_of_weights D (fun j => t j) h) (valuation_transfer_of_weights D (fun j => t' j) h)).symm

theorem small_range_convex_hull (hγ : 0 < γ₀) (hG : 0 < G) (T : Inv_100 B Z W V X) (y : V → R) {κ e₀ η : ℝ} (hκ : 0 ≤ κ)
    (hη : 0 < η) (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : LabelledConfigurationFunctional R B G),
      SmallRangeSequence F (fun b => convexHull ℝ (D.block_position_set (fun j => t j) b)) ψ → e₀ + κ * tensor_functional_bound_1 D (fun j => t j) ≤ ψ.val T y) :
    ∃ lam : ℕ, ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : LabelledConfigurationFunctional R B G), ψ.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id →
      e₀ - η + κ * tensor_functional_bound_1 D (fun j => t j) ≤ ψ.val T y + lam * ∑ b, exists_large_parameter_threshold hD hc hR ψ t b := by
  by_contra hcon
  push Not at hcon
  choose t ψ hψ hlt using hcon
  let 𝒰 : Ultrafilter ℕ := .of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ψ', hψ'⟩ := LabelledConfigurationFunctional.exists_ultralimit_functional hG 𝒰 ψ
  obtain ⟨t', -, ht'⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map t) (by simp)
  have ht : Tendsto (fun n j => (t n j : ℝ)) 𝒰 (𝓝 fun j => (t' j : ℝ)) :=
    ((continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).tendsto t').comp ht'
  have ring_hom_ext_of_surjective_mod : ψ'.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id := fun S y' =>
    tendsto_nhds_unique (hψ' _ _) (tendsto_const_nhds.congr fun n => (hψ n S y').symm)
  have hnn := fun n => parameter_threshold_nonneg F hD hc hR hγ (hψ n) (t n)
  have h_loc_18716 : ∀ b, Tendsto (fun n => exists_large_parameter_threshold hD hc hR (ψ n) (t n) b) 𝒰 (𝓝 0) := fun b => by
    have hlim := (tendsto_const_div_atTop_nhds_zero_nat (e₀ + κ * ∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b))).mono_left h𝒰
    refine squeeze_zero' (Eventually.of_forall fun n => hnn n b) (h𝒰 ?_) hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 := single_le_sum (fun b _ => hnn n b) (mem_univ b)
    have h2 := mul_le_mul_of_nonneg_left (tensor_functional_le_sum_widths (D := D) fun j => t n j) hκ
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
    rw [le_div_iff₀ (by exact_mod_cast hn)]
    linarith [hlt n, (ψ n).nonneg_of_invariant_approximation T y]
  have hI : ∀ b, (ψ'.I b fun h : {h // ind_103 D h = b} => cube_term hD hc hR t' h) ≤
      witt_lift_binary_variable_weight (D.block_position_set (fun j => t' j) b) := fun b => by
    have h1 := ((h_loc_18716 b).add (((continuous_block_position_value b).tendsto _).comp ht)).add
      (((continuous_shift_left fun j => (t' j : ℝ)).tendsto _).comp ht)
    rw [shift_apply_eq_zero, zero_add, add_zero] at h1
    refine le_of_tendsto_of_tendsto' ((hψ' _ _).div_const _) h1 fun n => ?_
    have h2 := cube_fiber_comparison F hD hc hR hG (hψ n) (t n) t' b
    simp only [exists_large_parameter_threshold, Function.comp, sub_add_cancel]
    exact h2
  have hadm := fiber_weight_le_of_surjective F hG ring_hom_ext_of_surjective_mod (index_to_base_surjective hD hγ) (cube_term hD hc hR t') fun b =>
    (hI b).trans_eq (congrArg witt_lift_binary_variable_weight (recursive_specialization_eq_block_position _ b).symm)
  have h_loc_20633 : ∀ b, recursive_specialization (ind_103 D) (Subtype.val ∘ cube_term hD hc hR t') b = D.block_position_set (fun j => t' j) b :=
    recursive_specialization_eq_block_position _
  simp only [h_loc_20633] at hadm
  have hle : ψ'.val T y ≤ e₀ - η + κ * tensor_functional_bound_1 D fun j => t' j := by
    refine le_of_tendsto_of_tendsto' (hψ' T y)
      ((((continuous_tensor_functional.tendsto _).comp ht).const_mul κ).const_add _) fun n => ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sum_nonneg fun b (_ : b ∈ univ) => hnn n b)
    simp only [Function.comp]
    linarith [hlt n]
  linarith [h t' ψ' hadm]

end Ari_102.FiniteConfigurations.FiniteProduct_1

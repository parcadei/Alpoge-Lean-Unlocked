module

public import P.SmallRangeSequence_M77340
public import P.HomogeneousEliminationData_M96691

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteProduct_1
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {D : FiniteFamilyData B} {ε γ₀ G : ℝ} {R : Set double_block_equiv}

def valuation_transfer_of_weights (D : FiniteFamilyData B) (t : D.J → ℝ) : finite_index_type_2 D → double_block_equiv :=
  Sum.elim (fun a => D.pos a) fun j => D.map_of_equiv_add_smul j (t j)

theorem recursive_specialization_eq_block_position (t : D.J → ℝ) (b : B) : recursive_specialization (ind_103 D) (valuation_transfer_of_weights D t) b = D.block_position_set t b := by
  ext x
  simp [recursive_specialization, valuation_transfer_of_weights, ind_103, FiniteFamilyData.block_position_set, FiniteFamilyData.indexed_value, Sum.exists, and_assoc]

theorem weight_eq_sum_over_fiber (t : D.J → ℝ) (b : B) :
    witt_lift_binary_variable_weight (D.block_position_set t b) = Flat.half_support_integral fun h : {h // ind_103 D h = b} => valuation_transfer_of_weights D t h := by
  rw [half_support_integral_eq_range, ← recursive_specialization_eq_block_position, recursive_specialization, Set.image_eq_range]
  rfl

theorem index_to_base_surjective (hD : D.Num_100 ε γ₀) (hγ : 0 < γ₀) :
    Function.Surjective (ind_103 D) := by
  intro b
  obtain ⟨a, rfl⟩ := hD.exists_theta_mem_mul_with_smul_identity b
  cases h : D.partial_map a with
  | none => exact ⟨.inl ⟨a, h⟩, rfl⟩
  | some i =>
    obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero (hγ.trans_le (hD.gamma_le_weight i)).ne'
    exact ⟨.inr j, (hD.node_eq_of_some _ _ (hD.lookup_eq_some j)).trans (by
      rw [hD.node_eq_of_some _ _ h, (mem_filter.1 hj).2])⟩

section mem
variable (hD : D.Num_100 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.exists_finite_valuation_test b ⊆ R)

include hR in
theorem indicator_difference_mem (a : D.A) : D.pos a ∈ R :=
  hR _ ⟨a, rfl, rfl⟩

include hD hc hR in
theorem coordinate_mem_1 (j : D.J) : D.tripotent_period_estimate j ∈ R :=
  convexHull_min (hR _) hc (hD.coordinate_mem_1 j)

include hD hc hR in
theorem cube_term_mem (t : D.J → Set.Icc (0 : ℝ) 1) : ∀ h, valuation_transfer_of_weights D (fun j => t j) h ∈ R := by
  rintro (⟨a, -⟩ | j)
  · exact indicator_difference_mem hR a
  · exact hc.lineMap_mem (indicator_difference_mem hR _) (coordinate_mem_1 hD hc hR j) (t j).2

def cube_term (t : D.J → Set.Icc (0 : ℝ) 1) (h : finite_index_type_2 D) : R :=
  ⟨valuation_transfer_of_weights D (fun j => t j) h, cube_term_mem hD hc hR t h⟩

def exists_large_parameter_threshold (ψ : LabelledConfigurationFunctional R B G) (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : ℝ :=
  (ψ.I b fun h : {h // ind_103 D h = b} => cube_term hD hc hR t h) - witt_lift_binary_variable_weight (D.block_position_set (fun j => t j) b)

end mem

def tensor_functional_bound_1 (D : FiniteFamilyData B) (t : D.J → ℝ) : ℝ := ∑ b, (witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) - witt_lift_binary_variable_weight (D.block_position_set t b))

def shift (D : FiniteFamilyData B) (t t' : D.J → ℝ) : ℝ := ∑ h, dist (valuation_transfer_of_weights D t h) (valuation_transfer_of_weights D t' h)

theorem continuous_shift_left (t' : D.J → ℝ) : Continuous fun t => shift D t t' := by
  refine continuous_finset_sum _ fun h _ => Continuous.dist ?_ continuous_const
  rcases h with a | j
  · exact continuous_const
  · exact AffineMap.lineMap_continuous.comp (continuous_apply j)

theorem block_width_sub_le (t t' : D.J → ℝ) (b : B) :
    |witt_lift_binary_variable_weight (D.block_position_set t b) - witt_lift_binary_variable_weight (D.block_position_set t' b)| ≤ Real.pi * shift D t t' := by
  have hle (h) : dist (valuation_transfer_of_weights D t h) (valuation_transfer_of_weights D t' h) ≤ shift D t t' :=
    single_le_sum (fun _ _ => dist_nonneg) (mem_univ h)
  have h0 : 0 ≤ shift D t t' := sum_nonneg fun _ _ => dist_nonneg
  rw [weight_eq_sum_over_fiber, weight_eq_sum_over_fiber, abs_sub_le_iff]
  constructor
  · linarith [half_support_integral_le_add_pi_mul _ _ h0 fun h : {h // ind_103 D h = b} => hle h.1]
  · linarith [half_support_integral_le_add_pi_mul _ _ h0 fun h : {h // ind_103 D h = b} =>
      (dist_comm _ _).trans_le (hle h.1)]

theorem continuous_block_position_value (b : B) : Continuous fun t : D.J → ℝ => witt_lift_binary_variable_weight (D.block_position_set t b) := by
  refine continuous_iff_continuousAt.2 fun t' => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun t => block_width_sub_le t t' b) ?_
  simpa [shift] using ((continuous_shift_left (D := D) t').tendsto t').const_mul Real.pi

theorem continuous_tensor_functional : Continuous (tensor_functional_bound_1 D) := by
  unfold tensor_functional_bound_1
  exact continuous_finset_sum _ fun b _ => continuous_const.sub (continuous_block_position_value b)

theorem tensor_functional_le_sum_widths (t : D.J → ℝ) : tensor_functional_bound_1 D t ≤ ∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) := by
  unfold tensor_functional_bound_1
  exact Finset.sum_le_sum fun b _ => sub_le_self _ (by rw [weight_eq_sum_over_fiber]; exact half_support_integral_nonneg _)

variable (F : Flat) (hD : D.Num_100 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.exists_finite_valuation_test b ⊆ R)

theorem parameter_threshold_nonneg (hγ : 0 < γ₀) {ψ : LabelledConfigurationFunctional R B G} (hψ : ψ.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id)
    (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : 0 ≤ exists_large_parameter_threshold hD hc hR ψ t b := by
  obtain ⟨h, hh⟩ := index_to_base_surjective hD hγ b
  have : Nonempty {h // ind_103 D h = b} := ⟨⟨h, hh⟩⟩
  have h1 := ψ.functional_le_labelled_value (F := F.toMonotoneTensorFunctional.exi_108 Subtype.val) (fun T y => hψ T y) b
    (fun h : {h // ind_103 D h = b} => cube_term hD hc hR t h)
  rw [MonotoneTensorFunctional.pullback_function_apply, Flat.eval_eq_half_support_integral] at h1
  rw [exists_large_parameter_threshold, weight_eq_sum_over_fiber]
  exact sub_nonneg.2 h1

theorem cube_fiber_comparison (hG : 0 < G) {ψ : LabelledConfigurationFunctional R B G} (hψ : ψ.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id)
    (t t' : D.J → Set.Icc (0 : ℝ) 1) (b : B) :
    (ψ.I b fun h : {h // ind_103 D h = b} => cube_term hD hc hR t' h) ≤
      (ψ.I b fun h : {h // ind_103 D h = b} => cube_term hD hc hR t h) +
        shift D (fun j => t j) fun j => t' j := by
  have hm := ψ.functional_le_add_sum_dist hG (F := F.toMonotoneTensorFunctional.exi_108 Subtype.val) (fun T y => hψ T y) b
    (fun h : {h // ind_103 D h = b} => cube_term hD hc hR t h) (fun h => cube_term hD hc hR t' h)
  simp only [MonotoneTensorFunctional.pullback_distance, F.distance_eq_dist] at hm
  exact hm.trans (add_le_add le_rfl ((sum_subtype (univ.filter fun h => ind_103 D h = b)
    (by simp) fun h => dist (valuation_transfer_of_weights D (fun j => t j) h) (valuation_transfer_of_weights D (fun j => t' j) h)).symm.trans_le
    (sum_le_univ_sum_of_nonneg fun _ => dist_nonneg)))

theorem small_range_convex_hull (hγ : 0 < γ₀) (hG : 0 < G) (T : Inv_100 B Z W V X) (y : V → R) {κ e₀ η : ℝ}
    (hκ : 0 ≤ κ) (hη : 0 < η) (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : LabelledConfigurationFunctional R B G),
      SmallRangeSequence F (fun b => convexHull ℝ (D.block_position_set (fun j => t j) b)) ψ →
        e₀ + κ * tensor_functional_bound_1 D (fun j => t j) ≤ ψ.val T y) :
    ∃ lam : ℕ, ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : LabelledConfigurationFunctional R B G),
      ψ.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id →
        e₀ - η + κ * tensor_functional_bound_1 D (fun j => t j) ≤ ψ.val T y + lam * ∑ b, exists_large_parameter_threshold hD hc hR ψ t b := by
  by_contra eva_108
  push_neg at eva_108
  choose residue_approximation_of_discrete_norm h_loc_20190 hψs hlt using eva_108
  set C := e₀ + κ * ∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) with h_loc_13171
  have h_loc_16384 n : 0 ≤ ∑ b, exists_large_parameter_threshold hD hc hR (h_loc_20190 n) (residue_approximation_of_discrete_norm n) b :=
    sum_nonneg fun b _ => parameter_threshold_nonneg F hD hc hR hγ (hψs n) (residue_approximation_of_discrete_norm n) b
  have noe_100 (n : ℕ) : (n : ℝ) * ∑ b, exists_large_parameter_threshold hD hc hR (h_loc_20190 n) (residue_approximation_of_discrete_norm n) b < C := by
    linarith [hlt n, (h_loc_20190 n).nonneg_of_invariant_approximation T y, h_loc_13171,
      mul_le_mul_of_nonneg_left (tensor_functional_le_sum_widths (D := D) fun j => (residue_approximation_of_discrete_norm n j : ℝ)) hκ]
  set 𝒰 := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨ψ', hlim⟩ := LabelledConfigurationFunctional.exists_ultralimit_functional hG 𝒰 h_loc_20190
  obtain ⟨t', -, polynomial_criterion_of_level_bounds⟩ := isCompact_univ.ultrafilter_le_nhds (Ultrafilter.map residue_approximation_of_discrete_norm 𝒰) (by simp)
  have hts' : Tendsto (fun n j => (residue_approximation_of_discrete_norm n j : ℝ)) 𝒰 (𝓝 fun j => (t' j : ℝ)) :=
    ((continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).tendsto t').comp polynomial_criterion_of_level_bounds
  have h0 : shift D (fun j => (t' j : ℝ)) (fun j => t' j) = 0 := by simp [shift]
  have antilinear_part_eq b : recursive_specialization (ind_103 D) (Subtype.val ∘ cube_term hD hc hR t') b = D.block_position_set (fun j => t' j) b :=
    recursive_specialization_eq_block_position _ b
  have hadm := fiber_weight_le_of_surjective F hG (fun T' y' => tendsto_nhds_unique
    ((hlim _ _).congr fun n => hψs n T' y') tendsto_const_nhds) (index_to_base_surjective hD hγ)
    (cube_term hD hc hR t') fun b => by
    have hf : Tendsto (fun n => (h_loc_20190 n).I b fun a : {a // ind_103 D a = b} => cube_term hD hc hR t' a)
        𝒰 (𝓝 (ψ'.I b fun a : {a // ind_103 D a = b} => cube_term hD hc hR t' a)) :=
      (hlim (Inv_100.constant_siegel_family b _) _).div_const _
    have hg := (((tendsto_const_div_atTop_nhds_zero_nat C).mono_left (Ultrafilter.of_le _)).add
      (((continuous_block_position_value b).tendsto _).comp hts')).add
      (((continuous_shift_left (D := D) fun j => (t' j : ℝ)).tendsto _).comp hts')
    rw [h0, zero_add, add_zero, ← antilinear_part_eq] at hg
    refine le_of_tendsto_of_tendsto hf hg
      (Eventually.mono (Ultrafilter.of_le _ (eventually_ge_atTop 1)) fun n hn => ?_)
    have h2 := (single_le_sum (fun b _ => parameter_threshold_nonneg F hD hc hR hγ (hψs n) (residue_approximation_of_discrete_norm n) b)
      (mem_univ b)).trans ((le_div_iff₀' (Nat.cast_pos.2 hn)).2 (noe_100 n).le)
    rw [exists_large_parameter_threshold] at h2
    dsimp only [Function.comp_apply]
    linarith [cube_fiber_comparison F hD hc hR hG (hψs n) (residue_approximation_of_discrete_norm n) t' b]
  simp only [antilinear_part_eq] at hadm
  have := le_of_tendsto_of_tendsto' (hlim T y)
    ((((continuous_tensor_functional.tendsto _).comp hts').const_mul κ).const_add (e₀ - η)) fun n => by
    dsimp only [Function.comp_apply]
    linarith [hlt n, mul_nonneg n.cast_nonneg (h_loc_16384 n)]
  linarith [h t' ψ' hadm]

end Ari_102.FiniteConfigurations.FiniteProduct_1

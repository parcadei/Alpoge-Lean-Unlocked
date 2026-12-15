module

public import P.ClosedFlatFamily_M82827
public import P.HolomorphicBoundOfPolynomialMul_M19270
public import P.ExistsHermitianQuadraticPotential_M37047
public import P.ValueDirectSumGeLogCard_M00624
import P.IntegralMulSumSubPowEqZero_M39428

@[expose] public section

open Finset Filter Topology

namespace Ari_102

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem MonotoneTensorFunctional.exists_tensor_preserving_bounds {P : Type} (G : MonotoneTensorFunctional P) (ι : double_block_equiv → P) (H : Set double_block_equiv) (hH : Convex ℝ H) (c : double_block_equiv) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.finsupp_integer_weight_compatibility ∧ (∀ O, G.dist_le_of_observable_family_close O → F.dist_le_of_observable_family_close O) ∧
      ∀ x : IsCompatibleSplitIndex double_block_equiv, (∀ v, c + x.y v ∈ H) → F.val x ≤ G.val { x with y := fun v => ι (c + x.y v) } :=
  FiniteContinuity.limit_value_le_integral G hH hc hι

private theorem convex_bounded_above_le {f : double_block_equiv → ℝ} (hf : ConvexOn ℝ Set.univ f) {B : ℝ} (hB : ∀ p, f p ≤ B)
    (a b : double_block_equiv) : f a ≤ f b := by
  have hlim : Tendsto (fun r : ℝ => (1 - r) * f b + r * B) (𝓝[>] 0) (𝓝 (f b)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  have h := hf.2 (Set.mem_univ b) (Set.mem_univ (b + r⁻¹ • (a - b))) (sub_nonneg.2 hr.2) hr.1.le (sub_add_cancel ..)
  rw [smul_add, smul_inv_smul₀ hr.1.ne', show (1 - r) • b + (r • b + (a - b)) = a by module] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hB _) hr.1.le))

namespace Flat
variable (F : Flat)

@[ext] theorem ext {F G : Flat} (h : F.val = G.val) : F = G := by
  cases F; cases G; congr; exact MonotoneTensorFunctional.ext h

theorem convex_on_evaluation (T : (∀ v, X v) → ℚ) : ConvexOn ℝ Set.univ fun y : V → double_block_equiv => F.val (is_term_eval_section T y) := by
  refine ⟨convex_univ, fun y _ y' _ a r ha hr ball_subset_of_local_bounds => ?_⟩
  obtain rfl : a = 1 - r := eq_sub_of_add_eq ball_subset_of_local_bounds
  refine F.hol_100 T y y' _ ⟨hr, sub_nonneg.1 ha⟩ fun v => ?_
  rw [F.distance_eq_dist, F.distance_eq_dist, F.distance_eq_dist, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show y v - ((1 - r) • y v + r • y' v) = r • (y v - y' v) by module,
    show (1 - r) • y v + r • y' v - y' v = (1 - r) • (y v - y' v) by module, norm_smul, norm_smul,
    Real.norm_of_nonneg hr, Real.norm_of_nonneg ha]
  exact ⟨rfl, rfl⟩

theorem base_estimate_of_norm_transform (x : IsCompatibleSplitIndex double_block_equiv) (c : double_block_equiv) : F.val { x with y := fun v => x.y v + c } = F.val x := by
  have hconv : ConvexOn ℝ Set.univ fun c : double_block_equiv => F.val (is_term_eval_section x.T fun v => x.y v + c) :=
    ⟨convex_univ, fun p _ q _ a r ha hr ball_subset_of_local_bounds => by
      have h := (F.convex_on_evaluation x.T).2 (Set.mem_univ fun v => x.y v + p) (Set.mem_univ fun v => x.y v + q) ha hr ball_subset_of_local_bounds
      have hy : (a • fun v => x.y v + p) + (r • fun v => x.y v + q) = fun v => x.y v + (a • p + r • q) := by
        obtain rfl : a = 1 - r := eq_sub_of_add_eq ball_subset_of_local_bounds
        funext v
        simp only [Pi.add_apply, Pi.smul_apply]
        module
      rwa [hy] at h⟩
  have hbdd : ∀ c : double_block_equiv, F.val (is_term_eval_section x.T fun v => x.y v + c) ≤ (∑ v, ‖x.y v‖) * x.compatible_split_index_weight := fun c =>
    F.value_le_radius_mul_bound (x := is_term_eval_section x.T fun v => x.y v + c) x.polynomial_weight_bounded c (sum_nonneg fun _ _ => norm_nonneg _) fun v => by
      rw [F.distance_eq_dist, dist_comm, dist_add_self_left]
      exact single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)
  simpa using le_antisymm (convex_bounded_above_le hconv hbdd c 0) (convex_bounded_above_le hconv hbdd 0 c)

theorem continuous_coordinate_eval (x : IsCompatibleSplitIndex double_block_equiv) : Continuous fun G : Flat => G.val x :=
  (continuous_apply x).comp continuous_induced_dom

theorem flat_compact_space : CompactSpace Flat := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨F, hF, -⟩ := MonotoneTensorFunctional.exists_pointwise_approximation 𝒰 (fun G : Flat => G.toMonotoneTensorFunctional) fun p q =>
    ⟨dist p q, .of_forall fun G => (G.distance_eq_dist p q).le⟩
  have h_loc_12989 : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (MonotoneTensorFunctional.tendsto_distance_of_pointwise hF p q) (tendsto_const_nhds.congr fun G => (G.distance_eq_dist p q).symm)
  refine ⟨⟨F, h_loc_12989⟩, Set.mem_univ _, ?_⟩
  rw [nhds_induced, ← tendsto_iff_comap, tendsto_pi_nhds]
  exact hF

instance : CompactSpace Flat := flat_compact_space

theorem exists_dominated_flat (f : double_block_equiv → double_block_equiv) {c : ℝ} (hc : 0 < c) (hf : ∀ p q, dist (f p) (f q) = c * dist p q) :
    ∃ G : Flat, (∀ x : IsCompatibleSplitIndex double_block_equiv, c * G.val x = (F.exi_108 f).val x) ∧ ∀ O, F.dist_le_of_observable_family_close O → G.dist_le_of_observable_family_close O :=
  ⟨⟨(F.exi_108 f).eval_weighted_homogeneous_scale c⁻¹ (inv_nonneg.2 hc.le), fun p q => by
      rw [MonotoneTensorFunctional.scaled_distance_eq, MonotoneTensorFunctional.pullback_distance, F.distance_eq_dist, hf, inv_mul_cancel_left₀ hc.ne']⟩,
    fun _ => mul_inv_cancel_left₀ hc.ne' _, fun _ hO => MonotoneTensorFunctional.dist_le_of_observable_family_close.eval_weighted_homogeneous_scale (MonotoneTensorFunctional.dist_le_of_observable_family_close.exi_108 hO f) _ (inv_nonneg.2 hc.le)⟩

theorem local_sections_eq_near_of_eq : ∃ G : Flat, G.finsupp_integer_weight_compatibility ∧ G.rooted_direction_relation F.toMonotoneTensorFunctional ∧ ∀ O, F.dist_le_of_observable_family_close O → G.dist_le_of_observable_family_close O := by
  obtain ⟨G, h1, h2, h3⟩ := F.toMonotoneTensorFunctional.exists_tensor_preserving_bounds id Set.univ convex_univ 0 univ_mem fun p _ q _ => F.distance_eq_dist p q
  exact ⟨G, h1, fun x => by simpa using h3 x fun _ => trivial, h2⟩

end Flat

theorem is_closed_analytic_bounds (O : GrowthScale) : IsClosed {F : Flat | F.dist_le_of_observable_family_close O} := by
  refine isClosed_of_closure_subset fun F hF V X Y _ _ _ _ S T y hS hT hS0 adj_101 H => ?_
  have hsub : {G : Flat | G.dist_le_of_observable_family_close O} ⊆ {G | G.val (is_term_eval_section S y) ≤ G.val (is_term_eval_section T y)} := fun G hG => hG S T y hS hT hS0 adj_101 H
  exact closure_minimal hsub (isClosed_le (Flat.continuous_coordinate_eval _) (Flat.continuous_coordinate_eval _)) hF

theorem is_closed_integer_weight : IsClosed {F : Flat | F.finsupp_integer_weight_compatibility} := by
  refine isClosed_of_closure_subset fun F hF x t ht => ?_
  have hsub : {G : Flat | G.finsupp_integer_weight_compatibility} ⊆ {G | G.val { x with y := fun v => t • x.y v } = t * G.val x} :=
    fun G hG => hG x t ht
  exact closure_minimal hsub (isClosed_eq (Flat.continuous_coordinate_eval _) ((Flat.continuous_coordinate_eval x).const_mul t)) hF

private theorem is_closed_filtered_lifts (F : Flat) : IsClosed {G : Flat | G.rooted_direction_relation F.toMonotoneTensorFunctional} := by
  simp only [MonotoneTensorFunctional.rooted_direction_relation, Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le (Flat.continuous_coordinate_eval x) continuous_const

theorem exists_minimal_flat {K : Set Flat} (hK : IsClosed K) (h : K.Nonempty) :
    ∃ F ∈ K, ∀ G ∈ K, G.rooted_direction_relation F.toMonotoneTensorFunctional → G = F := by
  let _ : Preorder Flat := Preorder.lift fun F => OrderDual.toDual F.val
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀ K (fun c hc hchain G₀ hG₀ => by
    have : Nonempty c := ⟨⟨G₀, hG₀⟩⟩
    have nonvanishing_on_closed_ball_of_frequently : ∀ G : c, IsClosed (K ∩ {G' : Flat | G'.rooted_direction_relation G.1.toMonotoneTensorFunctional}) := fun G => hK.inter (is_closed_filtered_lifts _)
    obtain ⟨B, hB⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun G : c => K ∩ {G' : Flat | G'.rooted_direction_relation G.1.toMonotoneTensorFunctional})
      (fun G G' : c => by
        obtain ⟨G'', hG'', h₁, h₂⟩ := hchain.directedOn G G.2 G' G'.2
        exact ⟨⟨G'', hG''⟩, fun _ h => ⟨h.1, fun x => (h.2 x).trans (h₁ x)⟩,
          fun _ h => ⟨h.1, fun x => (h.2 x).trans (h₂ x)⟩⟩)
      (fun G => ⟨G.1, hc G.2, fun _ => le_rfl⟩) (fun G => (nonvanishing_on_closed_ball_of_frequently G).isCompact) nonvanishing_on_closed_ball_of_frequently
    rw [Set.mem_iInter] at hB
    exact ⟨B, (hB ⟨G₀, hG₀⟩).1, fun G hG => (hB ⟨G, hG⟩).2⟩) F₀ hF₀
  exact ⟨F, hF.1, fun G hG h_loc_23403 => Flat.ext (funext fun x => le_antisymm (h_loc_23403 x) (hF.2 hG h_loc_23403 x))⟩

private theorem filtered_lift_of_unit_ball_le {F G : Flat} (hF : F.finsupp_integer_weight_compatibility) (hG : G.finsupp_integer_weight_compatibility)
    (h : ∀ l : IsCompatibleSplitIndex double_block_equiv, (∀ v, ‖l.y v‖ ≤ 1) → G.val l ≤ F.val l) : G.rooted_direction_relation F.toMonotoneTensorFunctional := fun x => by
  have hR : 0 < 1 + ∑ v, ‖x.y v‖ := by positivity
  have := h { x with y := fun v => (1 + ∑ v, ‖x.y v‖)⁻¹ • x.y v } fun v => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_le_one₀ hR]
    exact (single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)).trans
      (le_add_of_nonneg_left zero_le_one)
  rw [hF x _ (inv_nonneg.2 hR.le), hG x _ (inv_nonneg.2 hR.le)] at this
  exact le_of_mul_le_mul_left this (inv_pos.2 hR)

theorem ClosedFlatFamily.exists_finite_flat_control (C : ClosedFlatFamily) (x : IsCompatibleSplitIndex double_block_equiv) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : List (IsCompatibleSplitIndex double_block_equiv)) (δ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < δ ∧
      ∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l + δ) → C.F.val x - ε ≤ G.val x := by
  let I := {i : List (IsCompatibleSplitIndex double_block_equiv) × ℝ // (∀ l ∈ i.1, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < i.2}
  let t : I → Set Flat := fun i => {G | ∀ l ∈ i.1.1, G.val l ≤ C.F.val l + i.1.2}
  have : Nonempty I := ⟨⟨([], 1), by simp, one_pos⟩⟩
  have nonvanishing_on_closed_ball_of_frequently : ∀ i, IsClosed (t i) := fun i => by
    simp only [t, Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.continuous_coordinate_eval l) continuous_const
  have hdir : Directed (· ⊇ ·) t := fun i j =>
    ⟨⟨(i.1.1 ++ j.1.1, min i.1.2 j.1.2), List.forall_mem_append.2 ⟨i.2.1, j.2.1⟩, lt_min i.2.2 j.2.2⟩,
      fun _ hG l hl => (hG l (List.mem_append_left _ hl)).trans (add_le_add le_rfl (min_le_left ..)),
      fun _ hG l hl => (hG l (List.mem_append_right _ hl)).trans (add_le_add le_rfl (min_le_right ..))⟩
  have h_loc_9509 : IsClosed (C.K ∩ {G | G.val x ≤ C.F.val x - ε}) :=
    C.closed.inter (isClosed_le (Flat.continuous_coordinate_eval x) continuous_const)
  obtain ⟨i, hi⟩ := h_loc_9509.isCompact.elim_directed_family_closed t nonvanishing_on_closed_ball_of_frequently (Set.disjoint_left.2 fun G hG h_loc_2815 => by
    obtain rfl := C.minimal G hG.1 (filtered_lift_of_unit_ball_le (C.exists_homogeneous_substitution _ C.mem) (C.exists_homogeneous_substitution G hG.1) fun l hl =>
      le_of_forall_pos_le_add fun δ hδ =>
        Set.mem_iInter.1 h_loc_2815 ⟨([l], δ), List.forall_mem_singleton.2 hl, hδ⟩ l (List.mem_singleton_self l))
    exact (sub_lt_self _ hε).not_ge hG.2) hdir
  exact ⟨i.1.1, i.1.2, i.2.1, i.2.2, fun G hG h => le_of_not_ge fun hx => Set.disjoint_left.1 hi ⟨hG, hx⟩ h⟩

end Ari_102

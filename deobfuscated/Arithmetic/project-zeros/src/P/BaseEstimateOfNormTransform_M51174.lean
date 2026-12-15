module

public import P.ClosedFlatFamily_M82827
public import P.HolomorphicBoundOfPolynomialMul_M19270
public import P.ExistsHermitianQuadraticPotential_M37047
public import P.ValueDirectSumGeLogCard_M00624
import P.IntegralMulSumSubPowEqZero_M39428

@[expose] public section

open Finset Filter Topology

namespace Ari_102

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem MonotoneTensorFunctional.exists_tensor_preserving_bounds {P : Type} (G : MonotoneTensorFunctional P) (ι : double_block_equiv → P) (H : Set double_block_equiv) (hH : Convex ℝ H) (c : double_block_equiv)
    (hc : H ∈ 𝓝 c)     (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.finsupp_integer_weight_compatibility ∧ (∀ O, G.dist_le_of_observable_family_close O → F.dist_le_of_observable_family_close O) ∧
      ∀ x : IsCompatibleSplitIndex double_block_equiv, (∀ v, c + x.y v ∈ H) →
        F.val x ≤ G.val { x with y := fun v => ι (c + x.y v) } := by
  exact FiniteContinuity.limit_value_le_integral G hH hc hι

private theorem convex_bounded_above_le {f : double_block_equiv → ℝ} (hf : ConvexOn ℝ Set.univ f) {B : ℝ}
    (hB : ∀ p, f p ≤ B)     (a b : double_block_equiv) : f a ≤ f b := by
  have key : ∀ r : ℝ, 0 < r → r ≤ 1 → f a ≤ (1 - r) * f b + r * B := by
    intro r hr hr1
    have exists_ad_nilpotent_eigenvector_of_row_pairings : (1 - r) • b + r • (b + r⁻¹ • (a - b)) = a := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_smul, one_smul]; abel
    have := hf.2 (Set.mem_univ b) (Set.mem_univ (b + r⁻¹ • (a - b)))
      (show (0 : ℝ) ≤ 1 - r by linarith) hr.le       (sub_add_cancel 1 r)
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings, smul_eq_mul, smul_eq_mul] at this
    exact this.trans (by gcongr; exact hB _)
  have ht : Tendsto (fun r : ℝ => (1 - r) * f b + r * B) (𝓝[>] 0) (𝓝 (f b)) := by
    have : Continuous fun r : ℝ => (1 - r) * f b + r * B := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht <| by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr using key r hr.1 hr.2

namespace Flat
variable (F : Flat)

@[ext] theorem ext {F G : Flat} (h : F.val = G.val) : F = G := by
  rcases F with ⟨⟨⟩⟩; rcases G with ⟨⟨⟩⟩; cases h; rfl

theorem convex_on_evaluation (T : (∀ v, X v) → ℚ) : ConvexOn ℝ Set.univ fun y : V → double_block_equiv => F.val (is_term_eval_section T y) := by
  refine ⟨convex_univ, fun y _ y' _ a b ha hb hab => ?_⟩
  obtain rfl : a = 1 - b := by linarith
  have h := F.toMonotoneTensorFunctional.hol_100 T y y' ((1 - b) • y + b • y') ⟨hb, by linarith⟩ fun v => by
    simp only [F.distance_eq_dist, dist_eq_norm, Pi.add_apply, Pi.smul_apply]
    constructor
    · rw [show y v - ((1 - b) • y v + b • y' v) = b • (y v - y' v) by module, norm_smul,
        Real.norm_of_nonneg hb]
    · rw [show (1 - b) • y v + b • y' v - y' v = (1 - b) • (y v - y' v) by module, norm_smul,
        Real.norm_of_nonneg (by linarith)]
  simpa only [smul_eq_mul] using h

theorem base_estimate_of_norm_transform (x : IsCompatibleSplitIndex double_block_equiv) (c : double_block_equiv) :
    F.val { x with y := fun v => x.y v + c } = F.val x := by
  let φ : double_block_equiv → ℝ := fun c => F.val { x with y := fun v => x.y v + c }
  have hφ : ConvexOn ℝ Set.univ φ :=
    ((F.convex_on_evaluation x.T).translate_right x.y).comp_linearMap (LinearMap.pi fun _ => LinearMap.id)
  have hB : ∀ c, φ c ≤ (∑ v, ‖x.y v‖) * x.compatible_split_index_weight := fun c =>
    F.value_le_radius_mul_bound (x := { x with y := fun v => x.y v + c }) x.polynomial_weight_bounded c (by positivity) fun v => by
      rw [F.distance_eq_dist, dist_comm, dist_eq_norm, add_sub_cancel_right]
      exact single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)
  have h0 : φ 0 = F.val x := by simp only [φ, add_zero]
  exact ((convex_bounded_above_le hφ hB c 0).antisymm (convex_bounded_above_le hφ hB 0 c)).trans h0

theorem continuous_coordinate_eval (x : IsCompatibleSplitIndex double_block_equiv) : Continuous fun G : Flat => G.val x := by
  exact (continuous_apply x).comp continuous_induced_dom

theorem flat_compact_space : CompactSpace Flat := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨F, hlim, -⟩ := MonotoneTensorFunctional.exists_pointwise_approximation 𝒰 (fun G : Flat => G.toMonotoneTensorFunctional) fun p q =>
    ⟨dist p q, .of_forall fun G => (G.distance_eq_dist p q).le⟩
  have h_loc_12989 : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (MonotoneTensorFunctional.tendsto_distance_of_pointwise hlim p q)
      (tendsto_const_nhds.congr fun G => (G.distance_eq_dist p q).symm)
  refine ⟨⟨F, h_loc_12989⟩, Set.mem_univ _, ?_⟩
  have hi : Topology.IsInducing fun F : Flat => F.val := ⟨rfl⟩
  exact Filter.tendsto_id'.1 (hi.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 hlim))

instance : CompactSpace Flat := flat_compact_space

theorem exists_dominated_flat (f : double_block_equiv → double_block_equiv) {c : ℝ} (hc : 0 < c)
    (hf : ∀ p q, dist (f p) (f q) = c * dist p q) :
    ∃ G : Flat, (∀ x : IsCompatibleSplitIndex double_block_equiv, c * G.val x = (F.exi_108 f).val x) ∧ ∀ O, F.dist_le_of_observable_family_close O → G.dist_le_of_observable_family_close O := by
  refine ⟨⟨(F.exi_108 f).eval_weighted_homogeneous_scale c⁻¹ (inv_nonneg.2 hc.le), fun p q => ?_⟩, fun x => ?_,
    fun O h => MonotoneTensorFunctional.dist_le_of_observable_family_close.eval_weighted_homogeneous_scale (h.exi_108 f) c⁻¹ (inv_nonneg.2 hc.le)⟩
  · rw [MonotoneTensorFunctional.scaled_distance_eq, MonotoneTensorFunctional.pullback_distance, F.distance_eq_dist, hf, inv_mul_cancel_left₀ hc.ne']
  · exact mul_inv_cancel_left₀ hc.ne' _

theorem local_sections_eq_near_of_eq : ∃ G : Flat, G.finsupp_integer_weight_compatibility ∧ G.rooted_direction_relation F.toMonotoneTensorFunctional ∧ ∀ O, F.dist_le_of_observable_family_close O → G.dist_le_of_observable_family_close O := by
  obtain ⟨G, hG, orbit_height, hle⟩ := MonotoneTensorFunctional.exists_tensor_preserving_bounds F.toMonotoneTensorFunctional id Set.univ convex_univ 0 Filter.univ_mem
    fun p _ q _ => F.distance_eq_dist p q
  exact ⟨G, hG, fun x => by simpa using hle x fun _ => Set.mem_univ _, orbit_height⟩

end Flat

theorem is_closed_analytic_bounds (O : GrowthScale) : IsClosed {F : Flat | F.dist_le_of_observable_family_close O} := by
  refine closure_subset_iff_isClosed.1 fun F hF => ?_
  simp only [Set.mem_setOf_eq]
  intro V X Y _ _ _ _ S T y hS hT hS0 adj_101 h
  exact closure_minimal (t := {G : Flat | G.val (is_term_eval_section S y) ≤ G.val (is_term_eval_section T y)})
    (fun G (hG : G.dist_le_of_observable_family_close O) => hG S T y hS hT hS0 adj_101 h)
    (isClosed_le (Flat.continuous_coordinate_eval _) (Flat.continuous_coordinate_eval _)) hF

theorem is_closed_integer_weight : IsClosed {F : Flat | F.finsupp_integer_weight_compatibility} := by
  simp only [Flat.finsupp_integer_weight_compatibility, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_eq (Flat.continuous_coordinate_eval _) (continuous_const.mul (Flat.continuous_coordinate_eval x))

private theorem is_closed_filtered_lifts (F : Flat) : IsClosed {G : Flat | G.rooted_direction_relation F.toMonotoneTensorFunctional} := by
  simp only [MonotoneTensorFunctional.rooted_direction_relation, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_le (Flat.continuous_coordinate_eval x) continuous_const

theorem exists_minimal_flat {K : Set Flat} (hK : IsClosed K) (h : K.Nonempty) :
    ∃ F ∈ K, ∀ G ∈ K, G.rooted_direction_relation F.toMonotoneTensorFunctional → G = F := by
  letI : Preorder Flat := Preorder.lift fun F : Flat => OrderDual.toDual F.val
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀ K (fun c h_le_8713 hc y hy => by
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨F, hF⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      ((directedOn_iff_directed.1 hc.directedOn).mono_comp _
        (g := fun z : Flat => K ∩ {G : Flat | G.rooted_direction_relation z.toMonotoneTensorFunctional})
        fun a b hab G hG => ⟨hG.1, fun x => (hG.2 x).trans (hab x)⟩)
      (fun z => ⟨z.1, h_le_8713 z.2, fun _ => le_rfl⟩) (fun z => (hK.inter (is_closed_filtered_lifts _)).isCompact)
      fun z => hK.inter (is_closed_filtered_lifts _)
    rw [Set.mem_iInter] at hF
    exact ⟨F, (hF ⟨y, hy⟩).1, fun z hz => (hF ⟨z, hz⟩).2⟩) h.some h.some_mem
  exact ⟨F, hF.prop, fun G hG h_loc_23403 => Flat.ext (funext fun x => (h_loc_23403 x).antisymm (hF.2 hG h_loc_23403 x))⟩

private theorem filtered_lift_of_unit_ball_le {F G : Flat} (hF : F.finsupp_integer_weight_compatibility) (hG : G.finsupp_integer_weight_compatibility)
    (h : ∀ l : IsCompatibleSplitIndex double_block_equiv, (∀ v, ‖l.y v‖ ≤ 1) → G.val l ≤ F.val l) : G.rooted_direction_relation F.toMonotoneTensorFunctional := by
  intro x
  have hs : 0 < 1 + ∑ u, ‖x.y u‖ := by positivity
  have := h { x with y := fun v => (1 + ∑ u, ‖x.y u‖)⁻¹ • x.y v } fun v => by
    show ‖(1 + ∑ u, ‖x.y u‖)⁻¹ • x.y v‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_le_iff₀ hs, mul_one]
    linarith [single_le_sum (f := fun u => ‖x.y u‖) (fun _ _ => norm_nonneg _) (mem_univ v)]
  rw [hF _ _ (inv_nonneg.2 hs.le), hG _ _ (inv_nonneg.2 hs.le)] at this
  exact le_of_mul_le_mul_left this (inv_pos.2 hs)

theorem ClosedFlatFamily.exists_finite_flat_control (C : ClosedFlatFamily) (x : IsCompatibleSplitIndex double_block_equiv) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : List (IsCompatibleSplitIndex double_block_equiv)) (δ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < δ ∧
      ∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l + δ) → C.F.val x - ε ≤ G.val x := by
  have int_109 : IsClosed (C.K ∩ {G : Flat | G.val x ≤ C.F.val x - ε}) :=
    C.closed.inter (isClosed_le (Flat.continuous_coordinate_eval x) continuous_const)
  let I := {p : List (IsCompatibleSplitIndex double_block_equiv) × ℝ // (∀ l ∈ p.1, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < p.2}
  let t : I → Set Flat := fun i => {G : Flat | ∀ l ∈ i.1.1, G.val l ≤ C.F.val l + i.1.2}
  have : Nonempty I := ⟨⟨([], 1), by simp, one_pos⟩⟩
  obtain ⟨i, hi⟩ := int_109.isCompact.elim_directed_family_closed t (fun i => by
      simp only [t, Set.setOf_forall]
      exact isClosed_iInter fun l => isClosed_iInter fun _ =>
        isClosed_le (Flat.continuous_coordinate_eval l) continuous_const)
    (Set.disjoint_left.2 fun G ⟨hG, h_ne_zero_1114⟩ szp_100 => by
      have h_loc_21421 : G.val x ≤ C.F.val x - ε := h_ne_zero_1114
      rw [Set.mem_iInter] at szp_100
      rw [C.minimal G hG (filtered_lift_of_unit_ball_le (C.exists_homogeneous_substitution _ C.mem) (C.exists_homogeneous_substitution _ hG) fun l hl =>
        le_of_forall_pos_le_add fun δ hδ =>
          szp_100 ⟨([l], δ), by simpa using hl, hδ⟩ l (List.mem_singleton_self l))] at h_loc_21421
      linarith)
    fun i j => ⟨⟨(i.1.1 ++ j.1.1, min i.1.2 j.1.2),
      fun l hl => (List.mem_append.1 hl).elim (i.2.1 l) (j.2.1 l), lt_min i.2.2 j.2.2⟩,
      fun G hG l hl => (hG l (List.mem_append_left _ hl)).trans (by simp),
      fun G hG l hl => (hG l (List.mem_append_right _ hl)).trans (by simp)⟩
  exact ⟨i.1.1, i.1.2, i.2.1, i.2.2, fun G hG h => not_lt.1 fun hlt =>
    Set.disjoint_left.1 hi ⟨hG, hlt.le⟩ h⟩

end Ari_102

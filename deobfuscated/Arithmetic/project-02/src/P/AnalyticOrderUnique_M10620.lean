import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
open w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds

variable {k d L : ℕ} {u₀ : GaloisEquivariantPlaneData k d} {a : ℕ → ℝ} {β : ℕ → ℂ}

private lemma interval_index_eq (ha : StrictMono a) {x : ℝ} {s t : ℕ} (hs : x ∈ Ioo (a s) (a (s + 1)))
    (ht : x ∈ Icc (a t) (a (t + 1))) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · have : a (s + 1) ≤ a t := ha.monotone h
    linarith [hs.2, ht.1]
  · exact h
  · have : a (t + 1) ≤ a s := ha.monotone h
    linarith [hs.1, ht.2]

private lemma index_lt_and_pairing_eq (h : ValuedChartConditions u₀ L a β) {x y : ℝ} {t : ℕ} (hx : x ∈ Icc (a t) (a (t + 1)))
    (hreg : ¬EquivariantDomainMap u₀ x y) : t < L ∧ (⟨x, y⟩ : ℂ) = β t := by
  obtain ⟨s, hs, he⟩ := h.2.2 ⟨x, y⟩ (Or.inl hreg)
  have twisted_real_part_cosine_bound := h.2.1 s hs
  rw [← he] at twisted_real_part_cosine_bound
  obtain rfl := interval_index_eq h.1 twisted_real_part_cosine_bound hx
  exact ⟨hs, he⟩

private lemma leading_coordinate_away_from_endpoints (hP : IndexedResidueComparison) (hk : 0 < k) (h : ValuedChartConditions u₀ L a β) {T : ℂ}
    (hT : ∀ t < L, T ≠ β t) : u₀.leading_coordinate_condition_1 T := by
  obtain ⟨-, -, hu⟩ := hP k d hk
  obtain ⟨-, -, -, h_loc_19016, -⟩ := hu u₀
  have hsep : (u₀.F T).Separable := by
    by_contra hs
    obtain ⟨t, ht, rfl⟩ := h.2.2 T (Or.inl hs)
    exact hT t ht rfl
  have scaled_root_bound : ¬(monic_of_monic_specializations u₀.2).IsRoot T := by
    intro hr
    obtain ⟨t, ht, rfl⟩ := h.2.2 T (Or.inr hr)
    exact hT t ht rfl
  exact ⟨k, h_loc_19016 T hsep, by rw [rootMultiplicity_eq_zero scaled_root_bound, zero_add]⟩

private lemma endpoint_quotient_order (hO : same_cycle_connected_component) (hk : 0 < k) (S : Frame k d) (h : ValuedChartConditions u₀ L a β) {t : ℕ}
    (ht : t < L) : SmallRangeSequence u₀ (a t) (a (t + 1)) ((β t).im + 1) ∧
      u₀.analytic_order_condition_2 (β t) (Nat.card (Quot fun v w => S.M u₀ (a t) (a (t + 1)) ((β t).im + 1) v = w)) := by
  have twisted_real_part_cosine_bound := h.2.1 t ht
  have hab : a t ≤ a (t + 1) := (h.1 (Nat.lt_succ_self t)).le
  have wed_100 : ∀ y, EquivariantDomainMap u₀ (a t) y ∧ EquivariantDomainMap u₀ (a (t + 1)) y := by
    intro y
    constructor
    · by_contra hr
      have he : a t = (β t).re := by simpa using congrArg Complex.re (index_lt_and_pairing_eq h ⟨le_rfl, hab⟩ hr).2
      linarith [twisted_real_part_cosine_bound.1]
    · by_contra hr
      have he : a (t + 1) = (β t).re := by
        simpa using congrArg Complex.re (index_lt_and_pairing_eq h ⟨hab, le_rfl⟩ hr).2
      linarith [twisted_real_part_cosine_bound.2]
  have hadm : ∀ c, c ≠ (β t).im → SmallRangeSequence u₀ (a t) (a (t + 1)) c := by
    intro c hc
    refine ⟨hab, wed_100, fun x hx => ?_⟩
    by_contra hr
    exact hc (by simpa using congrArg Complex.im (index_lt_and_pairing_eq h hx hr).2)
  obtain ⟨c, hei_109, hc⟩ := ((S.low u₀).and (eventually_lt_atBot (β t).im)).exists
  have bounded_field_representation_one := hO k d S u₀ (a t) (a (t + 1)) c ((β t).im + 1) (β t) hk twisted_real_part_cosine_bound ⟨hc, by linarith⟩ (by
    intro x hx y hxy
    by_contra hr
    have he := (index_lt_and_pairing_eq h hx hr).2
    have h1 : x = (β t).re := by simpa using congrArg Complex.re he
    have h2 : y = (β t).im := by simpa using congrArg Complex.im he
    rcases hxy with hxy | ⟨-, hy⟩
    · exact hxy h1
    · exact hy h2)
  rw [hei_109 _ _ (hadm c hc.ne), inv_one, mul_one] at bounded_field_representation_one
  exact ⟨hadm _ (by linarith), bounded_field_representation_one.1⟩

private lemma monic_eq_prod_linear_factors {n : ℕ} {p : ℂ[X]} (hm : p.Monic) (hn : p.natDegree = n) :
    ∃ y : Fin n → ℂ, p = ∏ i, (X - C (y i)) := by
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = p.roots := ⟨_, Multiset.coe_toList _⟩
  have hlen : l.length = n := by
    rw [← Multiset.coe_card, hl, IsAlgClosed.card_roots_eq_natDegree, hn]
  subst hlen
  refine ⟨fun i => l[i.1], ?_⟩
  have is_unit_of_matrix_base_change := List.ofFn_getElem_eq_map l (fun a => X - C a)
  rw [← List.prod_ofFn, is_unit_of_matrix_base_change]
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree, ← hl]
  rw [Multiset.map_coe, Multiset.prod_coe]

private lemma filtered_root_count {n : ℕ} {y y' z : Fin n → ℂ} {p q : ℂ[X]} {P : ℂ → Prop}
    [DecidablePred P] {c : ℂ} (hp : p = ∏ i, (X - C (y i))) (hq : q = ∏ i, (X - C (y' i)))
    (hz : q = ∏ i, (X - C (z i))) (hP : ∀ j, P (y' j) ↔ y j = c) :
    (Finset.univ.filter fun i => P (z i)).card = p.rootMultiplicity c := by
  classical
  have hroots : ∀ f : Fin n → ℂ, (∏ i, (X - C (f i))).roots = Finset.univ.val.map f := by
    intro f
    have : (∏ i, (X - C (f i))) = ((Finset.univ.val.map f).map fun a => X - C a).prod := by
      rw [Multiset.map_map]
      rfl
    rw [this, roots_multiset_prod_X_sub_C]
  have h1 : (Finset.univ.filter fun i => P (z i)).card = Multiset.countP P (Finset.univ.val.map z) := by
    rw [Multiset.countP_map]
    rfl
  have h2 : Multiset.countP P (Finset.univ.val.map y') = Multiset.count c (Finset.univ.val.map y) := by
    rw [Multiset.countP_map, Multiset.count_map]
    congr 1
    exact Multiset.filter_congr fun j _ => (hP j).trans eq_comm
  rw [h1, ← hroots z, ← hz, hq, hroots y', h2, ← hroots y, ← hp, count_roots]

private lemma analytic_order_unique {u : GaloisEquivariantPlaneData k d} {T : ℂ} {m n : ℕ} (hm : u.analytic_order_condition_2 T m)
    (hn : u.analytic_order_condition_2 T n) : m = n := by
  obtain ⟨r, hr⟩ := (hm.and hn).exists
  exact hr.1.symm.trans hr.2

private lemma exists_scale_and_small_parameter (h : ValuedChartConditions u₀ L a β) : ∃ δ > 0,
    (∀ t < L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1)) ∧ δ < 1 := by
  have exi_115 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ t ∈ Finset.range L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1)) ∧ δ < 1 := by
    refine ((eventually_all_finset _).2 fun t ht => ?_).and ?_
    · have hb := h.2.1 t (Finset.mem_range.1 ht)
      filter_upwards [nhdsWithin_le_nhds
        ((eventually_lt_nhds (sub_pos.2 hb.1)).and (eventually_lt_nhds (sub_pos.2 hb.2)))] with δ hδ
      exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    · exact nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
  obtain ⟨δ, hδ, prime_bound_le⟩ := (exi_115.and self_mem_nhdsWithin).exists
  exact ⟨δ, prime_bound_le, fun t ht => hδ.1 t (Finset.mem_range.2 ht), hδ.2⟩

theorem polynomial_finset_bound_1 : auxiliary_bound := by
  intro h_arg_905 h_arg_2286 h_arg_12104 h_arg_10626 h_ne_79 k d Q u₀ L a β h_loc_11894
  refine ⟨fun T hT => leading_coordinate_away_from_endpoints h_arg_12104 Q.pos h_loc_11894 hT, ?_⟩
  obtain ⟨δ, hδ, h_ne_zero_1125, hδ1⟩ := exists_scale_and_small_parameter h_loc_11894
  have hball : ∀ s < L, ∀ w ∈ ball (β s) δ, w.re ∈ Ioo (a s) (a (s + 1)) ∧ w.im < (β s).im + 1 := by
    intro s hs w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := (abs_le.1 (Complex.abs_re_le_norm (w - β s)))
    have h2 := (abs_le.1 (Complex.abs_im_le_norm (w - β s)))
    simp only [Complex.sub_re, Complex.sub_im] at h1 h2
    obtain ⟨harnack_imaginary_part, polynomial_differentiation⟩ := h_ne_zero_1125 s hs
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  obtain ⟨hmonic, exists_weighted_homogeneous_monic_relation, -, -, h_loc_19040⟩ := h_arg_2286 (d + 2) u₀.2
  obtain ⟨y, hy⟩ := monic_eq_prod_linear_factors hmonic exists_weighted_homogeneous_monic_relation
  have hcol := fun t (ht : t < L) => endpoint_quotient_order h_ne_79 Q.pos Q.S h_loc_11894 ht
  have hloc : ∀ᶠ u in 𝓝 u₀, ∀ t ∈ Finset.range L, SmallRangeSequence u (a t) (a (t + 1)) ((β t).im + 1) ∧
      Q.S.M u (a t) (a (t + 1)) ((β t).im + 1) = Q.S.M u₀ (a t) (a (t + 1)) ((β t).im + 1) :=
    (eventually_all_finset _).2 fun t ht =>
      (h_arg_10626 k (d + 2) Q.S u₀ _ _ _ Q.pos (hcol t (Finset.mem_range.1 ht)).1).2.2
  refine ⟨_, ((continuous_snd.tendsto u₀).eventually (h_loc_19040 y hy δ hδ)).and hloc, fun u hu => ?_⟩
  obtain ⟨⟨y', hy', hyy'⟩, hM⟩ := hu
  classical
  set z := Q.R.y u.exists_integral_polynomial_simple_root
  have h_loc_22856 : monic_of_monic_specializations u.1.2 = ∏ i, (X - C (z i)) := Q.R.prod u.exists_integral_polynomial_simple_root
  have h_loc_23431 : ∀ j, ∃ s < L, y j = β s := fun j => h_loc_11894.2.2 _ (Or.inr (by
    rw [hy, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)))
  have h_loc_3567 : ∀ i, ∃ j, z i = y' j := by
    intro i
    have hr : (∏ j, (X - C (y' j))).IsRoot (z i) := by
      rw [← hy', h_loc_22856, IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hr
    obtain ⟨j, -, hj⟩ := hr
    exact ⟨j, by simpa [sub_eq_zero] using hj⟩
  have h_exists_32 : ∀ j, ∃ s < L, y j = β s ∧ y' j ∈ ball (β s) δ := by
    intro j
    obtain ⟨s, hs, uniform_points_of_torsion_orbit_sum⟩ := h_loc_23431 j
    refine ⟨s, hs, uniform_points_of_torsion_orbit_sum, ?_⟩
    rw [mem_ball, dist_eq_norm, ← uniform_points_of_torsion_orbit_sum]
    exact (norm_le_pi_norm (y' - y) j).trans_lt hyy'
  have huniq : ∀ s < L, ∀ t, ∀ w ∈ ball (β s) δ, w.re ∈ Ioo (a t) (a (t + 1)) → s = t := by
    intro s hs t w hw hwt
    exact (interval_index_eq h_loc_11894.1 hwt (Ioo_subset_Icc_self (hball s hs w hw).1)).symm
  have h_subset_60 : ∀ i, ∃ s, s < L ∧ z i ∈ ball (β s) δ := by
    intro i
    obtain ⟨j, hj⟩ := h_loc_3567 i
    obtain ⟨s, hs, -, hb⟩ := h_exists_32 j
    exact ⟨s, hs, hj ▸ hb⟩
  choose col h_arg_8029 h_loc_24960 using h_subset_60
  have h_lt_320 : ∀ t < L, ∀ i, col i = t ↔ z i ∈ ball (β t) δ := by
    intro t ht i
    constructor
    · rintro rfl
      exact h_loc_24960 i
    · intro hb
      exact huniq _ (h_arg_8029 i) t _ (h_loc_24960 i) (hball t ht _ hb).1
  have hS : ∀ t < L, (Finset.univ.filter fun i => col i = t) =
      Q.R.at u {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < (β t).im + 1} := by
    intro t ht
    ext i
    simp only [OrderedRootData.at, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact hball _ (h_arg_8029 i) _ (h_loc_24960 i)
    · rintro ⟨h1, -⟩
      exact huniq _ (h_arg_8029 i) t _ (h_loc_24960 i) h1
  refine ⟨col, ⟨fun i j hij => ?_, fun i => ⟨h_arg_8029 i, (hball _ (h_arg_8029 i) _ (h_loc_24960 i)).1⟩⟩, fun t ht => ?_⟩
  · by_contra hlt'
    have hlt := not_le.1 hlt'
    have hle := (Q.R.sorted u.exists_integral_polynomial_simple_root).monotone hij
    rw [Prod.Lex.toLex_le_toLex] at hle
    have twisted_real_part_cosine_bound : (z i).re ≤ (z j).re := by
      rcases hle with hle | ⟨hle, -⟩
      · exact hle.le
      · exact hle.le
    have hi := (hball _ (h_arg_8029 i) _ (h_loc_24960 i)).1
    have hj := (hball _ (h_arg_8029 j) _ (h_loc_24960 j)).1
    have : a (col j + 1) ≤ a (col i) := h_loc_11894.1.monotone hlt
    linarith [hi.1, hj.2]
  have hcard : (Finset.univ.filter fun i => col i = t).card = (monic_of_monic_specializations u₀.2).rootMultiplicity (β t) := by
    rw [Finset.filter_congr fun i _ => h_lt_320 t ht i]
    refine filtered_root_count (P := (· ∈ ball (β t) δ)) hy hy' h_loc_22856 fun j => ?_
    obtain ⟨s, hs, uniform_points_of_torsion_orbit_sum, hb⟩ := h_exists_32 j
    constructor
    · intro h_loc_6798
      obtain rfl := huniq s hs t _ hb (hball t ht _ h_loc_6798).1
      exact uniform_points_of_torsion_orbit_sum
    · intro h_loc_6798
      rw [← h_loc_6798, uniform_points_of_torsion_orbit_sum]
      exact hb
  have hrel : (fun v w => Q.S.M u₀ (a t) (a (t + 1)) ((β t).im + 1) v = w) =
      fun v w => paired_branch_step (Q.ε u) v (card_le_of_derivative_lower_bound (Finset.univ.filter fun i => col i = t)) = w := by
    funext v w
    obtain ⟨hA, h_le_2281⟩ := hM t (Finset.mem_range.2 ht)
    rw [← h_le_2281, (Q.edges u).2.2 _ _ _ v hA, hS t ht]
  have h_loc_19016 : u₀.analytic_order_condition_2 (β t) (selected_edge_count (Q.ε u) (Finset.univ.filter fun i => col i = t)) := by
    unfold selected_edge_count
    rw [← hrel]
    exact (hcol t ht).2
  refine ⟨hcard, h_loc_19016, ?_⟩
  rw [← h_arg_905.system_condition d (Fin k) (Q.ε u) _ (Q.edges u).1.1, Fintype.card_fin, hcard]
  constructor
  · rintro ⟨n, hn, hnk⟩
    rwa [analytic_order_unique h_loc_19016 hn]
  · intro hk
    exact ⟨_, h_loc_19016, hk⟩

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace

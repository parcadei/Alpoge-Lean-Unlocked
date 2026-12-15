import P.Curves_M28213

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
open BoxMeasureSpace FiltrationBreakpoints

private lemma factor_monic_specialization {d : ℕ} (b : Fin d → ℂ) (h_monic_17 : (monic_of_monic_specializations b).Monic)
    (exists_weighted_homogeneous_monic_relation : (monic_of_monic_specializations b).natDegree = d) : ∃ y : Fin d → ℂ, monic_of_monic_specializations b = ∏ i, (X - C (y i)) := by
  have hroots : Multiset.card (monic_of_monic_specializations b).roots = (monic_of_monic_specializations b).natDegree :=
    splits_iff_card_roots.1 (IsAlgClosed.splits _)
  have hlen : (monic_of_monic_specializations b).roots.toList.length = d := by rw [Multiset.length_toList, hroots, exists_weighted_homogeneous_monic_relation]
  refine ⟨fun i => (monic_of_monic_specializations b).roots.toList.getD i 0, ?_⟩
  have key : ∀ (l : List ℂ) (n : ℕ), l.length = n →
      ∏ i : Fin n, (X - C (l.getD i 0)) = (l.map fun a => X - C a).prod := by
    intro l n h
    subst h
    rw [← Fin.prod_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  rw [key _ _ hlen]
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_monic_17 hroots,
    ← Multiset.coe_toList (monic_of_monic_specializations b).roots]
  rw [Multiset.map_coe, Multiset.prod_coe]

private lemma is_open_injective_tuples (n : ℕ) : IsOpen {y : Fin n → ℂ | Function.Injective y} := by
  have : {y : Fin n → ℂ | Function.Injective y} = ⋂ i, ⋂ j, {y | y i = y j → i = j} := by
    ext y
    simp [Function.Injective]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

private lemma is_open_separable_locus (analytic_continuity_eq_1 : analytic_differentiation_condition) (d : ℕ) :
    IsOpen {b : Fin d → ℂ | (monic_of_monic_specializations b).Separable} := by
  refine isOpen_iff_mem_nhds.2 fun b hb => ?_
  obtain ⟨h_monic_17, exists_weighted_homogeneous_monic_relation, -, -, h_loc_19040⟩ := analytic_continuity_eq_1 d b
  obtain ⟨y, hy⟩ := factor_monic_specialization b h_monic_17 exists_weighted_homogeneous_monic_relation
  change (monic_of_monic_specializations b).Separable at hb
  rw [hy, separable_prod_X_sub_C_iff] at hb
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (is_open_injective_tuples d) y hb
  filter_upwards [h_loc_19040 y hy δ hδ] with b' ⟨y', hy', h_loc_8553⟩
  rw [hy', separable_prod_X_sub_C_iff]
  exact hball (by rwa [mem_ball, dist_eq_norm])

private lemma eventually_not_mem_finite {s : Set ℂ} (hs : s.Finite) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, w ∉ s := by
  have : ∀ᶠ w in 𝓝 z, w ∉ s \ {z} :=
    (hs.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with w h1 h2
  exact fun hw => h1 ⟨hw, h2⟩

private lemma continuous_plane_eval_1 {k d : ℕ} :
    Continuous fun w : GaloisEquivariantPlaneData k d × ℂ × ℂ => (w.1.F w.2.1).eval w.2.2 := by
  simp only [GaloisEquivariantPlaneData.F, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul]
  fun_prop

theorem polynomial_continuity_criterion_4 : core_auxiliary_condition_1 := by
  intro exists_bounded_integral_vectors continuity_condition_4 k d n Q A Ω v hR H x x' g hH hnorm hper h_diff_7 hx0 h_loc_3526
  classical
  have hk : 0 < k := Q.pos
  have hcov : IsCoveringMap A.π := isCoveringMap_iff_isCoveringMapOn_univ.2 A.principal.covering
  let W : Set (ℝ × ℂ) := {p | (H p).Num_100}
  let S : ℝ → Set ℂ := fun θ => {l | (θ, l) ∈ W}
  have h_loc_19040 : ∀ θ z, ∀ᶠ l in 𝓝[≠] z, l ∈ S θ := fun θ z => by
    filter_upwards [eventually_not_mem_finite (h_diff_7 θ).1 z] with l hl
    show (H (θ, l)).Num_100
    simpa using hl
  have scaled_root_bound : ∀ p i, ((H p).1.F ((H p).2 i).1).IsRoot ((H p).2 i).2 := by
    rintro ⟨θ, z⟩ i
    have hc : Continuous fun l : ℂ => ((H (θ, l)).1.F ((H (θ, l)).2 i).1).eval ((H (θ, l)).2 i).2 :=
      continuous_plane_eval_1.comp ((continuous_fst.comp (hH.comp (Continuous.prodMk_right θ))).prodMk
        (((continuous_apply i).comp (continuous_snd.comp (hH.comp (Continuous.prodMk_right θ))))))
    have nonvanishing_on_closed_ball_of_frequently : IsClosed {l : ℂ | ((H (θ, l)).1.F ((H (θ, l)).2 i).1).eval ((H (θ, l)).2 i).2 = 0} :=
      isClosed_eq hc continuous_const
    have ht : Tendsto (fun l : ℂ => l) (𝓝[≠] z) (𝓝 z) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine nonvanishing_on_closed_ball_of_frequently.mem_of_tendsto ht ?_
    filter_upwards [h_loc_19040 θ z] with l hl
    exact (hl.2.1 i).2.2
  have h_loc_17507 : IsOpen W := by
    have : W = {p | (monic_of_monic_specializations (H p).1.2).Separable} ∩
        (⋂ i, {p | ((H p).1.F ((H p).2 i).1).Separable}) ∩
        {p | Function.Injective fun i => ((H p).2 i).1} := by
      refine Set.ext fun p => ⟨fun ⟨⟨_, h1⟩, h2, h3⟩ => ⟨⟨h1, mem_iInter.2 fun i => (h2 i).2.1⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨(hnorm p).1, h1⟩, fun i => ⟨mem_univ _, mem_iInter.1 h2 i, scaled_root_bound p i⟩, h3⟩⟩
    rw [this]
    have hsep := (exists_bounded_integral_vectors.complex_real_eq k (d + 2) hk).2.1
    have nor_101 : Continuous fun p => (H p).1.2 := continuous_snd.comp (continuous_fst.comp hH)
    have hci : ∀ i, Continuous fun p => ((H p).2 i).1 := fun i =>
      continuous_fst.comp ((continuous_apply i).comp (continuous_snd.comp hH))
    have def_101 : IsOpen {p | (monic_of_monic_specializations (H p).1.2).Separable} :=
      (is_open_separable_locus exists_bounded_integral_vectors.analytic_continuity_eq_1 (d + 2)).preimage nor_101
    have ist_100 : IsOpen (⋂ i, {p | ((H p).1.F ((H p).2 i).1).Separable}) :=
      isOpen_iInter_of_finite fun i =>
        hsep.preimage (f := fun p => ((H p).1, ((H p).2 i).1)) ((continuous_fst.comp hH).prodMk (hci i))
    have matrix_criterion_of_valuation_reduction : IsOpen {p | Function.Injective fun i => ((H p).2 i).1} :=
      (is_open_injective_tuples n).preimage (f := fun p i => ((H p).2 i).1) (continuous_pi hci)
    exact (def_101.inter ist_100).inter matrix_criterion_of_valuation_reduction
  obtain ⟨e, he, heH⟩ : ∃ e : ℝ → ℂ → InvariantPairApproximation k (d + 2) n, (∀ θ l (h : l ∈ S θ), e θ l = ⟨H (θ, l), h⟩) ∧
      ∀ θ θ' l, H (θ, l) = H (θ', l) → e θ l = e θ' l := by
    refine ⟨fun θ l => if h : (H (θ, l)).Num_100 then ⟨H (θ, l), h⟩ else x 0, fun θ l h => ?_, fun θ θ' l h => ?_⟩
    · have h' : (H (θ, l)).Num_100 := h
      simp [h']
    · simp only [h]
  have hS0 : ∀ θ, (0 : ℂ) ∈ S θ := fun θ => by
    show (H (θ, 0)).Num_100
    rw [← (h_diff_7 θ).2.1]
    exact (x θ).2
  have hS1 : ∀ θ, (1 : ℂ) ∈ S θ := fun θ => by
    show (H (θ, 1)).Num_100
    rw [← (h_diff_7 θ).2.2]
    exact (x' θ).2
  have hex : ∀ θ, e θ 0 = x θ := fun θ => by
    rw [he θ 0 (hS0 θ)]
    exact Subtype.ext (h_diff_7 θ).2.1.symm
  have hex' : ∀ θ, e θ 1 = x' θ := fun θ => by
    rw [he θ 1 (hS1 θ)]
    exact Subtype.ext (h_diff_7 θ).2.2.symm
  have h_loc_889 : ∀ θ, IsPreconnected (S θ) := fun θ => by
    have : S θ = {l | ¬(H (θ, l)).Num_100}ᶜ := by
      ext l
      simp [S, W]
    rw [this]
    exact ((h_diff_7 θ).1.countable.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have h_le_6316 : ContinuousOn (fun p : ℝ × ℂ => e p.1 p.2) W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict (fun p : ℝ × ℂ => e p.1 p.2) = fun p => ⟨H p.1, p.2⟩ := by
      funext p
      exact he p.1.1 p.1.2 p.2
    rw [this]
    exact (hH.comp continuous_subtype_val).subtype_mk _
  have bra_100 : ∀ θ, ContinuousOn (e θ) (S θ) := fun θ =>
    h_le_6316.comp (Continuous.prodMk_right θ).continuousOn
      (fun _ hl => hl : MapsTo (fun l : ℂ => (θ, l)) (S θ) W)
  have hxc : Continuous x := continuous_induced_rng.2 <| by
    have : Subtype.val ∘ x = fun θ => H (θ, 0) := funext fun θ => (h_diff_7 θ).2.1
    rw [this]
    exact hH.comp (Continuous.prodMk_left 0)
  have h_mem_2487 : IsClopen Ω := hR.1
  have h_mem_1366 : ∀ θ, x θ ∈ Ω := fun θ =>
    (isPreconnected_range hxc).subset_isClopen h_mem_2487 ⟨x 0, mem_range_self 0, hx0⟩ (mem_range_self θ)
  have h_mem_1004 : ∀ θ, ∀ l ∈ S θ, e θ l ∈ Ω := fun θ l hl =>
    ((h_loc_889 θ).image _ (bra_100 θ)).subset_isClopen h_mem_2487
      ⟨e θ 0, mem_image_of_mem _ (hS0 θ), by rw [hex θ]; exact h_mem_1366 θ⟩ (mem_image_of_mem _ hl)
  have h_loc_16330 : ∀ θ, ∀ z ∈ univ \ S θ, has_equivariant_lift A.G A.π (fun s => e θ (z + s)) (· = 1) := by
    intro θ z _
    obtain ⟨O, hO, hloc⟩ := continuity_condition_4 k d n Q A Ω v hR (H (θ, z)) (hnorm _)
    have h1 : ∀ᶠ l in 𝓝 z, H (θ, l) ∈ O :=
      (hH.comp (Continuous.prodMk_right θ)).continuousAt.preimage_mem_nhds hO
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (h_loc_19040 θ z))
    unfold has_equivariant_lift
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁ hε₂)] with r hr γ h_loc_1431 h_mem_16 g' hg'
    have hdist : ∀ φ : ℝ, dist (z + circleMap 0 r φ) z = r := fun φ => by
      rw [dist_eq_norm, add_sub_cancel_left, norm_circleMap_zero, abs_of_pos hr.1]
    have hmem : ∀ φ : ℝ, z + circleMap 0 r φ ∈ S θ := fun φ => by
      refine hb₂ ((hdist φ).trans_lt (hr.2.trans_le (min_le_right _ _))) ?_
      intro h
      have := hdist φ
      rw [h, dist_self] at this
      exact hr.1.ne this
    have h_cont_140 : Continuous fun φ => e θ (z + circleMap 0 r φ) :=
      (bra_100 θ).comp_continuous (continuous_const.add (continuous_circleMap 0 r)) hmem
    have hl : path_group_condition A (fun φ => e θ (z + circleMap 0 r φ)) g' :=
      ((exists_bounded_integral_vectors.real_continuity _ A g').1 _ h_cont_140).1 γ h_loc_1431 h_mem_16 hg'
    refine hloc _ g' (h_mem_1004 θ _ (hmem 0)) (fun φ => ?_) hl
    show (e θ (z + circleMap 0 r φ)).1 ∈ O
    rw [he θ _ (hmem φ)]
    exact hb₁ ((hdist φ).trans_lt (hr.2.trans_le (min_le_left _ _)))
  obtain ⟨γ, h_loc_1431, h_mem_16, h_le_1456⟩ := h_loc_3526
  have hlift : ∀ θ, ∃ τ : ℂ → A.Z, ContinuousOn τ (S θ) ∧ τ 0 = γ θ ∧ ∀ s, A.π (τ s) = e θ s := by
    intro θ
    obtain ⟨-, hl⟩ := exists_bounded_integral_vectors.topological_group_condition_1 (InvariantPairApproximation k (d + 2) n) A.Z A.G A.π (e θ) univ (S θ) A.principal
      isOpen_univ convex_univ (subset_univ _) (fun z _ => h_loc_19040 θ z) (bra_100 θ) (h_loc_16330 θ)
    exact hl 0 (γ θ) (by rw [h_mem_16, hex])
  choose τ h_loc_6168 h_le_4907 h_arg_6663 using hlift
  have extended_function_family : Continuous fun θ => τ θ 1 :=
    exists_bounded_integral_vectors.continuity_condition ℝ (InvariantPairApproximation k (d + 2) n) A.Z A.π W (fun p => τ p.1 p.2) hcov h_loc_17507
      (h_le_6316.congr fun p _ => h_arg_6663 p.1 p.2) (fun θ => ⟨hS0 θ, hS1 θ, h_loc_889 θ, h_loc_6168 θ⟩)
      (by convert h_loc_1431 using 1; funext θ; exact h_le_4907 θ)
  have h_loc_13271 : S (2 * Real.pi) = S 0 := by
    ext l
    show (H _).Num_100 ↔ (H _).Num_100
    rw [hper]
  have h_loc_10790 : e (2 * Real.pi) = e 0 := funext fun l => heH _ _ l (hper l)
  have huniq : τ (2 * Real.pi) 1 = g • τ 0 1 := by
    have : PreconnectedSpace (S 0) := isPreconnected_iff_preconnectedSpace.1 (h_loc_889 0)
    have h1 : Continuous fun w : S 0 => τ (2 * Real.pi) w := by
      have := h_loc_6168 (2 * Real.pi)
      rw [h_loc_13271] at this
      exact continuousOn_iff_continuous_domRestrict.1 this
    have h2 : Continuous fun w : S 0 => g • τ 0 w :=
      (A.principal.cont g).comp (continuousOn_iff_continuous_domRestrict.1 (h_loc_6168 0))
    have := hcov.eq_of_comp_eq h1 h2
      (funext fun w => by
        show A.π (τ (2 * Real.pi) w) = A.π (g • τ 0 w)
        rw [h_arg_6663, A.principal.inv, h_arg_6663, h_loc_10790])
      ⟨0, hS0 0⟩ (by
        show τ (2 * Real.pi) 0 = g • τ 0 0
        rw [h_le_4907, h_le_4907, h_le_1456])
    exact congrFun this ⟨1, hS1 0⟩
  refine ⟨by rw [← hex' 0]; exact h_mem_1004 0 1 (hS1 0), ?_⟩
  unfold path_group_condition
  exact ⟨fun θ => τ θ 1, extended_function_family, fun θ => by rw [h_arg_6663, hex'], huniq⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition

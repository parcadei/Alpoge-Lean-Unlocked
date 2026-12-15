import P.IntegralFrameRootEstimate_M87253
import P.ExistsContinuousRootBranch_M84818

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {k d : ℕ} {u : GaloisEquivariantPlaneData k d} {Δ : MvPolynomial (Fin 1) ℂ}

theorem exists_nonzero_discriminant (hc : ∀ᶠ T in cofinite, (u.F T).Separable) : ∃ Δ, Δ ≠ 0 ∧ plane_polynomial_condition u Δ := by
  have hfin : {T | ¬ (u.F T).Separable}.Finite := hc
  have hL : plane_polynomial_condition u (∏ β ∈ hfin.toFinset, (MvPolynomial.X 0 - MvPolynomial.C β)) := fun ξ => by
    simp only [map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, Finset.prod_ne_zero_iff,
      Finite.mem_toFinset, mem_ofPred_eq, sub_ne_zero]
    exact ⟨fun h => by_contra fun h' => h _ h' rfl, fun h β hβ e => hβ (e ▸ h)⟩
  obtain ⟨T, hT⟩ := hc.exists
  exact ⟨_, fun h0 => (hL fun _ => T).2 hT (by rw [h0, map_zero]), hL⟩

theorem root_norm_le_coefficient_sum (hk : 0 < k) {T Y : ℂ} (h : (u.F T).IsRoot Y) :
    ‖Y‖ ≤ 1 + (‖T‖ ^ (k + 1) + ∑ p : PairedCoordinateIndices k, ‖u.1 p‖ * ‖T‖ ^ (p.1.1 : ℕ)) := by
  have hM : 0 ≤ ‖T‖ ^ (k + 1) + ∑ p : PairedCoordinateIndices k, ‖u.1 p‖ * ‖T‖ ^ (p.1.1 : ℕ) := by positivity
  rcases le_or_gt ‖Y‖ 1 with h1 | h1
  · linarith
  have he : Y ^ k = T ^ (k + 1) - ∑ p : PairedCoordinateIndices k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ) := by
    have h' := h.eq_zero
    simp only [GaloisEquivariantPlaneData.F, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul] at h'
    linear_combination h'
  have hp : 0 < ‖Y‖ ^ (k - 1) := by positivity
  have hle : ‖Y‖ * ‖Y‖ ^ (k - 1) ≤ (‖T‖ ^ (k + 1) + ∑ p : PairedCoordinateIndices k, ‖u.1 p‖ * ‖T‖ ^ (p.1.1 : ℕ)) * ‖Y‖ ^ (k - 1) := by
    rw [mul_pow_sub_one hk.ne', ← norm_pow, he, add_mul, Finset.sum_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)))
    · rw [norm_pow]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1.le)
    · rw [norm_mul, norm_mul, norm_pow, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (Nat.le_sub_one_of_lt p.1.2.2)) (by positivity)
  linarith [le_of_mul_le_mul_right hle hp]

theorem is_local_homeomorph_of_open_inj_on {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {q : Y → Z}
    (hc : Continuous q) (ho : IsOpenMap q) (hi : ∀ y, ∃ U ∈ 𝓝 y, InjOn q U) : IsLocalHomeomorph q := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro y
  obtain ⟨U, hU, hi⟩ := hi y
  exact ⟨interior U, interior_mem_nhds.2 hU, .of_continuous_injective_isOpenMap (hc.comp continuous_subtype_val)
    (injOn_iff_injective.1 (hi.mono interior_subset)) (ho.comp isOpen_interior.isOpenMap_subtype_val)⟩

theorem continuous_restricted_period_map : Continuous ((exists_bounded_integer_arrays u Δ).Ω.domRestrict (exists_bounded_integer_arrays u Δ).p) :=
  continuous_pi fun _ => continuous_fst.comp continuous_subtype_val

theorem plane_polynomial_condition.is_open_map_root_projection (hL : plane_polynomial_condition u Δ) : IsOpenMap ((exists_bounded_integer_arrays u Δ).Ω.domRestrict (exists_bounded_integer_arrays u Δ).p) := by
  classical
  refine isOpenMap_iff_nhds_le.2 fun z => ?_
  obtain ⟨g, hg, h_ne_zero_105, exi_115⟩ := exists_continuous_root_branch u z.2
  have hs : Tendsto (fun ξ : Fin 1 → ℂ => (ξ 0, g (ξ 0))) (𝓝 fun _ => z.1.1) (𝓝 z.1) := by
    have h0 : Tendsto (fun ξ : Fin 1 → ℂ => ξ 0) (𝓝 fun _ => z.1.1) (𝓝 z.1.1) := (continuous_apply 0).tendsto _
    have := h0.prodMk_nhds (hg.continuousAt.tendsto.comp h0)
    rwa [h_ne_zero_105] at this
  have hmem : ∀ᶠ ξ : Fin 1 → ℂ in 𝓝 fun _ => z.1.1, (ξ 0, g (ξ 0)) ∈ u.has_100 univ := by
    have h1 : ∀ᶠ ξ : Fin 1 → ℂ in 𝓝 fun _ => z.1.1, MvPolynomial.eval ξ Δ ≠ 0 :=
      (MvPolynomial.continuous_eval Δ).continuousAt.eventually_ne ((hL _).2 z.2.2.1)
    filter_upwards [h1, hs.eventually exi_115] with ξ h1 h2
    exact ⟨mem_univ _, (hL ξ).1 h1, h2.2 rfl⟩
  refine le_map_of_right_inverse
    (mba := fun ξ => if h : (ξ 0, g (ξ 0)) ∈ u.has_100 univ then (⟨_, h⟩ : (exists_bounded_integer_arrays u Δ).Ω) else z) ?_ ?_
  · filter_upwards [hmem] with ξ h
    funext i
    simp only [Function.comp, dite_eq_left h, Subsingleton.elim i 0]
    rfl
  · refine tendsto_subtype_rng.2 (hs.congr' ?_)
    filter_upwards [hmem] with ξ h
    rw [dite_eq_left h]

theorem locally_injective_root_projection (z : (exists_bounded_integer_arrays u Δ).Ω) :
    ∃ U ∈ 𝓝 z, InjOn ((exists_bounded_integer_arrays u Δ).Ω.domRestrict (exists_bounded_integer_arrays u Δ).p) U := by
  obtain ⟨g, -, -, exi_115⟩ := exists_continuous_root_branch u z.2
  refine ⟨_, continuous_subtype_val.continuousAt.eventually exi_115, fun v wed_100 w hw h => ?_⟩
  have h1 : v.1.1 = w.1.1 := congrFun h 0
  exact Subtype.ext (Prod.ext h1 (by rw [wed_100.1 v.2.2.2, hw.1 w.2.2.2, h1]))

theorem plane_polynomial_condition.is_proper_map_root_projection (hL : plane_polynomial_condition u Δ) (hk : 0 < k) : IsProperMap fun z : (exists_bounded_integer_arrays u Δ).Ω =>
    (⟨(exists_bounded_integer_arrays u Δ).p z, (hL _).2 z.2.2.1⟩ : {ξ | MvPolynomial.eval ξ Δ ≠ 0}) := by
  refine isProperMap_iff_ultrafilter_of_t2.2 ⟨continuous_restricted_period_map.subtype_mk _, fun 𝒰 ξ hξ => ?_⟩
  have h1 : Tendsto (fun z : (exists_bounded_integer_arrays u Δ).Ω => z.1.1) 𝒰 (𝓝 (ξ.1 0)) :=
    (((continuous_apply 0).comp continuous_subtype_val).tendsto ξ).comp hξ
  have hM : Continuous fun T : ℂ => 1 + (‖T‖ ^ (k + 1) + ∑ p : PairedCoordinateIndices k, ‖u.1 p‖ * ‖T‖ ^ (p.1.1 : ℕ)) := by fun_prop
  obtain ⟨M, hM'⟩ := ((hM.tendsto _).comp h1).isBoundedUnder_le
  obtain ⟨Y, -, hY⟩ := (isCompact_closedBall (0 : ℂ) M).ultrafilter_le_nhds (𝒰.map fun z => z.1.2) (by
    rw [le_principal_iff, Ultrafilter.coe_map, mem_map]
    filter_upwards [hM'] with z hz
    exact mem_closedBall_zero_iff.2 ((root_norm_le_coefficient_sum hk z.2.2.2).trans hz))
  have h2 : Tendsto (fun z : (exists_bounded_integer_arrays u Δ).Ω => z.1) 𝒰 (𝓝 (ξ.1 0, Y)) := h1.prodMk_nhds hY
  have scaled_root_bound : (u.F (ξ.1 0)).IsRoot Y :=
    tendsto_nhds_unique ((analytic_at_family_eval u (ξ.1 0, Y)).continuousAt.tendsto.comp h2)
      (tendsto_const_nhds.congr fun z => z.2.2.2.eq_zero.symm)
  exact ⟨⟨(ξ.1 0, Y), mem_univ _, (hL _).1 ξ.2, scaled_root_bound⟩, tendsto_subtype_rng.2 h2⟩

theorem bij_on_fiber_root_set {T : ℂ} (hT : (u.F T).Separable) : BijOn Prod.snd (u.has_100 {T}) ((u.F T).rootSet ℂ) := by
  refine ⟨fun z hz => ?_, fun z hz w hw h => Prod.ext (hz.1.trans hw.1.symm) h, fun Y hY => ?_⟩
  · obtain ⟨rfl, -, h⟩ := hz
    exact mem_rootSet.2 ⟨hT.ne_zero, by rw [coe_aeval_eq_eval]; exact h⟩
  · exact ⟨(T, Y), ⟨rfl, hT, by simpa [coe_aeval_eq_eval] using (mem_rootSet.1 hY).2⟩, rfl⟩

theorem fiber_card_le_degree (hd : ∀ T, (u.F T).natDegree = k) (T : ℂ) : (u.has_100 {T}).Finite ∧ (u.has_100 {T}).ncard ≤ k ∧
    ((u.F T).Separable → (u.has_100 {T}).ncard = k) := by
  by_cases hT : (u.F T).Separable
  · have hb := bij_on_fiber_root_set hT
    have hn : (u.has_100 {T}).ncard = k := by
      rw [← hb.injOn.ncard_image, hb.image_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
        card_rootSet_eq_natDegree hT (IsAlgClosed.splits _), hd]
    exact ⟨Finite.of_injOn hb.mapsTo hb.injOn (rootSet_finite _ _), hn.le, fun _ => hn⟩
  · have he : u.has_100 {T} = ∅ := eq_empty_of_forall_notMem fun z hz => hT (hz.1 ▸ hz.2.1)
    simp [he, hT]

theorem plane_polynomial_condition.degree_integer_array (hL : plane_polynomial_condition u Δ) (hΔ : Δ ≠ 0) (hk : 0 < k) (hd : ∀ T, (u.F T).natDegree = k) :
    (exists_bounded_integer_arrays u Δ).radial_contraction_condition ∧ (exists_bounded_integer_arrays u Δ).finrank_adjoin_le_card_of_galois_labels = k := by
  have hfin : ∀ ξ, ((exists_bounded_integer_arrays u Δ).exists_nearby_value_with_bounded_finset ξ).Finite := fun ξ => zero_locus_eq_singleton_fiber u Δ ξ ▸ (fiber_card_le_degree hd _).1
  refine ⟨⟨hΔ, fun z hz => (hL _).2 hz.2.1, ?_, hfin⟩, ?_⟩
  · refine IsCoveringMapOn.of_isCoveringMap_subtype (isOpen_ne.preimage (MvPolynomial.continuous_eval Δ))
      (fun z => (hL _).2 z.2.2.1) (isCoveringMap_iff_isCoveringMapOn_univ.2
        ((hL.is_proper_map_root_projection hk).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun ξ _ => ?_)
          (IsLocalHomeomorph.isLocalHomeomorphOn ?_)))
    · refine Finite.of_injOn (f := Subtype.val) (fun z hz => ?_) Subtype.val_injective.injOn (hfin ξ.1)
      exact ⟨z.2, congrArg Subtype.val (mem_singleton_iff.1 hz)⟩
    · refine is_local_homeomorph_of_open_inj_on (continuous_restricted_period_map.subtype_mk _) (hL.is_open_map_root_projection.subtype_mk _) fun z => ?_
      obtain ⟨U, hU, hi⟩ := locally_injective_root_projection z
      exact ⟨U, hU, fun v wed_100 w hw h => hi wed_100 hw (congrArg Subtype.val h)⟩
  · obtain ⟨ξ, hξ⟩ : ∃ ξ, MvPolynomial.eval ξ Δ ≠ 0 := by
      by_contra h
      push Not at h
      exact hΔ (MvPolynomial.funext fun ξ => by rw [h, map_zero])
    have hle : ∀ ζ, ((exists_bounded_integer_arrays u Δ).exists_nearby_value_with_bounded_finset ζ).ncard ≤ k := fun ζ => zero_locus_eq_singleton_fiber u Δ ζ ▸ (fiber_card_le_degree hd _).2.1
    refine le_antisymm (ciSup_le hle) (le_ciSup_of_le ⟨k, forall_mem_range.2 hle⟩ ξ ?_)
    rw [zero_locus_eq_singleton_fiber, (fiber_card_le_degree hd _).2.2 ((hL ξ).1 hξ)]

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts

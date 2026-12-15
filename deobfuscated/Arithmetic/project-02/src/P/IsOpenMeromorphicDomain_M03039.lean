import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace

private theorem finite_cover_by_continuous_images {ι : Type} [Fintype ι] (S : Set (ℂ × ℂ)) (D : ι → Set ℂ)
    (g : ι → ℂ → ℂ × ℂ) (hD : ∀ i, IsConnected (D i)) (hg : ∀ i, ContinuousOn (g i) (D i))
    (hmaps : ∀ i, MapsTo (g i) (D i) S) (hsurj : ∀ z ∈ S, ∃ i, z ∈ g i '' D i)
    (hdisj : ∀ i j, ∀ z ∈ g i '' D i, z ∈ g j '' D j → i = j)
    (hopen : ∀ i, ∀ z ∈ g i '' D i, ∃ M ∈ 𝓝 z, S ∩ M ⊆ g i '' D i) :
    Nat.card (ConnectedComponents S) = Fintype.card ι := by
  classical
  set A : ι → Set S := fun i => Subtype.val ⁻¹' (g i '' D i) with hA
  have h_le_2198 : ∀ i, Subtype.val '' A i = g i '' D i := fun i => by
    rw [hA, Subtype.image_preimage_coe]
    exact inter_eq_right.2 ((hmaps i).image_subset)
  have h_loc_555 : ∀ i, IsPreconnected (A i) := fun i => by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, h_le_2198]
    exact (hD i).isPreconnected.image _ (hg i)
  have hAopen : ∀ i, IsOpen (A i) := fun i => by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨M, hM, submodule_integrality⟩ := hopen i z hz
    rw [mem_nhds_subtype]
    exact ⟨M, hM, fun w hw => submodule_integrality ⟨w.2, hw⟩⟩
  have hcover : ∀ z : S, ∃ i, z ∈ A i := fun z => hsurj z z.2
  have h_loc_21166 : ∀ i, IsClosed (A i) := fun i => by
    have hcompl : (A i)ᶜ = ⋃ j ∈ ({i}ᶜ : Set ι), A j := by
      ext z
      simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop]
      constructor
      · intro hz
        obtain ⟨j, hj⟩ := hcover z
        exact ⟨j, fun h => hz (h ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hz
        exact hji (hdisj j i z hj hz)
    rw [← isOpen_compl_iff, hcompl]
    exact isOpen_biUnion fun j _ => hAopen j
  have eva_108 : ∀ i, (A i).Nonempty := fun i => by
    obtain ⟨s, hs⟩ := (hD i).nonempty
    exact ⟨⟨g i s, hmaps i hs⟩, mem_image_of_mem _ hs⟩
  choose a ha using eva_108
  let φ : ι → ConnectedComponents S := fun i => ConnectedComponents.mk (a i)
  have hbij : Function.Bijective φ := by
    constructor
    · intro i j hij
      have hcc := ConnectedComponents.coe_eq_coe.1 hij
      have h1 : a j ∈ connectedComponent (a i) := hcc ▸ mem_connectedComponent
      exact hdisj i j _ ((IsClopen.connectedComponent_subset ⟨h_loc_21166 i, hAopen i⟩ (ha i)) h1) (ha j)
    · intro c
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨i, hi⟩ := hcover z
      exact ⟨i, ConnectedComponents.coe_eq_coe.2
        (connectedComponent_eq ((h_loc_555 i).subset_connectedComponent (ha i) hi))⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card]

private theorem exists_neighborhood_chart_fiber_injective (hP : IndexedResidueComparison) {k d : ℕ} (hk : 0 < k) (u : GaloisEquivariantPlaneData k d) {z : ℂ × ℂ}
    (hsep : (u.F z.1).Separable) (scaled_root_bound : (u.F z.1).IsRoot z.2) :
    ∃ M ∈ 𝓝 z, ∀ w ∈ M, ∀ w' ∈ M, w.1 = w'.1 → (u.F w.1).IsRoot w.2 → (u.F w'.1).IsRoot w'.2 → w = w' := by
  obtain ⟨hcov, -, -⟩ := hP k d hk
  let E := {z : (GaloisEquivariantPlaneData k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2}
  let z0 : E := ⟨((u, z.1), z.2), scaled_root_bound⟩
  obtain ⟨e, he, hfe⟩ := hcov.isLocalHomeomorphOn z0 hsep
  obtain ⟨V, hV, h_diff_65⟩ := isOpen_induced_iff.1 e.open_source
  let ι : ℂ × ℂ → (GaloisEquivariantPlaneData k d × ℂ) × ℂ := fun w => ((u, w.1), w.2)
  have hι : Continuous ι := by fun_prop
  have h_loc_8439 : ι z ∈ V := by
    have : z0 ∈ Subtype.val ⁻¹' V := h_diff_65 ▸ he
    exact this
  refine ⟨ι ⁻¹' V, hι.continuousAt.preimage_mem_nhds (hV.mem_nhds h_loc_8439), ?_⟩
  intro w hw w' hw' h1 hr hr'
  have hw0 : (⟨ι w, hr⟩ : E) ∈ e.source := by rw [← h_diff_65]; exact hw
  have h_loc_12455 : (⟨ι w', hr'⟩ : E) ∈ e.source := by rw [← h_diff_65]; exact hw'
  have heq := e.injOn hw0 h_loc_12455 (by rw [← hfe]; simp [ι, h1])
  exact Prod.ext h1 (congrArg (fun x : E => x.1.2) heq)

private theorem is_connected_meromorphic_domain {e : ℕ} {ρ : ℝ} (he : 0 < e) (hρ : 0 < ρ) : IsConnected (meromorphic_domain e ρ) := by
  have h_loc_4613 : meromorphic_domain e ρ = Complex.exp '' {z : ℂ | z.re < Real.log ρ / e} := by
    ext s
    constructor
    · rintro ⟨hs, h_lt_60⟩
      refine ⟨Complex.log s, ?_, Complex.exp_log hs⟩
      have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs
      show (Complex.log s).re < _
      rw [Complex.log_re]
      rw [lt_div_iff₀ (by exact_mod_cast he), mul_comm, ← Real.log_pow]
      exact Real.log_lt_log (pow_pos hpos e) h_lt_60
    · rintro ⟨z, hz, rfl⟩
      refine ⟨Complex.exp_ne_zero z, ?_⟩
      rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.lt_log_iff_exp_lt hρ]
      have := (lt_div_iff₀ (by exact_mod_cast he : (0 : ℝ) < e)).1 hz
      linarith
  rw [h_loc_4613]
  exact ((convex_halfSpace_re_lt _).isConnected ⟨((Real.log ρ / e - 1 : ℝ) : ℂ), by simp⟩).image _
    Complex.continuous_exp.continuousOn

private theorem is_open_meromorphic_domain_1 (e : ℕ) (ρ : ℝ) : IsOpen (meromorphic_domain e ρ) := by
  show IsOpen ({s : ℂ | s ≠ 0} ∩ {s : ℂ | ‖s‖ ^ e < ρ})
  exact isOpen_ne.inter (isOpen_lt (by fun_prop) continuous_const)

private theorem nhds_le_map_add_pow (b : ℂ) {e : ℕ} {s : ℂ} (he : 0 < e) (hs : s ≠ 0) :
    𝓝 (b + s ^ e) ≤ map (fun t => b + t ^ e) (𝓝 s) := by
  have h := (hasStrictDerivAt_pow e s).const_add b
  exact (h.map_nhds_eq (mul_ne_zero (Nat.cast_ne_zero.2 he.ne') (pow_ne_zero _ hs))).ge

private theorem add_pow_mem_punctured_ball (b : ℂ) {e : ℕ} {ρ : ℝ} {s : ℂ} (hs : s ∈ meromorphic_domain e ρ) : b + s ^ e ∈ ball b ρ \ {b} := by
  refine ⟨?_, fun h => pow_ne_zero e hs.1 ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_pow]
    exact hs.2
  · simpa using h

private theorem separable_plane_branch_comparison (hP : IndexedResidueComparison) {k d : ℕ} (hk : 0 < k) (u : GaloisEquivariantPlaneData k d) (b : ℂ) {ρ : ℝ}
    {ι : Type} [Fintype ι] (e : ι → ℕ) (Y : ι → ℂ → ℂ) (he : ∀ i, 0 < e i) (hρ : 0 < ρ)
    (hsep : ∀ T ∈ ball b ρ \ {b}, (u.F T).Separable) (hY : ∀ i, ContinuousOn (Y i) (meromorphic_domain (e i) ρ))
    (scaled_root_bound : ∀ i, ∀ s ∈ meromorphic_domain (e i) ρ, (u.F (b + s ^ e i)).IsRoot (Y i s))
    (hsurj : ∀ T ∈ ball b ρ \ {b}, ∀ y, (u.F T).IsRoot y →
      ∃ i, ∃ s ∈ meromorphic_domain (e i) ρ, b + s ^ e i = T ∧ Y i s = y)
    (hinj : ∀ i j, ∀ s ∈ meromorphic_domain (e i) ρ, ∀ t ∈ meromorphic_domain (e j) ρ, b + s ^ e i = b + t ^ e j → Y i s = Y j t →
      i = j) :
    Nat.card (ConnectedComponents (u.has_100 (ball b ρ \ {b}))) = Fintype.card ι := by
  have hT : ∀ i, ∀ s ∈ meromorphic_domain (e i) ρ, b + s ^ e i ∈ ball b ρ \ {b} := fun i s hs => add_pow_mem_punctured_ball b hs
  let g : ι → ℂ → ℂ × ℂ := fun i s => (b + s ^ e i, Y i s)
  have hmaps : ∀ i, MapsTo (g i) (meromorphic_domain (e i) ρ) (u.has_100 (ball b ρ \ {b})) := fun i s hs =>
    ⟨hT i s hs, hsep _ (hT i s hs), scaled_root_bound i s hs⟩
  refine finite_cover_by_continuous_images _ (fun i => meromorphic_domain (e i) ρ) g
    (fun i => is_connected_meromorphic_domain (he i) hρ)
    (fun i => (continuousOn_const.add (continuous_pow _).continuousOn).prodMk (hY i)) hmaps ?_ ?_ ?_
  · rintro ⟨T, y⟩ ⟨hle_123, -, hy⟩
    obtain ⟨i, s, hs, rfl, rfl⟩ := hsurj T hle_123 y hy
    exact ⟨i, s, hs, rfl⟩
  · rintro i j z ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    exact (hinj j i t ht s hs (congrArg Prod.fst hst) (congrArg Prod.snd hst)).symm
  · rintro i z ⟨s, hs, rfl⟩
    obtain ⟨-, h_arg_825, h_arg_354⟩ := hmaps i hs
    obtain ⟨M0, first_period_eq, h_arg_3199⟩ := exists_neighborhood_chart_fiber_injective hP hk u h_arg_825 h_arg_354
    have mem_bot_of_is_algebraic : ContinuousAt (g i) s :=
      ((continuousOn_const.add (continuous_pow _).continuousOn).prodMk (hY i)).continuousAt
        ((is_open_meromorphic_domain_1 _ _).mem_nhds hs)
    have hW : meromorphic_domain (e i) ρ ∩ g i ⁻¹' M0 ∈ 𝓝 s :=
      inter_mem ((is_open_meromorphic_domain_1 _ _).mem_nhds hs) (mem_bot_of_is_algebraic.preimage_mem_nhds first_period_eq)
    have h_loc_13066 : (fun t => b + t ^ e i) '' (meromorphic_domain (e i) ρ ∩ g i ⁻¹' M0) ∈ 𝓝 (b + s ^ e i) :=
      nhds_le_map_add_pow b (he i) hs.1 (image_mem_map hW)
    refine ⟨M0 ∩ Prod.fst ⁻¹' ((fun t => b + t ^ e i) '' (meromorphic_domain (e i) ρ ∩ g i ⁻¹' M0)),
      inter_mem first_period_eq (continuous_fst.continuousAt.preimage_mem_nhds h_loc_13066), ?_⟩
    rintro w ⟨⟨-, -, hw⟩, h_mem_1975, ⟨t, ⟨ht, h_le_2318⟩, hwt⟩⟩
    refine ⟨t, ht, (h_arg_3199 _ h_le_2318 w h_mem_1975 hwt (hmaps i ht).2.2 hw)⟩

theorem multivariate_continuity_estimate : basic_hypothesis := by
  intro hL hP k d u X _ C f l β e σ r hk hC hE hf hbij b
  have hr : 0 < r := hE.1
  obtain ⟨hmonic, hfin, -, -, -⟩ := (hP k d hk).2.2 u
  have hlo_133 : ∀ x T, x ∈ C.Ω → C.p x 0 = T → x ∈ C.exists_nearby_value_with_bounded_finset (fun _ => T) := fun x T hx hT =>
    ⟨hx, funext fun j => by rw [Fin.fin_one_eq_zero j]; exact hT⟩
  have h_iff_34 : ∀ T y, (u.F T).IsRoot y ↔ y ∈ (u.F T).rootSet ℂ := fun T y => by
    simp [mem_rootSet, (hmonic T).1.ne_zero, IsRoot.def]
  have h_loc_9509 : ({T | ¬(u.F T).Separable} ∪ {T | ¬BijOn f (C.exists_nearby_value_with_bounded_finset fun _ => T) ((u.F T).rootSet ℂ)}).Finite :=
    hfin.union (Filter.eventually_cofinite.1 hbij)
  have int_109 : ({c | MvPolynomial.eval (fun _ => c) C.Δ = 0} ∩ ball b r).Subsingleton := by
    rintro c ⟨hc, hcb⟩ c' ⟨hc', h_loc_6741⟩
    by_contra eva_108
    have h2 := (hE.2.1 c hc).2 c' hc' (fun h => eva_108 h.symm)
    rw [mem_ball, dist_eq_norm] at hcb h_loc_6741
    have h3 : ‖c' - c‖ ≤ ‖c' - b‖ + ‖c - b‖ := by
      rw [show c' - c = (c' - b) - (c - b) by ring]
      exact norm_sub_le _ _
    linarith
  set K := (({T | ¬(u.F T).Separable} ∪ {T | ¬BijOn f (C.exists_nearby_value_with_bounded_finset fun _ => T) ((u.F T).rootSet ℂ)}) ∪
    ({c | MvPolynomial.eval (fun _ => c) C.Δ = 0} ∩ ball b r)) \ {b}
  have hKf : K.Finite := Set.Finite.subset (h_loc_9509.union int_109.finite) sdiff_subset
  obtain ⟨ε, hε, h_loc_477⟩ := Metric.isOpen_iff.1 hKf.isClosed.isOpen_compl b (fun h => h.2 rfl)
  have h_lt_112 : 0 < min ε r := lt_min hε hr
  have hlo_168 : ∀ T ∈ ball b (min ε r) \ {b}, (u.F T).Separable ∧
      BijOn f (C.exists_nearby_value_with_bounded_finset fun _ => T) ((u.F T).rootSet ℂ) ∧ MvPolynomial.eval (fun _ => T) C.Δ ≠ 0 := by
    rintro T ⟨hle_123, h_ne_zero_192⟩
    have hTK : T ∉ K := h_loc_477 (ball_subset_ball (min_le_left _ _) hle_123)
    have h_loc_8922 : T ∈ ball b r := ball_subset_ball (min_le_right _ _) hle_123
    refine ⟨?_, ?_, ?_⟩
    · by_contra h
      exact hTK ⟨Or.inl (Or.inl h), h_ne_zero_192⟩
    · by_contra h
      exact hTK ⟨Or.inl (Or.inr h), h_ne_zero_192⟩
    · intro h
      exact hTK ⟨Or.inr ⟨h, h_loc_8922⟩, h_ne_zero_192⟩
  unfold GaloisEquivariantPlaneData.analytic_order_condition_2
  split_ifs with hb
  · filter_upwards [Ioo_mem_nhdsGT h_lt_112] with r' hr'
    have h_loc_3377 : r' < r := lt_of_lt_of_le hr'.2 (min_le_right _ _)
    have hsub : ∀ T ∈ ball b r' \ {b}, T ∈ ball b (min ε r) \ {b} := fun T hT =>
      ⟨ball_subset_ball hr'.2.le hT.1, hT.2⟩
    have hdisc : ∀ i : Fin l, meromorphic_domain (e i) r' ⊆ meromorphic_domain (e i) r := fun i s hs => ⟨hs.1, hs.2.trans h_loc_3377⟩
    have product_index_transfer : ∀ i : Fin l, β i = some b → ∀ s ∈ meromorphic_domain (e i) r,
        σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = b + s ^ e i := fun i hi s hs => by
      have h := (hE.2.2.1 i).2.2.2 s hs
      rw [hi] at h
      exact h
    rw [← Fintype.card_subtype]
    refine separable_plane_branch_comparison hP hk u b (ι := {i // β i = some b}) (fun i => e i.1)
      (fun i s => f (σ i.1 s)) (fun i => (hE.2.2.1 i.1).1) hr'.1 (fun T hT => (hlo_168 T (hsub T hT)).1)
      ?_ ?_ ?_ ?_
    · intro i
      exact hf.comp ((hE.2.2.1 i.1).2.2.1.mono (hdisc i.1))
        (fun s hs => ((hE.2.2.1 i.1).2.2.2 s (hdisc i.1 hs)).1)
    · rintro ⟨i, hi⟩ s hs
      obtain ⟨hx, hpx⟩ := product_index_transfer i hi s (hdisc i hs)
      exact (h_iff_34 _ _).2 ((hlo_168 _ (hsub _ (add_pow_mem_punctured_ball b hs))).2.1.mapsTo (hlo_133 _ _ hx hpx))
    · intro T hT y hy
      obtain ⟨x, hx, rfl⟩ := (hlo_168 T (hsub T hT)).2.1.surjOn ((h_iff_34 _ _).1 hy)
      have hpx : C.p x 0 = T := by rw [show C.p x = fun _ => T from hx.2]
      have h_loc_8922 : ‖T - b‖ < r := by rw [← dist_eq_norm]; exact lt_trans hT.1 h_loc_3377
      obtain ⟨⟨i, s⟩, ⟨hs, hσ⟩, -⟩ := hE.2.2.2 x hx.1 (Or.inr ⟨b, hb, by rw [hpx]; exact h_loc_8922⟩)
      have hpi := ((hE.2.2.1 i).2.2.2 s hs).2
      rw [hσ, hpx] at hpi
      have hβ : β i = some b := by
        cases pri_105 : β i with
        | none =>
          exfalso
          rw [pri_105] at hpi
          simp only [meromorphic_factor, Option.elim] at hpi
          have hsn : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
          have h1 : r⁻¹ < ‖T‖ := by
            rw [hpi, norm_inv, norm_pow]
            exact (inv_lt_inv₀ hr hsn).2 hs.2
          have h2 := (hE.2.1 b hb).1
          have h3 : ‖T‖ ≤ ‖b‖ + ‖T - b‖ := by
            calc ‖T‖ = ‖b + (T - b)‖ := by rw [add_sub_cancel]
              _ ≤ _ := norm_add_le _ _
          linarith
        | some b' =>
          by_contra eva_108
          have h_ne_zero_594 : b' ≠ b := fun h => eva_108 (h ▸ rfl)
          have h2 := (hE.2.1 b hb).2 b' ((hE.2.2.1 i).2.1 b' pri_105) h_ne_zero_594
          rw [pri_105] at hpi
          simp only [meromorphic_factor, Option.elim] at hpi
          have h3 : ‖T - b'‖ < r := by
            rw [hpi, add_sub_cancel_left, norm_pow]
            exact hs.2
          have h4 : ‖b' - b‖ ≤ ‖T - b‖ + ‖T - b'‖ := by
            rw [show b' - b = (T - b) - (T - b') by ring]
            exact norm_sub_le _ _
          linarith
      rw [hβ] at hpi
      simp only [meromorphic_factor, Option.elim] at hpi
      refine ⟨⟨i, hβ⟩, s, ⟨hs.1, ?_⟩, hpi.symm, by simp [hσ]⟩
      have h := hT.1
      rw [mem_ball, dist_eq_norm, hpi, add_sub_cancel_left, norm_pow] at h
      exact h
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ s hs t ht hst h_loc_13029
      obtain ⟨hx, hpx⟩ := product_index_transfer i hi s (hdisc i hs)
      obtain ⟨hx', h_loc_776⟩ := product_index_transfer j hj t (hdisc j ht)
      have hT := add_pow_mem_punctured_ball b hs
      have hxx := (hlo_168 _ (hsub _ hT)).2.1.injOn (hlo_133 _ _ hx hpx) (hlo_133 _ _ hx' (h_loc_776.trans hst.symm)) h_loc_13029
      have h_loc_8922 : ‖C.p (σ i s) 0 - b‖ < r := by
        rw [hpx, add_sub_cancel_left, norm_pow]
        exact hs.2.trans h_loc_3377
      obtain ⟨z, -, huniq⟩ := hE.2.2.2 (σ i s) hx (Or.inr ⟨b, hb, h_loc_8922⟩)
      have h1 := huniq (i, s) ⟨hdisc i hs, rfl⟩
      have h2 := huniq (j, t) ⟨hdisc j ht, hxx.symm⟩
      exact Subtype.ext (congrArg Prod.fst (h2.trans h1.symm)).symm
  · obtain ⟨-, -, h_arg_5107, -⟩ := hL.analytic_family_specialization_1 1 X C hC
    set O : Set (Fin 1 → ℂ) := (fun ξ => ξ 0) ⁻¹' ball b (min ε r)
    have h_loc_10684 : IsOpen O := isOpen_ball.preimage (continuous_apply 0)
    have h_loc_20297 : Convex ℝ O := (convex_ball b (min ε r)).is_linear_preimage
      (f := fun ξ : Fin 1 → ℂ => ξ 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    have h_ne_zero_613 : ∀ ξ ∈ O, MvPolynomial.eval ξ C.Δ ≠ 0 := by
      intro ξ hξ
      rw [show ξ = fun _ => ξ 0 from funext fun j => by rw [Fin.fin_one_eq_zero j]]
      by_cases h : ξ 0 = b
      · rw [h]
        exact hb
      · exact (hlo_168 _ ⟨hξ, h⟩).2.2
    obtain ⟨τ, hτ, h_arg_11214⟩ := h_arg_5107 O h_loc_10684 h_loc_20297 h_ne_zero_613
    have adj_101 : b + ((min ε r / 2 : ℝ) : ℂ) ∈ ball b (min ε r) \ {b} := by
      refine ⟨?_, fun h => ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      · rw [mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero] at h
        linarith
    have exists_weighted_homogeneous_monic_relation : C.finrank_adjoin_le_card_of_galois_labels = k := by
      have hcomp := (hlo_168 _ adj_101).2.1.comp (h_arg_11214 _ (show (fun _ : Fin 1 => _) ∈ O from adj_101.1))
      have h := Nat.card_congr (Set.BijOn.equiv _ hcomp)
      rw [Nat.card_univ, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card] at h
      rw [h, card_rootSet_eq_natDegree (hlo_168 _ adj_101).1 (IsAlgClosed.splits _), (hmonic _).2]
    filter_upwards [Ioo_mem_nhdsGT h_lt_112] with r' hr'
    have hsub : ∀ T ∈ ball b r' \ {b}, T ∈ ball b (min ε r) \ {b} := fun T hT =>
      ⟨ball_subset_ball hr'.2.le hT.1, hT.2⟩
    have h_mem_1303 : ∀ s ∈ meromorphic_domain 1 r', (fun _ : Fin 1 => b + s ^ 1) ∈ O := fun s hs =>
      (hsub _ (add_pow_mem_punctured_ball b hs)).1
    refine (separable_plane_branch_comparison hP hk u b (fun _ => 1) (fun i s => f (τ i fun _ => b + s ^ 1))
      (fun _ => one_pos) hr'.1 (fun T hT => (hlo_168 T (hsub T hT)).1) ?_ ?_ ?_ ?_).trans
      (by rw [Fintype.card_fin, exists_weighted_homogeneous_monic_relation])
    · intro i
      exact hf.comp ((hτ i).2.1.comp (by fun_prop : Continuous fun s : ℂ => fun _ : Fin 1 => b + s ^ 1).continuousOn
        h_mem_1303) (fun s hs => ((hτ i).2.2 _ (h_mem_1303 s hs)).1)
    · intro i s hs
      obtain ⟨hx, hpx⟩ := (hτ i).2.2 _ (h_mem_1303 s hs)
      exact (h_iff_34 _ _).2 ((hlo_168 _ (hsub _ (add_pow_mem_punctured_ball b hs))).2.1.mapsTo ⟨hx, hpx⟩)
    · intro T hT y hy
      obtain ⟨x, hx, rfl⟩ := (hlo_168 T (hsub T hT)).2.1.surjOn ((h_iff_34 _ _).1 hy)
      obtain ⟨i, -, rfl⟩ := (h_arg_11214 _ (show (fun _ : Fin 1 => T) ∈ O from (hsub T hT).1)).surjOn hx
      have hs : T - b ∈ meromorphic_domain 1 r' := ⟨sub_ne_zero.2 hT.2, by rw [pow_one, ← dist_eq_norm]; exact hT.1⟩
      refine ⟨i, T - b, hs, by ring, ?_⟩
      show f (τ i fun _ => b + (T - b) ^ 1) = f (τ i fun _ => T)
      rw [pow_one, add_sub_cancel]
    · intro i j s hs t ht hst h_loc_13029
      have hξ := h_mem_1303 s hs
      have polynomial_criterion_of_level_bounds : (fun _ : Fin 1 => b + t ^ 1) = fun _ => b + s ^ 1 := funext fun _ => hst.symm
      change f (τ i fun _ => b + s ^ 1) = f (τ j fun _ => b + t ^ 1) at h_loc_13029
      rw [polynomial_criterion_of_level_bounds] at h_loc_13029
      obtain ⟨hx, hpx⟩ := (hτ i).2.2 _ hξ
      obtain ⟨hx', h_loc_776⟩ := (hτ j).2.2 _ hξ
      have hxx := (hlo_168 _ (hsub _ (add_pow_mem_punctured_ball b hs))).2.1.injOn ⟨hx, hpx⟩ ⟨hx', h_loc_776⟩ h_loc_13029
      exact (h_arg_11214 _ hξ).injOn (mem_univ i) (mem_univ j) hxx

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace

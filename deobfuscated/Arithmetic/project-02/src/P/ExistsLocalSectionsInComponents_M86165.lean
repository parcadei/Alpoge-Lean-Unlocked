import P.ExistsValuationAdaptedCoordinates_M66415

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Core

section Covering

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

private theorem locally_connected_of_local_homeomorph [LocallyConnectedSpace B] {f : E → B}
    (hf : IsLocalHomeomorph f) : LocallyConnectedSpace E := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x W hW
  obtain ⟨e, hx, rfl⟩ := hf x
  have hWx : interior (W ∩ e.source) ∈ 𝓝 x :=
    interior_mem_nhds.2 (inter_mem hW (e.open_source.mem_nhds hx))
  have hT : IsOpen (e.target ∩ e.symm ⁻¹' interior (W ∩ e.source)) :=
    e.isOpen_inter_preimage_symm isOpen_interior
  have h_loc_6446 : e x ∈ e.target ∩ e.symm ⁻¹' interior (W ∩ e.source) :=
    ⟨e.map_source hx, by rw [mem_preimage, e.left_inv hx]; exact mem_of_mem_nhds hWx⟩
  obtain ⟨V, h_mem_1980, hVo, hxV, hVc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› (e x) _ (hT.mem_nhds h_loc_6446)
  have h_ne_131 : V ⊆ e.target := h_mem_1980.trans inter_subset_left
  refine ⟨e.symm '' V, ?_, ?_, ⟨e x, hxV, e.left_inv hx⟩,
    hVc.image _ (e.continuousOn_symm.mono h_ne_131)⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (interior_subset (h_mem_1980 hu).2).1
  · rw [e.symm_image_eq_source_inter_preimage h_ne_131]
    exact e.isOpen_inter_preimage hVo

private theorem exists_local_sections_in_components [LocallyConnectedSpace B] {f : E → B}
    (hf : IsCoveringMap f) (b : B) :
    ∃ V : Set B, IsOpen V ∧ b ∈ V ∧ ∀ k, f k ∈ V → ∃ σ : B → E,
      ContinuousOn σ V ∧ ∀ v ∈ V, f (σ v) = v ∧ σ v ∈ connectedComponent k := by
  classical
  obtain ⟨-, W, h_loc_25122, hW, -, H, hH⟩ := hf b
  obtain ⟨V, hVW, hV, h_mem_1614, hVc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› b W (hW.mem_nhds h_loc_25122)
  refine ⟨V, hV, h_mem_1614, fun k hk => ?_⟩
  let σ : B → E := fun u => if hu : u ∈ W then (H.symm (⟨u, hu⟩, (H ⟨k, hVW hk⟩).2)).1 else k
  have h_loc_12284 : ContinuousOn σ W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict σ = fun u : W => (H.symm (u, (H ⟨k, hVW hk⟩).2)).1 := by
      funext u; simp [σ, Set.domRestrict, u.2]
    rw [this]; fun_prop
  have hfσ : ∀ u ∈ W, f (σ u) = u := fun u hu => by
    simp only [σ, hu, ↓reduceDIte]; rw [← hH]; simp
  have h_loc_13929 : σ (f k) = k := by
    have hk' : H ⟨k, hVW hk⟩ = (⟨f k, hVW hk⟩, (H ⟨k, hVW hk⟩).2) := Prod.ext (Subtype.ext (hH _)) rfl
    simp only [σ, hVW hk, ↓reduceDIte]
    rw [← hk', H.symm_apply_apply]
  have hsub : σ '' V ⊆ connectedComponent k :=
    (hVc.isPreconnected.image σ (h_loc_12284.mono hVW)).subset_connectedComponent ⟨f k, hk, h_loc_13929⟩
  exact ⟨σ, h_loc_12284.mono hVW, fun u hu => ⟨hfσ u (hVW hu), hsub (mem_image_of_mem _ hu)⟩⟩

private theorem covering_image_connected_component [ConnectedSpace B]
    [LocallyConnectedSpace B] {f : E → B} (hf : IsCoveringMap f) (e : E) :
    f '' connectedComponent e = univ := by
  have hopen : IsOpen (f '' connectedComponent e) := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨V, hV, h_mem_1124, h_exists_69⟩ := exists_local_sections_in_components hf (f k)
    obtain ⟨σ, -, hσ⟩ := h_exists_69 k h_mem_1124
    refine ⟨V, fun u hu => ⟨σ u, ?_, (hσ u hu).1⟩, hV, h_mem_1124⟩
    rw [connectedComponent_eq hk]; exact (hσ u hu).2
  have hclosed : IsClosed (f '' connectedComponent e) := by
    refine isClosed_of_closure_subset fun b hb => ?_
    obtain ⟨V, hV, h_mem_1614, h_exists_69⟩ := exists_local_sections_in_components hf b
    obtain ⟨_, hu, k, hk, rfl⟩ := mem_closure_iff_nhds.1 hb V (hV.mem_nhds h_mem_1614)
    obtain ⟨σ, -, hσ⟩ := h_exists_69 k hu
    refine ⟨σ b, ?_, (hσ b h_mem_1614).1⟩
    rw [connectedComponent_eq hk]; exact (hσ b h_mem_1614).2
  exact IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨f e, mem_image_of_mem _ mem_connectedComponent⟩

private theorem exists_section_of_injective_component [LocallyConnectedSpace B] {f : E → B}
    (hf : IsCoveringMap f) (e : E) (hsurj : f '' connectedComponent e = univ)
    (hinj : InjOn f (connectedComponent e)) : ∃ s : B → E, Continuous s ∧ ∀ b, f (s b) = b := by
  have hex : ∀ b, ∃ k ∈ connectedComponent e, f k = b := fun b => by
    have : b ∈ f '' connectedComponent e := hsurj ▸ mem_univ b
    exact this
  choose s hsK pairing_sub_left using hex
  refine ⟨s, continuous_iff_continuousAt.2 fun b => ?_, pairing_sub_left⟩
  obtain ⟨V, hV, h_mem_1614, h_exists_69⟩ := exists_local_sections_in_components hf b
  obtain ⟨σ, h_cont_80, hσ⟩ := h_exists_69 (s b) (by rw [pairing_sub_left]; exact h_mem_1614)
  have heq : σ =ᶠ[𝓝 b] s := by
    filter_upwards [hV.mem_nhds h_mem_1614] with u hu
    refine hinj ?_ (hsK u) (by rw [(hσ u hu).1, pairing_sub_left])
    rw [connectedComponent_eq (hsK b)]; exact (hσ u hu).2
  exact (h_cont_80.continuousAt (hV.mem_nhds h_mem_1614)).congr heq

end Covering

section Tower

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def fiber_product_action (A : Tow_100 X) (ι : Y → X) (g : A.G) (q : {q : Y × A.Z // ι q.1 = A.π q.2}) :
    {q : Y × A.Z // ι q.1 = A.π q.2} :=
  ⟨(q.1.1, g • q.1.2), by rw [A.principal.inv]; exact q.2⟩

private theorem continuous_tower_action (A : Tow_100 X) (ι : Y → X) (g : A.G) :
    Continuous (fiber_product_action A ι g) :=
  Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
    ((A.principal.cont g).comp (continuous_snd.comp continuous_subtype_val))) _

end Tower

theorem polynomial_field_continuity : continuous_lift_condition_1 := by
  intro l v trace_mul_nilpotent_eq_zero n N X Y _ _ A U C ι hA hC hι hmaps orbit_height hnc
  classical
  set F := fiber_product_fst ι A.π with hF
  have h_loc_8841 : IsCoveringMapOn F C.Ω :=
    (trace_mul_nilpotent_eq_zero 1 0 Y A.Z X C ι A.π univ hι (mapsTo_univ _ _) A.principal.covering).1
  set f := C.Ω.restrictPreimage F with h_arg_5757
  have hf : IsCoveringMap f := h_loc_8841.isCoveringMap_restrictPreimage
  have h_loc_2504 : ∀ e, ((f e : C.Ω) : Y) = e.1.1.1 := fun e => rfl
  have : ConnectedSpace C.Ω := isConnected_iff_connectedSpace.1 hC.2
  have : LocallyConnectedSpace C.Ω := by
    have h1 := hC.1.2.2.1.isLocalHomeomorphOn
    have h2 : (C.Ω.domRestrict C.p) ⁻¹' {ξ | MvPolynomial.eval ξ C.Δ ≠ 0} = univ :=
      eq_univ_of_forall fun y => hC.1.2.1 y.1 y.2
    rw [h2, ← isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] at h1
    exact locally_connected_of_local_homeomorph h1
  let act : A.G → (F ⁻¹' C.Ω) → (F ⁻¹' C.Ω) := fun g e => ⟨fiber_product_action A ι g e.1, e.2⟩
  have h_cont_84 : ∀ g, Continuous (act g) := fun g =>
    Continuous.subtype_mk ((continuous_tower_action A ι g).comp continuous_subtype_val) _
  have h_loc_4607 : ∀ g g' e, act (g * g') e = act g (act g' e) := fun g g' e =>
    Subtype.ext (Subtype.ext (Prod.ext rfl (mul_smul g g' _)))
  have h_loc_4418 : ∀ e, act 1 e = e := fun e => Subtype.ext (Subtype.ext (Prod.ext rfl (one_smul _ _)))
  have h_mem_344 : ∀ g e e', e' ∈ connectedComponent e → act g e' ∈ connectedComponent (act g e) :=
    fun g e e' lie_bracket_eq_zero_of_ne => (isPreconnected_connectedComponent.image _ (h_cont_84 g).continuousOn
      |>.subset_connectedComponent (mem_image_of_mem _ mem_connectedComponent)) (mem_image_of_mem _ lie_bracket_eq_zero_of_ne)
  have hne_105 : ∀ e e', f e = f e' → ∃ g, act g e = e' := by
    intro e e' hee
    have hy : e.1.1.1 = e'.1.1.1 := by rw [← h_loc_2504, ← h_loc_2504, hee]
    obtain ⟨g, hg, -⟩ := A.principal.trans e.1.1.2 e'.1.1.2 trivial (by rw [← e'.1.2, ← e.1.2, hy])
    exact ⟨g, Subtype.ext (Subtype.ext (Prod.ext hy hg))⟩
  obtain ⟨y₀, hy₀⟩ := hC.2.nonempty
  obtain ⟨z₀, hz₀⟩ := A.principal.surj (ι y₀) trivial
  let e₀ : F ⁻¹' C.Ω := ⟨⟨(y₀, z₀), hz₀.symm⟩, hy₀⟩
  have hsurj := covering_image_connected_component hf e₀
  obtain ⟨h, h_le_3732, hh⟩ : ∃ h : A.G, h ≠ 1 ∧ act h e₀ ∈ connectedComponent e₀ := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    have hinj : InjOn f (connectedComponent e₀) := by
      intro e he e' lie_bracket_eq_zero_of_ne hee
      obtain ⟨g, rfl⟩ := hne_105 e e' hee
      by_cases hg : g = 1
      · rw [hg, h_loc_4418]
      · refine absurd ?_ (hcon g hg)
        have h1 : e₀ ∈ connectedComponent e := by
          rw [← connectedComponent_eq he]; exact mem_connectedComponent
        have h2 := h_mem_344 g e e₀ h1
        rwa [← connectedComponent_eq lie_bracket_eq_zero_of_ne] at h2
    obtain ⟨s, hs, pairing_sub_left⟩ := exists_section_of_injective_component hf e₀ hsurj hinj
    have hsy : ∀ b, (s b).1.1.1 = b.1 := fun b => by rw [← h_loc_2504, pairing_sub_left]
    let ι' : Y → A.Z := fun y => if hy : y ∈ C.Ω then (s ⟨y, hy⟩).1.1.2
      else (A.principal.surj (ι y) trivial).choose
    have h_loc_13310 : ∀ y, A.π (ι' y) = ι y := by
      intro y
      by_cases hy : y ∈ C.Ω
      · simp only [ι', hy, ↓reduceDIte]
        rw [← (s ⟨y, hy⟩).1.2, hsy]
      · simp only [ι', hy, ↓reduceDIte]
        exact (A.principal.surj (ι y) trivial).choose_spec
    have hcont : ContinuousOn ι' C.Ω := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : C.Ω.domRestrict ι' = fun b => (s b).1.1.2 := by
        funext b; simp [ι', Set.domRestrict, b.2]
      rw [this]
      exact continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp hs))
    have h_loc_24996 : (fun y => U.p (A.π (ι' y))) = fun y => U.p (ι y) := funext fun y => by rw [h_loc_13310]
    obtain ⟨ξ, hξ⟩ := hA Y C ι' hC hcont (fun y hy => by simpa [h_loc_13310] using hmaps hy)
      (fun i => by simpa [h_loc_13310] using orbit_height i)
    exact hnc ⟨ξ, fun y hy => by rw [← h_loc_13310]; exact hξ y hy⟩
  have hstab : ∀ e, ∃ g : A.G, ∀ a : ℕ, act ((g * h * g⁻¹) ^ a) e ∈ connectedComponent e := by
    intro e
    obtain ⟨q, hq, h_loc_5649⟩ : ∃ q ∈ connectedComponent e₀, f q = f e := by
      have : f e ∈ f '' connectedComponent e₀ := hsurj ▸ mem_univ _
      exact this
    obtain ⟨g, rfl⟩ := hne_105 q e h_loc_5649
    refine ⟨g, fun a => ?_⟩
    have h_loc_12789 : act h q ∈ connectedComponent q := by
      have h1 := h_mem_344 h e₀ q hq
      rwa [← connectedComponent_eq hh, connectedComponent_eq hq] at h1
    have bounded_field_representation_one : act (g * h * g⁻¹) (act g q) ∈ connectedComponent (act g q) := by
      rw [← h_loc_4607, mul_assoc, inv_mul_cancel, mul_one, h_loc_4607]
      exact h_mem_344 g q _ h_loc_12789
    induction a with
    | zero => rw [pow_zero, h_loc_4418]; exact mem_connectedComponent
    | succ a ih =>
      rw [pow_succ', h_loc_4607]
      have := h_mem_344 (g * h * g⁻¹) _ _ ih
      rwa [← connectedComponent_eq bounded_field_representation_one] at this
  have htf : ∀ k, 0 < k → h ^ k ≠ 1 := fun k hk val_151 => h_le_3732 (A.free h k hk val_151)
  have hle_126 : ∀ᶠ j in atTop, ∀ k ∈ Finset.Icc 1 N, h ^ k ∉ A.N j :=
    (Finset.eventually_all _).2 fun k hk =>
      A.residual.2 _ (htf k (Finset.mem_Icc.1 hk).1)
  filter_upwards [hle_126] with j hj z hz
  have h_loc_9611 := v X A j
  have hcov : C.Isc_100 (fiber_product_fst ι (A.proj j)) (A.N j).index :=
    (trace_mul_nilpotent_eq_zero 1 (A.N j).index Y (A.IterateUpperBound j) X C ι (A.proj j) univ hι (mapsTo_univ _ _)
      h_loc_9611.2.2.1.isCoveringMapOn).2 fun t _ => (h_loc_9611.2.1 0 ⟨univ, fun _ => 0, 0⟩).2 t trivial
  have h_loc_5034 := (l.cover 1 Y _ C _ _ hC.1 hcov).1
  have h_loc_14815 := (l.analytic_family_specialization_1 1 _ _ h_loc_5034).2.2.2.2.2.2.2 z hz
  set ξ := C.p z.1.1 with h_arg_10529
  have hξ : MvPolynomial.eval ξ C.Δ ≠ 0 := hC.1.2.1 z.1.1 hz
  have exists_weighted_homogeneous_monic_relation := (l.analytic_family_specialization_1 1 _ _ h_loc_14815.1).2.1 ξ hξ
  have hfin := h_loc_14815.1.2.2.2 ξ
  obtain ⟨w, hw⟩ := Quotient.exists_rep z.1.2
  let e : F ⁻¹' C.Ω := ⟨⟨(z.1.1, w), by rw [z.2, ← hw]; rfl⟩, hz⟩
  obtain ⟨g, hg⟩ := hstab e
  set h' := g * h * g⁻¹
  let Φ : (F ⁻¹' C.Ω) → {q : Y × A.IterateUpperBound j // ι q.1 = A.proj j q.2} :=
    fun e => ⟨(e.1.1.1, Quotient.mk'' e.1.1.2), e.1.2⟩
  have hΦ : Continuous Φ := Continuous.subtype_mk ((continuous_fst.comp
    (continuous_subtype_val.comp continuous_subtype_val)).prodMk (continuous_quot_mk.comp
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))) _
  have h_loc_7179 : Φ e = z := Subtype.ext (Prod.ext rfl hw)
  have himage : Φ '' connectedComponent e ⊆ connectedComponentIn
      (fiber_product_fst ι (A.proj j) ⁻¹' C.Ω) z :=
    (isPreconnected_connectedComponent.image Φ hΦ.continuousOn).subset_connectedComponentIn
      ⟨e, mem_connectedComponent, h_loc_7179⟩ (by rintro _ ⟨e', -, rfl⟩; exact e'.2)
  let homogeneous_system_of_integral_extension : Fin (N + 1) → {q : Y × A.IterateUpperBound j // ι q.1 = A.proj j q.2} :=
    fun a => Φ (act (h' ^ (a : ℕ)) e)
  have h_mem_1423 : range homogeneous_system_of_integral_extension ⊆ ((C.pull (fiber_product_fst ι (A.proj j))).comp z).exists_nearby_value_with_bounded_finset ξ := by
    rintro _ ⟨a, rfl⟩
    exact ⟨himage (mem_image_of_mem _ (hg a)), rfl⟩
  have eva_108 : ∀ a b : ℕ, b < a → a ≤ N → Φ (act (h' ^ a) e) ≠ Φ (act (h' ^ b) e) := by
    intro a b hba haN heq
    obtain ⟨k, rfl⟩ : ∃ k, a = k + b := ⟨a - b, by omega⟩
    have hq : (Quotient.mk'' ((h' ^ (k + b)) • w) : A.IterateUpperBound j) = Quotient.mk'' ((h' ^ b) • w) :=
      congrArg (fun q => q.1.2) heq
    obtain ⟨m, hm⟩ := MulAction.orbitRel_apply.1 (Quotient.eq''.1 hq)
    have hm' : ((m : A.G) * h' ^ b) • w = h' ^ (k + b) • w := by
      rw [← smul_smul, ← Subgroup.smul_def]; exact hm
    have uniform_intermediate_valuation_condition_1 : (m : A.G) = h' ^ k := by
      have huniq := (A.principal.trans w ((h' ^ k * h' ^ b) • w) trivial (A.principal.inv _ _)).unique
        (by rw [hm', pow_add]) rfl
      exact mul_right_cancel huniq
    have hmem : h' ^ k ∈ A.N j := uniform_intermediate_valuation_condition_1 ▸ m.2
    rw [conj_pow] at hmem
    have := (A.residual.1 j).1.conj_mem _ hmem g⁻¹
    simp only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at this
    exact hj k (Finset.mem_Icc.2 ⟨by omega, by omega⟩) this
  have h_inj_31 : Function.Injective homogeneous_system_of_integral_extension := by
    intro a b hab
    rcases lt_trichotomy (a : ℕ) b with hlt | heq | hgt
    · exact absurd hab.symm (eva_108 b a hlt (Nat.lt_succ_iff.1 b.2))
    · exact Fin.ext heq
    · exact absurd hab (eva_108 a b hgt (Nat.lt_succ_iff.1 a.2))
  have hcard : N + 1 ≤ (((C.pull (fiber_product_fst ι (A.proj j))).comp z).exists_nearby_value_with_bounded_finset ξ).ncard := by
    have := Set.ncard_le_ncard h_mem_1423 hfin
    rwa [Set.ncard_range_of_injective h_inj_31, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  exact lt_of_lt_of_le (Nat.lt_succ_self N) (hcard.trans_eq exists_weighted_homogeneous_monic_relation)

end w_arith.PolynomialLinearAlgebra_1.Core

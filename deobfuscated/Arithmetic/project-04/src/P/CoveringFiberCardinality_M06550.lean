import Mathlib

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1.DifferentialIntegration.differential_continuity_condition_2.ContinuousSequence

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

theorem is_open_connected_component_2 {Ω W : Set Z}
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hW : IsOpen W) (h_ne_zero_542 : W ⊆ Ω) (x : Z) : IsOpen (connectedComponentIn W x) := by
  rw [isOpen_iff_mem_nhds]
  intro v wed_100
  have h_le_18 : v ∈ W := connectedComponentIn_subset W x wed_100
  obtain ⟨N, h_loc_12515, hN, h_loc_15339⟩ := hloc v (h_ne_zero_542 h_le_18) W (hW.mem_nhds h_le_18)
  rw [connectedComponentIn_eq wed_100]
  exact Filter.mem_of_superset h_loc_15339 (hN.subset_connectedComponentIn (mem_of_mem_nhds h_loc_15339) h_loc_12515)

theorem covering_fiber_cardinality (f : Y → Z) (Ω : Set Z) (d : ℕ) (h_mem_2487 : IsOpen Ω) (hc : IsConnected Ω)
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hf : IsCoveringMapOn f Ω) (hcard : ∀ x ∈ Ω, (f ⁻¹' {x}).encard = d) (z : Y) (hz : f z ∈ Ω) :
    ∃ e : ℕ, 0 < e ∧ IsCoveringMapOn (f ∘ ((↑) : connectedComponentIn (f ⁻¹' Ω) z → Y)) Ω ∧
      ∀ x ∈ Ω, ((f ∘ ((↑) : connectedComponentIn (f ⁻¹' Ω) z → Y)) ⁻¹' {x}).encard = e := by
  set C := connectedComponentIn (f ⁻¹' Ω) z with hC
  set g : C → Z := f ∘ (↑) with hg
  have h_le_822 : C ⊆ f ⁻¹' Ω := connectedComponentIn_subset _ _
  have mem_bot_of_is_algebraic : Continuous g := continuous_iff_continuousAt.2 fun c =>
    (hf.continuousAt (h_le_822 c.2)).comp continuous_subtype_val.continuousAt
  have key : ∀ x ∈ Ω, ∃ V : Set Z, V ∈ 𝓝 x ∧ IsEvenlyCovered g x (g ⁻¹' {x}) ∧
      ∀ x' ∈ V, (g ⁻¹' {x'}).encard = (g ⁻¹' {x}).encard := by
    intro x hx
    obtain ⟨inst, U, hxU, hU, -, H, hH⟩ := hf x hx
    set V := connectedComponentIn (U ∩ Ω) x
    have hVo : IsOpen V := is_open_connected_component_2 hloc (hU.inter h_mem_2487) inter_subset_right x
    have hxV : x ∈ V := mem_connectedComponentIn ⟨hxU, hx⟩
    have hVU : V ⊆ U ∩ Ω := connectedComponentIn_subset _ _
    have h_loc_13578 : IsPreconnected V := isPreconnected_connectedComponentIn
    let s : (f ⁻¹' {x}) → V → Y := fun j v => (H.symm (⟨v.1, (hVU v.2).1⟩, j)).1
    have h_loc_1552 : ∀ j v, f (s j v) = v.1 := fun j v => by
      have := hH (H.symm (⟨v.1, (hVU v.2).1⟩, j))
      simp only [Homeomorph.apply_symm_apply] at this
      exact this.symm
    have h_loc_21004 : ∀ j v h, (H ⟨s j v, h⟩).2 = j := fun j v h => by
      change (H (H.symm (⟨v.1, (hVU v.2).1⟩, j))).2 = j
      rw [Homeomorph.apply_symm_apply]
    have h_cont_53 : ∀ j, Continuous (s j) := fun j => continuous_subtype_val.comp
      (H.symm.continuous.comp (Continuous.prodMk
        ((continuous_subtype_val).subtype_mk _) continuous_const))
    have h_mem_601 : ∀ j v, s j v ∈ f ⁻¹' Ω := fun j v => by
      simp only [mem_preimage, h_loc_1552]; exact (hVU v.2).2
    have analytic_family_specialization_1 : ∀ j (v w : V), s j v ∈ C → s j w ∈ C := by
      intro j v w wed_100
      have : PreconnectedSpace V := Subtype.preconnectedSpace h_loc_13578
      have hR : IsPreconnected (range (s j)) := isPreconnected_range (h_cont_53 j)
      rw [hC, connectedComponentIn_eq wed_100]
      exact hR.subset_connectedComponentIn (mem_range_self v) (range_subset_iff.2 (h_mem_601 j))
        (mem_range_self w)
    have det_weight_two_submatrix : ∀ (y : Y) (hy : f y ∈ V), s (H ⟨y, (hVU hy).1⟩).2 ⟨f y, hy⟩ = y := by
      intro y hy
      have h1 : H ⟨y, (hVU hy).1⟩ = (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2) :=
        Prod.ext (Subtype.ext (hH _)) rfl
      change (H.symm (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2)).1 = y
      rw [← h1, Homeomorph.symm_apply_apply]
    let J : Set (f ⁻¹' {x}) := {j | s j ⟨x, hxV⟩ ∈ C}
    have blo_104 : ∀ (c : C) (hc : f c.1 ∈ V), (H ⟨c.1, (hVU hc).1⟩).2 ∈ J := fun c hc =>
      analytic_family_specialization_1 _ ⟨f c.1, hc⟩ ⟨x, hxV⟩ (by rw [det_weight_two_submatrix c.1 hc]; exact c.2)
    have : DiscreteTopology J := by have := inst; infer_instance
    let H' : g ⁻¹' V ≃ₜ V × J :=
      { toFun := fun c => (⟨g c.1, c.2⟩, ⟨(H ⟨c.1.1, (hVU c.2).1⟩).2, blo_104 c.1 c.2⟩)
        invFun := fun p => ⟨⟨s p.2.1 p.1, analytic_family_specialization_1 _ ⟨x, hxV⟩ p.1 p.2.2⟩,
          show f (s _ _) ∈ V by rw [h_loc_1552]; exact p.1.2⟩
        left_inv := fun c => Subtype.ext (Subtype.ext (det_weight_two_submatrix c.1.1 c.2))
        right_inv := fun p => by
          refine Prod.ext (Subtype.ext (h_loc_1552 _ _)) (Subtype.ext (h_loc_21004 _ _ _))
        continuous_toFun := by
          refine Continuous.prodMk ((mem_bot_of_is_algebraic.comp continuous_subtype_val).subtype_mk _) ?_
          exact (continuous_snd.comp (H.continuous.comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _
        continuous_invFun := by
          refine ((continuous_subtype_val.comp (H.symm.continuous.comp (Continuous.prodMk
            ((continuous_subtype_val.comp continuous_fst).subtype_mk _)
            (continuous_subtype_val.comp continuous_snd)))).subtype_mk _).subtype_mk _ }
    have exi_115 : IsEvenlyCovered g x J := ⟨inferInstance, V, hxV, hVo, hVo.preimage mem_bot_of_is_algebraic, H', fun _ => rfl⟩
    have h_loc_18314 : ∀ x' (hx' : x' ∈ V), (g ⁻¹' {x'}).encard = (univ : Set J).encard := by
      intro x' hx'
      let φ : J → C := fun j => ⟨s j.1 ⟨x', hx'⟩, analytic_family_specialization_1 _ ⟨x, hxV⟩ ⟨x', hx'⟩ j.2⟩
      have hinj : Function.Injective φ := by
        intro j k hjk
        have h1 := h_loc_21004 j.1 ⟨x', hx'⟩ (by show f (s _ _) ∈ U; rw [h_loc_1552]; exact (hVU hx').1)
        have h2 := h_loc_21004 k.1 ⟨x', hx'⟩ (by show f (s _ _) ∈ U; rw [h_loc_1552]; exact (hVU hx').1)
        have h3 := congrArg Subtype.val hjk
        change s j.1 ⟨x', hx'⟩ = s k.1 ⟨x', hx'⟩ at h3
        apply Subtype.ext
        rw [← h1, ← h2]
        simp only [h3]
      have h_loc_2541 : g ⁻¹' {x'} = φ '' univ := by
        ext c
        simp only [mem_preimage, mem_singleton_iff, image_univ, mem_range]
        constructor
        · intro hc
          change f c.1 = x' at hc
          subst hc
          refine ⟨⟨_, blo_104 c hx'⟩, Subtype.ext ?_⟩
          exact det_weight_two_submatrix c.1 hx'
        · rintro ⟨j, rfl⟩
          exact h_loc_1552 _ _
      rw [h_loc_2541, hinj.injOn.encard_image]
    refine ⟨V, hVo.mem_nhds hxV, exi_115.to_isEvenlyCovered_preimage, fun x' hx' => ?_⟩
    rw [h_loc_18314 x' hx', h_loc_18314 x hxV]
  have : ConnectedSpace Ω := isConnected_iff_connectedSpace.mp hc
  have hlc : IsLocallyConstant fun x : Ω => (g ⁻¹' {x.1}).encard := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨V, hV, -, hVc⟩ := key x.1 x.2
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hV] with x' hx'
    exact hVc x'.1 hx'
  have hzC : z ∈ C := mem_connectedComponentIn hz
  have hconst : ∀ x ∈ Ω, (g ⁻¹' {x}).encard = (g ⁻¹' {f z}).encard := fun x hx =>
    hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨f z, hz⟩
  have hle : (g ⁻¹' {f z}).encard ≤ d := by
    rw [← hcard _ hz]
    exact encard_le_encard_of_injOn (fun c hc => hc) Subtype.val_injective.injOn
  have hpos : (g ⁻¹' {f z}).encard ≠ 0 := by
    rw [Set.encard_ne_zero]
    exact ⟨⟨z, hzC⟩, rfl⟩
  have hfin : (g ⁻¹' {f z}).encard ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  refine ⟨(g ⁻¹' {f z}).encard.toNat, ?_, fun x hx => (key x hx).choose_spec.2.1, fun x hx => ?_⟩
  · rw [← ENat.natCast_lt_natCast, ENat.natCast_toNat hfin]
    exact pos_iff_ne_zero.2 hpos
  · rw [ENat.natCast_toNat hfin]
    exact hconst x hx

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1.DifferentialIntegration.differential_continuity_condition_2.ContinuousSequence

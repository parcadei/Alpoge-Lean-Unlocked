import P.ModelLiftingPrinciples_M55303

namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open CategoryTheory AlgebraicGeometry Module NumberField Height Filter witt_homogeneous_certificate SchemeFamilyOverRationals

namespace BlockNormalForm
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {p : Spec (.of L) ⟶ X} {f : X.functionField} {a b : L}

theorem value_unique (hV : ded_100) (h : has_rational_function_value p f a) (h' : has_rational_function_value p f b) : a = b := by
  obtain ⟨ψ, hψ, -⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  obtain ⟨_, rfl⟩ := (hψ f b).1 h'
  rfl

theorem value_ne_zero_iff_is_unit_at (hV : ded_100) (h : has_rational_function_value p f a) : a ≠ 0 ↔ is_unit_at (combine_projector_height_bounds p) f := by
  obtain ⟨ψ, hψ, h2⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  exact h2 _

theorem exists_value_of_mem_local_ring (h : f ∈ localRing_1 (combine_projector_height_bounds p)) : ∃ a, has_rational_function_value p f a :=
  let ⟨u, hu⟩ := h
  ⟨_, u, hu, rfl⟩

end BlockNormalForm
open BlockNormalForm

theorem arithmetic_geometry_criterion : global_comparison_condition := by
  intro hK Φ 𝒰 E _ K _ e p he
  have : IsLocallyNoetherian Φ.X := LocallyOfFiniteType.isLocallyNoetherian (Φ.π ≫ Φ.b)
  have : CompactSpace Φ.X := QuasiCompact.compactSpace_of_compactSpace (Φ.π ≫ Φ.b)
  have : IsNoetherian Φ.X := {}
  have hV := hK.dedekind_integrality
  obtain ⟨q, h1, h2⟩ := hK.scheme_integrality_condition Φ.X 𝒰 E K e p he
  have heq : ∀ w w', e w = e w' ↔ ∀ᶠ k in 𝒰, w k = w' k := fun w w' => by
    rw [← sub_eq_zero, ← map_sub, he.2]
    simp only [Pi.sub_apply, sub_eq_zero]
  have h3 : ∀ U : Φ.X.Opens, (∀ᶠ k in 𝒰, combine_projector_height_bounds (p k) ∈ U) → combine_projector_height_bounds q ∈ U := fun U hU => by
    obtain ⟨V, hA, hq, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Φ.X.isBasis_affineOpens
      (show combine_projector_height_bounds q ∈ (⊤ : Φ.X.Opens) from trivial)
    have hg : genericPoint Φ.X ∈ V := ((genericPoint_spec Φ.X).mem_open_set_iff V.isOpen).2 ⟨_, trivial, hq⟩
    obtain ⟨s, hs, hf, hc⟩ := (TopologicalSpace.NoetherianSpace.isCompact
      ((U : Set Φ.X) ∩ V)).elim_finite_subcover_image
      (b := {g : Γ(Φ.X, V) | Φ.X.basicOpen g ≤ U}) (fun g _ => (Φ.X.basicOpen g).isOpen) fun x hx => by
        obtain ⟨g, hg, hx'⟩ := IsAffineOpen.exists_basicOpen_le hA ⟨x, hx.1⟩ hx.2
        exact Set.mem_biUnion hg hx'
    obtain ⟨g, hgs, exi_115⟩ := (Ultrafilter.finite_biUnion_mem_iff (f := 𝒰)
      (s := fun g => {k | combine_projector_height_bounds (p k) ∈ Φ.X.basicOpen g}) hf).1 ((hU.and (h1 V hq)).mono fun k hk =>
        let ⟨g, g1, g2⟩ := Set.mem_iUnion₂.1 (hc hk)
        Set.mem_iUnion₂.2 ⟨g, g1, g2⟩)
    have hu := (hK.witt_integrality Φ.X).2.2 V hg g
    obtain ⟨z, hz⟩ := exists_value_of_mem_local_ring (hu _ hq).1
    obtain ⟨w, rfl, hw⟩ := h2 _ z hz
    refine hs hgs ((hu _ hq).2.1 ((value_ne_zero_iff_is_unit_at hV hz).1 fun h0 => ?_))
    obtain ⟨k, hk⟩ := ((hw.and ((he.2 w).1 h0)).and exi_115).exists
    exact (value_ne_zero_iff_is_unit_at hV hk.1.1).2 ((hu _ (Φ.X.basicOpen_le g hk.2)).2.2 hk.2) hk.1.2
  refine ⟨q, fun U => ⟨h1 U, h3 U⟩, fun f w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨w', e1, e2⟩ := h2 f _ h
    exact (e2.and ((heq _ _).1 e1)).mono fun k hk => hk.2 ▸ hk.1
  · obtain ⟨z, hz⟩ := exists_value_of_mem_local_ring (h3 ⟨_, ((hK.witt_integrality Φ.X).1 f).1⟩ (h.mono fun k ⟨a, ha, _⟩ => ⟨a, ha⟩))
    obtain ⟨w', rfl, e2⟩ := h2 f z hz
    rwa [(heq w w').2 ((h.and e2).mono fun k hk => value_unique hV hk.1 hk.2)]

end w_arith.SmoothCurve_1.CyclicInvariantDivisor

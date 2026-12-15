import P.ModelLiftingPrinciples_M55303

namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open CategoryTheory AlgebraicGeometry Module NumberField Height Filter witt_homogeneous_certificate SchemeFamilyOverRationals

theorem number_field_geometry_tests : uniform_growth_condition_5 := by
  intro hK Φ 𝒰 E _ K _ e p he L _ Ω _ ℓ σ ψ q p' q' _ hψ hq hp' hq'
  obtain ⟨V, hA, hV, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Φ.T.isBasis_affineOpens
    (show combine_projector_height_bounds (p' ≫ Φ.π) ∈ (⊤ : Φ.T.Opens) from trivial)
  have hm : ∀ {M : Type} [Field M] (x : Spec (.of M) ⟶ Φ.X), combine_projector_height_bounds (x ≫ Φ.π) ∈ V → combine_projector_height_bounds x ∈ Φ.π ⁻¹ᵁ V := fun x hx => by
    rwa [show combine_projector_height_bounds (x ≫ Φ.π) = Φ.π (combine_projector_height_bounds x) from Scheme.Hom.comp_apply _ _ _] at hx
  have hg : genericPoint Φ.X ∈ Φ.π ⁻¹ᵁ V :=
    ((genericPoint_spec Φ.X).mem_open_set_iff (Φ.π ⁻¹ᵁ V).isOpen).2 ⟨_, trivial, hm p' hV⟩
  have pull : ∀ {M : Type} [Field M] {x : Spec (.of M) ⟶ Φ.X} (g : Γ(Φ.T, V)) z, combine_projector_height_bounds x ∈ Φ.π ⁻¹ᵁ V →
      (has_rational_function_value x (Φ.X.presheaf.germ _ _ hg (Φ.π.appLE V _ le_rfl g)) z ↔ section_has_value (x ≫ Φ.π) g z) :=
    fun g z hx => ((hK.dedekind_integrality _ _ _).2.1 _ hg _ z hx).trans (((hK.homogeneous_scheme_condition _ _ _).1 _).2.2 _ _ _ _ g z hx)
  obtain ⟨φ, hφ⟩ := ((hK.homogeneous_scheme_condition _ V K).1 _).1 hV
  refine ((hK.homogeneous_scheme_condition _ V Ω).2 hA (ψ.comp φ)).unique (fun g => ?_)
    fun g => ((hK.homogeneous_scheme_condition _ V K).1 _).2.1 Ω ψ g _ (((hφ g).1 _).2 rfl)
  obtain ⟨w, hw⟩ := he.1 (φ g)
  have h1 : ∀ᶠ k in 𝒰, section_has_value (q k ≫ Φ.π) g (σ k (w k)) := by
    filter_upwards [(hp'.2 _ w).1 ((pull g _ (hm p' hV)).2 (((hφ g).1 _).2 hw.symm)), (hp'.1 _).1 (hm p' hV)]
      with k h2 h3
    rw [hq]
    exact ((hK.homogeneous_scheme_condition _ V _).1 _).2.1 _ (σ k) g _ ((pull g _ h3).1 h2)
  rw [RingHom.comp_apply, ← hw, hψ]
  exact (pull g _ ((hq'.1 _).2 (h1.mono fun k hk => hm _ hk.1))).1
    ((hq'.2 _ _).2 (h1.mono fun k hk => (pull g _ (hm _ hk.1)).2 hk))

end w_arith.SmoothCurve_1.CyclicInvariantDivisor

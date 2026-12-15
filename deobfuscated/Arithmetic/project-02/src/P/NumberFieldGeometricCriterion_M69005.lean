import P.ArithmeticGeometryCondition_M74193

namespace AbelianSetting_1.SemiAbelianExtension

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial Corollaries_1.LogCotangent_1

theorem number_field_geometric_criterion : arithmetic_geometry_condition_4 := by
  intro ext embeds h_arg_12816 exists_curve_derivation_bound K _ G
  obtain ⟨r, n, ρ, T, X, ψ, hρ, h_loc_84, hψ⟩ := ext K G
  obtain ⟨r', n', ρ', T', φ, o, e, ω, h, h_loc_17569, hφ, h0, hΛ, h_loc_3923⟩ := embeds K r (Fin n) ρ hρ T h_loc_84 G.t X
  obtain ⟨H, span, closed, hH⟩ := h_arg_12816 K r' (Fin n') ρ' h_loc_17569 T' o e h0 ω h hΛ h_loc_3923
  let ψ' : ∀ (R : Type) [CommRing R] [Algebra K R],
      T'.WittCoordinateLift R ≃+ Additive (Over.mk (specMap_1 (algebraMap K R)) ⟶ G.X) := fun R _ _ => (φ R).symm.trans (ψ R)
  have hψ' : ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T'.WittCoordinateLift R),
      (ψ' S (T'.map f P)).toMul.left = specMap_1 (f : R →+* S) ≫ (ψ' R P).toMul.left := by
    intro R S _ _ _ _ f P
    obtain ⟨Q, rfl⟩ := (φ R).surjective P
    simp only [ψ', AddEquiv.trans_apply]
    rw [← hφ, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    exact hψ R S f Q
  obtain ⟨⟨c, hc, h_loc_18213⟩, h_loc_11894⟩ := exists_curve_derivation_bound K G r' (Fin n') ρ' T' ψ' hψ'
  obtain ⟨eL, hme_113⟩ := hH Algebraic_1
  refine ⟨r', n', c, ρ', ω, H, (ψ' Algebraic_1).symm.trans eL, h_loc_17569, span, closed,
    fun o => (hΛ o).trans (hc o).symm, fun P y => ?_, fun X hX => ?_⟩
  · rw [AddEquiv.trans_apply, hme_113, h_loc_18213, AddEquiv.apply_symm_apply]
    rfl
  · obtain ⟨n'', σ, h_le_7544, hσ⟩ := h_loc_11894 X hX
    refine ⟨n'', σ, h_le_7544, fun P => ?_⟩
    have hQ := (hme_113 ((ψ' Algebraic_1).symm (.ofMul P)) _).1
      ⟨(eL ((ψ' Algebraic_1).symm (.ofMul P))).1.rep_nonzero, (eL ((ψ' Algebraic_1).symm (.ofMul P))).1.mk_rep⟩
    have key := hσ _ _ hQ
    rw [AddEquiv.apply_symm_apply] at key
    exact key

end AbelianSetting_1.SemiAbelianExtension

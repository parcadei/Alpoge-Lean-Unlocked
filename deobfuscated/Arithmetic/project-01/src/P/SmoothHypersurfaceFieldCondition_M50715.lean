import P.GaloisEquivariantPlaneData_M89221
import P.FinrankAdjoinLeCardOfGaloisLabels_M57683
set_option autoImplicit false

theorem SmoothHypersurfaces_1.smooth_hypersurface_field_condition : SmoothHypersurfaces_1.degree_filtration_condition := by
  intro K₀ K _ _ _ _ _ h Ω _ _ _ T r rational_box_approximation_of_coordinates
  let : Algebra K₀ Ω := ((algebraMap K Ω).comp (algebraMap K₀ K)).toAlgebra
  have : IsScalarTower K₀ K Ω := .of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure K₀ Ω := .ofAlgebraic K₀ K Ω
  have : Algebra.IsAlgebraic K₀ Ω := IsAlgClosure.isAlgebraic
  obtain ⟨W, h_loc_5420, hW⟩ := SmoothHypersurfaces_1.coordinate_valuation_1.exists_base_coordinates_of_galois_stable_line K₀ K (Ω := Ω)
  obtain ⟨T₀, f₀, h₀⟩ := SmoothHypersurfaces_1.coordinate_valuation_1.exists_nonzero_coeff_expansion K₀ (h_loc_5420.union (rational_box_approximation_of_coordinates.image (algebraMap K Ω)))
  obtain ⟨M₀, _, m⟩ := h Ω T₀ (Module.finrank K₀ K * r) f₀
  obtain ⟨M, fd, l⟩ := SmoothHypersurfaces_1.coordinate_valuation_1.up K₀ K M₀
  refine ⟨M, fd, fun y d u => l y (m y ((SmoothHypersurfaces_1.coordinate_valuation_1.finrank_adjoin_le_card_of_galois_labels K₀ K y).trans (Nat.mul_le_mul_left _ d)) fun O o σ i => ?_)⟩
  obtain ⟨τ, e⟩ := hW O (fun x a => h₀ O o x (.inl a)) σ i
  rw [← e] at i ⊢
  exact u O (fun t a => h₀ O o _ (.inr ⟨t, a, rfl⟩)) τ i

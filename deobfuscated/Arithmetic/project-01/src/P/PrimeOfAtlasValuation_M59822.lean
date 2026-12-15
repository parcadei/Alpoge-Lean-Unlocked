import P.BihomogeneousAtlasHypotheses_M32477
import P.FilteredSpanBound_M78914
import P.ExistsAlgClosedValuationExtension_M35356

set_option autoImplicit false
open MvPolynomial IsLocalRing
namespace ProjectiveVarieties_1.D
theorem prime_of_atlas_valuation : BihomogeneousAtlasHypotheses → specialization_valuation_extension_condition → homogeneous_representatives_mod_ideal := by
  intro o exists_injective_matrix_extension N n d a b K _ _ O I m s
  have h_loc_6023 : exists_nsmul_mem_lattice_span I = I := by
    have e : I = exists_nsmul_mem_lattice_span (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext m.cut
    exact ((congrArg exists_nsmul_mem_lattice_span e).trans (o.sat N K _).2.1).trans e.symm
  obtain ⟨P, p, e, -⟩ := m.integral K (RingHom.id K)
  rw [show map (RingHom.id K) = RingHom.id (is_polynomial_map N K) from RingHom.ext map_id, Ideal.map_id] at e
  obtain ⟨P', p', e', l⟩ := s.integral _ (residue O)
  obtain rfl : P' = exists_nsmul_mem_lattice_span ((I.comap (map O.subtype)).map (map (residue O))) := Ideal.ext e'
  have hc : ∀ h ∈ (I.comap (map O.subtype)).map (map (residue O)), ∀ k, ∃ g ∈ I.comap (map O.subtype), g.IsHomogeneous k ∧ map (residue O) g = homogeneousComponent k h := fun h q k => by
    obtain ⟨g, r, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective _ residue_surjective)).1 q
    refine ⟨_, ?_, homogeneousComponent_isHomogeneous k g, (W.polynomial_differential_condition_11.homogeneous_component_map _ k g).symm⟩
    rw [Ideal.mem_comap, ← W.polynomial_differential_condition_11.homogeneous_component_map]
    exact ((o.exists_bihomogeneous_coordinates N n K I).1 d a b m).2.1 _ r _
  obtain ⟨e₀, h⟩ := uniform_lie_comparison.fil_101 fun h q k => (hc h q k).elim fun g r => r.2.2 ▸ Ideal.mem_map_of_mem _ r.1
  refine ⟨((Ideal.ext e : P = exists_nsmul_mem_lattice_span I).trans h_loc_6023).subst p, p'.comap _, fun i q => X_ne_zero i ((map_X _ i).symm.trans (l _ q ((isHomogeneous_X _ i).map _))), e₀, fun f k q r t => ?_⟩
  obtain ⟨c, f₀, u, v, w⟩ := (exists_injective_matrix_extension N k K O I).2 f r t
  refine ⟨c, f₀, u, fun z => ?_, v⟩
  obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := hc _ (h k q _ z (u.map _)) k
  exact w g g1 g2 (lift_compatibility_of_intertwining.trans (homogeneousComponent_eq_self (u.map _)))
end ProjectiveVarieties_1.D

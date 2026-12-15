import P.MatrixSplittingConditions_M91512
import P.DistLeOfRareResidueError_M37309
set_option autoImplicit false

namespace ProjectiveVarieties_1.F
open MvPolynomial SmoothHypersurfaces_1 ProjectiveVarieties_1.ShafarevichVarieties_2

theorem ring_relation_of_height_transfer : ProperReductionHypotheses → presentation_parameter_condition → HeightTransfer_1 → intermediate_field_valuation_principle → ring_relation_condition := by
  intro o cn tr homogeneous_relation_matrix N n d K _ _ S I cont_diff_at_smul_fderiv_apply cut go v wed_100
  suffices h : ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∃ g, FieldCase_1.Smooth_1 n ((move g I).comap (map O.subtype))) → exists_move_with_fiberwise_prime_comap n O I from
    h _ inferInstance (go v wed_100)
  rintro O exists_monic_division_degree_bound ⟨g₀, s₀⟩
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  have e : I = exists_nsmul_mem_lattice_span (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext cut
  have a : ∀ g, FiberwisePrimePresentation n (move g I) ∧ exists_nsmul_mem_lattice_span (move g I) = move g I ∧ Hom (move g I) := fun g => ⟨((o.exists_bihomogeneous_coordinates N n K I).2 cont_diff_at_smul_fderiv_apply).1 g,
    (o.move N K I g).2.2.2.1.trans (congrArg _ ((congrArg exists_nsmul_mem_lattice_span e).trans ((o.sat N K _).2.1.trans e.symm))), IntegralPolynomial_4.homogeneous_component_mem_move o.subst o.move (W.eventually_zero_of_wronskian_eq_zero.hom cut) g⟩
  obtain ⟨a1, a2, a3⟩ := a g₀
  have p₀ := cn N n K O π _ exists_monic_division_degree_bound ir a1 a2 a3 s₀ _ (IsLocalRing.residue O)
  obtain ⟨g, group_action_of_lie_data, sp⟩ := homogeneous_relation_matrix N n K O π _ exists_monic_division_degree_bound ir a1 a2 a3 s₀ (by rw [← IntegralPolynomial_4.dist_le_of_rare_residue_error ir.maximalIdeal_eq]; exact Ideal.comap_isPrime _ _)
  have s₁ := tr N n K O π _ exists_monic_division_degree_bound ir a1 a2 a3 s₀ g group_action_of_lie_data
  rw [(o.move N K I g₀).2.2.1] at sp s₁
  obtain ⟨evr_100, blm_100, def_100⟩ := a (g₀ * g)
  refine ⟨g₀ * g, fun k _ φ => ⟨_, cn N n K O π _ exists_monic_division_degree_bound ir evr_100 blm_100 def_100 s₁ k φ, fun _ => Iff.rfl, fun f hf h1 => ?_⟩, s₁⟩
  by_cases z : φ π = 0
  · exact IntegralPolynomial_4.polynomial_expression_bound_map_of_monomials ir.maximalIdeal_eq _ o.field sp φ z f hf h1
  have inj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun x h => by_contra fun x0 => by
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible x0 ir
    rw [map_mul, map_pow] at h
    exact mul_ne_zero (u.isUnit.map φ).ne_zero (pow_ne_zero m z) h
  have q : φ = (IsFractionRing.lift inj : K →+* k).comp O.subtype := RingHom.ext fun x => (IsFractionRing.lift_algebraMap inj x).symm
  generalize (IsFractionRing.lift inj : K →+* k) = ψ at q
  rw [q, ← W.eventually_zero_of_wronskian_eq_zero.local_number_field_estimate, (o.closure N K K O O (RingHom.id _) _ fun _ => rfl).1] at hf
  obtain ⟨P, -, h2, h3⟩ := evr_100.integral k ψ
  exact h3 f ((h2 f).2 hf) h1

end ProjectiveVarieties_1.F

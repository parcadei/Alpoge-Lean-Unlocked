import P.ExistsValuationComparisonFamily_M44927

noncomputable section

open MvPolynomial SmoothHypersurfaces_1 ProjectiveVarieties_1.GeneralTypeCase_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J

namespace ProjectiveVarieties_1.G

theorem polynomial_differential_condition_18.fg_of_adjoin_ratios_eq_top {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {x : Fin N → R}
    (h : IntermediateField.adjoin K {w | ∃ i j, w = x i / x j} = ⊤) : (⊤ : IntermediateField K R).FG :=
  h ▸ IntermediateField.fg_adjoin_of_finite ((Set.finite_range fun q : Fin N × Fin N => x q.1 / x q.2).subset
    fun _ ⟨i, j, e⟩ => ⟨(i, j), e.symm⟩)

open half_support_integral special_linear_polynomial_derivative_bound in
theorem field_algebra_condition_of_frame : ValuedPolynomialConditions → CoordinateFrameHypotheses → polynomial_chart_condition_at_point → valuation_polynomial_bound_1 → polynomial_valuation_condition_58 := by
  intro _ opposite_eigenvalues_mul_eq_one coeff_add_2 cr N n r r' K R _ _ _ _ x x' ψ ψ' v v' g ⟨z, D, m, tb, du, m0, weierstrass_invariants_and_torsion_mem, ge⟩ cont_diff_at_smul_fderiv_apply O exists_invariant_of_bounded_degree
  have f := exists_valuation_comparison_family (polynomial_differential_condition_18.fg_of_adjoin_ratios_eq_top v.choose_spec.choose_spec.2.2.2) tb du
  obtain ⟨⟨u, c, h⟩, -⟩ := coeff_add_2 N n K R x z D O v f exists_invariant_of_bounded_degree
  obtain ⟨⟨u', c', -⟩, -⟩ := coeff_add_2 N n K R x' z D O v' f exists_invariant_of_bounded_degree
  obtain ⟨i, hi⟩ := ge O exists_invariant_of_bounded_degree
  have eventually_eq_of_equal_invariants := pow_ne_zero m c.2.1
  have k : O.valuation (eval_complexity_bound D u ^ m) ≤ O.valuation (ψ' i) := ((map_pow _ _ _).trans_le
    (pow_le_pow_left' (cr N n K R x' z D O v' f exists_invariant_of_bounded_degree N r x ψ u' u g c' c.1) m)).trans (hi u' c'.1)
  have i0 : ψ' i ≠ 0 := (Valuation.pos_iff _).1 (((Valuation.pos_iff _).2 eventually_eq_of_equal_invariants).trans_le k)
  obtain ⟨B, e, d, -⟩ := opposite_eigenvalues_mul_eq_one N K R x O (eval_ne_zero_iff_eventually (h m _ (weierstrass_invariants_and_torsion_mem i))) exists_invariant_of_bounded_degree
  obtain ⟨B', e', -, -, le⟩ := opposite_eigenvalues_mul_eq_one r' K R ψ' O (Function.ne_iff.2 ⟨i, i0⟩) exists_invariant_of_bounded_degree
  have a : ∀ j, ψ' j / eval_complexity_bound D u ^ m ∈ B := fun j => by
    have := h m _ (weierstrass_invariants_and_torsion_mem j)
    rwa [← e] at this
  rw [cont_diff_at_smul_fderiv_apply O exists_invariant_of_bounded_degree, ← e, ← e']
  refine (le i i0).2 B d fun j => ?_
  rw [← div_div_div_cancel_right₀ eventually_eq_of_equal_invariants, div_eq_mul_inv]
  exact B.mul_mem (a j) ((d _ (a i)).2 ((dvd_of_locally_bounded_ratio eventually_eq_of_equal_invariants).2 (((exists_monic_division_degree_bound eventually_eq_of_equal_invariants).1 (d _ (a i)).1).antisymm k)))

end ProjectiveVarieties_1.G

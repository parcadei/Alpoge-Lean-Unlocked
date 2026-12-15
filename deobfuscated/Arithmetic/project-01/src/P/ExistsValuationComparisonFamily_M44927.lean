import P.AnalyticGroupCoordinatesAtOne_M68290
import P.ExistsMonicDivisionDegreeBound_M01178

noncomputable section

open MvPolynomial SmoothHypersurfaces_1 ProjectiveVarieties_1.GeneralTypeCase_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J

namespace ProjectiveVarieties_1.G

namespace special_linear_polynomial_derivative_bound

variable {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {x : Fin N → R} {O : ValuationSubring R} {a : R}

theorem eval_ne_zero_iff_eventually (h : a ∈ Local_1 K x O) : x ≠ 0 := by
  obtain ⟨-, -, -, l, -, -, n, -⟩ := h
  exact Function.ne_iff.2 ⟨l, n⟩

theorem exists_column_choice_for_det_product (opposite_eigenvalues_mul_eq_one : CoordinateFrameHypotheses) (o : Over K O) (h : a ∈ Local_1 K x O) : a ∈ O := by
  obtain ⟨B, e, d, -⟩ := opposite_eigenvalues_mul_eq_one N K R x O (eval_ne_zero_iff_eventually h) o
  rw [← e] at h
  exact (d a h).1

theorem exists_valuation_comparison_family {z : Fin n → R} {D : Fin n → Derivation K R R} (fg : (⊤ : IntermediateField K R).FG)
    (tb : IsTranscendenceBasis K z) (du : (Matrix.of fun i j => D i (z j)) = 1) : UniformBounds_1.OrthogonalTripotentDecomposition z D :=
  ⟨fg, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩

end special_linear_polynomial_derivative_bound

open half_support_integral special_linear_polynomial_derivative_bound in
theorem coordinate_bound_of_valued_polynomial : ValuedPolynomialConditions → CoordinateFrameHypotheses → polynomial_chart_condition_at_point → valuation_polynomial_bound_1 := by
  intro o opposite_eigenvalues_mul_eq_one coeff_add_2 N n K R _ _ _ _ x z D O v f exists_invariant_of_bounded_degree N' r x' ψ u u' ⟨z', D', m, tb, du, m0, weierstrass_invariants_and_torsion_mem, ge⟩ ch hu
  have f' := exists_valuation_comparison_family f.fg tb du
  have e := ((o.exists_homogeneous_of_bounded_polynomial K R f.fg (Fin n) z' tb).2 z D f).2 D' f'
  obtain ⟨⟨u₀, c₀, h₀⟩, -⟩ := coeff_add_2 N n K R x z' D' O v f' exists_invariant_of_bounded_degree
  obtain ⟨i, hi⟩ := ge O exists_invariant_of_bounded_degree
  have k : O.valuation (eval_complexity_bound D' u') ^ m ≤ O.valuation (eval_complexity_bound D' u₀) ^ m := (hi u' hu).trans
    (((exists_monic_division_degree_bound (pow_ne_zero m c₀.2.1)).1 (exists_column_choice_for_det_product opposite_eigenvalues_mul_eq_one exists_invariant_of_bounded_degree (h₀ m _ (weierstrass_invariants_and_torsion_mem i)))).trans_eq (map_pow _ _ _))
  refine le_trans ?_ (ch.2.2 u₀ c₀.1)
  rw [e u', e u₀, map_mul, map_mul]
  exact mul_le_mul' le_rfl (coordinate_derivative_of_simple_root m0 k)

end ProjectiveVarieties_1.G

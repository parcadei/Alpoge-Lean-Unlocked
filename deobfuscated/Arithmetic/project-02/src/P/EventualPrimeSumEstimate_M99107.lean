import P.Bounded_M84505

noncomputable section
namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V WithZero SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor separates_subsets
open scoped Classical

namespace FieldAlgebra_1
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed K] [Mie_100 K L] (x : PadicComplexValuation K L)

theorem eval_bind_pow_eq_iterate {f : L} (h : x.1 f ≤ 1) (n : ℕ) : x.ev (f ^ n) = x.ev f ^ n := by
  obtain ⟨φ, e⟩ := x.map_ev
  exact (e (⟨f, h⟩ ^ n)).symm.trans ((map_pow φ _ n).trans (congrArg (· ^ n) (e ⟨f, h⟩)))

theorem derivative_ratio_residue {d : Derivation K L L} (d0 : d ≠ 0) {τ u : L} (hτ : x.valuation_pow_degree_le_of_total_degree_le τ = 1) (hu : x.valuation_pow_degree_le_of_total_degree_le u = 1) :
    x.1 (d τ / d u) ≤ 1 ∧ x.ev (d τ / d u) = x.ev (τ / u) := by
  obtain ⟨u0, map_partial_sum⟩ := order_one_ne_zero_and_val_eq x hu
  obtain ⟨du, h_arg_12091⟩ := valuation_derivative_uniformizer_1 d0 x hu
  have tez_100 : x.1 (τ / u) ≤ 1 := by
    rw [map_div₀, (order_one_ne_zero_and_val_eq x hτ).2, map_partial_sum]
    exact div_self_le_one _
  have e : d τ / d u = τ / u + u * (d (τ / u) / d u) := by
    have : d τ = d (τ / u * u) := by rw [div_mul_cancel₀ _ u0]
    rw [this, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_cancel_right₀ _ du, mul_div_assoc]
  have s : x.1 (u * (d (τ / u) / d u)) < 1 := by
    rw [map_mul]
    refine mul_lt_one_of_lt_of_le ((x.valuation_factor_pos_of_finite u0).1 (by omega)) ?_
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 du)), h_arg_12091]
    exact linear_map_bracket_condition d x tez_100
  rw [e, x.ev_add tez_100 s.le, (x.ev_eq_zero_iff_valuation_lt_one s.le).2 s, add_zero]
  exact ⟨x.1.map_add_le tez_100 s.le, rfl⟩

theorem eventual_prime_sum_estimate {n : ℕ} {A : Fin n → L} {a : Fin n → K} (h : LocalPolynomialReduction x.1.valuationSubring A a) {i : Fin n}
    (hi : ∀ i', x.1.valuationSubring.valuation (A i') ≤ x.1.valuationSubring.valuation (A i)) :
    ∃ μ, x.1 (μ * A i) = 1 ∧ ∀ i', x.1 (μ * A i') ≤ 1 ∧ x.ev (μ * A i') = a i' := by
  obtain ⟨a0, μ, hμ⟩ := h
  have q := x.1.isEquiv_valuation_valuationSubring
  have k : ∀ i', x.1 (μ * A i') ≤ 1 ∧ x.ev (μ * A i') = a i' := fun i' =>
    have := q.lt_one_iff_lt_one.2 (hμ i')
    ⟨valuation_le_one_of_close_constant x this, x.eval_eq_quadratic_remainder this⟩
  obtain ⟨i', h'⟩ := Function.ne_iff.1 a0
  refine ⟨μ, le_antisymm (k i).1 ?_, k⟩
  have : 1 ≤ x.1 (μ * A i') := not_lt.1 fun c => h' ((k i').2.symm.trans ((x.ev_eq_zero_iff_valuation_lt_one c.le).2 c))
  refine this.trans ?_
  rw [map_mul, map_mul]
  exact mul_le_mul' le_rfl ((q _ _).2 (hi i'))

end FieldAlgebra_1
open FieldAlgebra_1

theorem finite_span_bound_of_hypotheses (_h : BoundedSpanHypotheses) : FiniteSpanBounds.absolute_value_comparison_condition_10 := by
  intro K L _ _ _ _ _ _ Φ d S x τ a b hτ ⟨t0, i₀, j₀, hi, hj, e⟩ bounded_relation_complexity_of_section_coordinate norm_leading_coeff_mul_le
  obtain ⟨μ, μ1, hμ⟩ := eventual_prime_sum_estimate x bounded_relation_complexity_of_section_coordinate hi
  obtain ⟨ν, denominator_ne_zero_and_spec, hν⟩ := eventual_prime_sum_estimate x norm_leading_coeff_mul_le hj
  have d0 : d ≠ 0 := fun c => t0 (by simp [c])
  have h_loc_2383 : ν ≠ 0 := fun c => by simp [c] at denominator_ne_zero_and_spec
  rw [← map_pow, ← map_mul] at e
  have e' := x.1.isEquiv_valuation_valuationSubring.eq_iff.2 e
  have one : x.1 (d τ ^ Φ.k * μ / ν) = 1 := by
    have : x.1 (d τ ^ Φ.k * μ / ν) * x.1 (ν * S.B j₀) = 1 := by
      rw [← map_mul, ← mul_assoc, div_mul_cancel₀ _ h_loc_2383, mul_right_comm, map_mul, ← e', ← map_mul, mul_comm, μ1]
    rwa [denominator_ne_zero_and_spec, mul_one] at this
  refine ⟨x.ev (d τ ^ Φ.k * μ / ν), fun c => ((x.ev_eq_zero_iff_valuation_lt_one one.le).1 c).ne one, ?_⟩
  rintro u β hu ⟨i, a0, lie_representation_subquotient⟩
  refine ⟨i, fun j => ⟨_, (lie_representation_subquotient j).2, ?_⟩⟩
  obtain ⟨r, eval_append_rename_right⟩ := derivative_ratio_residue x d0 hτ hu
  have du := (valuation_derivative_uniformizer_1 d0 x hu).1
  have p1 : x.1 (d u ^ Φ.k * S.B j / S.A i * (μ * S.A i)) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' (lie_representation_subquotient j).1 (hμ i).1
  have p2 : x.1 ((d τ / d u) ^ Φ.k) ≤ 1 := by rw [map_pow]; exact pow_le_one' r _
  rw [← (hν j).2, ← (hμ i).2, ← eval_append_rename_right, ← eval_bind_pow_eq_iterate x r, ← x.ev_mul_congr one.le (hν j).1, ← x.ev_mul_congr (lie_representation_subquotient j).1 (hμ i).1,
    ← x.ev_mul_congr p1 p2]
  congr 1
  rw [div_pow]
  field_simp

end w_arith.UniformTestBounds.FiniteSpanBounds

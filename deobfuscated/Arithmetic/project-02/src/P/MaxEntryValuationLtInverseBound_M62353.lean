import P.PowMulMemOfSpanMulLe_M44538

noncomputable section
namespace w_arith.UniformTestBounds.separates_subsets
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor
open ValuedFieldGeometry

namespace IntermediateFieldValuation

theorem eventual_prime_sum_estimate {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K] {C : SmoothCurve_1 K} (i : C.X ⟶ X) (x : C.FieldValuedPoint)
    {O : ValuationSubring C.field} (hO : O.toSubring = localRing_1 x.exists_balanced_affine_rescaling) {n' : ℕ} {s : Fin n' → X.functionField}
    {a : Fin n' → K} {A A₀ : Fin n' → C.field} (ha : rational_functions_take_values (x.1 ≫ i) s a) (h₀ : rational_functions_take_values (generic_point_morphism C.X ≫ i) s A₀)
    (c : C.field) (hc : ∀ j, A₀ j = c * A j) : LocalPolynomialReduction O A a := by
  obtain ⟨a0, u, hu⟩ := ha
  have ex : ∀ j, ∃ α : C.field, has_rational_function_value (generic_point_morphism C.X ≫ i) (u * s j) α ∧ has_rational_function_value x.1 α (a j) := fun j => by
    have e : combine_projector_height_bounds (x.1 ≫ i) = i x.exists_balanced_affine_rescaling := Scheme.Hom.comp_apply _ _ _
    have m : u * s j ∈ localRing_1 (i x.exists_balanced_affine_rescaling) := e ▸ pow_mul_mem_of_span_mul_le (q := x.1 ≫ i) (hu j)
    obtain ⟨α, h1, -, -, h2⟩ := (bound_index.log_data C.X X i).2 x.exists_balanced_affine_rescaling _ m
    exact ⟨α, h1, (h2 K x.1 _ rfl).1 (hu j)⟩
  choose α hα wed_100 using ex
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 a0
  have n : α j₀ ≠ 0 := ((lattice_condition_mul_vec_iff (wed_100 j₀)).1 hj).1
  obtain ⟨l, hl⟩ := (bound_index.scheme_integrality_1 X C.field n' _ s).2 A₀ α h₀ ⟨Function.ne_iff.2 ⟨j₀, n⟩, u, hα⟩
  refine ⟨a0, l.1 * c, fun j => ?_⟩
  have e : l.1 * c * A j = α j := by rw [hl, mul_assoc, ← hc, Pi.smul_apply, Units.smul_def, smul_eq_mul]
  rw [e]
  exact ((bound_index.frobenius_lift_approximation K C _ O hO).1 _).1 (((bound_index.witt_field_condition K C).2.2 x _ _).1 (wed_100 j))

theorem max_101 {K L : Type} [Field K] [Field L] [Algebra K L] {Φ : MarkedFamilyRationalFunctions} {d : Derivation K L L} (S : RelativeDifferentialPointData Φ d) :
    (∃ A₀ c, rational_functions_take_values S.q Φ.s A₀ ∧ ∀ i, A₀ i = c * S.A i) ∧ ∃ B₀ c, rational_functions_take_values S.q Φ.r B₀ ∧ ∀ j, B₀ j = c * S.B j := by
  obtain ⟨f, hf, e, he, map_partial_sum⟩ := S.smooth
  obtain ⟨u, hs, hr⟩ := Φ.presentation (combine_projector_height_bounds S.q)
  obtain ⟨α, hα, i₀, hi⟩ := valuation_comparison_of_linear_forms hs
  obtain ⟨β, hβ, j₀, hj⟩ := valuation_comparison_of_linear_forms hr
  obtain ⟨f', hf'⟩ := ex hf
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := ex map_partial_sum.2.1
  have is_unit_det_of_mem_group := ((scheme_theoretic_result bound_index Φ.toEtaleMarkedSchemeFamily).2.2 _).2.2 S.off
  obtain ⟨g', hg'⟩ := ex is_unit_det_of_mem_group.2.1
  have e0 := (lattice_condition_mul_vec_iff lie_bracket_eq_zero_of_ne).2 map_partial_sum
  have symmetric_shear_conjugation := (lattice_condition_mul_vec_iff hg').2 is_unit_det_of_mem_group
  have key : ∀ i j, S.A i * ((e' * g') ^ Φ.k * β j) = d f' ^ Φ.k * α i * S.B j := fun i j => by
    refine S.cross u f _ f' _ _ i j he hf' (hα i) ?_
    convert mul (pow (mul lie_bracket_eq_zero_of_ne hg') Φ.k) (hβ j) using 1
    have := is_unit_det_of_mem_group.1
    simp only [EtaleMarkedSchemeFamily.log_abs_eq_neg_weight_mul_ord, mul_pow, div_pow]
    field_simp
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.1 S.a_ne_zero_1
  replace hi₁ : S.A i₁ ≠ 0 := hi₁
  have n : d f' ^ Φ.k * α i₁ * S.B j₀ ≠ 0 :=
    key i₁ j₀ ▸ mul_ne_zero hi₁ (mul_ne_zero (pow_ne_zero _ (mul_ne_zero e0 symmetric_shear_conjugation)) hj)
  have n1 := left_ne_zero_of_mul (left_ne_zero_of_mul n)
  have power_growth_estimate_of_le_pow := right_ne_zero_of_mul n
  refine ⟨⟨α, (e' * g') ^ Φ.k * β j₀ / (d f' ^ Φ.k * S.B j₀), ⟨Function.ne_iff.2 ⟨i₀, hi⟩, u, hα⟩, fun i => ?_⟩,
    β, d f' ^ Φ.k * α i₁ / (S.A i₁ * (e' * g') ^ Φ.k), ⟨Function.ne_iff.2 ⟨j₀, hj⟩, _, hβ⟩, fun j => ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero n1 power_growth_estimate_of_le_pow)]
    linear_combination (key i j₀).symm
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hi₁ (pow_ne_zero _ (mul_ne_zero e0 symmetric_shear_conjugation)))]
    linear_combination key i₁ j

end IntermediateFieldValuation
open IntermediateFieldValuation

theorem valuation_compatibility_consequence (_h : FieldValuationCompatibility) : number_field_valuation_condition_3 := by
  intro Φ K _ _ φ x d S O a b hq hO ha hb
  obtain ⟨⟨A₀, c, h1, h2⟩, B₀, c', h3, h4⟩ := max_101 S
  rw [hq] at h1 h3
  exact ⟨eventual_prime_sum_estimate φ.i x hO ha h1 c h2, eventual_prime_sum_estimate φ.i x hO hb h3 c' h4⟩

end w_arith.UniformTestBounds.separates_subsets

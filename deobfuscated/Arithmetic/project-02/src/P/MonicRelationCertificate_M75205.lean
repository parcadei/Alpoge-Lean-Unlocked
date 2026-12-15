module
public import P.RegularValuationLift_M09498
public import P.ValuationConditionOfPrimeWindow_M90689
public import P.ReductionAevalAeval_M91775
public import P.ValuationPolynomialLeOfPow_M65820
public import P.TraceEqRemainderCoeff_M72385

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1
open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial prime_poly_ring IntermediateField
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (prime_poly_ring p k) A] [CharP K p] [IsAlgClosed k] [Mie_100 k K]

variable {M : LocalReductionData p k K A} {E : α → A}

omit [CharP K p] [IsAlgClosed k] [Mie_100 k K] in
structure BivariateFractionData.MonicRelationCertificate (D : BivariateFractionData p k) (c c' : BivariatePolynomialData M E) : Prop where
  kernel_eq_sum : D.G = c.G
  energy_gap_le_perturbed_norm_sq : PlaneFunctionFieldPresentation (M.red c.x) (M.red c.y) (polynomial_condition_of_prime_lift c.G)
  mul_den : c'.x * aevalAeval c.x c.y D.den = aevalAeval c.x c.y D.num
  monic : D.m.Monic
  ne_zero : D.n ≠ 0
  exists_integer_of_power_basis_exists_root : D.m ∣ 1 - D.a * D.n
  good : ∀ P : PadicComplexValuation k K, P.1 (M.red c.x) ≤ 1 → P.1 (aeval (M.red c.x) D.n) = 1 → c.Num_100 P
  window_of_bad_reduction : ∀ P : PadicComplexValuation k K, ¬(P.1 (M.red c.x) ≤ 1 ∧ P.1 (aeval (M.red c.x) D.n) = 1) → c'.Num_100 P
  wronskian : aevalAeval (M.red c.x) (M.red c.y)
    (scalar_extension_ternary (polynomial_condition_of_prime_lift D.G) (polynomial_condition_of_prime_lift D.den) (polynomial_condition_of_prime_lift D.num) * D.U) = aeval (M.red c.x) (D.n * D.m)

theorem RegularValuationLift.bounded_degree_rational_derivative_relation (F : RegularValuationLift M E) (hx : valuation_tuple_condition k M.exists_valuation_adapted_coordinates) {D : BivariateFractionData p k}
    {c c' : BivariatePolynomialData M E} (hD : D.MonicRelationCertificate c c') {h : K} (hh : h ∈ power_span_1 k M.exists_valuation_adapted_coordinates (p + 1)) {B : k[X][Y]} {r : ℕ}
    (hr : r ≤ 2 * p) (hB : h / rat_func_derivation k M.exists_valuation_adapted_coordinates (M.red c.x) ^ (p + 1) * aeval (M.red c.x) D.n ^ r =
      aevalAeval (M.red c.x) (M.red c.y) B) : F.valuation_coefficient h = D.value_1 B r := by
  classical
  set x := M.red c.x
  set y := M.red c.y
  have hxt : Transcendental k x := hD.energy_gap_le_perturbed_norm_sq.transcendental
  have eva_108 : ∀ q : k[X], q ≠ 0 → aeval x q ≠ 0 := fun q hq h0 => hq (transcendental_iff.mp hxt q h0)
  have hnx : aeval x D.n ≠ 0 := eva_108 _ hD.ne_zero
  have h_le_8669 : aeval x D.m ≠ 0 := eva_108 _ hD.monic.ne_zero
  have hx0 : x ≠ 0 := fun h0 => hxt (h0 ▸ isAlgebraic_zero)
  obtain ⟨φ, hφ⟩ := c.exists_lift_vanishing_at_point
  obtain ⟨φ', hφ'⟩ := c'.exists_lift_vanishing_at_point
  let ψ : PadicComplexValuation k K → M.Lift := fun P => if P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1 then φ else φ'
  have hψ : ∀ P, M.plane_parametrization_condition E P (ψ P) := fun P => by
    by_cases hP : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · simp only [ψ, hP, and_self, ite_true]
      exact (hD.good P hP.1 hP.2).plane_parametrization_of_vanishing (by rw [hφ, map_zero]; exact zero_le)
    · simp only [ψ, hP, ite_false]
      exact (hD.window_of_bad_reduction P hP).plane_parametrization_of_vanishing (by rw [hφ', map_zero]; exact zero_le)
  have hc : ∀ P, M.relative_derivation_value_attainment E P := fun P => by
    by_cases hP : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · exact (hD.good P hP.1 hP.2).valuation_condition_of_prime_window hx
    · exact (hD.window_of_bad_reduction P hP).valuation_condition_of_prime_window hx
  have hfin : {P | (ψ P).compare_local_measure_profiles c.x ≠ 0}.Finite := by
    refine ((finite_valuation_ne_one (k := k) hx0).union (finite_valuation_ne_one (k := k) hnx)).subset fun P hP => ?_
    by_cases h1 : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · exact absurd (by simp only [ψ, h1, and_self, ite_true, hφ]) hP
    · by_cases h2 : P.1 x = 1
      · exact Or.inr fun h3 => h1 ⟨h2.le, h3⟩
      · exact Or.inl h2
  rw [F.power_span_valuation_bound hx hc hh c.valuation_growth_of_transcendental hψ hfin]
  set g := h / rat_func_derivation k M.exists_valuation_adapted_coordinates x ^ (p + 1) * φ'.compare_local_measure_profiles c.x
  have hoff : ((h / rat_func_derivation k M.exists_valuation_adapted_coordinates x ^ (p + 1)) • fun P => (ψ P).compare_local_measure_profiles c.x) = valuation_parameter_function x (aeval x D.n) g := by
    funext P
    simp only [Pi.smul_apply, smul_eq_mul, valuation_parameter_function, ψ]
    split_ifs <;> first | rfl | simp [hφ]
  rw [hoff]
  obtain ⟨q, hq⟩ := hD.exists_integer_of_power_basis_exists_root
  have hab : D.a * D.n + q * D.m = 1 := by linear_combination (-1 : k[X]) * hq
  have height_linear_forms_le := lift_rational_evaluation_compatibility (M := M) (rat_func_derivation_self_1 hx) ((parameter_iff_derivation_ne_zero hx).1 c.valuation_growth_of_transcendental)
    c.aeval_eq_zero hD.mul_den hφ'
  rw [← hD.kernel_eq_sum] at height_linear_forms_le
  have hw := hD.wronskian
  simp only [map_mul] at hw
  have hW : (aevalAeval x y (scalar_extension_ternary (polynomial_condition_of_prime_lift D.G) (polynomial_condition_of_prime_lift D.den) (polynomial_condition_of_prime_lift D.num)) *
      aevalAeval x y D.U) ^ p = (aeval x D.n * aeval x D.m) ^ p := by rw [hw]
  have hlo_102 : g * aeval x D.n ^ (r + p) * aeval x D.m ^ p =
      -aevalAeval x y (B * rational_substitution_poly D.G D.num D.den * D.U ^ p) := by
    simp only [map_mul, map_pow]
    linear_combination (φ'.compare_local_measure_profiles c.x * (aeval x D.n * aeval x D.m) ^ p) * hB -
      (aevalAeval x y B * φ'.compare_local_measure_profiles c.x) * hW + (aevalAeval x y B * aevalAeval x y D.U ^ p) * height_linear_forms_le
  have hg : ∀ P : PadicComplexValuation k K, P.1 x ≤ 1 → P.1 (g * aeval x D.n ^ (r + p) * aeval x D.m ^ p) ≤ 1 := fun P hP => by
    rw [hlo_102, Valuation.map_neg]
    exact bivariate_evaluation_valuation_le_one P hP (valuation_le_one_of_monic P (monic_prime_lift c.monic) c.valuation_bound_of_cusp_coeffs hP) _
  rw [valuation_polynomial_le_of_pow c.valuation_growth_of_transcendental hab (by omega) hg]
  have spe_100 : aeval x D.n ^ (3 * p) = aeval x D.n ^ (2 * p - r) * aeval x D.n ^ (r + p) := by
    rw [← pow_add]; congr 1; omega
  have hfm : aeval x (D.a * D.n) ^ (3 * p) * g * aeval x D.m ^ p = -aevalAeval x y (D.exists_cleared_numerator B r) := by
    simp only [BivariateFractionData.exists_cleared_numerator, map_mul, map_pow, aevalAeval_C] at hlo_102 ⊢
    linear_combination (aeval x D.a ^ (3 * p) * aeval x D.n ^ (2 * p - r)) * hlo_102 +
      (aeval x D.a ^ (3 * p) * g * aeval x D.m ^ p) * spe_100
  have h_loc_20923 : PlaneFunctionFieldPresentation x y (polynomial_condition_of_prime_lift D.G) := hD.kernel_eq_sum ▸ hD.energy_gap_le_perturbed_norm_sq
  set ξ := IntermediateField.AdjoinSimple.gen k x
  have hξ : ∀ q : k[X], algebraMap k⟮x⟯ K (aeval ξ q) = aeval x q := fun q => by
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]
  have h_ne_zero_1072 : aeval ξ D.m ≠ 0 := fun h0 => h_le_8669 (by rw [← hξ, h0, map_zero])
  have hf : aeval x (D.a * D.n) ^ (3 * p) * g = algebraMap k⟮x⟯ K ((aeval ξ D.m ^ p)⁻¹) *
      aevalAeval x y (-D.exists_cleared_numerator B r) := by
    rw [map_inv₀, map_pow, hξ, map_neg, ← hfm]
    field_simp
  have trace_bound_of_entry_bounds : Algebra.trace k⟮x⟯ K (aeval x (D.a * D.n) ^ (3 * p) * g) =
      aeval ξ (-((D.exists_cleared_numerator B r * derivative (polynomial_condition_of_prime_lift D.G)) %ₘ polynomial_condition_of_prime_lift D.G).coeff
        ((polynomial_condition_of_prime_lift D.G).natDegree - 1)) / aeval ξ (D.m ^ p) := by
    rw [hf, ← Algebra.smul_def, LinearMap.map_smul, h_loc_20923.trace_eq_remainder_coeff_1 c.valuation_growth_of_transcendental, smul_eq_mul, neg_mul,
      neg_modByMonic, coeff_neg, map_pow, div_eq_inv_mul]
  rw [local_derivative_value_eq_neg_remainder_coeff c.valuation_growth_of_transcendental (hD.monic.pow p) trace_bound_of_entry_bounds, neg_modByMonic, coeff_neg, neg_neg]
  rfl

end w_arith.scalar_extension_condition_1

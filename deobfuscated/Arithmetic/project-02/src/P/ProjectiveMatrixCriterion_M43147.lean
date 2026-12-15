import P.ModelLiftingPrinciples_M49747
import P.LaurentDerivativeCoeff_M06605
import P.LaurentSeriesConditionPow_M13386
import P.ExistsSimultaneousValuationWitness_M72351

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w_arith.PolynomialLinearAlgebra_1.DifferentialExactness
open Genus_1 Genus_1.OppositeUnipotentFactorization

private def laurent_scalar_extension (F E : Type) [Field F] [Field E] [Algebra F E] : F⸨X⸩ →+* E⸨X⸩ where
  toFun y := y.map (algebraMap F E)
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul ((algebraMap F E : F →+* E) : F →ₙ+* E)
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

private theorem laurent_derivative_map {F E : Type} [Field F] [Field E] [Algebra F E] (y : F⸨X⸩) :
    LaurentSeries.derivative E (y.map (algebraMap F E)) = (LaurentSeries.derivative F y).map (algebraMap F E) := by
  ext n; simp

private theorem regular_product_coefficients {E : Type} [Field E] {x y : E⸨X⸩} (hx : ∀ n < 0, x.coeff n = 0)
    (hy : ∀ n < 0, y.coeff n = 0) : (∀ n < 0, (x * y).coeff n = 0) ∧ (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  by_cases hy0 : y = 0
  · subst hy0; simp
  have hxo : 0 ≤ x.order := by
    by_contra h
    exact HahnSeries.leadingCoeff_ne_zero.mpr hx0 (by rw [HahnSeries.leadingCoeff_eq]; exact hx _ (not_le.mp h))
  have hyo : 0 ≤ y.order := by
    by_contra h
    exact HahnSeries.leadingCoeff_ne_zero.mpr hy0 (by rw [HahnSeries.leadingCoeff_eq]; exact hy _ (not_le.mp h))
  have hmo := HahnSeries.order_mul hx0 hy0
  refine ⟨fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [hmo]; omega), ?_⟩
  rcases hxo.lt_or_eq with h | h
  · rw [HahnSeries.coeff_eq_zero_of_lt_order h, zero_mul]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hmo]; omega)
  rcases hyo.lt_or_eq with h' | h'
  · rw [HahnSeries.coeff_eq_zero_of_lt_order h', mul_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hmo]; omega)
  have hc := HahnSeries.coeff_mul_order_add_order x y
  rw [← h, ← h', add_zero, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ← h, ← h'] at hc
  exact hc

private theorem laurent_condition_of_order_leading_coeff {E : Type} [Field E] {k : ℕ} {y : E⸨X⸩} (ho : y.order = -(k : ℤ))
    (hl : y.leadingCoeff = 1) : laurent_series_condition k y := by
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hn)⟩
  rw [← ho, ← HahnSeries.leadingCoeff_eq, hl]

private theorem mem_adjoin_of_mem_span {E : Type} [Field E] {s : Set E⸨X⸩} {f : E⸨X⸩}
    (h : f ∈ Submodule.span E s) : f ∈ Algebra.adjoin E s := by
  induction h using Submodule.span_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact smul_mem_subalgebra _ a hx

theorem projective_matrix_criterion : archimedean_height_bound_1 := by
  intro cells F E _ _ _ g A v ι μ hg hA hD
  obtain ⟨hμ, hι, hk⟩ := hD
  obtain ⟨Φ, hΦ, h_arg_9972, C, hC, h_arg_7056⟩ := ring_lift_compatible.SubmoduleGenerators.laurent_embedding_preserves_initial_term cells hA ι (Units.mk0 μ hμ) hι
  have hlo_136 : ∀ f ∈ Submodule.span E (Set.range ι), f ∈ Algebra.adjoin E (Set.range ι) :=
    fun f hf => mem_adjoin_of_mem_span hf
  obtain ⟨y, hyA, hyo, uniform_points_of_field_descent, hyv⟩ := hk (2 * g) ⟨le_refl _, by omega⟩
  obtain ⟨z, h_analytic_18, h_ne_208, h_le_1280, bounded_specialize_integer_variables⟩ := hk (2 * g + 1) ⟨by omega, by omega⟩
  have h_loc_22616 : laurent_series_condition (2 * g) y := laurent_condition_of_order_leading_coeff hyo uniform_points_of_field_descent
  have h_le_1494 : laurent_series_condition (2 * g + 1) z := laurent_condition_of_order_leading_coeff (by rw [h_ne_208]) h_le_1280
  have h_mem_427 : y ∈ Algebra.adjoin E (Set.range ι) := hlo_136 y hyA
  have h_loc_18646 : z ∈ Algebra.adjoin E (Set.range ι) := hlo_136 z h_analytic_18
  set J := LaurentSeries.derivative E (Φ (single 1 1)) with blo_104
  refine ⟨(Φ : E⸨X⸩ →+* E⸨X⸩).comp (laurent_scalar_extension F E), J, y, z, fun a => h_arg_9972 a, fun f => ?_, fun m f hf => ?_,
    ⟨h_mem_427, h_loc_18646, h_loc_22616, h_le_1494, hyv, bounded_specialize_integer_variables, ring_lift_compatible.Birational_1.laurent_series_product_condition cells.specializes_to_endomorphism_polynomial.polynomial_linear_independence hg C hC h_arg_7056
      h_mem_427 h_loc_18646 h_loc_22616 h_le_1494⟩⟩
  · show LaurentSeries.derivative E (Φ (f.map (algebraMap F E))) = Φ ((LaurentSeries.derivative F f).map _) * J
    rw [ring_lift_compatible.intermediate_integrality_condition.laurent_derivative_chain_rule hΦ, laurent_derivative_map]
  · have hf' : ∀ n < 0, (f.map (algebraMap F E)).coeff n = 0 := fun n hn => by simp [hf n hn]
    obtain ⟨h_loc_14350, h_mem_2389⟩ := hΦ 0 _ hf'
    have hX : ∀ n < (1 : ℤ), (single 1 (1 : E) : E⸨X⸩).coeff n = 0 := fun n hn => by
      simp [show n ≠ 1 by omega]
    obtain ⟨hX1, hX2⟩ := hΦ 1 _ hX
    have h_mem_999 : ∀ n, J.coeff n = ((n + 1 : ℤ) : E) * (Φ (single 1 1)).coeff (n + 1) := fun n => by
      rw [blo_104, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right, zsmul_eq_mul]
      simp only [Nat.cast_one]
    have h_lt_161 : ∀ n < 0, J.coeff n = 0 := fun n hn => by rw [h_mem_999, hX1 _ (by omega), mul_zero]
    have h_loc_16021 : J.coeff 0 = μ := by
      rw [h_mem_999, zero_add, hX2]; simp
    have ten_101 : ∀ k : ℕ, (∀ n < 0, (J ^ k).coeff n = 0) ∧ (J ^ k).coeff 0 = μ ^ k := by
      intro k
      induction k with
      | zero => exact ⟨fun n hn => by simp [HahnSeries.coeff_one, show n ≠ 0 by omega], by simp [HahnSeries.coeff_one]⟩
      | succ k ih =>
        obtain ⟨h1, h2⟩ := regular_product_coefficients ih.1 h_lt_161
        exact ⟨by rw [pow_succ]; exact h1, by rw [pow_succ, h2, ih.2, h_loc_16021, pow_succ]⟩
    obtain ⟨h1, h2⟩ := regular_product_coefficients h_loc_14350 (ten_101 m).1
    refine ⟨h1, ?_⟩
    show (Φ (f.map (algebraMap F E)) * J ^ m).coeff 0 = _
    rw [h2, h_mem_2389, (ten_101 m).2]
    simp [mul_comm]

end w_arith.PolynomialLinearAlgebra_1.DifferentialExactness

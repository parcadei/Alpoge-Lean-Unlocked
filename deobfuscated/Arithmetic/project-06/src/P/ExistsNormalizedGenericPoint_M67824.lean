import P.IntegerLogSizeInfinitePlaceLaws_M20832

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 inv_forty_mul_sixth_power exists_integral_lift_of_integer trace_projected_ad_mul_ad diagonal_homeomorph level_operator_weight augmented_variable_weight transform_filtered_polynomial determinant_equations_of_special_linear polynomial_size_bound_of_real_parameter)

namespace PolynomialHeights_2

section Hom
variable {ι : Type} {s : ℕ}

theorem aeval_weighted_monomial_1 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (x : ι → A) (T : A)
    (w : ι → ℕ) (a : ι →₀ ℕ) (c : R) :
    aeval (fun i => x i * T ^ w i) (monomial a c) = aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem weighted_homogenization_identity {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    weighted_homogenization (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X (aeval_sum_eq_zero_iff : augmented_variable_index ι Unit s) ^ (E - Finsupp.weight w a) := by
  unfold weighted_homogenization
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem eval_weighted_homogenization {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (x : augmented_variable_index ι Unit s → A) (y : ι → A) (hx : ∀ i, x (Sum.inl i) = y i * x aeval_sum_eq_zero_iff ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (weighted_homogenization (s := s) w E U) = x aeval_sum_eq_zero_iff ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x aeval_sum_eq_zero_iff ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [weighted_homogenization_identity, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aeval_weighted_monomial_1, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

omit [NumberField F] in
theorem aeval_power_series_coe (z : ι → 𝓞 F) (U : MvPolynomial ι (𝓞 F)) :
    aeval (fun i => (z i : F)) U = ((eval z U : 𝓞 F) : F) := by
  have h := aeval_algebraMap_apply F z U
  rw [← coe_aeval_eq_eval]
  exact h

def exi_109 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : augmented_variable_index ι Unit s → F :=
  fun l => (augmented_coordinates n k q J z u c l : F) / (q : F) ^ augmented_exponents n k q J τ z u l

theorem exists_normalized_arithmetic_point (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    exi_109 (s := s) n k q J τ z u c aeval_sum_eq_zero_iff = 1 / (q : F) ^ polynomial_size_bound_of_real_parameter n k q J := by
  simp [exi_109, augmented_coordinates, augmented_exponents, aeval_sum_eq_zero_iff]

theorem normalized_point_coordinate (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) (l : ι) :
    exi_109 (s := s) n k q J τ z u c (Sum.inl l) =
      (z l : F) * exi_109 (s := s) n k q J τ z u c aeval_sum_eq_zero_iff ^ exists_integral_lift_of_integer n k τ l := by
  rw [exists_normalized_arithmetic_point, div_pow, one_pow, mul_one_div, ← pow_mul]
  rfl

theorem normalized_point_annihilates_relations {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    {ρ : κ → MvPolynomial ι (𝓞 F)} (hρ : ∀ i, eval z (ρ i) = 0) (i : κ) :
    aeval (exi_109 (s := s) n k q J τ z u c) (weighted_homogenization (s := s) (exists_integral_lift_of_integer n k τ) (weighted_polynomial_index n k τ ρ i) (ρ i)) = 0 := by
  have hE : ∀ a ∈ (ρ i).support, Finsupp.weight (exists_integral_lift_of_integer n k τ) a ≤ weighted_polynomial_index n k τ ρ i := fun a ha =>
    Finset.le_sup (f := fun a => Finsupp.weight (exists_integral_lift_of_integer n k τ) a) ha
  rw [eval_weighted_homogenization (exists_integral_lift_of_integer n k τ) (weighted_polynomial_index n k τ ρ i) (ρ i) _ (fun l => (z l : F)) (normalized_point_coordinate n k q J τ z u c) hE,
    aeval_power_series_coe, hρ i]
  simp

theorem eval_normalized_point_numerator {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (exi_109 (s := s) n k q J τ z u c)
      (X (Sum.inl (u j)) - X (augmented_variable j () 0) * X (augmented_variable j () 1) : MvPolynomial (augmented_variable_index ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_mul, aeval_X, aeval_X, aeval_X]
  simp [exi_109, augmented_coordinates, augmented_exponents, augmented_variable]
  field_simp
  ring

theorem eval_normalized_point_denominator {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (exi_109 (s := s) n k q J τ z u c)
      (X (augmented_variable j () 2) * X aeval_sum_eq_zero_iff + X (augmented_variable j () 3) * X (augmented_variable j () 0) - 1 : MvPolynomial (augmented_variable_index ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one, exists_normalized_arithmetic_point]
  simp [exi_109, augmented_coordinates, augmented_exponents, augmented_variable]
  field_simp
  ring

end Field

end PolynomialHeights_2

open PolynomialHeights_2 in
theorem number_field_evaluation_bound : comparison_family_condition := by
  intro F _ _ ι κ n s k J z ρ u τ q c hq hρ
  have tan_101 : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun i => ?_, fun j hj => ?_⟩
  · change aeval (exi_109 n k q J τ z u c) (relativeLogHeight_1 n k τ (weighted_polynomial_index n k τ ρ) ρ u i) = 0
    rcases i with i | ⟨⟨j, f⟩, a⟩
    · exact normalized_point_annihilates_relations hρ i
    · cases f
      fin_cases a
      · exact eval_normalized_point_numerator tan_101 j
      · exact eval_normalized_point_denominator tan_101 j
  · simp only [block_coordinate_index_1, determinant_equations_of_special_linear, hj, ↓reduceDIte]
    rfl

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

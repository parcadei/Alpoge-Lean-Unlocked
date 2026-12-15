import P.InvProductPosAndLeInvMulPow_M84763
import P.GaloisExtensionCondition_M27534

noncomputable section

open NumberField Height Module Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

def is_root_family {R K : Type} [CommRing R] [Field K] [Algebra R K] (f : R[X]) {d : ℕ} (α : Fin d → K) : Prop :=
  f.map (algebraMap R K) = C (algebraMap R K f.leadingCoeff) * ∏ i, (X - C (α i))

def eq_pairing_of_step_bounds {K : Type} [Field K] {d : ℕ} (w : AbsoluteValue K ℝ) (α : Fin d → K) : ℝ :=
  ⨆ p : Fin d × Fin d, w (α p.1 - α p.2)

def exists_field_extension_of_integral {F : Type} (L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (S : Set (FinitePlace F)) : Set (FinitePlace L) :=
  {v | ∃ w ∈ S, v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal}

def absolute_value_bound_condition_1 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] [FaithfulSMul R K]
  (f : R[X]) (d : ℕ) (α : Fin d → K), f ≠ 0 → is_root_family f α → f.natDegree = d ∧ algebraMap R K f.discr =
    algebraMap R K f.leadingCoeff ^ (2 * d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2

def log_height_comp_algebra_map_eq_finrank_mul : Prop := ∀ (F E ι : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Finite ι] (x : ι → F), logHeight (algebraMap F E ∘ x) = finrank F E * logHeight x

def number_field_absolute_value_condition_12 : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (S T : Set (FinitePlace F)),
    0 ≤ finite_place_set_weight S ∧ (T.Finite → S ⊆ T → finite_place_set_weight S ≤ finite_place_set_weight T)) ∧
  (∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (y : Fin d → F), Function.Injective y → (exceptional_places y).Finite) ∧
  (∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    exists_field_extension_of_integral L (Set.univ : Set (FinitePlace F)) = Set.univ ∧ (∀ S : Set (FinitePlace F), S.Finite → (exists_field_extension_of_integral L S).Finite) ∧
    ∀ (w : FinitePlace F) (v : FinitePlace L), v ∈ exists_field_extension_of_integral L {w} → ∀ x : F,
      (v (algebraMap F L x) ≤ 1 ↔ w x ≤ 1) ∧ (v (algebraMap F L x) = 1 ↔ w x = 1)) ∧
  ∀ m : ℤ, m ≠ 0 → {w : FinitePlace ℚ | w m < 1}.Finite ∧ finite_place_set_weight {w : FinitePlace ℚ | w m < 1} = Real.log (inv_product_pos_and_le_inv_mul_pow m)

def extension_discriminant_place_bound : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] (S : Set (FinitePlace F)), S.Finite →
  (∀ w ∉ S, Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal) →
    Real.log |(NumberField.discr L : ℝ)| + finite_place_set_weight (exists_field_extension_of_integral L S) ≤
      finrank F L * (Real.log |(NumberField.discr F : ℝ)| + finite_place_set_weight S) + finrank ℚ L * Real.log (finrank F L)

def absolute_value_estimate_condition_1 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (d : ℕ)
  (f : F[X]) (α : Fin d → L), f ≠ 0 → is_root_family f α → Function.Injective α → {w | ¬ iterated_derivative_bound f w}.Finite ∧
    ∀ w, iterated_derivative_bound f w → ∃ a b : F, a ≠ 0 ∧ ∀ v ∈ exists_field_extension_of_integral L {w}, ∀ i, v ((α i - algebraMap F L b) / algebraMap F L a) ≤ 1 ∧
      ∀ j, i ≠ j → v ((α i - α j) / algebraMap F L a) = 1

def unramified_of_unit_pairwise_differences : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] (d : ℕ) (β : Fin d → L) (w : FinitePlace F), IntermediateField.adjoin F (Set.range β) = ⊤ →
  (∀ (σ : L ≃ₐ[F] L) i, σ (β i) ∈ Set.range β) →
  (∀ v ∈ exists_field_extension_of_integral L {w}, ∀ i, v (β i) ≤ 1 ∧ ∀ j, i ≠ j → v (β i - β j) = 1) →
    Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal

def nonarchimedean_discriminant_bounds : Prop := ∀ (K : Type) [Field K] [CharZero K] (w : AbsoluteValue K ℝ) (f : ℤ[X]) (d : ℕ) (α : Fin d → K),
  IsNonarchimedean w → 2 ≤ d → f ≠ 0 → is_root_family f α →
    w f.discr ≤ eq_pairing_of_step_bounds w α ^ (d * (d - 1)) ∧ w f.discr ≤ (w f.leadingCoeff * eq_pairing_of_step_bounds w α) ^ 2 ∧
      ∀ l : ℕ, l.Prime → w l < 1 → w (d * f.leadingCoeff) = 1 → eq_pairing_of_step_bounds w α < 1 → w f.discr ≤ w l ^ (d - 1)

def integral_extension_abs_value_height_condition : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ (f : ℤ[X]) (N : ℕ) (q : ℚ), f.natDegree = d →
  f.discr ≠ 0 → 0 < N → q ≠ 0 → (∀ (K : Type) [Field K] [NumberField K] (α : Fin d → K) (w : FinitePlace K),
    is_root_family f α → w (q : K) ≤ eq_pairing_of_step_bounds w.1 α ^ N) → ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ,
      ‖α - β‖ ≤ B * inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹

def SearchEncodingBounds : Prop :=
  (∀ m : ℤ, 1 ≤ inv_product_pos_and_le_inv_mul_pow m ∧ (m ≠ 0 → inv_product_pos_and_le_inv_mul_pow m ≤ |(m : ℝ)|) ∧ ∀ m' : ℤ, inv_product_pos_and_le_inv_mul_pow (m * m') ≤ inv_product_pos_and_le_inv_mul_pow m * inv_product_pos_and_le_inv_mul_pow m') ∧
  ∀ d : ℕ, ∃ c ≥ (1 : ℝ), ∀ f : ℤ[X], f ≠ 0 → f.natDegree = d → 1 ≤ size f ∧ (∀ i, |(f.coeff i : ℝ)| ≤ size f) ∧
    |(f.discr : ℝ)| ≤ c * size f ^ (2 * d - 2) ∧ (∀ α ∈ f.rootSet ℂ, ‖α‖ ≤ c * size f) ∧
    (∀ α : Fin d → ℂ, is_root_family f α → |(f.leadingCoeff : ℝ)| * ∏ i, max 1 ‖α i‖ ≤ c * size f) ∧
    ∀ x y : ℤ, |(MvPolynomial.eval ![x, y] (f.homogenize d) : ℝ)| ≤ c * size f * max |(x : ℝ)| |(y : ℝ)| ^ d

def exists_discriminant_preserving_transform : Prop := ∀ (f : ℤ[X]) (d : ℕ) (x y V : ℤ) (α : Fin d → ℂ), f.natDegree = d → is_root_family f α → IsCoprime x y →
  V = MvPolynomial.eval ![x, y] (f.homogenize d) → V ≠ 0 → (V : ℂ) = f.leadingCoeff * ∏ i, (x - α i * y) ∧
    ∃ (g : ℤ[X]) (β : Fin d → ℂ), g.natDegree = d ∧ g.leadingCoeff = V ∧ g.discr = f.discr ∧
      (∀ i, β i ∈ g.rootSet ℂ) ∧ ∀ i j, β i - β j = (α i - α j) / ((x - α i * y) * (x - α j * y))

def vandermonde_bound_by_transformed_difference : Prop := ∀ d : ℕ, 2 ≤ d → ∃ c ≥ (0 : ℝ), ∀ (α : Fin d → ℂ) (x y : ℂ), (∀ i, x - α i * y ≠ 0) → ∃ a b,
  max ‖x‖ ‖y‖ ^ (d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ≤ c * (∏ i, max 1 ‖α i‖) ^ (d - 2) *
    (∏ i, ‖x - α i * y‖) * ‖(α a - α b) / ((x - α a * y) * (x - α b * y))‖

def valuation_tower_compatibility_4 : Prop := ∀ d : ℕ, ∃ c ≥ (1 : ℝ), ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
    ∃ (f : ℤ[X]) (t : ℕ), t ≤ d ∧ f ≠ 0 ∧ f.natDegree = d ∧ f.discr ≠ 0 ∧ size f ≤ c * L ∧
      ∀ x y : ℤ, MvPolynomial.eval ![x, y - t * x] (f.homogenize d) = MvPolynomial.eval ![x, y] G

def arithmetic_absolute_value_condition_2 : Prop := AbelianHeights_1.galois_number_field_condition_2 → number_field_absolute_value_condition_12 → extension_discriminant_place_bound
def integral_extension_archimedean_bound_condition : Prop := absolute_value_bound_condition_1 → number_field_absolute_value_condition_12 → absolute_value_estimate_condition_1
def nonarchimedean_bound_condition : Prop := log_height_comp_algebra_map_eq_finrank_mul → number_field_absolute_value_condition_12 → extension_discriminant_place_bound → absolute_value_estimate_condition_1 → unramified_of_unit_pairwise_differences → FieldPointFunctor →
  sharp_mordell_condition
def number_field_polynomial_bounds : Prop := number_field_absolute_value_condition_12 → FieldPointFunctor → primitive_tuple_difference_bound
def integral_extension_local_absolute_value_condition : Prop := absolute_value_bound_condition_1 → nonarchimedean_discriminant_bounds
def integral_extension_abs_value_product_condition : Prop := absolute_value_bound_condition_1 → number_field_absolute_value_condition_12 → sharp_mordell_condition → integral_extension_abs_value_height_condition
def search_encoding_bounds_of_absolute_value_bound : Prop := absolute_value_bound_condition_1 → SearchEncodingBounds
def absolute_value_sum_bound : Prop := absolute_value_bound_condition_1 → SearchEncodingBounds → nonarchimedean_discriminant_bounds → integral_extension_abs_value_height_condition → sharp_mordell_bound_5
def integral_extension_abs_value_extension_condition : Prop := SearchEncodingBounds → sharp_mordell_bound_5 → sharp_mordell_conjecture_7
def integral_extension_abs_value_normalization : Prop := absolute_value_bound_condition_1 → exists_discriminant_preserving_transform
def integral_extension_absolute_value_height_bound : Prop := SearchEncodingBounds → exists_discriminant_preserving_transform → sharp_mordell_bound_5 → Roth_1
def place_comparison_condition : Prop := absolute_value_bound_condition_1 → SearchEncodingBounds → exists_discriminant_preserving_transform → vandermonde_bound_by_transformed_difference → sharp_mordell_bound_5 → sharp_mordell_statement
def row_add_invariance_criterion : Prop := absolute_value_bound_condition_1 → valuation_tower_compatibility_4
def dedekind_height_of_uniformity : Prop := SearchEncodingBounds → valuation_tower_compatibility_4 → sharp_mordell_statement → binary_form_solution_log_bound_1

def integral_extension_absolute_height_bound : Prop := sharp_mordell_condition ∧ primitive_tuple_difference_bound ∧ sharp_mordell_bound_5 ∧ sharp_mordell_conjecture_7 ∧ Roth_1 ∧ sharp_mordell_statement ∧ binary_form_solution_log_bound_1

theorem absolute_value_comparison_23 (abelian_height_galois_bound : AbelianHeights_1.galois_number_field_condition_2) (discr : absolute_value_bound_condition_1) (ext : log_height_comp_algebra_map_eq_finrank_mul)
    (sums_1 : number_field_absolute_value_condition_12) (height_bound_of_log_estimate : arithmetic_absolute_value_condition_2) (good : integral_extension_archimedean_bound_condition) (integral_series_of_derivative_unit : unramified_of_unit_pairwise_differences)
    (divisors : nonarchimedean_bound_condition) (integers : number_field_polynomial_bounds) (loc : integral_extension_local_absolute_value_condition) (complex : integral_extension_abs_value_product_condition) (size : search_encoding_bounds_of_absolute_value_bound)
    (number_field_polynomial_condition_156 : absolute_value_sum_bound) (monic : integral_extension_abs_value_extension_condition) (transform : integral_extension_abs_value_normalization) (integral_polynomial_bound_spec_of_log_height : integral_extension_absolute_value_height_bound) (finite_index_condition_55 : vandermonde_bound_by_transformed_difference)
    (arithmetic_polynomial_condition_19 : place_comparison_condition) (finite_polynomial_system_estimate : row_add_invariance_criterion) (growth_condition_polynomial_size_bound : dedekind_height_of_uniformity) (points : FieldPointFunctor) : integral_extension_absolute_height_bound :=
  have hd := divisors ext sums_1 (height_bound_of_log_estimate abelian_height_galois_bound sums_1) (good discr sums_1) integral_series_of_derivative_unit points
  have hs := size discr
  have hw := number_field_polynomial_condition_156 discr hs (loc discr) (complex discr sums_1 hd)
  have ht := arithmetic_polynomial_condition_19 discr hs (transform discr) finite_index_condition_55 hw
  ⟨hd, integers sums_1 points, hw, monic hs hw, integral_polynomial_bound_spec_of_log_height hs (transform discr) hw, ht, growth_condition_polynomial_size_bound hs (finite_polynomial_system_estimate discr) ht⟩

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

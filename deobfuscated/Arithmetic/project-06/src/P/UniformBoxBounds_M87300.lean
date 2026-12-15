module
public import P.CompactChartDensityGluing_M08593
public import P.InjectiveCommutingContraction_M77983

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
open NumberField Module AbcStatement_1 Filter MvPolynomial

def UniformBoxBounds : Prop := (∀ (F : Type) [Field F] [NumberField F], ht (0 : F) = 0 ∧ ht (1 : F) = 0 ∧ ∀ x y : F,
    0 ≤ ht x ∧ ht (x + y) ≤ ht x + ht y + 1 ∧ ht (x * y) ≤ ht x + ht y ∧ ht (-x) = ht x ∧ ht x⁻¹ = ht x) ∧
  ∀ q : ℚ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], ht (q : F) ≤ C

def ded_100 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : NumberFieldLimitModel U J F), (∀ q : ℚ, ∀ᶠ i in U, 𝔸.val i q = q) ∧ (∀ x, ∀ᶠ i in U, 𝔸.val i (-x) = -𝔸.val i x) ∧
    (∀ x, ∀ᶠ i in U, 𝔸.val i x⁻¹ = (𝔸.val i x)⁻¹) ∧ (∀ x, x ≠ 0 → ∀ᶠ i in U, 𝔸.val i x ≠ 0) ∧
    (∀ x y, (∀ᶠ i in U, 𝔸.val i x = 𝔸.val i y) → x = y) ∧
    (∀ (τ : Type) (t : Finset τ) (v : τ → 𝔸.L), ∀ᶠ i in U,
      𝔸.val i (∑ k ∈ t, v k) = ∑ k ∈ t, 𝔸.val i (v k) ∧ 𝔸.val i (∏ k ∈ t, v k) = ∏ k ∈ t, 𝔸.val i (v k)) ∧
    (∀ (τ : Type) (v : τ → 𝔸.L) (f : MvPolynomial τ ℤ), ∀ᶠ i in U,
      𝔸.val i (aeval v f) = aeval (fun k => 𝔸.val i (v k)) f) ∧
    ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (M : Matrix τ τ 𝔸.L), ∀ᶠ i in U,
      𝔸.val i M.det = (M.map (𝔸.val i)).det

def number_field_extension_condition_28 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : NumberFieldLimitModel U J F), Tendsto J U atTop → ∃ κ : IntermediateField ℚ 𝔸.L, ∀ x, x ∈ κ ↔ 𝔸.has_negligible_height x

def intermediate_field_condition_76 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : NumberFieldLimitModel U J F) (K : Type) [Field K] (ι : K →+* 𝔸.L) (G : Finset K),
    ∀ᶠ i in U, ∃ z : FieldValuedPoint K (F i), ∀ g ∈ G, g ∈ z.A ∧ z.val g = 𝔸.val i (ι g)

def intermediate_field_degree_condition_13 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (𝔸 : NumberFieldLimitModel U J F) (K : Type) [Field K] [CharZero K] (ι : K →+* 𝔸.L)
  (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K), Tendsto J U atTop → (∀ y, 𝔸.has_negligible_height y → ∃ x ∈ κ, ι x = y) →
    AlgebraicIndependent κ T → ∀ e : ℕ, ∃ c > (0 : ℝ), ∀ᶠ i in U, ∀ H : MvPolynomial (Fin s) (F i),
      H.totalDegree ≤ e → (∀ α, ht (H.coeff α) ≤ c * J i) → eval (fun k => 𝔸.val i (ι (T k))) H = 0 → H = 0

def intermediate_field_descent_condition : Prop := ∀ (L : Type) [Field L] [CharZero L] (κ : IntermediateField ℚ L) (y : Finset L),
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : K →+* L) (κ' : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
    (∀ x, x ∈ κ' ↔ ι x ∈ κ) ∧ (⊤ : IntermediateField κ' K).FG ∧ IsTranscendenceBasis κ' T ∧
      ι.fieldRange = Subfield.closure ((κ : Set L) ∪ y)

def arithmetic_field_extension_condition : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → FieldExtensionData.derivation_coordinate_condition κ D T →
    ∀ E : Derivation ℚ K K, (∀ x ∈ κ, E x = 0) → E = ∑ j, E (T j) • D j

def number_field_extension_condition_13 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (τ : Type) [Finite τ] (y : τ → K), IsTranscendenceBasis κ T →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : CharZero K₀) (j : K₀ →+* K) (infinite_place_bounds_1 : IntermediateField ℚ K₀) (T₀ : Fin s → K₀)
      (y₀ : τ → K₀), infinite_place_bounds_1.FG ∧ (⊤ : IntermediateField infinite_place_bounds_1 K₀).FG ∧ IsTranscendenceBasis infinite_place_bounds_1 T₀ ∧ j ∘ T₀ = T ∧ j ∘ y₀ = y ∧
        ∀ x ∈ infinite_place_bounds_1, j x ∈ κ

def derivation_commutes_with_field_embedding : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [CharZero K] (j : K₀ →+* K)
  (infinite_place_bounds_1 : IntermediateField ℚ K₀) (κ : IntermediateField ℚ K) (s : ℕ) (T₀ : Fin s → K₀) (D₀ : Fin s → Derivation ℚ K₀ K₀)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis infinite_place_bounds_1 T₀ → (∀ x ∈ infinite_place_bounds_1, j x ∈ κ) → FieldExtensionData.derivation_coordinate_condition infinite_place_bounds_1 D₀ T₀ →
    FieldExtensionData.derivation_coordinate_condition κ D (j ∘ T₀) → ∀ a x, j (D₀ a x) = D a (j x)

def intermediate_field_iteration_condition : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = rational_place_norm (some (e w)) x

open Classical in
def exists_adelic_height_eq_place_sum : Prop := ∀ (B τ : Type) [Finite B] [Finite τ] (j : B → ℚ) (u : B → τ → ℚ), (∀ β k, u β k ≠ 0) →
  ∀ b : Option Nat.Primes → B, ∃ a b', adelic_height j u a b' = ∑ᶠ w, (Real.log (rational_place_norm w (j (b w))) -
    w.elim 0 fun q => if ∃ k, rational_place_norm w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0)

def field_generator_condition_1 : Prop := UniformBoxBounds → subfield_degree_condition
def field_embedding_condition_11 : Prop := UniformBoxBounds → ded_100 → number_field_extension_condition_28
def relative_height_condition_1 : Prop := ded_100 → intermediate_field_condition_76
def field_compositum_condition : Prop := ded_100 → intermediate_field_degree_condition_13
def field_extension_conditions_of_valuation : Prop := FieldExtensionData.absolute_value_valuation_condition_1 → arithmetic_field_extension_condition ∧ derivation_commutes_with_field_embedding
def field_descent_condition_4 : Prop := number_field_arithmetic_condition_7 → number_field_extension_condition_28 → intermediate_field_descent_condition → arithmetic_field_extension_condition → chart_number_field_extension_condition
def intermediate_field_extension_bound : Prop := intermediate_field_iteration_condition → exists_adelic_height_eq_place_sum
def number_field_uniformity_3 : Prop :=
  ded_100 → intermediate_field_condition_76 → intermediate_field_degree_condition_13 → number_field_extension_condition_13 → derivation_commutes_with_field_embedding → exists_adelic_height_eq_place_sum → intermediate_field_arithmetic_condition_4

theorem number_field_relation_of_height_bounds (dual : number_field_arithmetic_condition_7) (ext : FieldExtensionData.absolute_value_valuation_condition_1) (height : UniformBoxBounds) (value : ded_100)
    (generated : intermediate_field_descent_condition) (constants : number_field_extension_condition_13) (finite_place_sum_bound : intermediate_field_iteration_condition) (base_scheme : field_generator_condition_1)
    (negligible_height_of_weight_bound : field_embedding_condition_11) (points : relative_height_condition_1) (relation : field_compositum_condition) (prime_absolute_value_condition_1 : field_extension_conditions_of_valuation)
    (analytic_family_specialization_1 : field_descent_condition_4) (sum : intermediate_field_extension_bound) (gate : number_field_uniformity_3) :
    subfield_degree_condition ∧ chart_number_field_extension_condition ∧ intermediate_field_arithmetic_condition_4 :=
  ⟨base_scheme height, analytic_family_specialization_1 dual (negligible_height_of_weight_bound height value) generated (prime_absolute_value_condition_1 ext).1,
    gate value (points value) (relation value) constants (prime_absolute_value_condition_1 ext).2 (sum finite_place_sum_bound)⟩

end w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion

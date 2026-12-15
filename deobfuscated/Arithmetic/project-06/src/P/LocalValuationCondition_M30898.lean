module
public import P.ExplicitInequalities_M21140
public import P.ToProperIntegralVariety_M25134
public import P.ExplicitInequalities_M28577

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations
open AbcStatement_1 AlgebraicGeometry NumberField Module IsLocalRing w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open w_arith.V.SchemeSetting_1 ProperIntegralVariety

def global_height_condition_5 : Prop := ∀ (K M ι : Type) [Field K] [CharZero K] [Field M] [CharZero M] [Algebra K M] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (R : Subalgebra ℚ M) (D : ι → Derivation ℚ M M) (H ρ : M), IsTranscendenceBasis ℚ τ →
  (⊤ : IntermediateField ℚ K).FG → Algebra.IsAlgebraic K M → (∀ x : M, IsAlgebraic R x) → R.FG →
  (∀ j, ∀ r ∈ R, IsIntegral R (D j r)) → H ∈ R → H ≠ 0 → (∀ j, IsIntegral R (D j H / H)) → IsIntegral R (H * ρ) →
  ¬ IsIntegral R ρ → ∃ O : ValuationSubring M, IsDivisorial_1 ℚ n (O.comap (algebraMap K M)) ∧ (∀ r ∈ R, r ∈ O) ∧ ρ ∉ O ∧
    ∀ j (x : K), D j (algebraMap K M x) / algebraMap K M x ∈ O

def has_bounded_local_height : Prop := ∀ (K M : Type) [Field K] [CharZero K] [Field M] [CharZero M] [Algebra K M] (n : ℕ)
  (O : ValuationSubring M), Algebra.IsAlgebraic K M → IsDivisorial_1 ℚ n O → IsDivisorial_1 ℚ n (O.comap (algebraMap K M))

def finite_place_condition : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
  (O : ValuationSubring K), IsDivisorial_1 ℚ n O → IsDivisorial_1 k n O

def local_number_field_criterion : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (U : V.X.affineOpens) (s n : ℕ)
  (t : Fin s → V.K) (τ : Fin V.dim → V.K) (aev_100 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K : V.CartierDivisor)
  (φ κ : V.K) (Y W : V.X.IdealSheafData) (c : ℚ≥0) (h j : Fin n → V.K), (∃ x, x ∈ U.1) → HomogeneousVanishingPoint U t →
  (∀ a b, aev_100 b (τ a) = if a = b then 1 else 0) → K.is_admissible_volume_form (φ • plucker_coordinates τ) → K.regular_on_affine U κ →
  complex_curve_relation Y c W → regular_on_affine_open Y U h → regular_on_affine_open W U j → (∃ i, h i ≠ 0) ∧ (∃ l, j l ≠ 0) ∧ ∀ l, j l ≠ 0 →
    ∀ O : ValuationSubring V.K, IsDivisorial_1 ℚ V.dim O → rationals_and_tuple_mem_valuation_subring O t → ∃ (u : Fin V.dim → V.K) (i : Fin n),
      1 ≤ O.valuation ((κ / (φ * j l)) ^ c.den * h i ^ c.num * (Matrix.of fun a b => aev_100 b (u a) / u a).det ^ c.den)

def satisfies_product_formula : Prop := ∀ (k : Type) [Field k] (V : ProperIntegralVariety k) (Y : V.X.IdealSheafData),
  (Y ≠ ⊥ → Y.support ≠ ⊤) ∧ ∀ U : V.X.affineOpens, ∃ (n : ℕ) (h : ℕ → V.K), (∀ i ≥ n, h i = 0) ∧
    ∀ m ≥ n, regular_on_affine_open Y U fun i : Fin m => h i

def local_valuation_condition_1 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (Y : V.X.IdealSheafData)
  (l : V.local_model) (U : V.X.affineOpens) (n : ℕ) (h : Fin n → V.K) (s : ℕ) (t : Fin s → V.K), divisor_place_condition Y l →
  regular_on_affine_open Y U h → HomogeneousVanishingPoint U t → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
    (P : V.FieldValuedPoint F) (w : Place_1 F), P.pt ∈ U.1 → P.pt ∉ Y.support → (∀ j, w.norm (P.value_1 (t j)) ≤ w.bound N) →
      |l F P w + Real.log (⨆ i, w.norm (P.value_1 (h i)))| ≤ Real.log (w.bound N')

def local_number_field_valuation_condition : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (Y : V.X.IdealSheafData),
  ∃ l, divisor_place_condition Y l

def local_valuation_condition_52 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (Y : V.X.IdealSheafData),
  ideal_sheaf_condition_2 Y → rational_bound_condition Y 1

def number_field_place_bound_3 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (Y : V.X.IdealSheafData)
  (r : ℕ), (∀ x ∈ Y.support, IsClosed ({x} : Set V.X) → ∃ z : Fin (r + 1) → V.X.presheaf.stalk x,
    local_ring_coordinate_condition z ∧ ∀ i, algebraMap _ V.K (z i) ∈ point_function_set Y x) → rational_bound_condition Y (r + 1 : ℕ)

variable (G : ℕ → ℕ)

def bounded_jacobian_witness_of_divisorial_tests : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s n e : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), height_index_condition g P T → GeometricAuxiliaryHypotheses.admissible_multi_index P T → e ≤ g → (∀ j, Alg_102 g (P.x ∘ T) (t j)) →
  (∀ i, Alg_102 g (P.x ∘ T) (b i)) → (∃ i, b i ≠ 0) → (∀ O : ValuationSubring P.K, IsDivisorial_1 ℚ P.n O →
    rationals_and_tuple_mem_valuation_subring O t → ∃ u i, 1 ≤ O.valuation (b i * P.der_117 u ^ e)) →
  ∀ O : ValuationSubring P.K, rationals_and_tuple_mem_valuation_subring O t → ∃ u i, (∀ l, Alg_102 (G g) (P.x ∘ T) (u l)) ∧ P.der_117 u ≠ 0 ∧
    1 ≤ O.valuation (b i * P.der_117 u ^ e)

def local_jacobian_norm_lower_bound : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s n e : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), height_index_condition g P T → GeometricAuxiliaryHypotheses.admissible_multi_index P T → s ≤ g → n ≤ g → e ≤ g →
  (∀ j, Alg_102 g (P.x ∘ T) (t j)) → (∀ i, Alg_102 g (P.x ∘ T) (b i)) → (∃ i, b i ≠ 0) →
  (∀ O : ValuationSubring P.K, IsDivisorial_1 ℚ P.n O → rationals_and_tuple_mem_valuation_subring O t →
    ∃ u i, 1 ≤ O.valuation (b i * P.der_117 u ^ e)) →
  ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F) (w : Place_1 F), point_complexity_bound (G g) (P.x ∘ T) z →
    (∀ j, w.norm (z.val (t j)) ≤ w.bound (counting_profile_condition_factorial g)) → ∃ u i, (∀ l, Alg_102 (G g) (P.x ∘ T) (u l)) ∧
      P.der_117 u ≠ 0 ∧
        1 ≤ w.bound (counting_profile_condition_factorial (G g)) * (w.norm (z.val (b i)) * w.norm (z.val (P.der_117 u)) ^ e)

def ultrafilter_box_absolute_value_condition : Prop := FieldExtensionData.valuation_unit_ratio_representation → log_derivative_unit_det_criterion.log_deriv_valuation_le_one_of_test_element → has_bounded_local_height → global_height_condition_5
def local_field_criterion_of_etale_approximation : Prop := is_etale_at_place_1 → number_field_valuation_approximation → number_field_extension_condition_11 → finite_place_condition → local_number_field_criterion
def local_valuation_of_absolute_value_extension : Prop := AbsoluteValueExtensionLaws → number_field_valuation_condition_115 → local_denominator_clearing → local_valuation_condition_1
def valuation_chain_reduction : Prop := FieldExtensionData.valuation_compatibility_with_absolute_values → FieldExtensionData.absolute_value_valuation_condition_1 → global_height_condition_5 → ∀ G G', Lift G G' →
  Pol_100.EquivariantRadialContraction G → adapted_basis_valuation_condition G → differential_point_height_condition G → log_derivative_unit_det_criterion.log_derivative_mem_valuation_subring G → bounded_jacobian_witness_of_divisorial_tests G'
def local_valuation_hypothesis_of_lift : Prop := AbsoluteValueExtensionLaws → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → adapted_basis_valuation_condition G → number_field_valuation_condition_174 G →
  bounded_jacobian_witness_of_divisorial_tests G → local_jacobian_norm_lower_bound G'
def local_valuation_condition_7 : Prop := AbsoluteValueExtensionLaws → adapted_derivation_basis → number_field_valuation_approximation → number_field_extension_condition_11 → local_valuation_condition_3 → local_number_field_criterion →
  ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → FieldTuple G → vojta_conjecture G → local_jacobian_norm_lower_bound G → number_field_valuation_condition_104 G →
    germ_log_height_sum_bound G → (number_field_local_bound_10 G → algebraic_place_condition G') ∧ (number_field_valuation_condition_13 G → number_field_place_criterion G')
def weighted_ideal_sheaf_reduction : Prop := AbsoluteValueExtensionLaws → number_field_valuation_hypothesis_5 → valuation_comparison_condition_6 → adapted_derivation_basis → number_field_valuation_approximation → number_field_extension_condition_11 →
  number_field_valuation_condition_115 → MonotoneChainCompleteness.local_valuation_condition_1 → local_number_field_condition → satisfies_product_formula → local_valuation_condition_1 → ∀ G₀, vojta_conjecture G₀ →
    ∀ G, (algebraic_place_condition G → height_place_sum_discriminant_inequality) ∧ (number_field_place_criterion G → arithmetic_valuation_condition_31)
def modular_independence_reduction_2 : Prop := AbsoluteValueExtensionLaws → affine_generators_exist → height_place_sum_discriminant_inequality → weighted_divisor_discriminant_inequality
def condition_at_finite_places : Prop := AbsoluteValueExtensionLaws → number_field_valuation_hypothesis_5 → number_field_valuation_condition_115 → satisfies_product_formula → local_number_field_valuation_condition
def number_field_valuation_condition_130 : Prop := arithmetic_scheme_condition_9 → etale_extension_condition → affine_generators_exist → number_field_valuation_approximation →
  valuation_approximation_condition_4 → local_valuation_condition_52
def place_bound_of_ramification_and_product_formula : Prop := valuation_bound_5 → ramification_condition_6 → affine_generators_exist → number_field_valuation_condition_199 →
  intermediate_field_arithmetic_condition → local_valuation_condition_25 → number_field_valuation_approximation → satisfies_product_formula → number_field_place_bound_3

end w_arith.MonotoneChainCompleteness.ArithmeticValuations

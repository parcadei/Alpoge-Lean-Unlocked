import P.EffectiveVojtaConjecture_M98726
import P.Count_M51156

noncomputable section
namespace w_arith.NumberFieldNorms
open AbcStatement_1 AlgebraicGeometry NumberField Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.V.number_field_polynomial_2 w_arith.MonotoneChainCompleteness
open w_arith.MonotoneChainCompleteness.ArithmeticValuations w_arith.LogarithmicHeights_1 ProperIntegralVariety Real

def hom_congruence_of_trace_nondegenerate (g : ℕ) : ℕ := 10 ^ 10 * (g + 2) ^ 2
def valuation_genus_bound (g : ℕ) : ℕ := size (hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2)
def valuation_genus_bound_add_log_succ (g n : ℕ) : ℕ := valuation_genus_bound g + (Nat.log 2 (n + 1) + 1)
def finrank_add_one_of_cyclic_ker (g : ℕ) : ℕ := 2 ^ (valuation_genus_bound g + 1)
def positive_valuation_bound_1 (g : ℕ) : ℕ+ := local_log_height 1 (size (g + 1 + submodule_dimension_bound_of_span (g + 1) 5))
def positive_valuation_bound (g : ℕ) : ℕ+ := local_log_height (positive_valuation_bound_1 g) (size (finrank_add_one_of_cyclic_ker g + submodule_dimension_bound_of_span (finrank_add_one_of_cyclic_ker g) 4)) *
  (positive_valuation_bound_1 g ^ (g + 1) * local_log_height (positive_valuation_bound_1 g) (size (finrank_add_one_of_cyclic_ker g + submodule_dimension_bound_of_span (finrank_add_one_of_cyclic_ker g) 5))) *
    local_log_height (positive_valuation_bound_1 g) (size (g + 1 + submodule_dimension_bound_of_span (g + 1) 5))
def weierstrass_scale_spec (g n : ℕ) : ℕ := tower_1 3 (10 ^ 15 * (iterated_growth_bound (CoprimeSumHypotheses.power_growth_bound 0)^[9] g (valuation_genus_bound_add_log_succ g n) + 1) ^ 5)

def derivation_family_condition_10 {K : Type} [Field K] [CharZero K] {n s r : ℕ} (D : Fin n → Derivation ℚ K K) (Φ : Set K)
    (t : Fin s → K) (φ κ : K) (c : ℚ≥0) (h j : Fin r → K) : Prop :=
  (∃ l, j l ≠ 0) ∧ ∀ l, j l ≠ 0 → ∀ O : ValuationSubring K, rationals_and_tuple_mem_valuation_subring O t → ∃ (u : Fin n → K) (i : Fin r),
    let b := (κ / (φ * j l)) ^ c.den * h i ^ c.num * der_108 D u ^ c.den
    (∀ a, u a ∈ Φ) ∧ der_108 D u ∈ Φ ∧ b ∈ Φ ∧ 1 ≤ O.valuation b

def number_field_valuation_condition_87 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (q s : ℕ) (𝒜 : V.PolynomialReconstructionConditions q s)
  (aev_100 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K : V.CartierDivisor) (φ κ : V.K) (i : Fin (q + 1))
  (Y W : V.X.IdealSheafData) (c : ℚ≥0) (h j : Fin g → V.K), 𝒜.Pol_100 g → (∃ x, x ∈ (𝒜.U i).1) →
  (∀ a b, aev_100 b (𝒜.τ a) = if a = b then 1 else 0) → K.is_admissible_volume_form (φ • plucker_coordinates 𝒜.τ) → Alg_102 g 𝒜.τ φ →
  𝒜.IntegralMonicRelation g K i κ → complex_curve_relation Y c W → c.num + c.den ≤ g → regular_on_affine_open Y (𝒜.U i) h →
  regular_on_affine_open W (𝒜.U i) j → (∀ l, Alg_102 g 𝒜.τ (h l) ∧ Alg_102 g 𝒜.τ (j l)) →
    derivation_family_condition_10 aev_100 {f | Alg_102 (size (hom_congruence_of_trace_nondegenerate g)) 𝒜.τ f} (𝒜.t i) φ κ c h j

def number_field_valuation_bound_40 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L s r : ℕ) (Φ : Set 𝒢.K)
  (t : Fin s → 𝒢.K) (φ κ : 𝒢.K) (c : ℚ≥0) (h j : Fin r → 𝒢.K) (w : Place_1 F) (N : ℕ+), 𝒢.ArithmeticScaleConditions a 2 L 0 → Φ.Finite →
  s + Φ.ncard ≤ a → (∀ u ∈ Φ, 𝒢.EquivariantDomainMap 2 L u) → (∀ i, t i ∈ Φ) → φ ∈ Φ → κ ∈ Φ → (∀ i, h i ∈ Φ ∧ j i ∈ Φ) →
  derivation_family_condition_10 𝒢.D Φ t φ κ c h j → (∀ i, w.norm (𝒢.z.val (t i)) ≤ w.bound N) →
    𝒢.local_germ_bound Φ (local_log_height N (size (L + submodule_dimension_bound_of_span a 4))) w (-log (w.norm (𝒢.z.val κ / 𝒢.z.val φ)) +
      (-(c : ℝ) * log (⨆ i, w.norm (𝒢.z.val (h i))) + log (⨆ i, w.norm (𝒢.z.val (j i))) - w.log_residue_norm))

def valuation_uniformity_condition : Prop := ∀ e err, exponent_error_bound e err →
  NumberFieldNorms.effective_vojta_conjecture (fun g n d => e g (valuation_genus_bound_add_log_succ g n) d + size (finrank_add_one_of_cyclic_ker g + submodule_dimension_bound_of_span (finrank_add_one_of_cyclic_ker g) 3))
    fun g n d L => err g (valuation_genus_bound_add_log_succ g n) d L + d * (1 + 2 * log (positive_valuation_bound g : ℕ))

def algebraic_iteration_and_genus_bounds : Prop := ∀ g n d, let c := size (finrank_add_one_of_cyclic_ker g + submodule_dimension_bound_of_span (finrank_add_one_of_cyclic_ker g) 3) + 2 * Nat.log 2 (positive_valuation_bound g) + 4
  weierstrass_scale_spec g n + c ≤ algebraic_iteration_bound g n ∧ degree_growth_bound (g + d) (valuation_genus_bound_add_log_succ g n) + (d + 1) * c ≤ algebraic_iteration_bound (g + d) n ∧
    algebraic_iteration_bound (g + d) g ≤ genus_tower_bound (g + d)

def valuation_condition_of_modulus_approximation : Prop := local_number_field_criterion → polynomial_submodule_integrality_condition.CommonModulusApproximation_1 → bounded_sum_absolute_value_iterate →
  (∀ g, integral_valuation_condition (g + 1) (finrank_span_aeval_le (g + 1))^[99 ^ 2 * (2 * (g + 1) + 1)]) → number_field_valuation_condition_87
def number_field_valuation_reduction : Prop := AbsoluteValueExtensionLaws → absolute_value_integral_condition → number_field_polynomial_2.number_field_valuation_condition_174 → number_field_valuation_bound_40
def valuation_uniformity_of_local_global_estimates : Prop := AbsoluteValueExtensionLaws → adapted_derivation_basis → absolute_value_integral_condition → local_valuation_model_condition → valuation_chart_cover_and_divisor_bounds → equivariant_domain_map_of_sized →
  LogarithmicHeights_1.adapted_basis_valuation_condition → valuation_error_condition_2 → number_field_polynomial_2.local_germ_bound_of_derivative_valuations → number_field_polynomial_2.germ_log_height_sum_bound → number_field_valuation_condition_87 → number_field_valuation_bound_40 →
  valuation_uniformity_condition
def size_inequalities_of_iteration_hypothesis : Prop := CoprimeSumHypotheses.siegel_generator_iteration_bounds → algebraic_iteration_and_genus_bounds
def scheme_condition_of_effective_vojta : Prop := algebraic_iteration_and_genus_bounds →
  ((NumberFieldNorms.effective_vojta_conjecture (fun g n d => degree_growth_bound (g + d) (valuation_genus_bound_add_log_succ g n) + size (finrank_add_one_of_cyclic_ker g + submodule_dimension_bound_of_span (finrank_add_one_of_cyclic_ker g) 3))
      fun g n d L => L + degree_growth_bound (g + d) (valuation_genus_bound_add_log_succ g n) + d * (1 + 2 * log (positive_valuation_bound g : ℕ))) →
    NumberFieldNorms.effective_vojta_with_index_bound ∧ algebraic_place_condition genus_tower_bound) ∧
  ((NumberFieldNorms.effective_vojta_conjecture (fun g n _ => weierstrass_scale_spec g n + size (finrank_add_one_of_cyclic_ker g + submodule_dimension_bound_of_span (finrank_add_one_of_cyclic_ker g) 3)) fun g n d L =>
      weierstrass_scale_spec g n * (d * (1 + log d) ^ weierstrass_scale_spec g n + L) + d + d * (1 + 2 * log (positive_valuation_bound g : ℕ))) →
    effective_vojta_with_iteration_bound)
def valued_extension_transfer : Prop := AbsoluteValueExtensionLaws → MonotoneChainCompleteness.number_field_valuation_hypothesis_5 → valuation_comparison_condition_6 → adapted_derivation_basis → number_field_valuation_approximation →
  number_field_extension_condition_11 → number_field_valuation_condition_115 → MonotoneChainCompleteness.local_valuation_condition_1 → local_number_field_condition → satisfies_product_formula →
  ArithmeticValuations.local_valuation_condition_1 → ∀ G₀, vojta_conjecture G₀ → effective_vojta_with_iteration_bound → effective_vojta_height_bound
def iterated_growth_le_vojta_index_bound : Prop := CoprimeSumHypotheses.siegel_generator_iteration_bounds → ∀ g j, combined_growth_factorial_bound g j ≤ vojta_index_bound g j

end w_arith.NumberFieldNorms

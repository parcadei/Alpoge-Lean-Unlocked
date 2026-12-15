import P.AbsoluteValueExtensionLaws_M72557
import P.VojtaBoundsDiagonal_M12552
import P.FiniteIndexData_M81242
import P.VojtaParameterBound_M77341
import P.CollapseDualNumbers_M51621

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open NumberField Module Height w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness ProperIntegralVariety
open AbcStatement_1 (tower_1)
open Fintype (card)

def local_log_height (N : ℕ+) (S : ℕ) : ℕ+ := (N * counting_profile_condition_factorial (2 ^ S)) ^ S

section
variable {K : Type} [Field K] [CharZero K] {n s : ℕ} (D : Fin n → Derivation ℚ K K)

def admissible_height_index_of_adapted_basis (y : Fin n → K) (l : Fin n) : Derivation ℚ K K := ∑ j, (Matrix.of fun a i => D a (y i))⁻¹ l j • D j

def shifted_coordinate_set (t : Fin s → K) (h : K) : Set K := Set.range t ∪
  {u | ∃ (I : Fin n → Fin s) (L : List (Fin n)), L.length < n ∧ u = apply_derivation_list (admissible_height_index_of_adapted_basis D (t ∘ I)) L h}

def valuation_approximation_2 (Φ : Set K) (t : Fin s → K) (b : K) : Prop :=
  ∀ O : ValuationSubring K, rationals_and_tuple_mem_valuation_subring O t → ∃ u : Fin n → K, (∀ i, u i ∈ Φ) ∧ 1 ≤ O.valuation (b * der_108 D u)
end

def Germ.local_germ_bound {F : Type} [Field F] [NumberField F] (𝒢 : Germ F) (Φ : Set 𝒢.K) (N : ℕ+) (w : Place_1 F) (ℓ : ℝ) : Prop :=
  ∃ u : Fin 𝒢.s → 𝒢.K, (∀ i, u i ∈ Φ) ∧ der_108 𝒢.D u ≠ 0 ∧
    ℓ ≤ Real.log (w.norm (𝒢.z.val (der_108 𝒢.D u))) - local_height_1 w (𝒢.z.val ∘ u) + Real.log (w.bound N)

def exponent_error_bound (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (𝒢 : Germ F) (n a L β : ℕ) (Φ : Finset 𝒢.K), 𝒢.s ≤ n → 𝒢.ArithmeticScaleConditions a 2 L 3 → 2 ^ (L + submodule_dimension_bound_of_span a 2) ≤ β → Φ.card ≤ 2 ^ β →
  (∀ u ∈ Φ, 𝒢.EquivariantDomainMap 2 L u) → Exceptional_1 (e n β (finrank ℚ F)) (𝒢.z.val ∘ 𝒢.T) ∨ ∀ (N : ℕ+) (ℓ : Place_1 F → ℝ),
    ℓ.support.Finite → (∀ w, 𝒢.local_germ_bound Φ N w (ℓ w)) → ∑ᶠ w, ℓ w ≤ (1 / 2 ^ β : ℝ) * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) +
      err n β (finrank ℚ F) (Real.log |(discr F : ℝ)|) + 2 * finrank ℚ F * Real.log (N : ℕ)

def equivariant_domain_map_of_sized : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [Finite ι] (𝒢 : Germ F) (a X L : ℕ) (t : ι → 𝒢.K),
  𝒢.ArithmeticScaleConditions a X L 3 → (∀ l, 𝒢.EquivariantDomainMap X L (t l)) → IntermediateField.adjoin ℚ (Set.range t) = ⊤ →
    ∀ f, Sized_1 X L 𝒢.T f → 𝒢.EquivariantDomainMap X L f

def adapted_basis_valuation_condition : Prop := ∀ (K : Type) [Field K] [CharZero K] (n g : ℕ) (T : Fin n → K), n ≤ g → AlgebraicIndependent ℚ T →
  {f | Alg_102 g T f}.Finite ∧ {f | Alg_102 g T f}.ncard ≤ size (submodule_dimension_bound_of_span g 2)

def germ_family_card_and_complexity_bound : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L s : ℕ) (t : Fin s → 𝒢.K) (h : 𝒢.K),
  𝒢.ArithmeticScaleConditions a X L 4 → s ≤ a → (∀ j, 𝒢.EquivariantDomainMap X L (t j)) → 𝒢.EquivariantDomainMap X L h → (shifted_coordinate_set 𝒢.D t h).Finite ∧
    (shifted_coordinate_set 𝒢.D t h).ncard ≤ (a + 1) ^ (2 * a + 1) ∧ ∀ u ∈ shifted_coordinate_set 𝒢.D t h, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 4) u

def number_field_valuation_condition_174 : Prop := ∀ (F α β : Type) [Field F] [NumberField F] [Fintype α] [Fintype β] (𝒢 : Germ F) (a L : ℕ)
  (y : α → 𝒢.K) (b : β → 𝒢.K), 𝒢.ArithmeticScaleConditions a 2 L 0 → card α + card β ≤ a → (∀ i, 𝒢.EquivariantDomainMap 2 L (y i)) → (∀ j, 𝒢.EquivariantDomainMap 2 L (b j)) →
  (∀ O : ValuationSubring 𝒢.K, rationals_and_tuple_mem_valuation_subring O y → ∃ j, 1 ≤ O.valuation (b j)) → ∀ (w : Place_1 F) (N : ℕ+),
    (∀ i, w.norm (𝒢.z.val (y i)) ≤ w.bound N) →
      ∃ j, b j ≠ 0 ∧ 1 ≤ w.bound (local_log_height N (size (L + submodule_dimension_bound_of_span a 4))) * w.norm (𝒢.z.val (b j))

def valuation_error_condition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L q s : ℕ) (t : Fin q → Fin s → 𝒢.K),
  𝒢.ArithmeticScaleConditions a 2 L 1 → q ≤ a → (∀ i j, t i j ≠ 0 ∧ 𝒢.EquivariantDomainMap 2 L (t i j)) →
  (∀ O : ValuationSubring 𝒢.K, (∀ c : ℚ, (c : 𝒢.K) ∈ O) → ∃ i, rationals_and_tuple_mem_valuation_subring O (t i)) →
    ∀ w : Place_1 F, ∃ i, ∀ j, w.norm (𝒢.z.val (t i j)) ≤ w.bound (local_log_height 1 (size (L + submodule_dimension_bound_of_span a 5)))

def local_germ_bound_of_derivative_valuations : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L s : ℕ) (t : Fin s → 𝒢.K) (b : 𝒢.K)
  (w : Place_1 F) (N : ℕ+), 𝒢.ArithmeticScaleConditions a 2 L 3 → (∀ j, 𝒢.EquivariantDomainMap 2 L (t j)) → 𝒢.EquivariantDomainMap 2 L b →
  (∀ j, w.norm (𝒢.z.val (t j)) ≤ w.bound N) → let N' := N ^ (𝒢.s + 1) * local_log_height N (size (L + submodule_dimension_bound_of_span a 5))
    (∀ Φ : Set 𝒢.K, Φ.Finite → s + Φ.ncard ^ 𝒢.s ≤ a → (∀ u ∈ Φ, 𝒢.EquivariantDomainMap 2 L u) → valuation_approximation_2 𝒢.D Φ t b →
      𝒢.local_germ_bound Φ N' w (-Real.log (w.norm (𝒢.z.val b)) - w.log_residue_norm)) ∧ (s + s ^ 𝒢.s ≤ a →
    (∀ O : ValuationSubring 𝒢.K, rationals_and_tuple_mem_valuation_subring O t → ∃ I : Fin 𝒢.s → Fin s, 1 ≤ O.valuation (b * exists_section_derivative_matrix 𝒢.D (t ∘ I))) →
      𝒢.local_germ_bound (Set.range t ∪ Set.range fun j => 1 + t j) N' w (-Real.log (w.norm (𝒢.z.val b))))

def germ_log_height_sum_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L q s m : ℕ) (t : Fin q → Fin s → 𝒢.K)
  (f : Fin q → 𝒢.K) (σ : Fin (𝒢.s + 1) → 𝒢.K), 𝒢.ArithmeticScaleConditions a 2 L 3 → s < a → 0 < m → m ≤ a → (∀ i j, 𝒢.EquivariantDomainMap 2 L (t i j)) →
  (∀ i, f i ≠ 0 ∧ 𝒢.EquivariantDomainMap 2 L (f i)) → (∀ l, 𝒢.EquivariantDomainMap 2 L (σ l)) → σ 0 ≠ 0 →
  (AlgebraicIndependent ℚ fun l : Fin 𝒢.s => σ l.succ / σ 0) →
  (∀ i (O : ValuationSubring 𝒢.K), rationals_and_tuple_mem_valuation_subring O (t i) → ∀ l, σ l * f i ^ m ∈ O) → ∀ (c : Place_1 F → Fin q) (N : ℕ+),
    (∀ (w : Place_1 F) j, w.norm (𝒢.z.val (t (c w) j)) ≤ w.bound N) → ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      size (L + submodule_dimension_bound_of_span a 3) * ((∑ᶠ w : Place_1 F, -Real.log (w.norm (𝒢.z.val (f (c w))))) +
        finrank ℚ F * (1 + 2 * Real.log (local_log_height N (size (L + submodule_dimension_bound_of_span a 5)) : ℕ)))

def local_valuation_model_condition : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (F : Type) [Field F] [Algebra k F]
  (P : V.FieldValuedPoint F), ∃ z : w_arith.V.FieldValuedPoint V.K F, z.val = P.value_1 ∧ (∀ f, f ∈ z.A ↔ formal_series_relation P.pt f) ∧ EffectiveHeightBounds.ChartedDeformationData z ∧
    Subfield.closure (z.A : Set V.K) = ⊤

def valuation_chart_cover_and_divisor_bounds : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (q s : ℕ) (𝒜 : V.PolynomialReconstructionConditions q s)
  (aev_100 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)), (∀ a b, aev_100 b (𝒜.τ a) = if a = b then 1 else 0) →
  (∀ O : ValuationSubring V.K, (∀ c : ℚ, (c : V.K) ∈ O) → ∃ i, rationals_and_tuple_mem_valuation_subring O (𝒜.t i)) ∧ ∀ i, (∃ x, x ∈ (𝒜.U i).1) →
    (∀ (K : V.CartierDivisor) (φ κ : V.K), K.is_admissible_volume_form (φ • plucker_coordinates 𝒜.τ) → K.regular_on_affine (𝒜.U i) κ →
      (∀ O : ValuationSubring V.K, rationals_and_tuple_mem_valuation_subring O (𝒜.t i) →
        ∃ I : Fin V.dim → Fin s, 1 ≤ O.valuation (κ / φ * exists_section_derivative_matrix aev_100 (𝒜.t i ∘ I))) ∧
      ∀ (D : V.CartierDivisor) (h : V.K), D.vojta_conjecture_for_places → D.regular_on_affine (𝒜.U i) h →
        valuation_approximation_2 aev_100 (shifted_coordinate_set aev_100 (𝒜.t i) h) (𝒜.t i) (κ / φ * h)) ∧
    ∀ (A : V.CartierDivisor) (m : ℕ) (f σ : V.K), A.regular_on_affine (𝒜.U i) f → A.Wei_100 m σ →
      ∀ O : ValuationSubring V.K, rationals_and_tuple_mem_valuation_subring O (𝒜.t i) → σ * f ^ m ∈ O

def valuation_index_bound (g j : ℕ) : ℕ := 2 ^ submodule_dimension_bound_of_span g 5 + (Nat.log 2 (j + 1) + 1)

def local_log_sum_error_transfer : Prop := ∀ e err, uniform_error_bound e err →
  effective_vojta_conjecture (fun g j d => e g (valuation_index_bound g j) d + tower_1 3 (submodule_dimension_bound_of_span g 3))
    fun g j d L => err g (valuation_index_bound g j) d L + (d * tower_1 4 (submodule_dimension_bound_of_span g 4) : ℕ)

def valuation_upper_bound : Prop := AbsoluteValueExtensionLaws → absolute_value_integral_condition → polynomial_family_hypothesis_2 → pol_104 → ∀ e err, uniform_error_bound e err → exponent_error_bound e err
def local_valuation_of_polynomial_jets : Prop := absolute_value_integral_condition → pol_104 → equivariant_domain_map_of_sized
def valuation_lower_bound : Prop := absolute_value_integral_condition → polynomial_family_hypothesis_2 → germ_family_card_and_complexity_bound
def height_bound_of_extension : Prop := AbsoluteValueExtensionLaws → absolute_value_integral_condition → exists_bounded_relation_with_nat_leading_coeff → number_field_valuation_condition_174
def valuation_equality_condition : Prop := AbsoluteValueExtensionLaws → absolute_value_integral_condition → number_field_valuation_condition_174 → valuation_error_condition_2
def log_height_of_extension_laws : Prop := AbsoluteValueExtensionLaws → absolute_value_integral_condition → polynomial_family_hypothesis_2 → number_field_valuation_condition_174 → local_germ_bound_of_derivative_valuations
def adapted_basis_valuation_height_bound : Prop := AbsoluteValueExtensionLaws → siegel_generator_iteration_bounds → bombieri_lang_height_conjecture_1 → IntegralMatrixWitness Lang_1.specialized_root_height_bound → absolute_value_integral_condition → pol_104 →
  number_field_valuation_condition_174 → germ_log_height_sum_bound
def has_finite_bad_places : Prop := exists_valuation_center_1 → number_field_valuation_approximation → number_field_extension_condition_11 → local_valuation_condition_3 → valuation_approximation_condition_4 →
  valuation_chart_cover_and_divisor_bounds
def valuation_extension_of_uniform_error_bounds : Prop := AbsoluteValueExtensionLaws → adapted_derivation_basis → absolute_value_integral_condition → local_valuation_model_condition → valuation_chart_cover_and_divisor_bounds → equivariant_domain_map_of_sized → adapted_basis_valuation_condition →
  germ_family_card_and_complexity_bound → valuation_error_condition_2 → local_germ_bound_of_derivative_valuations → germ_log_height_sum_bound → (∀ e err, uniform_error_bound e err → exponent_error_bound e err) →
  local_log_sum_error_transfer
def valuation_growth_reduction : Prop := AbsoluteValueExtensionLaws → adapted_derivation_basis → local_valuation_model_condition → valuation_chart_cover_and_divisor_bounds → valuation_error_condition_2 → vojta_conjecture vojta_parameter_bound
def vojta_conjecture_reduction : Prop := local_log_sum_error_transfer → degree_growth_exponent_condition → vojta_conjecture vojta_parameter_bound → effective_vojta_with_index_bound ∧ vojta_bound_and_conjecture
def number_field_valuation_comparison_2 : Prop := absolute_value_integral_condition → integral_absolute_value_condition_4 → absolute_value_integrality_condition_2 → pol_104 → degree_growth_exponent_condition →
  EffectiveHeightBounds.degree_height_bound_condition arithmetic_dimension_bound arithmetic_dimension_bound
def uniform_growth_of_height_and_specialization : Prop := bombieri_lang_height_conjecture_1 → degree_growth_exponent_condition → EffectiveHeightBounds.uniform_growth_condition_3 arithmetic_dimension_bound arithmetic_dimension_bound

end w_arith.V.number_field_polynomial_2

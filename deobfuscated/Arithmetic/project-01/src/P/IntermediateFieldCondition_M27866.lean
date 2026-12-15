import P.RelationPathCondition_M46917
import P.WeightedIrreducibilityBounds_M89907
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.K
open MvPolynomial Module
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)

def relative_field_condition : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ ArithmeticPolynomials_5.Q.T 20 (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι base_field)), 2 ≤ T → PolynomialGrowthFiltration S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι base_field)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra base_field Ω] (z : ι → Ω), Top S z → eval_eq_zero_of_mapped_theta_vanishing base_field z ∈ Ps) ∧ ∀ a : ι → base_field, power_series_evaluation_condition S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra base_field Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ eval_eq_zero_of_mapped_theta_vanishing base_field z ≤ eval_eq_zero_of_mapped_theta_vanishing base_field a
def intermediate_field_condition_57 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ ArithmeticPolynomials_5.Q.T 20 (Fintype.card ι + Fintype.card κ), ∀ (T : ℕ) (S : Set (MvPolynomial ι base_field)) (Ω : Type) [Field Ω]
  [Algebra base_field Ω] (z : ι → Ω) (q : κ → MvPolynomial ι base_field), 2 ≤ T → PolynomialGrowthFiltration S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ compatible_level_coordinates (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ base_field, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def number_field_condition_39 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ ArithmeticPolynomials_5.Q.T 20 (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι base_field)) (Ω : Type) [Field Ω]
  [Algebra base_field Ω] (z : ι → Ω), 2 ≤ T → PolynomialGrowthFiltration S T → Top S z → ∃ r : MvPolynomial ι base_field, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → base_field, power_series_evaluation_condition S a → eval a r ≠ 0 → eval_eq_zero_of_mapped_theta_vanishing base_field z ≤ eval_eq_zero_of_mapped_theta_vanishing base_field a
def field_extension_condition_15 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ ArithmeticPolynomials_5.Q.T 20 (Fintype.card ι + Fintype.card κ), ∀ (T : ℕ) (S : Set (MvPolynomial ι base_field)) (Ω : Type) [Field Ω]
  [Algebra base_field Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι base_field), 2 ≤ T → PolynomialGrowthFiltration S T → Top S z →
  (∀ i, NaturalScalarFamilyCondition base_field (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ base_field, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, finite_place_sum base_field (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      finite_place_sum base_field (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def intermediate_field_condition_18 : Prop := ∀ N, ∃ c ≤ ArithmeticPolynomials_5.Q.T 20 N, ∀ (T : ℕ) (S : Set (BinaryPolynomial_1 N)) (Ω : Type) [Field Ω] [Algebra base_field Ω] (ξ : Fin N → Ω), 2 ≤ T →
  PolynomialGrowthFiltration S T → compatible_level_coordinates ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, NaturalScalarFamilyCondition base_field ξ (η l)}.encard ≤ (T ^ c : ℕ)
def subfield_comparison_condition : Prop := ∀ N, ∃ c ≤ ArithmeticPolynomials_5.Q.T 20 N, ∀ (T : ℕ) (S : Set (BinaryPolynomial_1 N)), 2 ≤ T → PolynomialGrowthFiltration S T → ∃ q q' : scaled_corrections_mem_valuation_subring N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → base_field, power_series_evaluation_condition S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra base_field Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), compatible_level_coordinates ξ ∧ compatible_level_coordinates η ∧
      power_series_evaluation_condition S (Sum.elim ξ η) ∧ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim ξ η) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim a b)
def intermediate_field_condition_11 : Prop := ∀ N, ∃ c ≤ ArithmeticPolynomials_5.Q.T 20 N, ∀ (T : ℕ) (S : Set (BinaryPolynomial_1 N)) (Φ : E291425.DifferentialLieComparison base_field N) (Ω : Type) [Field Ω] [Algebra base_field Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField base_field Ω), 2 ≤ T → PolynomialGrowthFiltration S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (arithmeticAction_1 Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, NaturalScalarFamilyCondition base_field ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin base_field (Set.range (arithmeticAction_1 Φ η))) → (∃ l, ¬ NaturalScalarFamilyCondition base_field ξ (arithmeticAction_1 Φ η l)) → Φ.d ≤ T ^ c
def arithmetic_tower_condition : Prop := ∀ N, ∃ c ≤ ArithmeticPolynomials_5.Q.T 20 N, ∀ (T : ℕ) (S : Set (BinaryPolynomial_1 N)) (Ω : Type) [Field Ω] [Algebra base_field Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  PolynomialGrowthFiltration S T → Top S (Sum.elim ξ η) → compatible_level_coordinates ξ → (∀ l, NaturalScalarFamilyCondition base_field ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank base_field (PolarizedPeriodData base_field ξ η p a) ∧
      finrank base_field (PolarizedPeriodData base_field ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def number_field_compatibility_1 : Prop := ∀ N, ∃ c ≤ ArithmeticPolynomials_5.Q.T 20 N, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i
def number_field_adjoin_condition_6 : Prop := ∀ N, ∃ c ≤ ArithmeticPolynomials_5.Q.T 40 N, ∀ E p₀ D θ (μ : PlaceAveragingData E p₀ D θ) [FiniteDimensional ℚ E]
  (Φ Φ' : E291425.DifferentialLieComparison base_field N) (Ω : Type) [Field Ω] [Algebra base_field Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (cc : μ.X → base_field) ψ B,
  2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → compatible_level_coordinates ξ → bounded_correction_condition E R ψ B → aeval η B ≠ 0 →
  coordinate_pair_predicate_condition ξ η (Φ.d ^ c) (fun a b => WeightedIrreducibilityBounds Φ H a ∧ WeightedIrreducibilityBounds Φ' H b ∧ μ.loc_100 cc ψ a b ≤ β₀) → ∃ q : BinaryPolynomial_1 N, q.totalDegree ≤ Φ.d ^ c ∧
    aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b, eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim ξ η) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 →
      WeightedIrreducibilityBounds Φ H a → WeightedIrreducibilityBounds Φ' H b → μ.loc_100 cc ψ a b ≤ β₀ + 1 / R
def number_field_generator_condition_1 : Prop := ∀ N, ∃ c ≤ ArithmeticPolynomials_5.Q.T 40 N, ∀ (S : Set (BinaryPolynomial_1 N)) (Φ Φ' : E291425.DifferentialLieComparison base_field N) (Ω : Type) [Field Ω] [Algebra base_field Ω]
  (ξ η : Fin N → Ω) (R : ℕ) (U h₀ : ℝ), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → 1 ≤ U → 0 ≤ h₀ → PolynomialGrowthFiltration S R → Top S (Sum.elim ξ η) →
  compatible_level_coordinates ξ → (∀ l, NaturalScalarFamilyCondition base_field ξ (η l)) →
  coordinate_pair_predicate_condition ξ η (Φ.d ^ c) (fun a b => IsTerm Φ U a ∧ IsTerm Φ' U b ∧ computable_triple_fst (arithmeticAction_1 Φ a) ≤ U ∧ ∀ l, ad_action_eq_commutator (arithmeticAction_1 Φ' b l) ≤ h₀) →
  ∃ q : BinaryPolynomial_1 N, q.totalDegree ≤ Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
    eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim ξ η) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → IsTerm Φ U a → IsTerm Φ' U b →
      ∀ l, ad_action_eq_commutator (arithmeticAction_1 Φ' b l) ≤ (1 + 1 / R) * h₀ + R ^ c * (U + computable_triple_fst (arithmeticAction_1 Φ a))
def number_field_degree_condition_34 : Prop := ∀ N, ∃ c ≤ ArithmeticPolynomials_5.Q.T 40 N, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : DifferentialLieComparison K N e) (X Y : Set (finite_coordinate_space K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.PrimitiveElementPresentation X Y → wit_100 U X → wit_100 U Y → GeneralPosition_1 (e ^ c) X → ∀ σ g, Lift σ f g → ∀ a, den g a ≠ 0 →
    e * computable_triple_fst a ≤ computable_triple_fst (arithmeticAction_1 g a) + e ^ c * U
def number_field_subextension_condition_6 : Prop := ∀ N, ∃ c ≤ ArithmeticPolynomials_5.Q.T 40 N, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : DifferentialLieComparison K N e) (X Y : Set (finite_coordinate_space K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.PrimitiveElementPresentation X Y → wit_100 U X → wit_100 U Y → GeneralPosition_1 (e ^ c) X → ∃ (n m : ℕ) (A : Fin n → MvPolynomial (Fin N) K),
    n ≤ e ^ c ∧ m ≤ e ^ c ∧ (∀ i, A i ≠ 0 ∧ (A i).totalDegree ≤ e ^ c) ∧ ∀ σ g, Lift σ f g →
      FilteredValuationUnit g (e ^ c) (fun i => map σ (A i)) m ∧ ∀ (a : Fin N → K) (t : K), t • rational_matrix_bound_base a ∈ X → ∀ i,
        ad_action_eq_commutator (valuation_bound_weighted_family g (map σ (A i)) m (σ ∘ a)) ≤ e ^ c * U
def bounded_degree_rational_coordinate_formula : Prop := ∀ N c₀, ∃ L k : ℕ, L + k ≤ ArithmeticPolynomials_5.Q.T (105 + 20 * N) (N + c₀) ∧ ∀ W, k ≤ W → ∀ w : NumberFieldApproximationData N L W c₀ (W ^ k), ∃ (q q' : scaled_corrections_mem_valuation_subring N) (G : Fin N → scaled_corrections_mem_valuation_subring N), q ≠ 0 ∧
  q' ≠ 0 ∧ q.totalDegree ≤ W ^ k ∧ q'.totalDegree ≤ W ^ k ∧ (∀ l, (G l).totalDegree ≤ W ^ k) ∧
    ∀ a b, w.Dg a b → eval a q ≠ 0 → eval b q' ≠ 0 → ∀ l, eval a q * b l = eval a (G l)
end AlgebraicCoordinates_1.K

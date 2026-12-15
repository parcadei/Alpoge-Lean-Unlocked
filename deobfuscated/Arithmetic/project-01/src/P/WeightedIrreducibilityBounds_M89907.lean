import P.ArithmeticAction_M12807
import P.ArithmeticAction_M01324
import P.BinaryPolynomial_M57542
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.K
open MvPolynomial Module
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)

variable {N : ℕ}
instance exists_extension_matrix_data {ι : Type} [Fintype ι] (x : ι → base_field) : NumberField (IntermediateField.adjoin ℚ (Set.range x)) :=
  { to_finiteDimensional :=
      IntermediateField.finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral }
def norm_kernel_descent {ι : Type} [Fintype ι] (x : ι → base_field) : ℝ :=
  Height.logHeight (fun i => (⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ :
    IntermediateField.adjoin ℚ (Set.range x))) / finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))
def ad_action_eq_commutator (u : base_field) : ℝ := norm_kernel_descent ![u, 1]
def computable_triple_fst (a : Fin N → base_field) : ℝ := norm_kernel_descent (rational_matrix_bound_base a)
structure PlaceAveragingData (E : IntermediateField ℚ base_field) (p₀ D : ℕ) (θ : ℝ) where
  X : Type
  v : X → AbsoluteValue base_field ℝ
  τ : X → base_field ≃+* base_field
  M : (X → ℝ) →ₗ[ℝ] ℝ
  nonarchimedean_sum_le_one_mul : ∀ x, IsNonarchimedean (v x)
  int : ∀ x (n : ℕ), 1 ≤ n → n ≤ p₀ → v x n = 1
  law : ∀ x a, τ x a ∈ E → v x a ≤ 1 → v x (τ x a - a) < 1
  field_tower_derivation_property_of_uniformity : ∀ x a, (minpoly ℚ a).natDegree ≤ D → v x a < 1 → v x a ≤ Real.exp (-1)
  eventually_norm_sub_fderiv_le_second_variable : ∀ x, ∃ ϖ, v x ϖ = Real.exp (-1)
  one : M 1 = 1
  pos : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → (∃ C, ∀ x, f x ≤ C) → 0 ≤ M f
  matrix_specialization_of_nonzero_coord : ∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) base_field) (f : X → ℝ), A.det ≠ 0 → (∃ C, ∀ x, |f x| ≤ C) →
    (∀ x, f x ≤ NumberFieldPolynomials_1.local_derivation_defect (v x) A) → θ * M f ≤ ∑ i, norm_kernel_descent (A i) + r * Real.log r
def map_polynomial_family_comp (v : AbsoluteValue base_field ℝ) (u u' : base_field) : ℝ :=
  Real.log (max 1 (Real.exp 1 * (v (u - u') / (max (v u) 1 * max (v u') 1))))
variable {E : IntermediateField ℚ base_field} {p₀ D : ℕ} {θ : ℝ}
def PlaceAveragingData.finite_place_discrepancy (μ : PlaceAveragingData E p₀ D θ) (a b : μ.X → base_field) : ℝ := μ.M fun x => map_polynomial_family_comp (μ.v x) (a x) (b x)
def PlaceAveragingData.loc_100 (μ : PlaceAveragingData E p₀ D θ) (c : μ.X → base_field) (ψ : (Fin N → base_field) → base_field) (a b : Fin N → base_field) : ℝ :=
  μ.finite_place_discrepancy (fun x => (μ.τ x).symm (c x * ψ (μ.τ x ∘ a))) fun x => c x * ψ b
def bounded_correction_condition (E : IntermediateField ℚ base_field) (T : ℕ) (ψ : (Fin N → base_field) → base_field) (B : scaled_corrections_mem_valuation_subring N) : Prop := ∃ A : scaled_corrections_mem_valuation_subring N, LocalAutomorphismCompatibility E A ∧ LocalAutomorphismCompatibility E B ∧
  A.totalDegree ≤ T ∧ B.totalDegree ≤ T ∧ ∀ y, eval y B ≠ 0 → ψ y = eval y A / eval y B
def coordinate_pair_predicate_condition {Ω : Type} [Field Ω] [Algebra base_field Ω] (ξ η : Fin N → Ω) (k : ℕ) (P : (Fin N → base_field) → (Fin N → base_field) → Prop) : Prop :=
  ∀ q : BinaryPolynomial_1 N, q.totalDegree ≤ k → aeval (Sum.elim ξ η) q ≠ 0 → ∃ a b, P a b ∧
    eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim ξ η) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim a b) ∧ eval (Sum.elim a b) q ≠ 0
def WeightedIrreducibilityBounds (Φ : E291425.DifferentialLieComparison base_field N) (H : ℝ) (a : Fin N → base_field) : Prop := den Φ a ≠ 0 ∧ computable_triple_fst a ≤ H ∧ computable_triple_fst (arithmeticAction_1 Φ a) ≤ H
def IsTerm (Φ : E291425.DifferentialLieComparison base_field N) (U : ℝ) (a : Fin N → base_field) : Prop := den Φ a ≠ 0 ∧ computable_triple_fst a ≤ computable_triple_fst (arithmeticAction_1 Φ a) + U
def valuation_bound_weighted_family (f : E291425.DifferentialLieComparison base_field N) (A : scaled_corrections_mem_valuation_subring N) (m : ℕ) (y : Fin N → base_field) : base_field := eval y A / den f y ^ m
def FilteredValuationUnit (f : E291425.DifferentialLieComparison base_field N) (n₀ : ℕ) {n : ℕ} (A : Fin n → scaled_corrections_mem_valuation_subring N) (m : ℕ) : Prop := ∀ v : AbsoluteValue base_field ℝ,
  IsNonarchimedean v → (∀ j : ℕ, 1 ≤ j → j ≤ n₀ → v j = 1) → ∀ y y', den f y ≠ 0 → den f y' ≠ 0 → arithmeticAction_1 f y = arithmeticAction_1 f y' →
    (∀ i, ∃ u, v (valuation_bound_weighted_family f (A i) m y - u) < v u ∧ v (valuation_bound_weighted_family f (A i) m y' - u) < v u) → y = y'
def Lift {K : Type} [Field K] {e : ℕ} (σ : K →+* base_field) (f : DifferentialLieComparison K N e) (g : E291425.DifferentialLieComparison base_field N) : Prop :=
  g.d = e ∧ ∀ i, g.F i = map σ (f.F i)

structure ProjectiveBoxChart (L : Type) [Field L] [NumberField L] (p₀ : ℕ) where
  S : Finset (NumberField.FinitePlace L)
  p : NumberField.FinitePlace L → ℕ
  τ : NumberField.FinitePlace L → L ≃+* L
  prime : ∀ w ∈ S, (p w).Prime ∧ p₀ < p w ∧ w (p w : L) < 1
  law : ∀ w ∈ S, ∀ a, w (τ w a) = w a ∧ (w a ≤ 1 → w (τ w a - a) < 1)
def WronskianValuationBounds {K : Type} [Field K] (σ σ' : K →+* base_field) (p₀ : ℕ) (θ : ℝ) : Prop := ∀ Y : Finset base_field,
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* base_field) (s s' : K →+* L), j.comp s = σ ∧ j.comp s' = σ' ∧
    (∀ y ∈ Y, y ∈ j.range) ∧ ∃ Λ : ProjectiveBoxChart L p₀, (∀ w ∈ Λ.S, ∀ a, Λ.τ w (s a) = s' a) ∧
      θ * finrank ℚ L ≤ ∑ w ∈ Λ.S, -Real.log (w (Λ.p w : L))

def cubic_relation_height_bound : Prop := (∀ (L ι : Type) [Field L] [NumberField L] [Fintype ι] (j : L →+* base_field) (x : ι → L),
    norm_kernel_descent (j ∘ x) = Height.logHeight x / finrank ℚ L) ∧
  (∀ N (a : Fin N → base_field), 0 ≤ computable_triple_fst a ∧ (∀ l, ad_action_eq_commutator (a l) ≤ computable_triple_fst a) ∧ ∀ H : ℝ, (∀ l, ad_action_eq_commutator (a l) ≤ H) → computable_triple_fst a ≤ N * H) ∧
  ∀ (ι : Type) (s : Finset ι) (u : base_field) (t : ι → base_field) (H : ℝ), ad_action_eq_commutator u ≤ H → (∀ i ∈ s, ad_action_eq_commutator (t i) ≤ H) →
    ad_action_eq_commutator (∑ i ∈ s, (u - t i)) ≤ s.card * (2 * H + 2)
def place_averaging_of_connected_invariant_open : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ σ' : K →+* base_field) (p₀ D : ℕ) (θ : ℝ)
  (E : IntermediateField ℚ base_field) [FiniteDimensional ℚ E], 0 < θ → 1 ≤ D → WronskianValuationBounds σ σ' p₀ θ → ∃ μ : PlaceAveragingData E p₀ D (θ / D), ∀ x a, μ.τ x (σ a) = σ' a
def substitution_intermediate_valuation_condition : Prop := ∀ (K : Type) [Field K] (p₀ : ℕ) (θ : ℝ) (σ σ' : K →+* base_field), WronskianValuationBounds σ σ' p₀ θ → WronskianValuationBounds σ' σ p₀ θ
def eliminant_differential_continuity_condition : Prop := ∀ (K : Type) [Field K] [NumberField K] (p₀ : ℕ) (θ : ℝ) (K₁ : IntermediateField ℚ K), 0 ≤ θ →
  (∀ σ σ' : K →+* base_field, WronskianValuationBounds σ σ' p₀ θ → ∀ a ∈ K₁, σ a = σ' a) →
    number_field_real_constant_1 K₁ ≤ (finrank ℚ K : ℝ) ^ 2 * ((finrank ℚ K : ℝ) ^ 2 * θ + 2 * p₀)
def absolute_value_height_condition_6 : Prop := ∀ E p₀ D θ (μ : PlaceAveragingData E p₀ D θ), (∀ a b, μ.finite_place_discrepancy a b = μ.finite_place_discrepancy b a) ∧
  (∀ a b c, μ.finite_place_discrepancy a c ≤ μ.finite_place_discrepancy a b + μ.finite_place_discrepancy b c) ∧ ∀ [FiniteDimensional ℚ E],
    finrank ℚ E ^ 2 ≤ D → ∀ u : μ.X → base_field, (∀ x, u x ∈ E) → μ.finite_place_discrepancy (fun x => (μ.τ x).symm (u x)) u = 0
def exists_nonexceptional_coordinate_ratios : Prop := ∀ E p₀ D θ (μ : PlaceAveragingData E p₀ D θ) [FiniteDimensional ℚ E] (M : ℕ), 0 < θ → 1 ≤ M →
  finrank ℚ E ≤ D → ∃ c : Fin (2 * M + 1) → μ.X → base_field, (∀ i x, c i x ∈ E) ∧ ∀ (J : Type) (s : Finset J) (u t : J → base_field)
    (H ε : ℝ), (∀ j ∈ s, u j ∈ E ∧ u j ≠ 0 ∧ ad_action_eq_commutator (u j) ≤ H ∧ ∀ i, μ.finite_place_discrepancy (fun x => c i x * u j) (fun x => c i x * t j) ≤ ε) →
    s.card * ((2 * M + 1) * ε + (2 * H + 4) / (θ * M)) < 1 → ∃ x, ∀ j ∈ s, μ.v x (t j - u j) < μ.v x (u j)
def irreducibility_number_field_prime_condition : Prop := ∀ N, ∃ c : ℕ, ∀ E p₀ D θ (μ : PlaceAveragingData E p₀ D θ) [FiniteDimensional ℚ E]
  (Φ Φ' : E291425.DifferentialLieComparison base_field N) (Ω : Type) [Field Ω] [Algebra base_field Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (cc : μ.X → base_field) ψ B,
  2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → compatible_level_coordinates ξ → bounded_correction_condition E R ψ B → aeval η B ≠ 0 →
  coordinate_pair_predicate_condition ξ η (Φ.d ^ c) (fun a b => WeightedIrreducibilityBounds Φ H a ∧ WeightedIrreducibilityBounds Φ' H b ∧ μ.loc_100 cc ψ a b ≤ β₀) → ∃ q : BinaryPolynomial_1 N, q.totalDegree ≤ Φ.d ^ c ∧
    aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b, eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim ξ η) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 →
      WeightedIrreducibilityBounds Φ H a → WeightedIrreducibilityBounds Φ' H b → μ.loc_100 cc ψ a b ≤ β₀ + 1 / R
def number_field_absolute_value_condition_17 : Prop := ∀ N, ∃ c : ℕ, ∀ (S : Set (BinaryPolynomial_1 N)) (Φ Φ' : E291425.DifferentialLieComparison base_field N) (Ω : Type) [Field Ω] [Algebra base_field Ω]
  (ξ η : Fin N → Ω) (R : ℕ) (U h₀ : ℝ), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → 1 ≤ U → 0 ≤ h₀ → PolynomialGrowthFiltration S R → Top S (Sum.elim ξ η) →
  compatible_level_coordinates ξ → (∀ l, NaturalScalarFamilyCondition base_field ξ (η l)) →
  coordinate_pair_predicate_condition ξ η (Φ.d ^ c) (fun a b => IsTerm Φ U a ∧ IsTerm Φ' U b ∧ computable_triple_fst (arithmeticAction_1 Φ a) ≤ U ∧ ∀ l, ad_action_eq_commutator (arithmeticAction_1 Φ' b l) ≤ h₀) →
  ∃ q : BinaryPolynomial_1 N, q.totalDegree ≤ Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
    eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim ξ η) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → IsTerm Φ U a → IsTerm Φ' U b →
      ∀ l, ad_action_eq_commutator (arithmeticAction_1 Φ' b l) ≤ (1 + 1 / R) * h₀ + R ^ c * (U + computable_triple_fst (arithmeticAction_1 Φ a))
def number_field_absolute_value_comparison : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : DifferentialLieComparison K N e) (X Y : Set (finite_coordinate_space K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.PrimitiveElementPresentation X Y → wit_100 U X → wit_100 U Y → GeneralPosition_1 (e ^ c) X → ∀ σ g, Lift σ f g → ∀ a, den g a ≠ 0 →
    e * computable_triple_fst a ≤ computable_triple_fst (arithmeticAction_1 g a) + e ^ c * U
def integer_polynomial_root_and_separation_bounds : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : DifferentialLieComparison K N e) (X Y : Set (finite_coordinate_space K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.PrimitiveElementPresentation X Y → wit_100 U X → wit_100 U Y → GeneralPosition_1 (e ^ c) X → ∃ (n m : ℕ) (A : Fin n → MvPolynomial (Fin N) K),
    n ≤ e ^ c ∧ m ≤ e ^ c ∧ (∀ i, A i ≠ 0 ∧ (A i).totalDegree ≤ e ^ c) ∧ ∀ σ g, Lift σ f g →
      FilteredValuationUnit g (e ^ c) (fun i => map σ (A i)) m ∧ ∀ (a : Fin N → K) (t : K), t • rational_matrix_bound_base a ∈ X → ∀ i,
        ad_action_eq_commutator (valuation_bound_weighted_family g (map σ (A i)) m (σ ∘ a)) ≤ e ^ c * U

def mem_of_iterate_smul_relation {Ω : Type} [Field Ω] [Algebra base_field Ω] (f : ℕ → E291425.DifferentialLieComparison base_field N) (j : ℕ) (a : Fin N → Ω) (n : ℕ) : Fin N → Ω :=
  Nat.rec a (fun n b => arithmeticAction_1 (f (j + n)) b) n
def AffineRelationSystem {Ω : Type} [Field Ω] [Algebra base_field Ω] (f : ℕ → E291425.DifferentialLieComparison base_field N) (j n : ℕ) (a : Fin N → Ω) : Prop :=
  ∀ i < n, den (f (j + i)) (mem_of_iterate_smul_relation f j a i) ≠ 0
structure NumberFieldApproximationData (N L W c₀ p₀ : ℕ) where
  (D : ℕ) (θ U : ℝ)
  E : IntermediateField ℚ base_field
  μ : PlaceAveragingData E p₀ D θ
  fin : FiniteDimensional ℚ E
  (f f' : ℕ → E291425.DifferentialLieComparison base_field N)
  Dg : (Fin N → base_field) → (Fin N → base_field) → Prop
  (n m : ℕ → ℕ)
  A : ∀ j, Fin (n j) → scaled_corrections_mem_valuation_subring N
  degree_and_square_le : finrank ℚ E ≤ W ∧ finrank ℚ E ^ 2 ≤ D
  hU : 1 ≤ U ∧ U ≤ θ * W ^ c₀
  deg : ∀ j < L, W ≤ (f j).d ∧ (f j).d ≤ W ^ 2 ∧ (f' j).d = (f j).d ∧ ∀ i, LocalAutomorphismCompatibility E ((f' j).F i)
  cr : ∀ j < L, ∀ a, (den (f j) a ≠ 0 → W * computable_triple_fst a ≤ computable_triple_fst (arithmeticAction_1 (f j) a) + U) ∧
    (den (f' j) a ≠ 0 → W * computable_triple_fst a ≤ computable_triple_fst (arithmeticAction_1 (f' j) a) + U)
  matrix_bound_of_embedding_weights : ∀ j < L, n j ≤ W ^ c₀ ∧ m j ≤ W ^ c₀ ∧ FilteredValuationUnit (f' j) (W ^ c₀) (A j) (m j) ∧
    ∀ i, LocalAutomorphismCompatibility E (A j i) ∧ (A j i).totalDegree ≤ W ^ c₀
  dg : ∀ a b, Dg a b → AffineRelationSystem f 0 L a ∧ AffineRelationSystem f' 0 L b ∧ ∀ j ≤ L, computable_triple_fst (mem_of_iterate_smul_relation f 0 a j) ≤ U ∧ computable_triple_fst (mem_of_iterate_smul_relation f' 0 b j) ≤ U ∧
    (∀ l, mem_of_iterate_smul_relation f 0 a j l ∈ E ∧ mem_of_iterate_smul_relation f' 0 b j l ∈ E) ∧ (∀ x, μ.τ x ∘ mem_of_iterate_smul_relation f 0 a j = mem_of_iterate_smul_relation f' 0 b j) ∧
    (j < L → ∀ i, eval (mem_of_iterate_smul_relation f' 0 b j) (A j i) ≠ 0 ∧ ad_action_eq_commutator (valuation_bound_weighted_family (f' j) (A j i) (m j) (mem_of_iterate_smul_relation f' 0 b j)) ≤ U)
def bounded_hypersurface_condition_2 : Prop := ∀ N c₀, ∃ L k : ℕ, ∀ W, k ≤ W → ∀ w : NumberFieldApproximationData N L W c₀ (W ^ k), ∃ (q q' : scaled_corrections_mem_valuation_subring N) (G : Fin N → scaled_corrections_mem_valuation_subring N), q ≠ 0 ∧
  q' ≠ 0 ∧ q.totalDegree ≤ W ^ k ∧ q'.totalDegree ≤ W ^ k ∧ (∀ l, (G l).totalDegree ≤ W ^ k) ∧
    ∀ a b, w.Dg a b → eval a q ≠ 0 → eval b q' ≠ 0 → ∀ l, eval a q * b l = eval a (G l)
def arithmetic_polynomial_hypothesis_2 : Prop := extend_with_witnesses → intermediate_field_valuation_bound_6 → intermediate_field_valuation_extension_property → valued_field_generation_condition → local_conjugate_weight_compatibility → height_bound_condition_3 → valuation_extension_hypothesis_5 → scalar_extension_hypothesis → valuation_extension_assumption → cubic_relation_height_bound → absolute_value_height_condition_6 → exists_nonexceptional_coordinate_ratios → irreducibility_number_field_prime_condition → number_field_absolute_value_condition_17 → bounded_hypersurface_condition_2
def analytic_extension_of_exponential_coordinates : Prop := cubic_relation_height_bound → place_averaging_of_connected_invariant_open → substitution_intermediate_valuation_condition → eliminant_differential_continuity_condition → number_field_absolute_value_comparison → integer_polynomial_root_and_separation_bounds → bounded_hypersurface_condition_2 → ∀ N, intermediate_field_boundedness N

end AlgebraicCoordinates_1.K

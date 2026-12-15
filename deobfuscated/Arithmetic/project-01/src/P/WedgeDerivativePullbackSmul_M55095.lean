import P.ArithmeticAction_M26055
import P.TypeARootRelations_M54055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.RationalBoxApproximation
open Polynomial NumberField Height Module Filter Topology
open scoped Classical

section Defs
variable {K : Type} [Field K] {de : ℕ}

def adapted_coordinate_lift (v : Fin 2 → K) : Option K := if v 1 = 0 then none else some (v 0 / v 1)

def prime_degree_bounds_map_cast_int_matrix (f : HomogeneousBinaryMap K de) (x : Option K) : Option K := adapted_coordinate_lift (f.arithmeticAction_1 (derivation_embedding_entry_1 x))

def vanishing_of_homogeneous_saturation (F : MvPolynomial (Fin 2) K) : K[X] := MvPolynomial.aeval ![X, 1] F

variable [NumberField K]

def wed_100 (f : HomogeneousBinaryMap K de) (v : Fin 2 → K) : ℝ :=
  limUnder atTop fun n : ℕ => logHeight (f.arithmeticAction_1^[n] v) / (de : ℝ) ^ n

def hom_100 (f : HomogeneousBinaryMap K de) : ℝ := finrank ℚ K + binary_pair_height de ![f.F, f.G]

theorem binary_map_height_eq (f : HomogeneousBinaryMap K de) (x : Option K) : binary_map_height f x = wed_100 f (derivation_embedding_entry_1 x) := rfl

end Defs

def integer_exponent_data : Prop := ∀ (K : Type) [Field K] (de : ℕ) (f : HomogeneousBinaryMap K de),
  (vanishing_of_homogeneous_saturation f.F).natDegree ≤ de ∧ (vanishing_of_homogeneous_saturation f.G).natDegree ≤ de ∧ IsCoprime (vanishing_of_homogeneous_saturation f.F) (vanishing_of_homogeneous_saturation f.G) ∧
  ((vanishing_of_homogeneous_saturation f.F).coeff de ≠ 0 ∨ (vanishing_of_homogeneous_saturation f.G).coeff de ≠ 0) ∧
  (∀ k : Fin (de + 1), indexed_coefficients de ![f.F, f.G] (0, k) = (vanishing_of_homogeneous_saturation f.F).coeff k ∧
    indexed_coefficients de ![f.F, f.G] (1, k) = (vanishing_of_homogeneous_saturation f.G).coeff k) ∧
  (∀ v i, f.arithmeticAction_1 v i = ∑ k : Fin (de + 1), indexed_coefficients de ![f.F, f.G] (i, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) ∧
  (∀ x, f.arithmeticAction_1 ![x, 1] = ![(vanishing_of_homogeneous_saturation f.F).eval x, (vanishing_of_homogeneous_saturation f.G).eval x]) ∧
  (∀ v, v ≠ 0 → f.arithmeticAction_1 v ≠ 0) ∧ ∀ (c : K) v, f.arithmeticAction_1 (c • v) = c ^ de • f.arithmeticAction_1 v

def FreeGradedGenerators : Prop := ∀ (K L ι : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Fintype ι] (s : K →+* L)
  (x : ι → K), finrank ℚ K * logHeight (fun i => s (x i)) = finrank ℚ L * logHeight x

def lie_word_functionals : Prop := ∀ de, 1 ≤ de → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de) (v : Fin 2 → K),
  v ≠ 0 → |logHeight (f.arithmeticAction_1 v) - de * logHeight v| ≤ C * hom_100 f

def lie_word_functional_list : Prop := ∀ de, 2 ≤ de → ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de)
  (v : Fin 2 → K), v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.arithmeticAction_1^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (wed_100 f v)) ∧
    0 ≤ wed_100 f v ∧ |wed_100 f v - logHeight v| ≤ C * hom_100 f ∧ wed_100 f (f.arithmeticAction_1 v) = de * wed_100 f v ∧
    (∀ c : K, c ≠ 0 → wed_100 f (c • v) = wed_100 f v) ∧ wed_100 f (derivation_embedding_entry_1 (adapted_coordinate_lift v)) = wed_100 f v

def analytic_index_list_1 : Prop := ∀ de, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de) (u : GL (Fin 2) K),
  ∃ g : HomogeneousBinaryMap K de, hom_100 g = finrank ℚ K + binary_pair_height de (transform_binary_pair_1 u f.F f.G) ∧ size g = size f ∧
    ∀ v, g.arithmeticAction_1 (u.1.mulVec v) = u.1.mulVec (f.arithmeticAction_1 v) ∧ (v ≠ 0 → wed_100 g (u.1.mulVec v) = wed_100 f v)

def valued_number_field_extension_property : Prop := ∀ (K : Type) [Field K] (de n : ℕ) (f : HomogeneousBinaryMap K de),
  ∃ g : HomogeneousBinaryMap K (de ^ n), ∀ v, g.arithmeticAction_1 v = f.arithmeticAction_1^[n] v

def observable_filtration_of_binary_height_bound : Prop := ∀ (L : Type) [Field L] [NumberField L] (n : ℕ) (g : HomogeneousBinaryMap L n) (U : ℝ) (A : Set L), 1 ≤ n →
  (∀ x ∈ A, logHeight₁ x + logHeight (g.arithmeticAction_1 ![x, 1]) ≤ 2 * U) → ObservableFiltrationHypotheses U n A

def CompatibleReductionLift {K L : Type} [Field K] [Field L] {de : ℕ} (s : K →+* L) (f : HomogeneousBinaryMap K de) (g : HomogeneousBinaryMap L de) : Prop :=
  ∃ c : L, c ≠ 0 ∧ g.F = MvPolynomial.C c * f.F.map s ∧ g.G = MvPolynomial.C c * f.G.map s

def arithmetic_polynomial_hypothesis_4 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L) (de : ℕ)
  (f : HomogeneousBinaryMap K de), ∃ g : HomogeneousBinaryMap L de, CompatibleReductionLift s f g

def number_field_polynomial_lifting : Prop := ∀ de, 2 ≤ de → ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L)
  (f : HomogeneousBinaryMap K de) (g : HomogeneousBinaryMap L de), CompatibleReductionLift s f g →
    finrank ℚ K * hom_100 g = finrank ℚ L * hom_100 f ∧ finrank ℚ K * size g ≤ finrank ℚ L * size f ∧
    ∀ v : Fin 2 → K, v ≠ 0 → finrank ℚ K * wed_100 g (fun i => s (v i)) = finrank ℚ L * wed_100 f v ∧
      ∀ n, ∃ c : L, c ≠ 0 ∧ g.arithmeticAction_1^[n] (fun i => s (v i)) = c • fun i => s (f.arithmeticAction_1^[n] v i)

def finite_ball_condition (de : ℕ) (C : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de) (U : ℝ),
  C * hom_100 f ≤ U * finrank ℚ K →
  (∀ i : ℕ, 1 ≤ i → ObservableFiltrationHypotheses (U * finrank ℚ K) (de ^ i) {x : K | (de ^ i : ℕ) * wed_100 f ![x, 1] ≤ U * finrank ℚ K}) ∧
  ∀ (P : HomogeneousEliminationData) (i₀ i₁ J : ℕ) (X : Finset K), P.s₀ = de ^ i₀ → P.s₁ = de ^ i₁ → P.E = de ^ J →
    (∀ x ∈ X, f.arithmeticAction_1^[J] ![x, 1] 1 ≠ 0 ∧ P.E * P.s₀ * wed_100 f ![x, 1] ≤ U * finrank ℚ K) →
    ∀ (L : Type) [Field L] [NumberField L] (s : K →+* L), ∃ A : RelativeDifferentialPointData L P (U * finrank ℚ L),
      A.AuxiliarySizeBounds s X fun x => f.arithmeticAction_1^[J] ![x, 1] 0 / f.arithmeticAction_1^[J] ![x, 1] 1

def arithmetic_polynomial_condition_5 : Prop := ∀ de, 2 ≤ de → ∃ C : ℝ, 1 ≤ C ∧ finite_ball_condition de C

def binary_map_lift_of_many_reductions : Prop := ∀ (K' K : Type) [Field K'] [NumberField K'] [Field K] [NumberField K] (s : K' →+* K) (de : ℕ)
  (g : HomogeneousBinaryMap K de) (T : Finset (Option K')), 2 * de < T.card →
  (∀ x ∈ T, ∃ y : Option K', prime_degree_bounds_map_cast_int_matrix g (x.map s) = y.map s) → ∃ f : HomogeneousBinaryMap K' de, CompatibleReductionLift s f g

def projection_extension_condition : Prop := ∀ (K : Type) [Field K] (de : ℕ) (f : HomogeneousBinaryMap K de) (y : Option K) (T : Finset (Option K)), 1 ≤ de →
  (∀ x ∈ T, prime_degree_bounds_map_cast_int_matrix f x = y) → T.card ≤ de

def constraint_indicator_product : Prop := ∀ (K L : Type) [Field K] [Field L] (σ σ' : K →+* L) (a b c e : L) (X : Finset K), 3 ≤ X.card →
  ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) → (∀ x ∈ X, a * σ x * σ' x + b * σ x + c * σ' x + e = 0) →
  ∃ u : GL (Fin 2) K, ∀ x ∈ X, ∀ t, adapted_coordinate_lift (u.1.mulVec ![x, 1]) = some t → σ t = σ' t

def joint_observable_filtration : Prop := ∀ W : ℕ, 1024 ≤ W → ∃ P : HomogeneousEliminationData, P.D = W ^ 2 ∧ P.Q = W ^ 5 ∧ P.s₀ = W ^ 9 ∧ P.s₁ = W ^ 247 ∧
  P.E = W ^ 413 ∧ P.p₀ = W ^ 513 ∧ 2 * P.m * P.N ≤ W ^ 670

def ari_100 : Prop := ∀ (de : ℕ) (C : ℝ), 2 ≤ de → 1 ≤ C → finite_ball_condition de C → ContainsSpecialLinear_1 de → ∃ c₀ : ℕ,
  ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de) (T : Finset (Option K)) (i W : ℕ), W = de ^ i →
    c₀ * finrank ℚ K ≤ W → hom_100 f ≤ 2 * size f → (∀ x ∈ T, binary_map_height f x ≤ size f / W ^ 1000) →
    (∀ σ σ' : K →+* Alg_100, σ ≠ σ' → ¬ WronskianValuationBounds σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)) → T.card ≤ W ^ 1041

def arithmetic_polynomial_condition_25 : Prop := ∀ (de : ℕ) (C : ℝ), 2 ≤ de → 1 ≤ C → finite_ball_condition de C →
  ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de) (T : Finset (Option K)) (i W : ℕ) (σ σ' : K →+* Alg_100),
    W = de ^ i → 1024 * finrank ℚ K ≤ W → hom_100 f ≤ 2 * size f → (∀ x ∈ T, binary_map_height f x ≤ size f / W ^ 1000) →
    σ ≠ σ' → WronskianValuationBounds σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5) →
    T.card ≤ W ^ 673 ∨ ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (f' : HomogeneousBinaryMap K' de) (T' : Finset (Option K')),
      2 * finrank ℚ K' ≤ finrank ℚ K ∧ T.card ≤ T'.card + W ^ 672 ∧
      ∀ η : ℝ, 0 ≤ η → (∀ x ∈ T, binary_map_height f x ≤ η * size f) → ∀ x ∈ T', binary_map_height f' x ≤ η * size f'

def bin_100 : Prop := ∀ de, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de) (T : Finset (Option K)),
  (finrank ℚ K : ℝ) ≤ size f ∧ ∃ (g : HomogeneousBinaryMap K de) (T' : Finset (Option K)), size g = size f ∧ hom_100 g ≤ 2 * size g ∧
    T'.card = T.card ∧ ∀ x' ∈ T', ∃ x ∈ T, binary_map_height g x' = binary_map_height f x

structure GradedWordLaws : Prop where
  m0 : integer_exponent_data
  m1 : FreeGradedGenerators
  dot_product_singleton_words : exists_small_kernel_vector_3 → integer_exponent_data → lie_word_functionals
  ad_cube_apply_eq_ad_apply : integer_exponent_data → lie_word_functionals → lie_word_functional_list
  number_field_polynomial_data_2 : integer_exponent_data → lie_word_functional_list → analytic_index_list_1
  core_condition_22 : valued_number_field_extension_property
  linear_independence_eq : integer_exponent_data → observable_filtration_of_binary_height_bound
  polynomial_property_1 : arithmetic_polynomial_hypothesis_4
  number_field_polynomial_eq_1 : integer_exponent_data → FreeGradedGenerators → lie_word_functional_list → number_field_polynomial_lifting
  number_field_eq : integer_exponent_data → lie_word_functional_list → valued_number_field_extension_property → observable_filtration_of_binary_height_bound → arithmetic_polynomial_hypothesis_4 → number_field_polynomial_lifting → arithmetic_polynomial_condition_5
  algebra_identity_eq_1 : integer_exponent_data → binary_map_lift_of_many_reductions
  exponent_condition : integer_exponent_data → projection_extension_condition
  f1 : constraint_indicator_product
  f2 : joint_observable_filtration
  fin_102 : num_106 → obs_100 → bin_100 → ari_100
  number_field_bound_of_joint_filtration : LocalGeneratingSystemBounds → integer_exponent_data → lie_word_functional_list → analytic_index_list_1 → valued_number_field_extension_property → number_field_polynomial_lifting → binary_map_lift_of_many_reductions → projection_extension_condition → constraint_indicator_product → joint_observable_filtration → bin_100 → arithmetic_polynomial_condition_25
  condition_of_index_lists : lie_word_functional_list → analytic_index_list_1 → bin_100
  map_ring_bifiltration_exp_mul_exp : arithmetic_polynomial_condition_5 → ari_100 → arithmetic_polynomial_condition_25 → bin_100 → ∀ de, submodule_growth_condition de

theorem submodule_growth_of_graded_words (h : LocalCorrectionHypotheses) (t : GradedWordLaws) (de : ℕ) : submodule_growth_condition de := by
  obtain ⟨eip_100, det_102, key⟩ := h.arithmetic_and_local_generator_bounds
  have ad_cube_apply_eq_ad_apply := t.ad_cube_apply_eq_ad_apply t.m0 (t.dot_product_singleton_words h.integer_ring_criterion_of_saturation t.m0)
  have number_field_polynomial_data_2 := t.number_field_polynomial_data_2 t.m0 ad_cube_apply_eq_ad_apply
  have analytic_compatibility := t.number_field_polynomial_eq_1 t.m0 t.m1 ad_cube_apply_eq_ad_apply
  have c := t.condition_of_index_lists ad_cube_apply_eq_ad_apply number_field_polynomial_data_2
  exact t.map_ring_bifiltration_exp_mul_exp (t.number_field_eq t.m0 ad_cube_apply_eq_ad_apply t.core_condition_22 (t.linear_independence_eq t.m0) t.polynomial_property_1 analytic_compatibility) (t.fin_102 eip_100 det_102 c)
    (t.number_field_bound_of_joint_filtration key t.m0 ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 t.core_condition_22 analytic_compatibility (t.algebra_identity_eq_1 t.m0) (t.exponent_condition t.m0) t.f1 t.f2 c) c de

end NumberFieldPolynomials_1.RationalBoxApproximation

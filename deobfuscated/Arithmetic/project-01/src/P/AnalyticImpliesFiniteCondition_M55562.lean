import Mathlib
import P.WittCoordinateLift_M28223
import P.SmallParameterValuation_M38332
import P.ArithmeticAction_M22590
import P.NoetherianSetSystem_M14070
import P.ExistsNonzeroMinorAndLargerVanish_M83831
import P.ReducedPeriodMatrixBounds_M15397

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.EllipticFieldExtensions

open AnalyticFieldExtensions_1

noncomputable section

def ideal_variable_locus {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) : Set (Fin n ⊕ Fin k) :=
  {w | ∀ a : EllipticFunctionArithmetic.Alg_100, (MvPolynomial.X w - MvPolynomial.C a : polynomial_family_type_3 n k) ∉ p}

def elimination_ideal {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) : Ideal (MvPolynomial (Fin n) EllipticFunctionArithmetic.Alg_100) :=
  p.comap (MvPolynomial.rename (R := EllipticFunctionArithmetic.Alg_100) (Sum.inl : Fin n → Fin n ⊕ Fin k))

def integer_tuple_size {k : ℕ} (a : Fin k → ℤ) : ℕ :=
  Finset.univ.sup fun j => (a j).natAbs

def coordinate_minor_1 {k : ℕ} (a a' : Fin k → ℤ) (j j' : Fin k) : ℤ :=
  a j * a' j' - a j' * a' j

def differential_continuity_condition_35 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (polynomial_family_type_3 n k)), is_curve_prime_avoiding_right_variables p → ∀ v ∈ ideal_variable_locus p, ∀ F : polynomial_family_type_3 n k, F ∉ p →
    ∃ (w : Polynomial EllipticFunctionArithmetic.Alg_100) (G : Polynomial (Polynomial EllipticFunctionArithmetic.Alg_100)), w ≠ 0 ∧
      Polynomial.aeval (MvPolynomial.X v : polynomial_family_type_3 n k) w -
          F * Polynomial.evalEval (MvPolynomial.X v) F
            (G.map (Polynomial.mapRingHom (algebraMap EllipticFunctionArithmetic.Alg_100 (polynomial_family_type_3 n k)))) ∈ p

def witt_lift_matrix_condition : Prop :=
  ∀ (n k : ℕ) (p : Ideal (polynomial_family_type_3 n k)), is_curve_prime_avoiding_right_variables p → ∀ F : polynomial_family_type_3 n k, F ∉ p →
    {P | P ∈ complex_ideal_zero_locus p ∧ MvPolynomial.aeval P F = 0}.Finite ∧
      ∀ P ∈ complex_ideal_zero_locus p, MvPolynomial.aeval P F = 0 → ∀ v, IsAlgebraic ℚ (P v)

def dirichlet_simultaneous_approximation_1 : Prop :=
  ∀ (k : ℕ) (θ : Fin k → ℝ) (Q : ℕ), 1 ≤ Q →
    ∃ (u : ℕ) (b : Fin k → ℤ), 1 ≤ u ∧ u ≤ Q ^ k ∧
      ∀ j : Fin k, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ)

def affine_height_mul_le_add_of_algebraic : Prop :=
  ∀ u v : ℂ, IsAlgebraic ℚ u → IsAlgebraic ℚ v → residue_matrix_condition_6.affineHeight_1 (u * v) ≤ residue_matrix_condition_6.affineHeight_1 u + residue_matrix_condition_6.affineHeight_1 v

def algebraic_evaluation_condition : Prop :=
  ∀ u v : ℂ, IsAlgebraic ℚ u → IsAlgebraic ℚ v →
    residue_matrix_condition_6.affineHeight_1 (u + v) - Real.log 2 ≤ residue_matrix_condition_6.affineHeight_1 u + residue_matrix_condition_6.affineHeight_1 v

def intermediate_field_degree_condition_16 : Prop :=
  ∀ (u : ℂ) (m : ℤ), IsAlgebraic ℚ u → residue_matrix_condition_6.affineHeight_1 (u ^ m) = |(m : ℝ)| * residue_matrix_condition_6.affineHeight_1 u

def polynomial_dependence_condition_2 : Prop :=
  ∀ u : ℂ, IsAlgebraic ℚ u → ∀ u' : ℂ, Polynomial.aeval u' (minpoly ℚ u) = 0 →
    Real.log ‖u'‖ ≤ ((minpoly ℚ u).natDegree : ℝ) * residue_matrix_condition_6.affineHeight_1 u

def algebraic_specialization_condition : Prop :=
  ∀ f : Polynomial ℂ, f ≠ 0 → (∀ i : ℕ, IsAlgebraic ℚ (f.coeff i)) →
    ∀ α : ℂ, f.eval α = 0 →
      residue_matrix_condition_6.affineHeight_1 α ≤ (∑ i ∈ Finset.range (f.natDegree + 1), residue_matrix_condition_6.affineHeight_1 (f.coeff i)) +
        Real.log (f.natDegree : ℝ)

def field_polynomial_bound_4 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ) (R : Polynomial ℂ) (B : ℝ), R.natDegree ≤ e →
    (∀ a : ℕ, a ≤ e → IsAlgebraic ℚ (R.eval (a : ℂ)) ∧ residue_matrix_condition_6.affineHeight_1 (R.eval (a : ℂ)) ≤ B) →
      ∀ i : ℕ, IsAlgebraic ℚ (R.coeff i) ∧
        residue_matrix_condition_6.affineHeight_1 (R.coeff i) ≤ C * ((e : ℝ) + 1) ^ 2 * (B + Real.log ((e : ℝ) + 2))

def integral_differential_tensor_lattice : Prop := affine_height_mul_le_add_of_algebraic ∧ algebraic_evaluation_condition ∧ intermediate_field_degree_condition_16 ∧ polynomial_dependence_condition_2 ∧ algebraic_specialization_condition ∧ field_polynomial_bound_4

def intermediate_field_relation_hypothesis : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ (m : ℕ) (Φ : Polynomial (Polynomial ℂ)), m ≤ N ^ 4 ∧ Φ.Monic ∧
    Φ.natDegree ≤ m ∧ (∀ i : ℕ, (Φ.coeff i).natDegree ≤ m) ∧
      ∀ x y : ℂ, Polynomial.evalEval x y Φ = 0 ↔ EllipticFunctionArithmetic.complex_polynomial_relation N x y

def is_locally_admissible : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x y : ℂ), EllipticFunctionArithmetic.complex_polynomial_relation N x y → IsAlgebraic ℚ x →
    residue_matrix_condition_6.affineHeight_1 y ≤ C * (residue_matrix_condition_6.affineHeight_1 x + Real.log (N : ℝ) + 1)

def binary_cubic_covariant : Prop :=
  ∀ (n k : ℕ) (p : Ideal (polynomial_family_type_3 n k)), is_curve_prime_avoiding_right_variables p → admissible_polynomial_ideal p →
    ∃ C : ℝ, 0 < C ∧ ∀ P ∈ complex_zero_locus p, ∀ (i i' : Fin n) (N : ℕ), EllipticFunctionArithmetic.Bou_100 N (left_coordinates P) i i' →
      ∃ v : Fin n, (v = i ∨ v = i') ∧ Sum.inl v ∈ ideal_variable_locus p ∧
        residue_matrix_condition_6.affineHeight_1 (P (Sum.inl v)) ≤ C * (N : ℝ) ^ 40

def valuation_absolute_value_bound_2 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (polynomial_family_type_3 n k)), is_curve_prime_avoiding_right_variables p → ∀ v ∈ ideal_variable_locus p,
    ∃ (C : ℝ) (E : Set (Fin n ⊕ Fin k → ℂ)), 0 < C ∧ E.Finite ∧
      ∀ P ∈ complex_zero_locus p, P ∉ E → ∀ w : Fin n ⊕ Fin k, residue_matrix_condition_6.affineHeight_1 (P w) ≤ C * (residue_matrix_condition_6.affineHeight_1 (P v) + 1)

def polynomial_descent_property : Prop :=
  ∀ (G : Polynomial (Polynomial ℂ)) (δ : ℕ),
    (∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) → (∀ i : ℕ, (G.coeff i).natDegree ≤ δ) →
      ∃ C : ℝ, ∀ φ y : ℂ, IsAlgebraic ℚ φ → Polynomial.evalEval φ y G = 0 →
        G.map (Polynomial.evalRingHom φ) ≠ 0 → residue_matrix_condition_6.affineHeight_1 y ≤ (δ : ℝ) * residue_matrix_condition_6.affineHeight_1 φ + C

def intermediate_polynomial_hypothesis : Prop := integral_differential_tensor_lattice → intermediate_field_relation_hypothesis → is_locally_admissible → binary_cubic_covariant ∧ valuation_absolute_value_bound_2 ∧ polynomial_descent_property

def coefficientNorm_1 : Prop :=
  ∀ α : ℂ, α ≠ 0 → IsAlgebraic ℚ α → (∀ m : ℕ, 0 < m → α ^ m ≠ 1) →
    1 / (50 * ((minpoly ℚ α).natDegree : ℝ) ^ 3) ≤ residue_matrix_condition_6.affineHeight_1 α

def nondegenerate_matrix_conditions : Prop :=
  ∀ (ζ : ℂ) (m d : ℕ), 0 < m → ζ ^ m = 1 → (minpoly ℚ ζ).natDegree ≤ d →
    orderOf ζ ≤ 2 * d ^ 2

def laurent_chain_obstruction_at_zero : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a : Fin k → ℤ) (H : ℝ) (Q : ℕ),
    (∀ j : Fin k, P (Sum.inr j) ≠ 0) → (∀ j : Fin k, IsAlgebraic ℚ (P (Sum.inr j))) →
      (∀ j : Fin k, residue_matrix_condition_6.affineHeight_1 (P (Sum.inr j)) ≤ H) → a ≠ 0 → weighted_coordinate_eval a P = 1 → 1 ≤ Q →
        ∃ b : Fin k → ℤ, b ≠ 0 ∧ (∀ j, |b j| ≤ (Q : ℤ) ^ k) ∧ (∀ j, a j = 0 → b j = 0) ∧
          (∀ j, (a j).natAbs = integer_tuple_size a → b j ≠ 0) ∧
            residue_matrix_condition_6.affineHeight_1 (weighted_coordinate_eval b P) ≤ (k : ℝ) * H / (Q : ℝ)

def special_linear_family_concentration : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a : Fin k → ℤ) (H : ℝ) (Q d : ℕ)
    (F : IntermediateField ℚ ℂ), FiniteDimensional ℚ F → Module.finrank ℚ F ≤ d →
      (∀ j : Fin k, P (Sum.inr j) ∈ F) → (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
        (∀ j : Fin k, residue_matrix_condition_6.affineHeight_1 (P (Sum.inr j)) ≤ H) → a ≠ 0 → weighted_coordinate_eval a P = 1 → 1 ≤ Q →
          50 * (k : ℝ) * H * (d : ℝ) ^ 3 < (Q : ℝ) →
            ∃ c : Fin k → ℤ, c ≠ 0 ∧ weighted_coordinate_eval c P = 1 ∧
              (∀ j, |c j| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧ (∀ j, a j = 0 → c j = 0) ∧
                (∀ j, (a j).natAbs = integer_tuple_size a → c j ≠ 0)

def exists_minor_bounded_coordinate_relations : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a a' : Fin k → ℤ), (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
    LinearIndependent ℤ ![a, a'] → weighted_coordinate_eval a P = 1 → weighted_coordinate_eval a' P = 1 →
      ∃ (j j' : Fin k) (c c' : Fin k → ℤ), j ≠ j' ∧ coordinate_minor_1 a a' j j' ≠ 0 ∧
        (∀ l l' : Fin k, |coordinate_minor_1 a a' l l'| ≤ |coordinate_minor_1 a a' j j'|) ∧
          c j = coordinate_minor_1 a a' j j' ∧ c j' = 0 ∧ c' j = 0 ∧ c' j' = coordinate_minor_1 a a' j j' ∧
            (∀ l, |c l| ≤ |coordinate_minor_1 a a' j j'|) ∧ (∀ l, |c' l| ≤ |coordinate_minor_1 a a' j j'|) ∧
              weighted_coordinate_eval c P = 1 ∧ weighted_coordinate_eval c' P = 1

def exists_degree_bounded_coordinate_relations_1 : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a a' : Fin k → ℤ) (H : ℝ) (Q d : ℕ)
    (F : IntermediateField ℚ ℂ), FiniteDimensional ℚ F → Module.finrank ℚ F ≤ d →
      (∀ j : Fin k, P (Sum.inr j) ∈ F) → (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
        (∀ j : Fin k, residue_matrix_condition_6.affineHeight_1 (P (Sum.inr j)) ≤ H) → LinearIndependent ℤ ![a, a'] →
          weighted_coordinate_eval a P = 1 → weighted_coordinate_eval a' P = 1 → 1 ≤ Q → 50 * (k : ℝ) * H * (d : ℝ) ^ 3 < (Q : ℝ) →
            ∃ (j j' : Fin k) (c c' : Fin k → ℤ), j ≠ j' ∧ c j ≠ 0 ∧ c j' = 0 ∧ c' j = 0 ∧
              c' j' ≠ 0 ∧ (∀ l, |c l| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧
                (∀ l, |c' l| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧ weighted_coordinate_eval c P = 1 ∧ weighted_coordinate_eval c' P = 1

def intermediate_field_polynomial_condition_88 : Prop := coefficientNorm_1 → nondegenerate_matrix_conditions → laurent_chain_obstruction_at_zero → exists_minor_bounded_coordinate_relations → special_linear_family_concentration ∧ exists_degree_bounded_coordinate_relations_1

def intermediate_field_evaluation_condition_3 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (polynomial_family_type_3 n k)), is_curve_prime_avoiding_right_variables p → (∃ i : Fin n, Sum.inl i ∈ ideal_variable_locus p) →
    (elimination_ideal p).IsPrime ∧ ringKrullDim (MvPolynomial (Fin n) EllipticFunctionArithmetic.Alg_100 ⧸ elimination_ideal p) = 1

def complex_ideal_condition_of_elimination : Prop :=
  ∀ (n k : ℕ) (p : Ideal (polynomial_family_type_3 n k)), admissible_polynomial_ideal p → EllipticFunctionArithmetic.complex_ideal_condition (elimination_ideal p)

def elimination_field_condition : Prop :=
  ∀ (n k : ℕ) (p : Ideal (polynomial_family_type_3 n k)), ∀ P ∈ complex_ideal_zero_locus p, left_coordinates P ∈ EllipticFunctionArithmetic.complex_zero_locus_of_ideal (elimination_ideal p)

def intermediate_field_polynomial_condition_17 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (polynomial_family_type_3 n k)), is_curve_prime_avoiding_right_variables p → (∃ i : Fin n, Sum.inl i ∈ ideal_variable_locus p) →
    ∀ x : Fin n → ℂ, {P | P ∈ complex_ideal_zero_locus p ∧ left_coordinates P = x}.Finite

def intermediate_field_transfer_condition : Prop :=
  ∀ (n k : ℕ) (p : Ideal (polynomial_family_type_3 n k)), admissible_polynomial_ideal p → (∀ i : Fin n, Sum.inl i ∉ ideal_variable_locus p) → double_relation_locus p = ∅

def polynomial_extension_condition_52 : Prop :=
  EllipticFunctionArithmetic.SmallParameterValuation → intermediate_field_evaluation_condition_3 → complex_ideal_condition_of_elimination → elimination_field_condition → intermediate_field_polynomial_condition_17 → intermediate_field_transfer_condition → AnalyticFieldExtensions_1.intertwining_condition

def elimination_ideal_condition : Prop := differential_continuity_condition_35 → intermediate_field_evaluation_condition_3

def analytic_implies_finite_condition : Prop := dirichlet_simultaneous_approximation_1 → laurent_chain_obstruction_at_zero

def field_generator_condition_5 : Prop := coefficientNorm_1 → nondegenerate_matrix_conditions → dirichlet_simultaneous_approximation_1 → exists_minor_bounded_coordinate_relations → laurent_chain_obstruction_at_zero ∧ special_linear_family_concentration ∧ exists_degree_bounded_coordinate_relations_1

def polynomial_extension_condition_12 : Prop := EllipticFunctionArithmetic.SmallParameterValuation → differential_continuity_condition_35 → complex_ideal_condition_of_elimination → intermediate_field_polynomial_condition_17 → intermediate_field_transfer_condition → AnalyticFieldExtensions_1.intertwining_condition

theorem ideal_elimination : elimination_field_condition := by
  intro n k p P hP
  have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
  show ∀ F ∈ elimination_ideal p, MvPolynomial.aeval (left_coordinates P) F = 0
  intro F hF
  have h := hP' _ (Ideal.mem_comap.mp hF)
  rw [MvPolynomial.aeval_rename] at h
  exact h

example : IsAlgClosed EllipticFunctionArithmetic.Alg_100 := inferInstance

theorem coordinate_minor_swap {k : ℕ} (a a' : Fin k → ℤ) (j j' : Fin k) :
    coordinate_minor_1 a a' j' j = - coordinate_minor_1 a a' j j' := by
  unfold coordinate_minor_1; ring

theorem nat_abs_le_tuple_size {k : ℕ} (a : Fin k → ℤ) (j : Fin k) : (a j).natAbs ≤ integer_tuple_size a :=
  Finset.le_sup (f := fun j => (a j).natAbs) (Finset.mem_univ j)

theorem elimination_ideal_prime {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) (hp : is_curve_prime_avoiding_right_variables p) : (elimination_ideal p).IsPrime := by
  have : p.IsPrime := hp.1
  unfold elimination_ideal
  exact Ideal.comap_isPrime _ _

theorem simultaneous_approximation_fin_zero (θ : Fin 0 → ℝ) (Q : ℕ) :
    ∃ (u : ℕ) (b : Fin 0 → ℤ), 1 ≤ u ∧ u ≤ Q ^ 0 ∧
      ∀ j : Fin 0, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ) :=
  ⟨1, fun j => j.elim0, le_rfl, by rw [pow_zero], fun j => j.elim0⟩

theorem intermediate_polynomial_condition_of_comparison (h : polynomial_extension_condition_52) (hc : elimination_ideal_condition) : polynomial_extension_condition_12 :=
  fun h_loc_8148 h_le_3236 h_le_7064 hF hC => h h_loc_8148 (hc h_le_3236) h_le_7064 ideal_elimination hF hC

theorem polynomial_condition_of_auxiliaries (h : intermediate_field_polynomial_condition_88) (h3 : analytic_implies_finite_condition) : field_generator_condition_5 :=
  fun h1 h2 hD h4 => ⟨h3 hD, (h h1 h2 (h3 hD) h4).1, (h h1 h2 (h3 hD) h4).2⟩

end

end AnalyticFieldExtensions_1.EllipticFieldExtensions

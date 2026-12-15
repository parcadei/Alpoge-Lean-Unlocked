module
public import P.FgAdjoinAndIsTranscendenceBasis_M03602
public import P.PolynomialDegreeCondition_M07693

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

def linear_substitution_1 {n : ℕ} (lam : Fin n → ℤ) :
    MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  aeval (Fin.lastCases (∑ l, C (lam l) * X l) X)

structure LeadingPolynomialData (n : ℕ) where
  auxiliary_graph_polynomial : Fin n → ℤ
  others : Finset (Fin n)
  degree : ℕ
  leading : MvPolynomial (Fin (n + 1)) ℤ
  remainder : MvPolynomial (Fin (n + 1)) ℤ
  denominator : MvPolynomial (Fin (n + 1)) ℤ
  exists_cleared_numerator : Fin n → MvPolynomial (Fin (n + 1)) ℤ
  discriminant : MvPolynomial (Fin (n + 1)) ℤ
  integer_coefficient_1 : MvPolynomial (Fin (n + 1)) ℤ
  integer_coefficient_2 : MvPolynomial (Fin (n + 1)) ℤ

namespace LeadingPolynomialData

variable {n : ℕ} (s : LeadingPolynomialData n)

def admissible_variable (v : Fin (n + 1)) : Prop := v ≠ Fin.last n ∧ ∀ x ∈ s.others, v ≠ x.castSucc

def coordinate_integrality_condition (v : Fin (n + 1)) : Prop := ∀ x ∈ s.others, v ≠ x.castSucc

def augmented_integer_poly : MvPolynomial (Fin (n + 1)) ℤ :=
  s.leading * X (Fin.last n) ^ s.degree + s.remainder

def successor_variable (x : Fin n) : MvPolynomial (Fin (n + 1)) ℤ :=
  s.denominator * X x.castSucc - s.exists_cleared_numerator x

def equations : Set (MvPolynomial (Fin (n + 1)) ℤ) :=
  insert s.augmented_integer_poly (s.successor_variable '' s.others)

def CommonFormallyEtaleHypersurfaceChart : Prop :=
  0 < s.degree ∧ (∀ v ∈ s.leading.vars, s.admissible_variable v) ∧
    (∀ v ∈ s.remainder.vars, s.coordinate_integrality_condition v) ∧ s.remainder.degreeOf (Fin.last n) < s.degree ∧
    (∀ v ∈ s.denominator.vars, s.admissible_variable v) ∧
    (∀ x ∈ s.others, ∀ v ∈ (s.exists_cleared_numerator x).vars, s.coordinate_integrality_condition v) ∧
    (∀ v ∈ s.discriminant.vars, s.admissible_variable v) ∧
    s.integer_coefficient_1 * s.augmented_integer_poly +
      s.integer_coefficient_2 * pderiv (Fin.last n) s.augmented_integer_poly = s.discriminant

def ValuativeRankOneBounds (P : Ideal (MvPolynomial (Fin n) ℤ)) : Prop :=
  s.CommonFormallyEtaleHypersurfaceChart ∧ linear_substitution_1 s.auxiliary_graph_polynomial s.augmented_integer_poly ∈ P ∧
    (∀ x ∈ s.others, linear_substitution_1 s.auxiliary_graph_polynomial (s.successor_variable x) ∈ P) ∧
    linear_substitution_1 s.auxiliary_graph_polynomial s.leading ∉ P ∧ linear_substitution_1 s.auxiliary_graph_polynomial s.denominator ∉ P ∧
    linear_substitution_1 s.auxiliary_graph_polynomial s.discriminant ∉ P ∧
    ∀ f : MvPolynomial (Fin (n + 1)) ℤ, (∀ v ∈ f.vars, s.coordinate_integrality_condition v) →
      f.degreeOf (Fin.last n) < s.degree → linear_substitution_1 s.auxiliary_graph_polynomial f ∈ P → f = 0

def IsNormalizedClassScaling (Δ : MvPolynomial (Fin (n + 1)) ℤ) (ρ finite_condition_of_radial_contraction : List (MvPolynomial (Fin n) ℤ)) :
    Prop :=
  s.CommonFormallyEtaleHypersurfaceChart ∧ s.leading ∣ Δ ∧ s.denominator ∣ Δ ∧ s.discriminant ∣ Δ ∧
    pderiv (Fin.last n) s.augmented_integer_poly * s.denominator ^ s.others.card ∣ Δ ∧
    (∀ f ∈ ρ, Δ * rename Fin.castSucc f ∈ Ideal.span s.equations) ∧
    (∃ N : ℕ, ∀ e ∈ s.equations,
      linear_substitution_1 s.auxiliary_graph_polynomial Δ ^ N * linear_substitution_1 s.auxiliary_graph_polynomial e ^ N ∈ Ideal.ofList (ρ ++ finite_condition_of_radial_contraction)) ∧
    linear_substitution_1 s.auxiliary_graph_polynomial Δ ∉ Ideal.ofList (ρ ++ finite_condition_of_radial_contraction)

end LeadingPolynomialData

def exists_list_representation_of_ideal_mem : Prop :=
  sparse_polynomial_rules →
    (∀ (n : ℕ) (f : MvPolynomial (Fin n) ℤ), ∃ c : polynomial_part, c.exists_homogeneous_dot_product n = f ∧
      ∀ t ∈ c, ∃ m ∈ f.support, ∀ i : Fin n, t.1.getD i 0 = m i) ∧
    ∀ (n : ℕ) (l : List polynomial_part) (f : MvPolynomial (Fin n) ℤ),
      f ∈ Ideal.ofList (l.map (polynomial_part.exists_homogeneous_dot_product n)) →
      ∃ cs : List polynomial_part, cs.length = l.length ∧ (polynomial_part.weierstrass_sum_sub_coordinates (cs.zip l)).exists_homogeneous_dot_product n = f

def intermediate_field_chart_condition : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I P : Ideal R), P ∈ I.minimalPrimes →
    ∃ σ ∉ P, ∀ f ∈ P, ∃ N : ℕ, (σ * f) ^ N ∈ I

def intermediate_field_chart_bound : Prop :=
  ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℤ)), (∀ c : ℤ, C c ∈ I → c = 0) →
    ∃ P ∈ I.minimalPrimes, ∀ c : ℤ, C c ∈ P → c = 0

def exists_algebraic_linear_generator : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (n : ℕ) (x : Fin n → L),
    ∃ (S : Finset (Fin n)) (lam : Fin n → ℤ), AlgebraicIndependent ℤ (fun i : S => x i) ∧
      IsAlgebraic (IntermediateField.adjoin ℚ (x '' S)) (∑ i, (lam i : L) * x i) ∧
      ∀ i, x i ∈ IntermediateField.adjoin (IntermediateField.adjoin ℚ (x '' S))
        {∑ i, (lam i : L) * x i}

def cleared_coordinates_and_derivative_bezout : Prop :=
  ∀ (A L : Type) [CommRing A] [IsDomain A] [CharZero A] [Field L] [Algebra A L],
    Function.Injective (algebraMap A L) → ∀ w : L, IsAlgebraic A w → ∀ (k : ℕ) (z : Fin k → L),
    (∀ i, z i ∈ Subfield.closure (Set.range (algebraMap A L) ∪ {w})) →
    ∃ g : Polynomial A, 0 < g.natDegree ∧ Polynomial.aeval w g = 0 ∧
      (∀ r : Polynomial A, Polynomial.aeval w r = 0 → r.natDegree < g.natDegree → r = 0) ∧
      ∃ (δ : A) (h : Fin k → Polynomial A), δ ≠ 0 ∧
        (∀ i, algebraMap A L δ * z i = Polynomial.aeval w (h i)) ∧
        ∃ (D : A) (U B : Polynomial A), D ≠ 0 ∧
          U * g + B * Polynomial.derivative g = Polynomial.C D

def intermediate_field_generation_1 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℤ)), P.IsPrime → (∀ c : ℤ, C c ∈ P → c = 0) →
    ∃ s : LeadingPolynomialData n, s.ValuativeRankOneBounds P

def field_generation_of_extension_and_descent : Prop :=
  exists_algebraic_linear_generator → cleared_coordinates_and_derivative_bezout → intermediate_field_generation_1

def intermediate_field_stability : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℤ)) (s : LeadingPolynomialData n), s.ValuativeRankOneBounds P →
    ∀ f ∈ P, ∃ k : ℕ, (s.leading * s.denominator) ^ k * rename Fin.castSucc f ∈
      Ideal.span s.equations

def field_stability_of_degree_and_coeff_bounds : Prop :=
  polynomial_degree_condition_18 → polynomial_coefficient_bound_4 → intermediate_field_stability

def exists_normalized_leading_polynomial_data : Prop :=
  ∀ (n : ℕ) (ρ finite_condition_of_radial_contraction : List (MvPolynomial (Fin n) ℤ)),
    (∀ c : ℤ, C c ∈ Ideal.ofList (ρ ++ finite_condition_of_radial_contraction) → c = 0) →
    ∃ (s : LeadingPolynomialData n) (Δ : MvPolynomial (Fin (n + 1)) ℤ), s.IsNormalizedClassScaling Δ ρ finite_condition_of_radial_contraction

def field_evaluation_condition_1 : Prop :=
  intermediate_field_chart_condition → intermediate_field_chart_bound → intermediate_field_generation_1 → intermediate_field_stability →
    exists_normalized_leading_polynomial_data

def field_polynomial_relation_4 : Prop :=
  ∀ (n : ℕ) (ρ finite_condition_of_radial_contraction : List polynomial_part),
    (∀ c : ℤ, C c ∈ Ideal.ofList ((ρ ++ finite_condition_of_radial_contraction).map (polynomial_part.exists_homogeneous_dot_product n)) → c = 0) →
    ∃ s : PolynomialLeadingData, s.check n ρ finite_condition_of_radial_contraction = true ∧
      (s.distinguished_polynomial_part n).exists_homogeneous_dot_product n ∉ Ideal.ofList ((ρ ++ finite_condition_of_radial_contraction).map (polynomial_part.exists_homogeneous_dot_product n))

def field_coefficient_condition : Prop :=
  sparse_polynomial_rules → exists_list_representation_of_ideal_mem → exists_normalized_leading_polynomial_data → field_polynomial_relation_4

def specialization_of_sparse_polynomial_rules : Prop :=
  sparse_polynomial_rules → exists_list_representation_of_ideal_mem → field_polynomial_relation_4 → polynomial_specialization_condition_44

end w_arith.AbelianHeights_1

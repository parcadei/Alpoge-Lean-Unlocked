import P.Sized_M61616

noncomputable section
namespace w_arith.IntegralPoints_1
open NumberField Polynomial IntermediateField Module

abbrev NaturalScalarFamilyCondition := AlgebraicClosure ℚ
def ht {F : Type} [Field F] [NumberField F] (x : F) : ℝ := Height.logHeight₁ x / finrank ℚ F

def linear_system_solution_quot_size_bound : Prop := ∀ (E : Type) [Field E] [NumberField E] (i : E →+* NaturalScalarFamilyCondition) (ι κ : Type) [Fintype κ]
  (A : ι → κ → 𝓞 E) (b : κ → 𝓞 E) (l : ℝ), 0 ≤ l → (∀ p q, Real.log (max 1 (house (A p q : E))) ≤ l) →
    ∀ v : κ → NaturalScalarFamilyCondition, (∀ p, ∑ q, i (A p q) * v q = 0) → ∑ q, i (b q) * v q ≠ 0 →
    ∃ w : κ → 𝓞 E, (∀ p, ∑ q, A p q * w q = 0) ∧ ∑ q, b q * w q ≠ 0 ∧
      ∀ q, Real.log (max 1 (house (w q : E))) ≤ Fintype.card κ * (l + Fintype.card κ)

def binary_vanishing_condition (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ) (k : ℕ) : Prop := (∀ j, |z j| ≤ 2 ^ k) ∨
  ({w : Fin 2 → ℤ | MvPolynomial.eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign}.Infinite ∧
    ∃ w : Fin 2 → ℤ, MvPolynomial.eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign ∧ |w j| ≤ 2 ^ 2 ^ k)

structure SmallPolynomialParametrization (f : MvPolynomial (Fin 2) ℤ) {E : Type} [Field E] [NumberField E] (i : E →+* NaturalScalarFamilyCondition) (δ e L : ℕ)
    (A : Fin 2 → E[X]) : Prop where
  deg : ∀ j, (A j).natDegree ≤ δ
  small : ∀ j k, ht ((A j).coeff k) ≤ L
  root : MvPolynomial.aeval (fun j => algebraMap NaturalScalarFamilyCondition[X] (RatFunc NaturalScalarFamilyCondition) ((A j).map i) / RatFunc.X ^ e) f = 0
  proper : IntermediateField.adjoin NaturalScalarFamilyCondition
    (Set.range fun j => algebraMap NaturalScalarFamilyCondition[X] (RatFunc NaturalScalarFamilyCondition) ((A j).map i) / RatFunc.X ^ e) = ⊤
  high : ∃ j, e < (A j).natDegree
  low : e = 0 ∨ ∃ j, (A j).coeff 0 ≠ 0

def embedded_polynomial_pair_condition {E : Type} [Field E] (i : E →+* NaturalScalarFamilyCondition) (e : ℕ) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ) : Prop :=
  ∃! u : NaturalScalarFamilyCondition, (e = 0 ∨ u ≠ 0) ∧ ∀ j, (z j : NaturalScalarFamilyCondition) * u ^ e = ((A j).map i).eval u

def residue_measure_condition_at {E : Type} [Field E] [NumberField E] (e : ℕ) (A : Fin 2 → E[X]) : Prop :=
  finrank ℚ E = 2 ∧ 0 < e ∧ ∃ (σ : E ≃ₐ[ℚ] E) (ν : ℚ), σ ≠ 1 ∧ ν ≠ 0 ∧ ∀ j, (A j).natDegree ≤ 2 * e ∧
    ∀ k ≤ 2 * e, (A j).coeff (2 * e - k) * (ν : E) ^ e = σ ((A j).coeff k) * (ν : E) ^ k

def subfield_valuation_condition_1 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), Sized_1 f δ H → f ≠ 0 →
  MvPolynomial.eval z f = 0 → ∃ f₁, f₁ ∣ f ∧ Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f₁) ∧
    Sized_1 f₁ δ (H + 10 * (δ + 1) ^ 2) ∧ MvPolynomial.eval z f₁ = 0

def TorsionPhasePermutation : Prop := ∀ (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ),
  Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f) → ¬ Irreducible (MvPolynomial.map (Int.castRingHom NaturalScalarFamilyCondition) f) →
    MvPolynomial.eval z f = 0 → ∀ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) = 0

def intermediate_field_condition_110 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), Sized_1 f δ H →
  Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f) → MvPolynomial.eval z f = 0 →
    (∀ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) = 0) → ∀ j, |z j| ≤ 2 ^ ((δ + 2) ^ 20 * (H + 1))

def derivation_place_condition (A B Q : NaturalScalarFamilyCondition[X]) : Set (Option NaturalScalarFamilyCondition) := {r | ∃ P ∈ [A, B], P ≠ 0 ∧
  match r with
  | none => Q.natDegree < P.natDegree
  | some c => P.rootMultiplicity c < Q.rootMultiplicity c}

def binary_polynomial_size_condition (f : MvPolynomial (Fin 2) ℤ) (δ L : ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* NaturalScalarFamilyCondition) (A B Q : E[X]), Q ≠ 0 ∧
    (∀ P ∈ [A, B, Q], P.natDegree ≤ δ ∧ ∀ k, ht (P.coeff k) ≤ L) ∧
    (derivation_place_condition (A.map i) (B.map i) (Q.map i)).encard ≤ 2 ∧
    let r := fun P : E[X] => algebraMap NaturalScalarFamilyCondition[X] (RatFunc NaturalScalarFamilyCondition) (P.map i) / algebraMap NaturalScalarFamilyCondition[X] (RatFunc NaturalScalarFamilyCondition) (Q.map i)
    MvPolynomial.aeval ![r A, r B] f = 0 ∧ IntermediateField.adjoin NaturalScalarFamilyCondition {r A, r B} = ⊤

def reciprocal_charts_inv_sub_stability : Prop := ∀ (δ L : ℕ) (f : MvPolynomial (Fin 2) ℤ), binary_polynomial_size_condition f δ L →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* NaturalScalarFamilyCondition) (e : ℕ) (A : Fin 2 → E[X]),
      SmallPolynomialParametrization f i δ e ((δ + 2) ^ 20 * (L + 1)) A

def intermediate_field_bound_32 : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* NaturalScalarFamilyCondition) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ), Irreducible (MvPolynomial.map (Int.castRingHom NaturalScalarFamilyCondition) f) →
    SmallPolynomialParametrization f i δ e L A → MvPolynomial.eval z f = 0 → (∃ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) ≠ 0) →
    embedded_polynomial_pair_condition i e A z

def intermediate_field_generation_condition_5 : Prop := ∀ (δ e L L' : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i i' : E →+* NaturalScalarFamilyCondition) (A A' : Fin 2 → E[X]), Irreducible (MvPolynomial.map (Int.castRingHom NaturalScalarFamilyCondition) f) →
    SmallPolynomialParametrization f i δ e L A → SmallPolynomialParametrization f i' δ e L' A' → ∃ α β : NaturalScalarFamilyCondition, α ≠ 0 ∧ (e ≠ 0 → β = 0) ∧
      ((∀ j, C (α ^ e) * (A' j).map i' = ((A j).map i).comp (C α * X + C β)) ∨
        (e ≠ 0 ∧ ∀ j, (A j).natDegree ≤ 2 * e ∧ (A' j).natDegree ≤ 2 * e ∧
          ∀ k ≤ 2 * e, i' ((A' j).coeff (2 * e - k)) * α ^ e = i ((A j).coeff k) * α ^ k))

def polynomial_relation_condition_1 : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* NaturalScalarFamilyCondition) (A : Fin 2 → E[X]), Irreducible (MvPolynomial.map (Int.castRingHom NaturalScalarFamilyCondition) f) → SmallPolynomialParametrization f i δ e L A →
    (∃ A' : Fin 2 → ℚ[X], SmallPolynomialParametrization f (algebraMap ℚ NaturalScalarFamilyCondition) δ e ((δ + 2) ^ 20 * (L + 1)) A') ∨
    ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (i' : E' →+* NaturalScalarFamilyCondition) (A' : Fin 2 → E'[X]),
      SmallPolynomialParametrization f i' δ e ((δ + 2) ^ 20 * (L + 1)) A' ∧ residue_measure_condition_at e A'
def number_field_height_bound_condition : Prop := intermediate_field_generation_condition_5 → polynomial_relation_condition_1

def intermediate_field_extension_condition_8 : Prop := ∀ (δ L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (A : Fin 2 → ℚ[X]) (z : Fin 2 → ℤ),
  SmallPolynomialParametrization f (algebraMap ℚ NaturalScalarFamilyCondition) δ 0 L A → embedded_polynomial_pair_condition (algebraMap ℚ NaturalScalarFamilyCondition) 0 A z → binary_vanishing_condition f z ((δ + 2) ^ 30 * (L + 1))

def number_field_generator_bound_3 : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (A : Fin 2 → ℚ[X]) (z : Fin 2 → ℤ), 0 < e →
  SmallPolynomialParametrization f (algebraMap ℚ NaturalScalarFamilyCondition) δ e L A → embedded_polynomial_pair_condition (algebraMap ℚ NaturalScalarFamilyCondition) e A z →
    ∀ j, |z j| ≤ 2 ^ ((δ + 2) ^ 30 * (L + 1))

def affine_ratio_cover_point_coordinates (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ) (δ k : ℕ) : Prop :=
  ∃ (D : ℤ) (M : ℕ) (c : Fin 2 → ℕ → ℤ√D) (u : ℤ√D), ¬ IsSquare D ∧ |D| ≤ 2 ^ k ∧ 0 < M ∧ M ≤ 2 ^ k ∧ u.norm ≠ 0 ∧
    |u.norm| ≤ 2 ^ k ∧ (∀ j r, |(c j r).re| ≤ 2 ^ k ∧ |(c j r).im| ≤ 2 ^ k) ∧ (∃ j r, 0 < r ∧ r ≤ δ ∧ c j r ≠ 0) ∧
    (∀ j, M * z j = (∑ r ∈ Finset.range (δ + 1), c j r * u ^ r).re) ∧
    ∀ (u' : ℤ√D) (w : Fin 2 → ℤ), u'.norm = u.norm →
      (∀ j, M * w j = (∑ r ∈ Finset.range (δ + 1), c j r * u' ^ r).re) → MvPolynomial.eval w f = 0

def number_field_extension_estimate_2 : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* NaturalScalarFamilyCondition) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ), SmallPolynomialParametrization f i δ e L A → residue_measure_condition_at e A → embedded_polynomial_pair_condition i e A z →
    affine_ratio_cover_point_coordinates f z δ ((δ + 2) ^ 20 * (L + 1))

def intermediate_field_size_condition : Prop := ∀ D : ℕ, ¬ IsSquare D → ∃ a b : ℕ, 0 < b ∧ a ^ 2 = D * b ^ 2 + 1 ∧ a ≤ 2 ^ (1000 * D ^ 5)

def intermediate_field_condition_77 : Prop := ∀ (δ k : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), affine_ratio_cover_point_coordinates f z δ k →
  binary_vanishing_condition f z ((δ + 2) ^ 10 * (k + 1))
def subfield_arithmetic_condition : Prop := intermediate_field_size_condition → intermediate_field_condition_77

def polynomial_system_elimination_condition : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), Sized_1 f δ H →
  MvPolynomial.eval z f = 0 → binary_vanishing_condition f z (inp_100 δ H)
def intermediate_field_degree_criterion : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), Sized_1 f δ H →
  Irreducible (MvPolynomial.map (Int.castRingHom NaturalScalarFamilyCondition) f) →
    (∀ z : Fin 2 → ℤ, MvPolynomial.eval z f = 0 → ∀ j, |z j| ≤ 2 ^ ((15 * (δ + 1)) ^ (45 * 10 ^ 15) * (H + 1))) ∨
    (∃ a b : ℤ, a ≠ 0 ∧ f = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) ∨
    binary_polynomial_size_condition f δ ((δ + 2) ^ 200 * (H + 1))
def prime_absolute_value_condition_15 : Prop := intermediate_field_degree_criterion → subfield_valuation_condition_1 → TorsionPhasePermutation → intermediate_field_condition_110 → reciprocal_charts_inv_sub_stability → intermediate_field_bound_32 → polynomial_relation_condition_1 →
  intermediate_field_extension_condition_8 → number_field_generator_bound_3 → number_field_extension_estimate_2 → intermediate_field_condition_77 → polynomial_system_elimination_condition
def valuation_representation_condition : Prop := polynomial_system_elimination_condition → multivariate_degree_condition_7 ∧ polynomial_degree_growth_condition_1
def subfield_degree_condition_4 : Prop := polynomial_degree_growth_condition_1 → multivariate_height_condition_4

end w_arith.IntegralPoints_1

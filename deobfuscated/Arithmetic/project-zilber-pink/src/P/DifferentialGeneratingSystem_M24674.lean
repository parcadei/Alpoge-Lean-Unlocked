import Mathlib
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.IntegralMatrixWitness_M45796
import P.BoundedCoefficientFamily_M44476

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.E

open MvPolynomial residue_matrix_condition_6.G

noncomputable section

def rank_preserving_evaluation_bound {n : ℕ} (j : Fin n) : Finset (Fin n) := Finset.univ.filter fun i => i ≤ j

def selected_indices_1 {n : ℕ} (z : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => z ≤ i.val

def digit_indices (z : ℕ) : Finset (Fin 10) := Finset.univ.filter fun i => i.val < z

def exceptional_indices (z : ℕ) : Set (Fin 10) := {i | i.val < z}

def lie_representation_of_adjoint_generation (δ : ℕ) : ℕ := δ ^ 10

@[irreducible] def reindexed_weighted_element (δ : ℕ) : ℕ := δ ^ 20000

def valuation_degree_cutoff (δ : ℕ) : ℕ := δ ^ 28

def twenty_seventh_power_bound (δ : ℕ) : ℕ := δ ^ 27

def scaled_adjoint_representation_bound (δ : ℕ) : ℕ := 11 ^ 10 * lie_representation_of_adjoint_generation δ

def polynomial_variable_condition {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) (m : MvPolynomial (Fin n) R) : Prop :=
  m.vars ⊆ rank_preserving_evaluation_bound j ∧ m.coeff (Finsupp.single j m.totalDegree) ≠ 0

def polynomial_variable_condition_1 {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) (m : MvPolynomial (Fin n) R) : Prop :=
  polynomial_variable_condition j m ∧ 0 < m.totalDegree

def finite_polynomial_system_estimate {n : ℕ} (j : Fin n) (c : Fin n → ℕ) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i + C (c i : ℤ) * X j else X i

def triangular_coordinate_shear {n : ℕ} (j : Fin n) (c : Fin n → ℕ) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i - C (c i : ℤ) * X j else X i

def coordinate_combination {F : Type*} (y q : Fin 5 → F) : Fin 10 → F := Fin.append y q

def IndicatorDecomposition (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  ∀ j : Fin 10, z ≤ j.val → polynomial_variable_condition_1 j (m j) ∧ (m j).totalDegree ≤ δ ∧ coefficient_complexity (m j) ≤ 2 ^ (δ ^ 2)

def polynomial_pair_degree_condition_1 (δ : ℕ) (lam mu : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  (∀ i, (lam i).IsHomogeneous 1 ∧ coefficient_complexity (lam i) ≤ 2 ^ (δ ^ 2)) ∧
    (∀ i, (mu i).IsHomogeneous 1 ∧ coefficient_complexity (mu i) ≤ 2 ^ (δ ^ 2)) ∧
    (∀ i, bind₁ lam (mu i) = X i) ∧ (∀ i, bind₁ mu (lam i) = X i)

def coordinate_polynomial_relations {F : Type*} [Field F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  z ≤ 10 ∧ polynomial_pair_degree_condition_1 δ lam mu ∧ (∀ i, aeval ξ (lam i) = x i) ∧ IndicatorDecomposition z δ m ∧
    ∀ j : Fin 10, z ≤ j.val → aeval ξ (m j) = 0 ∧ aeval ξ (pderiv j (m j)) ≠ 0

def DifferentialCoordinateSystem {F : Type*} [Field F] (z δ : ℕ) (ξ : Fin 10 → F) : Prop :=
  ∀ G : MvPolynomial (Fin 10) ℤ, G ≠ 0 → G.vars ⊆ digit_indices z → BoundedCoefficientFamily G (reindexed_weighted_element δ) → aeval ξ G ≠ 0

section FieldTuple

variable {CyclotomicBaseField : Type*} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField]

def cyclotomic_parameter_algebra (z : ℕ) (η : Fin 10 → CyclotomicBaseField) : Subalgebra ℚ CyclotomicBaseField := Algebra.adjoin ℚ (η '' exceptional_indices z)

def cyclotomic_coordinate_field (z : ℕ) (η : Fin 10 → CyclotomicBaseField) : IntermediateField ℚ CyclotomicBaseField :=
  IntermediateField.adjoin ℚ (η '' exceptional_indices z)

def cyclotomic_coordinate_field_2 (z : ℕ) (η : Fin 10 → CyclotomicBaseField) : IntermediateField ℚ CyclotomicBaseField :=
  IntermediateField.adjoin ℚ (η '' {i | i.val + 1 < z})

def cyclotomic_coordinate_map (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField) : Fin 5 → CyclotomicBaseField :=
  fun i => aeval η (lam (Fin.castAdd 5 i))

def cyclotomic_coordinate_vector (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField) : Fin 5 → CyclotomicBaseField :=
  fun i => aeval η (lam (Fin.natAdd 5 i))

def cyclotomic_polynomial_value (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField) : CyclotomicBaseField :=
  cyclotomic_coordinate_vector lam η 0 - cyclotomic_coordinate_map lam η 0

def cyclotomic_coordinate_condition {F : Type*} [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField) : Prop :=
  IntermediateField.adjoin ℚ (Set.range η) = ⊤ ∧
    AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1) ∧
    (∀ i, IsIntegral (cyclotomic_parameter_algebra z η) (η i)) ∧
    (∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) ∧
    FiniteDimensional (cyclotomic_coordinate_field z η) CyclotomicBaseField ∧ Module.finrank (cyclotomic_coordinate_field z η) CyclotomicBaseField ≤ lie_representation_of_adjoint_generation δ ∧
    ∀ G : MvPolynomial (Fin 10) ℚ, aeval η G = 0 → aeval ξ G = 0

def derivation_coordinate_condition (z : ℕ) (η : Fin 10 → CyclotomicBaseField) (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (i : Fin 10) : Prop :=
  ∀ j : Fin 10, j.val < z → d (η j) = if j = i then 1 else 0

def ten_input_auxiliary_polynomial (z : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  ∏ j ∈ selected_indices_1 z, pderiv j (m j)

def eva_110 (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField) : CyclotomicBaseField :=
  aeval η (ten_input_auxiliary_polynomial z m) * aeval (cyclotomic_coordinate_map lam η) (real_regularity_at ℤ) * aeval (cyclotomic_coordinate_vector lam η) (real_regularity_at ℤ)

def DifferentialGeneratingSystem (z δ : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField) (k : ℕ) : Set CyclotomicBaseField :=
  {φ | ∃ G : MvPolynomial (Fin 10) ℚ, G.totalDegree ≤ 30 * δ * k ∧ φ = aeval η G / eva_110 z lam m η ^ k}

end FieldTuple

def integral_coordinate_polynomial (i : Fin 5) : MvPolynomial (Fin 10) ℤ := X (Fin.castAdd 5 i)

def fin_five_int_polynomial_family (i : Fin 5) : MvPolynomial (Fin 10) ℤ := X (Fin.natAdd 5 i)

def weighted_auxiliary_polynomial (μ : ℕ) (i : Fin 5) : MvPolynomial (Fin 10) ℤ :=
  (μ.factorial : MvPolynomial (Fin 10) ℤ) * fin_five_int_polynomial_family i -
    ∑ j ∈ Finset.range (μ + 1), ((μ.factorial / j.factorial : ℕ) : MvPolynomial (Fin 10) ℤ) *
      bind₁ integral_coordinate_polynomial ((D ℤ)^[j] (X i)) * (fin_five_int_polynomial_family 0 - integral_coordinate_polynomial 0) ^ j

def differential_system_local_valuation_condition : Prop :=
  ∀ (n : ℕ) (j : Fin n) (G : MvPolynomial (Fin n) ℤ), G ≠ 0 → G.vars ⊆ rank_preserving_evaluation_bound j →
    ∀ (L : Type) [Field L] [CharZero L] (analytic_at_of_local_condition : L) (l1 : Fin n → L),
      (analytic_at_of_local_condition ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) →
        ∃ c : Fin n → ℕ, (∀ i, c i ≤ G.totalDegree + 1) ∧ (∀ i, j ≤ i → c i = 0) ∧
          analytic_at_of_local_condition + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * (c i : L) ≠ 0 ∧
          polynomial_variable_condition j (bind₁ (finite_polynomial_system_estimate j c) G)

def differential_system_valuation_condition : Prop :=
  ∀ (n : ℕ) (j : Fin n) (c : Fin n → ℕ) (b : ℕ), (∀ i, c i ≤ b) → ∀ H : MvPolynomial (Fin n) ℤ,
    (bind₁ (finite_polynomial_system_estimate j c) H).totalDegree = H.totalDegree ∧
    (bind₁ (triangular_coordinate_shear j c) H).totalDegree = H.totalDegree ∧
    coefficient_complexity (bind₁ (finite_polynomial_system_estimate j c) H) ≤ coefficient_complexity H * (b + 1) ^ H.totalDegree ∧
    coefficient_complexity (bind₁ (triangular_coordinate_shear j c) H) ≤ coefficient_complexity H * (b + 1) ^ H.totalDegree ∧
    bind₁ (finite_polynomial_system_estimate j c) (bind₁ (triangular_coordinate_shear j c) H) = H ∧
    bind₁ (triangular_coordinate_shear j c) (bind₁ (finite_polynomial_system_estimate j c) H) = H ∧
    ∀ j' : Fin n, j < j' →
      (polynomial_variable_condition j' H → polynomial_variable_condition j' (bind₁ (finite_polynomial_system_estimate j c) H)) ∧
        pderiv j' (bind₁ (finite_polynomial_system_estimate j c) H) = bind₁ (finite_polynomial_system_estimate j c) (pderiv j' H)

def double_block_equiv : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (K : ℕ), 1024 ≤ K →
    ∃ z δ : ℕ, K ≤ δ ∧ δ ≤ K ^ (50000 ^ 10) ∧
      ∃ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
        coordinate_polynomial_relations x z δ ξ lam mu m ∧ DifferentialCoordinateSystem z δ ξ ∧
          (∀ j : Fin 10, z ≤ j.val → coefficient_complexity (m j) ≤ 2 ^ δ) ∧
          ∀ i, coefficient_complexity (lam i) ≤ 2 ^ δ ∧ coefficient_complexity (mu i) ≤ 2 ^ δ

def exists_char_zero_realization_1 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ), 1024 ≤ δ → coordinate_polynomial_relations x z δ ξ lam mu m →
      ∃ (CyclotomicBaseField : Type) (_ : Field CyclotomicBaseField) (_ : CharZero CyclotomicBaseField) (η : Fin 10 → CyclotomicBaseField), cyclotomic_coordinate_condition z δ ξ m η

def cyclotomic_coordinates_under_substitution : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (CyclotomicBaseField : Type) [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField)
    (j : Fin 10) (c : Fin 10 → ℕ), j.val < z → cyclotomic_coordinate_condition z δ ξ m η →
      cyclotomic_coordinate_condition z δ (fun i => aeval ξ (triangular_coordinate_shear j c i)) (fun i => bind₁ (finite_polynomial_system_estimate j c) (m i))
        (fun i => aeval η (triangular_coordinate_shear j c i))

def bounded_relation_mod_power : Prop :=
  ∀ (n z0 T' ω padic_field_derivation : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℚ)) (I : Type) [Fintype I]
    (Ψ : I → MvPolynomial (Fin n) ℚ),
    (∀ j : Fin n, z0 ≤ j.val → polynomial_variable_condition_1 j ((Rel j).coeff 0)) →
    (∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i) →
    (∀ ι, (Ψ ι).totalDegree ≤ padic_field_derivation) →
    T' * (∏ j ∈ selected_indices_1 (n := n) z0, ((Rel j).coeff 0).totalDegree) * (padic_field_derivation + ω * T' + 1) ^ z0 <
      Fintype.card I →
    ∃ v : I → ℚ, v ≠ 0 ∧ ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℚ),
      (∀ j i, ((A j).coeff i).totalDegree ≤ padic_field_derivation + ω * i) ∧
      ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ selected_indices_1 (n := n) z0, A j * Rel j).coeff i = 0

def bounded_polynomial_relation_mod_power : Prop :=
  ∀ (n z0 T' ω padic_field_derivation h : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℤ)) (I : Type) [Fintype I]
    (Ψ : I → MvPolynomial (Fin n) ℤ),
    (∀ j : Fin n, z0 ≤ j.val → polynomial_variable_condition_1 j ((Rel j).coeff 0)) →
    (∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i) →
    (∀ ι, (Ψ ι).totalDegree ≤ padic_field_derivation) →
    (∀ ι, coefficient_complexity (Ψ ι) ≤ 2 ^ h) →
    (∀ j : Fin n, z0 ≤ j.val → ∑ i ∈ (Rel j).support, coefficient_complexity ((Rel j).coeff i) ≤ 2 ^ h) →
    T' * (∏ j ∈ selected_indices_1 (n := n) z0, ((Rel j).coeff 0).totalDegree) * (padic_field_derivation + ω * T' + 1) ^ z0 <
      Fintype.card I →
    let NilpotentPeriodMap := Fintype.card I + n * T' * (padic_field_derivation + ω * T' + 1) ^ n
    ∃ v : I → ℤ, v ≠ 0 ∧ (∀ ι, |v ι| ≤ 2 ^ (NilpotentPeriodMap * (2 * h + NilpotentPeriodMap))) ∧
      ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℤ),
        (∀ j i, ((A j).coeff i).totalDegree ≤ padic_field_derivation + ω * i) ∧
        (∀ j i mon, |((A j).coeff i).coeff mon| ≤ 2 ^ (NilpotentPeriodMap * (2 * h + NilpotentPeriodMap))) ∧
        ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ selected_indices_1 (n := n) z0, A j * Rel j).coeff i = 0

@[irreducible] def valuation_size_bound_1 (z δ γ : ℕ) : ℕ := (scaled_adjoint_representation_bound δ * γ + 1) ^ z * (scaled_adjoint_representation_bound δ + 1) + 10 * (δ ^ 14 * γ + 1) ^ 10

@[irreducible] def algebraic_coordinate_condition (z δ γ β : ℕ) : ℕ := 2 ^ (valuation_size_bound_1 z δ γ * (2 * (β * scaled_adjoint_representation_bound δ) + valuation_size_bound_1 z δ γ))

def indicator_homogeneous_relation : Prop :=
  ∀ (z δ γ β : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (u v : MvPolynomial (Fin 10) ℤ),
    z ≤ 10 → 1024 ≤ δ → 1 ≤ γ → 1 ≤ β → IndicatorDecomposition z δ m →
    u.totalDegree ≤ γ → v.totalDegree ≤ γ → coefficient_complexity u ≤ 2 ^ β → coefficient_complexity v ≤ 2 ^ β →
      ∃ b : Fin (scaled_adjoint_representation_bound δ + 1) → MvPolynomial (Fin 10) ℤ, (∃ i, b i ≠ 0) ∧
        (∀ i, (b i).vars ⊆ digit_indices z ∧ (b i).totalDegree ≤ δ ^ 14 * γ ∧
          ∀ mon, |(b i).coeff mon| ≤ (algebraic_coordinate_condition z δ γ β : ℤ)) ∧
        ∃ A : Fin 10 → MvPolynomial (Fin 10) ℤ, (∀ j, (A j).totalDegree ≤ δ ^ 14 * γ) ∧
          ∑ i : Fin (scaled_adjoint_representation_bound δ + 1), b i * u ^ (scaled_adjoint_representation_bound δ - i.val) * v ^ i.val = ∑ j ∈ selected_indices_1 z, A j * m j

def bounded_relation_at_evaluation : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (CyclotomicBaseField : Type) [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z δ γ β : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField)
    (v : MvPolynomial (Fin 10) ℤ),
    z ≤ 10 → 1024 ≤ δ → 1 ≤ γ → 1 ≤ β → IndicatorDecomposition z δ m → cyclotomic_coordinate_condition z δ ξ m η →
    v.totalDegree ≤ γ → coefficient_complexity v ≤ 2 ^ β → aeval η v ≠ 0 →
      ∃ b : Fin (scaled_adjoint_representation_bound δ + 1) → MvPolynomial (Fin 10) ℤ, b 0 ≠ 0 ∧
        (∀ i, (b i).vars ⊆ digit_indices z ∧ (b i).totalDegree ≤ δ ^ 14 * γ ∧
          ∀ mon, |(b i).coeff mon| ≤ (algebraic_coordinate_condition z δ γ β : ℤ)) ∧
        ∑ i : Fin (scaled_adjoint_representation_bound δ + 1), aeval η (b i) * aeval η v ^ i.val = 0

def valuation_aeval_upper_bound : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (CyclotomicBaseField : Type) [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z δ γ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField)
    (v : MvPolynomial (Fin 10) ℤ) (w : Fin 10), w.val + 1 = z →
    1024 ≤ δ → 1 ≤ γ → IndicatorDecomposition z δ m → cyclotomic_coordinate_condition z δ ξ m η →
    v.totalDegree ≤ γ → aeval η v ≠ 0 →
    ∀ (nu : AddValuation CyclotomicBaseField (WithTop ℤ)) (π : CyclotomicBaseField), uniformizer_condition_2 (κ := cyclotomic_coordinate_field_2 z η) (η w) nu π →
      nu (aeval η v) ≤ (((δ ^ 24 * γ : ℕ) : ℤ) : WithTop ℤ)

def number_field_valuation_condition_26 : Prop :=
  ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K), Transcendental κ s →
    FiniteDimensional (IntermediateField.adjoin κ {s}) K →
    ∀ (v : AddValuation K (WithTop ℤ)) (π : K), uniformizer_condition_2 (κ := κ) s v π →
    ∀ p : Polynomial κ, Irreducible p → 0 < v (Polynomial.aeval s p) →
      v (Polynomial.aeval s p) ≤
        ((Module.finrank (IntermediateField.adjoin κ {s}) K : ℤ) : WithTop ℤ)

def refined_point_equations_and_nonvanishing : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (y q : Fin 5 → F), Num_100 y → Num_100 q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → coordinate_polynomial_relations (coordinate_combination y q) z δ ξ lam mu m → DifferentialCoordinateSystem z δ ξ →
    ∀ (CyclotomicBaseField : Type) [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (η : Fin 10 → CyclotomicBaseField), cyclotomic_coordinate_condition z δ ξ m η →
      aeval (cyclotomic_coordinate_map lam η) (tendsto_inv_pow_at_top_zero ℤ) = 0 ∧ aeval (cyclotomic_coordinate_vector lam η) (tendsto_inv_pow_at_top_zero ℤ) = 0 ∧ cyclotomic_polynomial_value lam η ≠ 0 ∧
        aeval (cyclotomic_coordinate_map lam η) (real_regularity_at ℤ) ≠ 0 ∧ aeval (cyclotomic_coordinate_vector lam η) (real_regularity_at ℤ) ≠ 0 ∧ aeval η (ten_input_auxiliary_polynomial z m) ≠ 0

def exists_unique_coordinate_derivation : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (CyclotomicBaseField : Type) [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField),
    cyclotomic_coordinate_condition z δ ξ m η → ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField, derivation_coordinate_condition z η d i

def cleared_derivative_degree_bound : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (CyclotomicBaseField : Type) [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField)
    (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (i : Fin 10),
    1 ≤ δ → IndicatorDecomposition z δ m → cyclotomic_coordinate_condition z δ ξ m η → aeval η (ten_input_auxiliary_polynomial z m) ≠ 0 → i.val < z → derivation_coordinate_condition z η d i →
      ∀ j : Fin 10, ∃ G : MvPolynomial (Fin 10) ℚ, G.totalDegree ≤ 10 * δ ∧
        aeval η (ten_input_auxiliary_polynomial z m) * d (η j) = aeval η G

def differential_generators_derivation_shift : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (CyclotomicBaseField : Type) [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField),
    1 ≤ δ → polynomial_pair_degree_condition_1 δ lam mu → IndicatorDecomposition z δ m → cyclotomic_coordinate_condition z δ ξ m η → eva_110 z lam m η ≠ 0 →
      (∀ k, (0 : CyclotomicBaseField) ∈ DifferentialGeneratingSystem z δ lam m η k ∧
        ∀ φ ψ, φ ∈ DifferentialGeneratingSystem z δ lam m η k → ψ ∈ DifferentialGeneratingSystem z δ lam m η k →
          φ + ψ ∈ DifferentialGeneratingSystem z δ lam m η k ∧ -φ ∈ DifferentialGeneratingSystem z δ lam m η k) ∧
      (∀ k k' φ ψ, φ ∈ DifferentialGeneratingSystem z δ lam m η k → ψ ∈ DifferentialGeneratingSystem z δ lam m η k' → φ * ψ ∈ DifferentialGeneratingSystem z δ lam m η (k + k')) ∧
      (∀ k k', k ≤ k' → DifferentialGeneratingSystem z δ lam m η k ⊆ DifferentialGeneratingSystem z δ lam m η k') ∧
      (∀ (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (i : Fin 10), i.val < z → derivation_coordinate_condition z η d i →
        ∀ k φ, φ ∈ DifferentialGeneratingSystem z δ lam m η k → d φ ∈ DifferentialGeneratingSystem z δ lam m η (k + 2))

def two_sided_valuation_bound : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (CyclotomicBaseField : Type) [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField) (w : Fin 10),
    w.val + 1 = z → 1024 ≤ δ → polynomial_pair_degree_condition_1 δ lam mu → IndicatorDecomposition z δ m → cyclotomic_coordinate_condition z δ ξ m η →
    eva_110 z lam m η ≠ 0 →
    ∀ (nu : AddValuation CyclotomicBaseField (WithTop ℤ)) (π : CyclotomicBaseField), uniformizer_condition_2 (κ := cyclotomic_coordinate_field_2 z η) (η w) nu π →
      ∀ φ ∈ DifferentialGeneratingSystem z δ lam m η 20, φ ≠ 0 →
        ((-(twenty_seventh_power_bound δ : ℤ) : ℤ) : WithTop ℤ) ≤ nu φ ∧ nu φ ≤ (((twenty_seventh_power_bound δ : ℕ) : ℤ) : WithTop ℤ)

def coordinate_bound_of_derivation_vanishing : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (CyclotomicBaseField : Type) [Field CyclotomicBaseField] [CharZero CyclotomicBaseField]
    (η : Fin 10 → CyclotomicBaseField) (d : Fin 10 → Derivation ℚ CyclotomicBaseField CyclotomicBaseField),
    1024 ≤ δ → coordinate_polynomial_relations (coordinate_combination y q) z δ ξ lam mu m → cyclotomic_coordinate_condition z δ ξ m η →
    (∀ i : Fin 10, i.val < z → derivation_coordinate_condition z η (d i) i) →
    (∀ i : Fin 10, i.val < z → d i (cyclotomic_coordinate_map lam η 0) = 0) →
      affineHeight_1 (y 0) ≤ (reindexed_weighted_element δ : ℝ)

end

end residue_matrix_condition_6.E

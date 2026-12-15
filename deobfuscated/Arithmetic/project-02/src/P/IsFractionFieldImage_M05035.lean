module
public import P.ExistsValuationAdaptedCoordinates_M25699

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open MvPolynomial IntermediateField

abbrev integral_parameter_space (s : ℕ) := MvPolynomial (Fin s) ℤ
abbrev extension_index_2 (s : ℕ) := FractionRing (integral_parameter_space s)
abbrev integral_index_type (s : ℕ) := AlgebraicClosure (extension_index_2 s)
abbrev integral_coordinate_family_1 (s : ℕ) := integralClosure (integral_parameter_space s) (integral_index_type s)
abbrev extension_index (s : ℕ) := IntermediateField (extension_index_2 s) (integral_index_type s)

abbrev restrict_derivation_to_int {s : ℕ} : integral_parameter_space s →+* integral_coordinate_family_1 s := algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s)

def extension_index_element {s : ℕ} (K : extension_index s) (i : Fin s) : K :=
  algebraMap (extension_index_2 s) K (algebraMap (integral_parameter_space s) (extension_index_2 s) (MvPolynomial.X i))

def arithmetic_point_condition (X b : ℕ) {s : ℕ} (y : integral_coordinate_family_1 s) : Prop :=
  ∀ (χ : integral_coordinate_family_1 s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (restrict_derivation_to_int (MvPolynomial.X i))‖ ≤ r) → ‖χ y‖ ≤ (X * r) ^ b

def IsFractionFieldImage (X b : ℕ) {s : ℕ} {K : extension_index s} (f : K) : Prop :=
  ∃ y z : integral_coordinate_family_1 s, (y : integral_index_type s) ∈ K ∧ (z : integral_index_type s) ∈ K ∧ arithmetic_point_condition X b y ∧ arithmetic_point_condition X b z ∧ z ≠ 0 ∧
    (f : integral_index_type s) * z = y

structure CoordinateDerivations {s : ℕ} (K : extension_index s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (extension_index_element K j) = if i = j then 1 else 0

def CoordinateDerivations.det {s : ℕ} {K : extension_index s} (𝒟 : CoordinateDerivations K) (v : Fin s → K) : K := (Matrix.of fun a i => 𝒟.D i (v a)).det

def intermediate_field_integrality_2 : Prop :=
  ∀ (σ : Type) (X a b : ℕ) (P P' : MvPolynomial σ ℤ), 2 ≤ X →
    (projective_point_field_condition X a P → a ≤ b → projective_point_field_condition X b P) ∧ (projective_point_field_condition X b P → projective_point_field_condition X b (-P)) ∧
    (projective_point_field_condition X a P → projective_point_field_condition X b P' → projective_point_field_condition X (max a b + 1) (P + P')) ∧
    (projective_point_field_condition X a P → projective_point_field_condition X b P' → projective_point_field_condition X (a + b) (P * P')) ∧
    (∀ i, projective_point_field_condition X b P → projective_point_field_condition X (2 * b) (pderiv i P)) ∧
    ∀ (τ : Type) (Q : σ → MvPolynomial τ ℤ), projective_point_field_condition X a P → (∀ i, projective_point_field_condition X b (Q i)) → projective_point_field_condition X (a + a * b) (aeval Q P)

def arithmetic_point_stability : Prop :=
  ∀ (s X a b : ℕ) (y y' : integral_coordinate_family_1 s), 2 ≤ X →
    (arithmetic_point_condition X a y → a ≤ b → arithmetic_point_condition X b y) ∧ (arithmetic_point_condition X b y → arithmetic_point_condition X b (-y)) ∧
    (arithmetic_point_condition X a y → arithmetic_point_condition X b y' → arithmetic_point_condition X (max a b + 1) (y + y')) ∧
    (arithmetic_point_condition X a y → arithmetic_point_condition X b y' → arithmetic_point_condition X (a + b) (y * y')) ∧
    (∀ P : integral_parameter_space s, projective_point_field_condition X b P → arithmetic_point_condition X b (restrict_derivation_to_int P)) ∧
    (∀ (ι : Type) (P : MvPolynomial ι ℤ) (v : ι → integral_coordinate_family_1 s), projective_point_field_condition X a P → (∀ i, arithmetic_point_condition X b (v i)) →
      arithmetic_point_condition X (a + a * b) (aeval v P)) ∧
    ∀ (φ : integral_index_type s ≃ₐ[extension_index_2 s] integral_index_type s) (hφ : IsIntegral (integral_parameter_space s) (φ y)), arithmetic_point_condition X b y →
      arithmetic_point_condition X b (⟨φ y, hφ⟩ : integral_coordinate_family_1 s)

def intermediate_field_integrality_condition_3 : Prop :=
  ∀ (s : ℕ) (t : Fin s → ℂ), ∃ χ : integral_coordinate_family_1 s →+* ℂ, ∀ i, χ (restrict_derivation_to_int (MvPolynomial.X i)) = t i

def integral_extension_condition_2 : Prop :=
  ∀ (X b s : ℕ) (q : Polynomial (integral_coordinate_family_1 s)) (y : integral_coordinate_family_1 s), 2 ≤ X → q.Monic → (∀ k, arithmetic_point_condition X b (q.coeff k)) →
    q.IsRoot y → arithmetic_point_condition X (b + 1) y

def integral_subfield_condition_2 : Prop :=
  ∀ (s n : ℕ) (q : Polynomial (integral_coordinate_family_1 s)) (χ : integral_coordinate_family_1 s →+* ℂ) (c : Fin n → ℂ), q.Monic →
    q.map χ = ∏ i, (Polynomial.X - Polynomial.C (c i)) →
    ∃ y : Fin n → integral_coordinate_family_1 s, q = ∏ i, (Polynomial.X - Polynomial.C (y i)) ∧ ∀ i, χ (y i) = c i

def intermediate_field_integrality_condition : Prop :=
  ∀ (s : ℕ) (q : Polynomial (integral_coordinate_family_1 s)) (χ : integral_coordinate_family_1 s →+* ℂ) (c : ℂ), q.Monic → (q.map χ).IsRoot c →
    ∃ y, q.IsRoot y ∧ χ y = c

def integral_extension_condition_8 : Prop :=
  ∀ (X b s : ℕ) (P : integral_parameter_space s), 2 ≤ X → arithmetic_point_condition X b (restrict_derivation_to_int P) →
    P.totalDegree ≤ b ∧ (∀ a, (P.coeff a).natAbs ≤ X ^ b) ∧ projective_point_field_condition X (b + s * b) P

def integral_extension_reduction : Prop := intermediate_field_integrality_condition_3 → integral_extension_condition_8

def integral_extension_condition_61 : Prop :=
  ∀ (X b N s : ℕ) (K : extension_index s) [FiniteDimensional (extension_index_2 s) K] (y : integral_coordinate_family_1 s) (hy : (y : integral_index_type s) ∈ K),
    2 ≤ X → Module.finrank (extension_index_2 s) K ≤ N → arithmetic_point_condition X b y →
    bounded_integral_polynomial X ((s + 1) * (N * b + N)) (minpoly (integral_parameter_space s) y) ∧ (minpoly (integral_parameter_space s) y).natDegree ≤ N ∧
    (∃ P : integral_parameter_space s, algebraMap (integral_parameter_space s) (extension_index_2 s) P = Algebra.trace (extension_index_2 s) K ⟨y, hy⟩ ∧ arithmetic_point_condition X (b + N) (restrict_derivation_to_int P)) ∧
    ∃ (P : integral_parameter_space s) (y' : integral_coordinate_family_1 s), (y' : integral_index_type s) ∈ K ∧ restrict_derivation_to_int P = y * y' ∧ (y ≠ 0 → P ≠ 0) ∧
      arithmetic_point_condition X (2 * (N * b + N)) (restrict_derivation_to_int P) ∧ arithmetic_point_condition X (2 * (N * b + N)) y'

def integral_growth_condition (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : integral_coordinate_family_1 s), 2 ≤ X → s ≤ b → arithmetic_point_condition X b Θ → (minpoly (integral_parameter_space s) Θ).natDegree ≤ b →
    ∃ ν : integral_parameter_space s, ν ≠ 0 ∧ projective_point_field_condition X (G b) ν ∧
      (∃ e : Polynomial (integral_parameter_space s),
        Polynomial.aeval Θ (minpoly (integral_parameter_space s) Θ).derivative * Polynomial.aeval Θ e = restrict_derivation_to_int (ν ^ 2)) ∧
      ∀ y : integral_coordinate_family_1 s, (y : integral_index_type s) ∈ (extension_index_2 s)⟮(Θ : integral_index_type s)⟯ → arithmetic_point_condition X b y →
        ∃ e : Polynomial (integral_parameter_space s), bounded_integral_polynomial X (G b) e ∧ restrict_derivation_to_int ν * y = Polynomial.aeval Θ e

def nonempty_coordinate_derivations : Prop :=
  ∀ (s : ℕ) (K : extension_index s) [FiniteDimensional (extension_index_2 s) K], Nonempty (CoordinateDerivations K)

def intermediate_integrality_condition : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] (D : Derivation ℤ R R) (v : ι → R) (P : MvPolynomial ι ℤ),
    D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o)

def integral_complexity_bound (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (K : extension_index s) [FiniteDimensional (extension_index_2 s) K] (𝒟 : CoordinateDerivations K), 2 ≤ X → s ≤ b →
    Module.finrank (extension_index_2 s) K ≤ b →
    (∀ f : K, IsFractionFieldImage X b f → IsFractionFieldImage X b f⁻¹ ∧ ∀ i, IsFractionFieldImage X (G b) (𝒟.D i f)) ∧
    (∀ v : Fin s → K, (∀ a, IsFractionFieldImage X b (v a)) → IsFractionFieldImage X (G b) (𝒟.det v)) ∧
    ∀ (ι : Type) [Fintype ι] (v : ι → K) (P : MvPolynomial ι ℤ), Fintype.card ι ≤ b → (∀ i, IsFractionFieldImage X b (v i)) →
      projective_point_field_condition X b P → IsFractionFieldImage X (G b) (aeval v P)

def fraction_field_image_integral_growth_condition (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : integral_coordinate_family_1 s) (𝒟 : CoordinateDerivations (extension_index_2 s)⟮(Θ : integral_index_type s)⟯) (v : Option (Fin s) → (extension_index_2 s)⟮(Θ : integral_index_type s)⟯)
    (j : Fin s), 2 ≤ X → s ≤ b → arithmetic_point_condition X b Θ → (minpoly (integral_parameter_space s) Θ).natDegree ≤ b → (∀ o, IsFractionFieldImage X b (v o)) →
    𝒟.det (fun i => v (some i)) ≠ 0 → 𝒟.det (Function.update (fun i => v (some i)) j (v none)) ≠ 0 →
    ∃ P, projective_point_field_condition X (G b) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧ aeval v (pderiv (some j) P) ≠ 0

def witt_lift_condition_1 : Prop := arithmetic_point_stability → integral_extension_condition_8 → integral_extension_condition_61

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

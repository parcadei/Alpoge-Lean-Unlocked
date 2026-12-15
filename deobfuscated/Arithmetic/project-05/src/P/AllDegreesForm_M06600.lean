import P.Value_M35703
import P.EtaleSolution_M71087

namespace w_arith.NumberFieldTower_5
def weight_factor (q n : ℕ) : ℕ := (2 * n + 4) ^ 4 ^ (q + 1)
def matrix_degree_bound_1 (n : ℕ) : ℕ := weight_factor (2 * n + 1) (6 * n + 6) ^ 4
end w_arith.NumberFieldTower_5

noncomputable section
namespace w_arith.NumberFieldTower_5
open NumberField Height MvPolynomial Module witt_homogeneous_certificate

def coset_family_compatibility {F ι τ : Type} [Field F] [Fintype τ] {Λ : Set τ} (s : CosetPolynomialFamily F Λ) (ρ : ι → MvPolynomial τ F) : Prop :=
  ∀ x y : τ → AlgebraicClosure F, x ≠ 0 → (∀ l ∈ Λ, x l ≠ 0) → (∀ i, aeval x (ρ i) = 0) → HomogeneousOppositeMap ρ x y →
    (∀ a b c, x c ^ (s.W + s.k) * s.value_1 a b x y = x b ^ (s.W + s.k) * s.value_1 a c x y) ∧
      ∀ a b (t : AlgebraicClosure F), s.value_1 a b x (y + t • x) = s.value_1 a b x y

def derivation_scalar_integrality (evaluation_at_injective_places : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : CosetPolynomialFamily F Λ) (z : τ → F), finrank ℚ F ∈ 𝒟 → evaluation_at_injective_places ∨ Λ = ∅ → Fintype.card ι ≤ n → Fintype.card τ ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → s.m ≤ n → s.W ≤ n → s.k ≤ n → coset_family_compatibility s ρ →
    (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) → s.HomogeneousGluingLaw ρ z →
      (s.k / s.m - 1 / (n + 1) : ℝ) * logHeight z ≤ affine_ratio_height (fun _ => ()) Λ z +
        A n * (coeffHeight_1 ρ + finrank ℚ F) + B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def Uniform_1 : Prop := ∃ A C, derivation_scalar_integrality True Set.univ A C C
def weighted_order_bound : Prop := ∀ d, ∃ A C, derivation_scalar_integrality True {d} A (fun _ _ => 1) C
def residue_model_polynomial_vector_condition : Prop := ∃ A C, Computable A ∧ Computable₂ C ∧ derivation_scalar_integrality False Set.univ A C C
def AllDegreesForm_1 : Prop := ∃ (A B : ℕ → ℕ) (C : ℕ → ℕ → ℕ), derivation_scalar_integrality True Set.univ A (fun n _ => B n) C

def polynomial_abs_bound : Prop := ∀ (q n : ℕ) (ι F : Type) [Fintype ι] [Field F] [NumberField F]
  (f P : MvPolynomial (Fin (q + 1)) F) (ρ : ι → MvPolynomial (Fin (q + 1)) F) (H : ℝ),
  Fintype.card ι ≤ (n + 1) ^ (q + 1) → (finSuccEquiv F q f).Monic → f.totalDegree = (finSuccEquiv F q f).natDegree →
    f.totalDegree ≤ n → P.totalDegree ≤ n → (∀ i, (ρ i).totalDegree ≤ n) → (∀ α, AbcStatement_1.ht (f.coeff α) ≤ H) →
    (∀ i α, AbcStatement_1.ht ((ρ i).coeff α) ≤ H) →
    (∃ x : Fin (q + 1) → AlgebraicClosure F, aeval x f = 0 ∧ (∀ i, aeval x (ρ i) = 0) ∧ aeval x P ≠ 0) →
    ∃ (ρ' : Set (MvPolynomial (Fin q) F)) (P' : MvPolynomial (Fin q) F), P'.totalDegree ≤ 2 * n ^ 2 ∧
      (∀ g ∈ ρ', g.totalDegree ≤ 2 * n ^ 2 ∧ ∀ α, AbcStatement_1.ht (g.coeff α) ≤ (n + 2) ^ (2 * q + 8) * (H + 1)) ∧
      (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ', aeval x g = 0) ∧ aeval x P' ≠ 0) ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra F L] (x : Fin q → L), (∀ g ∈ ρ', aeval x g = 0) → aeval x P' ≠ 0 →
        ∃ ξ : L, aeval (Fin.cons ξ x : Fin (q + 1) → L) f = 0 ∧ (∀ i, aeval (Fin.cons ξ x : Fin (q + 1) → L) (ρ i) = 0) ∧
          aeval (Fin.cons ξ x : Fin (q + 1) → L) P ≠ 0

def intermediate_field_condition_24 : Prop := ∀ (q n : ℕ) (F : Type) [Field F] [NumberField F] (ρ : Set (MvPolynomial (Fin q) F))
  (P : MvPolynomial (Fin q) F) (H : ℝ), 0 ≤ H → P.totalDegree ≤ n →
    (∀ g ∈ ρ, g.totalDegree ≤ n ∧ ∀ α, AbcStatement_1.ht (g.coeff α) ≤ H) →
    (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (x : Fin q → L), finrank F L ≤ weight_factor q n ∧
      IntermediateField.adjoin F (Set.range x) = ⊤ ∧ (∀ i, AbcStatement_1.ht (x i) ≤ weight_factor q n * (H + 1)) ∧
      (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0
def intermediate_field_local_condition : Prop := polynomial_abs_bound → intermediate_field_condition_24

def intermediate_field_degree_condition_24 : Prop := ∀ (q n : ℕ) (F : Type) [Field F] [NumberField F] (ρ : Set (MvPolynomial (Fin q) F))
  (P : MvPolynomial (Fin q) F) (H : ℝ), 0 ≤ H → P.totalDegree ≤ n →
    (∀ g ∈ ρ, g.totalDegree ≤ n ∧ ∀ α, AbcStatement_1.ht (g.coeff α) ≤ H) →
    (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0) →
    ∃ φ : MvPolynomial (Fin q) F →ₗ[F] F, φ P ≠ 0 ∧
      (∀ α : Fin q →₀ ℕ, α.degree ≤ n → AbcStatement_1.ht (φ (monomial α 1)) ≤ (q + n + 1) * weight_factor q n ^ 3 * (H + 1)) ∧
      ∀ Q, (∀ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) → aeval x Q = 0) → φ Q = 0
def intermediate_field_global_condition : Prop := intermediate_field_condition_24 → intermediate_field_degree_condition_24

def intermediate_field_extension_condition_7 : Prop := ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ)
  (ρ : ι → MvPolynomial τ F) (s : CosetPolynomialFamily F Λ), Fintype.card τ ≤ n → (∀ i, (ρ i).totalDegree ≤ n) →
    s.m ≤ n → s.W ≤ n → s.k ≤ n → coset_family_compatibility s ρ → ∃ s' : CosetPolynomialFamily F Λ, s'.m = s.m ∧ s'.W = s.W ∧ s'.k = s.k ∧
      coset_family_compatibility s' ρ ∧ coeffHeight_1 s'.σ ≤ matrix_degree_bound_1 n * (coeffHeight_1 ρ + finrank ℚ F) ∧
      ∀ a, ∃ c : Fin s'.N → F, ∀ b, s.σ (a, b) = ∑ a', c a' • s'.σ (a', b)
def intermediate_field_uniform_bound : Prop := intermediate_field_degree_condition_24 → intermediate_field_extension_condition_7

def intermediate_field_polynomial_condition_21 : Prop := intermediate_field_extension_condition_7 → ∀ evaluation_at_injective_places 𝒟 A B C, evaluation_bound_condition evaluation_at_injective_places 𝒟 A B C →
  derivation_scalar_integrality evaluation_at_injective_places 𝒟 (fun n => A n * (matrix_degree_bound_1 n + 1)) B C

end w_arith.NumberFieldTower_5

module
public import P.EncardGeOfShortVector_M38007

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix Height w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound
open Fintype (card)

def system_height_weight {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ) : ℝ :=
  logHeight fun I : Fin m → ν => (B.submatrix id I).det

def rational_subspace_height_bound {ν : Type} [Fintype ν] (W : Submodule ℚ (ν → ℚ)) (h : ℝ) : Prop :=
  ∃ (m : ℕ) (B : Matrix (Fin m) ν ℚ), LinearIndependent ℚ B.row ∧ Submodule.span ℚ (Set.range B.row) = W ∧
    system_height_weight B ≤ h

def iterated_derivation {K κ : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (ℓ : List κ) (g : K) : K :=
  ℓ.foldr (fun i x => v i x) g

def factorial_bound_absorption {K κ ν : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (Ψ : ν → K) (j : ℕ) : Submodule K (ν → K) :=
  Submodule.span K {x | ∃ ℓ : List κ, ℓ.length < j ∧ x = iterated_derivation v ℓ ∘ Ψ}

namespace Germ
variable (𝒢 : Germ ℚ) {ι κ ν : Type} [Fintype ν] (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (j : ℕ)

def rational_relation_space : Submodule ℚ (ν → ℚ) := Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length < j ∧ x = 𝒢.z.val ∘ iterated_derivation v ℓ ∘ Ψ}

def placewise_integral_shift_decomposition : Prop := ∀ w, ∃ (m : ℕ) (b : Matrix (Fin m) ν 𝒢.K) (Q : Matrix ν (Fin m) ℤ), m ≤ card ν ∧
  (∀ x ∈ factorial_bound_absorption v Ψ j, x = (x ᵥ* Q.map ((↑) : ℤ → 𝒢.K)) ᵥ* b) ∧ (∀ i, 𝒢.z.val ∘ b i ∈ 𝒢.rational_relation_space v Ψ j) ∧
  (∀ i l, ∃ (k : ι) (c : ℤ), b i l + c = f k ∧ rational_place_norm w (𝒢.z.val (f k)) ≤ 1) ∧ (w = none → ∀ i, ∑ l, |Q l i| ≤ 1)
end Germ

def prime_independence_condition_1 : Prop := ∀ (k : Type) [Field k] (m n : ℕ) (B : Matrix (Fin m) (Fin n) k), LinearIndependent k B.row →
  (∀ c : ℕ, 0 < c → c ≤ n ^ 2 → (c : k) ≠ 0) →
    ∃ i : ℕ, i ≤ n ^ 2 ∧ (B * Matrix.of fun (l : Fin n) (j : Fin m) => ((l : ℕ) : k) ^ (j : ℕ) * (i : k) ^ (l : ℕ)).det ≠ 0

def AffineRatioCover : Prop := ∀ (ν : Type) [Fintype ν] (m : ℕ) (B : Matrix (Fin m) ν ℚ), LinearIndependent ℚ B.row →
  ∃ 𝒬 : Finset (Matrix ν (Fin m) ℤ), 𝒬.card ≤ 2 * card ν ^ 2 + 2 ∧
    (∀ Q ∈ 𝒬, (∀ l i, |Q l i| ≤ 2 ^ (3 * card ν ^ 2)) ∧ (B * Q.map ((↑) : ℤ → ℚ)).det ≠ 0 ∧
      ∀ i l,
      logHeight₁ (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l) ≤ system_height_weight B + 5 * card ν ^ 3) ∧
    ∀ w, ∃ Q ∈ 𝒬, (∀ i l, rational_place_norm w (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l) ≤ 1) ∧ (w = none → ∀ i, ∑ l, |Q l i| ≤ 1)

def prime_linear_independence_condition : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.ArithmeticScaleConditions a X L 4 → card ν ≤ a → j ≤ a → 𝒢.IndependentTriple X L v →
  (∀ l, 𝒢.EquivariantDomainMap X L (Ψ l)) → (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 3) (iterated_derivation v ℓ (Ψ l))) ∧
    ∃ (m : ℕ) (ℓ : Fin m → List κ), (∀ i, (ℓ i).length < j) ∧
      Submodule.span 𝒢.K (Set.range fun i => iterated_derivation v (ℓ i) ∘ Ψ) = factorial_bound_absorption v Ψ j ∧
      (LinearIndependent ℚ fun i => 𝒢.z.val ∘ iterated_derivation v (ℓ i) ∘ Ψ) ∧
      Submodule.span ℚ (Set.range fun i => 𝒢.z.val ∘ iterated_derivation v (ℓ i) ∘ Ψ) = 𝒢.rational_relation_space v Ψ j

def prime_linear_relation_condition : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (h : ℝ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.ArithmeticScaleConditions a X L 5 → 4 * card ν ^ 4 ≤ a → j ≤ a → 𝒢.IndependentTriple X L v →
  (∀ l, 𝒢.EquivariantDomainMap X L (Ψ l)) → rational_subspace_height_bound (𝒢.rational_relation_space v Ψ j) h → ∃ (n : ℕ) (f : Fin n → 𝒢.K),
    𝒢.ScaleSeparationBounds (4 * card ν ^ 4) X (L + submodule_dimension_bound_of_span a 5) f ∧ (∀ k, logHeight₁ (𝒢.z.val (f k)) ≤ h + 5 * card ν ^ 3) ∧
      𝒢.placewise_integral_shift_decomposition f v Ψ j

def prime_span_condition_1 : Prop := ∀ (𝒢 : Germ ℚ) (j : ℕ) (ι κ ν : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (E : Matrix κ κ ℚ) (w : Option Nat.Primes) (ε M : ℝ),
  (∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A) →
  (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, iterated_derivation v ℓ (Ψ l) ∈ 𝒢.z.A) → (∀ i ≤ j, 𝒢.placewise_integral_shift_decomposition f v Ψ i) → 0 ≤ ε →
  (∀ i, filtered_witt_bound w ε (𝒢.z.val ∘ f) ((E * 𝒢.exists_complementary_rank_minor v f) i)) → (∀ l, rational_place_norm w (𝒢.z.val (Ψ l)) ≤ M) →
  ∀ ℓ : List κ, ℓ.length ≤ j → ∃ x : ν → ℚ,
    x - 𝒢.z.val ∘ iterated_derivation (fun i => ∑ b, (E i b : 𝒢.K) • v b) ℓ ∘ Ψ ∈ 𝒢.rational_relation_space v Ψ ℓ.length ∧
      ∀ l, rational_place_norm w (x l) ≤ M * (w.elim (card ν * ε) fun _ => 1) ^ ℓ.length

def prime_basis_condition_1 : Prop := ∀ (ν τ : Type) [Fintype ν] (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) (ψ : ν → ℚ) (δ : ℝ), ψ ≠ 0 →
  0 < δ → (∀ w M, (∀ l, rational_place_norm w (ψ l) ≤ M) → ∀ t, n t < j → ∃ y : ν → ℚ,
    y - x t ∈ Submodule.span ℚ (x '' {t' | n t' < n t}) ∧ ∀ l, rational_place_norm w (y l) ≤ M * (w.elim δ fun _ => 1) ^ n t) →
  ∃ (m : ℕ) (t : Fin m → τ), (∀ i, n (t i) < j) ∧ LinearIndependent ℚ (x ∘ t) ∧
    Submodule.span ℚ (Set.range (x ∘ t)) = Submodule.span ℚ (x '' {t' | n t' < j}) ∧
      system_height_weight (Matrix.of (x ∘ t)) ≤ m * logHeight ψ + (∑ i, n (t i) : ℕ) * Real.log δ + card ν ^ 2

def prime_rank_condition_2 : Prop := ∀ (𝒢 : Germ ℚ) (j : ℕ) (ι κ ν : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (ε : ℝ),
  (∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A) →
  (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, iterated_derivation v ℓ (Ψ l) ∈ 𝒢.z.A) → (∀ i ≤ j, 𝒢.placewise_integral_shift_decomposition f v Ψ i) → 0 < ε →
  (∀ i k, ⁅v i, v k⁆ = 0) → 𝒢.z.val ∘ Ψ ≠ 0 → IndependentLatticeFrame (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) ε →
    let m := Module.finrank ℚ (𝒢.rational_relation_space v Ψ (j + 1))
    ∃ p : ℕ, (∀ j₀, (m - j₀ ^ card κ) * j₀ ≤ p) ∧
      rational_subspace_height_bound (𝒢.rational_relation_space v Ψ (j + 1)) (m * logHeight (𝒢.z.val ∘ Ψ) + p * Real.log (card ν * ε) + card ν ^ 2)

def prime_dependence_condition_1 : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (h : ℝ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.ArithmeticScaleConditions a X L 5 → card ν ≤ a → 0 < j → j < a → 𝒢.IndependentTriple X L v →
  (∀ l, 𝒢.EquivariantDomainMap X L (Ψ l)) → rational_subspace_height_bound (𝒢.rational_relation_space v Ψ j) h → 𝒢.rational_relation_space v Ψ j = 𝒢.rational_relation_space v Ψ (j + 1) → 𝒢.rational_relation_space v Ψ j ≠ ⊤ →
    ∃ y : ν → 𝒢.K, y ≠ 0 ∧ ∑ l, y l * Ψ l = 0 ∧
      ∀ l, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 5) (y l) ∧ logHeight₁ (𝒢.z.val (y l)) ≤ h ∧ ∀ i, v i (y l) = 0

def prime_coefficient_condition_2 : Prop := ∀ (𝒢 : Germ ℚ) (a a' k h j₀ X L r : ℕ) (J : ℝ) (ι ν : Type) [Fintype ι] [Fintype ν] (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 0 < k → k ≤ a → a + 16 * card ν ^ 6 * (h + 1) ≤ a' →
  2 * j₀ ^ r ≤ card ν → 2 * h * k < j₀ → 𝒢.Wro_100 a' X L (L + submodule_dimension_bound_of_span a' 6) J → 𝒢.IterateUpperBound a X L J f → 𝒢.IndependentTriple X L v →
  LinearIndependent ℚ (𝒢.exists_complementary_rank_minor v f).row → (∀ i k, ⁅v i, v k⁆ = 0) → 𝒢.ScaleSeparationBounds a' X L Ψ →
  logHeight (𝒢.z.val ∘ Ψ) ≤ h * J → 𝒢.exists_extension_with_rational_approximation a' X (L + submodule_dimension_bound_of_span a' 6) J f v (J / k) ∨
    ∃ y : ν → 𝒢.K, y ≠ 0 ∧ ∑ l, y l * Ψ l = 0 ∧ ∀ l, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a' 6) (y l) ∧
      logHeight₁ (𝒢.z.val (y l)) ≤ (card ν * h + 1 : ℕ) * J ∧ ∀ i, v i (y l) = 0

def affine_ratio_cover_of_prime_independence : Prop := is_surjective_mod_prime.AbsoluteValueExtensionLaws → valuation_comparison_hypothesis → prime_independence_condition_1 → AffineRatioCover
def prime_linear_independence_of_integrality : Prop := absolute_value_integral_condition → polynomial_family_hypothesis_2 → prime_linear_independence_condition
def prime_linear_relation_of_affine_ratio_cover : Prop := absolute_value_integral_condition → polynomial_family_hypothesis_2 → AffineRatioCover → prime_linear_independence_condition → prime_linear_relation_condition
def prime_span_of_absolute_value_independence : Prop := is_surjective_mod_prime.AbsoluteValueExtensionLaws → graded_expansion_absolute_value_independence → prime_span_condition_1
def prime_dimension_condition : Prop := is_surjective_mod_prime.AbsoluteValueExtensionLaws → prime_basis_condition_1
def prime_generation_condition : Prop := prime_span_condition_1 → prime_basis_condition_1 → prime_rank_condition_2
def prime_independence_criterion_1 : Prop := absolute_value_integral_condition → polynomial_family_hypothesis_2 → prime_linear_independence_condition → prime_dependence_condition_1
def prime_linear_independence_condition_3 : Prop := polynomial_system_elimination_condition → absolute_value_integral_condition → prime_linear_independence_condition → prime_linear_relation_condition → prime_rank_condition_2 → prime_dependence_condition_1 → prime_coefficient_condition_2
def linear_independence_of_prime_coefficients : Prop := valuation_comparison_hypothesis → absolute_value_integral_condition → polynomial_family_hypothesis_2 → exists_diagonal_derivations → prime_coefficient_condition_2 → linear_independence_condition

end w_arith.V.number_field_polynomial_2

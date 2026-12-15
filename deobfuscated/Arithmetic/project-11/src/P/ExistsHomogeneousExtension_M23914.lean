import P.TorusApproximationOfLinearMaps_M47533

open scoped BigOperators
noncomputable section
namespace ExplicitBounds_1.IntegralPolynomialModel
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def optional_coordinate_value_1 {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1

def null_membership_of_filtered_product_conditions : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι κ φ : Type) (n k k' : ℕ)
    (r : WittCoordinateLift p κ (polynomial_coordinate_index K n ι)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (v a g h t w ℓ : polynomial_coordinate_index K n ι) (u : φ → polynomial_coordinate_index K n ι)
    (𝒳 : Submodule K (polynomial_coordinate_index K n ι)), 2 * k + 2 ≤ k' → 1 ≤ k →
    v - (1 + a * g) ∈ w_arith.associated_submodule_2 p K n k r * weight_filtration_1 p _ K 1 k → a ∈ weight_filtration_1 p _ K 1 1 →
    g ∈ weight_filtration_1 p _ K 1 k → t ∈ weight_filtration_1 p _ K 1 1 → w ∈ weight_filtration_1 p _ K 1 1 → h ∈ weight_filtration_1 p _ K 1 k →
    ℓ ∈ weight_filtration_1 p _ K 1 1 → ℓ ∈ weight_filtration_1 p _ K τ (γ 2) → 𝒳 ≤ weight_filtration_1 p _ K 1 k → 𝒳 ≤ weight_filtration_1 p _ K τ (γ 1) →
    (∀ f, ∀ X ∈ 𝒳, ∃ B ∈ weight_filtration_1 p _ K 1 k, X - u f * B ∈ weight_filtration_1 p _ K 1 k ∧
      X - u f * B ∈ weight_filtration_1 p _ K τ (γ 0) ∧
      g * (X - u f * B) ∈ w_arith.associated_submodule_2 p K n k r * weight_filtration_1 p _ K 1 k) →
    g * h ∈ (𝒳 ⊔ w_arith.associated_submodule_2 p K n k r) * weight_filtration_1 p _ K 1 k → ℓ - (t * h + v * w) ∈
        w_arith.associated_submodule_2 p K n k r →
    ℓ ∈ w_arith.null p K n k' r τ γ (optional_coordinate_value_1 v u) 3

def polynomial_weight_condition_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] (n : ℕ),
    0 < n →
    (∀ F : MvPolynomial ι ℤ, disjoint_average_norm_dist_bounds p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) F) =
      (aeval (exists_universal_support_polynomial p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1)) ∧
    (∀ (κ : Type) (r : WittCoordinateLift p κ (polynomial_coordinate_index K n ι)) (k : ℕ) (i : κ), 1 ≤ k →
      (r i).coeff 0 ^ p ^ (n - 1) ∈ w_arith.associated_submodule_2 p K n k r) ∧
    (∀ (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ l ∈ F.vars, τ l ≤ t₀) →
      disjoint_average_norm_dist_bounds p (fun _ : ι => n) K F ∈ weight_filtration_1 p _ K τ (t₀ * F.totalDegree)) ∧
    ∀ (F : MvPolynomial ι K) (z : ι → ℤ),
      ev K _ (integer_witt_lift p K z) (disjoint_average_norm_dist_bounds p (fun _ : ι => n) K F) = eval (fun l => (z l : K)) F

def polynomial_coordinate_hypothesis_1 : Prop := ∀ (d : ℤ) (E : ℕ) (X : ℝ), d ≠ 0 → 0 ≤ X →
  ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ w_arith.derivation_finset_prod (1 + a * d ^ E) ∧
    w_arith.derivation_finset_prod (1 + a * d ^ E) ≤ X + E * w_arith.derivation_finset_prod d + 2 ∧ w_arith.derivation_finset_prod a ≤ X + 1

def matrix_image_polynomial_specialization_condition : Prop :=
  ∀ (ι : Type) [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ),
    F.totalDegree ≤ k → 0 ≤ A → 0 ≤ B → (∀ a, w_arith.derivation_finset_prod (F.coeff a) ≤ A) → (∀ l, w_arith.derivation_finset_prod (z l) ≤ B) →
      w_arith.derivation_finset_prod (eval z F) ≤ A + k * B + k * Fintype.card ι

abbrev bounded_variable_type (σ : Type) (κ : ℕ) : Type := {a : σ →₀ ℕ // a.degree = κ}

abbrev extended_polynomial_index (α β σ : Type) (κ : ℕ) : Type :=
  (α ⊕ β) ⊕ (Fin 3 ⊕ bounded_variable_type σ κ ⊕ bounded_variable_type σ κ × bounded_variable_type σ κ ⊕
    bounded_variable_type σ κ × bounded_variable_type σ κ)

abbrev polynomial_variable_index (β σ : Type) (κ : ℕ) : Type :=
  β ⊕ (Fin 2 ⊕ bounded_variable_type σ κ × bounded_variable_type σ κ)

def presentation_degree_bound (k κ E k' m C a : ℕ) : ℕ :=
  (C + 1) * (k + 1) ^ 2 * (k * k' + κ * k + E * (k ^ 2 + 2) + k + 4) + 4 * m +
    2 * (k' + E + κ + 1) + a + 2

def exists_homogeneous_extension {ι : Type} (k : ℕ) (F : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ a ∈ F.support, monomial (a.mapDomain some + Finsupp.single none (k - a.degree)) (F.coeff a)

def bounded_common_denominator : Prop :=
  ∀ (ι : Type) [Fintype ι] (t : ι → ℚ) (B : ℝ), (∀ l, Height.logHeight₁ (t l) ≤ B) → 0 ≤ B →
    ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ w_arith.derivation_finset_prod N ≤ Fintype.card ι * B ∧
      (∀ l, w_arith.derivation_finset_prod (x l) ≤ Fintype.card ι * B) ∧
      ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N

def polynomial_evaluation_condition_25 : Prop :=
  ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 →
    (∀ f, a f ≠ 0 ∧ d f ≠ 0) → (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
    ∃ u A B lam mu : φ → ℤ,
      (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧ lam f * B f * d f + mu f * u f = 1 ∧
        w_arith.derivation_finset_prod (u f) ≤ w_arith.derivation_finset_prod (a f) ∧ w_arith.derivation_finset_prod (A f) ≤ w_arith.derivation_finset_prod (a f) ∧ w_arith.derivation_finset_prod (B f) ≤ w_arith.derivation_finset_prod b ∧
            w_arith.derivation_finset_prod (lam f) ≤ w_arith.derivation_finset_prod (a f) ∧
        w_arith.derivation_finset_prod (mu f) ≤ w_arith.derivation_finset_prod b + w_arith.derivation_finset_prod (d f) + 1) ∧
      Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
      ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
        ∑ f, w_arith.derivation_finset_prod (u f)

def polynomial_relation_condition_119 : Prop :=
  ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (x : φ → ℚ) (y : ℚ), (∀ f, x f ≠ 0) → y ≠ 0 →
    ∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
      (∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)) +
        Real.log |(y : ℝ)|

abbrev polynomial_variable_index_2 (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3

abbrev polynomial_index_pair (ζ φ : Type) : Type := Option φ × ζ ⊕ φ × Fin 2

section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)

def finite_family_polynomial_1 (σ ν : Type) (T : Finset φ) : MvPolynomial (polynomial_variable_index_2 σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))

def optional_variable_polynomial (σ : Type) (f : Option φ) : MvPolynomial (polynomial_variable_index_2 σ ν φ) ℤ :=
  X (.inl (some (.inr (bi f))))

def auxiliary_integral_polynomial : MvPolynomial (polynomial_variable_index_2 σ ν φ) ℤ :=
  rename .inl (exists_homogeneous_extension k D) * (optional_variable_polynomial bi σ none * finite_family_polynomial_1 σ ν Finset.univ)

def homogeneous_variable_substitution : polynomial_index_pair ζ φ → MvPolynomial (polynomial_variable_index_2 σ ν φ) ℤ
  | .inl (f, w) => rename .inl (exists_homogeneous_extension k (b f w)) * (X (.inr (.inl f)) *
      optional_variable_polynomial bi σ none * finite_family_polynomial_1 σ ν Finset.univ)
  | .inr (f, i) => rename .inl (exists_homogeneous_extension k D) * (finite_family_polynomial_1 σ ν (Finset.univ.erase f) *
      if i = 0 then X (.inr (.inr (f, 1))) * optional_variable_polynomial bi σ (some f) * X (.inr (.inl none)) ^ a
      else optional_variable_polynomial bi σ none * (1 - X (.inr (.inr (f, 2))) * X (.inr (.inr (f, 1))) *
          X (.inr (.inl (some f))) ^ a))

end

def period_growth_bound (n k k' h_le_1771 h_le_3116 h_arg_2747 period_growth_bounds : ℕ) : ℕ :=
  8 * (n * k + 2) * (h_arg_2747 + 1) * (h_le_1771 + h_le_3116 + 2) ^ 2 * (k + 1) ^ 3 + k' + 2 * k + 2 * period_growth_bounds + n * k + 3

end ExplicitBounds_1.IntegralPolynomialModel

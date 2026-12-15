import P.SmallIntegralBasis_M83699

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module

section CommonModulusApproximation_1
variable (F : Type) [Field F] [NumberField F]
def inp_100 : ℕ := Nat.clog 2 (finrank ℚ F) + 2
def matrix_height_constant : ℝ := Real.log (3 * degree_exponential_bound F) + log_discriminant F
end CommonModulusApproximation_1

def value_1 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (c : Finset (Fin r) → ℤ) : R :=
  ∑ J, (c J : R) * phased_period_coordinate s ∅ J

structure BoundedIntegralLifts {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (Λ : ℝ) :
    Prop where
  lift : ∀ x : 𝓞 F, ∃ c, value_1 s c = x ∧ ∀ J, |(c J : ℝ)| ≤ Real.exp Λ * (1 + house (x : F))
  mab_100 : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ, ∑ J,
      (x J : ℂ) * phased_period_coordinate (fun i => φ (s i)) ∅ J = 0) →
    ∃ c, value_1 s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ

def exists_house_bounded_integral_lifts : Prop := ∀ (F : Type) [Field F] [NumberField F],
    ∃ (r : ℕ) (s : Fin r → 𝓞 F), r ≤ 7 * inp_100 F ∧
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp (200 * inp_100 F * matrix_height_constant F)) ∧
  BoundedIntegralLifts s (10 ^ 5 * inp_100 F ^ 2 * matrix_height_constant F)

def weighted_matrix_entry {R : Type} [CommRing R] {r m : ℕ} (s : Fin r → R)
    (g : Matrix (linear_independence_data m r) (linear_independence_data m r) R) (I : linear_independence_data m r)
    (c : Finset (Fin r) → ℤ) : R := ∑ I', g I I' * ∑ J, (c J : R) * phased_period_coordinate s I'.1 J

def all_support_weights_le {r : ℕ} (ℓ : ℝ) (c : Finset (Fin r) → ℤ) (B : ℝ) : Prop :=
  ∀ J, |(c J : ℝ)| * Real.exp (ℓ * J.card) ≤ B

structure AdaptedUnimodularMatrix {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (m : ℕ)
    (ℓ H E : ℝ) where
  g : Matrix (linear_independence_data m r) (linear_independence_data m r) (𝓞 F)
  unit : IsUnit g.det
  adapted : ∀ I I', g I I' ≠ 0 → I'.1.card ≤ I.1.card
  rank : linear_independence_data m r → ℕ
  rank_inj : Function.Injective rank
  step : linear_independence_data m r → 𝓞 F
  frame_ne_succ_vanishing : ∀ I, step I ≠ 0 ∧ house ((step I : 𝓞 F) : F) ≤ Real.exp H
  wt : linear_independence_data m r → ℝ
  finsupp_weight_bound : ∀ I, |wt I| ≤ H
  shift : ∀ I (N : ℤ), ∃ c, value_1 s c = 0 ∧ weighted_matrix_entry s g I c = N * step I ∧
      (∀ I', rank I < rank I' → weighted_matrix_entry s g I' c = 0) ∧
    all_support_weights_le ℓ c (|(N : ℝ)| * Real.exp (wt I) + Real.exp H)
  total : ∑ I, ((m : ℝ) - I.1.card) * (wt I - ℓ * I.1.card) ≤ E

structure BoundedIntegerFamily (F : Type) [Field F] [NumberField F] (n K : ℕ) (H T : ℝ) where
  r : ℕ
  r_le : r ≤ 40 * n * inp_100 F
  s : Fin r → 𝓞 F
  ℓ : ℝ
  norm_embedding_le_mul_height_of_ne_zero : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  weight : 0 ≤ ℓ ∧ ℓ * r ≤ H
  off : ∀ i (v : ℤ), |v| ≤ K → s i ≠ v
  lift : ∀ x : 𝓞 F, ∃ c, value_1 s c = x ∧ all_support_weights_le ℓ c (Real.exp T * house (x : F) + Real.exp H)
  flag : ∀ m, m ≤ n → AdaptedUnimodularMatrix s m ℓ H (n ^ 5 * matrix_height_constant F + T)

def number_field_scale (F : Type) [Field F] [NumberField F] (n K : ℕ) : ℝ :=
  10 ^ 12 * n ^ 6 * inp_100 F ^ 2 * (matrix_height_constant F + Real.log (K + 1))
def number_field_constant_1 (F : Type) [Field F] [NumberField F] (n : ℕ) : ℝ := (100 * n * inp_100 F) ^ (n + 3)

def arithmetic_matrix_condition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n K : ℕ), 0 < n →
  Nonempty (BoundedIntegerFamily F n K (number_field_scale F n K) (number_field_constant_1 F n))

end w_arith.AllDegreesForm_1

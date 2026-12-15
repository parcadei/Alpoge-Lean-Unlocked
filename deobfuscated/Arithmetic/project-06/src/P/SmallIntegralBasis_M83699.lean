import P.DedekindFactorialBound_M57941

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module
open scoped nonZeroDivisors InnerProductSpace

def lattice_vector_condition {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Submodule ℤ E) (y : E) : Prop :=
  ∀ x ∈ L, ∃ m : ℤ, ⟪y, x⟫_ℝ = m

def number_field_independence_condition_3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), 0 < d → LinearIndependent ℝ b →
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ ^ d ≤ √d ^ d * ∏ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖

def inner_product_family_condition {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} (b : Fin d → E) : Prop :=
  ∀ i, ∀ x ∈ Submodule.span ℤ (Set.range b), x ∉ Submodule.span ℝ (b '' Set.Iio i) →
    ∀ y ∈ Submodule.span ℝ (b '' Set.Iio i), ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ ‖x - y‖

def number_field_linear_independence_condition : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    ∃ b' : Fin d → E, LinearIndependent ℝ b' ∧ Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) ∧
      inner_product_family_condition b'

def linear_span_condition : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E) (ρ : ℝ), LinearIndependent ℝ b →
    inner_product_family_condition b → (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 →
      lattice_vector_condition (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) →
    ∀ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ d * ρ

def linear_independence_condition_1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    inner_product_family_condition b → ∀ i j, i ≤ j → ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤
      Real.exp (Real.log d * (1 + Real.log d / 2)) * ‖InnerProductSpace.gramSchmidt ℝ b j‖

def number_field_independence_condition_2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    ∀ y ∈ Submodule.span ℝ (Set.range b), ∃ x ∈ Submodule.span ℤ (Set.range b),
      ‖y - x‖ ^ 2 ≤ (∑ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2) / 4

def matrix_normalization_condition {R : Type} [Zero R] [One R] {d : ℕ} (N : Matrix (Fin d) (Fin d) R) : Prop :=
  (∀ i, N i i = 1) ∧ ∀ i j, i < j → N i j = 0

def linear_independence_hypothesis : Prop :=
  ∀ (d : ℕ) (N : Matrix (Fin d) (Fin d) ℝ), matrix_normalization_condition N → ∃ U : Matrix (Fin d) (Fin d) ℤ, matrix_normalization_condition U ∧
    ∀ i j, |(U.map (Int.cast : ℤ → ℝ) * N) i j| ≤ (d : ℝ) ^ Nat.clog 2 d ∧
      |(U.map (Int.cast : ℤ → ℝ) * N)⁻¹ i j| ≤ (d : ℝ) ^ Nat.clog 2 d

section Field
variable (F : Type) [Field F] [NumberField F]

def degree_exponential_bound : ℝ := 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F)

def independence_constant : ℝ := Real.exp (4 * (1 + Real.log (finrank ℚ F)) ^ 2)

structure SmallIntegralBasis (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) : Prop where
  norm_embedding_le_mul_height_of_ne_zero : ∀ j, house ((ω j : 𝓞 F) : F) ≤ independence_constant F * Real.exp (log_discriminant F)
  abs_repr_le_mul_house : ∀ (a : 𝓞 F) i, |(ω.repr a i : ℝ)| ≤ independence_constant F * house (a : F)
end Field

def fractional_ideal_approximation_at_infinity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult → ∀ x : mixedEmbedding.mixedSpace F, ∃ u ∈ I,
      ∀ w, mixedEmbedding.normAtPlace w (x - mixedEmbedding F u) ≤ degree_exponential_bound F * N w

def integral_basis_linear_independence_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, degree_exponential_bound F * N w ≤ w u ∧ w u ≤ 3 * degree_exponential_bound F * N w

def integral_basis_independence_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ degree_exponential_bound F * w (u : F)

def number_field_prime_condition_35 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ ω, SmallIntegralBasis F ω

def phased_period_coordinate {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (I J : Finset (Fin r)) : R :=
  if I ⊆ J then ∏ i ∈ J \ I, s i else 0

abbrev linear_independence_data (n r : ℕ) : Type := {I : Finset (Fin r) // 1 ≤ I.card ∧ I.card < n}

structure SmallIntegerFamily (F : Type) [Field F] [NumberField F] (n K : ℕ) (H : ℝ) where
  r : ℕ
  r_le : (r : ℝ) ≤ 20 * n ^ 2 * (1 + Real.log (finrank ℚ F))
  s : Fin r → 𝓞 F
  norm_embedding_le_mul_height_of_ne_zero : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp H
  off : ∀ i (w : InfinitePlace F), 2 * (K : ℝ) + 4 ≤ w (s i)
  rel : linear_independence_data n r → Finset (Fin r) → ℤ
  bounded_degree_non_cm_reduction : ∀ A J, |(rel A J : ℝ)| ≤ Real.exp H
  rel_scaled_eq_zero : ∀ A, ∑ J, (rel A J : 𝓞 F) * phased_period_coordinate s ∅ J = 0
  jacobian_det_ne_zero_of_is_algebraic : (Matrix.of fun I A : linear_independence_data n r => ∑ J, (rel A J : 𝓞 F) * phased_period_coordinate s I.1 J).det ≠ 0
  finite_exponent_condition_1 : ∀ (Λ : Type) [Fintype Λ] (z : Λ → 𝓞 F), ∃ (m : 𝓞 F) (c : Λ → Finset (Fin r) → ℤ), m ≠ 0 ∧
    house (m : F) ≤ Real.exp ((Fintype.card Λ + 1) * H) ∧
    ∀ l, m * z l = ∑ J, (c l J : 𝓞 F) * phased_period_coordinate s ∅ J ∧ (z l = 0 → c l = 0) ∧
      ∀ J, |(c l J : ℝ)| ≤ Real.exp ((Fintype.card Λ + 1) * H) * max 1 (house ((z l : 𝓞 F) : F))

def number_field_linear_independence_bound_1 (F : Type) [Field F] [NumberField F] (n K : ℕ) : ℝ :=
  400 * n ^ 4 * (1 + Real.log (finrank ℚ F)) ^ 3 * (1 + log_discriminant F + Real.log (K + 1))

def number_field_independence_condition_4 : Prop := ∀ n r d : ℕ, d * (r + 1) ^ (2 * n - 2) ≤ 2 ^ r →
  ∃ v : Fin d → Finset (Fin r), Pairwise fun a b => 2 * n - 1 ≤ (symmDiff (v a) (v b)).card

def linear_independence_bound_10 : Prop := ∀ (n r d : ℕ) (v : Fin d → Finset (Fin r)),
  (Pairwise fun a b => 2 * n - 1 ≤ (symmDiff (v a) (v b)).card) →
  LinearIndependent ℂ fun (x : Fin d × {I : Finset (Fin r) // I.card < n}) (J : Finset (Fin r)) =>
    phased_period_coordinate (fun i => if i ∈ v x.1 then (1 : ℂ) else 0) x.2.1 J

def integral_tuple_independence_condition {F : Type} [Field F] [NumberField F] (n : ℕ) {r : ℕ} (s : Fin r → 𝓞 F) : Prop :=
  ∀ y : {I : Finset (Fin r) // I.card < n} → F, ∃ c : Finset (Fin r) → ℚ,
    ∀ I, ∑ J, (c J : F) * ((phased_period_coordinate s I.1 J : 𝓞 F) : F) = y I

def independent_family_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n r : ℕ) (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)),
    finrank ℚ F * (r + 1) ^ (2 * n - 2) ≤ 2 ^ r → ∃ s : Fin r → 𝓞 F, integral_tuple_independence_condition n s ∧
      ∀ i j, |ω.repr (s i) j| ≤ (finrank ℚ F * (r + 1) ^ n : ℕ)

def number_field_span_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n r : ℕ) (s : Fin r → 𝓞 F) (c : ℤ), integral_tuple_independence_condition n s → integral_tuple_independence_condition n fun i => s i + (c : 𝓞 F)

def arithmetic_independence_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n K : ℕ), 0 < n → Nonempty (SmallIntegerFamily F n K (number_field_linear_independence_bound_1 F n K))

end w_arith.AllDegreesForm_1

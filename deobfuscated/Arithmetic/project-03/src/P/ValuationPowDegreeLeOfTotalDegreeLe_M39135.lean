module
public import P.LatticeWeightSum_M59558

@[expose] public section

noncomputable section
namespace Corollaries_1.ArithmeticBasis_1
open Finset NumberField IsDedekindDomain

section basis_coordinate_space
variable {K ι : Type} [Fintype ι]

def paired_integrals_eq_diagonal (b : K → ℝ) (Y : Finset K) : ℝ := ∑ u ∈ Y, b u ^ 2

def lie_word_functional_of_graph_condition (b : ι → K → ℝ) (Y : Finset K) : ℝ := ∑ i, paired_integrals_eq_diagonal (b i) Y

def weighted_norm_mul_le (b : ι → K → ℝ) (Z : Finset (ι → K)) : ℝ := ∑ z ∈ Z, ∏ i, b i (z i)

def weighted_sum_condition (A : Finset K) (b : ι → K → ℝ) : Prop := ∀ i, (∀ u, 0 ≤ b i u) ∧ paired_integrals_eq_diagonal (b i) A ≤ 1

def valuation_compatible_subalgebra (A : Finset K) (Z : Finset (ι → K)) (L : ℝ) : Prop :=
  ∀ b : ι → K → ℝ, (∀ i u, 0 ≤ b i u) → weighted_norm_mul_le b Z ≤ L * ∏ i, √(paired_integrals_eq_diagonal (b i) A)

variable [AddCommGroup K]

def finite_point_family_condition_1 (A : Finset K) (Z : Finset (ι → K)) : Prop := ∀ z ∈ Z, (∀ i, z i ∈ A) ∧ ∑ i, z i = 0

def derivation_scalar_integrality (n : ℕ) (A : Finset K) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ Z : Finset (ι → K), finite_point_family_condition_1 A Z → valuation_compatible_subalgebra A Z M

open Classical in
def finite_set_weight (A : Finset K) (b : ι → K → ℝ) (s : K) : ℝ :=
  weighted_norm_mul_le b {x ∈ Fintype.piFinset fun _ => A | ∑ i, x i = s}

def vector_length_condition (l : ℕ) (z : ι → K) : Prop := ∀ τ : Finset ι, #τ = l → ∑ i ∈ τ, z i ≠ 0

end basis_coordinate_space

def weighted_indicator_distance {α C : Type} [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (u u' : α) : ℝ := ∑ c with χ c u ≠ χ c u', ω c

def theta_product_generator_1 (f : ℝ → ℝ → ℂ) (ξ : ℤ × ℤ) : ℂ := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
  f x y * Complex.exp (-(2 * Real.pi * Complex.I * (ξ.1 * x + ξ.2 * y)))

variable {K : Type} [Field K]

def valuation_pow_degree_le_of_total_degree_le (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) : ℤ := -WithZero.log (v x)

def submodule_le_of_prime_scale (v : Valuation K (WithZero (Multiplicative ℤ))) (t t' : K) : ℤ :=
  max 0 (max (valuation_pow_degree_le_of_total_degree_le v (t - 1)) (valuation_pow_degree_le_of_total_degree_le v (t' - 1)))

structure WeightedValuationFamily (K : Type) [Field K] : Type 1 where
  P : Type
  [fintype : Fintype P]
  val : P → Valuation K (WithZero (Multiplicative ℤ))
  w : P → ℝ
  w_nonneg : ∀ p, 0 ≤ w p
  disjoint_average_norm_dist_bounds : K →+* K
  Γ : Set K
  mul_inverse_eq_one_1 : ∀ u ∈ Γ, u * disjoint_average_norm_dist_bounds u = 1
  div_mem : ∀ u ∈ Γ, ∀ u' ∈ Γ, u / u' ∈ Γ

attribute [instance] WeightedValuationFamily.fintype

namespace WeightedValuationFamily
variable (X : WeightedValuationFamily K)

def size (u : K) : ℝ := ∑ p, (|valuation_pow_degree_le_of_total_degree_le (X.val p) u| : ℤ) * X.w p

def tuple_height {ι : Type} [Fintype ι] (z : ι → K) : ℝ := ∑ i, X.size (z i)

def eventually_transfer_to_alg_closed_fields {ι : Type} [Fintype ι] (o : K) (z : ι → K) : ℝ := ∑ i, X.size (z i / o)

open Classical in
def local_exponent_sum_sub_correction (S : Finset X.P) (σ u : K) (p : X.P) : ℤ :=
  submodule_le_of_prime_scale (X.val p) (u / σ) (u * X.disjoint_average_norm_dist_bounds σ) -
    if p ∉ S ∧ valuation_pow_degree_le_of_total_degree_le (X.val p) σ = 0 ∧ valuation_pow_degree_le_of_total_degree_le (X.val p) (X.disjoint_average_norm_dist_bounds σ) = 0 ∧
      (valuation_pow_degree_le_of_total_degree_le (X.val p) u ≠ 0 ∨ submodule_le_of_prime_scale (X.val p) (u / σ) (u * X.disjoint_average_norm_dist_bounds σ) ≠ 0) then 1 else 0

def operator_family_lipschitz_bound (S : Finset X.P) (σ u : K) : ℝ := ∑ p, X.local_exponent_sum_sub_correction S σ u p * X.w p

open Classical in
def finite_place_height_1 {ι : Type} (S : Finset X.P) (I : Finset ι) (z : ι → K) : ℝ :=
  ∑ p with p ∉ S ∧ ∀ i ∈ I, valuation_pow_degree_le_of_total_degree_le (X.val p) (z i) ≠ 0, X.w p

def indicator_transform_at_six (A : Finset K) (r : ℕ) (V : ℝ) : Finset K := {u ∈ A | V ≤ r * X.size u ∧ X.size u < 2 * V}

def subgroup_growth_condition (q B : ℕ) : Prop := (∀ U : Finset K, (∀ u ∈ U, u ∈ X.Γ ∧ X.size u ≤ q) → #U ≤ B) ∧
  ∀ (V : ℝ) (S : Finset X.P) (ι : Type) (τ : Finset ι) (z : ι → K) (U : Finset K), 1 ≤ V → ∑ p ∈ S, X.w p ≤ q * V →
    #τ ≤ q → (∀ i ∈ τ, z i ∈ X.Γ ∧ X.size (z i) ≤ 2 * V) → ∑ i ∈ τ, z i ≠ 0 →
    (∀ u ∈ U, u ∈ X.Γ ∧ X.size u ≤ 2 * V ∧ (u = ∑ i ∈ τ, z i ∨ V ≤ q * X.operator_family_lipschitz_bound S (∑ i ∈ τ, z i) u)) → #U ≤ B

structure SmoothHomogeneousPresentation (A : Finset K) (l q B : ℕ) (M M₀ : ℝ) : Prop where
  mem : ∀ u ∈ A, u ∈ X.Γ
  neg : ∀ u ∈ A, -u ∈ A
  two_le : 2 ≤ l
  bound : derivation_scalar_integrality (2 * l) A M
  lower : derivation_scalar_integrality (2 * l - 2) A M₀
  integral_coordinate_specialization : X.subgroup_growth_condition q B

end WeightedValuationFamily

def parameter_size_condition_1 (n ρ r t q : ℕ) : Prop := 0 < ρ ∧ 4 * ρ * n ^ 5 * 2 ^ n ≤ r ∧ 0 < t ∧ 2 * n * t ^ 2 ≤ q ∧ r ≤ q

def linear_add_sqrt_bound (n r t B : ℕ) (M M₀ : ℝ) : ℝ := 2 * n ^ 3 * r / t * M + n ^ 3 * 2 ^ n * √(B * M₀ * M)

def log_residue_norm [NumberField K] (p : HeightOneSpectrum (𝓞 K)) : ℝ := Real.log (Ideal.absNorm p.asIdeal)

def weighted_valuations_of_primes [NumberField K] (disjoint_average_norm_dist_bounds : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))) : WeightedValuationFamily K where
  P := Q
  val p := p.1.valuation K
  w p := log_residue_norm p.1
  w_nonneg _ := Real.log_natCast_nonneg _
  disjoint_average_norm_dist_bounds := disjoint_average_norm_dist_bounds
  Γ := {u | u * disjoint_average_norm_dist_bounds u = 1 ∧ (∀ v : InfinitePlace K, v u = 1) ∧ ∀ p ∉ Q, p.valuation K u = 1}
  mul_inverse_eq_one_1 _ h := h.1
  div_mem u h u' h' := ⟨by rw [map_div₀, div_mul_div_comm, h.1, h'.1, div_one],
    fun v => by rw [map_div₀, h.2.1, h'.2.1, div_one], fun p hp => by rw [map_div₀, h.2.2 p hp, h'.2.2 p hp, div_one]⟩

open Classical in
def height_approximation_condition_1 [NumberField K] {k : ℕ} (s a : K) (t : Fin k → K) (E : ℝ) : Prop :=
  ∀ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p ∉ Q, p.valuation K s = 1 ∧ ∀ j, p.valuation K (t j) = 1) →
    ∑ p ∈ Q, ((∑ j, submodule_le_of_prime_scale (p.valuation K) (t j) (a * t j)) - if p.valuation K s ≠ 1 ∨ ∃ j,
      p.valuation K (t j) ≠ 1 ∨ submodule_le_of_prime_scale (p.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) * log_residue_norm p ≤ E

def number_field_tuple_height [NumberField K] {k : ℕ} (s a : K) (t : Fin k → K) : ℝ := Height.logHeight₁ s + Height.logHeight₁ a +
  ∑ j, (Height.logHeight₁ (t j) + Height.logHeight₁ (t j - 1) + Height.logHeight₁ (a * t j - 1))

end Corollaries_1.ArithmeticBasis_1

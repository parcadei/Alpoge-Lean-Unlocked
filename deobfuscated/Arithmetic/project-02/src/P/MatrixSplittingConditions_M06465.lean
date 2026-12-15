module
public import P.ExistsChartForParameterFiber_M91011
public import P.FinitePlaceOrder_M73732

@[expose] public section

noncomputable section

namespace w_arith.quadratic_field_conjugate_height_bound

open NumberField Height IsDedekindDomain Real Module Polynomial w_arith.IntegralWeierstrassModels_2

def Hyperbolic_1 (N r : ℕ) : Prop := 2 ≤ N ∧ r + 1 < N / Nat.gcd N r * (r - 1)

def dedekind_parameter_condition_1 (N s : ℕ) : Prop := if N ∣ s then Hyperbolic_1 N (s - 1) else Hyperbolic_1 N s

def curve_points {F : Type} [Field F] (N : ℕ) (f : F[X]) : Set (F × F) := {p | p.2 ^ N = f.eval p.1}

def dedekind_extension_condition_16 : Prop :=
  ∀ N s d : ℕ, dedekind_parameter_condition_1 N s → ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = s → (curve_points N f).encard ≤ B

section Roots

variable {L : Type} [Field L] {k : ℕ}

def integral_family_over_fraction_field (ρ : Fin (k + 1) → L) : Fin (k + 2) → L := Fin.cons 0 ρ

def field_tuple_condition (ρ : Fin (k + 1) → L) : Prop := ρ 0 = 1 ∧ Function.Injective (integral_family_over_fraction_field ρ)

def specialized_monomial_linear_map (ρ : Fin (k + 1) → L) (x : L) : L := ∏ a, (x - integral_family_over_fraction_field ρ a)

def tuple_eval_1 (ρ : Fin (k + 1) → L) (x : L) : L :=
  (∏ a, (x - integral_family_over_fraction_field ρ a)⁻¹) *
    ∏ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
      ((x - integral_family_over_fraction_field ρ p.1)⁻¹ - (x - integral_family_over_fraction_field ρ p.2)⁻¹)

variable [NumberField L]

def tuple_local_size (ρ : Fin (k + 1) → L) (x : L) : ℝ := logHeight fun a => (x - integral_family_over_fraction_field ρ a)⁻¹

def projective_tuple_height (ρ : Fin (k + 1) → L) : ℝ := ∑ j, logHeight₁ (ρ j)

def coordinate_prime_support (ρ : Fin (k + 1) → L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ a b, a ≠ b ∧ finite_place_order v (integral_family_over_fraction_field ρ a - integral_family_over_fraction_field ρ b) ≠ 0}

def exceptional_prime_set_1 (ρ : Fin (k + 1) → L) (x : L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ a, finite_place_order v (x - integral_family_over_fraction_field ρ a) ≠ 0}

def prime_power_weight_bound (S : Set (HeightOneSpectrum (𝓞 L))) : ℝ := ∑ᶠ v ∈ S, log_residue_norm v

end Roots

def bounded_arithmetic_data (N k e B : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, field_tuple_condition ρ →
    ∀ (c : L) (X : Finset L), (∀ x ∈ X, specialized_monomial_linear_map ρ x ≠ 0 ∧ ∃ y : L, y ≠ 0 ∧ y ^ N = c * specialized_monomial_linear_map ρ x) →
      X.card ≤ B

def MatrixSplittingConditions (N k e : ℕ) : Prop := ∃ B : ℕ, bounded_arithmetic_data N k e B

def arithmetic_growth_condition (N k e : ℕ) (κ : ℝ) : Prop :=
  ∃ B : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, field_tuple_condition ρ →
    ∀ (x₀ : L) (Y : Finset L), specialized_monomial_linear_map ρ x₀ ≠ 0 →
      (∀ x ∈ Y, specialized_monomial_linear_map ρ x ≠ 0 ∧ (∃ z : L, z ^ N * specialized_monomial_linear_map ρ x₀ = specialized_monomial_linear_map ρ x) ∧
        logHeight₁ x₀ ≤ logHeight₁ x ∧ log |(discr L : ℝ)| ≤ κ * (logHeight₁ x + projective_tuple_height ρ + e)) →
      Y.card ≤ B

end w_arith.quadratic_field_conjugate_height_bound

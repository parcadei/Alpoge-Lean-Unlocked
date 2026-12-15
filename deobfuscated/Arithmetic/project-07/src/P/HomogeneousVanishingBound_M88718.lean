module
public import Mathlib

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
open MvPolynomial
open scoped Polynomial

abbrev BinaryPolynomial_1 : Type := MvPolynomial (Fin 2) ℚ

def ev (f : BinaryPolynomial_1) (z : ℚ × ℚ) : ℚ := eval ![z.1, z.2] f

def val (f : BinaryPolynomial_1) (z : ℤ × ℤ) : ℚ := ev f ((z.1 : ℚ), (z.2 : ℚ))

def NotOntoNat_1 : Prop := ∀ f : BinaryPolynomial_1, Set.range (val f) ≠ Set.range (Nat.cast : ℕ → ℚ)

def LandauFew_1 (f : BinaryPolynomial_1) : Prop := ∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℚ,
  (∀ r ∈ T, r ∈ Set.range (val f) ∧ |(r : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * N / Real.sqrt (Real.log N)

def FewIfBelow_1 : Prop := ∀ f : BinaryPolynomial_1, BddBelow (Set.range (val f)) → LandauFew_1 f

def PairingUnique_1 : Prop := ∀ (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ),
  (∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) →
    2 * f = (X 0 + X 1) ^ 2 + 3 * X 0 + X 1 ∨ 2 * f = (X 0 + X 1) ^ 2 + X 0 + 3 * X 1

def NoIntPairing_1 : Prop := ∀ f : BinaryPolynomial_1, ¬ Set.BijOn (val f) Set.univ (Set.range (Int.cast : ℤ → ℚ))

def hom_100 (z : ℤ × ℤ) : ℝ := 1 + |(z.1 : ℝ)| + |(z.2 : ℝ)|

def elimination_value : Prop := ∀ (g₁ g₂ : BinaryPolynomial_1) (ε : ℝ), 0 < ε → ∃ (H : BinaryPolynomial_1) (C : ℝ), H ≠ 0 ∧ ∀ z, val H z ≠ 0 →
  |(val (pderiv 0 g₁ * pderiv 1 g₂ - pderiv 1 g₁ * pderiv 0 g₂) z : ℝ)| ≤ C * hom_100 z ^ ε * |(val (g₁ * g₂) z : ℝ)|

def exists_uniform_sharp_mordell_bound : Prop := ∀ (H : BinaryPolynomial_1) (ε : ℝ), H ≠ 0 → 0 < ε → ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → ∀ T : Finset (ℤ × ℤ),
  (∀ z ∈ T, hom_100 z ≤ Y ∧ val H z = 0 ∧ ¬ ∃ p q : ℚ[X], (0 < p.natDegree ∨ 0 < q.natDegree) ∧
    p.eval 0 = z.1 ∧ q.eval 0 = z.2 ∧ aeval ![p, q] H = 0) → (T.card : ℝ) ≤ C * Y ^ ε

def binary_value_condition_1 (f : BinaryPolynomial_1) (S : Set (ℚ × ℚ)) : Prop := ∃ (H : BinaryPolynomial_1) (δ C : ℝ), H ≠ 0 ∧ 0 < δ ∧ ∀ N : ℝ, 1 ≤ N →
  ∀ T : Finset (ℤ × ℤ), (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N) →
    (T.card : ℝ) ≤ C * N ^ (1 - δ)

def rooted_direction_relation (f : BinaryPolynomial_1) (S : Set (ℚ × ℚ)) : Prop := ∃ (M : ℤ) (b : ℚ), 0 < M ∧ ∀ z : ℤ × ℤ,
  ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → M ∣ z.1 → M ∣ z.2 → b ≤ val f z

def energy_gap_le_perturbed_norm_sq (σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1) (z : ℚ × ℚ) : ℚ × ℚ := (ev (σ (X 0)) z, ev (σ (X 1)) z)

def binary_value_condition_2 (f : BinaryPolynomial_1) (S : Set (ℚ × ℚ)) : Prop := ∃ (σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1) (c₀ : ℚ), energy_gap_le_perturbed_norm_sq σ 0 = 0 ∧
  (σ f).degreeOf 0 ≤ 1 ∧ ∀ c, c₀ < c → ∃ t₀ : ℚ, ∀ t, t₀ < t → energy_gap_le_perturbed_norm_sq σ (t, c) ∈ S

def complex_realization_condition (f : BinaryPolynomial_1) : Prop := (∃ (P : ℚ[X]) (Q : BinaryPolynomial_1), 2 ≤ P.natDegree ∧ f = Polynomial.aeval Q P) ∨
  ∃ (u v : BinaryPolynomial_1) (Δ : ℤ) (c e : ℚ), ¬ IsSquare Δ ∧ f = C c * (u ^ 2 - C (Δ : ℚ) * v ^ 2) + C e

def binary_polynomial_condition (f : BinaryPolynomial_1) : Prop := ∃ (σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1) (c b : ℚ) (g : ℚ[X]), energy_gap_le_perturbed_norm_sq σ 0 = 0 ∧
  σ f = C c * X 1 ^ 2 + C b * X 1 + Polynomial.aeval (X 0) g

def dyadic_derivation_condition (f : BinaryPolynomial_1) (S : Set (ℚ × ℚ)) : Prop := binary_value_condition_2 f S ∨ complex_realization_condition f ∨ (binary_polynomial_condition f ∧ ¬ rooted_direction_relation f S)

def GradedOperatorExpansion (lam : ℚ) (κ c : ℝ) : Set (ℚ × ℚ) :=
  {z | 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ)}

def rational_approximation_region (lam : ℚ) (a κ c : ℝ) : Set (ℚ × ℚ) :=
  {z | |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (lam : ℝ)| ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ)}

def uniform_number_field_property_2 (R : ℝ → ℝ → Set (ℚ × ℚ)) (P : Set (ℚ × ℚ) → Prop) : Prop := ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ P (R κ c)

def AdmissibleScale (S : Set (ℚ × ℚ)) : Prop := ∀ A : ℚ, ∃ c : ℚ, ∀ z : ℚ × ℚ, |z.1| ≤ A * z.2 → c < z.2 → z ∈ S

def wt (lam : ℚ) (m : Fin 2 →₀ ℕ) : ℚ := m 0 * lam + m 1

def NonvanishingThetaIndex (f : BinaryPolynomial_1) (lam μ : ℚ) : Prop := (∀ m ∈ f.support, wt lam m ≤ μ) ∧ ∃ m ∈ f.support, wt lam m = μ

def divided_difference_bound (f : BinaryPolynomial_1) (lam μ : ℚ) : ℚ[X] :=
  ∑ m ∈ f.support.filter (fun m => wt lam m = μ), Polynomial.monomial (m 0) (f.coeff m)

def encard_ge_of_short_vector (f : BinaryPolynomial_1) (lam μ : ℚ) (a : ℝ) : ℕ := ((divided_difference_bound f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a

def binary_polynomial_rational_region (f : BinaryPolynomial_1) (lam μ : ℚ) (κ c : ℝ) : Set (ℚ × ℚ) := {z | ∃ a : ℝ, 0 < a ∧ 0 < encard_ge_of_short_vector f lam μ a ∧ z ∈ rational_approximation_region lam a κ c}

def binary_polynomial_value_condition_1 (f : BinaryPolynomial_1) (S : Set (ℚ × ℚ)) : Prop := ∃ c : ℚ, 0 < c ∧ ∀ z ∈ S, ∀ m ∈ f.support,
  c * (|z.1| ^ m 0 * |z.2| ^ m 1) ≤ |ev f z|

def admissible_support_index : Set (ℚ × ℚ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2}

def ProjectiveKobayashiChain : Prop := ∀ (f : BinaryPolynomial_1) (ε : ℝ), 0 < ε → ∃ (H : BinaryPolynomial_1) (C : ℝ), H ≠ 0 ∧ 1 ≤ C ∧ ∀ z, val H z ≠ 0 → ∀ i j : ℕ,
  |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
    (C * hom_100 z ^ ε) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|

def kobayashi_chain_of_valuation_growth : Prop := elimination_value → ProjectiveKobayashiChain

def homogeneous_polynomial_values_condition : Prop := ∀ f : BinaryPolynomial_1, (∀ S S', S ⊆ S' → binary_value_condition_1 f S' → binary_value_condition_1 f S) ∧
  (∀ S S', binary_value_condition_1 f S → binary_value_condition_1 f S' → binary_value_condition_1 f (S ∪ S')) ∧
  ∀ A : ℚ, binary_value_condition_1 f {z | |z.1| ≤ A} ∧ binary_value_condition_1 f {z | |z.2| ≤ A}

def has_dyadic_right_inverse_and_entries : Prop := ∀ (f H : BinaryPolynomial_1) (S : Set (ℚ × ℚ)) (δ C A : ℝ), H ≠ 0 → 0 < δ → (∀ z ∈ S, 1 ≤ z.2) →
  (∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 → (z.2 : ℝ) ≤ C * (1 + |(val f z : ℝ)|) ^ A) →
  (∀ N B : ℝ, 1 ≤ N → 1 ≤ B → ∀ T : Finset (ℤ × ℤ), (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧
    |(val f z : ℝ)| ≤ N ∧ B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B) → (T.card : ℝ) ≤ C * N ^ (1 - δ)) → binary_value_condition_1 f S

def integer_sublevel_card_of_derivative_bound : Prop := ∀ k : ℕ, 0 < k → ∃ C : ℝ, ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
  (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
  (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * (1 + (N / L) ^ (1 / k : ℝ))

def weighted_leading_part_asymptotic : Prop := ∀ (g : BinaryPolynomial_1) (lam ν : ℚ) (A η : ℝ), (∀ m ∈ g.support, wt lam m ≤ ν) → 0 < η →
  ∃ c : ℝ, 1 ≤ c ∧ ∀ u v : ℝ, |u| ≤ A * v ^ (lam : ℝ) → c < v →
    |aeval ![u, v] g - v ^ (ν : ℝ) * Polynomial.aeval (u / v ^ (lam : ℝ)) (divided_difference_bound g lam ν)| ≤ η * v ^ (ν : ℝ)

def polynomial_values_support_condition : Prop := ∀ (f : BinaryPolynomial_1) (lam μ : ℚ) (a : ℝ), NonvanishingThetaIndex f lam μ → 0 < lam → 0 < a →
  ∃ κ c e : ℝ, 0 < κ ∧ κ < a / 2 ∧ 1 ≤ c ∧ 0 < e ∧ ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
    e * v ^ ((μ : ℝ) - encard_ge_of_short_vector f lam μ a * lam) ≤ |aeval ![u, v] ((pderiv 0)^[encard_ge_of_short_vector f lam μ a] f)| ∧
    e * v ^ ((μ : ℝ) - encard_ge_of_short_vector f lam μ a) ≤ |aeval ![u, v] ((pderiv 1)^[encard_ge_of_short_vector f lam μ a] f)|

def binary_value_growth_condition : Prop := weighted_leading_part_asymptotic → polynomial_values_support_condition

def polynomial_value_finiteness : Prop := ∀ (f : BinaryPolynomial_1) (lam μ : ℚ) (κ A : ℝ), NonvanishingThetaIndex f lam μ → 0 < lam → 0 < κ → ∃ c : ℝ, 0 < c ∧
  binary_polynomial_value_condition_1 f (GradedOperatorExpansion lam A c \ (GradedOperatorExpansion lam κ c ∪ binary_polynomial_rational_region f lam μ κ c))

def binary_value_cover_condition : Prop := weighted_leading_part_asymptotic → polynomial_value_finiteness

def binary_value_density_condition : Prop := ∀ (f : BinaryPolynomial_1) (lam μ : ℚ), NonvanishingThetaIndex f lam μ → 0 < lam →
  (∃ A : ℚ, uniform_number_field_property_2 (GradedOperatorExpansion lam) fun S => binary_polynomial_value_condition_1 f (S ∩ {z | A < z.1})) ∨
  ∃ h_loc_24045 μ' : ℚ, 0 < h_loc_24045 ∧ h_loc_24045 < lam ∧ NonvanishingThetaIndex f h_loc_24045 μ' ∧
    (divided_difference_bound f h_loc_24045 μ').natDegree = (divided_difference_bound f lam μ).natTrailingDegree ∧
    (divided_difference_bound f h_loc_24045 μ').natTrailingDegree < (divided_difference_bound f lam μ).natTrailingDegree ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ κ' : ℝ, 0 < κ' → ∃ c : ℝ, 0 < c ∧
      binary_polynomial_value_condition_1 f (GradedOperatorExpansion lam κ c \ (GradedOperatorExpansion h_loc_24045 κ' c ∪ binary_polynomial_rational_region f h_loc_24045 μ' κ' c))

def binary_value_support_condition : Prop := polynomial_value_finiteness → binary_value_density_condition

def binary_polynomial_values : Prop := ∀ (f : BinaryPolynomial_1) (S : Set (ℚ × ℚ)), binary_polynomial_value_condition_1 f S → (∀ z ∈ S, 0 < z.1 ∧ 0 < z.2) →
  3 ≤ f.totalDegree → 2 ≤ f.degreeOf 1 → (2 ≤ f.degreeOf 0 ∨ ∃ A : ℚ, ∀ z ∈ S, z.1 ≤ A * z.2) → binary_value_condition_1 f S

def polynomial_values_bound : Prop := ∀ (f : BinaryPolynomial_1) (S : Set (ℚ × ℚ)), f.totalDegree ≤ 2 → AdmissibleScale S →
  binary_value_condition_2 f S ∨ complex_realization_condition f ∨ f.degreeOf 0 ≤ 1

def polynomial_value_condition_6 : Prop := ∀ (f : BinaryPolynomial_1) (lam μ : ℚ) (a κ c : ℝ), NonvanishingThetaIndex f lam μ → 0 < lam → 0 < a → 0 < κ → 0 < c →
  rooted_direction_relation f (rational_approximation_region lam a κ c) → Even (encard_ge_of_short_vector f lam μ a)

def polynomial_value_property : Prop := weighted_leading_part_asymptotic → polynomial_value_condition_6

def uniform_polynomial_value_condition : Prop := ∀ (θ : ℝ) (e : ℕ), Irrational θ → (minpoly ℚ θ).natDegree = e + 1 → ∃ C : ℝ, ∀ (s t w l : ℝ)
  (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l → (∀ z ∈ T, |(z.1 : ℝ) - θ * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
    (T.card : ℝ) ≤ C * (1 + l * (w + w ^ (1 / e : ℝ)))

def DifferentialCoordinateSystem : Prop := ∀ (f : BinaryPolynomial_1) (lam μ : ℚ) (a : ℝ), NonvanishingThetaIndex f lam μ → 0 < lam → lam ≤ 1 → 0 < a →
  1 ≤ encard_ge_of_short_vector f lam μ a → lam + encard_ge_of_short_vector f lam μ a * (1 + lam) < μ → uniform_number_field_property_2 (rational_approximation_region lam a) (binary_value_condition_1 f)

def submodule_condition : Prop := ProjectiveKobayashiChain → has_dyadic_right_inverse_and_entries → integer_sublevel_card_of_derivative_bound → polynomial_values_support_condition → DifferentialCoordinateSystem

def polynomial_value_growth_1 : Prop := ∀ (f : BinaryPolynomial_1) (lam μ : ℚ) (a : ℝ), NonvanishingThetaIndex f lam μ → 0 < lam → lam ≤ 1 → 0 < a →
  1 ≤ encard_ge_of_short_vector f lam μ a → ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r) →
  lam + encard_ge_of_short_vector f lam μ a * (1 + lam) < μ ∨ (lam = 2 / 3 ∧ μ = 4 ∧ encard_ge_of_short_vector f lam μ a = 2) ∨
    (lam = 1 ∧ μ = 2 * encard_ge_of_short_vector f lam μ a + 1 ∧ ((minpoly ℚ a).natDegree = 2 ∨ (minpoly ℚ a).natDegree = 3)) ∨
    (lam = 1 ∧ μ = 2 * encard_ge_of_short_vector f lam μ a ∧ 2 ≤ encard_ge_of_short_vector f lam μ a ∧ (minpoly ℚ a).natDegree = 2) ∨
    (μ = 2 ∧ encard_ge_of_short_vector f lam μ a = 1 ∧ (divided_difference_bound f lam μ).natTrailingDegree = 0)

def polynomial_value_density : Prop := ∀ (f : BinaryPolynomial_1) (a : ℝ), NonvanishingThetaIndex f (2 / 3) 4 → 0 < a → encard_ge_of_short_vector f (2 / 3) 4 a = 2 →
  uniform_number_field_property_2 (rational_approximation_region (2 / 3) a) (binary_value_condition_1 f)

def polynomial_value_count_bound : Prop := ∀ (f : BinaryPolynomial_1) (a : ℝ), NonvanishingThetaIndex f (2 / 3) 4 → 0 < a → encard_ge_of_short_vector f (2 / 3) 4 a = 2 →
  ∃ (c r : ℚ) (g : BinaryPolynomial_1), c ≠ 0 ∧ 0 < r ∧ (∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) ∧
    pderiv 1 f = C c * (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g)

def polynomial_values_hypothesis : Prop := ∀ (g : BinaryPolynomial_1) (r : ℚ) (e : ℝ), 0 < r → 0 < e → (∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) →
  ∃ c Y₀ : ℝ, 0 < c ∧ ∀ Y : ℝ, Y₀ ≤ Y → ∀ z : Fin 3 → ℤ × ℤ, (Function.Injective fun i => (z i).1) →
    (∀ i j, ((z i).1 : ℝ) - (z j).1 ≤ c * Y ^ (1 / 6 : ℝ)) →
    (∀ i, e * Y ≤ (z i).1 ∧ e * (z i).1 ≤ Y ∧ e * Y ^ (3 / 2 : ℝ) ≤ (z i).2 ∧ e * (z i).2 ≤ Y ^ (3 / 2 : ℝ)) →
    ∃ i, Y ^ (9 / 4 : ℝ) < |(val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) (z i) : ℝ)|

def polynomial_value_range_bound : Prop := ProjectiveKobayashiChain → has_dyadic_right_inverse_and_entries → integer_sublevel_card_of_derivative_bound → polynomial_values_support_condition → polynomial_value_count_bound → polynomial_values_hypothesis → polynomial_value_density

def polynomial_values_density_condition : Prop := ∀ (f : BinaryPolynomial_1) (k : ℕ) (a : ℝ), NonvanishingThetaIndex f 1 (2 * k + 1) → 0 < a → Irrational a →
  ((minpoly ℚ a).natDegree = 2 ∨ (minpoly ℚ a).natDegree = 3) → 1 ≤ k → encard_ge_of_short_vector f 1 (2 * k + 1) a = k →
  uniform_number_field_property_2 (rational_approximation_region 1 a) (binary_value_condition_1 f)

def binary_value_global_condition : Prop := ProjectiveKobayashiChain → has_dyadic_right_inverse_and_entries → polynomial_values_support_condition → uniform_polynomial_value_condition → polynomial_values_density_condition

def admissible_field_set (f : BinaryPolynomial_1) (k : ℕ) (a b : ℝ) : Prop := ∃ (F : MvPolynomial (Fin 2) ℝ) (a' b' : ℝ), a' ≠ a ∧
  map (algebraMap ℚ ℝ) f = aeval ![X 0 - C a * X 1 - C b, X 0 - C a' * X 1 - C b'] F ∧
  (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) ∧
  (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) ∧ ∃ m ∈ F.support, m 0 < m 1

def polynomial_value_cover : Prop := ∀ (f : BinaryPolynomial_1) (k : ℕ) (a : ℝ), NonvanishingThetaIndex f 1 (2 * k) → (minpoly ℚ a).natDegree = 2 → 2 ≤ k →
  encard_ge_of_short_vector f 1 (2 * k) a = k → complex_realization_condition f ∨ ∃ b, admissible_field_set f k a b

def polynomial_value_count_condition : Prop := ∀ (f : BinaryPolynomial_1) (k : ℕ) (a b ε : ℝ), 2 ≤ k → 0 < ε → admissible_field_set f k a b → ∃ (H : BinaryPolynomial_1) (C : ℝ), H ≠ 0 ∧
  uniform_number_field_property_2 (rational_approximation_region 1 a) fun S => ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 →
    (z.2 : ℝ) ≤ C * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) ∧
    |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ C * (1 + |(val f z : ℝ)|) ^ (1 + ε)

def polynomial_value_control : Prop := ProjectiveKobayashiChain → polynomial_value_count_condition

def polynomial_values_growth_condition : Prop := ∀ (f : BinaryPolynomial_1) (k : ℕ) (a b : ℝ), Irrational a → (minpoly ℚ a).natDegree = 2 → 2 ≤ k →
  admissible_field_set f k a b → uniform_number_field_property_2 (rational_approximation_region 1 a) (binary_value_condition_1 f)

def coordinate_gap_bound_of_derivative_bound : Prop := ∀ (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) (e : ℝ), 2 ≤ k → 0 < e →
  (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) →
  (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) → ∃ C : ℝ, 1 ≤ C ∧ ∀ (B σ G : ℝ) (s t : Fin 2 → ℝ), C ≤ B → C ≤ σ * B → σ ≤ B →
    G ≤ σ ^ 2 * B ^ k → 0 < s 0 * s 1 → 0 < t 0 * t 1 → (∀ i, σ ≤ |s i| ∧ |s i| ≤ 2 * σ ∧ e * B ≤ |t i| ∧
      e * |t i| ≤ B ∧ |eval ![s i, t i] ((pderiv 0)^[k - 2] F)| ≤ G) →
    |s 0 - s 1| ≤ C * (G / (σ * B ^ k) + |t 0 - t 1| * σ / B)

def binary_value_density_condition_1 : Prop := ProjectiveKobayashiChain → has_dyadic_right_inverse_and_entries → uniform_polynomial_value_condition → polynomial_value_count_condition → coordinate_gap_bound_of_derivative_bound → polynomial_values_growth_condition

def polynomial_values_pairing_condition : Prop := ∀ (f : BinaryPolynomial_1) (lam : ℚ), NonvanishingThetaIndex f lam 2 → 0 < lam → (divided_difference_bound f lam 2).natTrailingDegree = 0 →
  binary_polynomial_condition f

def polynomial_value_uniformity : Prop := ∀ (f : BinaryPolynomial_1) (lam μ : ℚ) (a : ℝ), NonvanishingThetaIndex f lam μ → 0 < lam → 0 < a →
  NonvanishingThetaIndex (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) ∧
  encard_ge_of_short_vector (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) (a ^ (-(1 / lam : ℝ))) = encard_ge_of_short_vector f lam μ a

def reciprocal_exponent_swap_condition : Prop := ∀ (lam : ℚ) (a κ c : ℝ), 0 < lam → 0 < a → 0 < κ →
  uniform_number_field_property_2 (rational_approximation_region lam a) (· ⊆ Prod.swap ⁻¹' rational_approximation_region (1 / lam) (a ^ (-(1 / lam : ℝ))) κ c)

def matrix_family_continuity_condition : Prop := ∀ (σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1) (f : BinaryPolynomial_1) (S : Set (ℚ × ℚ)), energy_gap_le_perturbed_norm_sq σ 0 = 0 →
  (∀ z, ev (σ f) z = ev f (energy_gap_le_perturbed_norm_sq σ z)) ∧ Function.Bijective (energy_gap_le_perturbed_norm_sq σ) ∧
  (∀ M : ℤ, 0 < M → ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 → ∃ w : ℤ × ℤ, M ∣ w.1 ∧ M ∣ w.2 ∧
    energy_gap_le_perturbed_norm_sq σ ((z.1 : ℚ), (z.2 : ℚ)) = ((w.1 : ℚ), (w.2 : ℚ))) ∧
  (complex_realization_condition (σ f) → complex_realization_condition f) ∧ (binary_polynomial_condition (σ f) → binary_polynomial_condition f) ∧ (dyadic_derivation_condition (σ f) (energy_gap_le_perturbed_norm_sq σ ⁻¹' S) → dyadic_derivation_condition f S) ∧
  ((∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, energy_gap_le_perturbed_norm_sq σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))) →
    binary_value_condition_1 (σ f) S → binary_value_condition_1 f (energy_gap_le_perturbed_norm_sq σ '' S))

def polynomial_value_upper_bound : Prop := ∀ (f : BinaryPolynomial_1) (lam μ : ℚ) (a : ℝ), NonvanishingThetaIndex f lam μ → 0 < lam → 0 < a → 1 ≤ encard_ge_of_short_vector f lam μ a →
  ¬ (lam.den = 1 ∧ ∃ r : ℚ, a = r) → ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r) →
  uniform_number_field_property_2 (rational_approximation_region lam a) (binary_value_condition_1 f) ∨ complex_realization_condition f ∨ (binary_polynomial_condition f ∧ encard_ge_of_short_vector f lam μ a = 1)

def polynomial_value_lower_bound : Prop := homogeneous_polynomial_values_condition → matrix_family_continuity_condition → polynomial_value_uniformity → reciprocal_exponent_swap_condition → polynomial_value_growth_1 → DifferentialCoordinateSystem → polynomial_value_density → polynomial_values_density_condition →
  polynomial_value_cover → polynomial_values_growth_condition → polynomial_values_pairing_condition → polynomial_value_upper_bound

def polynomial_value_uniformity_2 : Prop := ∀ (f : BinaryPolynomial_1) (n : ℕ) (μ a s : ℚ), NonvanishingThetaIndex f n μ → 1 ≤ n → s ≠ 0 → ∃ σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1,
  (∀ z, energy_gap_le_perturbed_norm_sq σ z = (s * z.1 + a * z.2 ^ n, z.2)) ∧ NonvanishingThetaIndex (σ f) n μ ∧
  (divided_difference_bound (σ f) n μ).natTrailingDegree = encard_ge_of_short_vector f n μ a ∧ (σ f).degreeOf 0 = f.degreeOf 0 ∧
  (n = 1 → (σ f).totalDegree = f.totalDegree)

def polynomial_values_conjecture : Prop := ∀ (f : BinaryPolynomial_1) (q : ℕ) (μ : ℚ) (a : ℝ), NonvanishingThetaIndex f (1 / q) μ → 1 ≤ q → 0 < a →
  q * encard_ge_of_short_vector f (1 / q) μ a ≤ (divided_difference_bound f (1 / q) μ).natDegree

def binary_polynomial_condition_at (f : BinaryPolynomial_1) (lam : ℚ) : Prop := ∀ S : Set (ℚ × ℚ), uniform_number_field_property_2 (GradedOperatorExpansion lam) (· ⊆ S) →
  ((3 ≤ f.totalDegree ∧ lam ≤ 1) ∨ AdmissibleScale S) → uniform_number_field_property_2 (GradedOperatorExpansion lam) (binary_value_condition_1 f) ∨ dyadic_derivation_condition f S ∨
    (¬ (3 ≤ f.totalDegree ∧ lam ≤ 1) ∧ f.degreeOf 0 ≤ 1)

def polynomial_values_finiteness : Prop := ∀ (f : BinaryPolynomial_1) (n : ℕ) (μ a : ℚ) (S : Set (ℚ × ℚ)), NonvanishingThetaIndex f n μ → 1 ≤ n → uniform_number_field_property_2 (rational_approximation_region n a) (· ⊆ S) →
  3 ≤ f.totalDegree → (n = 1 ∨ 2 ≤ f.degreeOf 0) →
  (∀ g : BinaryPolynomial_1, NonvanishingThetaIndex g n μ → (divided_difference_bound g n μ).natTrailingDegree = encard_ge_of_short_vector f n μ a → binary_polynomial_condition_at g n) →
  uniform_number_field_property_2 (rational_approximation_region n a) (binary_value_condition_1 f) ∨ dyadic_derivation_condition f S

def polynomial_value_growth_bound : Prop := homogeneous_polynomial_values_condition → matrix_family_continuity_condition → polynomial_value_uniformity_2 → polynomial_values_finiteness

def polynomial_branch_alternative : Prop := ∀ (f : BinaryPolynomial_1) (lam μ : ℚ) (a : ℝ) (S : Set (ℚ × ℚ)), NonvanishingThetaIndex f lam μ → 0 < lam → 0 < a →
  1 ≤ encard_ge_of_short_vector f lam μ a → uniform_number_field_property_2 (rational_approximation_region lam a) (· ⊆ S) → 3 ≤ f.totalDegree → 2 ≤ f.degreeOf 1 → (lam ≤ 1 ∨ 2 ≤ f.degreeOf 0) →
  (∀ (g : BinaryPolynomial_1) (n : ℕ) (ν : ℚ), NonvanishingThetaIndex g n ν → 1 ≤ n → (divided_difference_bound g n ν).natTrailingDegree = encard_ge_of_short_vector f lam μ a →
    ((n : ℚ) = lam ∨ encard_ge_of_short_vector f lam μ a < (divided_difference_bound f lam μ).natDegree) → binary_polynomial_condition_at g n) →
  uniform_number_field_property_2 (rational_approximation_region lam a) (binary_value_condition_1 f) ∨ dyadic_derivation_condition f S

def polynomial_value_hypothesis : Prop := homogeneous_polynomial_values_condition → matrix_family_continuity_condition → polynomial_value_condition_6 → polynomial_value_upper_bound → polynomial_values_finiteness → polynomial_value_uniformity → reciprocal_exponent_swap_condition → polynomial_values_conjecture →
  polynomial_branch_alternative

def RationalShadowApproximation : Prop := ∀ (f : BinaryPolynomial_1) (lam : ℚ), f ≠ 0 → 0 < lam → binary_polynomial_condition_at f lam

def binary_value_region_condition : Prop := homogeneous_polynomial_values_condition → binary_value_density_condition → binary_polynomial_values → polynomial_values_bound → polynomial_branch_alternative → RationalShadowApproximation

def Quantitative_1 : Prop := ∀ f : BinaryPolynomial_1, 3 ≤ f.totalDegree → binary_value_condition_1 f admissible_support_index ∨ dyadic_derivation_condition f admissible_support_index

def quantitative_condition_of_siegel_family : Prop := homogeneous_polynomial_values_condition → polynomial_value_finiteness → binary_polynomial_values → matrix_family_continuity_condition → polynomial_branch_alternative → RationalShadowApproximation → Quantitative_1

def tensor_valuation_set : Prop := ∀ f : BinaryPolynomial_1, binary_value_condition_1 f Set.univ ∨ dyadic_derivation_condition f Set.univ

def polynomial_pair_relation_1 : Prop := homogeneous_polynomial_values_condition → matrix_family_continuity_condition → polynomial_values_bound → Quantitative_1 → tensor_valuation_set

def has_bounded_algebraic_relation : Prop := ∀ (G : BinaryPolynomial_1) (p q : ℚ[X]), Irreducible G → (0 < p.natDegree ∨ 0 < q.natDegree) →
  aeval ![p, q] G = 0 → ∃ (p₀ q₀ : ℚ[X]) (E : Finset (ℤ × ℤ)), ∀ z : ℤ × ℤ, val G z = 0 → z ∉ E →
    ∃ t : ℤ, (p₀.eval (t : ℚ), q₀.eval (t : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def polynomial_value_estimate : Prop := ∀ f G : BinaryPolynomial_1, Irreducible G → ∃ (E : Finset ℚ) (C : ℝ) (A : ℕ), ∀ z : ℤ × ℤ, val G z = 0 →
  val f z ∉ E → hom_100 z ≤ C * (1 + |(val f z : ℝ)|) ^ A

def curve_value_count_off_sections : Prop := ∀ f H : BinaryPolynomial_1, H ≠ 0 → ∃ (L : Finset (ℚ[X] × ℚ[X])) (C : ℝ),
  (∀ l ∈ L, aeval ![l.1, l.2] f = Polynomial.X) ∧ ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
    (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ, val H z = 0 ∧ val f z = r ∧
      ∀ l ∈ L, (l.1.eval r, l.2.eval r) ≠ ((z.1 : ℚ), (z.2 : ℚ))) → (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ)

def binary_value_reduction_condition : Prop := exists_uniform_sharp_mordell_bound → integer_sublevel_card_of_derivative_bound → has_bounded_algebraic_relation → polynomial_value_estimate → curve_value_count_off_sections

def polynomial_values_condition : Prop := ∀ (f : BinaryPolynomial_1) (S : Set (ℚ × ℚ)), binary_value_condition_2 f S →
  ¬ Set.InjOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S}

def polynomial_value_distribution : Prop := ∀ (f : BinaryPolynomial_1) (S : Set (ℚ × ℚ)), binary_value_condition_2 f S → BddBelow (Set.range (val f)) → complex_realization_condition f

def polynomial_value_height_condition : Prop := ∀ f : BinaryPolynomial_1, binary_polynomial_condition f → ¬ Function.Injective (val f)

def polynomial_value_comparison : Prop := matrix_family_continuity_condition → polynomial_values_condition ∧ polynomial_value_distribution ∧ polynomial_value_height_condition

def character_modulus_condition {q : ℕ} (χ : DirichletCharacter ℤ q) (m : ℕ) : Prop :=
  0 < m ∧ ∀ l : ℕ, l.Prime → χ (l : ZMod q) = -1 → Even (m.factorization l)

def preserves_valuation_subring : Prop := ∀ Δ : ℤ, ¬ IsSquare Δ → ∃ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q ∧ χ ≠ 1 ∧
  ∀ x y : ℤ, x ^ 2 - Δ * y ^ 2 ≠ 0 → character_modulus_condition χ (x ^ 2 - Δ * y ^ 2).natAbs

def polynomial_values_condition_6 : Prop := ∀ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q → χ ≠ 1 → ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y →
  ∀ T : Finset ℕ, (∀ m ∈ T, character_modulus_condition χ m ∧ (m : ℝ) ≤ Y) → ∑ m ∈ T, (1 / m : ℝ) ≤ C * Real.sqrt (Real.log Y)

def polynomial_value_estimate_2 : Prop := ∀ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q → χ ≠ 1 → ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y →
  ∀ T : Finset ℕ, (∀ m ∈ T, character_modulus_condition χ m ∧ (m : ℝ) ≤ Y) → (T.card : ℝ) ≤ C * Y / Real.sqrt (Real.log Y)

def binary_value_existence_condition : Prop := polynomial_values_condition_6 → polynomial_value_estimate_2

def polynomial_value_condition_1 : Prop := ∀ f : BinaryPolynomial_1, complex_realization_condition f → LandauFew_1 f

def polynomial_value_criterion : Prop := integer_sublevel_card_of_derivative_bound → preserves_valuation_subring → polynomial_value_estimate_2 → polynomial_value_condition_1

def polynomial_values_bound_1 : Prop := ∀ f : BinaryPolynomial_1, LandauFew_1 f → ∃ n : ℕ, (n : ℚ) ∉ Set.range (val f)

def binary_value_asymptotic_condition : Prop := polynomial_value_distribution → tensor_valuation_set → curve_value_count_off_sections → polynomial_value_condition_1 → FewIfBelow_1

def binary_value_bound_condition : Prop := FewIfBelow_1 → polynomial_values_bound_1 → NotOntoNat_1

def polynomial_value_approximation : Prop := ∀ (f : BinaryPolynomial_1) (S : Set (ℚ × ℚ)), S = admissible_support_index ∨ S = Set.univ → binary_value_condition_1 f S →
  (∀ n : ℕ, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n) → ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ),
    ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n ∧
      (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def binary_value_finiteness_condition : Prop := curve_value_count_off_sections → polynomial_value_approximation

def finite_polynomial_image_avoidance : Prop := ∀ L : Finset (ℚ[X] × ℚ[X]), ∃ x y : ℕ, ∀ l ∈ L, ∀ r : ℚ,
  (l.1.eval r, l.2.eval r) ≠ ((x : ℚ), (y : ℚ))

def binary_value_approximation_condition : Prop := tensor_valuation_set → polynomial_value_approximation → finite_polynomial_image_avoidance → polynomial_values_condition → polynomial_value_height_condition → polynomial_value_condition_1 → polynomial_values_bound_1 →
  NoIntPairing_1

def binary_polynomial_value_condition (f : BinaryPolynomial_1) : Prop := ∃ e : ℕ × ℕ ≃ ℕ, ∀ x y : ℕ, val f ((x : ℤ), (y : ℤ)) = (e (x, y) : ℚ)

def polynomial_value_uniformity_1 : Prop := ∀ f : BinaryPolynomial_1, binary_polynomial_value_condition f → f.totalDegree ≤ 2

def polynomial_value_size_condition : Prop := Quantitative_1 → polynomial_value_approximation → finite_polynomial_image_avoidance → polynomial_values_condition → polynomial_value_condition_1 → polynomial_values_bound_1 → polynomial_value_uniformity_1

def polynomial_value_existence : Prop := ∀ f : BinaryPolynomial_1, binary_polynomial_value_condition f → f.totalDegree ≤ 2 →
  ∃ d e g : ℚ, 2 * f = (X 0 + X 1) ^ 2 + C d * X 0 + C e * X 1 + C g

def polynomial_value_reduction : Prop := polynomial_values_condition → polynomial_value_condition_1 → polynomial_values_bound_1 → polynomial_value_existence

def polynomial_value_growth : Prop := ∀ (f : BinaryPolynomial_1) (d e g : ℚ), binary_polynomial_value_condition f → 2 * f = (X 0 + X 1) ^ 2 + C d * X 0 + C e * X 1 + C g →
  g = 0 ∧ ((d = 3 ∧ e = 1) ∨ (d = 1 ∧ e = 3))

def binary_value_local_condition : Prop := polynomial_value_uniformity_1 → polynomial_value_existence → polynomial_value_growth → PairingUnique_1

structure ModelLiftingPrinciples : Prop where
  galois_tower_of_constant_period : kobayashi_chain_of_valuation_growth
  polynomial_values_condition_1 : homogeneous_polynomial_values_condition
  rational_block_set : has_dyadic_right_inverse_and_entries
  polynomial_values_condition_holds_1 : integer_sublevel_card_of_derivative_bound
  polynomial_values_condition_valid : weighted_leading_part_asymptotic
  binary_value_growth_condition_holds : binary_value_growth_condition
  binary_value_cover_condition_holds : binary_value_cover_condition
  binary_value_support_condition_holds : binary_value_support_condition
  binary_polynomial_values_holds : binary_polynomial_values
  laurent_degree_subgroup : polynomial_values_bound
  polynomial_value_property_holds_1 : polynomial_value_property
  uniform_polynomial_value_condition_holds : uniform_polynomial_value_condition
  submodule_condition_holds : submodule_condition
  polynomial_complexity : polynomial_value_growth_1
  polynomial_value_count_bound_holds : polynomial_value_count_bound
  polynomial_values_hypothesis_holds : polynomial_values_hypothesis
  polynomial_value_range_bound_holds : polynomial_value_range_bound
  binary_value_global_condition_holds : binary_value_global_condition
  polynomial_value_cover_holds : polynomial_value_cover
  polynomial_value_control_holds : polynomial_value_control
  polynomial_value_bound_holds_1 : coordinate_gap_bound_of_derivative_bound
  binary_value_density_condition_holds : binary_value_density_condition_1
  polynomial_values_pairing_condition_holds : polynomial_values_pairing_condition
  polynomial_value_uniformity_holds_1 : polynomial_value_uniformity
  polynomial_value_bound_holds_2 : reciprocal_exponent_swap_condition
  transport : matrix_family_continuity_condition
  polynomial_value_lower_bound_holds : polynomial_value_lower_bound
  polynomial_value_uniformity_holds : polynomial_value_uniformity_2
  polynomial_values_conjecture_holds : polynomial_values_conjecture
  polynomial_value_growth_bound_holds : polynomial_value_growth_bound
  polynomial_value_hypothesis_holds : polynomial_value_hypothesis
  binary_value_region_condition_holds : binary_value_region_condition
  valuation_extension_bound_holds_1 : quantitative_condition_of_siegel_family
  dirichlet_polynomial_property_1 : polynomial_pair_relation_1
  parameter : has_bounded_algebraic_relation
  polynomial_height_index : polynomial_value_estimate
  binary_value_reduction_condition_holds : binary_value_reduction_condition
  polynomial_value_comparison_holds : polynomial_value_comparison
  valuation_congruence_of_fixed_coordinates : preserves_valuation_subring
  polynomial_values_condition_holds : polynomial_values_condition_6
  binary_value_existence_condition_holds : binary_value_existence_condition
  polynomial_value_criterion_holds : polynomial_value_criterion
  polynomial_values_bound_holds : polynomial_values_bound_1
  dirichlet_polynomial_criterion : binary_value_asymptotic_condition
  dirichlet_nat_property : binary_value_bound_condition
  dirichlet_polynomial_bound_1 : binary_value_finiteness_condition
  polynomial_value_bound_holds_3 : finite_polynomial_image_avoidance
  dirichlet_finset_property : binary_value_approximation_condition
  dirichlet_finite_family : polynomial_value_size_condition
  dirichlet_multivariate_property : polynomial_value_reduction
  dirichlet_polynomial_relation_1 : polynomial_value_growth
  projective_dirichlet_property : binary_value_local_condition

theorem ModelLiftingPrinciples.independence_bounds_of_model_lifting_jump (h : ModelLiftingPrinciples) (J : elimination_value) (K : exists_uniform_sharp_mordell_bound) :
    NotOntoNat_1 ∧ FewIfBelow_1 ∧ PairingUnique_1 ∧ NoIntPairing_1 := by
  have c := h.galois_tower_of_constant_period J
  have d := h.binary_value_growth_condition_holds h.polynomial_values_condition_valid
  have a := h.binary_value_cover_condition_holds h.polynomial_values_condition_valid
  have t := h.polynomial_value_lower_bound_holds h.polynomial_values_condition_1 h.transport h.polynomial_value_uniformity_holds_1 h.polynomial_value_bound_holds_2 h.polynomial_complexity
    (h.submodule_condition_holds c h.rational_block_set h.polynomial_values_condition_holds_1 d) (h.polynomial_value_range_bound_holds c h.rational_block_set h.polynomial_values_condition_holds_1 d h.polynomial_value_count_bound_holds h.polynomial_values_hypothesis_holds)
    (h.binary_value_global_condition_holds c h.rational_block_set d h.uniform_polynomial_value_condition_holds) h.polynomial_value_cover_holds
    (h.binary_value_density_condition_holds c h.rational_block_set h.uniform_polynomial_value_condition_holds (h.polynomial_value_control_holds c) h.polynomial_value_bound_holds_1) h.polynomial_values_pairing_condition_holds
  have s := h.polynomial_value_hypothesis_holds h.polynomial_values_condition_1 h.transport (h.polynomial_value_property_holds_1 h.polynomial_values_condition_valid) t
    (h.polynomial_value_growth_bound_holds h.polynomial_values_condition_1 h.transport h.polynomial_value_uniformity_holds) h.polynomial_value_uniformity_holds_1 h.polynomial_value_bound_holds_2 h.polynomial_values_conjecture_holds
  have m := h.valuation_extension_bound_holds_1 h.polynomial_values_condition_1 a h.binary_polynomial_values_holds h.transport s
    (h.binary_value_region_condition_holds h.polynomial_values_condition_1 (h.binary_value_support_condition_holds a) h.binary_polynomial_values_holds h.laurent_degree_subgroup s)
  have w := h.dirichlet_polynomial_property_1 h.polynomial_values_condition_1 h.transport h.laurent_degree_subgroup m
  have v := h.binary_value_reduction_condition_holds K h.polynomial_values_condition_holds_1 h.parameter h.polynomial_height_index
  obtain ⟨o₁, o₂, residue_measure_scale⟩ := h.polynomial_value_comparison_holds h.transport
  have l := h.polynomial_value_criterion_holds h.polynomial_values_condition_holds_1 h.valuation_congruence_of_fixed_coordinates (h.binary_value_existence_condition_holds h.polynomial_values_condition_holds)
  have b := h.dirichlet_polynomial_criterion o₂ w v l
  exact ⟨h.dirichlet_nat_property b h.polynomial_values_bound_holds, b,
    h.projective_dirichlet_property (h.dirichlet_finite_family m (h.dirichlet_polynomial_bound_1 v) h.polynomial_value_bound_holds_3 o₁ l h.polynomial_values_bound_holds)
      (h.dirichlet_multivariate_property o₁ l h.polynomial_values_bound_holds) h.dirichlet_polynomial_relation_1,
    h.dirichlet_finset_property w (h.dirichlet_polynomial_bound_1 v) h.polynomial_value_bound_holds_3 o₁ residue_measure_scale l h.polynomial_values_bound_holds⟩

end w_arith.Deduction_1.BinaryValues_1

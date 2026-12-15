import P.ComplexMatrixDimension_M50626
import P.NaturalBoundOfPolynomialCoordinates_M77976
import P.HeightBoundMono_M01867
import P.UniformSectionFrameBounds_M00167


noncomputable section

namespace w_arith.AbelianHeights_1

open RealPolynomialCoordinates

def power_tower_le_ack_four : Prop :=
  ∀ x : ℕ, 2 ^ 2 ^ 2 ^ (x + 2) ≤ ack 4 (x + 5)

def ack_bound_pow_two_pow : Prop :=
  ∀ r x a j : ℕ, a ≤ ack r x → a ^ 2 ^ j ≤ ack (r + 3 * j) x

def matrix_norm_constant_le_three_pow : Prop :=
  ∀ g : ℕ, MatrixIndependence.matrix_norm_constant g ≤ 3 ^ g

def inv_two_pow_le_genus_bound : Prop :=
  ∀ g : ℕ, 1 / (2 : ℝ) ^ (2 * g * g + g + 1) ≤ genus_real_bound g

def polynomial_growth_constant_upper_bound : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → c ≤ 1 / 2 → polynomial_growth_constant_1 g c ≤ (1 + 4 / c ^ 2) ^ g

def polynomial_growth_constant_upper_bound_1 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → c ≤ 1 / 2 →
    polynomial_growth_constant g c ≤ g * (16 / c ^ 6) * (1 + 4 / c ^ 2) ^ g

def complex_matrix_dimension_growth_bound : Prop :=
  power_tower_le_ack_four → matrix_norm_constant_le_three_pow → inv_two_pow_le_genus_bound →
    ∀ g : ℕ, complex_matrix_dimension g ≤ ack_add_five 4 g

def arithmetic_regularity_condition : Prop :=
  power_tower_le_ack_four → inv_two_pow_le_genus_bound → polynomial_growth_constant_upper_bound →
    ∀ g : ℕ, polynomial_cutoff g (genus_real_bound g) ≤ ack_add_five 4 g

def dimension_le_arithmetic_growth_bound : Prop :=
  power_tower_le_ack_four → inv_two_pow_le_genus_bound → polynomial_growth_constant_upper_bound_1 →
    ∀ g : ℕ, twice_clamped_degree_threshold g ≤ ack_add_five 4 g

def uniform_comparison_condition : Prop :=
  ∀ g : ℕ, 4 * NumberFieldEmbeddings_1.matrix_dimension_bound_1 g ≤ ack_add_five 4 g

def auxiliary_structural_hypothesis : Prop :=
  ∀ g M : ℕ, 1 ≤ 1 / 16 * (1 / (2 * ((g + 1).factorial : ℝ))) ^ g * (ack_add_five 4 (g + M) : ℝ)

def structural_compatibility_condition : Prop :=
  power_tower_le_ack_four → ack_bound_pow_two_pow →
    (∀ g, complex_matrix_dimension g ≤ ack_add_five 4 g) →
    (∀ g, polynomial_cutoff g (genus_real_bound g) ≤ ack_add_five 4 g) →
    (∀ g, twice_clamped_degree_threshold g ≤ ack_add_five 4 g) →
    ∀ (r : ℕ) (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (Moc_103 h_le_3440 : ℕ → ℕ), 4 ≤ r →
      (∀ g, m g 2 (k g) ≤ ack_add_five r g) → (∀ g, Moc_103 g ≤ ack_add_five r g) →
      (∀ g, h_le_3440 g ≤ ack_add_five r g) → ∀ g,
        composite_parameter_bound k m twice_clamped_degree_threshold complex_matrix_dimension
            (fun g => polynomial_cutoff g (genus_real_bound g)) (fun _ => 4) (fun _ => 12) Moc_103 h_le_3440 g ≤
          ack_add_five (r + 15) g

def auxiliary_dimension_and_growth_bounds : Prop :=
  (∀ g, complex_matrix_dimension g ≤ ack_add_five 4 g) ∧
    (∀ g, polynomial_cutoff g (genus_real_bound g) ≤ ack_add_five 4 g) ∧
    (∀ g, twice_clamped_degree_threshold g ≤ ack_add_five 4 g) ∧ uniform_comparison_condition ∧
    auxiliary_structural_hypothesis ∧
    ∀ (r : ℕ) (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (Moc_103 h_le_3440 : ℕ → ℕ), 4 ≤ r →
      (∀ g, m g 2 (k g) ≤ ack_add_five r g) → (∀ g, Moc_103 g ≤ ack_add_five r g) →
      (∀ g, h_le_3440 g ≤ ack_add_five r g) → ∀ g,
        composite_parameter_bound k m twice_clamped_degree_threshold complex_matrix_dimension
            (fun g => polynomial_cutoff g (genus_real_bound g)) (fun _ => 4) (fun _ => 12) Moc_103 h_le_3440 g ≤
          ack_add_five (r + 15) g

end w_arith.AbelianHeights_1


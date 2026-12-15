import P.ModelLiftingPrinciples_M50596

noncomputable section
namespace w_arith.Deduction_1.AnySector_1
open MvPolynomial w_arith.Deduction_1.BinaryValues_1 w_arith.Deduction_1.SectorPacking_1
open scoped Polynomial

def sector_1 (s t : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ r θ : ℝ, 0 ≤ r ∧ s ≤ θ ∧ θ ≤ t ∧ z = (r * Real.cos θ, r * Real.sin θ)}

def DegreeTwo_1 : Prop := ∀ (s t : ℝ) (f : MvPolynomial (Fin 2) ℝ), s < t →
  Set.BijOn (fun z : ℤ × ℤ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector_1 s t}
    (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree = 2

structure FinitePadicDifferentialData where
  (a b c d : ℤ)
  α : ℝ
  det : a * d - b * c = 1 ∨ a * d - b * c = -1
  pos : 0 < α

def FinitePadicDifferentialData.set (p : FinitePadicDifferentialData) : Set (ℚ × ℚ) := {z | (p.a * z.1 + p.b * z.2, p.c * z.1 + p.d * z.2) ∈ rational_pair_locus p.α}

def PrimeSumParameters_1 (S : Set (ℚ × ℚ)) : Prop := ∃ P : List FinitePadicDifferentialData, P ≠ [] ∧ ∀ z, z ∈ S ↔ ∃ p ∈ P, z ∈ p.set

def binary_value_condition (f : BinaryPolynomial_1) (S : Set (ℚ × ℚ)) : Prop :=
  Set.BijOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S} (Set.range (Nat.cast : ℕ → ℚ))

def CutOutInWeight_1 : Prop := ∀ s t : ℝ, s < t → PrimeSumParameters_1 {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector_1 s t}

def polynomial_value_distribution_1 : Prop := ∀ (f : BinaryPolynomial_1) (S : Set (ℚ × ℚ)), PrimeSumParameters_1 S → binary_value_condition f S → 3 ≤ f.totalDegree → binary_value_condition_1 f S

def polynomial_value_condition_8 : Prop :=
  homogeneous_polynomial_values_condition → matrix_family_continuity_condition → binary_value_or_dyadic_derivation → InvariantOrthogonalityConditions → polynomial_values_condition → polynomial_value_condition_1 → polynomial_values_bound_1 → polynomial_value_distribution_1

def polynomial_value_size_bound : Prop := ∀ (f : BinaryPolynomial_1) (S : Set (ℚ × ℚ)), PrimeSumParameters_1 S → binary_value_condition f S → binary_value_condition_1 f S →
  ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧
    val f z = n ∧ (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def polynomial_value_property_1 : Prop := curve_value_count_off_sections → polynomial_value_size_bound

def polynomial_value_count_estimate : Prop := ∀ (f : BinaryPolynomial_1) (S : Set (ℚ × ℚ)), PrimeSumParameters_1 S → binary_value_condition f S → f.totalDegree = 2

def polynomial_value_bound_6 : Prop := finite_polynomial_image_avoidance → polynomial_value_distribution_1 → polynomial_value_size_bound → polynomial_value_count_estimate

def polynomial_value_condition_4 : Prop := CutOutInWeight_1 → polynomial_value_count_estimate → DegreeTwo_1

end w_arith.Deduction_1.AnySector_1

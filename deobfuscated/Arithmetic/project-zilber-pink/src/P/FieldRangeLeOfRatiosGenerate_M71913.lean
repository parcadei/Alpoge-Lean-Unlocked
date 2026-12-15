import Mathlib

namespace ComplexArithmetic.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev V (n : Type) : Type := (n → ℝ) × (n → ℝ)

def Adj_101 (Ω : Matrix n n ℂ) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef

noncomputable def ex (t : ℂ) : ℂ := exp (Real.pi * I * t)

def complex_of_rooted_direction_system (a : n → ℝ) : n → ℂ := fun i => a i

noncomputable def eve_101 (Ω : Matrix n n ℂ) (a : V n) : n → ℂ := Ω *ᵥ complex_of_rooted_direction_system a.1 + complex_of_rooted_direction_system a.2

def sym (a b : V n) : ℝ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def exists_kernel_vector_or_bounded_multiplier (l : (n → ℤ) × (n → ℤ)) : V n := (fun i => l.1 i, fun i => l.2 i)

def IsRat (a : V n) : Prop := ∃ (m : ℕ) (l : (n → ℤ) × (n → ℤ)), m ≠ 0 ∧ (m : ℝ) • a = exists_kernel_vector_or_bounded_multiplier l

def DifferentiablePointGerm (Ω : Matrix n n ℂ) (k : ℝ) (F : V n → ℂ) : Prop :=
  ∃ f : (n → ℂ) → ℂ, Differentiable ℂ f ∧ ∀ a, F a = ex (k * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)) * f (eve_101 Ω a)

noncomputable def trdeg_of_independent_coordinate_polynomials (k : ℝ) (b : V n) (F : V n → ℂ) (a : V n) : ℂ := ex (k * sym b a) * F (a + b)

noncomputable def exists_aeval_compatible_specialization (Ω : Matrix n n ℂ) (z : n → ℂ) : ℂ :=
  ∑' l : n → ℤ, ex ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))

noncomputable def EvenAutomorphicFunctionConditions (Ω : Matrix n n ℂ) (a : V n) : ℂ :=
  ex (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a) * exists_aeval_compatible_specialization Ω (eve_101 Ω a)

abbrev FiniteRelationWitnesses (n : Type) (m : ℕ) : Type := (n → Fin m) × (n → Fin m)

noncomputable def field_range_le_of_ratios_generate {m : ℕ} (b : FiniteRelationWitnesses n m) : V n :=
  (fun i => (b.1 i : ℝ) / m, fun i => (b.2 i : ℝ) / m)

noncomputable def exi_110 (m : ℕ) (Ω : Matrix n n ℂ) (a : V n) (b : FiniteRelationWitnesses n m) : ℂ :=
  trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) ((m : ℝ) • a)

noncomputable def weierstrass_root_parameters (m : ℕ) (Ω : Matrix n n ℂ) (z : n → ℂ) (b : FiniteRelationWitnesses n m) : ℂ :=
  ex (complex_of_rooted_direction_system (field_range_le_of_ratios_generate b).1 ⬝ᵥ (eve_101 Ω (field_range_le_of_ratios_generate b) + (2 * m : ℂ) • z)) * exists_aeval_compatible_specialization Ω ((m : ℂ) • z + eve_101 Ω (field_range_le_of_ratios_generate b))

def complex_function_condition (F : V n → ℂ) : Prop :=
  ∃ c : ℂ, ∀ a, IsRat a → ∃ x : ℂ, IsAlgebraic ℚ x ∧ F a = c * x

end ComplexArithmetic.K

import P.PrescribedLocalFactors_M75553

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

def unimodular_transform (U : GL ν ℤ) (Y : Matrix ν ν ℝ) : Matrix ν ν ℝ :=
  ((U : Matrix ν ν ℤ).map (↑))ᵀ * Y * (U : Matrix ν ν ℤ).map (↑)

noncomputable def period_quadratic_value (Ω : Matrix ν ν ℂ) (x : ν → ℝ) : ℝ := x ⬝ᵥ Ω.map im *ᵥ x

noncomputable def period_matrix_bound (Ω : Matrix ν ν ℂ) : ℝ := ∑ i, (Ω i i).im

def UniformSectionFrameBounds (K : ℕ) (Ω : Matrix ν ν ℂ) : Prop := ∀ x : ν → ℝ, ∑ i, x i ^ 2 ≤ K * period_quadratic_value Ω x

def analytic_weight_condition_2 (p : (ν → ℝ) → ℂ) : Prop := ∀ x, ‖p x‖ ≤ Real.exp (∑ i, |x i|)

noncomputable def theta_phase_1 (Ω : Matrix ν ν ℂ) (s x : ν → ℝ) : ℂ := ex (complex_of_rooted_direction_system x ⬝ᵥ Ω *ᵥ complex_of_rooted_direction_system x + 2 * (complex_of_rooted_direction_system x ⬝ᵥ complex_of_rooted_direction_system s))

noncomputable def period_matrix_sum (N : ℕ) (Ω : Matrix ν ν ℂ) (s v : ν → ℝ) (p : (ν → ℝ) → ℂ) : ℂ :=
  ∑' n : ν → ℤ, p (fun i => v i + N * n i) * theta_phase_1 Ω s fun i => v i + N * n i

noncomputable def plane_curve_coordinates (Ω : Matrix ν ν ℂ) (a : V ν) (p : (ν → ℝ) → ℂ) : ℂ :=
  ex (-(complex_of_rooted_direction_system a.1 ⬝ᵥ complex_of_rooted_direction_system a.2)) * period_matrix_sum 1 Ω a.2 a.1 p

end

variable {g : ℕ}

noncomputable def reduced_matrix (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  of fun i j => Y i.succ j.succ - Y 0 i.succ * Y 0 j.succ / Y 0 0

structure ReducedQuadraticFormBounds (Y : Matrix (Fin g) (Fin g) ℝ) : Prop where
  size : ∀ i j, |Y i j| ≤ g * Y j j
  form : ∀ x : Fin g → ℝ, ∑ i, Y i i * x i ^ 2 ≤ (g + 1).factorial * (x ⬝ᵥ Y *ᵥ x)

structure Med_100 (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop where
  symm : Ω.IsSymm
  abs_re_le_half : ∀ i j, |(Ω i j).re| ≤ 1 / 2
  half_add_le_of_le : ∀ i, 1 / 2 ≤ (Ω i i).im
  hermite : ReducedQuadraticFormBounds (Ω.map im)

def matrix_dimension_bound_1 (g : ℕ) : ℕ := 2 ^ (g + 4) * (g + 2).factorial

end NumberFieldEmbeddings_1

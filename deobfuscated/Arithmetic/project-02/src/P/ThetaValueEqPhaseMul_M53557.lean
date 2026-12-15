import P.LogAbsNumberFieldDiscrNonneg_M72649
import P.EightDvdMatrixDimensionBound_M16494
import P.ThetaBoundSq_M22267

section

open ExplicitBounds_1.ArithmeticBounds
namespace NumberFieldEmbeddings_1

open NumberFieldPolynomials_2 ArithmeticAnalysis

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem dimension_dvd_scale (e : ℕ → ℕ) (g : ℕ) : differential_dimension_bound g ∣ exponent_growth_bound e g :=
  dvd_mul_left _ _

theorem polynomial_growth_of_scale (h : degree_coefficient_bounds e C) :
    polynomial_growth_bounds_compatible (exponent_growth_bound e) fun g => uniform_degree_bound_2 e C g (exponent_growth_bound e g) := fun g =>
  have z : exponent_growth_bound e g ≠ 0 :=
    mul_ne_zero (sequence_bound_ne_zero e g) (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _))
  ⟨z, ((eight_dvd_matrix_dimension_bound g).mul_right _).mul_right _,
    uniform_degree_of_sequence_dvd h z (dvd_mul_right _ _)⟩

theorem computable_ring_bound (he : Computable e) : Computable (exponent_growth_bound e) := by
  have h : Computable fun g => genus_level_degree_bound g 2 := computable_genus_degree_bound.comp .id (.const 2)
  have h' : Computable differential_dimension_bound := by
    unfold differential_dimension_bound
    exact IntegerArithmetic_1.computable_mul_3 (.const 2) (IntegerArithmetic_1.computable_factorial_2
      (IntegerArithmetic_1.computable_mul_3 (by fun_prop) h))
  unfold exponent_growth_bound
  exact IntegerArithmetic_1.computable_mul_3 (computable_sequence_bound he) h'

theorem computable_finset_family (he : Computable e) (hC : Computable₂ C) {M : ℕ →
    ℕ} (hM : Computable M) :
    Computable₂ fun g => uniform_degree_bound_2 e C g (M g) := by
  have h₁ : Computable fun x : ℕ × ℕ => polynomial_complexity_bound_7 e x.1 := (computable_finite_sequence_bound he).comp .fst
  have h₂ : Computable fun g => cone_polynomial_complexity_bound (three_parameter_matrix_size_bound g (M g) (4 * (g + 1).factorial)) :=
    computable_polynomial_complexity.comp (computable_matrix_size_bound_1 .id hM (by fun_prop))
  exact IntegerArithmetic_1.computable_pointwise_add_2 (IntegerArithmetic_1.computable_mul_3
    (IntegerArithmetic_1.computable_mul_3 h₁ (IntegerArithmetic_1.computable_pointwise_add_2 (h₂.comp .fst)
    (.const 1))) .snd)
    (IntegerArithmetic_1.computable_list_sum (IntegerArithmetic_1.computable_list_map_2
      (IntegerArithmetic_1.computable_list_range h₁) (h := fun x n =>
      C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open w_arith.AbelianHeights_1 NumberField Height Module Matrix Complex

variable {g M : ℕ} {L : Type} [Field L] [NumberField L]

theorem theta_value_eq_phase_mul {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) (b : paired_residue_indices (Fin g) M) :
    theta_value_at_level M Ω b = complex_phase (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) * theta_coefficient M Ω b := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / M := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / M := ⟨_, rfl⟩
  have h₁ : complexify_vector_1 (residue_period_coordinates b).1 = x :=
    funext fun i => by simp [hx, complexify_vector_1, residue_period_coordinates]
  have h₂ : complexify_vector_1 (residue_period_coordinates b).2 = y :=
    funext fun i => by simp [hy, complexify_vector_1, residue_period_coordinates]
  have h₃ : complex_phase (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) = complex_phase (x ⬝ᵥ y) := by
    rw [complex_phase, complex_phase, ← exp_nat_mul, mul_left_comm, hx, hy, dotProduct, Nat.cast_sum,
      Finset.sum_mul]
    exact congrArg (fun s => exp (_ * s)) (Finset.sum_congr rfl fun i _ => by push_cast; ring)
  rw [theta_coefficient, theta_value_1, riemann_theta, period_vector, h₁, h₂, h₃, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  obtain ⟨z, hz⟩ : ∃ z : Fin g → ℂ, z = fun i => (l i : ℂ) := ⟨_, rfl⟩
  have hs : x ⬝ᵥ Ω *ᵥ z = z ⬝ᵥ Ω *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  simp only [Pi.zero_apply, zero_add]
  rw [show (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = z + x by
    rw [hx, hz]; rfl, ← hy, ← hz, complex_phase, complex_phase, complex_phase,
    ← exp_add, ← exp_add]
  simp only [two_smul, mulVec_add, dotProduct_add, add_dotProduct, hs]
  congr 1
  ring

theorem log_height_mul_root_of_unity_pow {ι : Type} [Finite ι] {ζ : L} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1)
    (k : ι → ℕ)
    (y : ι → L) : logHeight (fun i => ζ ^ k i * y i) = logHeight y := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hN) ?_
  rw [← logHeight_pow, ← logHeight_pow]
  exact congrArg logHeight (funext fun i => by simp [mul_pow, pow_right_comm ζ, hζ])

theorem AlgebraicPeriodData.exists_theta_coordinates_same_height (z : AlgebraicPeriodData g M L) (hM : M ≠ 0) :
    ∃ y, embedded_coordinate_condition z.i (theta_value_at_level M z.Ω) y ∧ logHeight y = logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, -, hκ⟩ := z.torsion_subgroup_reduction
  refine ⟨_, ⟨κ, funext fun b => ?_⟩, log_height_mul_root_of_unity_pow (ζ := ζ) (N := 2 * M ^ 2) (by positivity)
    (z.i.injective ?_) (fun b => ∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) z.y⟩
  · simp [theta_value_eq_phase_mul z.exi_130.1, hκ, hζ, mul_left_comm]
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [map_pow, hζ, map_one, complex_phase, ← exp_nat_mul]
  refine (congrArg exp ?_).trans exp_two_pi_mul_I
  push_cast
  field_simp

theorem height_le_log_discriminant (h : number_field_arithmetic_condition_5) (g : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ M ≠ 0, 8 ∣ M ∧ ∃ C : ℕ → ℕ,
    ∀ (L : Type) [Field L] [NumberField L] (z : AlgebraicPeriodData g M L),
      2 * logHeight z.y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C (finrank ℚ L) := by
  obtain ⟨M, hM, h⟩ := h g ε hε
  choose C hC using h (8 * M) (by omega) (dvd_mul_left M 8)
  refine ⟨8 * M, by omega, dvd_mul_right 8 M, fun d => ⌈C d⌉₊, fun L _ _ z => ?_⟩
  obtain ⟨y, hy, e⟩ := z.exists_theta_coordinates_same_height (by omega)
  exact e ▸ (hC _ _ z.exi_130 L _ y rfl hy).trans (add_le_add_right (Nat.le_ceil _) _)

theorem exists_polynomial_growth_1 (h : number_field_arithmetic_condition_5) : ∃ M C, polynomial_growth_bounds_compatible M C := by
  choose M hM h_loc_9582 C hC using fun g => height_le_log_discriminant h g one_pos
  refine ⟨M, fun g d => g + 1 + C g d, fun g => ⟨hM g, h_loc_9582 g, fun L _ _ z => ?_⟩⟩
  push_cast
  nlinarith [hC g L z, logHeight_nonneg z.y,
    mul_nonneg (C g (finrank ℚ L)).cast_nonneg (log_abs_number_field_discr_nonneg_1 L),
    g.cast_nonneg (α := ℝ)]

theorem exists_divisible_matrix_level (h : number_field_arithmetic_condition_5) :
    divisible_level_degree_height_bounds ∧ ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∀ k ≠ 0, ∃ D A, uniform_ideal_bound_condition g M d k D A := by
  obtain ⟨M, C, h⟩ := exists_polynomial_growth_1 h
  obtain ⟨D, -, p⟩ := number_field_computability_1
  exact ⟨ideal_bound_of_polynomial_growth theta_bound_sq h, fun g => ⟨_, (h g).1, (h g).2.1, fun d k hk =>
    ⟨_, _, p g _ d k _ _ (h g).1
    (h g).2.1 hk (h g).2.2 fun _ l => Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩⟩

end NumberFieldEmbeddings_1

end

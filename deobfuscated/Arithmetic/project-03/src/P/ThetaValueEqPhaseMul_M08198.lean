import P.Core_M72772
import P.ThetaBoundSq_M42647
import P.IdealBoundOfPolynomialGrowth_M19516

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K w_arith.AbelianHeights_1 NumberField Height Module Matrix Complex

variable {g M : ℕ} {L : Type} [Field L] [NumberField L]

theorem theta_value_eq_phase_mul {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) (b : FiniteRelationWitnesses (Fin g) M) :
    theta_value_at_level M Ω b = ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) * theta_coefficient M Ω b := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / M := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / M := ⟨_, rfl⟩
  have h₁ : complex_of_rooted_direction_system (field_range_le_of_ratios_generate b).1 = x := funext fun i => by simp [hx, complex_of_rooted_direction_system, field_range_le_of_ratios_generate]
  have h₂ : complex_of_rooted_direction_system (field_range_le_of_ratios_generate b).2 = y := funext fun i => by simp [hy, complex_of_rooted_direction_system, field_range_le_of_ratios_generate]
  have h₃ : ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) = ex (x ⬝ᵥ y) := by
    rw [ex, ex, ← exp_nat_mul, mul_left_comm, hx, hy, dotProduct, Nat.cast_sum, Finset.sum_mul]
    exact congrArg (fun s => exp (_ * s)) (Finset.sum_congr rfl fun i _ => by push_cast; ring)
  rw [theta_coefficient, EvenAutomorphicFunctionConditions, exists_aeval_compatible_specialization, eve_101, h₁, h₂, h₃, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  obtain ⟨z, hz⟩ : ∃ z : Fin g → ℂ, z = fun i => (l i : ℂ) := ⟨_, rfl⟩
  have hs : x ⬝ᵥ Ω *ᵥ z = z ⬝ᵥ Ω *ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  simp only [Pi.zero_apply, zero_add]
  rw [show (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = z + x by rw [hx, hz]; rfl, ← hy, ← hz, ex, ex, ex,
    ← exp_add, ← exp_add]
  simp only [two_smul, mulVec_add, dotProduct_add, add_dotProduct, hs]
  congr 1
  ring

theorem log_height_mul_root_of_unity_pow {ι : Type} [Finite ι] {ζ : L} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) (k : ι → ℕ)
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
  rw [map_pow, hζ, map_one, ex, ← exp_nat_mul]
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
  nlinarith [hC g L z, logHeight_nonneg z.y, mul_nonneg (C g (finrank ℚ L)).cast_nonneg (log_abs_number_field_discr_nonneg_1 L),
    g.cast_nonneg (α := ℝ)]

theorem exists_divisible_matrix_level (h : number_field_arithmetic_condition_5) :
    divisible_level_degree_height_bounds ∧ ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∀ k ≠ 0, ∃ D A, uniform_ideal_bound_condition g M d k D A := by
  obtain ⟨M, C, h⟩ := exists_polynomial_growth_1 h
  obtain ⟨D, -, p⟩ := number_field_computability_1
  exact ⟨ideal_bound_of_polynomial_growth theta_bound_sq h, fun g => ⟨_, (h g).1, (h g).2.1, fun d k hk => ⟨_, _, p g _ d k _ _ (h g).1
    (h g).2.1 hk (h g).2.2 fun _ l => Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩⟩

end NumberFieldEmbeddings_1

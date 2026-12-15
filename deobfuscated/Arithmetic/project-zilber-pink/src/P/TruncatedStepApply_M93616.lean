module

public import P.ExistsThresholdForLogBound_M45441
public import P.BinaryEntropyLeCauchyBound_M36161
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089
public import P.GaussianEvenMoment_M11322

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace com_125.EquivariantRadialContraction
open Ari_102 Ari_102.DenseRationalPlaceSystem

theorem integral_constant_eq_three_1 : integral_constant = 3 := by
  unfold integral_constant
  show ∫ z, z ^ (2 * 2) ∂ProbabilityTheory.gaussianReal 0 1 = 3
  rw [gaussian_even_moment]
  norm_num [Nat.doubleFactorial]

theorem integral_constant_pi_le : (3 + 4 * √integral_constant) * Real.pi ≤ 2000 := by
  rw [integral_constant_eq_three_1]
  have hs : √(3 : ℝ) ≤ 2 := by
    have h0 := Real.sqrt_nonneg (3 : ℝ)
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith
  have hp := Real.pi_le_four
  have hp0 := Real.pi_pos
  nlinarith

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

theorem degree_top : d.deg (⊤ : A.M.Sub Unit) = 0 := by
  have := d.local_divisor_weight_top (LocalDivisorSpaces.triv A) (ι := Unit); rwa [d.trivial_divisor_degree] at this

theorem degree_bot : d.deg (⊥ : A.M.Sub Unit) = 0 := by
  have := d.local_divisor_weight_bot (LocalDivisorSpaces.triv A) (ι := Unit); rwa [d.trivial_divisor_degree] at this

theorem truncated_step_apply (y : A.M.F) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0) (b : ℝ) :
    ((y.modular_transition δ θ h).prime_weight_bound_of_uniform_estimate a).step b =
      if b ≤ -(a : ℝ) then ⊤ else if b ≤ a then y.step (θ + δ * ⌈(b - θ) / δ⌉) else ⊥ := rfl

theorem abs_ceil_grid_sub_le {δ : ℝ} (θ b : ℝ) (h : 0 < δ) : |θ + δ * ⌈(b - θ) / δ⌉ - b| ≤ δ := by
  have ht : δ * ((b - θ) / δ) = b - θ := by field_simp
  have h1 : δ * ((b - θ) / δ) ≤ δ * ⌈(b - θ) / δ⌉ :=
    mul_le_mul_of_nonneg_left (Int.le_ceil _) h.le
  have h2 : δ * (⌈(b - θ) / δ⌉ : ℝ) ≤ δ * ((b - θ) / δ + 1) :=
    mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one _).le h.le
  rw [abs_le]; constructor <;> nlinarith

open Classical in
theorem modular_transition_weight_condition {x : configuration_space prime_measure_index} (hx : x.EventualResidueModel) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0) :
    A.type_a_weight_parity_condition (((A.F x).modular_transition δ θ h).prime_weight_bound_of_uniform_estimate a) := by
  constructor
  · apply Set.Finite.subset (insert ⊤ (insert ⊥ ((Finset.Icc ⌈(-(a : ℝ) - θ) / δ⌉ ⌈((a : ℝ) - θ) / δ⌉).image
      fun n : ℤ => (A.F x).step (θ + δ * n))) : Finset (A.M.Sub Unit)).finite_toSet
    rintro _ ⟨b, rfl⟩
    rw [truncated_step_apply]
    split_ifs with h1 h2
    · simp
    · simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe,
        Finset.mem_Icc]
      right; right
      refine ⟨⌈(b - θ) / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩
      · have : -(a : ℝ) - θ ≤ b - θ := by linarith
        exact div_le_div_of_nonneg_right this h.le
      · have : b - θ ≤ (a : ℝ) - θ := by linarith
        exact div_le_div_of_nonneg_right this h.le
    · simp
  · intro b
    rw [truncated_step_apply]
    split_ifs
    · exact generated_sublattice_of_mem (top_mem_place_system A)
    · exact generated_sublattice_of_mem ⟨x, _, hx, rfl⟩
    · exact generated_sublattice_of_mem (bottom_satisfies_arithmetic_bounds A)

theorem modular_transition_step_le {x : configuration_space prime_measure_index} (hx : x.EventualResidueModel) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0)
    (b : ℝ) : -d.deg ((((A.F x).modular_transition δ θ h).prime_weight_bound_of_uniform_estimate a).step b) ≤
      (3 + 4 * √integral_constant) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by
  have hK : 0 ≤ (3 + 4 * √integral_constant) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by positivity
  rw [truncated_step_apply]
  split_ifs
  · rw [degree_top]; linarith
  · have hst := d.step _ ⟨x, θ + δ * ⌈(b - θ) / δ⌉, hx, rfl⟩
    rw [A.toNormalizedMeasureAction.eventually_bounded_matrix_ratio hx] at hst
    have hσ : 0 ≤ x.norm := by rw [← (A.toNormalizedMeasureAction.eventual_residue_invariants hx).2]; exact dist_nonneg
    have := binary_entropy_le_cauchy_bound hσ h (abs_ceil_grid_sub_le θ b h)
    linarith
  · rw [degree_bot]; linarith

theorem prime_estimate_of_constant_le {C : ℝ} (hC : (3 + 4 * √integral_constant) * Real.pi ≤ C) : d.prime_measure_entropy_condition C := by
  intro x δ θ h a hx
  have hfin := modular_transition_weight_condition (A := A) hx θ h a
  refine ⟨hfin, ?_⟩
  have hσ : 0 ≤ x.norm := by rw [← (A.toNormalizedMeasureAction.eventual_residue_invariants hx).2]; exact dist_nonneg
  have hs : 0 < x.norm + δ := by linarith
  have hint := d.integrable_step_of_parity hfin
  have hb := (integrable_scaled_cauchy_kernel hs).const_mul (3 + 4 * √integral_constant)
  have hK : 0 ≤ 3 + 4 * √integral_constant := by positivity
  have key : d.D (((A.F x).modular_transition δ θ h).prime_weight_bound_of_uniform_estimate a) ≤ (3 + 4 * √integral_constant) * ((x.norm + δ) * Real.pi) := by
    rw [SubspaceDegree.D, ← integral_neg, ← integral_scaled_cauchy_kernel hs, ← integral_const_mul]
    exact integral_mono hint.neg hb fun b => modular_transition_step_le d hx θ h a b
  rw [(A.toNormalizedMeasureAction.eventual_residue_invariants hx).2]
  have : (3 + 4 * √integral_constant) * Real.pi * (x.norm + δ) ≤ C * (x.norm + δ) :=
    mul_le_mul_of_nonneg_right hC hs.le
  nlinarith

end com_125.EquivariantRadialContraction

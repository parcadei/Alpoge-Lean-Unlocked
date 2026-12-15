import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.MemAdjointIffLatticePair_M02552
import P.SkewPairingOfTendsto_M62452
import P.AdmissibleSubobjectAction_M57335
import P.ContDiffAtSmulFderivApply_M06798

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K is_dependent_over_set int_106
noncomputable section
namespace finite_place_sum.K.DifferentialGeneratingSystem

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem smul_slice_mem_adjoint_representation {m : ℕ} (b : FiniteRelationWitnesses (Fin g) m) : m • exists_coordinate_slice_degree_lt_three b ∈ NondegenerateAdjointRepresentation (Fin g) := by
  rcases eq_or_ne m 0 with rfl | h
  · rw [zero_smul]; exact zero_mem _
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h
  refine mem_adjoint_iff_lattice_pair.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i <;> simp [lattice_pair_index, exists_coordinate_slice_degree_lt_three] <;> field_simp

theorem smul_mem_adjoint_representation {m k : ℕ} (d : m ∣ k) {a : auxiliary_index_type (Fin g)} (h : m • a ∈ NondegenerateAdjointRepresentation _) : k • a ∈ NondegenerateAdjointRepresentation _ := by
  obtain ⟨c, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem automorphic_norm_translate (s : Adj_101 Ω) (x : V (Fin g)) (l) : ‖EvenAutomorphicFunctionConditions Ω (x + exists_kernel_vector_or_bounded_multiplier l)‖ = ‖EvenAutomorphicFunctionConditions Ω x‖ := by
  rw [automorphic_translation s, norm_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, norm_ex, one_mul]

theorem coordinate_bounds_of_even_nonzero (d : 2 ∣ r) (z : r ≠ 0) (s : Adj_101 Ω) : CoordinateComplexityBounds (integral_field_realization_norm_of_coords r Ω · ≠ 0) := by
  intro b
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (s.reduction_ne_zero_of_even even_two two_ne_zero ((2 : ℝ)⁻¹ • chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b)))
  have h1 : EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b + exists_coordinate_slice_degree_lt_three c)) ≠ 0 := by
    simp only [ComplexArithmetic.K.exi_110, trdeg_of_independent_coordinate_polynomials, Pi.zero_apply, Nat.cast_ofNat] at hc
    rw [smul_inv_smul₀ two_ne_zero] at hc
    rw [chain_reindex_add, reindex_quadratic_slice c]
    exact right_ne_zero_of_mul hc
  obtain ⟨i, l, e⟩ := exists_lattice_decomposition z (b := exists_coordinate_slice_degree_lt_three b + exists_coordinate_slice_degree_lt_three c) (by
    rw [smul_add]; exact add_mem (smul_slice_mem_adjoint_representation b) (smul_mem_adjoint_representation d (smul_slice_mem_adjoint_representation c)))
  refine ⟨i, ?_, ?_⟩
  · rw [show exists_coordinate_slice_degree_lt_three i - exists_coordinate_slice_degree_lt_three b = exists_coordinate_slice_degree_lt_three c - lattice_pair_index l by rw [sub_eq_sub_iff_add_eq_add, ← e, add_comm], smul_sub]
    exact sub_mem (smul_mem_adjoint_representation (by norm_num) (smul_slice_mem_adjoint_representation c)) (nsmul_mem (mem_adjoint_iff_lattice_pair.2 ⟨l, rfl⟩) _)
  · rw [e, chain_reindex_add, lattice_pair_chain_eq_embedding, ← norm_ne_zero_iff, automorphic_norm_translate s, norm_ne_zero_iff] at h1
    exact h1

theorem automorphic_norm_le (z : r ≠ 0) (s : Adj_101 Ω) {a : auxiliary_index_type (Fin g)} (h : r • a ∈ NondegenerateAdjointRepresentation _) : ‖EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a)‖ ≤ ‖integral_field_realization_norm_of_coords r Ω‖ := by
  obtain ⟨i, l, rfl⟩ := exists_lattice_decomposition z h
  rw [chain_reindex_add, lattice_pair_chain_eq_embedding, automorphic_norm_translate s]
  exact norm_le_pi_norm (integral_field_realization_norm_of_coords r Ω) i

theorem exists_automorphic_norm_maximizer (s : Adj_101 Ω) : ∃ x, 1 ≤ ‖EvenAutomorphicFunctionConditions Ω x‖ ∧ ∀ y, ‖EvenAutomorphicFunctionConditions Ω y‖ ≤ ‖EvenAutomorphicFunctionConditions Ω x‖ := by
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_compact_lattice_cover (n := Fin g)
  obtain ⟨x, -, hx⟩ := shifted_commutator_sandwich_eq_zero.exists_isMaxOn ((mul_106 0).imp fun _ h => h.1)
    s.integral_of_derivation_valuation_bounds.continuous_of_power_perturbation_bound.norm.continuousOn
  have all : ∀ y, ‖EvenAutomorphicFunctionConditions Ω y‖ ≤ ‖EvenAutomorphicFunctionConditions Ω x‖ := fun y => by
    obtain ⟨u, hu, l, rfl⟩ := mul_106 y
    rw [automorphic_norm_translate s]
    exact hx hu
  refine ⟨x, ?_, all⟩
  have h := AnalyticDifferentials.period_quadratic_form_identity s 0
  have z : AnalyticDifferentials.exists_bounded_integer_scaling (0 : Fin g → ℤ) = 0 := funext fun i => by simp [AnalyticDifferentials.exists_bounded_integer_scaling]
  simp only [AnalyticDifferentials.co, AnalyticDifferentials.valuation_estimate_zero, z, zero_dotProduct, mul_zero, add_zero, neg_zero, ex_zero_3,
    one_mul] at h
  have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := AnalyticDifferentials.mem_of_coordinate_extension (0 : Fin g → ℝ)) (f := fun y => EvenAutomorphicFunctionConditions Ω (0, y)) (C := ‖EvenAutomorphicFunctionConditions Ω x‖)
    (by rw [AnalyticDifferentials.compact_chart_density_gluing]; simp) fun y _ => all _
  rw [h] at this
  simpa [MeasureTheory.measureReal_def, AnalyticDifferentials.compact_chart_density_gluing] using this

theorem low (d : 2 ∣ r) (z : r ≠ 0) (s : Adj_101 Ω) : 1 ≤ 2 ^ g * ‖integral_field_realization_norm_of_coords r Ω‖ := by
  obtain ⟨x, x1, hx⟩ := exists_automorphic_norm_maximizer s
  obtain ⟨c, hc⟩ := (automorphic_norm_of_orbit_approximation s two_ne_zero).exists_shift_norm_prod_ge
  have is_compatible_lie_extension := norm_nonneg (integral_field_realization_norm_of_coords r Ω)
  set N := ‖integral_field_realization_norm_of_coords r Ω‖ with hN
  set S := ‖EvenAutomorphicFunctionConditions Ω x‖
  have key : ∀ a : auxiliary_index_type (Fin g), 2 ^ g * ‖EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a)‖ ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) := fun a => by
    have h := congrArg norm (hc ![0, (2 : ℚ) • a, 0, 0])
    have e : ((2 : ℕ) : ℚ)⁻¹ • ∑ j : Fin (2 * 2), ![0, (2 : ℚ) • a, 0, 0] j = a := by
      simp [Fin.sum_univ_four, smul_smul]
    have ev := (automorphic_norm_of_orbit_approximation s two_ne_zero).even a
    rw [e, Fin.prod_univ_four] at h
    simp only [Matrix.cons_val, zero_sub, two_smul, add_sub_cancel_right, ev, norm_mul, norm_pow,
      Fintype.card_fin, Nat.cast_ofNat, Complex.norm_ofNat] at h
    refine (le_of_eq (by rw [← h]; ring)).trans ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (N ^ 3 * S) fun b _ => ?_).trans (le_of_eq ?_)))
    · have t := automorphic_norm_le z s (smul_mem_adjoint_representation d (smul_slice_mem_adjoint_representation b))
      rw [norm_mul, ← Complex.ofReal_ratCast, norm_ex, one_mul, Fin.prod_univ_four]
      simp only [Matrix.cons_val, zero_add, norm_mul]
      have := hx (chain_of_injective_reindexing (a + a + exists_coordinate_slice_degree_lt_three b))
      calc _ ≤ N * S * N * N := by gcongr
        _ = _ := by ring
    · simp [mul_assoc]
  have cl : IsClosed {y : V (Fin g) | 2 ^ g * ‖EvenAutomorphicFunctionConditions Ω y‖ ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S))} :=
    isClosed_le (continuous_const.mul (s.integral_of_derivation_valuation_bounds.continuous_of_power_perturbation_bound.norm.pow 4)) continuous_const
  have h1 : 2 ^ g * S ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) :=
    (cl.closure_subset_iff.2 (by rintro _ ⟨a, -, rfl⟩; exact key a)) (image_of_saturated_indices le_rfl x)
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  rw [← mul_assoc, pow_succ] at h2
  have h3 := (one_le_pow₀ x1).trans (le_of_mul_le_mul_right h2 (by positivity))
  have p : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  by_contra! H
  have : N ≤ 1 := by nlinarith
  have : N ^ 3 ≤ N := pow_le_of_le_one is_compatible_lie_extension this (by norm_num)
  nlinarith

end finite_place_sum.K.DifferentialGeneratingSystem

end

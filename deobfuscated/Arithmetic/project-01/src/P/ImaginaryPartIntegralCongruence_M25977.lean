import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.ExistsUnimodularCongrLowerBoundOfDiag_M00525
import P.ExistsMonomialPhaseTransform_M88072
import P.AutomorphicNormLe_M13516

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K is_dependent_over_set int_106
noncomputable section
namespace finite_place_sum.K.DifferentialGeneratingSystem

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem imaginary_part_integral_congruence (Ω : Matrix (Fin g) (Fin g) ℂ) (U : Matrix (Fin g) (Fin g) ℤ) :
    ((U.map Int.cast)ᵀ * Ω * U.map Int.cast : Matrix _ _ ℂ).map Complex.im =
      (U.map Int.cast)ᵀ * Ω.map Complex.im * U.map Int.cast := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Complex.re_sum]

theorem exists_reduced_real_part (d : 2 ∣ r) (z : r ≠ 0) (s : Adj_101 Ω) : ∃ Ω' M, Adj_101 Ω' ∧ MonomialPhaseOperator M ∧ integral_field_realization_norm_of_coords r Ω' = M (integral_field_realization_norm_of_coords r Ω) ∧
    Ω'.map Complex.im = Ω.map Complex.im ∧ ∀ i j, |(Ω' i j).re| ≤ 1 / 2 := by
  have b : (Matrix.of fun i j => -round (Ω i j).re : Matrix (Fin g) (Fin g) ℤ).IsSymm := by
    ext i j
    simp [s.1.apply i j]
  obtain ⟨h, M, m, e⟩ := theta_integer_translation d z s b
  refine ⟨_, M, h, m, e, ?_, fun i j => ?_⟩
  · ext i j
    simp
  · have := abs_sub_round (Ω i j).re
    simpa [sub_eq_add_neg] using this

theorem norm_bound_of_monomial_phase (d : 2 ∣ r) (z : r ≠ 0) (s : Adj_101 Ω) : ∃ (Ω' : _) (c : ℂ) (M : _), Adj_101 Ω' ∧ MonomialPhaseOperator M ∧ c ≠ 0 ∧
    integral_field_realization_norm_of_coords r Ω' = c • M (integral_field_realization_norm_of_coords r Ω) ∧ ∀ (Ω'' : _) (c' : ℂ) (M' : _), Adj_101 Ω'' → MonomialPhaseOperator M' → c' ≠ 0 →
      integral_field_realization_norm_of_coords r Ω'' = c' • M' (integral_field_realization_norm_of_coords r Ω') → 10 ≤ 11 * ‖c'‖ := by
  set N : Set ℝ := {t | ∃ (Ω' : _) (c : ℂ) (M : _), Adj_101 Ω' ∧ MonomialPhaseOperator M ∧ c ≠ 0 ∧
    integral_field_realization_norm_of_coords r Ω' = c • M (integral_field_realization_norm_of_coords r Ω) ∧ t = ‖integral_field_realization_norm_of_coords r Ω'‖} with hN
  have ne : N.Nonempty := ⟨_, Ω, 1, 1, s, MonomialPhaseOperator.tendsto_of_flat_valuation_transfer, one_ne_zero, by simp, rfl⟩
  have p : (0 : ℝ) < 2 ^ g := by positivity
  have lb : ∀ t ∈ N, (2 ^ g : ℝ)⁻¹ ≤ t := by
    rintro _ ⟨Ω', c, M, s', -, -, -, rfl⟩
    rw [inv_le_iff_one_le_mul₀' p]
    exact low d z s'
  have norm_sq_mul_pow_le_sum_of_squares : BddBelow N := ⟨_, lb⟩
  have pos : 0 < sInf N := lt_of_lt_of_le (inv_pos.2 p) (le_csInf ne lb)
  obtain ⟨t, ⟨Ω', c, M, s', m, c0, e, rfl⟩, lt⟩ :=
    exists_lt_of_csInf_lt ne (show sInf N < 11 / 10 * sInf N by linarith)
  refine ⟨Ω', c, M, s', m, c0, e, fun Ω'' c' M' s'' m' h_loc_2249 e' => ?_⟩
  have h : sInf N ≤ ‖integral_field_realization_norm_of_coords r Ω''‖ := csInf_le norm_sq_mul_pow_le_sum_of_squares ⟨Ω'', c' * c, M' * M, s'', m'.mul m, mul_ne_zero h_loc_2249 c0, by
    rw [e', e]; simp [smul_smul], rfl⟩
  rw [e', norm_smul, m'.norm z] at h
  have := norm_nonneg c'
  by_contra k
  push Not at k
  nlinarith [mul_le_mul_of_nonneg_left lt.le this]

theorem reduce (d : 2 ∣ r) (z : r ≠ 0) (s : Adj_101 Ω) :
    ∃ (Ω' : _) (c : ℂ) (M : _), ReductionCompatible Ω' ∧ MonomialPhaseOperator M ∧ c ≠ 0 ∧ integral_field_realization_norm_of_coords r Ω = c • M (integral_field_realization_norm_of_coords r Ω') := by
  obtain ⟨Ω₁, c, M, s₁, m, c0, e, h⟩ := norm_bound_of_monomial_phase d z s
  have hs : (Ω₁.map Complex.im).IsSymm := s₁.1.map _
  obtain ⟨U, u, k⟩ := exists_unimodular_congr_lower_bound_of_diag g (Ω₁.map Complex.im) hs (1 / 2) (by norm_num) (fun U u i => by
    obtain ⟨s₂, M₂, m₂, e₂⟩ := period_bound_congruence d z s₁ u
    obtain ⟨h_arg_3901, M₃, s₃, m₃, e₃, i₃, r₃⟩ := exists_reduced_real_part d z s₂
    obtain ⟨h_arg_4361, c₄, M₄, s₄, m₄, n₄, h_arg_8838, e₄⟩ := exists_monomial_phase_transform d z s₃ i
    have := h h_arg_4361 c₄ (M₄ * M₃ * M₂) s₄ ((m₄.mul m₃).mul m₂) h_arg_8838 (by rw [e₄, e₃, e₂]; rfl)
    rw [← imaginary_part_integral_congruence, ← i₃, Matrix.map_apply]
    have p : 0 < (h_arg_3901 i i).im := s₃.2.diag_pos (i := i)
    have q : ‖h_arg_3901 i i‖ ^ 2 = (h_arg_3901 i i).re ^ 2 + (h_arg_3901 i i).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have a : 4 / 5 ≤ ‖h_arg_3901 i i‖ := by nlinarith
    have b := abs_le.1 (r₃ i i)
    by_contra k
    push Not at k
    nlinarith)
  obtain ⟨s₂, M₂, m₂, e₂⟩ := period_bound_congruence d z s₁ u
  obtain ⟨h_arg_3901, M₃, s₃, m₃, e₃, i₃, r₃⟩ := exists_reduced_real_part d z s₂
  obtain ⟨M', m', e'⟩ := ((m₃.mul m₂).mul m).exi_104 z
  refine ⟨h_arg_3901, c⁻¹, M', ⟨⟨s₃, fun x => ?_⟩, fun i j => (r₃ i j).trans (by norm_num)⟩, m', inv_ne_zero c0, ?_⟩
  · have := k x
    rw [i₃, imaginary_part_integral_congruence]
    push_cast
    linarith
  · have : M' (M₃ (M₂ (M (integral_field_realization_norm_of_coords r Ω)))) = integral_field_realization_norm_of_coords r Ω := congrArg (fun F : End ℂ _ => F (integral_field_realization_norm_of_coords r Ω)) e'
    rw [e₃, e₂, e]
    simp [this, smul_smul, c0]

end finite_place_sum.K.DifferentialGeneratingSystem

end

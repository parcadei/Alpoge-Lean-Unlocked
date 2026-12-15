import P.ExistsCommonNumberField_M43381
import P.IntegralFrameRootEstimate_M66835
import P.ExistsPolynomialRelationOnCone_M77659
import P.PlaneInterpolationBound_M64908

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex MeasureTheory Relation

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem one_le_automorphic_norm_bound (h : Adj_101 Ω) {t : ℝ} (k : ∀ a, ‖EvenAutomorphicFunctionConditions Ω a‖ ≤ t) : 1 ≤ t := by
  have e := AnalyticDifferentials.period_quadratic_form_identity h 0
  have z : AnalyticDifferentials.exists_bounded_integer_scaling (0 : Fin g → ℤ) = 0 := funext fun i => by simp [AnalyticDifferentials.exists_bounded_integer_scaling]
  simp only [AnalyticDifferentials.co, AnalyticDifferentials.valuation_estimate_zero, z, zero_dotProduct, mul_zero, add_zero, neg_zero, AnalyticDifferentials.ex_zero_2, one_mul] at e
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := AnalyticDifferentials.mem_of_coordinate_extension 0) (f := fun x => EvenAutomorphicFunctionConditions Ω (0, x))
    (by simp [AnalyticDifferentials.compact_chart_density_gluing]) fun x _ => k _
  rw [e] at this
  simpa [measureReal_def, AnalyticDifferentials.compact_chart_density_gluing] using this

theorem exists_automorphic_norm_bound (h : Adj_101 Ω) : ∃ t : ℝ, ∀ a, ‖EvenAutomorphicFunctionConditions Ω a‖ ≤ t := by
  obtain ⟨K, k⟩ := exists_refining_valuation_subring h.2
  simp only [← glued_value_none h.1, glued_residue_eq_plane_coordinates]
  exact ⟨_, fun a => k.norm_theta_summand_le (analytic_weight_option none) a (m := 0) fun l => by
    simpa [period_quadratic_value] using h.2.posSemidef.dotProduct_mulVec_nonneg _⟩

theorem exists_planar_distance_representation (h : Adj_101 Ω) : ∃ W, ReflTransGen SiegelGeneratorStep Ω W ∧ Adj_101 W ∧ (∀ i j, |(W i j).re| ≤ 1 / 2) ∧
    ReducedQuadraticFormBounds (W.map im) ∧ ∀ c, ∃ a, ‖EvenAutomorphicFunctionConditions W c‖ = ‖EvenAutomorphicFunctionConditions Ω a‖ := by
  obtain ⟨U, hU⟩ := exists_unimodular_reduction_of_pos_def h.2
  have u : IsUnit (U : Matrix (Fin g) (Fin g) ℤ).det := (isUnit_iff_isUnit_det _).1 U.isUnit
  have s₁ := SiegelGeneratorStep.rotate Ω _ u
  have n₁ := exists_norm_eq_of_congruence h _ u
  have e : unimodular_transform U (Ω.map im) = ((((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω *
      (U : Matrix (Fin g) (Fin g) ℤ).map (↑) : Matrix _ _ ℂ)).map im := by
    ext i j
    simp [unimodular_transform, mul_apply]
  rw [e] at hU
  generalize (((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω * (U : Matrix (Fin g) (Fin g) ℤ).map (↑) :
    Matrix _ _ ℂ) = W at s₁ n₁ hU
  have h₁ := s₁.exi_130 h
  have hS : (of fun i j => -round (W i j).re).IsSymm := IsSymm.ext fun i j => by simp [h₁.1.apply]
  have s₂ := SiegelGeneratorStep.translate W _ hS
  refine ⟨_, (ReflTransGen.single s₁).tail s₂, s₂.exi_130 h₁, fun i j => ?_, ?_, fun c => ?_⟩
  · simpa [← sub_eq_add_neg] using abs_sub_round (W i j).re
  · convert hU using 1
    ext i j
    simp
  · obtain ⟨a, ha⟩ := exists_norm_eq_of_translate h₁ _ hS c
    exact (n₁ a).imp fun _ => ha.trans

theorem integral_scaling_avoid_primes (h : Adj_101 Ω) : ∃ W, Med_100 W ∧ ReflTransGen SiegelGeneratorStep Ω W := by
  obtain ⟨t, ht⟩ := exists_automorphic_norm_bound h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * t ^ 4) (one_lt_two (α := ℝ))
  replace hk : ∀ a, 2 * ‖EvenAutomorphicFunctionConditions Ω a‖ ^ 4 ≤ 2 ^ k := fun a => le_trans (by gcongr; exact ht a) hk.le
  clear ht
  induction k generalizing Ω with
  | zero =>
    have := one_le_automorphic_norm_bound h (t := 9 / 10) fun a =>
      le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) (by linarith [hk a])
    norm_num at this
  | succ k ih =>
    obtain ⟨W, s, hW, re, torsion_points_modular_matrix_property, n⟩ := exists_planar_distance_representation h
    by_cases d : ∀ i, 1 / 2 ≤ (W i i).im
    · exact ⟨W, ⟨hW.1, re, d, torsion_points_modular_matrix_property⟩, s⟩
    obtain ⟨i, d⟩ := not_forall.1 d
    obtain ⟨W', r, s'⟩ := ih ((SiegelGeneratorStep.invert W i).exi_130 hW) fun c => by
      obtain ⟨a, ha⟩ := norm_sq_partial_inversion hW i c
      obtain ⟨b, hb⟩ := n a
      have small : ‖W i i‖ ^ 2 ≤ 1 / 2 := by
        rw [Complex.sq_norm, normSq_apply]
        nlinarith [abs_le.1 (re i i), diagonal_imaginary_part_positive hW i]
      have := hk b
      rw [show ‖EvenAutomorphicFunctionConditions (period_matrix_first_pivot_transform i W) c‖ ^ 4 = ‖W i i‖ ^ 2 * ‖EvenAutomorphicFunctionConditions Ω b‖ ^ 4 by
        rw [show 4 = 2 * 2 from rfl, pow_mul, ha, hb, mul_pow, ← pow_mul]]
      nlinarith [pow_nonneg (norm_nonneg (EvenAutomorphicFunctionConditions Ω b)) 4, pow_succ (2 : ℝ) k]
    exact ⟨W', r, (s.tail (SiegelGeneratorStep.invert W i)).trans s'⟩

end NumberFieldEmbeddings_1

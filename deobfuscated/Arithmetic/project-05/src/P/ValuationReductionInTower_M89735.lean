import P.ExistsPolynomialRelationOnCone_M01928
import P.FiveLeOfMatrixBound_M58495

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem derivation_tuple_condition_holds : derivation_tuple_condition := by
  intro g R Ω hR h a j
  have maximal_valuation_difference : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR.bot_lt
  obtain ⟨s, b⟩ := lattice_exp_summable_and_bound (t := 2 / R) (by positivity) a.1
  refine (tsum_of_norm_bounded (s.mul_left (R * Real.exp g)).hasSum fun l => ?_).trans ?_
  · change ‖j.elim 1 (exists_uniform_model_threshold a l) * term Ω a l‖ ≤ _
    have q := h fun i => l i + a.1 i
    have e : ∀ i, exists_uniform_model_threshold a l i = ((l i + a.1 i : ℝ) : ℂ) := fun i => by simp [exists_uniform_model_threshold]
    simp only [add_comm (a.1 _)]
    rw [norm_mul, norm_theta_term_2]
    obtain ⟨x, hx⟩ : ∃ x : Fin g → ℝ, ∀ i, l i + a.1 i = x i := ⟨_, fun _ => rfl⟩
    simp only [hx] at q e ⊢
    have n : 0 ≤ 1 / R * ∑ i, |x i| := by positivity
    have w : ‖j.elim 1 (exists_uniform_model_threshold a l)‖ ≤ R * Real.exp (1 / R * ∑ i, |x i|) := by
      cases j with
      | none => exact norm_one.trans_le (one_le_mul_of_one_le_of_one_le maximal_valuation_difference (Real.one_le_exp n))
      | some i =>
        rw [Option.elim_some, e, norm_real, Real.norm_eq_abs, ← inv_mul_le_iff₀ (by
          positivity), inv_eq_one_div]
        refine .trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
        gcongr
        exact Finset.single_le_sum (fun i _ => abs_nonneg (x i)) (Finset.mem_univ i)
    have d : ∑ i, |x i| - g * (1 / 4) ≤ x ⬝ᵥ x := by
      simpa [dotProduct] using Finset.sum_le_sum (s := .univ) fun i _ =>
        show |x i| - 1 / 4 ≤ x i * x i by
        nlinarith [sq_nonneg (|x i| - 1 / 2), abs_mul_abs_self (x i)]
    have z : 0 ≤ 1 / R * (x ⬝ᵥ x) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    have u : 1 / R * (g : ℝ) ≤ g :=
      mul_le_of_le_one_left g.cast_nonneg (div_le_one_of_le₀ maximal_valuation_difference (by positivity))
    refine (mul_le_mul_of_nonneg_right w (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, div_eq_mul_one_div 2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) R.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left d (by
      positivity : (0 : ℝ) ≤ 1 / R), g.cast_nonneg (α := ℝ),
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le (z.trans q)]
  · rw [tsum_mul_left, pow_succ']
    rw [div_div_cancel₀ two_ne_zero, Fintype.card_fin] at b
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
    rw [← Real.exp_one_pow, mul_assoc, ← mul_pow]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity)
      (by nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]) g) (by positivity) (by positivity)

theorem Med_100.theta_norm_exponential_decay (h : Med_100 Ω) {a : period_coordinate_space (Fin g)}
    (ha : congruent_mod_valuation 2 a (torsion_card_le_degree_pow 4 (1, 0))) :
    ‖theta_value_1 Ω a‖ ≤ 12 ^ (2 * (g + 1).factorial * g) *
      Real.exp (-(Real.pi / (32 * (g + 1).factorial) * period_matrix_bound Ω)) := by
  obtain ⟨k, hk⟩ := ha
  have := h.exists_field_extension_of_integral.norm_theta_summand_le (analytic_weight_option none) a fun l => h.period_quadratic_value_lower_bound fun i => by
    have e := congrFun (congrArg Prod.fst hk) i
    simp only [torsion_card_le_degree_pow, period_lattice_vector, Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.one_apply,
      Int.cast_one, Nat.cast_ofNat] at e
    rcases le_or_gt 0 (k.1 i + 2 * l i) with c | c
    · have : (0 : ℝ) ≤ k.1 i + 2 * l i := by exact_mod_cast c
      exact le_abs.2 (.inl (by linarith))
    · have : (k.1 i + 2 * l i : ℝ) + 1 ≤ 0 := by exact_mod_cast c
      exact le_abs.2 (.inr (by linarith))
  rw [← period_coordinate_eq_plane_coordinate, period_coordinate_none_1 h.symm, Fintype.card_fin] at this
  convert this using 4
  ring

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex MeasureTheory Relation

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem one_le_theta_bound (h : is_period_matrix Ω) {t : ℝ} (k : ∀ a,
    ‖theta_value_1 Ω a‖ ≤ t) :
    1 ≤ t := by
  have e := theta_term_at_zero_1 h 0
  have z : complex_lattice_vector (0 : Fin g → ℤ) = 0 := funext fun i => by simp [complex_lattice_vector]
  simp only [period_fourier_coefficient, complexify_zero_2, z, zero_dotProduct, mul_zero, add_zero,
    neg_zero, complex_phase_zero, one_mul] at e
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := coordinate_box 0) (f := fun x =>
    theta_value_1 Ω (0, x))
    (by simp [volume_coordinate_box]) fun x _ => k _
  rw [e] at this
  simpa [measureReal_def, volume_coordinate_box] using this

private theorem exists_uniform_theta_bound (h : is_period_matrix Ω) :
    ∃ t : ℝ, ∀ a, ‖theta_value_1 Ω a‖ ≤ t := by
  obtain ⟨K, k⟩ := exists_refining_valuation_subring h.2
  simp only [← period_coordinate_none_1 h.1, period_coordinate_eq_plane_coordinate]
  exact ⟨_, fun a => k.norm_theta_summand_le (analytic_weight_option none) a (m := 0) fun l => by
    simpa [period_quadratic_value] using h.2.posSemidef.dotProduct_mulVec_nonneg _⟩

theorem exists_planar_distance_representation (h : is_period_matrix Ω) :
    ∃ W, ReflTransGen SiegelGeneratorStep Ω W ∧ is_period_matrix W ∧ (∀ i j, |(W i j).re| ≤ 1 / 2) ∧
    ReducedQuadraticFormBounds (W.map im) ∧ ∀ c, ∃ a, ‖theta_value_1 W c‖ = ‖theta_value_1 Ω a‖ := by
  obtain ⟨U, hU⟩ := exists_unimodular_reduction_of_pos_def h.2
  have u : IsUnit (U : Matrix (Fin g) (Fin g) ℤ).det := (isUnit_iff_isUnit_det _).1 U.isUnit
  have s₁ := SiegelGeneratorStep.rotate Ω _ u
  have n₁ := theta_norm_congruence h _ u
  have e : unimodular_transform U (Ω.map im) = ((((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω *
      (U : Matrix (Fin g) (Fin g) ℤ).map (↑) : Matrix _ _ ℂ)).map im := by
    ext i j
    simp [unimodular_transform, mul_apply]
  rw [e] at hU
  generalize (((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω * (U : Matrix (Fin g) (Fin g) ℤ).map
    (↑) :
    Matrix _ _ ℂ) = W at s₁ n₁ hU
  have h₁ := s₁.exi_130 h
  have hS : (of fun i j => -round (W i j).re).IsSymm := IsSymm.ext fun i j => by simp [h₁.1.apply]
  have s₂ := SiegelGeneratorStep.translate W _ hS
  refine ⟨_, (ReflTransGen.single s₁).tail s₂, s₂.exi_130 h₁, fun i j => ?_, ?_, fun c => ?_⟩
  · simpa [← sub_eq_add_neg] using abs_sub_round (W i j).re
  · convert hU using 1
    ext i j
    simp
  · obtain ⟨a, ha⟩ := theta_norm_add_integral_matrix h₁ _ hS c
    exact (n₁ a).imp fun _ => ha.trans

theorem integral_scaling_avoid_primes (h : is_period_matrix Ω) : ∃ W, Med_100 W ∧ ReflTransGen SiegelGeneratorStep Ω W := by
  obtain ⟨t, ht⟩ := exists_uniform_theta_bound h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * t ^ 4) (one_lt_two (α := ℝ))
  replace hk : ∀ a, 2 * ‖theta_value_1 Ω a‖ ^ 4 ≤ 2 ^ k :=
    fun a => le_trans (by gcongr; exact ht a) hk.le
  clear ht
  induction k generalizing Ω with
  | zero =>
    have := one_le_theta_bound h (t := 9 / 10) fun a =>
      le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) (by linarith [hk a])
    norm_num at this
  | succ k ih =>
    obtain ⟨W, s, hW, re, torsion_points_modular_matrix_property, n⟩ := exists_planar_distance_representation h
    by_cases d : ∀ i, 1 / 2 ≤ (W i i).im
    · exact ⟨W, ⟨hW.1, re, d, torsion_points_modular_matrix_property⟩, s⟩
    obtain ⟨i, d⟩ := not_forall.1 d
    obtain ⟨W', r, s'⟩ := ih ((SiegelGeneratorStep.invert W i).exi_130 hW) fun c => by
      obtain ⟨a, ha⟩ := theta_norm_transform_sq hW i c
      obtain ⟨b, hb⟩ := n a
      have small : ‖W i i‖ ^ 2 ≤ 1 / 2 := by
        rw [Complex.sq_norm, normSq_apply]
        nlinarith [abs_le.1 (re i i), diagonal_imaginary_part_positive hW i]
      have := hk b
      rw [show ‖theta_value_1 (period_matrix_first_pivot_transform i W) c‖ ^ 4 = ‖W i i‖ ^ 2 * ‖theta_value_1 Ω b‖ ^ 4 by
        rw [show 4 = 2 * 2 from rfl, pow_mul, ha, hb, mul_pow, ← pow_mul]]
      nlinarith [pow_nonneg (norm_nonneg (theta_value_1 Ω b)) 4, pow_succ (2 : ℝ) k]
    exact ⟨W', r, (s.tail (SiegelGeneratorStep.invert W i)).trans s'⟩

end NumberFieldEmbeddings_1

end

namespace NumberFieldEmbeddings_1

open Matrix Complex

theorem matrix_dimension_error_lt (g : ℕ) :
    4 ^ Fintype.card (Fin g) * (4 * Real.pi * (g + 1) * g ^ 2 / (matrix_dimension_bound_1 g : ℝ) ^ 2) <
    Real.pi / (32 * (g + 1).factorial) := by
  have k : (g + 1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.self_le_factorial (g + 1)
  have e : (matrix_dimension_bound_1 g : ℝ) ^ 2 = 4 ^ g * (256 * (g + 2) ^ 2 * (g + 1).factorial ^ 2) := by
    rw [matrix_dimension_bound_1, Nat.factorial_succ (g + 1), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    push_cast
    ring
  have p := Real.pi_pos
  rw [e, Fintype.card_fin, ← mul_div_assoc, mul_div_mul_left _ _ (by
    positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  generalize ((g + 1).factorial : ℝ) = K at k
  have symmetric_shear_conjugation : (0 : ℝ) ≤ g := by positivity
  have K0 : 0 < K := by linarith
  calc 4 * Real.pi * (g + 1) * g ^ 2 * (32 * K) ≤ 4 * Real.pi * K * (g + 2) ^ 2 * (32 * K) := by
        gcongr
        linarith
    _ < _ := by nlinarith [show 0 < Real.pi * ((g + 2) ^ 2 * K ^ 2) by positivity]

theorem reduced_period_matrix_domain (g : ℕ) : MatrixReductionDomain (matrix_dimension_bound_1 g) (4 * (g + 1).factorial)
    {Ω : Matrix (Fin g) (Fin g) ℂ | Med_100 Ω} := by
  have tr (Ω : Matrix (Fin g) (Fin g) ℂ) : Ω.trace.im = period_matrix_bound Ω := by simp [trace, period_matrix_bound]
  refine ⟨fun Ω h => h.exi_130, fun Ω h => integral_scaling_avoid_primes h, fun Ω h x => ?_, fun r =>
    ⟨_, is_compact_bounded_period_matrices g r, fun Ω h => h.1.exi_130, fun Ω h k => ⟨h, tr Ω ▸ k⟩⟩,
    fun Ω h => h.exists_theta_norm_ge_half_1 le_rfl, ⟨1 / (2 * (matrix_dimension_bound_1 g : ℝ) ^ g), _, _, _, ?_,
      matrix_dimension_error_lt g, fun Ω h => ⟨fun a => ?_, torsion_card_le_degree_pow 4 (1, 0), ⟨_, sub_zero _⟩,
        fun a ha => (h.theta_norm_exponential_decay ha).trans_eq (by rw [tr, ← neg_mul])⟩⟩,
    fun Ω h c Z int_109 k => h.period_variation_of_differentiability le_rfl int_109 k⟩
  · have := h.exists_field_extension_of_integral x
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    simp only [period_quadratic_value, sq] at this
    push_cast at this ⊢
    rw [dotProduct]
    linarith
  · unfold matrix_dimension_bound_1
    positivity
  · refine (h.period_matrix_norm_bound le_rfl a).imp fun I k => ?_
    rwa [tr, neg_mul, one_div, inv_mul_le_iff₀ (by unfold matrix_dimension_bound_1; positivity)]

theorem valuation_reduction_in_tower : ResidueFieldSpecialization :=
  ⟨matrix_dimension_bound_1, fun g => 4 * (g + 1).factorial, by
    unfold matrix_dimension_bound_1; fun_prop, by fun_prop, fun g =>
    ⟨by unfold matrix_dimension_bound_1; positivity, Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by
      omega)) _, by positivity,
      _, reduced_period_matrix_domain g⟩⟩

end NumberFieldEmbeddings_1

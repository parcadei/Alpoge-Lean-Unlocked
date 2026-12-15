module
public import P.IndependentRationalCombinations_M16479
public import P.ThetaConstantGrowthBound_M75633
public import P.NormRootLeMulNorm_M10353
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

private theorem aeval_theta_linear_combination {M : ℕ} (N : IndependentRationalCombinations g M) (x : complex_coordinate_domain g)
    (q : MvPolynomial (polynomial_grid g) ℂ) :
    (MvPolynomial.aeval (fun i => ∑ b, (N.coeff i b : ℂ) • theta_constant (g := g) M b) q).1 x =
      MvPolynomial.eval (fun i => (N.gram_form_eq_quadratic_of_sum i).1 x) q := by
  have h := congrArg (fun φ : MvPolynomial (polynomial_grid g) ℂ →ₐ[ℂ] ℂ => φ q)
    (MvPolynomial.comp_aeval (R := ℂ) (fun i => ∑ b, (N.coeff i b : ℂ) • theta_constant (g := g) M b)
      (holomorphic_subalgebra.value_1 x))
  simp only [AlgHom.comp_apply] at h
  change holomorphic_subalgebra.value_1 x _ = _
  rw [h, MvPolynomial.aeval_eq_eval₂Hom]
  rfl

theorem IndependentRationalCombinations.theta_constant_norm_le {M : ℕ} (N : IndependentRationalCombinations g M) : ∃ C : ℝ,
    ∀ x : complex_coordinate_domain g, ‖fun a => (theta_constant M a).1 x‖ ≤ C * ‖fun i => (N.gram_form_eq_quadratic_of_sum i).1 x‖ := by
  have hC : ∀ a, ∃ C : ℝ, ∀ x : complex_coordinate_domain g, ‖(theta_constant M a).1 x‖ ≤ C * ‖fun i => (N.gram_form_eq_quadratic_of_sum i).1 x‖ := by
    intro a
    obtain ⟨m, Q, -, hQ, heq⟩ := N.integral a
    obtain ⟨C, hC⟩ := norm_root_le_mul_norm m Q hQ
    refine ⟨C, fun x => hC _ _ ?_⟩
    have h := congrArg (holomorphic_subalgebra.value_1 x) heq
    simp only [map_add, map_sum, map_mul, map_pow, map_zero] at h
    simpa only [holomorphic_subalgebra.value_1, AlgHom.comp_apply, Subalgebra.coe_val, Pi.evalAlgHom_apply,
      ← aeval_theta_linear_combination N x] using h
  choose C hC using hC
  refine ⟨∑ a, max (C a) 0, fun x => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (hC a x).trans ?_
  gcongr
  exact (le_max_left _ _).trans (Finset.single_le_sum (f := fun a => max (C a) 0)
    (fun b _ => le_max_right _ _) (Finset.mem_univ a))

private def polynomial_growth_in_rational_combinations {M : ℕ} (N : IndependentRationalCombinations g M) (F : polynomial_index_space_1 g) : Prop :=
  ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ x : complex_coordinate_domain g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.gram_form_eq_quadratic_of_sum i).1 x‖) ^ D

private theorem one_le_one_add_norm {ι : Type*} [Fintype ι] (w : ι → ℂ) : 1 ≤ 1 + ‖w‖ :=
  le_add_of_nonneg_right (norm_nonneg w)

private theorem polynomial_growth_of_coordinates {M : ℕ} {N : IndependentRationalCombinations g M} {F : polynomial_index_space_1 g} {C : ℝ} {D E : ℕ}
    (hC : 0 ≤ C) (hDE : D ≤ E) (h : ∀ x : complex_coordinate_domain g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.gram_form_eq_quadratic_of_sum i).1 x‖) ^ D)
    (x : complex_coordinate_domain g) : ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.gram_form_eq_quadratic_of_sum i).1 x‖) ^ E :=
  (h x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_one_add_norm _) hDE) hC)

private theorem polynomial_growth_in_rational_combinations.add {M : ℕ} {N : IndependentRationalCombinations g M} {F G : polynomial_index_space_1 g}
    (hF : polynomial_growth_in_rational_combinations N F) (hG : polynomial_growth_in_rational_combinations N G) : polynomial_growth_in_rational_combinations N (F + G) := by
  obtain ⟨C, D, hC, hF⟩ := hF
  obtain ⟨C', D', hC', hG⟩ := hG
  refine ⟨C + C', max D D', add_nonneg hC hC', fun x => ?_⟩
  calc ‖(F + G).1 x‖ ≤ ‖F.1 x‖ + ‖G.1 x‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖fun i => (N.gram_form_eq_quadratic_of_sum i).1 x‖) ^ max D D' + C' * (1 + ‖fun i => (N.gram_form_eq_quadratic_of_sum i).1 x‖) ^ max D D' :=
      add_le_add (polynomial_growth_of_coordinates hC (le_max_left _ _) hF x) (polynomial_growth_of_coordinates hC' (le_max_right _ _) hG x)
    _ = _ := by ring

private theorem polynomial_growth_in_rational_combinations.mul {M : ℕ} {N : IndependentRationalCombinations g M} {F G : polynomial_index_space_1 g}
    (hF : polynomial_growth_in_rational_combinations N F) (hG : polynomial_growth_in_rational_combinations N G) : polynomial_growth_in_rational_combinations N (F * G) := by
  obtain ⟨C, D, hC, hF⟩ := hF
  obtain ⟨C', D', hC', hG⟩ := hG
  refine ⟨C * C', D + D', mul_nonneg hC hC', fun x => ?_⟩
  calc ‖(F * G).1 x‖ = ‖F.1 x‖ * ‖G.1 x‖ := norm_mul _ _
    _ ≤ (C * (1 + ‖fun i => (N.gram_form_eq_quadratic_of_sum i).1 x‖) ^ D) * (C' * (1 + ‖fun i => (N.gram_form_eq_quadratic_of_sum i).1 x‖) ^ D') :=
      mul_le_mul (hF x) (hG x) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem polynomial_index_algebra_map {M : ℕ} (N : IndependentRationalCombinations g M) (r : ℂ) :
    polynomial_growth_in_rational_combinations N (algebraMap ℂ (polynomial_index_space_1 g) r) :=
  ⟨‖r‖, 0, norm_nonneg r, fun x => by simp⟩

private theorem polynomial_index_condition_sum {M : ℕ} {N : IndependentRationalCombinations g M} (s : Finset ℕ) (G : ℕ → polynomial_index_space_1 g)
    (hG : ∀ d ∈ s, polynomial_growth_in_rational_combinations N (G d)) : polynomial_growth_in_rational_combinations N (∑ d ∈ s, G d) := by
  induction s using Finset.induction_on with
  | empty => simpa using polynomial_index_algebra_map N 0
  | insert d s hd ih =>
    rw [Finset.sum_insert hd]
    exact (hG d (Finset.mem_insert_self d s)).add (ih fun e he => hG e (Finset.mem_insert_of_mem he))

theorem IndependentRationalCombinations.exists_polynomial_growth_of_mem_period_algebra {M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) :
    ∀ (N : IndependentRationalCombinations g M) (F : polynomial_index_space_1 g), F ∈ bounded_period_subalgebra g M → ∃ (C : ℝ) (D : ℕ),
      ∀ x : complex_coordinate_domain g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.gram_form_eq_quadratic_of_sum i).1 x‖) ^ D := by
  intro N F hF
  obtain ⟨C₁, hC₁⟩ := N.theta_constant_norm_le
  have complex_function_pairing : ∀ (d : ℕ) (G : polynomial_index_space_1 g), G ∈ rational_polynomial_subalgebra g M → period_degree_condition d G → polynomial_growth_in_rational_combinations N G := by
    intro d G hG h_loc_19712
    obtain ⟨K, hK⟩ := theta_constant_growth_bound hL d G hG h_loc_19712
    refine ⟨max K 0 * max C₁ 0 ^ d, d, by positivity, fun x => ?_⟩
    have hθ : ‖fun a => (theta_constant M a).1 x‖ ≤ max C₁ 0 * (1 + ‖fun i => (N.gram_form_eq_quadratic_of_sum i).1 x‖) :=
      (hC₁ x).trans (mul_le_mul (le_max_left _ _) (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
        (le_max_right _ _))
    calc ‖G.1 x‖ ≤ K * ‖fun a => (theta_constant M a).1 x‖ ^ d := hK x
      _ ≤ max K 0 * ‖fun a => (theta_constant M a).1 x‖ ^ d := by gcongr; exact le_max_left _ _
      _ ≤ max K 0 * (max C₁ 0 * (1 + ‖fun i => (N.gram_form_eq_quadratic_of_sum i).1 x‖)) ^ d := by gcongr
      _ = _ := by rw [mul_pow, mul_assoc]
  have hP : polynomial_growth_in_rational_combinations N F := by
    refine Algebra.adjoin_induction (p := fun F _ => polynomial_growth_in_rational_combinations N F) (fun G hG => ?_)
      (polynomial_index_algebra_map N) (fun _ _ _ _ hF hG => hF.add hG) (fun _ _ _ _ hF hG => hF.mul hG) hF
    obtain ⟨D, G', hG', rfl⟩ := finite_level_condition_holds g M G hG
    exact polynomial_index_condition_sum _ _ fun d _ => complex_function_pairing d (G' d) (hG' d).1 (hG' d).2
  obtain ⟨C, D, -, hCD⟩ := hP
  exact ⟨C, D, hCD⟩

theorem IndependentRationalCombinations.exists_uniform_local_factor_bound (h : complex_matrix_condition) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : IndependentRationalCombinations g M) (F : polynomial_index_space_1 g), F ∈ bounded_period_subalgebra g M → ∃ (C : ℝ) (D : ℕ),
      ∀ x : complex_coordinate_domain g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.gram_form_eq_quadratic_of_sum i).1 x‖) ^ D := by
  obtain ⟨c, M₀, h_loc_3537⟩ := eventually_finite_size_of_matrix_condition h g
  exact ⟨M₀, fun M h_loc_10984 hM h4 N F hF => N.exists_polynomial_growth_of_mem_period_algebra (h_loc_3537 M h_loc_10984 hM h4) F hF⟩

end w_arith.AbelianHeights_1

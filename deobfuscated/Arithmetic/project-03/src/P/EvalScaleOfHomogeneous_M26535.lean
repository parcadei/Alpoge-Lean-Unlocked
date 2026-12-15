import P.DifferentiableThetaValue_M12865
import P.Core_M04962

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix w_arith.AbelianHeights_1 MvPolynomial

variable {g N k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {G : MvPolynomial (FiniteRelationWitnesses (Fin g) N) ℂ}

private theorem eval_scale_of_homogeneous (hG : G.IsHomogeneous k) (c : ℂ) (x : FiniteRelationWitnesses (Fin g) N → ℂ) :
    eval (fun b => c * x b) G = c ^ k * eval x G := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ b, d b = k := by
    rw [← hG (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

private theorem theta_value_transformation (h : Adj_101 Ω) (a : V (Fin g)) (b : FiniteRelationWitnesses (Fin g) N) :
    complex_relation_coefficient b * trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) a = ex (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a) * the_102 N Ω (eve_101 Ω a) b := by
  have e := congrFun (orbit_term_inr (P := (Ω, eve_101 Ω a)) h b) (.inl (.inl true))
  simp only [theta_value_derivative_vector, matrix_polynomial_eval, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, theta_summand_1,
    quadratic_feature_vector, one_mul] at e
  rw [e, theta_term_translation h.1, ← mul_assoc, ← mul_assoc, mul_comm (ex _) (complex_relation_coefficient b)]

private noncomputable def theta_function_coefficient (N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (a : V (Fin g)) : ℂ :=
  ex (((k * N ^ 2 : ℕ) : ℝ) * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)) * f ((N : ℂ) • eve_101 Ω a)

private theorem automorphic_norm_scaling_2 (h : Adj_101 Ω) (hG : G.IsHomogeneous k) (a : V (Fin g)) :
    theta_function_coefficient N k Ω (fun z => eval (theta_coordinates N Ω z) G) a =
      eval (fun b => complex_relation_coefficient b * trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) ((N : ℝ) • a)) G := by
  simp only [theta_value_transformation h]
  rw [eval_scale_of_homogeneous hG, theta_function_coefficient, ex, ex, ← Complex.exp_nat_mul]
  simp only [scale_estimate_real_smul, Prod.smul_fst, valuation_estimate_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  congr 2
  ring

private theorem theta_eval_derivative (h : Adj_101 Ω) (G : MvPolynomial (FiniteRelationWitnesses (Fin g) N) ℂ) :
    DifferentiablePointGerm Ω (k * N ^ 2 : ℕ) (theta_function_coefficient N k Ω fun z => eval (theta_coordinates N Ω z) G) := by
  refine ⟨fun z => eval (theta_coordinates N Ω ((N : ℂ) • z)) G, ?_, fun a => rfl⟩
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p b hp =>
    simp only [map_mul, eval_X]
    exact hp.fun_mul ((differentiable_theta_value h b).comp (differentiable_id.const_smul (N : ℂ)))

private theorem theta_eval_translation_sign (h : Adj_101 Ω) (hG : G.IsHomogeneous k) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    trdeg_of_independent_coordinate_polynomials (k * N ^ 2 : ℕ) (exists_kernel_vector_or_bounded_multiplier l) (theta_function_coefficient N k Ω fun z => eval (theta_coordinates N Ω z) G) =
      (-1 : ℂ) ^ ((k * N ^ 2 : ℕ) * (l.1 ⬝ᵥ l.2)) •
        theta_function_coefficient N k Ω fun z => eval (theta_coordinates N Ω z) G := by
  funext a
  have shift (b : FiniteRelationWitnesses (Fin g) N) : complex_relation_coefficient b * trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) ((N : ℝ) • (a + exists_kernel_vector_or_bounded_multiplier l)) =
      ex ((N ^ 2 * (l.1 ⬝ᵥ l.2) : ℤ) - N ^ 2 * (sym (exists_kernel_vector_or_bounded_multiplier l) a : ℝ)) *
        (complex_relation_coefficient b * trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) ((N : ℝ) • a)) := by
    obtain ⟨u, hu⟩ := AdjointGeneratingTriple.invariant_siegel_family_comparison_2 b
    have e := automorphic_lattice_translate h (field_range_le_of_ratios_generate b) ((N : ℝ) • a) ((N : ℤ) • l)
    rw [AdjointGeneratingTriple.period_pair_smul_1, Int.cast_natCast, AdjointGeneratingTriple.sym_smul_right_2 (field_range_le_of_ratios_generate b), ← AdjointGeneratingTriple.sym_smul_left (field_range_le_of_ratios_generate b), hu, AdjointGeneratingTriple.sym_lattice_embedding,
      ← AdjointGeneratingTriple.quadratic_exp_invariant_int_shift] at e
    rw [smul_add, e, ← AdjointGeneratingTriple.determinant_product_equations_add, ← AdjointGeneratingTriple.determinant_product_equations_add, mul_left_comm]
    congr 1
    refine AdjointGeneratingTriple.ex_eq_of_sub_even (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1) ?_
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul, AdjointGeneratingTriple.sym_smul_left,
      AdjointGeneratingTriple.sym_smul_right_2]
    push_cast
    ring
  rw [trdeg_of_independent_coordinate_polynomials, Pi.smul_apply, automorphic_norm_scaling_2 h hG, automorphic_norm_scaling_2 h hG, funext shift, eval_scale_of_homogeneous hG, ← mul_assoc,
    ← AdjointGeneratingTriple.quadratic_exp_invariant_int_shift, smul_eq_mul, ex, ex, ex, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem theta_polynomial_condition_1 : model_measure_condition := by
  intro g N k τ hN hk h
  refine Module.finrank_le_of_rank_le (rank_le fun s hs => ?_)
  have form (f : s) : ∃ G : MvPolynomial (FiniteRelationWitnesses (Fin g) N) ℂ, G.IsHomogeneous k ∧
      f.1.1 = fun z => eval (theta_coordinates N τ z) G := by
    refine Submodule.span_induction (fun _ hf => hf) ⟨0, isHomogeneous_zero _ _ _, by ext; simp⟩ ?_ ?_ f.1.2
    · rintro _ _ - - ⟨G, hG, rfl⟩ ⟨G', hG', rfl⟩
      exact ⟨G + G', hG.add hG', by ext; simp⟩
    · rintro c _ - ⟨G, hG, rfl⟩
      exact ⟨C c * G, by simpa using (isHomogeneous_C _ c).mul hG, by ext; simp⟩
  choose G hG e using form
  have bound := Adj_101.independent_germ_family_bound h (k := k * N ^ 2) (by positivity) (F := fun f : s => theta_function_coefficient N k τ f.1.1)
    (fun f => by rw [e]; exact theta_eval_derivative h _) (fun f l => by rw [e]; exact theta_eval_translation_sign h (hG f) l) ?_
  · simpa using bound
  rw [Fintype.linearIndependent_iff] at hs ⊢
  refine fun c hc => hs c (Subtype.ext (funext fun z => ?_))
  obtain ⟨P, hP⟩ := Adj_101.exists_continuous_linear_equiv_uniformization h
  obtain ⟨a, ha⟩ := P.surjective ((N : ℂ)⁻¹ • z)
  have e₁ := congrFun hc a
  rw [hP] at ha
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, theta_function_coefficient, ha, Pi.zero_apply,
    smul_inv_smul₀ (Nat.cast_ne_zero.2 hN.ne' : (N : ℂ) ≠ 0), mul_left_comm (c _), ← Finset.mul_sum] at e₁
  simpa using (mul_eq_zero.1 e₁).resolve_left (ex_ne_zero_2 _)

end NumberFieldEmbeddings_1

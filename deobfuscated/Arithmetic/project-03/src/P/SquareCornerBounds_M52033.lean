module
public import P.DerivationNeZeroOfTranscendental_M98546

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}
variable [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility]

omit [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] in
variable (R) in
structure SquareCornerBounds (t : L) (P : PadicComplexValuation k L) (Q : PadicComplexValuation analytic_growth_bound_of_local_estimates ArithmeticCompatibility) : Prop where
  le_one : P.1 t ≤ 1
  eval_mem_weight_filtration : P.ev t ∈ R.base_valuation_subring
  residue_factor_le_one : Q.1 (R.exists_surjective_residue_map_1 t) ≤ 1
  residue_eval_compat : ∀ f ∈ valuation_subalgebra k t, f ∈ R.W → Q.ev (R.exists_surjective_residue_map_1 f) = R.constant_growth_data (P.ev f)

variable {t : L}

theorem DegreePreservingParameter.integral_polynomial_extension_lemma (ht : R.DegreePreservingParameter t) (hg : prime_matrix_condition_of_siegel_geometry k L = prime_matrix_condition_of_siegel_geometry analytic_growth_bound_of_local_estimates ArithmeticCompatibility) {P : PadicComplexValuation k L}
    (hP : P.1 t ≤ 1) (wed_100 : P.ev t ∈ R.base_valuation_subring) : ∃ Q, R.SquareCornerBounds t P Q := by
  have htA : R.exists_surjective_residue_map_1 t ∈ valuation_subalgebra analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t) := local_profiles_le_one.2 fun _ h => h
  have exi_115 : ∀ f ∈ valuation_subalgebra k t, f ∈ R.W → f - algebraMap k L (P.ev f) ∈ valuation_subalgebra k t ∧
      f - algebraMap k L (P.ev f) ∈ R.W ∧
      R.exists_surjective_residue_map_1 (f - algebraMap k L (P.ev f)) = R.exists_surjective_residue_map_1 f - algebraMap analytic_growth_bound_of_local_estimates ArithmeticCompatibility (R.constant_growth_data (P.ev f)) ∧
      R.induced_real_valuation (algebraMap k L (P.ev (f - algebraMap k L (P.ev f)))) < 1 := by
    intro f hf h_mem_1994
    have he := ht.eval_mem_weight_filtration hf h_mem_1994 hP wed_100
    refine ⟨sub_mem hf (Subalgebra.algebraMap_mem _ _), sub_mem h_mem_1994 he, by
      rw [residue_factorization_sub h_mem_1994 he, constant_growth_compatible], ?_⟩
    rw [P.eval_eq_quadratic_remainder (a := 0) (by simpa using P.from_spec_eval_of_is_affine_open (hf P hP))]
    simp
  let I : Ideal (valuation_subalgebra analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t)) :=
    { carrier := {b | ∃ f ∈ valuation_subalgebra k t, f ∈ R.W ∧ R.exists_surjective_residue_map_1 f = b ∧
        R.induced_real_valuation (algebraMap k L (P.ev f)) < 1}
      add_mem' := by
        rintro a b ⟨f, hf, h_mem_1994, period_pairing_add_left_1, hfv⟩ ⟨g, hg', h_mem_530, hgb, h_loc_6259⟩
        refine ⟨f + g, add_mem hf hg', add_mem h_mem_1994 h_mem_530, by
          rw [residue_factorization_add h_mem_1994 h_mem_530, period_pairing_add_left_1, hgb, Subalgebra.coe_add], ?_⟩
        rw [P.ev_add (hf P hP) (hg' P hP), map_add]
        exact R.induced_real_valuation.map_add_lt hfv h_loc_6259
      zero_mem' := ⟨0, zero_mem _, zero_mem _, by simp, by
        rw [P.eval_eq_quadratic_remainder (a := 0) (by simp)]
        simp⟩
      smul_mem' := by
        rintro c b ⟨f, hf, h_mem_1994, hfb, hfv⟩
        obtain ⟨g, hg', h_mem_530, mem_bot_of_is_algebraic⟩ := ht.exists_valuation_subalgebra_lift hg c.2
        have has_independent_restrictions := ht.eval_mem_weight_filtration hg' h_mem_530 hP wed_100
        refine ⟨g * f, mul_mem hg' hf, mul_mem h_mem_530 h_mem_1994, by
          rw [reduction_mul_of_le_one h_mem_530 h_mem_1994, mem_bot_of_is_algebraic, hfb, smul_eq_mul, Subalgebra.coe_mul], ?_⟩
        rw [P.ev_mul_congr (hg' P hP) (hf P hP), map_mul, map_mul]
        exact (mul_le_of_le_one_left' (mem_iff_valuation_le_one.1 has_independent_restrictions)).trans_lt hfv }
  have h0 : I ≠ ⊥ := by
    refine (Submodule.ne_bot_iff I).2 ⟨⟨R.exists_surjective_residue_map_1 t - algebraMap analytic_growth_bound_of_local_estimates ArithmeticCompatibility (R.constant_growth_data (P.ev t)),
      sub_mem htA (Subalgebra.algebraMap_mem _ _)⟩, ?_, fun e => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := exi_115 t (local_profiles_le_one.2 fun _ h => h) ht.mem
      exact ⟨_, h1, h2, h3, h4⟩
    · have e' : R.exists_surjective_residue_map_1 t = algebraMap analytic_growth_bound_of_local_estimates ArithmeticCompatibility (R.constant_growth_data (P.ev t)) :=
        sub_eq_zero.1 (congrArg Subtype.val e)
      exact ht.transcendental (e' ▸ isAlgebraic_algebraMap _)
  have h1 : I ≠ ⊤ := by
    refine (Ideal.ne_top_iff_one I).2 fun ⟨f, hf, h_mem_1994, hf1, hfv⟩ => ?_
    have h_mem_530 : f - 1 ∈ R.W := sub_mem h_mem_1994 (one_mem _)
    have h_loc_6259 : R.induced_real_valuation (f - 1) < 1 := by
      rw [← residue_eq_zero_iff_val_lt_one h_mem_530, residue_factorization_sub h_mem_1994 (one_mem _), hf1]
      simp
    rcases eq_or_ne (f - 1) 0 with h | h
    · rw [sub_eq_zero.1 h, P.eval_eq_quadratic_remainder (a := 1) (by simp), map_one, map_one] at hfv
      exact lt_irrefl _ hfv
    obtain ⟨c, hc⟩ := ht.exists_smul_valuation_eq_one h
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have h_loc_17032 : c • (f - 1) ∈ R.W := mem_iff_valuation_le_one.2 hc.le
    have h_loc_24499 : c • (f - 1) ∈ valuation_subalgebra k t := Subalgebra.smul_mem _ (sub_mem hf (one_mem _)) c
    have hce := ht.eval_mem_weight_filtration h_loc_24499 h_loc_17032 hP wed_100
    have h_loc_24144 : R.induced_real_valuation (algebraMap k L c⁻¹) = R.induced_real_valuation (f - 1) := by
      rw [Algebra.smul_def, map_mul] at hc
      rw [map_inv₀, map_inv₀, eq_inv_of_mul_eq_one_right hc]
    have hf' : f = 1 + algebraMap k L c⁻¹ * (c • (f - 1)) := by
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
      ring
    have hPc : P.1 (algebraMap k L c⁻¹) ≤ 1 := (P.2.2 _ (inv_ne_zero hc0)).le
    rw [hf', P.ev_add (by simp) ((map_mul _ _ _).trans_le (mul_le_one' hPc (h_loc_24499 P hP))),
      P.ev_mul_congr hPc (h_loc_24499 P hP), P.eval_eq_quadratic_remainder (f := (1 : L)) (a := 1) (by simp),
      P.eval_eq_quadratic_remainder (f := algebraMap k L c⁻¹) (a := c⁻¹) (by simp), map_add, map_one,
      R.induced_real_valuation.map_one_add_of_lt] at hfv
    · exact lt_irrefl _ hfv
    rw [map_mul, map_mul, h_loc_24144]
    exact (mul_le_of_le_one_right' (mem_iff_valuation_le_one.1 hce)).trans_lt h_loc_6259
  obtain ⟨Q, h_le_4957, h_mem_1752⟩ := exists_valuation_centered_at_ideal (valuation_subalgebra analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t)) I h0 h1
  refine ⟨Q, hP, wed_100, h_le_4957 _ htA, fun f hf h_mem_1994 => Q.eval_eq_quadratic_remainder ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := exi_115 f hf h_mem_1994
  exact h_mem_1752 ⟨_, sub_mem (ht.residue_mem_valuation_subalgebra hf) (Subalgebra.algebraMap_mem _ _)⟩
    ⟨_, h1, h2, h3, h4⟩

theorem DegreePreservingParameter.square_corner_unique (ht : R.DegreePreservingParameter t) (hg : prime_matrix_condition_of_siegel_geometry k L = prime_matrix_condition_of_siegel_geometry analytic_growth_bound_of_local_estimates ArithmeticCompatibility) {P : PadicComplexValuation k L}
    {Q Q' : PadicComplexValuation analytic_growth_bound_of_local_estimates ArithmeticCompatibility} (h : R.SquareCornerBounds t P Q) (h' : R.SquareCornerBounds t P Q') : Q = Q' := by
  by_contra eva_108
  obtain ⟨m₀, hm⟩ := exists_prescribed_valuation_exponents ht.transcendental h.residue_factor_le_one
  obtain ⟨b, hb, exi_122, h_loc_24222, h_mem_415⟩ := hm m₀ le_rfl {Q'}
  have h_loc_11936 : Q'.valuation_pow_degree_le_of_total_degree_le b = 0 := by
    rw [h_mem_415 Q' (Finset.mem_singleton_self _) (Ne.symm eva_108), Finsupp.smul_apply,
      negative_part_eq_zero_iff_valuation_le_one.2 h'.residue_factor_le_one, smul_zero, neg_zero]
  have h_loc_5200 : b ∈ valuation_subalgebra analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t) := fun Q'' h_ne_zero_353 => (hb Q'').trans (by
    rw [Finsupp.smul_apply, negative_part_eq_zero_iff_valuation_le_one.2 h_ne_zero_353, smul_zero, WithZero.exp_zero])
  obtain ⟨f, hf, h_mem_1994, rfl⟩ := ht.exists_valuation_subalgebra_lift hg h_loc_5200
  have h_ne_zero_368 : Q.ev (R.exists_surjective_residue_map_1 f) = 0 :=
    (Q.ev_eq_zero_iff_valuation_lt_one ((Q.valuation_exponent_nonneg _).1 (by omega))).2 ((Q.valuation_factor_pos_of_finite exi_122).1 (by omega))
  have h_loc_24509 : Q'.ev (R.exists_surjective_residue_map_1 f) ≠ 0 := fun e =>
    absurd ((Q'.valuation_factor_pos_of_finite exi_122).2 ((Q'.ev_eq_zero_iff_valuation_lt_one ((Q'.valuation_exponent_nonneg _).1 h_loc_11936.ge)).1 e)) (by omega)
  exact h_loc_24509 ((h'.residue_eval_compat f hf h_mem_1994).trans ((h.residue_eval_compat f hf h_mem_1994).symm.trans h_ne_zero_368))

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1

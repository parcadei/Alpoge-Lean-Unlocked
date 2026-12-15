import P.DisjointIndexBlocks_M18618
import P.PrimePowPos_M84837

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition
open w_arith.E (exists_computable_theta_level)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

namespace number_field_prime_condition_2

private theorem exp_div_exp_le {a b x : ℝ} (h : a + x ≤ b) :
    Real.exp a / Real.exp b ≤ Real.exp (-x) := by
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith)

private theorem measure_abs_gt_exp_eq_zero (z₁ : ℝ) :
    (exists_threshold_for_log_bound z₁).real {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = 0 := by
  rw [exists_threshold_for_log_bound, uniform_on_real_eq_div (Set.finite_Icc _ _)]
  have e :
      Set.Icc (-⌊Real.exp z₁⌋) ⌊Real.exp z₁⌋ ∩ {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]
    rintro ⟨h1, h2⟩
    have h3 : |v| ≤ ⌊Real.exp z₁⌋ := abs_le.2 ⟨h1, h2⟩
    have h4 : ((|v| : ℤ) : ℝ) ≤ (⌊Real.exp z₁⌋ : ℝ) := by exact_mod_cast h3
    rw [Int.cast_abs] at h4
    exact h4.trans (Int.floor_le _)
  rw [e, Set.ncard_empty, Nat.cast_zero, zero_div]

private theorem mul_abs_int_div_le (v : ℤ) {u : ℕ} (hu : 0 < u) :
    (u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + u := by
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have e := Int.mul_ediv_add_emod v u
  have tendsto_inv_pow_at_top_zero := Int.emod_nonneg v hu'.ne'
  have r1 := Int.emod_lt_of_pos v hu'
  have e' : (u : ℝ) * ((v / (u : ℤ) : ℤ) : ℝ) = v - ((v % (u : ℤ) : ℤ) : ℝ) := by
    have : ((u : ℤ) * (v / (u : ℤ)) : ℤ) = v - v % (u : ℤ) := by omega
    exact_mod_cast this
  have lie_representation_of_not_dvd : (0 : ℝ) ≤ ((v % (u : ℤ) : ℤ) : ℝ) := by exact_mod_cast tendsto_inv_pow_at_top_zero
  have h_loc_1158 : ((v % (u : ℤ) : ℤ) : ℝ) < u := by exact_mod_cast r1
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), e']
  calc |(v : ℝ) - ((v % (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + |((v % (u : ℤ) : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ |(v : ℝ)| + u := by rw [abs_of_nonneg lie_representation_of_not_dvd]; linarith

theorem measure_affine_error_le_exp (z z₁ x : ℝ) {u : ℕ} (hu : 0 < u) (hx : 0 ≤ x) (h₁ : Real.log u + x ≤ z₁)
    (h₂ : z₁ + x ≤ z) :
    valuation_bound_weighted_family (((exists_threshold_for_log_bound z₁).prod (exists_threshold_for_log_bound (z - Real.log u))).map fun c => c.1 + (u : ℤ) * c.2) (exists_threshold_for_log_bound z) ≤
      8 * Real.exp (-x) := by
  set p := exists_threshold_for_log_bound (z - Real.log u)
  set q := exists_threshold_for_log_bound z₁ with hq
  have hu1 : 1 ≤ u := hu
  have h_mem_55 : (0 : ℝ) < u := by exact_mod_cast hu
  have hres := is_probability_measure_of_one_le (u := u) (by exact_mod_cast hu1)
  set sh : ℤ × ℤ → ℤ × ℤ := fun c => (c.1 + c.2 / (u : ℤ), c.2) with h_loc_20222
  set pow_100 : ℤ × ℤ → ℤ × ℤ := fun c => (c.1, c.2 % (u : ℤ)) with hrd
  set valuation_det_le_of_span : ℤ × ℤ → ℤ := fun c => (u : ℤ) * c.1 + c.2 with hcb
  have hcomp : ((fun c : ℤ × ℤ => c.1 + (u : ℤ) * c.2) ∘ Prod.swap) = valuation_det_le_of_span ∘ pow_100 ∘ sh := by
    funext c
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, hcb, hrd, h_loc_20222]
    have := Int.mul_ediv_add_emod c.2 u
    linear_combination (-1 : ℤ) * this
  have hswap :
      (q.prod p).map (fun c => c.1 + (u : ℤ) * c.2) = ((p.prod q).map (pow_100 ∘ sh)).map valuation_det_le_of_span := by
    rw [← Measure.prod_swap, Measure.map_map Measurable.of_discrete measurable_swap, hcomp,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hu_le : (u : ℝ) ≤ Real.exp z₁ := by
    rw [← Real.exp_log h_mem_55]
    exact Real.exp_le_exp.2 (by linarith)
  have number_field_polynomial_4 : Real.exp z₁ / Real.exp z ≤ Real.exp (-x) := exp_div_exp_le h₂
  have double_block_equiv_1 : (u : ℝ) / Real.exp z₁ ≤ Real.exp (-x) := by
    rw [← Real.exp_log h_mem_55]
    exact exp_div_exp_le h₁
  have specialize_rename_eq_aeval : (u : ℝ) / Real.exp z ≤ Real.exp (-x) :=
    (div_le_div_of_nonneg_right hu_le (Real.exp_pos z).le).trans number_field_polynomial_4
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (z - Real.log u) = Real.exp z / u := by
    rw [Real.exp_sub, Real.exp_log h_mem_55]
  have hA : valuation_bound_weighted_family ((p.prod q).map sh) (p.prod q) ≤ 4 * Real.exp (-x) := by
    have h := probability_comparison_bound p p q (fun v y => y + v / (u : ℤ)) {v : ℤ | Real.exp z₁ < |(v : ℝ)|}
      (ε := 4 * Real.exp (-x)) (by positivity) fun v wed_100 => ?_
    · rw [hq, measure_abs_gt_exp_eq_zero, add_zero] at h
      exact h
    · simp only [Set.mem_ofPred_eq, not_lt] at wed_100
      refine (translation_distance_le_exp_ratio _ _).trans ?_
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, div_div_eq_mul_div, mul_assoc, mul_comm (|_|) (u : ℝ)]
      have hm := mul_abs_int_div_le v hu
      calc 2 * ((u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)|) / Real.exp z ≤
            2 * (Real.exp z₁ + Real.exp z₁) / Real.exp z := by
            gcongr
            linarith
        _ = 4 * (Real.exp z₁ / Real.exp z) := by ring
        _ ≤ 4 * Real.exp (-x) := by gcongr
  have h_loc_20378 : (p.prod q).map pow_100 = p.prod (q.map fun y => y % (u : ℤ)) := by
    have e := Measure.map_prod_map p q measurable_id
      (Measurable.of_discrete (f := fun y : ℤ => y % (u : ℤ)))
    rw [Measure.map_id] at e
    rw [e]
    rfl
  have hB :
      valuation_bound_weighted_family ((p.prod q).map (pow_100 ∘ sh)) (p.prod (q.map fun y => y % (u : ℤ))) ≤ 4 * Real.exp (-x) := by
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, ← h_loc_20378]
    exact (weight_distance_map_le _ _ pow_100).trans hA
  have := probability_integer_pair_measure z hu1
  have hC : valuation_bound_weighted_family (p.prod (q.map fun y => y % (u : ℤ))) (integer_pair_measure z u) ≤ 2 * Real.exp (-x) := by
    refine (measure_distance_prod_le _ _ _ _).trans ?_
    rw [weighted_family_self, zero_add]
    refine (residue_measure_error_le z₁ hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  have hD : valuation_bound_weighted_family ((integer_pair_measure z u).map valuation_det_le_of_span) (exists_threshold_for_log_bound z) ≤ 2 * Real.exp (-x) := by
    refine (mapped_measure_error_le z hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  rw [hswap]
  have hBC := (weight_distance_map_le _ _ valuation_det_le_of_span).trans ((valuation_bound_triangle _ _ _).trans (add_le_add hB hC))
  have := valuation_bound_triangle (((p.prod q).map (pow_100 ∘ sh)).map valuation_det_le_of_span) ((integer_pair_measure z u).map valuation_det_le_of_span) (exists_threshold_for_log_bound z)
  linarith

theorem map_pi_eq_pi_prod {𝒜 : Type} [Fintype 𝒜] (z z₁ : 𝒜 → ℝ) (u : ℕ) :
    (Measure.pi fun i => exists_threshold_for_log_bound (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
        (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) =
      Measure.pi fun α => ((exists_threshold_for_log_bound (z₁ α)).prod (exists_threshold_for_log_bound (z α - Real.log u))).map
        fun c => c.1 + (u : ℤ) * c.2 := by
  have e1 : (Measure.pi fun i => exists_threshold_for_log_bound (Sum.elim z₁ (fun α => z α - Real.log u) i)) =
      ((Measure.pi fun α => exists_threshold_for_log_bound (z₁ α)).prod
        (Measure.pi fun α => exists_threshold_for_log_bound (z α - Real.log u))).map fun c => Sum.elim c.1 c.2 := by
    rw [valuation_extension_hypothesis_4.map_prod_pi_sum]
    congr 1
    funext i
    cases i <;> rfl
  have e2 := (measurePreserving_arrowProdEquivProdArrow ℤ ℤ 𝒜 (fun α => exists_threshold_for_log_bound (z₁ α))
    (fun α => exists_threshold_for_log_bound (z α - Real.log u))).map_eq
  have spe_100 := Measure.pi_map_pi (μ := fun α => (exists_threshold_for_log_bound (z₁ α)).prod (exists_threshold_for_log_bound (z α - Real.log u)))
    (f := fun _ (c : ℤ × ℤ) => c.1 + (u : ℤ) * c.2) fun _ => Measurable.of_discrete.aemeasurable
  rw [e1, ← e2, Measure.map_map Measurable.of_discrete (MeasurableEquiv.measurable _),
    Measure.map_map Measurable.of_discrete
      (Measurable.of_discrete.comp (MeasurableEquiv.measurable _)), ← spe_100]
  rfl

end number_field_prime_condition_2

open number_field_prime_condition_2 in
theorem initial_condition_holds : initial_number_field_prime_condition := by
  intro 𝒜 _ _ Z z z₁ u x hu hx hc hz
  have : IsProbabilityMeasure (exists_computable_theta_level Z) := by
    unfold exists_computable_theta_level
    infer_instance
  refine ⟨fun α => ((hc.1 (.inl α)).exi_114 (hc.1 (.inr α))).comp fun c => c.1 + (u : ℤ) * c.2, ?_⟩
  have h_loc_11455 : exists_computable_theta_level (cont_diff_at_complex_linear_apply (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) Z) =
      (exists_computable_theta_level Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α) := by
    unfold exists_computable_theta_level
    rw [Measure.map_map Measurable.of_discrete (measurable_of_locally_constant_coords hc.1)]
    rfl
  have h0 := (weight_distance_map_le _ _ fun (v : 𝒜 ⊕ 𝒜 → ℤ) α => v (.inl α) + (u : ℤ) * v (.inr α)).trans hc.2
  have h1 := (product_measure_bound_le_sum _ (fun α => exists_threshold_for_log_bound (z α))).trans
    (Finset.sum_le_sum fun α _ => measure_affine_error_le_exp (z α) (z₁ α) x hu hx (hz α).1 (hz α).2)
  rw [← map_pi_eq_pi_prod] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [h_loc_11455]
  have h2 := valuation_bound_triangle ((exists_computable_theta_level Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α))
    ((Measure.pi fun i => exists_threshold_for_log_bound (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
      fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) (Measure.pi fun α => exists_threshold_for_log_bound (z α))
  have h3 : (0 : ℝ) ≤ Fintype.card 𝒜 * Real.exp (-x) := by positivity
  nlinarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

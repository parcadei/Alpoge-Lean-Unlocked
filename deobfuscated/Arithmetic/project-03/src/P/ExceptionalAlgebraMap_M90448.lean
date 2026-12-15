module
public import P.PrimeFamilyCompatibility_M64160
public import P.TenVariableDegreeInduction_M51028
public import P.NumberFieldIntermediateFieldProperty_M41431

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.ExplicitConstantsForm_1
open Finset Real NumberField IsDedekindDomain Module w_arith.V.EffectiveForm_1 Height

private lemma finrank_le_of_field_embedding {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    (φ : K' →+* K) : finrank ℚ K' ≤ finrank ℚ K :=
  LinearMap.finrank_le_finrank_of_injective (f := φ.toRatAlgHom.toLinearMap) φ.injective

private lemma exceptional_algebra_map {K K' σ : Type} [Field K] [Field K'] (φ : K' →+* K) (e : ℕ) (t : σ → K')
    (h : Exceptional_1 e t) : Exceptional_1 e (fun i => φ (t i)) := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have := DFunLike.congr_fun (MvPolynomial.comp_aeval t φ.toIntAlgHom) H
  simp only [AlgHom.comp_apply, h0, map_zero] at this
  simpa using this.symm

private lemma affine_height_sub_one_le {K : Type} [Field K] [NumberField K] (x : K) : affineHeight_1 (x - 1) ≤ affineHeight_1 x + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have h := logHeight₁_sub_le x 1
  rw [logHeight₁_one, totalWeight_eq_finrank] at h
  unfold affineHeight_1
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

theorem dedekind_prime_condition_holds : dedekind_prime_condition_26 := by
  intro scaled_ball_mean_le_integral G quadratic_form_comparison r k g ε h_lt_130 h_loc_21209 h_le_2735 K _ _ hK S s u T hT hs hu hS h_loc_23778 h_loc_1774 h_loc_16384
  obtain ⟨K', _, _, φ, v, wed_100, hgen⟩ := number_field_intermediate_field_property_1 K (k + 1) (Fin.cons s u)
  have height_cons_one_le_sum : φ (v 0) = s := by simpa using wed_100 0
  have hvs : ∀ j : Fin k, φ (v j.succ) = u j := fun j => by simpa using wed_100 j.succ
  obtain ⟨h_le_1509, Q, h_lt_508, house_zero_2, hunit⟩ := ten_variable_degree_induction K K' φ S
  have h_le_2070 : finrank ℚ K' ≤ finrank ℚ K := finrank_le_of_field_embedding φ
  have hs' : v 0 ≠ 0 := fun h => hs (by rw [← height_cons_one_le_sum, h, map_zero])
  have hu' : ∀ j : Fin k, v j.succ ≠ 0 ∧ v j.succ ≠ 1 := fun j =>
    ⟨fun h => (hu j).1 (by rw [← hvs j, h, map_zero]), fun h => (hu j).2 (by rw [← hvs j, h, map_one])⟩
  have h_loc_17761 : ¬ Exceptional_1 (G g) (fun o : Option (Fin k) => o.elim (v 0) fun j => v j.succ) := by
    intro h
    apply h_loc_16384
    convert exceptional_algebra_map φ _ _ h using 2 with o
    cases o <;> simp [height_cons_one_le_sum, hvs]
  have hQ : ∀ p ∉ Q, valuation_pow_degree_le_of_total_degree_le p (v 0) = 0 ∧ ∀ j : Fin k, valuation_pow_degree_le_of_total_degree_le p (v j.succ) = 0 := fun p hp =>
    ⟨hunit _ hs' (fun q hq => by rw [height_cons_one_le_sum]; exact (hS q hq).1) p hp,
      fun j => hunit _ (hu' j).1 (fun q hq => by rw [hvs j]; exact (hS q hq).2 j) p hp⟩
  have main := quadratic_form_comparison g k h_lt_130 K' (h_le_2070.trans (hK.trans h_loc_21209))
    (v 0) (fun j => v j.succ) hs' hu' h_loc_17761 Q hQ
  set d' : ℝ := (finrank ℚ K' : ℝ) with h_arg_2520
  have hd' : 1 ≤ d' := by
    have := finrank_pos (R := ℚ) (M := K')
    rw [h_arg_2520]; exact_mod_cast this
  have hlh : ∀ x : K', logHeight₁ x = d' * affineHeight_1 x := fun x => by
    unfold affineHeight_1; rw [← h_arg_2520]; field_simp
  have h_le_3400 : ∀ j : Fin k, affineHeight_1 (v j.succ) = affineHeight_1 (u j) := fun j => by rw [← h_le_1509, hvs]
  have hX : 0 ≤ ∑ j, affineHeight_1 (u j) :=
    sum_nonneg fun j _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hsum : ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1)) ≤
      d' * (3 * ∑ j, affineHeight_1 (u j) + 2 * k * Real.log 2) := by
    calc ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1))
        ≤ ∑ j : Fin k, d' * (3 * affineHeight_1 (u j) + 2 * Real.log 2) := by
          refine sum_le_sum fun j _ => ?_
          rw [hlh, hlh, ← h_le_3400]
          have := affine_height_sub_one_le (v j.succ)
          nlinarith
      _ = d' * (3 * ∑ j, affineHeight_1 (u j) + 2 * k * Real.log 2) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum]
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hε' : 3 ≤ ε * g := h_le_2735
  have hε : 0 < ε := by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have exh_100 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h_loc_1688 : (logHeight₁ (v 0) + ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1))) /
      ((g : ℝ) + 1) ≤ d' * (T + ε * ∑ j, affineHeight_1 (u j) + 2 * k * Real.log 2) := by
    rw [div_le_iff₀ (by positivity)]
    have h0 : logHeight₁ (v 0) ≤ d' * T := by rw [hlh, ← h_le_1509, height_cons_one_le_sum]; nlinarith
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have key : T + 3 * ∑ j, affineHeight_1 (u j) + 2 * k * Real.log 2 ≤
        (T + ε * ∑ j, affineHeight_1 (u j) + 2 * k * Real.log 2) * ((g : ℝ) + 1) := by
      nlinarith [mul_nonneg hT hg0, mul_nonneg (mul_nonneg hk exh_100) hg0, mul_le_mul_of_nonneg_right hε' hX,
        mul_nonneg hε.le hX]
    nlinarith [mul_le_mul_of_nonneg_left key (by linarith : (0 : ℝ) ≤ d')]
  have hdisc : Real.log |(discr K' : ℝ)| ≤ d' * (4 * r ^ 2 * T + 2 * r ^ 2) := by
    refine scaled_ball_mean_le_integral r K' (k + 1) v T (h_le_2070.trans hK) hT hgen fun j => ?_
    rw [← h_le_1509, wed_100 j]
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using h_loc_23778
    · simpa using h_loc_1774 i
  have h_loc_24360 : (∑ q ∈ S, ∑ j, (max 0 (valuation_pow_degree_le_of_total_degree_le q (u j - 1)) : ℝ) * log_residue_norm q) / finrank ℚ K ≤
      (∑ p ∈ Q, ∑ j : Fin k, (max 0 (valuation_pow_degree_le_of_total_degree_le p (v j.succ - 1)) : ℝ) * log_residue_norm p) / d' := by
    rw [sum_comm, sum_div, sum_comm, sum_div]
    refine sum_le_sum fun j _ => ?_
    have := house_zero_2 (v j.succ - 1)
    rwa [map_sub, map_one, hvs] at this
  have hQ' : ∑ p ∈ Q, log_residue_norm p ≤ (∑ q ∈ S, log_residue_norm q) * d' := by
    rwa [div_le_iff₀ (by linarith)] at h_lt_508
  have hG : (G g : ℝ) ≤ G g * d' := le_mul_of_one_le_right (Nat.cast_nonneg _) hd'
  refine h_loc_24360.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have valuation_condition_of_analytic_hypotheses : d' * (2 * k * Real.log 2) ≤ d' * (2 * k) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  linarith [main, h_loc_1688, hdisc, valuation_condition_of_analytic_hypotheses, hQ', hG]

end Corollaries_1.SumProduct_1.ExplicitConstantsForm_1

import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

namespace has_valuation_lift

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] {t : Ω}

theorem frame_valuation_smul (k : NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) (X : Frame Ω F) (b : AbsoluteValueExtensionPoint L t) {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S}
    (hM : LocalSectionSlopeCondition b.1 M) {n : ℤ} (hn : 0 ≤ n) {q : F} (hq : q ∈ X.R n 0) (c : Ω) :
    frame_valuation X n b.1 (c • q) = b.1 c * frame_valuation X n b.1 q := by
  have h := k.form.frame_valuation L Ω F t hB X b S M hM n hn
  rw [(h q hq).2, (h (c • q) (Submodule.smul_mem _ c hq)).2, NNReal.mul_finset_sup]
  refine Finset.sup_congr rfl fun i _ => ?_
  simp only [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero]
  rw [smul_div_assoc, Algebra.smul_def, map_mul, hM.ext]

theorem local_section_valuation_estimate (k : NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) (X : Frame Ω F) (b : AbsoluteValueExtensionPoint L t) {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S}
    (hM : LocalSectionSlopeCondition b.1 M) (β : S.monodromy_comparison_condition) {q : F} (hq : q ∈ X.R 3 0) {c : Ω} (hc : c ≠ 0)
    (hqc : frame_valuation X 3 b.1 q ≤ b.1 c) : q * M.gen X β ^ 3 / algebraMap Ω F c ∈ M.Pol_101 β := by
  have hq' : c⁻¹ • q ∈ X.R 3 0 := Submodule.smul_mem _ _ hq
  have hn : frame_valuation X 3 b.1 (c⁻¹ • q) ≤ 1 := by
    rw [frame_valuation_smul k hB X b hM (by norm_num) hq, map_inv₀,
      inv_mul_le_iff₀ (pos_iff_ne_zero.2 ((map_ne_zero _).2 hc)), mul_one]
    exact hqc
  have heq : q * M.gen X β ^ 3 / algebraMap Ω F c = c⁻¹ • q * M.gen X β ^ (3 : ℤ) := by
    rw [zpow_ofNat, Algebra.smul_def, map_inv₀, div_eq_inv_mul]
    ring
  rw [heq]
  obtain ⟨h1, h2, h3, -⟩ := k.form.valuation_independence_1 L Ω F t hB X b S M hM β 3 (c⁻¹ • q)
  have uniform_point_valuation_bound : (Finset.univ.sup fun i => M.complex_differentiable_iff_antilinear_zero X 3 i (c⁻¹ • q)) ≤ 1 := by
    rw [← (k.form.frame_valuation L Ω F t hB X b S M hM 3 (by norm_num) _ hq').2]
    exact hn
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · by_cases h0 : c⁻¹ • q = 0
    · exact Or.inl (by rw [h0, zero_mul])
    · rcases (k.has_100.algebraic_extension_condition_1 Ω F (3 • X.K + 0) (c⁻¹ • q)).1 hq' x with h | h
      · exact absurd h h0
      · refine Or.inr ?_
        rw [h3 h0 x hx]
        simp only [Finsupp.smul_apply, smul_eq_mul, add_zero] at h
        omega
  · rw [h1]
    exact (Finset.le_sup (f := fun i => M.complex_differentiable_iff_antilinear_zero X 3 i (c⁻¹ • q)) (Finset.mem_univ β.1)).trans uniform_point_valuation_bound
  · rw [h2]
    exact (Finset.le_sup (f := fun i => M.complex_differentiable_iff_antilinear_zero X 3 i (c⁻¹ • q)) (Finset.mem_univ (S.adj_100 β).1)).trans uniform_point_valuation_bound

end has_valuation_lift

theorem relative_place_criterion : intermediate_valuation_extension_2 := by
  intro k transcendence_basis_specialization_step L Ω F _ _ _ _ _ _ t hB _ X l n hcan b S M P hP β V hV
  have hM : LocalSectionSlopeCondition b.1 M := hP.model.pre
  obtain ⟨s, h_lt_54, hsn, intermediate_field_valuation_condition_holds_3⟩ := hP.gen β
  have hs1 : s * M.gen X β ^ 3 ∈ M.Pol_101 β := by
    simpa using has_valuation_lift.local_section_valuation_estimate k hB X b hM β h_lt_54 one_ne_zero (by simpa using hsn)
  obtain ⟨hs0, h_mem_1493⟩ := (((transcendence_basis_specialization_step.rings L Ω F t hB X b S M hM).2 β).2.2.2 _ hs1).2.2.2.1 intermediate_field_valuation_condition_holds_3
  have hvs : V.valuation (s * M.gen X β ^ 3) = 1 := by
    refine le_antisymm ((V.valuation_le_one_iff _).2 (hV _ hs1)) ?_
    rw [← map_one V.valuation]
    exact (valuation_aeval_le_pow V hs0).2 (by simpa using hV _ h_mem_1493)
  obtain ⟨c, hc0, hbc, hvc⟩ : ∃ c : Ω, c ≠ 0 ∧ b.1 c = max 1 (b.1 t) ^ n ∧
      V.valuation (algebraMap Ω F c) = max 1 (V.valuation (algebraMap Ω F t)) ^ n := by
    rcases le_or_gt (b.1 t) 1 with ht | ht
    · have hvt : V.valuation (algebraMap Ω F t) ≤ 1 :=
        (V.valuation_le_one_iff _).2 (hV _ (M.algebra_map_mem_of_valuation_le_one k.has_100 hM.toCompatibleValuationReductions β ht))
      exact ⟨1, one_ne_zero, by simp [ht], by simp [hvt]⟩
    · have exc_101 : t ≠ 0 := by
        rintro rfl
        simp at ht
      have hi : b.1 t⁻¹ ≤ 1 := by
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ ht.le
      have hvt : 1 ≤ V.valuation (algebraMap Ω F t) := by
        rw [← map_one V.valuation]
        exact (valuation_aeval_le_pow V (by simpa using exc_101)).2 (by simpa using hV _ (M.algebra_map_mem_of_valuation_le_one k.has_100 hM.toCompatibleValuationReductions β hi))
      exact ⟨t ^ n, pow_ne_zero _ exc_101, by rw [max_eq_right ht.le, map_pow],
        by rw [max_eq_right hvt, map_pow, map_pow]⟩
  have hcs : frame_valuation X 3 b.1 (c • s) ≤ max 1 (b.1 t) ^ n := by
    rw [has_valuation_lift.frame_valuation_smul k hB X b hM (by norm_num) h_lt_54, hbc]
    exact mul_le_of_le_one_right zero_le hsn
  obtain ⟨a, harnack_imaginary_part, ha⟩ := (hcan b).2 (c • s) (Submodule.smul_mem _ c h_lt_54) hcs
  have hl : l.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.sum_empty, smul_eq_zero] at ha
    rcases ha with h | h
    · exact hc0 h
    · exact hs0 (by rw [h, zero_mul])
  obtain ⟨q0, tan_101, hsup⟩ := Finset.exists_mem_eq_sup l hl V.valuation
  rw [hsup, ← hvc]
  refine le_antisymm ?_ ?_
  · obtain ⟨h_loc_18734, h_arg_5898⟩ := (hcan b).1 q0 tan_101
    have hmem := hV _ (has_valuation_lift.local_section_valuation_estimate k hB X b hM β h_loc_18734 hc0 (by rw [hbc]; exact h_arg_5898))
    rw [← map_pow, ← map_mul]
    exact (valuation_aeval_le_pow V ((map_ne_zero _).2 hc0)).2 hmem
  · calc V.valuation (algebraMap Ω F c) = V.valuation (algebraMap Ω F c) * V.valuation (s * M.gen X β ^ 3) := by
          rw [hvs, mul_one]
      _ = V.valuation (∑ q ∈ l, a q • q * M.gen X β ^ 3) := by
          rw [← Finset.sum_mul, ← ha, ← map_mul, Algebra.smul_def, mul_assoc]
      _ ≤ V.valuation q0 * V.valuation (M.gen X β) ^ 3 := by
          refine Valuation.map_sum_le _ fun q hq => ?_
          have h1 : V.valuation (algebraMap Ω F (a q)) ≤ 1 :=
            (V.valuation_le_one_iff _).2 (hV _ (M.algebra_map_mem_of_valuation_le_one k.has_100 hM.toCompatibleValuationReductions β (harnack_imaginary_part q)))
          have h2 : V.valuation q ≤ V.valuation q0 := hsup ▸ Finset.le_sup (f := V.valuation) hq
          rw [Algebra.smul_def, map_mul, map_mul, map_pow]
          calc V.valuation (algebraMap Ω F (a q)) * V.valuation q * V.valuation (M.gen X β) ^ 3
              ≤ 1 * V.valuation q0 * V.valuation (M.gen X β) ^ 3 := mul_le_mul' (mul_le_mul' h1 h2) le_rfl
            _ = V.valuation q0 * V.valuation (M.gen X β) ^ 3 := by rw [one_mul]

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces

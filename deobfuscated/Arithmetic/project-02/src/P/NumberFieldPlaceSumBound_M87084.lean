import P.CompactChartDensityGluing_M89898

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1
open scoped Classical

theorem number_field_place_sum_bound : absolute_value_extension_bound_7 := by
  intro L F _ _ _ E _ _ _ P T D R n χ a hn hχ
  set φ : FinitePlace F → ℝ := fun l =>
    (R l : ℝ) * sum_sq_norm_inner_matrix_mul_vec_eq l + χ * (P.exists_integral_tuple_nonvanishing l - Real.log (l (n : F))) with hφ
  have h_loc_2301 := L.abelian_height_galois_bound F P
  have exh_100 := (L.plain F).2.2.2.2 n hn
  have hRs : (Function.support fun l : FinitePlace F => (R l : ℝ) * sum_sq_norm_inner_matrix_mul_vec_eq l).Finite := by
    refine R.support.finite_toSet.subset ?_
    intro l hl
    by_contra h
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at h
    exact hl (by simp [h])
  have hdiff : (Function.support fun l : FinitePlace F =>
      P.exists_integral_tuple_nonvanishing l - Real.log (l (n : F))).Finite := by
    refine (h_loc_2301.1.union exh_100.1).subset ?_
    intro l hl
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hl (by simp [h.1, h.2])
  have h_loc_9567 : (Function.support fun l : FinitePlace F =>
      χ * (P.exists_integral_tuple_nonvanishing l - Real.log (l (n : F)))).Finite :=
    hdiff.subset (Function.support_mul_subset_right _ _)
  have h_ne_zero_347 : (Function.support φ).Finite := by
    refine (hRs.union h_loc_9567).subset ?_
    exact Function.support_add _ _
  obtain ⟨y, hyi, hyf⟩ := (L.plain E).1 T (fun _ => a) (fun v => D.t v * φ (D.fin v))
  refine ⟨y, ?_, hyi, hyf, ?_⟩
  · have hsub : (Function.support fun v => y (T.fin v)) ⊆ D.fin ⁻¹' Function.support φ := by
      intro v wed_100
      simp only [Function.mem_support, hyf] at wed_100
      simp only [Set.mem_preimage, Function.mem_support]
      intro h0
      exact wed_100 (by rw [h0, mul_zero])
    exact (h_ne_zero_347.preimage' fun l _ => D.fibre l).subset hsub
  · have hsum : ∑ᶠ l, φ l = R.sum (fun l k => (k : ℝ) * sum_sq_norm_inner_matrix_mul_vec_eq l) +
        χ * (∑ᶠ l, P.exists_integral_tuple_nonvanishing l - ∑ᶠ l : FinitePlace F, Real.log (l (n : F))) := by
      rw [hφ, finsum_add_distrib hRs h_loc_9567, ← mul_finsum, finsum_sub_distrib h_loc_2301.1 exh_100.1]
      congr 1
      rw [finsum_eq_sum_of_support_subset _ (s := R.support) ?_]
      · rfl
      · intro l hl
        by_contra h
        simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at h
        exact hl (by simp [h])
    have hle : ∑ᶠ l, φ l ≤ R.sum (fun l k => (k : ℝ) * sum_sq_norm_inner_matrix_mul_vec_eq l) +
        χ * (algebraic_dependence_over_tower F + finrank ℚ F * Real.log n) := by
      rw [hsum, exh_100.2]
      have := h_loc_2301.2
      have : χ * (∑ᶠ l, P.exists_integral_tuple_nonvanishing l) ≤ χ * algebraic_dependence_over_tower F := mul_le_mul_of_nonneg_left this hχ
      nlinarith
    have pairing_sub_left := D.finite_place_fiber_formula φ h_ne_zero_347
    have h_loc_10630 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have h_loc_4519 : (0 : ℝ) ≤ finrank ℚ E := by positivity
    have hinf : ∑ v : InfinitePlace E, (v.mult : ℝ) * y (T.inf v) = finrank ℚ E * a := by
      simp only [hyi]
      rw [← Finset.sum_mul]
      exact_mod_cast congrArg (fun k : ℕ => (k : ℝ) * a) InfinitePlace.sum_mult_eq
    have hfin : ∑ᶠ v, y (T.fin v) = finrank ℚ E * (∑ᶠ l, φ l) / finrank ℚ F := by
      rw [eq_div_iff h_loc_10630.ne', mul_comm, ← pairing_sub_left]
      simp only [hyf]
    unfold Ext.lie_word_functional_of_graph_condition
    rw [hinf, hfin]
    have key : finrank ℚ E * (∑ᶠ l, φ l) / finrank ℚ F ≤
        finrank ℚ E * ((R.sum (fun l k => (k : ℝ) * sum_sq_norm_inner_matrix_mul_vec_eq l) + χ * algebraic_dependence_over_tower F) / finrank ℚ F +
          χ * Real.log n) := by
      rw [div_le_iff₀ h_loc_10630]
      have h2 := mul_le_mul_of_nonneg_left hle h_loc_4519
      have h3 : finrank ℚ E * ((R.sum (fun l k => (k : ℝ) * sum_sq_norm_inner_matrix_mul_vec_eq l) + χ * algebraic_dependence_over_tower F) /
          finrank ℚ F + χ * Real.log n) * finrank ℚ F = finrank ℚ E *
          (R.sum (fun l k => (k : ℝ) * sum_sq_norm_inner_matrix_mul_vec_eq l) + χ * (algebraic_dependence_over_tower F + finrank ℚ F * Real.log n)) := by
        field_simp
        ring
      rw [h3]
      exact h2
    nlinarith

end w_arith.ValuedFieldExtensions_5.valued_extension_condition

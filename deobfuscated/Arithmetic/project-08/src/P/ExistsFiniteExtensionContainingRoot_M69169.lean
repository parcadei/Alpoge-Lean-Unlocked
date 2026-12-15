module
public import P.PointsGaloisRelated_M48646

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.LinearRelations

open Polynomial Module

namespace bounded_extension_containing_delta_and_roots

theorem exists_finite_extension_containing_root_1 (M : IntermediateField ℚ Algebraic_1) [FiniteDimensional ℚ M]
    (g : Algebraic_1[X]) (hg : g ≠ 0) (hc : ∀ i, g.coeff i ∈ M) (r : Algebraic_1) (hr : g.IsRoot r) :
    ∃ M' : IntermediateField ℚ Algebraic_1, M ≤ M' ∧ FiniteDimensional ℚ M' ∧
      finrank ℚ M' ≤ g.natDegree * finrank ℚ M ∧ r ∈ M' := by
  obtain ⟨g', hg'⟩ : g ∈ Polynomial.lifts (algebraMap M Algebraic_1) :=
    (Polynomial.lifts_iff_coeff_lifts g).2 fun n => ⟨⟨g.coeff n, hc n⟩, rfl⟩
  have is_unit_of_matrix_base_change : map (algebraMap M Algebraic_1) g' = g := hg'
  have exists_weighted_homogeneous_monic_relation : g'.natDegree = g.natDegree := by
    rw [← is_unit_of_matrix_base_change, natDegree_map_eq_of_injective (algebraMap M Algebraic_1).injective]
  have h_loc_14425 : g' ≠ 0 := by rintro rfl; exact hg (by simp [← is_unit_of_matrix_base_change])
  have scaled_root_bound : aeval r g' = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, is_unit_of_matrix_base_change]; exact hr
  have hint : IsIntegral M r := (show IsAlgebraic M r from ⟨g', h_loc_14425, scaled_root_bound⟩).isIntegral
  set E := IntermediateField.adjoin M ({r} : Set Algebraic_1) with hE
  have h_loc_16865 : FiniteDimensional M E := IntermediateField.adjoin.finiteDimensional hint
  have hfin : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ M E
  refine ⟨E.restrictScalars ℚ, fun x hx => ?_, hfin, ?_, ?_⟩
  · rw [IntermediateField.mem_restrictScalars]
    exact E.algebraMap_mem ⟨x, hx⟩
  · have hme_109 : Module.Free M E := Module.Free.of_divisionRing M E
    have hmul : finrank ℚ M * finrank M E = finrank ℚ E := Module.finrank_mul_finrank ℚ M E
    have hle : finrank M E ≤ g.natDegree := by
      rw [hE, IntermediateField.adjoin.finrank hint, ← exists_weighted_homogeneous_monic_relation]
      exact natDegree_le_of_dvd (minpoly.dvd M r scaled_root_bound) h_loc_14425
    calc finrank ℚ (E.restrictScalars ℚ) = finrank ℚ E := rfl
      _ = finrank ℚ M * finrank M E := hmul.symm
      _ ≤ g.natDegree * finrank ℚ M := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hle
  · exact IntermediateField.mem_adjoin_simple_self M r

theorem exists_finite_extension_bounded_degree (n : ℕ) : ∀ (M : IntermediateField ℚ Algebraic_1) [FiniteDimensional ℚ M]
    (f : Algebraic_1[X]), f ≠ 0 → f.natDegree ≤ n → (∀ i, f.coeff i ∈ M) →
    ∃ M' : IntermediateField ℚ Algebraic_1, M ≤ M' ∧ FiniteDimensional ℚ M' ∧
      finrank ℚ M' ≤ n.factorial * finrank ℚ M ∧ ∀ r, f.IsRoot r → r ∈ M' := by
  induction n with
  | zero =>
    intro M _ f hf hn _
    refine ⟨M, le_rfl, inferInstance, by simp, fun r hr => ?_⟩
    rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hn)] at hr hf
    exact absurd (by simpa using hr) (by simpa using hf)
  | succ n ih =>
    intro M _ f hf hn hc
    by_cases scaled_root_bound : ∃ r, f.IsRoot r
    · obtain ⟨r, hr⟩ := scaled_root_bound
      obtain ⟨M₁, hM₁, h_loc_14115, h_loc_10892, hr₁⟩ := exists_finite_extension_containing_root_1 M f hf hc r hr
      set q := f /ₘ (X - C r) with hq
      have hfq : (X - C r) * q = f := mul_divByMonic_eq_iff_isRoot.2 hr
      have tan_101 : q ≠ 0 := by rintro h; rw [h, mul_zero] at hfq; exact hf hfq.symm
      have h_loc_14663 : q.natDegree ≤ n := by
        rw [hq, natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C]; omega
      have hqc : ∀ i, q.coeff i ∈ M₁ := fun i => by
        rw [hq, coeff_divByMonic_X_sub_C]
        exact sum_mem fun j _ => mul_mem (pow_mem hr₁ _) (hM₁ (hc j))
      obtain ⟨M₂, hM₂, h_loc_17712, h_le_4438, h_arg_6109⟩ := ih M₁ q tan_101 h_loc_14663 hqc
      refine ⟨M₂, hM₁.trans hM₂, h_loc_17712, ?_, fun s hs => ?_⟩
      · calc finrank ℚ M₂ ≤ n.factorial * finrank ℚ M₁ := h_le_4438
          _ ≤ n.factorial * ((n + 1) * finrank ℚ M) :=
            Nat.mul_le_mul_left _ (h_loc_10892.trans (Nat.mul_le_mul_right _ hn))
          _ = (n + 1).factorial * finrank ℚ M := by rw [Nat.factorial_succ]; ring
      · rw [← hfq, IsRoot, eval_mul, mul_eq_zero, eval_sub, eval_X, eval_C, sub_eq_zero] at hs
        rcases hs with rfl | hs
        · exact hM₂ hr₁
        · exact h_arg_6109 s hs
    · push Not at scaled_root_bound
      exact ⟨M, le_rfl, inferInstance,
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _), fun r hr => absurd hr (scaled_root_bound r)⟩

end bounded_extension_containing_delta_and_roots

open bounded_extension_containing_delta_and_roots in
theorem weierstrass_integrality_5 : bounded_extension_containing_delta_and_roots := by
  intro K δ f _ hδ hf exists_weighted_homogeneous_monic_relation hc
  have hg : (X ^ 12 - C (δ ^ 12) : Algebraic_1[X]) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) _
  have mem_bot_of_is_algebraic : ∀ i, (X ^ 12 - C (δ ^ 12) : Algebraic_1[X]).coeff i ∈ K := fun i => by
    rw [coeff_sub, coeff_X_pow, coeff_C]
    split_ifs <;> simp [hδ, sub_mem, one_mem, zero_mem]
  have hgr : (X ^ 12 - C (δ ^ 12) : Algebraic_1[X]).IsRoot δ := by simp
  obtain ⟨K₁, hK₁, h_loc_14115, h_loc_10892, hδ₁⟩ := exists_finite_extension_containing_root_1 K _ hg mem_bot_of_is_algebraic δ hgr
  rw [natDegree_X_pow_sub_C] at h_loc_10892
  obtain ⟨L, hL, h_finite_55, h_le_2137, hroots⟩ := exists_finite_extension_bounded_degree 3 K₁ f hf exists_weighted_homogeneous_monic_relation fun i => hK₁ (hc i)
  refine ⟨L, hK₁.trans hL, h_finite_55, ?_, hL hδ₁, hroots⟩
  calc finrank ℚ L ≤ Nat.factorial 3 * finrank ℚ K₁ := h_le_2137
    _ ≤ 6 * (12 * finrank ℚ K) := Nat.mul_le_mul (by decide) h_loc_10892
    _ = 72 * finrank ℚ K := by ring

end Corollaries_1.zilber_pink_conjecture_1.LinearRelations

module
public import P.ExistsQuarticDuplicationMatrix_M56108
public import P.BinaryEvalEqBoundedDoubleSum_M94322

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1

open MvPolynomial

theorem polynomial_value_bound_holds_1 : coordinate_gap_bound_of_derivative_bound := by
  classical
  intro F k e hk he hF uniform_intermediate_valuation_condition_1
  obtain ⟨mk, uniform_intermediate_valuation_condition_1, h_loc_18299, h_loc_20576⟩ := uniform_intermediate_valuation_condition_1
  set h := (pderiv 0)^[k - 2] F with hh
  set mt : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 k with hmt
  have h_loc_1803 : mt 0 = 2 := by simp [hmt]
  have h_loc_13233 : mt 1 = k := by simp [hmt]
  have hshift : ∀ m : Fin 2 →₀ ℕ, (m + Finsupp.single 0 (k - 2) : Fin 2 →₀ ℕ) 0 = m 0 + (k - 2) ∧
      (m + Finsupp.single 0 (k - 2) : Fin 2 →₀ ℕ) 1 = m 1 := by
    intro m; simp
  have hsupp : ∀ m ∈ h.support, (m 0 + m 1 ≤ k + 1 ∧ ¬ (m 0 = 1 ∧ m 1 = k)) ∨ m = mt := by
    intro m hm
    obtain ⟨r, -, hc⟩ := FiniteIndexSets.coeff_iterate_pderiv_1 (k - 2) F m
    have definable_is_homogeneous : m + Finsupp.single 0 (k - 2) ∈ F.support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0; apply hm; rw [hc, h0, zero_mul]
    obtain ⟨h1, h2⟩ := hF _ definable_is_homogeneous
    obtain ⟨a0, a1⟩ := hshift m
    rw [a0, a1] at h1 h2
    rcases h1 with h1 | ⟨h1, h_loc_21736⟩
    · left; omega
    · right; ext i; fin_cases i <;> simp [hmt] <;> omega
  have hmem : mt ∈ h.support := by
    obtain ⟨r, hr, hc⟩ := FiniteIndexSets.coeff_iterate_pderiv_1 (k - 2) F mt
    have h_le_3028 : mt + Finsupp.single 0 (k - 2) = mk := by
      ext i; fin_cases i <;> simp [hmt] <;> omega
    rw [MvPolynomial.mem_support_iff] at uniform_intermediate_valuation_condition_1 ⊢
    rw [hc, h_le_3028]
    exact mul_ne_zero uniform_intermediate_valuation_condition_1 hr
  obtain ⟨C, integral_finset, hC⟩ := FiniteIndexSets.exists_quartic_duplication_matrix k (h.coeff mt) (MvPolynomial.mem_support_iff.mp hmem)
    ((h.support.erase mt).filter fun m => m 0 = 0) ((h.support.erase mt).filter fun m => ¬ m 0 = 0)
    h.coeff (fun m => m 0) (fun m => m 1)
    (fun m hm => MvPolynomial.mem_support_iff.mp
      (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1))
    (by
      intro m hm m' hm' h1
      have h0 := (Finset.mem_filter.mp hm).2
      have h_loc_23187 := (Finset.mem_filter.mp hm').2
      ext i; fin_cases i
      · simp only [Fin.zero_eta]; rw [h0, h_loc_23187]
      · exact h1)
    (by
      intro m hm
      obtain ⟨hm1, hm0⟩ := Finset.mem_filter.mp hm
      obtain ⟨eva_108, hms⟩ := Finset.mem_erase.mp hm1
      rcases hsupp m hms with h1 | h1
      · exact ⟨by omega, h1⟩
      · exact absurd h1 eva_108)
    he
  refine ⟨C, integral_finset, fun B σ G s t hB h_ne_zero_707 hσ hG hs ht h_mem_1423 =>
    hC B σ G s t hB h_ne_zero_707 hσ hG hs ht fun i => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h_mem_1423 i
  refine ⟨h1, h2, h3, h4, ?_⟩
  have wed_100 := FiniteIndexSets.fin_succ_equiv_eval_eq_aeval h hmem (s i) (t i)
  rw [h_loc_1803, h_loc_13233] at wed_100
  rw [wed_100] at h5
  exact h5

end w_arith.Deduction_1.BinaryValues_1

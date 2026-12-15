module
public import P.Count_M54810

@[expose] public section

namespace ModularMatrixArithmetic

theorem sum_residue_counts_le_matrix_count {p : ℕ} (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (hg : g.det = 1)
    (hc₀ : IsUnit (g 1 0)) {T : ℕ} (s : Finset ℕ)
    (hs : ∀ c ∈ s, 2 ≤ c ∧ c ≤ T ∧ (c : ZMod p) = g 1 0) :
    ∑ c ∈ s, residue_matrix_count p c (g 0 0) (g 1 1) ≤ count_1 p g T := by
  classical
  unfold count_1 residue_matrix_count
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn
    (fun x => ![![(x.2.1 : ℤ), ((x.2.1 * x.2.2 - 1) / x.1 : ℕ)], ![(x.1 : ℤ), (x.2.2 : ℤ)]]) ?_ ?_
  · rintro ⟨c, a, d⟩ hx
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨hcs, ⟨ha, hd⟩, orbit_height, global_bound_of_local_estimates, htd⟩ := hx
    obtain ⟨nor_101, h_loc_6340, hcg⟩ := hs c hcs
    have eventually_det_norm_controls_sum : 1 ≤ a * d := by
      rcases Nat.eq_zero_or_pos (a * d) with h | h
      · rw [h] at orbit_height
        have h1 := (Nat.modEq_iff_dvd' (Nat.zero_le 1)).mp orbit_height
        have h2 := Nat.le_of_dvd Nat.one_pos h1
        omega
      · exact h
    have hdvd : c ∣ a * d - 1 := (Nat.modEq_iff_dvd' eventually_det_norm_controls_sum).mp orbit_height.symm
    set b := (a * d - 1) / c with hb
    have hcb : c * b = a * d - 1 := Nat.mul_div_cancel' hdvd
    have hbc : b < c := by
      by_contra h
      have h1 : c * c ≤ c * b := Nat.mul_le_mul_left c (Nat.le_of_not_lt h)
      have h2 : a * d < c * c := Nat.mul_lt_mul'' ha hd
      omega
    have h_le_6652 : (b : ZMod p) = g 0 1 := by
      have h1 : ((c * b : ℕ) : ZMod p) = ((a * d - 1 : ℕ) : ZMod p) := by rw [hcb]
      push_cast [Nat.cast_sub eventually_det_norm_controls_sum] at h1
      rw [hcg, global_bound_of_local_estimates, htd] at h1
      have dif_105 := hg
      rw [Matrix.det_fin_two] at dif_105
      apply hc₀.mul_left_cancel
      rw [h1, ← dif_105]
      ring
    have h_loc_14671 : ((c * b : ℕ) : ℤ) = ((a * d - 1 : ℕ) : ℤ) := by rw [hcb]
    push_cast [Nat.cast_sub eventually_det_norm_controls_sum] at h_loc_14671
    beta_reduce
    rw [← hb, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Fintype.mem_piFinset.mpr fun j => ?_, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      fin_cases i <;> fin_cases j <;> simp <;> omega
    · change Matrix.det !![(a : ℤ), (b : ℤ); (c : ℤ), (d : ℤ)] = 1
      rw [Matrix.det_fin_two_of]
      linarith
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [global_bound_of_local_estimates, htd, hcg, h_le_6652]
  · rintro ⟨c, a, d⟩ _ ⟨c', a', d'⟩ _ h
    have hlo_156 := congrFun (congrFun h 1) 0
    have h_loc_19828 := congrFun (congrFun h 0) 0
    have h_loc_5274 := congrFun (congrFun h 1) 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_inj] at hlo_156 h_loc_19828 h_loc_5274
    subst hlo_156 h_loc_19828 h_loc_5274
    rfl

end ModularMatrixArithmetic

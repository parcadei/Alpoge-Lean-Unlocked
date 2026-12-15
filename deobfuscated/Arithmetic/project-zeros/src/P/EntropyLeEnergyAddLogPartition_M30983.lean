module
public import P.ExistsUniformApproximationExponent_M63189

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.BoundaryClosedFlags

theorem entropy_le_energy_add_log_partition {Ω α : Type*} [Fintype Ω] [Nonempty Ω] (Y : Ω → α) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (Φ : α → ℝ) :
    Ari_102.complex_function_condition_2.H Y ≤ (∑ ω, Φ (Y ω)) / Fintype.card Ω + Real.log (∑ a ∈ s, Real.exp (-Φ a)) := by
  classical
  set N : ℝ := (Fintype.card Ω : ℝ) with hN
  have h_le_1119 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set I := Finset.univ.image Y with hI
  set Z : ℝ := ∑ a ∈ s, Real.exp (-Φ a) with int_109
  have hIs : I ⊆ s := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.mp ha
    exact hs ω
  obtain ⟨h_loc_16306⟩ := (inferInstance : Nonempty Ω)
  have h_lt_305 : 0 < Z := Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨Y h_loc_16306, hs h_loc_16306⟩
  have hpr : ∀ a, Ari_102.complex_function_condition_2.thi_100 (fun ω => Y ω = a) = ((Finset.univ.filter fun ω => Y ω = a).card : ℝ) / N := by
    intro a
    unfold Ari_102.complex_function_condition_2.thi_100
    congr 3
  have h_loc_13190 : ∀ a ∈ I, 0 < Ari_102.complex_function_condition_2.thi_100 (fun ω => Y ω = a) := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.mp ha
    rw [hpr]
    apply div_pos _ h_le_1119
    exact_mod_cast Finset.card_pos.mpr ⟨ω, by simp⟩
  have h_loc_21451 : (∑ ω, Φ (Y ω)) / N = ∑ a ∈ I, Ari_102.complex_function_condition_2.thi_100 (fun ω => Y ω = a) * Φ a := by
    rw [Finset.sum_comp, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hpr, nsmul_eq_mul]
    field_simp
  have bounded_field_representation_one : ∑ a ∈ I, Ari_102.complex_function_condition_2.thi_100 (fun ω => Y ω = a) = 1 := by
    have h := Finset.card_eq_sum_card_image Y (Finset.univ : Finset Ω)
    simp_rw [hpr, ← Finset.sum_div]
    rw [div_eq_one_iff_eq h_le_1119.ne', hN, Finset.card_univ.symm.trans h]
    push_cast
    rfl
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a ∈ I, Real.negMulLog (Ari_102.complex_function_condition_2.thi_100 (fun ω => Y ω = a)) ≤
      Ari_102.complex_function_condition_2.thi_100 (fun ω => Y ω = a) * Φ a + Ari_102.complex_function_condition_2.thi_100 (fun ω => Y ω = a) * Real.log Z
        + (Real.exp (-Φ a) / Z - Ari_102.complex_function_condition_2.thi_100 (fun ω => Y ω = a)) := by
    intro a ha
    set p := Ari_102.complex_function_condition_2.thi_100 (fun ω => Y ω = a)
    have hp : 0 < p := h_loc_13190 a ha
    have hp' : p ≠ 0 := hp.ne'
    have hx : 0 < Real.exp (-Φ a) / (Z * p) := div_pos (Real.exp_pos _) (mul_pos h_lt_305 hp)
    have exh_100 := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div (Real.exp_pos _).ne' (mul_pos h_lt_305 hp).ne', Real.log_exp,
      Real.log_mul h_lt_305.ne' hp.ne'] at exh_100
    have h2 := mul_le_mul_of_nonneg_left exh_100 hp.le
    have h3 : p * (Real.exp (-Φ a) / (Z * p) - 1) = Real.exp (-Φ a) / Z - p := by
      field_simp
    rw [h3] at h2
    rw [Real.negMulLog]
    nlinarith [h2]
  have h_loc_7820 : ∑ a ∈ I, Real.exp (-Φ a) ≤ Z :=
    Finset.sum_le_sum_of_subset_of_nonneg hIs (fun a _ _ => (Real.exp_pos _).le)
  have hH : Ari_102.complex_function_condition_2.H Y = ∑ a ∈ I, Real.negMulLog (Ari_102.complex_function_condition_2.thi_100 (fun ω => Y ω = a)) := by
    unfold Ari_102.complex_function_condition_2.H
    rfl
  rw [hH, h_loc_21451]
  calc ∑ a ∈ I, Real.negMulLog (Ari_102.complex_function_condition_2.thi_100 (fun ω => Y ω = a))
      ≤ ∑ a ∈ I, (Ari_102.complex_function_condition_2.thi_100 (fun ω => Y ω = a) * Φ a + Ari_102.complex_function_condition_2.thi_100 (fun ω => Y ω = a) * Real.log Z
        + (Real.exp (-Φ a) / Z - Ari_102.complex_function_condition_2.thi_100 (fun ω => Y ω = a))) := Finset.sum_le_sum exists_ad_nilpotent_eigenvector_of_row_pairings
    _ = ∑ a ∈ I, Ari_102.complex_function_condition_2.thi_100 (fun ω => Y ω = a) * Φ a + Real.log Z
        + ((∑ a ∈ I, Real.exp (-Φ a)) / Z - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        bounded_field_representation_one, ← Finset.sum_div, one_mul]
    _ ≤ ∑ a ∈ I, Ari_102.complex_function_condition_2.thi_100 (fun ω => Y ω = a) * Φ a + Real.log Z := by
      have : (∑ a ∈ I, Real.exp (-Φ a)) / Z ≤ 1 := (div_le_one h_lt_305).mpr h_loc_7820
      linarith

end ExtendedRiemannHypothesis_1.Filter.BoundaryClosedFlags

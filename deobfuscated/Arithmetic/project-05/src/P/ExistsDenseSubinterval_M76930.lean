module
public import P.PrimeCutoff_M60889

@[expose] public section

namespace w_arith.FiniteIndexFilters

namespace dense_finset_interval_condition

private lemma block_index_bounds {J i y : ℕ} (blo_104 : 0 < J) (hi : 1 ≤ i) (h : (i - 1) / J = y) :
    y * J < i ∧ i ≤ y * J + J := by
  subst h
  have h1 := Nat.div_mul_le_self (i - 1) J
  have h2 := Nat.lt_div_mul_add (a := i - 1) blo_104
  omega

private lemma card_lt_full_blocks_add_block {J t : ℕ} (blo_104 : 0 < J) (S : Finset ℕ)
    (hS : ∀ i ∈ S, 1 ≤ i ∧ i ≤ t) :
    S.card < (S.filter (fun i => i ≤ t / J * J)).card + J := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun i => i ≤ t / J * J)
  have hsub : S.filter (fun i => ¬ i ≤ t / J * J) ⊆ Finset.Ioc (t / J * J) t := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_Ioc]
    exact ⟨by omega, (hS i hi.1).2⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at hcard
  have h2 := Nat.lt_div_mul_add (a := t) blo_104
  omega

end dense_finset_interval_condition

open dense_finset_interval_condition in
theorem exists_dense_subinterval : dense_finset_interval_condition := by
  intro J t S blo_104 hJt hS hcard
  have h_loc_16021 : 0 < J := blo_104
  set B := t / J with h_arg_4920
  have hJB : J ≤ B := by
    rw [h_arg_4920, Nat.le_div_iff_mul_le h_loc_16021]
    nlinarith
  have hB0 : 0 < B := lt_of_lt_of_le h_loc_16021 hJB
  have h_loc_13168 : B * J ≤ t := Nat.div_mul_le_self t J
  set S' := S.filter (fun i => i ≤ B * J) with h_arg_2607
  have hlt : S.card < S'.card + J := card_lt_full_blocks_add_block h_loc_16021 S hS
  have hmaps : ∀ i ∈ S', (i - 1) / J ∈ Finset.range B := by
    intro i hi
    rw [h_arg_2607, Finset.mem_filter] at hi
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul h_loc_16021]
    have := (hS i hi.1).1
    omega
  have eva_108 : (Finset.range B).Nonempty := Finset.nonempty_range_iff.mpr hB0.ne'
  have hmul : (Finset.range B).card • ((S'.card : ℝ) / B) ≤ (S'.card : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul]
    have h_subset_119 : (0 : ℝ) < B := by exact_mod_cast hB0
    rw [mul_div_cancel₀ _ h_subset_119.ne']
  obtain ⟨y, hy, h_loc_15048⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps eva_108 hmul
  rw [Finset.mem_range] at hy
  refine ⟨y * J, ?_, ?_⟩
  · have : (y + 1) * J ≤ B * J := Nat.mul_le_mul_right J hy
    nlinarith
  · have hsub : S'.filter (fun i => (i - 1) / J = y) ⊆
        S.filter (fun i => y * J < i ∧ i ≤ y * J + J) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      have hiS : i ∈ S := (Finset.mem_filter.mp hi.1).1
      exact ⟨hiS, block_index_bounds h_loc_16021 (hS i hiS).1 hi.2⟩
    have hle : ((S'.filter (fun i => (i - 1) / J = y)).card : ℝ) ≤
        ((S.filter (fun i => y * J < i ∧ i ≤ y * J + J)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    refine le_trans ?_ (le_trans h_loc_15048 hle)
    have h_subset_119 : (0 : ℝ) < B := by exact_mod_cast hB0
    rw [le_div_iff₀ h_subset_119]
    have h_loc_22775 : (J : ℝ) ≤ B := by exact_mod_cast hJB
    have h_loc_19771 : (B : ℝ) * J ≤ t := by exact_mod_cast h_loc_13168
    have h_loc_9969 : (S.card : ℝ) < S'.card + J := by exact_mod_cast hlt
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((J : ℝ) / 7 - 1) * B = (B * J) / 7 - B := by ring
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    linarith

end w_arith.FiniteIndexFilters

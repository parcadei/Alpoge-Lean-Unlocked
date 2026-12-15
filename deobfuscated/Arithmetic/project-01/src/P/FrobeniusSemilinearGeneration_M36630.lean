import P.NumberFieldCoordinateConditions_M62711
import P.IsTranscendenceBasisSumElim_M94162
set_option autoImplicit false

open CanonicalHeights_1 CanonicalHeights_1.P.finite_index_span_condition Matrix in
theorem CanonicalHeights_1.P.frobenius_semilinear_generation (canonical_height_bound : CanonicalHeights_1.uniform_height_difference_bound) (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (eta_100 : CanonicalHeights_1.number_field_absolute_value_bound_1) (height_data_reindex : CanonicalHeights_1.valuation_conditions_comap_iff) : CanonicalHeights_1.polynomial_relation_condition_16 := by
  classical
  intro α ι _ k R H Y fd nat_matrix_to_real H0 hY
  obtain ⟨M, d0, m1, dot_product_singleton_words⟩ := is_transcendence_basis_sum_elim Y
  have exists_subst_hom_preserving_constant : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → Q) (y : κ → Q), (∀ j, y j = 0 ∨ ∃ i, y j = x i) → ht y ≤ ht x := fun x y h =>
    (hk _ _ x y).2.2.2.2.2.1 fun j => (h j).imp_right fun ⟨i, e⟩ => ⟨i, 1, IsOfFinOrder.one, e.trans (one_mul _).symm⟩
  have map_zeta_ratio_inv_action : ∀ {κ : Type} [Fintype κ] (y : κ → Q), (∀ j, y j = 0 ∨ y j = 1) → ht y ≤ 0 := fun y h => by
    have e := (hk _ _ y y).2.2.2.2.1 0
    rw [Nat.cast_zero, zero_mul] at e
    exact (exists_subst_hom_preserving_constant (compare_compatible_matrix_images 0 y) y fun j => (h j).imp_right fun q => ⟨Fin.elim0, q.trans (Fin.prod_univ_zero _).symm⟩).trans e.le
  have row : ∀ s, GeneratedFunctionAlgebra k (M s) ∧ ht (tendsto_of_flat_valuation_transfer (M s)) ≤ H := fun s => by
    obtain ⟨a, e⟩ | ⟨l, e⟩ := m1 s <;> rw [e]
    · exact hY a
    · have : ∀ i, (Pi.single l 1 : ι → Q) i = 0 ∨ (Pi.single l 1 : ι → Q) i = 1 := fun i => by rw [Pi.single_apply]; split <;> simp
      refine ⟨fun i => (this i).elim (fun q => by rw [q]; exact zero_mem k) fun q => by rw [q]; exact one_mem k, (map_zeta_ratio_inv_action _ ?_).trans H0⟩
      rintro (_ | i)
      exacts [.inr rfl, this i]
  have exists_complementary_rank_minor : ∀ S : Finset ι, ht (tendsto_of_flat_valuation_transfer fun p : ι × ι => if p.1 ∈ S then M p.1 p.2 else 0) ≤ S.card * H := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      refine (map_zeta_ratio_inv_action _ ?_).trans (by simp)
      rintro (_ | p)
      exacts [.inr rfl, .inl (by simp [tendsto_of_flat_valuation_transfer])]
    | insert s S n ih =>
      rw [Finset.card_insert_of_notMem n, Nat.cast_succ, add_mul, one_mul]
      refine (exists_subst_hom_preserving_constant (tendsto_of_flat_valuation_transfer (Sum.elim (fun p : ι × ι => if p.1 ∈ S then M p.1 p.2 else 0) (M s))) _ ?_).trans (((hk _ _ _ _).2.2.2.2.2.2.1).trans (add_le_add ih (row s).2))
      rintro (_ | p)
      · exact .inr ⟨none, rfl⟩
      · by_cases e : p.1 = s
        · exact .inr ⟨some (.inr p.2), by simp [tendsto_of_flat_valuation_transfer, e]⟩
        · exact .inr ⟨some (.inl p), by simp [tendsto_of_flat_valuation_transfer, e]⟩
  have h1 : ht (tendsto_of_flat_valuation_transfer fun p : ι × ι => M p.1 p.2) ≤ Fintype.card ι * H := by simpa using exists_complementary_rank_minor Finset.univ
  have h2 := eta_100 _ _ _ (tendsto_of_flat_valuation_transfer fun _ : Unit => M.det⁻¹) (tendsto_of_flat_valuation_transfer fun p : ι × ι => M p.1 p.2) (fun _ : Unit => 1) M.det 1 (Fintype.card ι) (Fintype.card ι).factorial d0
    (fun e => one_ne_zero (congrFun e none)) (fun e => one_ne_zero (congrFun e ())) (Nat.factorial_pos _) fun v => by
      have le : ∀ o, v (tendsto_of_flat_valuation_transfer (fun p : ι × ι => M p.1 p.2) o) ≤ sum_sq_norm_inner_matrix_mul_vec_eq v (tendsto_of_flat_valuation_transfer fun p : ι × ι => M p.1 p.2) := fun o =>
        le_ciSup (f := fun o => v (tendsto_of_flat_valuation_transfer (fun p : ι × ι => M p.1 p.2) o)) (Finite.bddAbove_range _) o
      have l1 : 1 ≤ sum_sq_norm_inner_matrix_mul_vec_eq v (tendsto_of_flat_valuation_transfer fun p : ι × ι => M p.1 p.2) := (map_one v).ge.trans (le none)
      have exists_square_decomposition_of_quartic : ∀ i j, v (M i j) ≤ sum_sq_norm_inner_matrix_mul_vec_eq v (tendsto_of_flat_valuation_transfer fun p : ι × ι => M p.1 p.2) := fun i j => le (some (i, j))
      have e : sum_sq_norm_inner_matrix_mul_vec_eq v (fun _ : Unit => (1 : Q)) = 1 := by simp [sum_sq_norm_inner_matrix_mul_vec_eq]
      generalize sum_sq_norm_inner_matrix_mul_vec_eq v (tendsto_of_flat_valuation_transfer fun p : ι × ι => M p.1 p.2) = m at l1 exists_square_decomposition_of_quartic
      have tez_100 : 1 ≤ wt v (Fintype.card ι).factorial := by
        unfold wt
        split
        exacts [le_rfl, Nat.one_le_cast.2 (Nat.factorial_pos _)]
      have twm_100 : v M.det ≤ wt v (Fintype.card ι).factorial * m ^ Fintype.card ι := by
        unfold wt
        split
        · rw [one_mul]; exact valuation_det_le_pow_card ‹_› M (zero_le_one.trans l1) exists_square_decomposition_of_quartic
        · exact (det_le exists_square_decomposition_of_quartic).trans (nsmul_eq_mul _ _).le
      rw [pow_one, e, mul_one, ← le_div_iff₀' (v.pos d0)]
      refine ciSup_le ?_
      rintro (_ | _) <;> rw [le_div_iff₀' (v.pos d0), ← v.map_mul]
      · exact (congrArg v (mul_one _)).le.trans twm_100
      · exact ((congrArg v (mul_inv_cancel₀ d0)).trans (map_one v)).le.trans (one_le_mul_of_one_le_of_one_le tez_100 (one_le_pow₀ l1))
  have h3 := map_zeta_ratio_inv_action (fun _ : Unit => (1 : Q)) fun _ => .inr rfl
  have h4 := (hk _ _ (fun p : ι × ι => M p.1 p.2) fun _ : Unit => M.det⁻¹).2.2.2.2.2.2.1
  have h5 := Real.log_le_self (Nat.cast_nonneg (Fintype.card ι).factorial)
  have abv_100 := (exists_exponential_counting_parameters nat_matrix_to_real).trans ((Nat.factorial_le (Nat.le_self_pow (by positivity) _)).trans (canonical_height_bound.2.2.1 0 R (R + 2) (le_trans (by omega) (canonical_height_bound.2.1 0 R))))
  rw [zero_add] at abv_100
  generalize exists_ring_maps_with_nilpotent_images 1 R = W at abv_100 ⊢
  obtain ⟨N, n0, n1, power_growth_estimate_of_le_pow⟩ := height_data_reindex _ k (Sum.elim (fun p : ι × ι => M p.1 p.2) fun _ : Unit => M.det⁻¹) fd (by
    rintro (p | _)
    exacts [(row _).1 _, inv_mem (pow_mul_mem_of_span_mul_le k M fun i j => (row i).1 j)])
  refine ⟨N, n0, n1.trans ?_, fun v nonarchimedean_sum_le_one_mul e i j h y m frame_residual => ?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h4.trans ?_) (Nat.cast_nonneg _)
    have h7 : (Fintype.card ι : ℝ) + Fintype.card ι * Fintype.card ι + (Fintype.card ι).factorial ≤ W := by exact_mod_cast abv_100
    have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have c1 : (0 : ℝ) ≤ (Fintype.card ι).factorial := Nat.cast_nonneg _
    rw [Nat.cast_one, one_mul] at h2
    nlinarith [mul_le_mul_of_nonneg_left h1 c0, mul_le_mul_of_nonneg_right h7 H0, mul_nonneg c1 H0, mul_nonneg c0 c0]
  · obtain ⟨c, rfl, hc⟩ := dot_product_singleton_words y m
    have t := power_growth_estimate_of_le_pow v nonarchimedean_sum_le_one_mul e
    refine exists_column_choice_for_det_product nonarchimedean_sum_le_one_mul M d0 (fun i j => t (.inl (i, j))) (t (.inr ())) c i j (fun s n => ?_) frame_residual
    obtain ⟨a, q⟩ := hc s n
    rw [q]
    exact h a fun l => q ▸ t (.inl (s, l))

import P.ScaledWittCoeffMemEvaluationSubmodule_M01594

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102.Pri_101.PolynomialElimination_2
open Finset

private lemma wei_101 {α : Type} [Fintype α] (w : α → ℕ) (f : α →₀ ℕ) :
    Finsupp.weight w f = ∑ a, f a * w a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [smul_eq_mul]

private lemma ref_100 {p m N : ℕ} (I : Mat_100 fun _ : Fin N × Fin N => m + 1)
    (hsupp : ∀ v ∈ I.support, v.1.1.1 ≤ v.1.1.2) {i k : Fin N} (hki : k < i) :
    exists_ring_maps_with_nilpotent_images p I (i, k) = 0 := by
  unfold exists_ring_maps_with_nilpotent_images
  rw [wei_101]
  refine Finset.sum_eq_zero fun v _ => ?_
  split_ifs with h
  · have wed_100 : I v = 0 := by
      by_contra eva_108
      have := hsupp v (Finsupp.mem_support_iff.2 eva_108)
      rw [h] at this
      exact absurd this (not_le.2 hki)
    simp [wed_100]
  · simp

private lemma dia_100 {p m N : ℕ} (I : Mat_100 fun _ : Fin N × Fin N => m + 1) (i : Fin N) :
    exists_ring_maps_with_nilpotent_images p I (i, i) ≤ I ⟨((i, i), 0), Nat.succ_pos m⟩ +
      Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I := by
  set v₀ : RelationTerm (fun _ : Fin N × Fin N => m + 1) := ⟨((i, i), 0), Nat.succ_pos m⟩
  have hv₀ : ∑ v, (if v = v₀ then I v else 0) = I v₀ := by simp
  unfold exists_ring_maps_with_nilpotent_images
  rw [wei_101, wei_101, ← hv₀, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with h he
  · subst he
    simp [v₀]
  · have hl : v.1.2 ≠ 0 := by
      intro h0
      exact he (Subtype.ext (Prod.ext h h0))
    have : p ^ v.1.2 ≤ v.1.2 * p ^ v.1.2 :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hl)
    simpa using Nat.mul_le_mul_left (I v) this
  · simp
  · simp

private lemma card_fin_tail_le (N j : ℕ) :
    (univ.filter fun r : Fin N => j ≤ r.val).card ≤ N - j := by
  calc (univ.filter fun r : Fin N => j ≤ r.val).card
      = ((univ.filter fun r : Fin N => j ≤ r.val).map Fin.valEmbedding).card :=
        (card_map _).symm
    _ ≤ (Finset.Ico j N).card := by
        refine card_le_card fun x hx => ?_
        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact Finset.mem_Ico.2 ⟨ha, a.isLt⟩
    _ = N - j := Nat.card_Ico _ _

private lemma row_101 {N j : ℕ} (t : Fin N → Fin N → ℕ) (P y' : ℕ)
    (ht : ∀ r k, k < r → t r k = 0) (height_bihomogeneous_le : ∀ r, ∑ k, t r k ≤ P)
    (hcol : ∀ k, ∑ r, t r k ≤ P)
    (h_le_3987 : (N - j) * P ≤ ∑ r : Fin N with j ≤ r.val, ∑ k, t r k + y')
    (i : Fin N) (hi : j ≤ i.val) : P ≤ t i i + y' := by
  set S := univ.filter fun r : Fin N => j ≤ r.val with h_loc_17124
  set reduction_parameter_condition := univ.filter fun r : Fin N => i < r with h_arg_6304
  set Moc_103 := S.filter fun r => r < i with h_arg_8834
  have hiS : i ∈ S := by simp [S, hi]
  have h_loc_8176 : i ∉ reduction_parameter_condition := by simp [reduction_parameter_condition]
  have h_loc_14086 : S.erase i = Moc_103 ∪ reduction_parameter_condition := by
    ext r
    simp only [S, Moc_103, reduction_parameter_condition, mem_erase, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨eva_108, hr⟩
      rcases lt_or_gt_of_ne eva_108 with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr h
    · rintro (⟨hr, h⟩ | h)
      · exact ⟨ne_of_lt h, hr⟩
      · exact ⟨ne_of_gt h, le_trans hi (le_of_lt (Fin.lt_def.1 h))⟩
  have hdisj : Disjoint Moc_103 reduction_parameter_condition := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    simp only [Moc_103, reduction_parameter_condition, mem_filter, mem_univ, true_and] at hr hr'
    exact absurd (lt_trans hr.2 hr') (lt_irrefl r)
  have h_loc_14563 : ∑ k, t i k = t i i + ∑ k ∈ reduction_parameter_condition, t i k := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    congr 1
    refine (Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
    · simp only [reduction_parameter_condition, mem_filter, mem_univ, true_and] at hk
      exact mem_erase.2 ⟨ne_of_gt hk, mem_univ k⟩
    · simp only [reduction_parameter_condition, mem_filter, mem_univ, true_and, not_lt] at hk'
      exact ht i k (lt_of_le_of_ne hk' (ne_of_mem_erase hk))
  have h_mem_1246 : ∀ r ∈ reduction_parameter_condition, ∑ k, t r k = ∑ k ∈ reduction_parameter_condition, t r k := by
    intro r hr
    simp only [reduction_parameter_condition, mem_filter, mem_univ, true_and] at hr
    refine (Finset.sum_subset (subset_univ _) fun k _ hk => ?_).symm
    simp only [reduction_parameter_condition, mem_filter, mem_univ, true_and, not_lt] at hk
    exact ht r k (lt_of_le_of_lt hk hr)
  have hcols : ∑ k ∈ reduction_parameter_condition, t i k + ∑ r ∈ reduction_parameter_condition, ∑ k, t r k ≤ reduction_parameter_condition.card * P := by
    rw [sum_congr rfl h_mem_1246]
    calc ∑ k ∈ reduction_parameter_condition, t i k + ∑ r ∈ reduction_parameter_condition, ∑ k ∈ reduction_parameter_condition, t r k
        = ∑ r ∈ insert i reduction_parameter_condition, ∑ k ∈ reduction_parameter_condition, t r k := by rw [sum_insert h_loc_8176]
      _ ≤ ∑ r, ∑ k ∈ reduction_parameter_condition, t r k :=
          sum_le_sum_of_subset (subset_univ _)
      _ = ∑ k ∈ reduction_parameter_condition, ∑ r, t r k := sum_comm
      _ ≤ ∑ _k ∈ reduction_parameter_condition, P := sum_le_sum fun k _ => hcol k
      _ = reduction_parameter_condition.card * P := by rw [sum_const, smul_eq_mul]
  have hlo : ∑ r ∈ Moc_103, ∑ k, t r k ≤ Moc_103.card * P := by
    calc ∑ r ∈ Moc_103, ∑ k, t r k ≤ ∑ _r ∈ Moc_103, P := sum_le_sum fun r _ => height_bihomogeneous_le r
      _ = Moc_103.card * P := by rw [sum_const, smul_eq_mul]
  have hsplit : ∑ r ∈ S, ∑ k, t r k =
      ∑ k, t i k + (∑ r ∈ Moc_103, ∑ k, t r k + ∑ r ∈ reduction_parameter_condition, ∑ k, t r k) := by
    rw [← add_sum_erase _ _ hiS, h_loc_14086, sum_union hdisj]
  have hcard : Moc_103.card + reduction_parameter_condition.card + 1 ≤ N - j := by
    have h1 := card_fin_tail_le N j
    have h2 := card_erase_add_one hiS
    rw [h_loc_14086, card_union_of_disjoint hdisj] at h2
    rw [← h_loc_17124] at h1
    omega
  have hmul : (Moc_103.card + reduction_parameter_condition.card + 1) * P ≤ (N - j) * P := Nat.mul_le_mul_right P hcard
  rw [hsplit, h_loc_14563] at h_le_3987
  nlinarith

theorem prime_exponent_estimate : diagonal_index_lower_bound := by
  intro p _ m N j T y I hsupp hW height_bihomogeneous_le hcol h_le_3987 i hi
  have key : T * p ^ m ≤ exists_ring_maps_with_nilpotent_images p I (i, i) + y * p ^ m :=
    row_101 (fun r k => exists_ring_maps_with_nilpotent_images p I (r, k)) (T * p ^ m) (y * p ^ m)
    (fun r k h => ref_100 I hsupp h) height_bihomogeneous_le hcol (by rw [← mul_assoc]; exact h_le_3987) i hi
  have hd := dia_100 (p := p) I i
  rw [Nat.sub_mul, Nat.sub_mul, one_mul, mul_assoc]
  omega

end w_arith.FixedDegree_1

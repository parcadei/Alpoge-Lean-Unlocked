import P.WittCoordinateLiftWithExtraVar_M80623

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

private lemma relation_weight_eq {p : ℕ} {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (I : Mat_100 fun _ : κ => n) :
    ∑ k, exists_ring_maps_with_nilpotent_images p I k = Finsupp.weight (fun v : RelationTerm fun _ : κ => n => p ^ v.1.2) I := by
  simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [smul_eq_mul, Finset.sum_ite_eq]

private lemma scaled_labels_eq_weight {p m : ℕ} [Fact p.Prime] {ζ : Type} (b : Mat_100 fun _ : ζ => m + 1) :
    finrank_adjoin_le_card_of_galois_labels p 1 b * (p : ℝ) ^ m = (Finsupp.weight (fun v : RelationTerm fun _ : ζ => m + 1 => p ^ v.1.2) b : ℕ) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [exists_monic_division_degree_bound, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private lemma twice_weight_le_index {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : Mat_100 fun _ : κ => m + 1) :
    2 * Finsupp.weight (fun v : RelationTerm fun _ : κ => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have wed_100 : v.1.2 < m + 1 := v.2
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  simp only [smul_eq_mul]
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

private lemma witt_matrix_bound (hS : SeparatingFormFamily.polynomial_elimination_condition_70) {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι κ η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {w : η → WittVector p S} {C : ℕ} (v : Matrix ι κ (WittVector p S))
    (wed_100 : ∀ l a, bounded_adjoin_representation p K (m + 1) w (C : ℕ) (v l a)) (I : Mat_100 fun _ : κ => m + 1)
    (M : AnalyticCoordinateData K (m + 1) (ι × κ)) (hM : ∀ b ∈ M.support, ∀ k, ∑ i, exists_ring_maps_with_nilpotent_images p b (i, k) = exists_ring_maps_with_nilpotent_images p I k) :
    ev K _ (fun q => v q.1 q.2) M ∈ witt_evaluation_submodule p K (m + 1) w
      (C * ((Finsupp.weight (fun z : RelationTerm fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m)) := by
  have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  have exists_weighted_homogeneous_monic_relation : M ∈ weight_filtration_1 p (fun _ : ι × κ => m + 1) K 1
      ((Finsupp.weight (fun z : RelationTerm fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) := by
    rw [weight_filtration_1, mem_restrictSupport_iff]
    intro b hb
    have h1 := scaled_labels_eq_weight (p := p) (m := m) b
    have h2 : Finsupp.weight (fun z : RelationTerm fun _ : ι × κ => m + 1 => p ^ z.1.2) b =
        Finsupp.weight (fun z : RelationTerm fun _ : κ => m + 1 => p ^ z.1.2) I := by
      rw [← relation_weight_eq, ← relation_weight_eq, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hM b hb k
    change finrank_adjoin_le_card_of_galois_labels p 1 b ≤ _
    rw [le_div_iff₀ projection_intertwines_matrix, h1, h2]
  have hmem : ev K _ (fun q => v q.1 q.2) M ∈ witt_evaluation_submodule p K (m + 1) (fun q : ι × κ => v q.1 q.2)
      ((Finsupp.weight (fun z : RelationTerm fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) :=
    Submodule.mem_map_of_mem exists_weighted_homogeneous_monic_relation
  exact (hS p K (m + 1) η S w).2.2.2.2.2.2.2 (ι × κ) _ C _ (fun q => wed_100 q.1 q.2) hmem

private lemma pow_mem_witt_evaluation_submodule_1 (hS : SeparatingFormFamily.polynomial_elimination_condition_70) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {a : ℝ}
    {z : S} (hz : z ∈ witt_evaluation_submodule p K n w a) (r : ℕ) : z ^ r ∈ witt_evaluation_submodule p K n w (r * a) := by
  induction r with
  | zero => simpa using (hS p K n η S w).2.1
  | succ r ih =>
    rw [pow_succ]
    have := (hS p K n η S w).2.2.1 _ _ _ _ ih hz
    convert this using 2
    push_cast
    ring


private lemma constant_coefficient_power (hS : SeparatingFormFamily.polynomial_elimination_condition_70) {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type} [Field K]
    [CharP K p] {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (h : bounded_adjoin_representation p K (m + 1) w (c : ℕ) a) (r : ℕ) :
    a.coeff 0 ^ (r * p ^ m) ∈ witt_evaluation_submodule p K (m + 1) w ((r * c : ℕ) : ℝ) := by
  have h0 := pow_mem_witt_evaluation_submodule_1 hS (h 0 (Nat.succ_pos m)) (r * p ^ m)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  convert h0 using 2
  push_cast
  field_simp
  ring

theorem endpoint_estimate_condition_holds : endpoint_estimate_condition := by
  intro hS hL hId h_loc_24474 p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w h_loc_4613 hu₁
  classical
  obtain ⟨hΓ, hk, -, -, hδ, -, -, wed_100, hu, -, hy⟩ := h_loc_4613
  have hδ1 : δ ≤ 1 := by rcases hδ with h | h <;> omega
  have projection_intertwines_matrix : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h_loc_6758 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast projection_intertwines_matrix
  have hn2 : 2 ≤ (θ + 1) * p ^ m + 1 := by
    have : 1 * p ^ m ≤ (θ + 1) * p ^ m := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Option ι) κ (WittVector p S), ∀ o a, Y o a = y (o, a) :=
    ⟨fun o a => y (o, a), fun _ _ => rfl⟩
  have h_loc_12185 : v = augmented_witt_matrix_1 p x u₁ e δ * Y := by
    ext l a
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [augmented_witt_matrix_1, Option.elim_none, Option.elim_some, hY, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have key : v l a = x l * y (some l, a) * (u * u₁) + u₁ * (e l : WittVector p S) * x l * y (none, a) := by
      have h1 : v l a = u₁ * (u * v l a) := by rw [← mul_assoc, mul_comm u₁ u, hu₁, one_mul]
      rw [h1, wed_100 l a]
      ring
    rw [key, hu₁, mul_one]
    rcases hδ with ⟨rfl, -⟩ | ⟨rfl, h0⟩
    · push_cast
      ring
    · rw [h0]
      push_cast
      ring
  obtain ⟨signed_level_action_growth_bounds, h_arg_5281, h_arg_924⟩ := hL p m Γ K (Option ι) κ (by omega)
  have h_loc_995 : ∀ J' I, ev K _ (fun q => Y q.1 q.2) (signed_level_action_growth_bounds J' I) ≠ 0 → index p m Γ J' ≤ index p m Γ I := by
    intro J' I h
    have eva_108 : signed_level_action_growth_bounds J' I ≠ 0 := fun h0 => h (by rw [h0, map_zero])
    obtain ⟨b, hb⟩ : (signed_level_action_growth_bounds J' I).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
    have := (h_arg_5281 J' I b hb).2.2
    omega
  have h_ne_zero_773 : ∀ J J', (ev K _ (witt_coordinate_lift_with_extra_var p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' ≠ 0 →
      index p m Γ J ≤ index p m Γ J' := by
    intro J J' h
    obtain ⟨h1, -⟩ := h_loc_24474 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    exact h1 h
  have hWr : ∀ I : Mat_100 fun _ : κ => m + 1, index p m Γ I < (θ + 1) * p ^ m →
      ((Finsupp.weight (fun z : RelationTerm fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) : ℝ) / (p : ℝ) ^ m ≤ θ + 1 := by
    intro I hI
    have := twice_weight_le_index (p := p) hΓ I
    rw [div_le_iff₀ h_loc_6758]
    have hle : Finsupp.weight (fun z : RelationTerm fun _ : κ => m + 1 => p ^ z.1.2) I ≤ (θ + 1) * p ^ m := by omega
    exact_mod_cast hle
  refine ⟨fun J I => if index p m Γ I < (θ + 1) * p ^ m then
    ∑ J' ∈ (map_of_equiv_add_smul p m x (augmented_witt_matrix_1 p x u₁ e δ) Q).support,
      (ev K _ (witt_coordinate_lift_with_extra_var p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' *
        ev K _ (fun q => Y q.1 q.2) (signed_level_action_growth_bounds J' I) else 0, ?_, ?_, ?_, ?_⟩
  · intro I hI
    rw [h_loc_12185, (h_arg_924 S Y I).1 ι x _ Q]
    simp only [if_pos hI, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (signed_level_action_growth_bounds J' I) = 0
    · simp [h2]
    · have hle := h_loc_995 J' I h2
      rw [hId p m Γ δ ((θ + 1) * p ^ m + 1) K S ι Q e x u₁ J' hΓ (by omega), Finset.sum_mul]
      exact Finset.sum_congr rfl fun J _ => by ring
  · intro J I h
    simp only at h
    split_ifs at h with hI
    · obtain ⟨J', -, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp eva_108
      exact (h_ne_zero_773 _ _ h1).trans (h_loc_995 _ _ h2)
    · exact absurd rfl h
  · intro J I a ha
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (signed_level_action_growth_bounds J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := h_loc_995 J' I h2
    obtain ⟨-, hP⟩ := h_loc_24474 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP ((θ + 1) * p ^ m) (by omega)
    have height_ratio_le : ((((θ + 1) * p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = θ + 1 := by
      push_cast
      field_simp
    rw [height_ratio_le, show δ * ((θ + 1) * p ^ m) = δ * (θ + 1) * p ^ m by ring] at hP1
    have h_loc_2631 := (hS p K (m + 1) η S w).2.2.2.2.2.2.2 Unit (fun _ => u) c _ (fun _ => hu.1) hP1
    obtain ⟨u₁', h_arg_2993, h_arg_10527⟩ := hu.2
    have h_loc_19245 : u₁ = u₁' := by
      calc u₁ = u₁ * (u * u₁') := by rw [h_arg_2993, mul_one]
        _ = (u * u₁) * u₁' := by ring
        _ = u₁' := by rw [hu₁, one_mul]
    have h_loc_17175 : bounded_adjoin_representation p K (m + 1) w (c : ℕ) u₁ := by rw [h_loc_19245]; exact h_arg_10527
    have hb := constant_coefficient_power hS h_loc_17175 (δ * (θ + 1))
    have analytic_polynomial_condition_of_special_linear : u.coeff 0 * u₁.coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hu₁, WittVector.one_coeff_zero]
    have hM₁ : (ev K _ (witt_coordinate_lift_with_extra_var p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' =
        u₁.coeff 0 ^ (δ * (θ + 1) * p ^ m) * (u.coeff 0 ^ (δ * (θ + 1) * p ^ m) *
          (ev K _ (witt_coordinate_lift_with_extra_var p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J') := by
      rw [← mul_assoc, ← mul_pow, mul_comm (u₁.coeff 0), analytic_polynomial_condition_of_special_linear, one_pow, one_mul]
    have h_loc_1140 := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hb h_loc_2631
    rw [← hM₁] at h_loc_1140
    have h_loc_24219 := witt_matrix_bound (m := m) (w := w) (C := c) hS Y
      (fun o a => by rw [hY]; exact hy _) I (signed_level_action_growth_bounds J' I) fun b hb k => (h_arg_5281 J' I b hb).2.1 k
    have hua := constant_coefficient_power hS hu.1 a
    have szp_100 := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hua
      ((hS p K (m + 1) η S w).2.2.1 _ _ _ _ h_loc_1140 h_loc_24219)
    refine (hS p K (m + 1) η S w).1 ?_ szp_100
    have hW := hWr I hI
    have hX : 2 ≤ c + k + 2 := by omega
    have log_height_nat_cast_le_finrank_mul : a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) ≤ (c + k + 2) ^ 5 := by
      have h_le_3268 : δ * (θ + 1) ≤ θ + 1 := by
        calc δ * (θ + 1) ≤ 1 * (θ + 1) := Nat.mul_le_mul_right _ hδ1
          _ = θ + 1 := one_mul _
      have h1 : a * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : δ * (θ + 1) * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h3 : c * (θ + 1) ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h4 : 4 ≤ (c + k + 2) ^ 3 :=
        calc 4 ≤ 2 ^ 3 := by norm_num
          _ ≤ (c + k + 2) ^ 3 := Nat.pow_le_pow_left hX 3
      calc a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1)
          ≤ 4 * ((c + k + 2) * (c + k + 2)) := by omega
        _ ≤ (c + k + 2) ^ 3 * ((c + k + 2) * (c + k + 2)) := Nat.mul_le_mul_right _ h4
        _ = (c + k + 2) ^ 5 := by ring
    have h_loc_17032 : (c : ℝ) * (((Finsupp.weight (fun z : RelationTerm fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) : ℝ) /
        (p : ℝ) ^ m) ≤ (c : ℝ) * (θ + 1) := mul_le_mul_of_nonneg_left hW (by positivity)
    have h_loc_14127 : ((a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) : ℕ) : ℝ) ≤
        (((c + k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast log_height_nat_cast_le_finrank_mul
    push_cast at h_loc_14127 h_loc_17032 ⊢
    linarith
  · intro J I hJI
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (signed_level_action_growth_bounds J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := h_loc_995 J' I h2
    obtain ⟨-, hP⟩ := h_loc_24474 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP (p ^ m) (by omega)
    have height_ratio_le : (((p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = 1 := by
      push_cast
      exact div_self (ne_of_gt h_loc_6758)
    rw [height_ratio_le] at hP1
    set F := Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y with hF
    have hgen := (hS p K (m + 1) _ S F).2.2.2.1
    have huF : bounded_adjoin_representation p K (m + 1) F ((1 : ℕ) : ℝ) u := by
      simpa [hF] using hgen (Sum.inl (Sum.inl none))
    have h_loc_22416 := (hS p K (m + 1) _ S F).2.2.2.2.2.2.2 Unit (fun _ => u) 1 _ (fun _ => huF) hP1
    have h_loc_14779 := witt_matrix_bound (m := m) (w := F) (C := 1) hS Y
      (fun o a => by rw [hY]; simpa [hF] using hgen (Sum.inr (o, a))) I (signed_level_action_growth_bounds J' I)
      fun b hb k => (h_arg_5281 J' I b hb).2.1 k
    have szp_100 := (hS p K (m + 1) _ S F).2.2.1 _ _ _ _ h_loc_22416 h_loc_14779
    rw [← mul_assoc]
    refine (hS p K (m + 1) _ S F).1 ?_ szp_100
    have hW := hWr I hI
    have log_height_nat_cast_le_finrank_mul : θ + 2 ≤ (k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (k + 2))
    have h_loc_14127 : ((θ + 2 : ℕ) : ℝ) ≤ (((k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast log_height_nat_cast_le_finrank_mul
    push_cast at h_loc_14127 ⊢
    linarith

end w_arith.FixedDegree_1

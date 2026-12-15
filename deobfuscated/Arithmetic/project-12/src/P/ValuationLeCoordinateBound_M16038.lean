import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace polynomial_valuation_statement

theorem valuation_le_coordinate_bound {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ n746359 w u := by
  unfold n746359
  exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem exists_maximal_coordinate {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) : ∃ i, w (u i) = n746359 w u := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  exact ⟨i, by unfold n746359; exact h.symm⟩

theorem quadruple_norm_perm {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    n746359 w (u ∘ σ) = n746359 w u := by
  apply le_antisymm
  · unfold n746359
    exact Finset.sup_le fun i _ => valuation_le_coordinate_bound w u (σ i)
  · conv_lhs => unfold n746359
    refine Finset.sup_le fun i _ => ?_
    have := valuation_le_coordinate_bound w (u ∘ σ) (σ.symm i)
    simpa using this

theorem exists_distinct_equal_valuation {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (k : Fin 4)
    (hk : w (u k) < n746359 w u) :
    ∃ a b, a ≠ b ∧ a ≠ k ∧ b ≠ k ∧ w (u a) = n746359 w u ∧ w (u b) = n746359 w u := by
  obtain ⟨a, ha⟩ := exists_maximal_coordinate w u
  have hak : a ≠ k := by rintro rfl; exact absurd ha (ne_of_lt hk)
  by_contra hno
  have hlt : ∀ b ∈ Finset.univ.erase a, w (u b) < n746359 w u := by
    intro b hb
    refine lt_of_le_of_ne (valuation_le_coordinate_bound w u b) fun hb' => hno ⟨a, b, (Finset.ne_of_mem_erase hb).symm,
      hak, fun h_loc_1268 => ?_, ha, hb'⟩
    subst h_loc_1268
    exact absurd hb' (ne_of_lt hk)
  have eva_108 : n746359 w u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hk)
  have hs := Valuation.map_sum_lt w eva_108 hlt
  have heq : u a = -∑ b ∈ Finset.univ.erase a, u b := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
  have h' := ha
  rw [heq, Valuation.map_neg] at h'
  rw [h'] at hs
  exact lt_irrefl _ hs

theorem exists_perm_with_three_images : ∀ k a b : Fin 4, a ≠ b → a ≠ k → b ≠ k →
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = k ∧ σ 2 = a ∧ σ 3 = b := by
  decide

theorem exists_permuted_valuation_constraint {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (k : Fin 4) :
    ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧ valuation_constraint D w δ q (u ∘ σ) E := by
  by_cases hN : ∃ σ : Equiv.Perm (Fin 4), σ 0 = k ∧ SquareCornerBounds D w (u ∘ σ)
  · obtain ⟨σ, hσ, hn⟩ := hN
    exact ⟨σ, _, hσ, Or.inl ⟨hn, rfl⟩⟩
  push Not at hN
  have h_loc_12630 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = k → ∀ i, ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq i (u ∘ σ)) := by
    intro σ hσ i
    have h0 : ((Equiv.swap 1 i.succ).trans σ) 0 = k := by
      simp only [Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hσ]
    exact hN _ h0
  by_cases hk : w (u k) = n746359 w u
  · refine ⟨Equiv.swap 0 k, _, by simp, Or.inr ⟨h_loc_12630 _ (by simp), Or.inl ⟨?_, rfl⟩⟩⟩
    simp [quadruple_norm_perm, hk]
  · have hlt : w (u k) < n746359 w u := lt_of_le_of_ne (valuation_le_coordinate_bound w u k) hk
    obtain ⟨a, b, hab, hak, h_loc_1268, ha, hb⟩ := exists_distinct_equal_valuation w u hsum k hlt
    obtain ⟨σ, h0, h2, h3⟩ := exists_perm_with_three_images k a b hab hak h_loc_1268
    refine ⟨σ, _, h0, Or.inr ⟨h_loc_12630 σ h0, Or.inr ⟨?_, ?_, ?_, rfl⟩⟩⟩ <;>
      simp [quadruple_norm_perm, h0, h2, h3, ha, hb, hlt]

theorem constraint_difference_of_local_bound (h : NaturalScalarFamilyCondition → valuation_extension_hypothesis → Val fun D u w δ q => ∀ E, valuation_constraint D w δ q u E →
    exists_fixed_tripotent_of_idempotent w u E ≤ arithmetic_compatibility_of_three_comparisons D w δ u ∧ ∀ (σ : Equiv.Perm (Fin 4)) E', σ 0 = 0 → valuation_constraint D w δ q (u ∘ σ) E' →
      exists_fixed_tripotent_of_idempotent w u (E - E') ≤ w 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D w δ u) : tuple_bound_of_parametric_data_and_extension := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr
  exact ⟨fun k => exists_permuted_valuation_constraint D w δ q u hu.eq k, h hA hS K F D u hu w δ q h2 hap hfr⟩

theorem generic_fiber_relations_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (σ : Equiv.Perm (Fin 4)) :
    Com_101 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem quadruple_transform_zero {F : Type} (u : Fin 4 → F) : mul_eq_map_inv_of_inv_eq 0 u = u := by
  unfold mul_eq_map_inv_of_inv_eq
  simp

theorem pp_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold w_arith.LevelSeven_1.pp
  rw [quadruple_norm_perm]
  rfl

theorem valuation_invariant_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u := by
  apply le_antisymm
  · unfold w_arith.LevelSeven_1.f670928
    refine Finset.sup_le fun c _ => ?_
    rw [pp_comp_perm]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · unfold w_arith.LevelSeven_1.f670928
    refine Finset.sup_le fun c _ => ?_
    have e : pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
      rw [pp_comp_perm]
      simp only [Equiv.apply_symm_apply]
    rw [e]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem finite_valuation_of_square_corner_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (h : SquareCornerBounds D w u) : exists_transformed_value_lt_threshold D w u :=
  ⟨0, by rw [quadruple_transform_zero]; exact h.1⟩

theorem valuation_transform_zero {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) : exists_fixed_tripotent_of_idempotent w u 0 = 0 := by
  simp [exists_fixed_tripotent_of_idempotent]

theorem dyadic_valuation_bound_eq_product_bounds (hS : valuation_extension_hypothesis) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q) (i : Fin 3)
    (hi : o153732 D w (mul_eq_map_inv_of_inv_eq i u) < f670928 D w u) : arithmetic_compatibility_of_three_comparisons D w δ u = strict_valuation_product_bounds D w δ (mul_eq_map_inv_of_inv_eq i u) := by
  have wed_100 : Com_101 D (mul_eq_map_inv_of_inv_eq i u) := generic_fiber_relations_perm D u hu (Equiv.swap 1 i.succ)
  obtain ⟨-, h_le_562, -⟩ := hS K F D u hu w δ q h2 hap hfr
  obtain ⟨-, -, hz⟩ := hS K F D (mul_eq_map_inv_of_inv_eq i u) wed_100 w δ q h2 hap hfr
  rw [← h_le_562 (Equiv.swap 1 i.succ)]
  exact hz (lt_of_lt_of_eq hi (valuation_invariant_comp_perm D w u (Equiv.swap 1 i.succ)).symm)

theorem div_le_of_le_mul_right (a b c : Γ) (h : a ≤ c * b) : a / b ≤ c := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · exact (div_le_iff₀ (zero_lt_iff.mpr hb)).mpr h

theorem log_deriv_neg_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem automorphy_neg_neg {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x y : F) :
    sec_103 D δ (-x) (-y) = sec_103 D δ x y + (δ y + δ (-y)) / y / 2 * exists_integral_adjoint_separator D x -
      (δ x + δ (-x)) / x / 2 * exists_integral_adjoint_separator D y := by
  unfold sec_103 symbol exists_integral_adjoint_separator
  rw [map_neg, map_neg]
  ring

theorem normalized_oddness_error_le_one {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (x : F) : w ((δ x + δ (-x)) / x / 2) ≤ 1 := by
  have h0 : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have he : w (δ x + δ (-x)) ≤ w 2 * w x := by
    have := hap.add x (-x)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
    have e : (0 : F) - δ x - δ (-x) = -(δ x + δ (-x)) := by ring
    rwa [e, Valuation.map_neg] at this
  rw [map_div₀, map_div₀]
  refine div_le_of_le_mul_right _ _ _ (div_le_of_le_mul_right _ _ _ ?_)
  rw [one_mul]
  exact he

theorem valuation_automorphy_neg_le_size {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (x y : F) :
    w (sec_103 D δ (-x) (-y)) ≤ size D w δ x y := by
  have blo_104 : w (sec_103 D δ x y) ≤ size D w δ x y := le_max_left _ _
  have hx : w (exists_integral_adjoint_separator D x) ≤ size D w δ x y := le_max_of_le_right (le_max_left _ _)
  have hy : w (exists_integral_adjoint_separator D y) ≤ size D w δ x y := le_max_of_le_right (le_max_right _ _)
  rw [automorphy_neg_neg]
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ blo_104 ?_) ?_
  · rw [map_mul]
    calc _ ≤ 1 * size D w δ x y := mul_le_mul' (normalized_oddness_error_le_one w δ hap y) hx
      _ = _ := one_mul _
  · rw [map_mul]
    calc _ ≤ 1 * size D w δ x y := mul_le_mul' (normalized_oddness_error_le_one w δ hap x) hy
      _ = _ := one_mul _

theorem transfer_valuation_le_size {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (hfr : QuadraticValuationEstimates w δ q) (u : Fin 4 → F) :
    w (transfer_derivation_bounds D δ q u) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 := by
  have blo_104 := valuation_automorphy_neg_le_size D w δ hap (u 1 / u 3) (u 2 / u 3)
  have hx : w (exists_integral_adjoint_separator D (u 1 / u 3)) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) :=
    le_max_of_le_right (le_max_left _ _)
  have hy : w (exists_integral_adjoint_separator D (u 2 / u 3)) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) :=
    le_max_of_le_right (le_max_right _ _)
  have hq : ∀ g, w (q g / g ^ 2) ≤ 1 := fun g => by
    rw [map_div₀, map_pow]
    exact div_le_of_le_mul_right _ _ _ (by rw [one_mul]; exact hfr.bound g)
  unfold transfer_derivation_bounds gram_form_eq_quadratic_of_sum
  rw [neg_div, neg_div, log_deriv_neg_13, log_deriv_neg_13]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' blo_104 2
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 :=
          mul_le_mul' (hq _) (pow_le_pow_left' hy 2)
      _ = _ := one_mul _
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 :=
          mul_le_mul' (hq _) (pow_le_pow_left' hx 2)
      _ = _ := one_mul _
  · rw [map_mul, sq]
    exact mul_le_mul' hx hy

theorem prod_mul_log_deriv_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u k * u l * (u i * u j)) (hN : n746359 w u ≠ 0) :
    w (∏ m, u m) * w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 ≤ f670928 D w u * n746359 w u ^ 4 := by
  have e : pp D w u i j * n746359 w u ^ 2 = w (u i) * w (u j) * w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 := by
    unfold w_arith.LevelSeven_1.pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN), map_mul, map_mul, map_pow]
  have hpp : pp D w u i j ≤ f670928 D w u := by
    unfold w_arith.LevelSeven_1.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  calc w (∏ m, u m) * w (exists_integral_adjoint_separator D (u i / u j)) ^ 7
        = (w (u k) * w (u l)) * (w (u i) * w (u j) * w (exists_integral_adjoint_separator D (u i / u j)) ^ 7) := by
          rw [hP, map_mul, map_mul, map_mul]; ac_rfl
    _ ≤ n746359 w u ^ 2 * (pp D w u i j * n746359 w u ^ 2) := by
          rw [e, sq]
          exact mul_le_mul' (mul_le_mul' (valuation_le_coordinate_bound w u k) (valuation_le_coordinate_bound w u l)) le_rfl
    _ ≤ n746359 w u ^ 2 * (f670928 D w u * n746359 w u ^ 2) := mul_le_mul' le_rfl (mul_le_mul' hpp le_rfl)
    _ = f670928 D w u * n746359 w u ^ 4 := by
          rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]; ac_rfl

theorem size_pow_seven_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hN : n746359 w u ≠ 0) :
    w (∏ m, u m) * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 7 ≤
      max (f670928 D w u) (jacobian_matrix_identity D w δ u) * n746359 w u ^ 4 := by
  have blo_104 : w (∏ m, u m) * w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤
      max (f670928 D w u) (jacobian_matrix_identity D w δ u) * n746359 w u ^ 4 := by
    have e : jacobian_matrix_identity D w δ u * n746359 w u ^ 4 =
        w (∏ m, u m) * w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
      unfold w_arith.LevelSeven_1.jacobian_matrix_identity
      rw [div_mul_cancel₀ _ (pow_ne_zero 4 hN), map_mul, map_pow]
    rw [← e]
    exact mul_le_mul' (le_max_right _ _) le_rfl
  have hx := (prod_mul_log_deriv_le D w u 1 3 0 2 (by rw [Fin.prod_univ_four]; ring) hN).trans
    (mul_le_mul' (le_max_left (f670928 D w u) (jacobian_matrix_identity D w δ u)) le_rfl)
  have hy := (prod_mul_log_deriv_le D w u 2 3 0 1 (by rw [Fin.prod_univ_four]; ring) hN).trans
    (mul_le_mul' (le_max_left (f670928 D w u) (jacobian_matrix_identity D w δ u)) le_rfl)
  unfold w_arith.LevelSeven_1.size
  rcases max_choice (w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) with h | h <;> rw [h]
  · exact blo_104
  · rcases max_choice (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) with h' | h' <;> rw [h']
    · exact hx
    · exact hy

theorem transfer_bound_of_first_max : Val fun D u w δ q => w (u 0) = n746359 w u →
    exists_fixed_tripotent_of_idempotent w u (transfer_derivation_bounds D δ q u / u 0) ≤ max (f670928 D w u) (jacobian_matrix_identity D w δ u) ^ 14 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr h0
  have hN : n746359 w u ≠ 0 := h0 ▸ (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hS := size_pow_seven_bound D w δ u hN
  have hH := transfer_valuation_le_size D w δ q hap hfr u
  have inner : w ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D δ q u / u 0) ^ 7 / u 0) ≤
      max (f670928 D w u) (jacobian_matrix_identity D w δ u) ^ 2 := by
    rw [show (∏ i, u i) ^ 2 * (transfer_derivation_bounds D δ q u / u 0) ^ 7 / u 0 =
        (∏ i, u i) ^ 2 * transfer_derivation_bounds D δ q u ^ 7 / u 0 ^ 8 by ring]
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow, h0]
    refine div_le_of_le_mul_right _ _ _ ?_
    calc w (∏ i, u i) ^ 2 * w (transfer_derivation_bounds D δ q u) ^ 7
          ≤ w (∏ i, u i) ^ 2 * (size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hH 7)
      _ = (w (∏ i, u i) * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 7) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (max (f670928 D w u) (jacobian_matrix_identity D w δ u) * n746359 w u ^ 4) ^ 2 := pow_le_pow_left' hS 2
      _ = max (f670928 D w u) (jacobian_matrix_identity D w δ u) ^ 2 * n746359 w u ^ 8 := by
            rw [mul_pow, ← pow_mul]
  unfold w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent
  calc _ ≤ (max (f670928 D w u) (jacobian_matrix_identity D w δ u) ^ 2) ^ 7 := pow_le_pow_left' inner 7
    _ = _ := by rw [← pow_mul]

theorem delta_neg_add_le_2 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (g : F) : w (δ (-g) + δ g) ≤ w (2 : F) * w g := by
  have h0 : δ 0 = 0 := by
    have h := hap.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, Valuation.map_zero] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have h := hap.add g (-g)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
  have e : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
  rw [e, Valuation.map_neg]
  simpa using h

theorem automorphy_neg_neg_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (h2 : (2 : F) ≠ 0) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (sec_103 D δ (-x) (-y)) ≤ max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) := by
  have e : sec_103 D δ (-x) (-y) = sec_103 D δ x y + (-((δ (-x) + δ x) / (2 * x)) * exists_integral_adjoint_separator D y +
      (δ (-y) + δ y) / (2 * y) * exists_integral_adjoint_separator D x) := by
    simp only [sec_103, symbol, exists_integral_adjoint_separator, map_neg]
    field_simp
    ring
  have exists_norm_reduction : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have k : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / (2 * z)) ≤ 1 := by
    intro z hz
    rw [Valuation.map_div, Valuation.map_mul,
      div_le_one₀ (zero_lt_iff.2 (mul_ne_zero exists_norm_reduction ((Valuation.ne_zero_iff w).2 hz)))]
    exact delta_neg_add_le_2 w δ hap z
  have hR : w (-((δ (-x) + δ x) / (2 * x)) * exists_integral_adjoint_separator D y + (δ (-y) + δ y) / (2 * y) * exists_integral_adjoint_separator D x) ≤
      max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y)) := by
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, Valuation.map_neg]
      exact (mul_le_of_le_one_left' (k x hx)).trans (le_max_right _ _)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' (k y hy)).trans (le_max_left _ _)
  rw [e]
  exact (Valuation.map_add w _ _).trans (max_le_max le_rfl hR)

theorem valuation_gram_le_max {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : QuadraticValuationEstimates w δ q)
    (g h : F) (hg : g ≠ 0) (log_height_linear_family : h ≠ 0) :
    w (gram_form_eq_quadratic_of_sum D δ q g h) ≤ max (w (sec_103 D δ g h)) (max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h))) ^ 2 := by
  have hq : ∀ f : F, f ≠ 0 → w (q f / f ^ 2) ≤ 1 := by
    intro f hf
    rw [Valuation.map_div, Valuation.map_pow,
      div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hf)))]
    exact hfr.bound f
  have hj : w (sec_103 D δ g h) ≤ max (w (sec_103 D δ g h)) (max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h))) :=
    le_max_left _ _
  have h_ne_zero_940 : w (exists_integral_adjoint_separator D g) ≤ max (w (sec_103 D δ g h)) (max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h_le_5712 : w (exists_integral_adjoint_separator D h) ≤ max (w (sec_103 D δ g h)) (max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h))) :=
    (le_max_right _ _).trans (le_max_right _ _)
  unfold gram_form_eq_quadratic_of_sum
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [Valuation.map_pow]
    exact pow_le_pow_left' hj 2
  · rw [Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_of_le_one_left' (hq g hg)).trans (pow_le_pow_left' h_le_5712 2)
  · rw [Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_of_le_one_left' (hq h log_height_linear_family)).trans (pow_le_pow_left' h_ne_zero_940 2)
  · rw [Valuation.map_mul, sq]
    exact mul_le_mul' h_ne_zero_940 h_le_5712

theorem valuation_le_of_factor_le_one {F : Type} [Field F] (w : Valuation F Γ) {X Y : F} (Z : F)
    (e : X = Y * Z) (int_109 : w Z ≤ 1) : w X ≤ w Y := by
  rw [e, Valuation.map_mul]
  exact mul_le_of_le_one_right' int_109

theorem valuation_mul_add_pow_seven_le {F : Type} [Field F] (w : Valuation F Γ) (c T1 adjoint_translation_formula : F) (M : Γ)
    (h1 : w (c * T1 ^ 7) ≤ M) (h2 : w (c * adjoint_translation_formula ^ 7) ≤ M) : w (c * (T1 + adjoint_translation_formula) ^ 7) ≤ M := by
  rcases le_total (w T1) (w adjoint_translation_formula) with h | h
  · have hs : w (T1 + adjoint_translation_formula) ≤ w adjoint_translation_formula := Valuation.map_add_le w h le_rfl
    refine le_trans ?_ h2
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hs 7)
  · have hs : w (T1 + adjoint_translation_formula) ≤ w T1 := Valuation.map_add_le w le_rfl h
    refine le_trans ?_ h1
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hs 7)


theorem transfer_bound_of_last_pair_max : Val fun D u w δ q => w (u 2) = n746359 w u → w (u 3) = n746359 w u →
    exists_fixed_tripotent_of_idempotent w u (u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2) ≤
      max (f670928 D w u) (jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 2)) ^ 14 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr h2' h_loc_24669
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hN2 : w (u 2) ≠ 0 := (Valuation.ne_zero_iff w).2 hu2
  have size_le_theta_pow : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
  have h_loc_5483 : w (u 0 / u 3) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 size_le_theta_pow), h_loc_24669]
    exact valuation_le_coordinate_bound w u 0
  have h13 : w (u 1 / u 3) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 size_le_theta_pow), h_loc_24669]
    exact valuation_le_coordinate_bound w u 1
  have h32 : w (u 3 / u 2) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 hN2), h2', h_loc_24669]
  have hpp : ∀ i j, pp D w u i j = w (u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7 / u 3 ^ 2) := by
    intro i j
    unfold w_arith.LevelSeven_1.pp
    rw [Valuation.map_div, Valuation.map_pow, h_loc_24669]
  have hep : ∀ i j, w (u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7 / u 3 ^ 2) ≤ f670928 D w u := fun i j => by
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hs0 : (Equiv.swap (0 : Fin 4) 2) 0 = 2 := by decide
  have hs1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := by decide
  have det_eq_weight_two_minor : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := by decide
  have h_le_7763 : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := by decide
  have hjk : jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 2) =
      w (u 0 * u 1 * u 2 * u 3 * sec_103 D δ (u 1 / u 3) (u 0 / u 3) ^ 7 / u 3 ^ 4) := by
    unfold w_arith.LevelSeven_1.jacobian_matrix_identity
    rw [quadruple_norm_perm, Valuation.map_div (x := u 0 * u 1 * u 2 * u 3 * _), Valuation.map_pow, h_loc_24669]
    simp only [Fin.prod_univ_four, Function.comp_apply, hs0, hs1, det_eq_weight_two_minor, h_le_7763]
    ring_nf
  have h_loc_12741 : transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) = gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    simp only [transfer_derivation_bounds, Function.comp_apply, hs1, det_eq_weight_two_minor, h_le_7763]
  have sum_range_double_even_odd : ∀ x : F, exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by
    intro x
    simp only [exists_integral_adjoint_separator, map_neg, neg_div_neg_eq]
  have hH : w (transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2)) ≤ max (w (sec_103 D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 0 / u 3)))) ^ 2 := by
    rw [h_loc_12741]
    refine (valuation_gram_le_max D w δ q hfr _ _ (div_ne_zero (neg_ne_zero.2 hu1) hu3)
      (div_ne_zero (neg_ne_zero.2 hu0) hu3)).trans (pow_le_pow_left' ?_ 2)
    rw [neg_div, neg_div, sum_range_double_even_odd, sum_range_double_even_odd]
    exact max_le (automorphy_neg_neg_bound D w δ hap h_loc_7101 _ _ (div_ne_zero hu1 hu3)
      (div_ne_zero hu0 hu3)) (le_max_right _ _)
  unfold exists_fixed_tripotent_of_idempotent
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  refine pow_le_pow_left' ?_ 7
  have aeval_tower_eq_eval_map : ∀ E : F, (∏ i, u i) ^ 2 * E ^ 7 / u 0 =
      u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * E ^ 7 := by
    intro E
    rw [Fin.prod_univ_four]
    field_simp
  rw [aeval_tower_eq_eval_map]
  apply valuation_mul_add_pow_seven_le
  ·
    have e1 : u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 *
        (u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2) ^ 7 =
        u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14 *
        transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) ^ 7 := by
      field_simp
    rw [e1, Valuation.map_mul, Valuation.map_pow]
    refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' hH 7)) ?_
    have t1 : ∀ Z : F, w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14 * Z ^ 14) ≤
        max (f670928 D w u) (jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 2)) ^ 2 →
        w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14) * (w Z ^ 2) ^ 7 ≤
        max (f670928 D w u) (jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 2)) ^ 2 := by
      intro Z h
      rw [← pow_mul, ← Valuation.map_pow, ← Valuation.map_mul]
      exact h
    rcases max_choice (w (sec_103 D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 0 / u 3)))) with hm | hm <;> rw [hm]
    · apply t1
      refine le_trans ?_ (pow_le_pow_left' (le_max_right _ _) 2)
      rw [hjk, ← Valuation.map_pow]
      refine valuation_le_of_factor_le_one w ((u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 14) ?_ ?_
      · field_simp
      · rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
        exact mul_le_one' (pow_le_one' h_loc_5483 6) (pow_le_one' h32 14)
    · rcases max_choice (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 0 / u 3))) with hm' | hm' <;>
        rw [hm']
      · apply t1
        refine le_trans ?_ (pow_le_pow_left' ((hep 1 3).trans (le_max_left _ _)) 2)
        rw [← Valuation.map_pow]
        refine valuation_le_of_factor_le_one w ((u 0 / u 3) ^ 8 * (u 3 / u 2) ^ 12) ?_ ?_
        · field_simp
        · rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
          exact mul_le_one' (pow_le_one' h_loc_5483 8) (pow_le_one' h32 12)
      · apply t1
        refine le_trans ?_ (pow_le_pow_left' ((hep 0 3).trans (le_max_left _ _)) 2)
        rw [← Valuation.map_pow]
        refine valuation_le_of_factor_le_one w ((u 0 / u 3) ^ 6 * (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 12)
          ?_ ?_
        · field_simp
        · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
            Valuation.map_pow]
          exact mul_le_one' (mul_le_one' (pow_le_one' h_loc_5483 6) (pow_le_one' h13 2))
            (pow_le_one' h32 12)
  ·
    have e2 : u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * (exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2) ^ 7
        = u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / u 2 ^ 7 * recursive_weight_bound D u ^ 7 := by
      field_simp
    rw [e2, Valuation.map_mul, Valuation.map_pow]
    have hG : w (recursive_weight_bound D u) ≤ max (w (exists_integral_adjoint_separator D (u 0 / u 1))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) := by
      unfold recursive_weight_bound
      exact Valuation.map_add w _ _
    refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' hG 7)) ?_
    have t2 : ∀ (Z : F) (T : Γ), w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 *
        exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / u 2 ^ 7 * Z ^ 7) ≤ T →
        w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / u 2 ^ 7) * w Z ^ 7 ≤ T := by
      intro Z T h
      rw [← Valuation.map_pow, ← Valuation.map_mul]
      exact h
    refine le_trans ?_ ((pow_le_pow_left' (le_max_left _ _) 2).trans_eq' (sq _))
    rcases max_choice (w (exists_integral_adjoint_separator D (u 0 / u 1))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) with hm | hm <;> rw [hm] <;>
      apply t2
    · refine le_trans ?_ (mul_le_mul' (hep 1 3) (hep 0 1))
      rw [← Valuation.map_mul]
      refine valuation_le_of_factor_le_one w ((u 3 / u 2) ^ 5) ?_ ?_
      · field_simp
      · rw [Valuation.map_pow]
        exact pow_le_one' h32 5
    · refine le_trans ?_ (mul_le_mul' (hep 1 3) (hep 2 3))
      rw [← Valuation.map_mul]
      refine valuation_le_of_factor_le_one w (u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6) ?_ ?_
      · field_simp
      · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
        exact mul_le_one' (mul_le_one' h_loc_5483 h13) (pow_le_one' h32 6)

theorem valuation_test_element_expansion : IterateGrowthBounds fun {_ F} _ _ _ D u => ∀ δ q : F → F,
    valuation_test_element D δ q u = (((u 0 + u 1) / u 3 * sec_103 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * exists_integral_adjoint_separator D (-u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (-u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      u 0 / u 3 * exists_integral_adjoint_separator D (-u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1)) / (u 2 / u 3) ^ 2 := by
  intro K F _ _ _ _ _ D u hu δ q
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hei_103 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hb : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by
    field_simp
    linear_combination hs
  unfold valuation_test_element
  dsimp only
  rw [hb, neg_sq]
  congr 1
  unfold gram_form_eq_quadratic_of_sum exists_integral_adjoint_separator
  simp only [Derivation.leibniz_div, map_add, map_neg, smul_eq_mul]
  field_simp
  ring

theorem mul_le_mul_pair {a b c d : Γ} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  (mul_le_mul_left h1 c).trans (mul_le_mul_right h2 b)

theorem le_of_mul_le_mul_right_of_ne_zero {x y k : Γ} (hk : k ≠ 0) (h : x * k ≤ y * k) : x ≤ y :=
  (mul_le_mul_iff_left₀ (zero_lt_iff.2 hk)).1 h

theorem seventh_power_bound_mono {a c M s t : Γ} (hst : s ≤ t) (h : c ^ 4 * t ^ 7 ≤ M * a ^ 4) :
    c ^ 4 * s ^ 7 ≤ M * a ^ 4 :=
  le_trans (mul_le_mul_right (pow_le_pow_left' hst 7) _) h

theorem seventh_power_le_mixed_product {a b c : Γ} (hba : b ≤ a) (hbc : b ≤ c) (i : ℕ) (hi : i ≤ 7) :
    b ^ 7 ≤ a ^ i * c ^ (7 - i) := by
  have e : b ^ 7 = b ^ i * b ^ (7 - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [e]
  exact mul_le_mul_pair (pow_le_pow_left' hba i) (pow_le_pow_left' hbc _)

theorem seventh_power_balance {a c N b e first_threshold_lower_bound s Z : Γ} (hN : N = max a c) (hs : s * N = min a c)
    (hba : b ≤ a) (hbc : b ≤ c) (IntegralValuations_4 : a * c * first_threshold_lower_bound ^ 7 ≤ e * N ^ 2)
    (int_109 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) :
    (a * c * first_threshold_lower_bound ^ 7) ^ 2 * b ^ 14 ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    rw [min_eq_right hca] at hs
    subst N
    calc (a * c * first_threshold_lower_bound ^ 7) ^ 2 * b ^ 14 ≤ (e * a ^ 2) ^ 2 * b ^ 14 :=
          mul_le_mul_left (pow_le_pow_left' IntegralValuations_4 2) _
      _ = Z * s ^ 5 * a ^ 7 * (a ^ 4 * b ^ 7) := by
          rw [int_109]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * a ^ 4 * ((s * a) ^ 5 * (a ^ 2 * b ^ 7)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * a ^ 4 * (c ^ 5 * (a ^ 2 * b ^ 7)) := by rw [hs]
      _ ≤ Z * a ^ 4 * (c ^ 5 * (a ^ 2 * c ^ 7)) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' hbc 7) _) _) _
      _ = Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
  · rw [max_eq_right hac] at hN
    rw [min_eq_left hac] at hs
    subst N
    have h_le_5509 := seventh_power_le_mixed_product hba hbc 1 (by norm_num)
    calc (a * c * first_threshold_lower_bound ^ 7) ^ 2 * b ^ 14 ≤ (e * c ^ 2) ^ 2 * b ^ 14 :=
          mul_le_mul_left (pow_le_pow_left' IntegralValuations_4 2) _
      _ = Z * s ^ 5 * c ^ 7 * (c ^ 4 * b ^ 7) := by
          rw [int_109]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * ((s * c) ^ 5 * (c ^ 6 * b ^ 7)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * (a ^ 5 * (c ^ 6 * b ^ 7)) := by rw [hs]
      _ ≤ Z * (a ^ 5 * (c ^ 6 * (a ^ 1 * c ^ (7 - 1)))) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right h_le_5509 _) _) _
      _ = Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel

theorem seventh_power_interpolation_bound {a c N b e first_threshold_lower_bound s Z M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0) (hN : N = max a c)
    (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (IntegralValuations_4 : a * c * first_threshold_lower_bound ^ 7 ≤ e * N ^ 2)
    (int_109 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (h_le_4271 : Z ≤ M) (ht : c ^ 2 * t ≤ b ^ 2 * first_threshold_lower_bound ^ 2) :
    c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  apply le_of_mul_le_mul_right_of_ne_zero (k := a ^ 2 * c ^ 12) (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
  calc c ^ 4 * t ^ 7 * (a ^ 2 * c ^ 12) = (c ^ 2 * t) ^ 7 * (a ^ 2 * c ^ 2) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ (b ^ 2 * first_threshold_lower_bound ^ 2) ^ 7 * (a ^ 2 * c ^ 2) := mul_le_mul_left (pow_le_pow_left' ht 7) _
    _ = (a * c * first_threshold_lower_bound ^ 7) ^ 2 * b ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := seventh_power_balance hN hs hba hbc IntegralValuations_4 int_109
    _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 12) := mul_le_mul_left (mul_le_mul_left h_le_4271 _) _

theorem square_product_estimate {a c N b e n h_ne_zero_217 first_threshold_lower_bound h_le_3729 s Z M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (eva_108 : n ≤ e)
    (h_le_6448 : a ^ 2 * h_ne_zero_217 ^ 7 ≤ n * N ^ 2) (H23 : c ^ 2 * h_le_3729 ^ 7 ≤ n * N ^ 2)
    (IntegralValuations_4 : a * c * first_threshold_lower_bound ^ 7 ≤ e * N ^ 2) (two_mul_I_ne_zero : c * h_le_3729 ≤ max (b * first_threshold_lower_bound) (a * h_ne_zero_217))
    (int_109 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (hM1 : e * n ≤ M) (h_le_4271 : Z ≤ M)
    (ht : t ≤ h_le_3729 ^ 2) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  refine seventh_power_bound_mono ht ?_
  have hT := seventh_power_balance hN hs hba hbc IntegralValuations_4 int_109
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    subst N
    calc c ^ 4 * (h_le_3729 ^ 2) ^ 7 = (c ^ 2 * h_le_3729 ^ 7) ^ 2 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (n * a ^ 2) ^ 2 := pow_le_pow_left' H23 2
      _ = n * n * a ^ 4 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ M * a ^ 4 := mul_le_mul_left ((mul_le_mul_left eva_108 _).trans hM1) _
  · rw [max_eq_right hac] at hN
    subst N
    rcases le_max_iff.1 two_mul_I_ne_zero with h | h
    · apply le_of_mul_le_mul_right_of_ne_zero (k := a ^ 2 * c ^ 12)
        (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
      calc c ^ 4 * (h_le_3729 ^ 2) ^ 7 * (a ^ 2 * c ^ 12) = (c * h_le_3729) ^ 14 * (a ^ 2 * c ^ 2) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (b * first_threshold_lower_bound) ^ 14 * (a ^ 2 * c ^ 2) := mul_le_mul_left (pow_le_pow_left' h 14) _
        _ = (a * c * first_threshold_lower_bound ^ 7) ^ 2 * b ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := hT
        _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 12) := mul_le_mul_left (mul_le_mul_left h_le_4271 _) _
    · apply le_of_mul_le_mul_right_of_ne_zero (k := c ^ 10) (pow_ne_zero _ hc)
      calc c ^ 4 * (h_le_3729 ^ 2) ^ 7 * c ^ 10 = (c * h_le_3729) ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * h_ne_zero_217) ^ 14 := pow_le_pow_left' h 14
        _ = (a ^ 2 * h_ne_zero_217 ^ 7) ^ 2 * a ^ 10 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (n * c ^ 2) ^ 2 * a ^ 10 := mul_le_mul_left (pow_le_pow_left' h_le_6448 2) _
        _ = n * (a ^ 6 * c ^ 4) * (n * a ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ e * (c ^ 6 * c ^ 4) * (n * a ^ 4) :=
          mul_le_mul_left (mul_le_mul_pair eva_108 (mul_le_mul_left (pow_le_pow_left' hac 6) _)) _
        _ = e * n * a ^ 4 * c ^ 10 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * c ^ 10 := mul_le_mul_left (mul_le_mul_left hM1 _) _

theorem max_weight_product_bound {a c N b e n first_threshold_lower_bound h_le_3729 M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hba : b ≤ a) (hbc : b ≤ c)
    (H23 : c ^ 2 * h_le_3729 ^ 7 ≤ n * N ^ 2) (IntegralValuations_4 : a * c * first_threshold_lower_bound ^ 7 ≤ e * N ^ 2) (hM1 : e * n ≤ M)
    (ht : c * t ≤ b * first_threshold_lower_bound * h_le_3729) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  apply le_of_mul_le_mul_right_of_ne_zero (k := a * c ^ 10) (mul_ne_zero ha (pow_ne_zero _ hc))
  have key : c ^ 4 * t ^ 7 * (a * c ^ 10) ≤ a * c * first_threshold_lower_bound ^ 7 * (c ^ 2 * h_le_3729 ^ 7) * (b ^ 7 * c ^ 4) :=
    calc c ^ 4 * t ^ 7 * (a * c ^ 10) = (c * t) ^ 7 * (a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (b * first_threshold_lower_bound * h_le_3729) ^ 7 * (a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' ht 7) _
      _ = a * c * first_threshold_lower_bound ^ 7 * (c ^ 2 * h_le_3729 ^ 7) * (b ^ 7 * c ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
  refine key.trans ?_
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left hM1 _) _)
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    subst N
    have h_le_5509 := seventh_power_le_mixed_product hba hbc 1 (by norm_num)
    calc a * c * first_threshold_lower_bound ^ 7 * (c ^ 2 * h_le_3729 ^ 7) * (b ^ 7 * c ^ 4)
        ≤ e * a ^ 2 * (n * a ^ 2) * (a ^ 1 * c ^ (7 - 1) * c ^ 4) :=
          mul_le_mul_pair (mul_le_mul_pair IntegralValuations_4 H23) (mul_le_mul_left h_le_5509 _)
      _ = e * n * a ^ 4 * (a * c ^ 10) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel
  · rw [max_eq_right hac] at hN
    subst N
    have h_le_5509 := seventh_power_le_mixed_product hba hbc 5 (by norm_num)
    calc a * c * first_threshold_lower_bound ^ 7 * (c ^ 2 * h_le_3729 ^ 7) * (b ^ 7 * c ^ 4)
        ≤ e * c ^ 2 * (n * c ^ 2) * (a ^ 5 * c ^ (7 - 5) * c ^ 4) :=
          mul_le_mul_pair (mul_le_mul_pair IntegralValuations_4 H23) (mul_le_mul_left h_le_5509 _)
      _ = e * n * a ^ 4 * (a * c ^ 10) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel

theorem mixed_weight_interpolation_bound {a c N b e n h_ne_zero_217 first_threshold_lower_bound h_le_3729 s Z M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (h_le_6448 : a ^ 2 * h_ne_zero_217 ^ 7 ≤ n * N ^ 2)
    (H23 : c ^ 2 * h_le_3729 ^ 7 ≤ n * N ^ 2) (IntegralValuations_4 : a * c * first_threshold_lower_bound ^ 7 ≤ e * N ^ 2)
    (sublattice_degree_inequalities : a * h_ne_zero_217 ≤ max (b * first_threshold_lower_bound) (c * h_le_3729)) (int_109 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2)
    (hM1 : e * n ≤ M) (h_le_4271 : Z ≤ M) (ht : c * t ≤ a * first_threshold_lower_bound * h_ne_zero_217) :
    c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    rw [min_eq_right hca] at hs
    subst N
    rcases le_max_iff.1 sublattice_degree_inequalities with h | h
    · apply le_of_mul_le_mul_right_of_ne_zero (k := a ^ 2 * c ^ 9)
        (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
      calc c ^ 4 * t ^ 7 * (a ^ 2 * c ^ 9) = (c * t) ^ 7 * (a ^ 2 * c ^ 6) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * first_threshold_lower_bound * h_ne_zero_217) ^ 7 * (a ^ 2 * c ^ 6) := mul_le_mul_left (pow_le_pow_left' ht 7) _
        _ = (a * h_ne_zero_217) ^ 7 * (first_threshold_lower_bound ^ 7 * a ^ 2 * c ^ 6) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (b * first_threshold_lower_bound) ^ 7 * (first_threshold_lower_bound ^ 7 * a ^ 2 * c ^ 6) := mul_le_mul_left (pow_le_pow_left' h 7) _
        _ = (a * c * first_threshold_lower_bound ^ 7) ^ 2 * (b ^ 7 * c ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (e * a ^ 2) ^ 2 * (b ^ 7 * c ^ 4) := mul_le_mul_left (pow_le_pow_left' IntegralValuations_4 2) _
        _ = Z * s ^ 5 * a ^ 7 * (a ^ 4 * c ^ 4) := by
          rw [int_109]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
        _ = Z * a ^ 4 * ((s * a) ^ 5 * (a ^ 2 * c ^ 4)) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ = Z * a ^ 4 * (c ^ 5 * (a ^ 2 * c ^ 4)) := by rw [hs]
        _ = Z * a ^ 4 * (a ^ 2 * c ^ 9) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 9) := mul_le_mul_left (mul_le_mul_left h_le_4271 _) _
    · apply le_of_mul_le_mul_right_of_ne_zero (k := a * c ^ 10) (mul_ne_zero ha (pow_ne_zero _ hc))
      calc c ^ 4 * t ^ 7 * (a * c ^ 10) = (c * t) ^ 7 * (a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * first_threshold_lower_bound * h_ne_zero_217) ^ 7 * (a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' ht 7) _
        _ = (a * h_ne_zero_217) ^ 7 * (first_threshold_lower_bound ^ 7 * a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (c * h_le_3729) ^ 7 * (first_threshold_lower_bound ^ 7 * a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' h 7) _
        _ = a * c * first_threshold_lower_bound ^ 7 * (c ^ 2 * h_le_3729 ^ 7) * (c * c ^ 10) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ e * a ^ 2 * (n * a ^ 2) * (a * c ^ 10) :=
          mul_le_mul_pair (mul_le_mul_pair IntegralValuations_4 H23) (mul_le_mul_left hca _)
        _ = e * n * a ^ 4 * (a * c ^ 10) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * (a * c ^ 10) := mul_le_mul_left (mul_le_mul_left hM1 _) _
  · rw [max_eq_right hac] at hN
    subst N
    apply le_of_mul_le_mul_right_of_ne_zero (k := c ^ 7) (pow_ne_zero _ hc)
    calc c ^ 4 * t ^ 7 * c ^ 7 = (c * t) ^ 7 * c ^ 4 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (a * first_threshold_lower_bound * h_ne_zero_217) ^ 7 * c ^ 4 := mul_le_mul_left (pow_le_pow_left' ht 7) _
      _ = a * c * first_threshold_lower_bound ^ 7 * (a ^ 2 * h_ne_zero_217 ^ 7) * (a ^ 4 * c ^ 3) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ e * c ^ 2 * (n * c ^ 2) * (a ^ 4 * c ^ 3) :=
          mul_le_mul_left (mul_le_mul_pair IntegralValuations_4 h_le_6448) _
      _ = e * n * a ^ 4 * c ^ 7 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ M * a ^ 4 * c ^ 7 := mul_le_mul_left (mul_le_mul_left hM1 _) _

theorem combined_weight_bound {a c N b e n h_ne_zero_217 first_threshold_lower_bound h_le_3729 s Z M t j valuation_threshold_1 : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (eva_108 : n ≤ e)
    (h_le_6448 : a ^ 2 * h_ne_zero_217 ^ 7 ≤ n * N ^ 2) (H23 : c ^ 2 * h_le_3729 ^ 7 ≤ n * N ^ 2)
    (IntegralValuations_4 : a * c * first_threshold_lower_bound ^ 7 ≤ e * N ^ 2) (two_mul_I_ne_zero : c * h_le_3729 ≤ max (b * first_threshold_lower_bound) (a * h_ne_zero_217))
    (int_109 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (hjs : valuation_threshold_1 = a ^ 2 * c ^ 2 * j ^ 7 * N ^ 3)
    (hM1 : e * n ≤ M) (h_le_4271 : Z ≤ M) (h_loc_17493 : valuation_threshold_1 ^ 2 ≤ M)
    (ht : t ≤ max (j * a) h_le_3729 ^ 2) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  rcases max_choice (j * a) h_le_3729 with h | h <;> rw [h] at ht
  · have haN : a ≤ N := hN ▸ le_max_left a c
    calc c ^ 4 * t ^ 7 ≤ c ^ 4 * ((j * a) ^ 2) ^ 7 := mul_le_mul_right (pow_le_pow_left' ht 7) _
      _ = c ^ 4 * j ^ 14 * a ^ 8 * a ^ 6 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ c ^ 4 * j ^ 14 * a ^ 8 * N ^ 6 := mul_le_mul_right (pow_le_pow_left' haN 6) _
      _ = valuation_threshold_1 ^ 2 * a ^ 4 := by
          rw [hjs]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ ≤ M * a ^ 4 := mul_le_mul_left h_loc_17493 _
  · exact square_product_estimate ha hc hN hs hba hbc eva_108 h_le_6448 H23 IntegralValuations_4 two_mul_I_ne_zero int_109 hM1 h_le_4271 ht

theorem normalized_seventh_power_le {a c t M : Γ} (ha : a ≠ 0) (h : c ^ 4 * t ^ 7 ≤ M * a ^ 4) :
    (a * a * c * c) ^ 2 * (t / a) ^ 7 / a ≤ M := by
  rw [div_le_iff₀ (zero_lt_iff.2 ha), div_pow, mul_div_assoc',
    div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 7 ha))]
  calc (a * a * c * c) ^ 2 * t ^ 7 = a ^ 4 * (c ^ 4 * t ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ a ^ 4 * (M * a ^ 4) := mul_le_mul_right h _
    _ = M * a * a ^ 7 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel

theorem scaled_seventh_bound_add {F : Type} [Field F] (w : Valuation F Γ) {a c M : Γ} {x y : F}
    (hx : c ^ 4 * w x ^ 7 ≤ M * a ^ 4) (hy : c ^ 4 * w y ^ 7 ≤ M * a ^ 4) :
    c ^ 4 * w (x + y) ^ 7 ≤ M * a ^ 4 := by
  rcases le_total (w x) (w y) with h | h
  · exact seventh_power_bound_mono ((w.map_add x y).trans (max_le h le_rfl)) hy
  · exact seventh_power_bound_mono ((w.map_add x y).trans (max_le le_rfl h)) hx

theorem log_deriv_div_explicit_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : exists_integral_adjoint_separator D (g / h) = D g / g - D h / h := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem log_deriv_neg_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem deriv_eq_mul_log_deriv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g : F} (hg : g ≠ 0) : D g = g * exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator
  rw [mul_div_cancel₀ _ hg]

theorem automorphy_neg_left {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {x b : F} (hx : x ≠ 0) (hb : b ≠ 0) (h2 : (2 : F) ≠ 0) :
    sec_103 D δ (-x) b = sec_103 D δ x b - (δ (-x) + δ x) / 2 * D b / x / b := by
  unfold sec_103 symbol
  rw [map_neg]
  generalize δ (-x) = A
  generalize δ x = B
  generalize δ b = C
  generalize D b = E
  generalize D x = G
  field_simp
  ring

theorem square_corner_test_estimate : NaturalScalarFamilyCondition → valuation_extension_hypothesis → Val fun D u w δ q => SquareCornerBounds D w u →
    exists_fixed_tripotent_of_idempotent w u ((((u 0 + u 1) / u 3 * sec_103 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * exists_integral_adjoint_separator D (-u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (-u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      u 0 / u 3 * exists_integral_adjoint_separator D (-u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1)) / (u 2 / u 3) ^ 2 / u 0) ≤ strict_valuation_product_bounds D w δ u := by
  intro _ _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr h_loc_25078
  obtain ⟨-, hb1, h_mem_2364⟩ := id h_loc_25078
  have eva_108 := hu.ne
  have h_le_1065 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hbe : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hw1 : w (u 1) = w (u 0) := by
    have e : u 0 = (u 0 + u 1) + -u 1 := by ring
    have h := Valuation.map_add_eq_of_lt_right w (x := u 0 + u 1) (y := -u 1)
      (by rwa [Valuation.map_neg])
    rw [← e, Valuation.map_neg] at h
    exact h.symm
  have exists_norm_reduction : w (u 2) = w (u 3) := by
    have e : u 2 = -(u 0 + u 1) + -u 3 := by linear_combination h_le_1065
    have h := Valuation.map_add_eq_of_lt_right w (x := -(u 0 + u 1)) (y := -u 3)
      (by rwa [Valuation.map_neg, Valuation.map_neg])
    rw [← e, Valuation.map_neg] at h
    exact h
  have ha0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (eva_108 0)
  have hc0 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (eva_108 3)
  have h_mem_1609 : n746359 w u = max (w (u 0)) (w (u 3)) := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := exists_maximal_coordinate w u
      rw [← hi]
      fin_cases i <;> simp [hw1, exists_norm_reduction]
    · exact max_le (valuation_le_coordinate_bound w u 0) (valuation_le_coordinate_bound w u 3)
  have lie_103 : n746359 w u ≠ 0 := by
    rw [h_mem_1609]
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha0) (le_max_left _ _))
  have hpp : ∀ i j, w (u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7) = w_arith.LevelSeven_1.pp D w u i j * n746359 w u ^ 2 :=
    fun i j => by
      unfold w_arith.LevelSeven_1.pp
      exact (div_mul_cancel₀ _ (pow_ne_zero _ lie_103)).symm
  have hep : ∀ i j, w_arith.LevelSeven_1.pp D w u i j ≤ w_arith.LevelSeven_1.f670928 D w u := fun i j => by
    unfold w_arith.LevelSeven_1.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))
  have h_le_2298 : w_arith.LevelSeven_1.o153732 D w u ≤ w_arith.LevelSeven_1.f670928 D w u := by
    unfold w_arith.LevelSeven_1.o153732
    exact max_le (hep 0 1) (hep 2 3)
  have h_le_6448 : w (u 0) ^ 2 * w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7 ≤ w_arith.LevelSeven_1.o153732 D w u * n746359 w u ^ 2 := by
    have h := hpp 0 1
    rw [map_mul, map_mul, map_pow, hw1] at h
    rw [pow_two, h]
    exact mul_le_mul_left (by unfold w_arith.LevelSeven_1.o153732; exact le_max_left _ _) _
  have H23 : w (u 3) ^ 2 * w (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 7 ≤ w_arith.LevelSeven_1.o153732 D w u * n746359 w u ^ 2 := by
    have h := hpp 2 3
    rw [map_mul, map_mul, map_pow, exists_norm_reduction] at h
    rw [pow_two, h]
    exact mul_le_mul_left (by unfold w_arith.LevelSeven_1.o153732; exact le_max_right _ _) _
  have IntegralValuations_4 : w (u 0) * w (u 3) * w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 ≤ w_arith.LevelSeven_1.f670928 D w u * n746359 w u ^ 2 := by
    have h := hpp 1 3
    rw [map_mul, map_mul, map_pow, hw1] at h
    rw [h]
    exact mul_le_mul_left (hep 1 3) _
  have aev_102 : scaled_from_cols_weight_le w u * n746359 w u = min (w (u 0)) (w (u 3)) := by
    unfold w_arith.PolyValuations.scaled_from_cols_weight_le
    rw [hw1, exists_norm_reduction, max_self, max_self]
    exact div_mul_cancel₀ _ lie_103
  have hne_108 : scaled_from_cols_weight_le w u ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at aev_102
    rcases min_choice (w (u 0)) (w (u 3)) with h | h <;> rw [h] at aev_102
    · exact ha0 aev_102.symm
    · exact hc0 aev_102.symm
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h_le_1065, map_zero]
  have local_valuation_transfer_of_variable_family : (u 0 + u 1) * exists_integral_adjoint_separator D (u 1 / u 3) + u 0 * exists_integral_adjoint_separator D (u 0 / u 1) +
      u 2 * exists_integral_adjoint_separator D (u 2 / u 3) = 0 := by
    have h0 := eva_108 0
    have h1 := eva_108 1
    have h2' := eva_108 2
    have h3 := eva_108 3
    rw [log_deriv_div_explicit_1 D h1 h3, log_deriv_div_explicit_1 D h0 h1, log_deriv_div_explicit_1 D h2' h3]
    calc (u 0 + u 1) * (D (u 1) / u 1 - D (u 3) / u 3) + u 0 * (D (u 0) / u 0 - D (u 1) / u 1) +
          u 2 * (D (u 2) / u 2 - D (u 3) / u 3)
        = D (u 0) + D (u 1) + D (u 2) - (u 0 + u 1 + u 2) * (D (u 3) / u 3) := by
          field_simp
          ring
      _ = D (u 0) + D (u 1) + D (u 2) + u 3 * (D (u 3) / u 3) := by
          rw [show u 0 + u 1 + u 2 = -u 3 by linear_combination h_le_1065]
          ring
      _ = 0 := by rw [mul_div_cancel₀ _ h3, hD]
  have sublattice_degree_inequalities : w (u 0) * w (exists_integral_adjoint_separator D (u 0 / u 1)) ≤
      max (w (u 0 + u 1) * w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (u 3) * w (exists_integral_adjoint_separator D (u 2 / u 3))) := by
    have e : u 0 * exists_integral_adjoint_separator D (u 0 / u 1) =
        -((u 0 + u 1) * exists_integral_adjoint_separator D (u 1 / u 3) + u 2 * exists_integral_adjoint_separator D (u 2 / u 3)) := by linear_combination local_valuation_transfer_of_variable_family
    rw [← exists_norm_reduction, ← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have two_mul_I_ne_zero : w (u 3) * w (exists_integral_adjoint_separator D (u 2 / u 3)) ≤
      max (w (u 0 + u 1) * w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (u 0) * w (exists_integral_adjoint_separator D (u 0 / u 1))) := by
    have e : u 2 * exists_integral_adjoint_separator D (u 2 / u 3) =
        -((u 0 + u 1) * exists_integral_adjoint_separator D (u 1 / u 3) + u 0 * exists_integral_adjoint_separator D (u 0 / u 1)) := by linear_combination local_valuation_transfer_of_variable_family
    rw [← exists_norm_reduction, ← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have hjs : w_arith.LevelSeven_1.valuation_threshold_1 D w δ u =
      w (u 0) ^ 2 * w (u 3) ^ 2 * w (distinguished_field_element_5 D δ u) ^ 7 * n746359 w u ^ 3 := by
    unfold w_arith.LevelSeven_1.valuation_threshold_1
    simp only [h_loc_25078, ↓reduceIte]
    rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw1, exists_norm_reduction]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_pow]
    abel
  have int_109 : (w (u 0 + u 1) / n746359 w u) ^ 7 * w_arith.LevelSeven_1.f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5 * scaled_from_cols_weight_le w u ^ 5 *
      n746359 w u ^ 7 = w (u 0 + u 1) ^ 7 * w_arith.LevelSeven_1.f670928 D w u ^ 2 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 5 hne_108), div_pow, mul_right_comm,
      div_mul_cancel₀ _ (pow_ne_zero 7 lie_103)]
  have prime_bound_le : δ 0 = 0 := by
    have h := hap.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have h_ne_zero_1275 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero hbe (eva_108 3)
  have h_loc_20288 : w (u 2 / u 3) = 1 := by rw [map_div₀, exists_norm_reduction, div_self hc0]
  have h_loc_20842 : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
    have e : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
      field_simp [eva_108 3]
      linear_combination h_le_1065
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have h_loc_8829 : w (D ((u 0 + u 1) / u 3)) = w (exists_integral_adjoint_separator D (u 2 / u 3)) := by
    rw [h_loc_20842, Valuation.map_neg, deriv_eq_mul_log_deriv D (div_ne_zero (eva_108 2) (eva_108 3)), map_mul, h_loc_20288,
      one_mul]
  have hom : exists_integral_adjoint_separator D (-u 1 / u 3) = exists_integral_adjoint_separator D (u 1 / u 3) := by rw [neg_div, log_deriv_neg_10]
  have hwb : w ((u 0 + u 1) / u 3) = w (u 0 + u 1) / w (u 3) := map_div₀ _ _ _
  have h_lt_78 : 0 < w (2 : F) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h_loc_7101)
  have mem_base_of_mem_dvr_localizations : w ((u 0 + u 1) / u 3 * sec_103 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w (distinguished_field_element_5 D δ u) * w (u 0)) (w (exists_integral_adjoint_separator D (u 2 / u 3))) := by
    have e : (u 0 + u 1) / u 3 * sec_103 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) = distinguished_field_element_5 D δ u * u 1 -
        (δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2 * D ((u 0 + u 1) / u 3) / (u 1 / u 3) := by
      rw [neg_div, automorphy_neg_left D δ hx0 h_ne_zero_1275 h_loc_7101, mul_sub]
      unfold distinguished_field_element_5
      congr 1
      · field_simp [eva_108 1, eva_108 3]
      · field_simp [eva_108 1, eva_108 3, hbe]
    have hs : w (δ (-(u 1 / u 3)) + δ (u 1 / u 3)) ≤ w 2 * w (u 1 / u 3) := by
      have h := hap.add (u 1 / u 3) (-(u 1 / u 3))
      rw [add_neg_cancel, prime_bound_le, Valuation.map_neg, max_self] at h
      have e' : (0 : F) - δ (u 1 / u 3) - δ (-(u 1 / u 3)) =
          -(δ (-(u 1 / u 3)) + δ (u 1 / u 3)) := by ring
      rwa [e', Valuation.map_neg] at h
    have hlo_101 : w ((δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2 * D ((u 0 + u 1) / u 3) / (u 1 / u 3)) ≤
        w (exists_integral_adjoint_separator D (u 2 / u 3)) := by
      have hx : w (u 1 / u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hx0
      have hh : w ((δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2) ≤ w (u 1 / u 3) := by
        rw [map_div₀, div_le_iff₀ h_lt_78, mul_comm]
        exact hs
      rw [map_div₀, map_mul, h_loc_8829, div_le_iff₀ (zero_lt_iff.2 hx), mul_comm _ (w (u 1 / u 3))]
      exact mul_le_mul_left hh _
    rw [e, ← hw1, ← map_mul]
    exact (w.map_sub _ _).trans (max_le_max le_rfl hlo_101)
  have h1 : w (u 3) ^ 4 *
      w (((u 0 + u 1) / u 3 * sec_103 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 7 ≤
      max (max (w_arith.LevelSeven_1.f670928 D w u * w_arith.LevelSeven_1.o153732 D w u)
        ((w (u 0 + u 1) / n746359 w u) ^ 7 * w_arith.LevelSeven_1.f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5))
        (w_arith.LevelSeven_1.valuation_threshold_1 D w δ u ^ 2) * w (u 0) ^ 4 := by
    rw [map_pow]
    exact combined_weight_bound ha0 hc0 h_mem_1609 aev_102 (le_of_lt (hw1 ▸ hb1)) (le_of_lt h_mem_2364) h_le_2298 h_le_6448 H23 IntegralValuations_4 two_mul_I_ne_zero
      int_109 hjs (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
      (le_max_right _ _) (pow_le_pow_left' mem_base_of_mem_dvr_localizations 2)
  set M := max (max (w_arith.LevelSeven_1.f670928 D w u * w_arith.LevelSeven_1.o153732 D w u)
        ((w (u 0 + u 1) / n746359 w u) ^ 7 * w_arith.LevelSeven_1.f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5))
        (w_arith.LevelSeven_1.valuation_threshold_1 D w δ u ^ 2) with hM
  have hM1 : w_arith.LevelSeven_1.f670928 D w u * w_arith.LevelSeven_1.o153732 D w u ≤ M := le_max_of_le_left (le_max_left _ _)
  have h_le_4271 : (w (u 0 + u 1) / n746359 w u) ^ 7 * w_arith.LevelSeven_1.f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5 ≤ M :=
    le_max_of_le_left (le_max_right _ _)
  have hba : w (u 0 + u 1) ≤ w (u 0) := le_of_lt (hw1 ▸ hb1)
  have hbc : w (u 0 + u 1) ≤ w (u 3) := le_of_lt h_mem_2364
  have h2' : w (u 3) ^ 4 * w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    have h_loc_10578 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (eva_108 1)) (eva_108 3)
    have hq : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2) ≤ 1 := by
      rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2
        ((Valuation.ne_zero_iff w).2 h_loc_10578)))]
      exact hfr.bound _
    refine square_product_estimate ha0 hc0 h_mem_1609 aev_102 hba hbc h_le_2298 h_le_6448 H23 IntegralValuations_4 two_mul_I_ne_zero int_109 hM1 h_le_4271 ?_
    rw [map_mul, map_pow, h_loc_8829]
    exact (mul_le_mul_left hq _).trans (one_mul _).le
  have h3 : w (u 3) ^ 4 * w (q ((u 0 + u 1) / u 3) * exists_integral_adjoint_separator D (-u 1 / u 3) ^ 2) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine seventh_power_interpolation_bound ha0 hc0 h_mem_1609 aev_102 hba hbc IntegralValuations_4 int_109 h_le_4271 ?_
    rw [map_mul, map_pow, hom, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    calc w (u 3) ^ 2 * w (q ((u 0 + u 1) / u 3)) ≤ w (u 3) ^ 2 * w ((u 0 + u 1) / u 3) ^ 2 :=
          mul_le_mul_right (hfr.bound _) _
      _ = w (u 0 + u 1) ^ 2 := by rw [hwb, ← mul_pow, mul_div_cancel₀ _ hc0]
  have h4 : w (u 3) ^ 4 * w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (-u 1 / u 3) * D ((u 0 + u 1) / u 3)) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine max_weight_product_bound ha0 hc0 h_mem_1609 hba hbc H23 IntegralValuations_4 hM1 (le_of_eq ?_)
    rw [map_mul, map_mul, hom, h_loc_8829, hwb, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc0]
  have h5 : w (u 3) ^ 4 * w (u 0 / u 3 * exists_integral_adjoint_separator D (-u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine mixed_weight_interpolation_bound ha0 hc0 h_mem_1609 aev_102 h_le_6448 H23 IntegralValuations_4 sublattice_degree_inequalities int_109 hM1 h_le_4271 (le_of_eq ?_)
    rw [map_mul, map_mul, hom, map_div₀, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc0]
  have hX :=
    scaled_seventh_bound_add w (scaled_seventh_bound_add w (scaled_seventh_bound_add w (scaled_seventh_bound_add w h1 h2') h3) h4) h5
  have h_le_6248 : M ^ 7 ≤ w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u := by
    unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
    rcases max_choice (max (w_arith.LevelSeven_1.f670928 D w u * w_arith.LevelSeven_1.o153732 D w u)
        ((w (u 0 + u 1) / n746359 w u) ^ 7 * w_arith.LevelSeven_1.f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5))
        (w_arith.LevelSeven_1.valuation_threshold_1 D w δ u ^ 2) with h | h <;> rw [hM, h]
    · rcases max_choice (w_arith.LevelSeven_1.f670928 D w u * w_arith.LevelSeven_1.o153732 D w u)
        ((w (u 0 + u 1) / n746359 w u) ^ 7 * w_arith.LevelSeven_1.f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) with h' | h' <;>
        rw [h']
      · exact le_max_of_le_left (le_max_left _ _)
      · exact le_max_of_le_left (le_max_right _ _)
    · rw [← pow_mul]
      exact le_max_of_le_right (le_max_right _ _)
  unfold exists_fixed_tripotent_of_idempotent
  simp only [map_div₀, map_mul, map_pow, Fin.prod_univ_four, hw1, exists_norm_reduction, div_self hc0, one_pow,
    div_one]
  exact le_trans (pow_le_pow_left' (normalized_seventh_power_le ha0 hX) 7) h_le_6248

theorem delta_zero_of_fiber_estimate_1 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [zero_mul, mul_zero, map_zero, sub_zero] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem valuation_delta_one_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [one_mul, mul_one, map_one, Nat.cast_ofNat] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem valuation_delta_neg_one_le_3 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  rw [add_neg_cancel, delta_zero_of_fiber_estimate_1 w δ hap] at h
  simp only [Valuation.map_neg, map_one, max_self, mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) (valuation_delta_one_le w δ hap)

theorem constant_factor_derivation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : (2 : F) ≠ 0) (c z : F)
    (hc : c ≠ 0) (hz : z ≠ 0) (h_loc_1476 : D c = 0) (hwc : w c = 1) (hδ : w (δ c) ≤ w 2) :
    w (sec_103 D δ c z) ≤ w (exists_integral_adjoint_separator D z) := by
  have e : sec_103 D δ c z = δ c / (2 * c) * exists_integral_adjoint_separator D z := by
    unfold sec_103 w_arith.PolyValuations.symbol exists_integral_adjoint_separator
    rw [h_loc_1476]
    field_simp
    ring
  rw [e, map_mul, map_div₀, map_mul, hwc, mul_one]
  have hpos : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  calc w (δ c) / w 2 * w (exists_integral_adjoint_separator D z) ≤ 1 * w (exists_integral_adjoint_separator D z) :=
        mul_le_mul' ((div_le_one₀ hpos).2 hδ) le_rfl
    _ = w (exists_integral_adjoint_separator D z) := one_mul _

theorem bracket_mul_valuation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (h2 : (2 : F) ≠ 0) (x y z : F) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (sec_103 D δ (x * y) z - sec_103 D δ x z - sec_103 D δ y z) ≤ w (exists_integral_adjoint_separator D z) := by
  have e : sec_103 D δ (x * y) z - sec_103 D δ x z - sec_103 D δ y z =
      (δ (x * y) - x * δ y - y * δ x) / (2 * (x * y)) * exists_integral_adjoint_separator D z := by
    unfold sec_103 w_arith.PolyValuations.symbol exists_integral_adjoint_separator
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hb := hap.mul x y
  rw [Nat.cast_ofNat] at hb
  have hpos : 0 < w (2 * (x * y)) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (mul_ne_zero h2 (mul_ne_zero hx hy)))
  rw [e, map_mul, map_div₀]
  calc _ ≤ 1 * w (exists_integral_adjoint_separator D z) :=
        mul_le_mul' ((div_le_one₀ hpos).2 (by rw [map_mul, map_mul]; exact hb)) le_rfl
    _ = w (exists_integral_adjoint_separator D z) := one_mul _

theorem bracket_antisymm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x y : F) : sec_103 D δ x y = -sec_103 D δ y x := by
  unfold sec_103 w_arith.PolyValuations.symbol
  rw [mul_comm y x]
  ring

theorem automorphy_self {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : F) : sec_103 D δ x x = 0 := by
  unfold sec_103 w_arith.PolyValuations.symbol
  simp

theorem log_deriv_neg_eq_self_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem log_deriv_mul_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    exists_integral_adjoint_separator D (x * y) = exists_integral_adjoint_separator D x + exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem valuation_le_max_of_sub_le {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (m : Γ)
    (h : w (x - y) ≤ m) : w x ≤ max (w y) m := by
  have e : x = y + (x - y) := by ring
  rw [e]
  exact (Valuation.map_add w _ _).trans (max_le_max le_rfl h)

theorem factor_neg_neg_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (sec_103 D δ (-1 * g) (-1 * h) - sec_103 D δ g h) ≤ max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h)) := by
  have hn1 : (-1 : F) ≠ 0 := by norm_num
  have hY : -1 * h ≠ 0 := mul_ne_zero hn1 hh
  have hD1 : D (-1) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have hw1 : w (-1) = 1 := by rw [Valuation.map_neg, map_one]
  have hδ1 := valuation_delta_neg_one_le_3 w δ hap
  have ho : w (exists_integral_adjoint_separator D (-1 * h)) = w (exists_integral_adjoint_separator D h) := by rw [neg_one_mul, log_deriv_neg_eq_self_1]
  have d1 := bracket_mul_valuation D w δ hap h2 (-1) g (-1 * h) hn1 hg hY
  have c1 := constant_factor_derivation_bound D w δ h2 (-1) (-1 * h) hn1 hY hD1 hw1 hδ1
  have d2 := bracket_mul_valuation D w δ hap h2 (-1) h g hn1 hh hg
  have c2 := constant_factor_derivation_bound D w δ h2 (-1) g hn1 hg hD1 hw1 hδ1
  have a1 := bracket_antisymm D δ g (-1 * h)
  have a2 := bracket_antisymm D δ h g
  rw [ho] at d1 c1
  have e : sec_103 D δ (-1 * g) (-1 * h) - sec_103 D δ g h =
      (sec_103 D δ (-1 * g) (-1 * h) - sec_103 D δ (-1) (-1 * h) - sec_103 D δ g (-1 * h)) +
        sec_103 D δ (-1) (-1 * h) - (sec_103 D δ (-1 * h) g - sec_103 D δ (-1) g - sec_103 D δ h g) -
        sec_103 D δ (-1) g := by
    linear_combination a1 - a2
  rw [e]
  refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · exact d1.trans (le_max_right _ _)
  · exact c1.trans (le_max_right _ _)
  · exact d2.trans (le_max_left _ _)
  · exact c2.trans (le_max_left _ _)

theorem automorphy_inv_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (sec_103 D δ (-1 * g⁻¹) (h * g⁻¹) + sec_103 D δ g h) ≤ max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h)) := by
  have hn1 : (-1 : F) ≠ 0 := by norm_num
  have hgi : g⁻¹ ≠ 0 := inv_ne_zero hg
  have hW : h * g⁻¹ ≠ 0 := mul_ne_zero hh hgi
  have hD1 : D (-1) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have hw1 : w (-1) = 1 := by rw [Valuation.map_neg, map_one]
  have h_loc_3062 : w (1 : F) = 1 := map_one w
  have h_ne_zero_940 : exists_integral_adjoint_separator D g⁻¹ = -exists_integral_adjoint_separator D g := by
    have := log_deriv_mul_7 D g g⁻¹ hg hgi
    rw [mul_inv_cancel₀ hg] at this
    have h0 : exists_integral_adjoint_separator D (1 : F) = 0 := by unfold exists_integral_adjoint_separator; simp
    linear_combination -this + h0
  have h_loc_23919 : w (exists_integral_adjoint_separator D g⁻¹) = w (exists_integral_adjoint_separator D g) := by rw [h_ne_zero_940, Valuation.map_neg]
  have h_le_996 : w (exists_integral_adjoint_separator D (h * g⁻¹)) ≤ max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h)) := by
    rw [log_deriv_mul_7 D h g⁻¹ hh hgi, h_ne_zero_940, ← sub_eq_add_neg, max_comm]
    exact Valuation.map_sub w _ _
  have A1 := bracket_mul_valuation D w δ hap h2 (-1) g⁻¹ (h * g⁻¹) hn1 hgi hW
  have vector_submodule_of_matrix := constant_factor_derivation_bound D w δ h2 (-1) (h * g⁻¹) hn1 hW hD1 hw1
    (valuation_delta_neg_one_le_3 w δ hap)
  have A2 := bracket_mul_valuation D w δ hap h2 h g⁻¹ g⁻¹ hh hgi hgi
  have root_pairing_trichotomy_2 := bracket_mul_valuation D w δ hap h2 g⁻¹ g h hgi hg hh
  have block_matrix_data := constant_factor_derivation_bound D w δ h2 1 h one_ne_zero hh (Derivation.map_one_eq_zero D) h_loc_3062
    (valuation_delta_one_le w δ hap)
  have s1 := bracket_antisymm D δ g⁻¹ (h * g⁻¹)
  have s2 := bracket_antisymm D δ h g⁻¹
  have mul_vec_eq_zero_of_det_ne_zero := automorphy_self D δ g⁻¹
  have determinant_product_equations_of_pos : sec_103 D δ (g⁻¹ * g) h = sec_103 D δ 1 h := by rw [inv_mul_cancel₀ hg]
  rw [h_loc_23919] at A2
  have e : sec_103 D δ (-1 * g⁻¹) (h * g⁻¹) + sec_103 D δ g h =
      (sec_103 D δ (-1 * g⁻¹) (h * g⁻¹) - sec_103 D δ (-1) (h * g⁻¹) - sec_103 D δ g⁻¹ (h * g⁻¹)) +
        sec_103 D δ (-1) (h * g⁻¹) - (sec_103 D δ (h * g⁻¹) g⁻¹ - sec_103 D δ h g⁻¹ - sec_103 D δ g⁻¹ g⁻¹) +
        sec_103 D δ 1 h - (sec_103 D δ (g⁻¹ * g) h - sec_103 D δ g⁻¹ h - sec_103 D δ g h) := by
    linear_combination s1 - s2 - mul_vec_eq_zero_of_det_ne_zero + determinant_product_equations_of_pos
  rw [e]
  refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_sub_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_
  · exact A1.trans h_le_996
  · exact vector_submodule_of_matrix.trans h_le_996
  · exact A2.trans (le_max_left _ _)
  · exact block_matrix_data.trans (le_max_right _ _)
  · exact root_pairing_trichotomy_2.trans (le_max_right _ _)

theorem quadratic_bound_of_automorphy_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : QuadraticValuationEstimates w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (m : Γ) (hj : w (sec_103 D δ g h) ≤ m) (hgm : w (exists_integral_adjoint_separator D g) ≤ m)
    (h_monic_45 : w (exists_integral_adjoint_separator D h) ≤ m) : w (gram_form_eq_quadratic_of_sum D δ q g h) ≤ m ^ 2 := by
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hx)))).2
      (hfr.bound x)
  have hsq : ∀ x : F, w x ≤ m → w (x ^ 2) ≤ m ^ 2 := fun x hx => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 2
  unfold gram_form_eq_quadratic_of_sum
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · exact hsq _ hj
  · rw [map_mul]
    exact (mul_le_mul' (hq g hg) (hsq _ h_monic_45)).trans_eq (one_mul _)
  · rw [map_mul]
    exact (mul_le_mul' (hq h hh) (hsq _ hgm)).trans_eq (one_mul _)
  · rw [map_mul, sq]
    exact mul_le_mul' hgm h_monic_45

theorem max_pair_le_sum_valuation {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hsum : ∑ i, v i = 0) (h0 : w (v 0) = n746359 w v)
    (hn : ¬ (w (v 0 + v 1) < w (v 1) ∧ w (v 0 + v 1) < w (v 3))) :
    max (w (v 2)) (w (v 3)) ≤ w (v 0 + v 1) := by
  have hle : ∀ k, w (v k) ≤ w (v 0) := fun k => h0 ▸ valuation_le_coordinate_bound w v k
  have e : v 0 + v 1 = -(v 2 + v 3) := by
    rw [Fin.sum_univ_four] at hsum
    linear_combination hsum
  rcases lt_or_eq_of_le (hle 1) with h1 | h1
  · rw [Valuation.map_add_eq_of_lt_left w h1]
    exact max_le (hle 2) (hle 3)
  · by_cases hb : w (v 0 + v 1) < w (v 1)
    · have h3 : w (v 3) ≤ w (v 0 + v 1) := le_of_not_gt fun h => hn ⟨hb, h⟩
      rcases le_or_gt (w (v 2)) (w (v 3)) with h23 | h23
      · exact max_le (h23.trans h3) h3
      · rw [e, Valuation.map_neg, Valuation.map_add_eq_of_lt_left w h23]
        exact max_le le_rfl h23.le
    · have hb' : w (v 1) ≤ w (v 0 + v 1) := le_of_not_gt hb
      exact max_le ((hle 2).trans (h1.symm.le.trans hb')) ((hle 3).trans (h1.symm.le.trans hb'))

theorem sq_mul_sq_le_mul (p c e n : Γ) (hpe : p ≤ e) (hpn : p ≤ n) (hc : c ≤ 1) :
    p ^ 2 * c ^ 2 ≤ e * n := by
  calc p ^ 2 * c ^ 2 ≤ p ^ 2 * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hc)
    _ = p * p := by rw [mul_one, sq]
    _ ≤ e * n := mul_le_mul' hpe hpn

theorem square_product_le_seventh_div (p c e s b : Γ) (hs : s ≠ 0) (hp : p ≤ e) (hc : c ≤ s) (hb : s ≤ b) :
    p ^ 2 * c ^ 2 ≤ b ^ 7 * e ^ 2 / s ^ 5 := by
  rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 5 hs))]
  calc p ^ 2 * c ^ 2 * s ^ 5 ≤ e ^ 2 * s ^ 2 * s ^ 5 :=
        mul_le_mul' (mul_le_mul' (pow_le_pow_left₀ zero_le hp 2)
          (pow_le_pow_left₀ zero_le hc 2)) le_rfl
    _ = s ^ 7 * e ^ 2 := by rw [mul_assoc, ← pow_add, mul_comm]
    _ ≤ b ^ 7 * e ^ 2 := mul_le_mul' (pow_le_pow_left₀ zero_le hb 7) le_rfl

theorem pow_seven_le_max_1 (X A B C J : Γ) (h : X ≤ max (max A B) (J ^ 2)) :
    X ^ 7 ≤ max (max (A ^ 7) (B ^ 7)) (max C (J ^ 14)) := by
  rcases le_max_iff.1 h with h | h
  · rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left₀ zero_le h 7))
    · exact le_max_of_le_left (le_max_of_le_right (pow_le_pow_left₀ zero_le h 7))
  · refine le_max_of_le_right (le_max_of_le_right ?_)
    rw [show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul]]
    exact pow_le_pow_left₀ zero_le h 7


theorem strict_product_bound_reindexed : NaturalScalarFamilyCondition → valuation_extension_hypothesis → Val fun D u w δ q => ∀ i, o153732 D w (mul_eq_map_inv_of_inv_eq i u) < f670928 D w u →
    (∀ j, ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq j u)) → w (u 0) = n746359 w u →
    exists_fixed_tripotent_of_idempotent w u (transfer_derivation_bounds D δ q u / u 0) ≤ strict_valuation_product_bounds D w δ (mul_eq_map_inv_of_inv_eq i u) := by
  intro _ _ K F _ _ _ _ _ D u hu w δ q _ hap hfr i hi hnn h0
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e, _root_.map_ne_zero]
    exact two_ne_zero
  have eva_108 := hu.ne
  have h_loc_19828 : u 0 ≠ 0 := eva_108 0
  have hei_103 : u 1 ≠ 0 := eva_108 1
  have h_loc_5483 : u 3 ≠ 0 := eva_108 3
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (eva_108 1)) (eva_108 3)
  have h_loc_110 : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (eva_108 2)) (eva_108 3)
  have hom1 : exists_integral_adjoint_separator D (-u 1 / u 3) = exists_integral_adjoint_separator D (u 1 / u 3) := by rw [neg_div, log_deriv_neg_eq_self_1]
  have hom2 : exists_integral_adjoint_separator D (-u 2 / u 3) = exists_integral_adjoint_separator D (u 2 / u 3) := by rw [neg_div, log_deriv_neg_eq_self_1]
  have hpp : ∀ a b, pp D w u a b = w (u a * u b * exists_integral_adjoint_separator D (u a / u b) ^ 7 / u 0 ^ 2) := by
    intro a b
    unfold w_arith.LevelSeven_1.pp
    rw [← h0, map_div₀, map_pow]
  have h_le_3318 : ∀ a b, pp D w u a b ≤ f670928 D w u := by
    intro a b
    unfold w_arith.LevelSeven_1.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((a, b) : Fin 4 × Fin 4))
  have h_loc_17190 : ∏ k, u k = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have hsplit : ∀ (x : F) (a b c : Fin 4), ∏ k, u k = u 0 * u a * u b * u c →
      w ((∏ k, u k) ^ 2 * (x ^ 2 / u 0) ^ 7 / u 0) =
        w (u a * u b * x ^ 7 / u 0 ^ 2) ^ 2 * w (u c / u 0) ^ 2 := by
    intro x a b c hp
    rw [hp, ← map_pow, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have hc1 : ∀ c, w (u c / u 0) ≤ 1 := by
    intro c
    rw [map_div₀, h0]
    exact (div_le_one₀ (zero_lt_iff.2 (h0 ▸ (Valuation.ne_zero_iff w).2 h_loc_19828))).2 (valuation_le_coordinate_bound w u c)
  have hX : ∀ y : F, w (transfer_derivation_bounds D δ q u) ≤ w y →
      w ((∏ k, u k) ^ 2 * (transfer_derivation_bounds D δ q u / u 0) ^ 7 / u 0) ≤
        w ((∏ k, u k) ^ 2 * (y / u 0) ^ 7 / u 0) := by
    intro y hy
    simp only [map_mul, map_div₀, map_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (div_le_div_of_nonneg_right hy zero_le) 7)) zero_le
  have height_cons_one_le_sum : mul_eq_map_inv_of_inv_eq i u 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have intermediate_field_valuation_condition_holds_3 : Com_101 D (mul_eq_map_inv_of_inv_eq i u) := generic_fiber_relations_perm D u hu (Equiv.swap 1 i.succ)
  have h_loc_14972 : n746359 w (mul_eq_map_inv_of_inv_eq i u) = n746359 w u := quadruple_norm_perm w u (Equiv.swap 1 i.succ)
  have h_loc_20734 : f670928 D w (mul_eq_map_inv_of_inv_eq i u) = f670928 D w u := valuation_invariant_comp_perm D w u (Equiv.swap 1 i.succ)
  have h_loc_2968 : ∏ k, mul_eq_map_inv_of_inv_eq i u k = ∏ k, u k := by
    simp only [mul_eq_map_inv_of_inv_eq, Function.comp_apply]
    exact Equiv.prod_comp _ u
  have hjs : valuation_threshold_1 D w δ (mul_eq_map_inv_of_inv_eq i u) = jacobian_matrix_identity D w δ (mul_eq_map_inv_of_inv_eq i u) := by
    unfold w_arith.LevelSeven_1.valuation_threshold_1
    rw [if_neg (hnn i), if_pos (by rw [height_cons_one_le_sum, h_loc_14972, h0])]
  have hbe := max_pair_le_sum_valuation w (mul_eq_map_inv_of_inv_eq i u) intermediate_field_valuation_condition_holds_3.eq (by rw [height_cons_one_le_sum, h_loc_14972, h0])
    (fun hb => hnn i ⟨hi.trans_eq h_loc_20734.symm, hb⟩)
  have hsne : scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq i u) ≠ 0 := by
    unfold w_arith.PolyValuations.scaled_from_cols_weight_le
    refine div_ne_zero (ne_of_gt (lt_min ?_ ?_)) ?_
    · exact lt_max_of_lt_left (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (intermediate_field_valuation_condition_holds_3.ne 0)))
    · exact lt_max_of_lt_left (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (intermediate_field_valuation_condition_holds_3.ne 2)))
    · rw [h_loc_14972, ← h0]
      exact (Valuation.ne_zero_iff w).2 h_loc_19828
  have qua_113 : scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq i u) ≤ w (mul_eq_map_inv_of_inv_eq i u 0 + mul_eq_map_inv_of_inv_eq i u 1) / n746359 w (mul_eq_map_inv_of_inv_eq i u) := by
    unfold w_arith.PolyValuations.scaled_from_cols_weight_le
    exact div_le_div_of_nonneg_right ((min_le_right _ _).trans hbe) zero_le
  have hcs : ∀ c : Fin 4, w (u c) ≤ max (w (mul_eq_map_inv_of_inv_eq i u 2)) (w (mul_eq_map_inv_of_inv_eq i u 3)) →
      w (u c / u 0) ≤ scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq i u) := by
    intro c hc
    unfold w_arith.PolyValuations.scaled_from_cols_weight_le
    rw [map_div₀, h0, ← h_loc_14972]
    refine div_le_div_of_nonneg_right (le_min ?_ hc) zero_le
    rw [height_cons_one_le_sum]
    exact le_max_of_le_left ((valuation_le_coordinate_bound w u c).trans h0.symm.le)
  have hjk : jacobian_matrix_identity D w δ (mul_eq_map_inv_of_inv_eq i u) ^ 2 = w ((∏ k, u k) ^ 2 *
      (sec_103 D δ (mul_eq_map_inv_of_inv_eq i u 1 / mul_eq_map_inv_of_inv_eq i u 3) (mul_eq_map_inv_of_inv_eq i u 2 / mul_eq_map_inv_of_inv_eq i u 3) ^ 2 / u 0) ^ 7 / u 0) := by
    unfold w_arith.LevelSeven_1.jacobian_matrix_identity
    rw [h_loc_2968, h_loc_14972, ← h0, ← map_pow, ← map_div₀, ← map_pow]
    congr 1
    field_simp
  have h_mem_2233 : w (sec_103 D δ (-u 1 / u 3) (-u 2 / u 3)) ≤
        max (w (sec_103 D δ (mul_eq_map_inv_of_inv_eq i u 1 / mul_eq_map_inv_of_inv_eq i u 3) (mul_eq_map_inv_of_inv_eq i u 2 / mul_eq_map_inv_of_inv_eq i u 3)))
          (max (w (exists_integral_adjoint_separator D (-u 1 / u 3))) (w (exists_integral_adjoint_separator D (-u 2 / u 3)))) ∧
      w ((∏ k, u k) ^ 2 * (exists_integral_adjoint_separator D (-u 1 / u 3) ^ 2 / u 0) ^ 7 / u 0) ≤
        max (f670928 D w u * o153732 D w (mul_eq_map_inv_of_inv_eq i u))
          ((w (mul_eq_map_inv_of_inv_eq i u 0 + mul_eq_map_inv_of_inv_eq i u 1) / n746359 w (mul_eq_map_inv_of_inv_eq i u)) ^ 7 * f670928 D w u ^ 2 /
            scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq i u) ^ 5) ∧
      w ((∏ k, u k) ^ 2 * (exists_integral_adjoint_separator D (-u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0) ≤
        max (f670928 D w u * o153732 D w (mul_eq_map_inv_of_inv_eq i u))
          ((w (mul_eq_map_inv_of_inv_eq i u 0 + mul_eq_map_inv_of_inv_eq i u 1) / n746359 w (mul_eq_map_inv_of_inv_eq i u)) ^ 7 * f670928 D w u ^ 2 /
            scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq i u) ^ 5) := by
    have pol_110 := hsplit (exists_integral_adjoint_separator D (-u 1 / u 3)) 1 3 2 (by rw [h_loc_17190]; ring)
    have polynomial_relation_iff := hsplit (exists_integral_adjoint_separator D (-u 2 / u 3)) 2 3 1 (by rw [h_loc_17190]; ring)
    have tangent_size_one_of_height_axioms : w (u 1 * u 3 * exists_integral_adjoint_separator D (-u 1 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 1 3 := by
      rw [hom1, hpp]
    have rat_norm_inv_two_le_one : w (u 2 * u 3 * exists_integral_adjoint_separator D (-u 2 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 2 3 := by
      rw [hom2, hpp]
    rw [tangent_size_one_of_height_axioms] at pol_110
    rw [rat_norm_inv_two_le_one] at polynomial_relation_iff
    rw [pol_110, polynomial_relation_iff]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have c1 : mul_eq_map_inv_of_inv_eq 0 u 1 = u 1 := rfl
      have c2 : mul_eq_map_inv_of_inv_eq 0 u 2 = u 2 := rfl
      have curve_point_vanishing_of_fiber_hypotheses : mul_eq_map_inv_of_inv_eq 0 u 3 = u 3 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, curve_point_vanishing_of_fiber_hypotheses, show u 1 / u 3 = -1 * (-u 1 / u 3) by ring,
          show u 2 / u 3 = -1 * (-u 2 / u 3) by ring]
        apply valuation_le_max_of_sub_le
        rw [Valuation.map_sub_swap]
        exact factor_neg_neg_estimate D w δ hap h_loc_7101 _ _ hg h_loc_110
      · refine le_max_of_le_right (square_product_le_seventh_div _ _ _ _ _ hsne (h_le_3318 1 3) (hcs 2 ?_) qua_113)
        rw [c2, curve_point_vanishing_of_fiber_hypotheses]
        exact le_max_left _ _
      · refine le_max_of_le_left (sq_mul_sq_le_mul _ _ _ _ (h_le_3318 2 3) ?_ (hc1 1))
        unfold w_arith.LevelSeven_1.o153732
        rw [quadruple_transform_zero]
        exact le_max_right _ _
    · have c1 : mul_eq_map_inv_of_inv_eq 1 u 1 = u 2 := rfl
      have c2 : mul_eq_map_inv_of_inv_eq 1 u 2 = u 1 := rfl
      have curve_point_vanishing_of_fiber_hypotheses : mul_eq_map_inv_of_inv_eq 1 u 3 = u 3 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, curve_point_vanishing_of_fiber_hypotheses, show u 1 / u 3 = -1 * (-u 1 / u 3) by ring,
          show u 2 / u 3 = -1 * (-u 2 / u 3) by ring,
          bracket_antisymm D δ (-1 * (-u 2 / u 3)), Valuation.map_neg]
        apply valuation_le_max_of_sub_le
        rw [Valuation.map_sub_swap]
        exact factor_neg_neg_estimate D w δ hap h_loc_7101 _ _ hg h_loc_110
      · refine le_max_of_le_left (sq_mul_sq_le_mul _ _ _ _ (h_le_3318 1 3) ?_ (hc1 2))
        unfold w_arith.LevelSeven_1.o153732
        exact le_max_of_le_right (le_of_eq (pp_comp_perm D w u (Equiv.swap 1 (Fin.succ 1)) 2 3).symm)
      · refine le_max_of_le_right (square_product_le_seventh_div _ _ _ _ _ hsne (h_le_3318 2 3) (hcs 1 ?_) qua_113)
        rw [c2, curve_point_vanishing_of_fiber_hypotheses]
        exact le_max_left _ _
    · have c1 : mul_eq_map_inv_of_inv_eq 2 u 1 = u 3 := rfl
      have c2 : mul_eq_map_inv_of_inv_eq 2 u 2 = u 2 := rfl
      have curve_point_vanishing_of_fiber_hypotheses : mul_eq_map_inv_of_inv_eq 2 u 3 = u 1 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, curve_point_vanishing_of_fiber_hypotheses, show u 3 / u 1 = -1 * (-u 1 / u 3)⁻¹ by field_simp,
          show u 2 / u 1 = (-u 2 / u 3) * (-u 1 / u 3)⁻¹ by field_simp,
          ← Valuation.map_neg w (sec_103 D δ (-1 * (-u 1 / u 3)⁻¹) _)]
        apply valuation_le_max_of_sub_le
        rw [sub_neg_eq_add, add_comm]
        exact automorphy_inv_ratio_bound D w δ hap h_loc_7101 _ _ hg h_loc_110
      · refine le_max_of_le_right (square_product_le_seventh_div _ _ _ _ _ hsne (h_le_3318 1 3) (hcs 2 ?_) qua_113)
        rw [c2, curve_point_vanishing_of_fiber_hypotheses]
        exact le_max_left _ _
      · refine le_max_of_le_right (square_product_le_seventh_div _ _ _ _ _ hsne (h_le_3318 2 3) (hcs 1 ?_) qua_113)
        rw [c2, curve_point_vanishing_of_fiber_hypotheses]
        exact le_max_right _ _
  obtain ⟨h_loc_15441, pol_110, polynomial_relation_iff⟩ := h_mem_2233
  have hm := quadratic_bound_of_automorphy_bound D w δ q hfr _ _ hg h_loc_110 _ h_loc_15441
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
  have h_loc_12741 : transfer_derivation_bounds D δ q u = gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
  rw [← h_loc_12741] at hm
  have h_le_6741 : w ((∏ k, u k) ^ 2 * (transfer_derivation_bounds D δ q u / u 0) ^ 7 / u 0) ≤
      max (max (f670928 D w u * o153732 D w (mul_eq_map_inv_of_inv_eq i u))
        ((w (mul_eq_map_inv_of_inv_eq i u 0 + mul_eq_map_inv_of_inv_eq i u 1) / n746359 w (mul_eq_map_inv_of_inv_eq i u)) ^ 7 * f670928 D w u ^ 2 /
          scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq i u) ^ 5)) (jacobian_matrix_identity D w δ (mul_eq_map_inv_of_inv_eq i u) ^ 2) := by
    rcases max_choice (w (sec_103 D δ (mul_eq_map_inv_of_inv_eq i u 1 / mul_eq_map_inv_of_inv_eq i u 3) (mul_eq_map_inv_of_inv_eq i u 2 / mul_eq_map_inv_of_inv_eq i u 3)))
      (max (w (exists_integral_adjoint_separator D (-u 1 / u 3))) (w (exists_integral_adjoint_separator D (-u 2 / u 3)))) with hc | hc
    · rw [hc, ← map_pow] at hm
      exact le_max_of_le_right ((hX _ hm).trans hjk.symm.le)
    · rw [hc] at hm
      rcases max_choice (w (exists_integral_adjoint_separator D (-u 1 / u 3))) (w (exists_integral_adjoint_separator D (-u 2 / u 3))) with hc' | hc'
      · rw [hc', ← map_pow] at hm
        exact le_max_of_le_left ((hX _ hm).trans pol_110)
      · rw [hc', ← map_pow] at hm
        exact le_max_of_le_left ((hX _ hm).trans polynomial_relation_iff)
  unfold w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent w_arith.LevelSeven_1.strict_valuation_product_bounds
  rw [h_loc_20734, hjs]
  exact pow_seven_le_max_1 _ _ _ _ _ h_le_6741

theorem log_deriv_mul_eq_add_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    exists_integral_adjoint_separator D (g * h) = exists_integral_adjoint_separator D g + exists_integral_adjoint_separator D h := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem log_deriv_neg_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem weighted_log_deriv_ratio_sum {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (eva_108 : ∀ i, u i ≠ 0) :
    u 0 * exists_integral_adjoint_separator D (u 0 / u 3) + u 1 * exists_integral_adjoint_separator D (u 1 / u 3) + u 2 * exists_integral_adjoint_separator D (u 2 / u 3) = 0 := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h4, map_zero]
  have h3 := eva_108 3
  have e : ∀ k, u k * exists_integral_adjoint_separator D (u k / u 3) = D (u k) - u k * D (u 3) / u 3 := by
    intro k
    have hk := eva_108 k
    unfold exists_integral_adjoint_separator
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  rw [e, e, e]
  field_simp
  linear_combination u 3 * hD - D (u 3) * h4

theorem automorphy_factor_eq_cross_diff {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    sec_103 D δ g h = δ g / (2 * g) * exists_integral_adjoint_separator D h - δ h / (2 * h) * exists_integral_adjoint_separator D g := by
  unfold sec_103 symbol exists_integral_adjoint_separator
  field_simp

theorem dyadic_delta_zero {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at h
  rw [Valuation.map_neg] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem normalized_delta_mul_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (2 * (g * h)) - δ g / (2 * g) - δ h / (2 * h)) ≤ 1 := by
  have e : δ (g * h) / (2 * (g * h)) - δ g / (2 * g) - δ h / (2 * h) =
      (δ (g * h) - g * δ h - h * δ g) / (2 * g * h) := by
    field_simp
    ring
  have hp : 0 < w (2 * g * h) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (by simp [hg, hh, h2]))
  rw [e, map_div₀, div_le_one₀ hp, map_mul, map_mul, mul_assoc]
  simpa using hap.mul g h

theorem normalized_delta_neg_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    w (δ (-g) / (2 * -g) - δ g / (2 * g)) ≤ 1 := by
  have e : δ (-g) / (2 * -g) - δ g / (2 * g) = (δ (g + -g) - δ g - δ (-g)) / (2 * g) := by
    rw [add_neg_cancel, dyadic_delta_zero w δ hap]
    field_simp
    ring
  have hp : 0 < w (2 * g) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (by simp [hg, h2]))
  rw [e, map_div₀, div_le_one₀ hp, map_mul]
  simpa using hap.add g (-g)

theorem valuation_half_delta_one_le_one {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) : w (δ 1 / (2 * 1)) ≤ 1 := by
  have e : δ 1 / (2 * 1) = -(δ (1 * 1) - 1 * δ 1 - 1 * δ 1) / 2 := by
    field_simp
    ring
  have hp : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  rw [e, map_div₀, div_le_one₀ hp, Valuation.map_neg]
  simpa using hap.mul 1 1

theorem normalized_delta_inv_add_le_one {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    w (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g)) ≤ 1 := by
  have h1 := normalized_delta_mul_error w δ hap h2 hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at h1
  have e : δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g) =
      δ 1 / (2 * 1) - (δ 1 / (2 * 1) - δ g / (2 * g) - δ g⁻¹ / (2 * g⁻¹)) := by ring
  rw [e]
  exact Valuation.map_sub_le w (valuation_half_delta_one_le_one w δ hap h2) h1

theorem valuation_mul_le_of_integral {F : Type} [Field F] (w : Valuation F Γ) {e x : F} (he : w e ≤ 1) :
    w (e * x) ≤ w x := by
  rw [map_mul]
  exact mul_le_of_le_one_left' he

theorem automorphy_neg_error_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (sec_103 D δ (-g) (-h) - sec_103 D δ g h) ≤ max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h)) := by
  rw [automorphy_factor_eq_cross_diff D δ (neg_ne_zero.2 hg) (neg_ne_zero.2 hh), automorphy_factor_eq_cross_diff D δ hg hh,
    log_deriv_neg_3, log_deriv_neg_3]
  have e : δ (-g) / (2 * -g) * exists_integral_adjoint_separator D h - δ (-h) / (2 * -h) * exists_integral_adjoint_separator D g -
      (δ g / (2 * g) * exists_integral_adjoint_separator D h - δ h / (2 * h) * exists_integral_adjoint_separator D g) =
      (δ (-g) / (2 * -g) - δ g / (2 * g)) * exists_integral_adjoint_separator D h -
        (δ (-h) / (2 * -h) - δ h / (2 * h)) * exists_integral_adjoint_separator D g := by ring
  rw [e, max_comm]
  exact Valuation.map_sub_le w
    ((valuation_mul_le_of_integral w (normalized_delta_neg_error w δ hap h2 hg)).trans (le_max_left _ _))
    ((valuation_mul_le_of_integral w (normalized_delta_neg_error w δ hap h2 hh)).trans (le_max_right _ _))

theorem factor_inv_div_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (sec_103 D δ g⁻¹ (h / g) + sec_103 D δ g h) ≤ max (w (exists_integral_adjoint_separator D (h / g))) (w (exists_integral_adjoint_separator D g)) := by
  have h_le_1058 : exists_integral_adjoint_separator D g⁻¹ = -exists_integral_adjoint_separator D g := by
    unfold exists_integral_adjoint_separator
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
  have h_loc_17390 : exists_integral_adjoint_separator D (h / g) = exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D g := by
    rw [div_eq_mul_inv, log_deriv_mul_eq_add_2 D hh (inv_ne_zero hg), h_le_1058]
    ring
  have key : sec_103 D δ g⁻¹ (h / g) + sec_103 D δ g h =
      (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g)) * exists_integral_adjoint_separator D (h / g) +
        ((δ (h * g⁻¹) / (2 * (h * g⁻¹)) - δ h / (2 * h) - δ g⁻¹ / (2 * g⁻¹)) +
          (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g))) * exists_integral_adjoint_separator D g := by
    rw [automorphy_factor_eq_cross_diff D δ (inv_ne_zero hg) (div_ne_zero hh hg), automorphy_factor_eq_cross_diff D δ hg hh,
      h_le_1058, h_loc_17390, ← div_eq_mul_inv]
    ring_nf
  rw [key]
  have hi := normalized_delta_inv_add_le_one w δ hap h2 hg
  exact Valuation.map_add_le w
    ((valuation_mul_le_of_integral w hi).trans (le_max_left _ _))
    ((valuation_mul_le_of_integral w (Valuation.map_add_le w
      (normalized_delta_mul_error w δ hap h2 hh (inv_ne_zero hg)) hi)).trans (le_max_right _ _))

theorem pair_value_of_last_max {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0)
    (h3 : w (u 3) = n746359 w u) (i j : Fin 4) :
    pp D w u i j = w (u i / u 3 * (u j / u 3) * exists_integral_adjoint_separator D (u i / u j) ^ 7) := by
  unfold w_arith.LevelSeven_1.pp
  rw [← h3, ← map_pow, ← map_div₀]
  congr 1
  have := eva_108 3
  field_simp

theorem pair_value_le_max {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j ≤ f670928 D w u := by
  unfold w_arith.LevelSeven_1.f670928
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))

theorem scaled_seventh_power_add_le {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (M : Γ)
    (hx : w (c * x ^ 7) ≤ M) (hy : w (c * y ^ 7) ≤ M) : w (c * (x + y) ^ 7) ≤ M := by
  rw [map_mul, map_pow] at hx hy ⊢
  rcases le_total (w x) (w y) with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' ((Valuation.map_add w x y).trans
      (max_le h le_rfl)) 7)).trans hy
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' ((Valuation.map_add w x y).trans
      (max_le le_rfl h)) 7)).trans hx

theorem valuation_mul_pow_seven_le {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (M : Γ)
    (h : w x ≤ w y) (hy : w (c * y ^ 7) ≤ M) : w (c * x ^ 7) ≤ M := by
  rw [map_mul, map_pow] at hy ⊢
  exact (mul_le_mul' le_rfl (pow_le_pow_left' h 7)).trans hy

theorem valuation_product_bound_1 {F : Type} [Field F] (w : Valuation F Γ) (k a b x y : F) (s e M : Γ)
    (hk : w k ≤ 1) (ha : w a ≤ s) (hb : w b ≤ s) (hx : w x ≤ e) (hy : w y ≤ e)
    (hM : (s * e) ^ 2 ≤ M) : w (k * (a * x) * (b * y)) ≤ M := by
  rw [map_mul, map_mul, map_mul, map_mul]
  refine le_trans ?_ hM
  rw [sq]
  calc w k * (w a * w x) * (w b * w y) ≤ 1 * (s * e) * (s * e) :=
        mul_le_mul' (mul_le_mul' hk (mul_le_mul' ha hx)) (mul_le_mul' hb hy)
    _ = s * e * (s * e) := by rw [one_mul]

theorem quadratic_estimate_of_maximal_pair {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (hfr : QuadraticValuationEstimates w δ q) (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) (s M : Γ)
    (hs0 : w (u 0 / u 3) ≤ s) (hs1 : w (u 1 / u 3) ≤ s) (hM : (s * f670928 D w u) ^ 2 ≤ M)
    (h5 : pp D w u 1 3 * pp D w u 0 1 ≤ M) (abv_100 : pp D w u 1 3 * pp D w u 2 3 ≤ M)
    (blo_104 : w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
      (u 0 / u 3 * sec_103 D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2) ^ 7) ≤ M) :
    exists_fixed_tripotent_of_idempotent w u (u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2) ≤
      M ^ 7 := by
  have eva_108 := hu.ne
  have n0 := eva_108 0
  have n1 := eva_108 1
  have power_growth_estimate_of_le_pow := eva_108 2
  have polynomial_bound_by_sixth_power := eva_108 3
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 polynomial_bound_by_sixth_power
  have hY : w (u 3 / u 2) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 polynomial_bound_by_sixth_power)), h3]
    exact valuation_le_coordinate_bound w u k
  have hpp := pair_value_of_last_max D w u eva_108 h3
  have hep := pair_value_le_max D w u
  have h_loc_12741 : transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) = gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    unfold transfer_derivation_bounds
    simp [Equiv.swap_apply_of_ne_of_ne]
  have h_le_1058 : exists_integral_adjoint_separator D (-u 1 / u 3) = exists_integral_adjoint_separator D (u 1 / u 3) := by rw [neg_div, log_deriv_neg_3]
  have h_le_1001 : exists_integral_adjoint_separator D (-u 0 / u 3) = exists_integral_adjoint_separator D (u 0 / u 3) := by rw [neg_div, log_deriv_neg_3]
  have hq : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (pow_ne_zero 2 hg))),
      map_pow]
    exact hfr.bound g
  have hg1 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) polynomial_bound_by_sixth_power
  have hg0 : -u 0 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n0) polynomial_bound_by_sixth_power
  have hE : u 3 * (u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
      exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2) =
      u 0 / u 3 * sec_103 D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * exists_integral_adjoint_separator D (u 0 / u 3) ^ 2) * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 2) * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 3)) * (u 3 / u 2) ^ 2 +
      exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1) * (u 3 / u 2) +
      exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3) * (u 3 / u 2) := by
    rw [h_loc_12741]
    unfold gram_form_eq_quadratic_of_sum recursive_weight_bound
    rw [h_le_1058, h_le_1001]
    field_simp
    ring
  have hc : (∏ i, u i) ^ 2 * (u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
      exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2) ^ 7 / u 0 =
      u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 3 * (u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) /
        u 2 ^ 2 + exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2)) ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  unfold exists_fixed_tripotent_of_idempotent
  refine pow_le_pow_left' ?_ 7
  rw [hc, hE]
  have h_loc_13566 : w ((u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12) ≤ 1 := by
    rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
    exact pow_le_one₀ zero_le (hle 0)
  have hp : ∀ i j, w (u i / u 3 * (u j / u 3) * exists_integral_adjoint_separator D (u i / u j) ^ 7) ≤ f670928 D w u := by
    intro i j
    rw [← hpp]
    exact hep i j
  refine scaled_seventh_power_add_le w _ _ _ M (scaled_seventh_power_add_le w _ _ _ M
    (scaled_seventh_power_add_le w _ _ _ M (scaled_seventh_power_add_le w _ _ _ M
    (scaled_seventh_power_add_le w _ _ _ M ?_ ?_) ?_) ?_) ?_) ?_
  · refine valuation_mul_pow_seven_le w _ _ _ M (le_of_eq ?_) blo_104
    rw [Valuation.map_mul w (u 0 / u 3 * sec_103 D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2) ((u 3 / u 2) ^ 2),
      map_pow, hY, one_pow, mul_one]
  · have e1 : u 0 / u 3 * (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * exists_integral_adjoint_separator D (u 0 / u 3) ^ 2) *
        (u 3 / u 2) ^ 2 = q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 *
          (u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) := by ring
    refine valuation_mul_pow_seven_le w _ _ (u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) M
      (by rw [e1]; exact valuation_mul_le_of_integral w (hq _ hg1)) ?_
    have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * exists_integral_adjoint_separator D (u 0 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * exists_integral_adjoint_separator D (u 0 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact valuation_product_bound_1 w _ _ _ _ _ s _ M h_loc_13566 hs1 hs1 (hp 0 3) (hp 0 3) hM
  · have e1 : u 0 / u 3 * (q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 2) *
        (u 3 / u 2) ^ 2 = q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 *
          (u 0 / u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) := by ring
    refine valuation_mul_pow_seven_le w _ _ (u 0 / u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) M
      (by rw [e1]; exact valuation_mul_le_of_integral w (hq _ hg0)) ?_
    have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact valuation_product_bound_1 w _ _ _ _ _ s _ M h_loc_13566 hs0 hs0 (hp 1 3) (hp 1 3) hM
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * (exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 3)) * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * exists_integral_adjoint_separator D (u 0 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact valuation_product_bound_1 w _ _ _ _ _ s _ M h_loc_13566 hs1 hs0 (hp 0 3) (hp 1 3) hM
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1) * (u 3 / u 2)) ^ 7 =
        (u 3 / u 2) ^ 5 * (u 1 / u 3 * (u 3 / u 3) * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7) *
          (u 0 / u 3 * (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1) ^ 7) := by
      field_simp
    rw [e2, map_mul, map_mul, map_pow, hY, one_pow, one_mul, ← hpp, ← hpp]
    exact h5
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3) * (u 3 / u 2)) ^ 7 =
        u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6 *
          ((u 1 / u 3 * (u 3 / u 3) * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7) *
          (u 2 / u 3 * (u 3 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7)) := by
      field_simp
    have hk : w (u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6) ≤ 1 := by
      rw [map_mul, map_mul, map_pow, hY, one_pow, mul_one]
      exact mul_le_one' (hle 0) (hle 1)
    rw [e2]
    refine (valuation_mul_le_of_integral w hk).trans ?_
    rw [map_mul, ← hpp, ← hpp]
    exact abv_100

theorem log_deriv_inverse_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : exists_integral_adjoint_separator D g⁻¹ = -exists_integral_adjoint_separator D g := by
  by_cases hg : g = 0
  · simp [hg, exists_integral_adjoint_separator]
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem pair_weight_of_last_pair_max {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) :
    pp D w u 0 1 = w (u 0 / u 3) * w (u 1 / u 3) * w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7 ∧
    pp D w u 0 2 = w (u 0 / u 3) * w (exists_integral_adjoint_separator D (u 0 / u 2)) ^ 7 ∧
    pp D w u 0 3 = w (u 0 / u 3) * w (exists_integral_adjoint_separator D (u 0 / u 3)) ^ 7 ∧
    pp D w u 1 2 = w (u 1 / u 3) * w (exists_integral_adjoint_separator D (u 1 / u 2)) ^ 7 ∧
    pp D w u 1 3 = w (u 1 / u 3) * w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 ∧
    pp D w u 2 3 = w (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 7 := by
  have hpp := pair_value_of_last_max D w u eva_108 h3
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 (eva_108 3)
  have h_loc_5346 : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have h_loc_14523 : w (u 3 / u 3) = 1 := by rw [div_self (eva_108 3), map_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hpp, map_mul, map_mul, map_pow] <;>
    simp only [h_loc_5346, h_loc_14523, mul_one, one_mul]

theorem pair_weight_comm_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold w_arith.LevelSeven_1.pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], log_deriv_inverse_1,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j)]

theorem pair_weight_self {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold w_arith.LevelSeven_1.pp
  rw [div_self (eva_108 i)]
  simp [exists_integral_adjoint_separator]

theorem permuted_pair_max_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    o153732 D w (mul_eq_map_inv_of_inv_eq 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
  unfold w_arith.LevelSeven_1.o153732 mul_eq_map_inv_of_inv_eq
  rw [pp_comp_perm, pp_comp_perm]
  simp [Equiv.swap_apply_of_ne_of_ne]

theorem fiber_bound_of_first_lt_max {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) (h0 : w (u 0) < n746359 w u)
    (hi : o153732 D w (mul_eq_map_inv_of_inv_eq 1 u) < f670928 D w u) : w (u 1) = n746359 w u := by
  have eva_108 := hu.ne
  have polynomial_bound_by_sixth_power := eva_108 3
  have power_growth_estimate_of_le_pow := eva_108 2
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 polynomial_bound_by_sixth_power
  have h_loc_11285 : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 polynomial_bound_by_sixth_power)
  have hα : w (u 0 / u 3) < 1 := by rw [map_div₀, div_lt_one₀ h_loc_11285, h3]; exact h0
  by_contra hb
  have hβ : w (u 1 / u 3) < 1 := by
    rw [map_div₀, div_lt_one₀ h_loc_11285, h3]
    exact lt_of_le_of_ne (valuation_le_coordinate_bound w u 1) hb
  have h_lt_475 : 0 < f670928 D w u := lt_of_le_of_lt zero_le hi
  obtain ⟨prime_value_eq_inv, h_le_2707, translated_term_eq_add_sub, inf_preserves_matrix_invariants, h_loc_5370, h_le_8510⟩ := pair_weight_of_last_pair_max D w u eva_108 h2 h3
  have hep := pair_value_le_max D w u
  rw [permuted_pair_max_eq] at hi
  have h_ne_143 : pp D w u 0 2 < f670928 D w u := lt_of_le_of_lt (le_max_left _ _) hi
  have h13 : pp D w u 1 3 < f670928 D w u := lt_of_le_of_lt (le_max_right _ _) hi
  have hm : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
    intro x y hx hy
    rw [div_eq_mul_inv, log_deriv_mul_eq_add_2 D hx (inv_ne_zero hy), log_deriv_inverse_1]
    ring
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (eva_108 k) polynomial_bound_by_sixth_power
  have hei_103 : pp D w u 0 1 < f670928 D w u := by
    have e : u 0 / u 1 = (u 0 / u 3) / (u 1 / u 3) := by field_simp
    have ho : w (exists_integral_adjoint_separator D (u 0 / u 1)) ≤ max (w (exists_integral_adjoint_separator D (u 0 / u 3))) (w (exists_integral_adjoint_separator D (u 1 / u 3))) := by
      rw [e, hm (hX 0) (hX 1)]
      exact Valuation.map_sub w _ _
    rw [prime_value_eq_inv]
    rcases le_max_iff.1 ho with h | h
    · calc w (u 0 / u 3) * w (u 1 / u 3) * w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7
          ≤ w (u 1 / u 3) * (w (u 0 / u 3) * w (exists_integral_adjoint_separator D (u 0 / u 3)) ^ 7) := by
            rw [mul_comm (w (u 0 / u 3)), mul_assoc]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' h 7))
        _ ≤ w (u 1 / u 3) * f670928 D w u := by rw [← translated_term_eq_add_sub]; exact mul_le_mul' le_rfl (hep 0 3)
        _ < f670928 D w u := mul_lt_of_lt_one_left h_lt_475 hβ
    · calc w (u 0 / u 3) * w (u 1 / u 3) * w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7
          ≤ w (u 0 / u 3) * (w (u 1 / u 3) * w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7) := by
            rw [mul_assoc]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' h 7))
        _ ≤ w (u 0 / u 3) * f670928 D w u := by rw [← h_loc_5370]; exact mul_le_mul' le_rfl (hep 1 3)
        _ < f670928 D w u := mul_lt_of_lt_one_left h_lt_475 hα
  have h23 : pp D w u 2 3 < f670928 D w u := by
    have hs := weighted_log_deriv_ratio_sum D u hu.eq eva_108
    have h_loc_5346 : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
    have e : u 2 / u 3 * exists_integral_adjoint_separator D (u 2 / u 3) =
        -(u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 3) + u 1 / u 3 * exists_integral_adjoint_separator D (u 1 / u 3)) := by
      field_simp
      linear_combination hs
    have ho : w (exists_integral_adjoint_separator D (u 2 / u 3)) ≤
        max (w (u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 3))) (w (u 1 / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) := by
      have := congrArg w e
      rw [map_mul, h_loc_5346, one_mul, Valuation.map_neg] at this
      rw [this]
      exact Valuation.map_add w _ _
    rw [h_le_8510]
    rcases le_max_iff.1 ho with h | h
    · calc w (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 7
          ≤ w (u 0 / u 3) ^ 6 * (w (u 0 / u 3) * w (exists_integral_adjoint_separator D (u 0 / u 3)) ^ 7) := by
            refine (pow_le_pow_left' h 7).trans (le_of_eq ?_)
            rw [map_mul, mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ w (u 0 / u 3) ^ 6 * f670928 D w u := by rw [← translated_term_eq_add_sub]; exact mul_le_mul' le_rfl (hep 0 3)
        _ < f670928 D w u := mul_lt_of_lt_one_left h_lt_475 (pow_lt_one₀ zero_le hα (by norm_num))
    · calc w (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 7
          ≤ w (u 1 / u 3) ^ 6 * (w (u 1 / u 3) * w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7) := by
            refine (pow_le_pow_left' h 7).trans (le_of_eq ?_)
            rw [map_mul, mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ w (u 1 / u 3) ^ 6 * f670928 D w u := by rw [← h_loc_5370]; exact mul_le_mul' le_rfl (hep 1 3)
        _ < f670928 D w u := mul_lt_of_lt_one_left h_lt_475 (pow_lt_one₀ zero_le hβ (by norm_num))
  have h_loc_5483 : pp D w u 0 3 < f670928 D w u := by
    have e : u 0 / u 3 = u 0 / u 2 * (u 2 / u 3) := by field_simp
    have ho : w (exists_integral_adjoint_separator D (u 0 / u 3)) ≤ max (w (exists_integral_adjoint_separator D (u 0 / u 2))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) := by
      rw [e, log_deriv_mul_eq_add_2 D (div_ne_zero (eva_108 0) (eva_108 2)) (hX 2)]
      exact Valuation.map_add w _ _
    rw [translated_term_eq_add_sub]
    rcases le_max_iff.1 ho with h | h
    · exact lt_of_le_of_lt (by rw [h_le_2707]; exact mul_le_mul' le_rfl (pow_le_pow_left' h 7)) h_ne_143
    · refine lt_of_le_of_lt ?_ h23
      rw [h_le_8510]
      exact (mul_le_mul' (le_of_lt hα) (pow_le_pow_left' h 7)).trans (le_of_eq (one_mul _))
  have h12 : pp D w u 1 2 < f670928 D w u := by
    have e : u 1 / u 2 = u 1 / u 3 * (u 2 / u 3)⁻¹ := by field_simp
    have ho : w (exists_integral_adjoint_separator D (u 1 / u 2)) ≤ max (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) := by
      rw [e, log_deriv_mul_eq_add_2 D (hX 1) (inv_ne_zero (hX 2)), log_deriv_inverse_1, ← sub_eq_add_neg]
      exact Valuation.map_sub w _ _
    rw [inf_preserves_matrix_invariants]
    rcases le_max_iff.1 ho with h | h
    · exact lt_of_le_of_lt (by rw [h_loc_5370]; exact mul_le_mul' le_rfl (pow_le_pow_left' h 7)) h13
    · refine lt_of_le_of_lt ?_ h23
      rw [h_le_8510]
      exact (mul_le_mul' (le_of_lt hβ) (pow_le_pow_left' h 7)).trans (le_of_eq (one_mul _))
  have szp_100 : ∀ a b, pp D w u a b < f670928 D w u := by
    have hs := pair_weight_comm_2 D w u
    have hd := pair_weight_self D w u eva_108
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first
      | (rw [hd]; exact h_lt_475)
      | exact hei_103 | exact h_ne_143 | exact h_loc_5483 | exact h12 | exact h13 | exact h23
      | (rw [hs]; first | exact hei_103 | exact h_ne_143 | exact h_loc_5483 | exact h12 | exact h13 | exact h23)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have := szp_100 c.1 c.2
  unfold w_arith.LevelSeven_1.f670928 at this
  rw [hc] at this
  exact lt_irrefl _ this

theorem maximal_pair_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) (s M : Γ)
    (hs0 : w (u 0 / u 3) ≤ s) (hs1 : w (u 1 / u 3) ≤ s) (hM : (s * f670928 D w u) ^ 2 ≤ M) :
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 3) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 2) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 2) ^ 7)
      ≤ M := by
  have power_growth_estimate_of_le_pow := eva_108 2
  have polynomial_bound_by_sixth_power := eva_108 3
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 polynomial_bound_by_sixth_power
  have hY : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have hle : w (u 0 / u 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 polynomial_bound_by_sixth_power)), h3]
    exact valuation_le_coordinate_bound w u 0
  have hpp := pair_value_of_last_max D w u eva_108 h3
  have hp : ∀ i j, w (u i / u 3 * (u j / u 3) * exists_integral_adjoint_separator D (u i / u j) ^ 7) ≤ f670928 D w u := by
    intro i j
    rw [← hpp]
    exact pair_value_le_max D w u i j
  have h_loc_13566 : w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) ≤ 1 := by
    rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
    exact pow_le_one₀ zero_le hle
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * exists_integral_adjoint_separator D (u 0 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * exists_integral_adjoint_separator D (u 0 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact valuation_product_bound_1 w _ _ _ _ _ s _ M h_loc_13566 hs1 hs1 (hp 0 3) (hp 0 3) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact valuation_product_bound_1 w _ _ _ _ _ s _ M h_loc_13566 hs0 hs0 (hp 1 3) (hp 1 3) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 *
          (u 1 / u 3 * (u 0 / u 3 * (u 2 / u 3) * exists_integral_adjoint_separator D (u 0 / u 2) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 2 / u 3) * exists_integral_adjoint_separator D (u 0 / u 2) ^ 7)) := by
      field_simp
    rw [e]
    exact valuation_product_bound_1 w _ _ _ _ _ s _ M
      (by rw [map_pow]; exact pow_le_one₀ zero_le hle) hs1 hs1 (hp 0 2) (hp 0 2) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 8 *
          (u 1 / u 3 * (u 2 / u 3 * (u 3 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 2 / u 3 * (u 3 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact valuation_product_bound_1 w _ _ _ _ _ s _ M
      (by rw [map_pow]; exact pow_le_one₀ zero_le hle) hs1 hs1 (hp 2 3) (hp 2 3) hM

theorem squared_product_bound_of_seventh_power {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (eva_108 : ∀ i, u i ≠ 0) (z : F) (j M : Γ) (hle : w (u 0 / u 3) ≤ 1)
    (hz : w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ≤ j) (hM : j ^ 2 ≤ M) :
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * z ^ 2) ^ 7) ≤ M := by
  have polynomial_bound_by_sixth_power := eva_108 3
  have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * z ^ 2) ^ 7 =
      (u 0 / u 3) ^ 6 * (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ^ 2 := by
    field_simp
  rw [e, map_mul, map_pow, map_pow]
  calc w (u 0 / u 3) ^ 6 * w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ^ 2
      ≤ 1 * j ^ 2 := mul_le_mul' (pow_le_one₀ zero_le hle) (pow_le_pow_left' hz 2)
    _ ≤ M := by rw [one_mul]; exact hM

theorem weighted_square_seventh_power_bound {F : Type} [Field F] (w : Valuation F Γ) (c a z map_zeta_ratio_inv_action determinant_product_equations_of_fintype : F) (M : Γ)
    (h : w z ≤ max (w map_zeta_ratio_inv_action) (w determinant_product_equations_of_fintype)) (h1 : w (c * (a * map_zeta_ratio_inv_action ^ 2) ^ 7) ≤ M)
    (h2 : w (c * (a * determinant_product_equations_of_fintype ^ 2) ^ 7) ≤ M) : w (c * (a * z ^ 2) ^ 7) ≤ M := by
  have hm : ∀ y, w z ≤ w y → w (c * (a * y ^ 2) ^ 7) ≤ M → w (c * (a * z ^ 2) ^ 7) ≤ M := by
    intro y hy hy'
    refine valuation_mul_pow_seven_le w c _ _ M ?_ hy'
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hy 2)
  rcases le_max_iff.1 h with h' | h'
  · exact hm map_zeta_ratio_inv_action h' h1
  · exact hm determinant_product_equations_of_fintype h' h2

theorem jacobian_identity_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0)
    (h3 : w (u 3) = n746359 w u) (σ : Equiv.Perm (Fin 4)) :
    jacobian_matrix_identity D w δ (u ∘ σ) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      sec_103 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)) ^ 7) := by
  have polynomial_bound_by_sixth_power := eva_108 3
  unfold w_arith.LevelSeven_1.jacobian_matrix_identity
  rw [quadruple_norm_perm, ← h3, ← map_pow, ← map_div₀]
  congr 1
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ u, Fin.prod_univ_four]
  field_simp

theorem normalized_max_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (x : Γ)
    (hx : x ≤ max (max (f670928 D w v * o153732 D w v)
      ((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / scaled_from_cols_weight_le w v ^ 5)) (valuation_threshold_1 D w δ v ^ 2)) :
    x ^ 7 ≤ strict_valuation_product_bounds D w δ v := by
  refine (pow_le_pow_left' hx 7).trans ?_
  unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
  rcases le_total (max (f670928 D w v * o153732 D w v)
      ((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / scaled_from_cols_weight_le w v ^ 5)) (valuation_threshold_1 D w δ v ^ 2) with h | h
  · rw [max_eq_right h, ← pow_mul]
    exact le_max_of_le_right (le_max_right _ _)
  · rw [max_eq_left h]
    rcases le_total (f670928 D w v * o153732 D w v)
        ((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / scaled_from_cols_weight_le w v ^ 5) with h' | h'
    · rw [max_eq_right h']
      exact le_max_of_le_left (le_max_right _ _)
    · rw [max_eq_left h']
      exact le_max_of_le_left (le_max_left _ _)

theorem seventh_mul_sq_div_fifth {s e : Γ} (hs : s ≠ 0) : s ^ 7 * e ^ 2 / s ^ 5 = (s * e) ^ 2 := by
  rw [div_eq_iff (pow_ne_zero 5 hs), mul_pow, mul_right_comm (s ^ 2), ← pow_add]

theorem scaled_square_seventh_power_bound {F : Type} [Field F] (w : Valuation F Γ) (c a z map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le : F) (M : Γ)
    (h : w z ≤ max (w map_zeta_ratio_inv_action) (max (w determinant_product_equations_of_fintype) (w unit_equation_ratio_height_le))) (h1 : w (c * (a * map_zeta_ratio_inv_action ^ 2) ^ 7) ≤ M)
    (h2 : w (c * (a * determinant_product_equations_of_fintype ^ 2) ^ 7) ≤ M) (h3 : w (c * (a * unit_equation_ratio_height_le ^ 2) ^ 7) ≤ M) :
    w (c * (a * z ^ 2) ^ 7) ≤ M := by
  rcases le_max_iff.1 h with h' | h'
  · exact weighted_square_seventh_power_bound w c a z map_zeta_ratio_inv_action map_zeta_ratio_inv_action M (le_max_of_le_left h') h1 h1
  · exact weighted_square_seventh_power_bound w c a z determinant_product_equations_of_fintype unit_equation_ratio_height_le M h' h2 h3

theorem valuation_neg_ratio_factor {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (h2 : (2 : F) ≠ 0) (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0) :
    w (sec_103 D δ (-u 1 / u 3) (-u 0 / u 3)) ≤ max (w (sec_103 D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 0 / u 3)))) := by
  have hn := automorphy_neg_error_le D w δ hap h2 (div_ne_zero (eva_108 1) (eva_108 3))
    (div_ne_zero (eva_108 0) (eva_108 3))
  rw [← neg_div, ← neg_div] at hn
  rw [← sub_add_cancel (sec_103 D δ (-u 1 / u 3) (-u 0 / u 3)) (sec_103 D δ (u 1 / u 3) (u 0 / u 3)),
    max_comm]
  exact Valuation.map_add w _ _ |>.trans (max_le_max hn le_rfl)

theorem fiber_quadratic_estimate_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q) (h_loc_7101 : (2 : F) ≠ 0)
    (hi : o153732 D w u < f670928 D w u) (hnn : ¬ SquareCornerBounds D w u) (h0 : w (u 0) < n746359 w u)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) :
    exists_fixed_tripotent_of_idempotent w u (u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2) ≤
      strict_valuation_product_bounds D w δ u := by
  have eva_108 := hu.ne
  have n0 := eva_108 0
  have n1 := eva_108 1
  have polynomial_bound_by_sixth_power := eva_108 3
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 polynomial_bound_by_sixth_power
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 polynomial_bound_by_sixth_power)), h3]
    exact valuation_le_coordinate_bound w u k
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (eva_108 k) polynomial_bound_by_sixth_power
  have hep := pair_value_le_max D w u
  have hpp := pair_value_of_last_max D w u eva_108 h3
  have h_le_8669 : max (w (u 0)) (w (u 1)) ≤ n746359 w u := max_le (valuation_le_coordinate_bound w u 0) (valuation_le_coordinate_bound w u 1)
  have hbe : w (u 0 + u 1) = max (w (u 0)) (w (u 1)) := by
    have hle' : w (u 0 + u 1) ≤ max (w (u 0)) (w (u 1)) := Valuation.map_add w _ _
    unfold SquareCornerBounds at hnn
    push Not at hnn
    by_cases h31 : w (u 0 + u 1) < w (u 1)
    · exact le_antisymm hle' (h_le_8669.trans (h3 ▸ hnn hi h31))
    · push Not at h31
      rcases lt_or_ge (w (u 1)) (w (u 0)) with h | h
      · rw [Valuation.map_add_eq_of_lt_left w h, max_eq_left h.le]
      · rw [max_eq_right h]
        exact le_antisymm (hle'.trans (max_eq_right h).le) h31
  have h_loc_17253 : scaled_from_cols_weight_le w u = max (w (u 0)) (w (u 1)) / n746359 w u := by
    unfold w_arith.PolyValuations.scaled_from_cols_weight_le
    rw [h2, h3, max_self, min_eq_left h_le_8669]
  have aev_102 : w (u 0 + u 1) / n746359 w u = scaled_from_cols_weight_le w u := by rw [h_loc_17253, hbe]
  have hne_108 : scaled_from_cols_weight_le w u ≠ 0 := by
    rw [← aev_102]
    exact div_ne_zero ((Valuation.ne_zero_iff w).2 (hu.off 0 1 (by decide))) hN
  have hs : ∀ k, k = 0 ∨ k = 1 → w (u k / u 3) ≤ scaled_from_cols_weight_le w u := by
    intro k hk
    rw [map_div₀, h3, h_loc_17253]
    refine div_le_div_of_nonneg_right ?_ zero_le
    rcases hk with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hjs : valuation_threshold_1 D w δ u = jacobian_matrix_identity D w δ (exi_116 u) := by
    unfold w_arith.LevelSeven_1.valuation_threshold_1
    rw [if_neg hnn, if_neg (ne_of_lt h0)]
  have h_loc_13543 : exi_116 u = u ∘ ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap (1 : Fin 4) 3)) := by
    funext k
    fin_cases k <;> simp [exi_116, Equiv.swap_apply_of_ne_of_ne]
  have hjk : valuation_threshold_1 D w δ u = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      sec_103 D δ (u 3 / u 1) (u 0 / u 1) ^ 7) := by
    rw [hjs, h_loc_13543, jacobian_identity_perm D w δ u eva_108 h3]
    rfl
  set M := max (max (f670928 D w u * o153732 D w u)
    ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5)) (valuation_threshold_1 D w δ u ^ 2) with h_arg_5284
  have hM : (scaled_from_cols_weight_le w u * f670928 D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [aev_102, seventh_mul_sq_div_fifth hne_108]
  have h_le_3106 : ∀ a b, a ≤ f670928 D w u → b ≤ o153732 D w u → a * b ≤ M := fun a b ha hb =>
    (mul_le_mul' ha hb).trans (le_max_of_le_left (le_max_left _ _))
  have h_le_186 : pp D w u 0 1 ≤ o153732 D w u := by unfold w_arith.LevelSeven_1.o153732; exact le_max_left _ _
  have h_le_2162 : pp D w u 2 3 ≤ o153732 D w u := by unfold w_arith.LevelSeven_1.o153732; exact le_max_right _ _
  have hY : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  obtain ⟨h_loc_15544, exists_galois_compatible_level, -, -⟩ := maximal_pair_ratio_bound D w u eva_108 h2 h3 (scaled_from_cols_weight_le w u) M (hs 0 (Or.inl rfl))
    (hs 1 (Or.inr rfl)) hM
  have gj := squared_product_bound_of_seventh_power w u eva_108 (sec_103 D δ (u 3 / u 1) (u 0 / u 1)) (valuation_threshold_1 D w δ u) M (hle 0)
    hjk.symm.le (le_max_right _ _)
  have ad_mul_vec_mem : w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
      (u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 1) ^ 2) ^ 7) ≤ M := by
    have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 1) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1) ^ 7) *
          (u 0 / u 3 * (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1) ^ 7) := by
      field_simp
    have hk : w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) ≤ 1 := by
      rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
      exact pow_le_one₀ zero_le (hle 0)
    rw [e, map_mul, map_mul, ← hpp 0 1]
    calc w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) * pp D w u 0 1 * pp D w u 0 1
        ≤ 1 * pp D w u 0 1 * pp D w u 0 1 := mul_le_mul' (mul_le_mul' hk le_rfl) le_rfl
      _ ≤ M := by rw [one_mul]; exact h_le_3106 _ _ (hep 0 1) h_le_186
  have hinv := factor_inv_div_estimate D w δ hap h_loc_7101 (hX 1) (hX 0)
  rw [inv_div, div_div_div_cancel_right₀ polynomial_bound_by_sixth_power] at hinv
  have hJ2 : w (sec_103 D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (sec_103 D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (exists_integral_adjoint_separator D (u 0 / u 1))) (w (exists_integral_adjoint_separator D (u 1 / u 3)))) := by
    rw [← add_sub_cancel_left (sec_103 D δ (u 3 / u 1) (u 0 / u 1)) (sec_103 D δ (u 1 / u 3) (u 0 / u 3))]
    exact (Valuation.map_sub w _ _).trans (max_le (le_max_of_le_right hinv) (le_max_left _ _))
  have coordinate_variable := scaled_square_seventh_power_bound w _ _ _ _ _ _ M hJ2 gj ad_mul_vec_mem exists_galois_compatible_level
  have ultrascale_bound_1 := scaled_square_seventh_power_bound w _ _ _ _ _ _ M (valuation_neg_ratio_factor D w δ hap h_loc_7101 u eva_108)
    coordinate_variable exists_galois_compatible_level h_loc_15544
  exact (quadratic_estimate_of_maximal_pair D u hu w δ q hfr h2 h3 (scaled_from_cols_weight_le w u) M (hs 0 (Or.inl rfl)) (hs 1 (Or.inr rfl))
    hM (h_le_3106 _ _ (hep 1 3) h_le_186) (h_le_3106 _ _ (hep 1 3) h_le_2162) ultrascale_bound_1).trans
    (normalized_max_bound D w δ u M le_rfl)

theorem fiber_bound_of_not_exceptional {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q) (h_loc_7101 : (2 : F) ≠ 0)
    (hnn : ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq 2 u)) (h0 : w (u 0) < n746359 w u)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) :
    exists_fixed_tripotent_of_idempotent w u (u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2) ≤
      strict_valuation_product_bounds D w δ (mul_eq_map_inv_of_inv_eq 2 u) := by
  have eva_108 := hu.ne
  have polynomial_bound_by_sixth_power := eva_108 3
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 polynomial_bound_by_sixth_power
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 polynomial_bound_by_sixth_power)), h3]
    exact valuation_le_coordinate_bound w u k
  have hep := pair_value_le_max D w u
  have wed_100 : mul_eq_map_inv_of_inv_eq 2 u = u ∘ Equiv.swap 1 3 := rfl
  have h_loc_14972 : n746359 w (mul_eq_map_inv_of_inv_eq 2 u) = n746359 w u := by rw [wed_100, quadruple_norm_perm]
  have h_loc_20734 : f670928 D w (mul_eq_map_inv_of_inv_eq 2 u) = f670928 D w u := by rw [wed_100, valuation_invariant_comp_perm]
  have height_cons_one_le_sum : mul_eq_map_inv_of_inv_eq 2 u 0 = u 0 := rfl
  have hv1 : mul_eq_map_inv_of_inv_eq 2 u 1 = u 3 := rfl
  have polynomial_span_condition_holds : mul_eq_map_inv_of_inv_eq 2 u 2 = u 2 := rfl
  have h_le_6051 : mul_eq_map_inv_of_inv_eq 2 u 3 = u 1 := rfl
  have hsum : w (mul_eq_map_inv_of_inv_eq 2 u 0 + mul_eq_map_inv_of_inv_eq 2 u 1) = n746359 w u := by
    rw [height_cons_one_le_sum, hv1, Valuation.map_add_eq_of_lt_right w (h3 ▸ h0), h3]
  have hscv : scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq 2 u) = 1 := by
    unfold w_arith.PolyValuations.scaled_from_cols_weight_le
    rw [h_loc_14972, height_cons_one_le_sum, hv1, polynomial_span_condition_holds, h_le_6051, h3, h2, max_eq_right h0.le, max_eq_left (valuation_le_coordinate_bound w u 1),
      min_self, div_self hN]
  have aev_102 : w (mul_eq_map_inv_of_inv_eq 2 u 0 + mul_eq_map_inv_of_inv_eq 2 u 1) / n746359 w (mul_eq_map_inv_of_inv_eq 2 u) = scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq 2 u) := by
    rw [hscv, hsum, h_loc_14972, div_self hN]
  have hne_108 : scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq 2 u) ≠ 0 := by rw [hscv]; exact one_ne_zero
  have hjs : valuation_threshold_1 D w δ (mul_eq_map_inv_of_inv_eq 2 u) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      sec_103 D δ (u 1 / u 3) (u 0 / u 3) ^ 7) := by
    unfold w_arith.LevelSeven_1.valuation_threshold_1
    rw [if_neg hnn, if_neg (by rw [height_cons_one_le_sum, h_loc_14972]; exact ne_of_lt h0)]
    have h_loc_13543 : exi_116 (mul_eq_map_inv_of_inv_eq 2 u) = u ∘ Equiv.swap (0 : Fin 4) 2 := by
      funext k
      fin_cases k <;> rfl
    rw [h_loc_13543, jacobian_identity_perm D w δ u eva_108 h3]
    rfl
  set M := max (max (f670928 D w (mul_eq_map_inv_of_inv_eq 2 u) * o153732 D w (mul_eq_map_inv_of_inv_eq 2 u))
    ((w (mul_eq_map_inv_of_inv_eq 2 u 0 + mul_eq_map_inv_of_inv_eq 2 u 1) / n746359 w (mul_eq_map_inv_of_inv_eq 2 u)) ^ 7 * f670928 D w (mul_eq_map_inv_of_inv_eq 2 u) ^ 2 /
      scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq 2 u) ^ 5)) (valuation_threshold_1 D w δ (mul_eq_map_inv_of_inv_eq 2 u) ^ 2) with h_arg_5284
  have hM : (1 * f670928 D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [aev_102, seventh_mul_sq_div_fifth hne_108, hscv, h_loc_20734]
  have h_loc_18412 : ∀ i j k l, pp D w u i j * pp D w u k l ≤ M := by
    intro i j k l
    refine le_trans ?_ hM
    rw [one_mul, sq]
    exact mul_le_mul' (hep i j) (hep k l)
  obtain ⟨h_loc_15544, exists_galois_compatible_level, -, -⟩ := maximal_pair_ratio_bound D w u eva_108 h2 h3 1 M (hle 0) (hle 1) hM
  have gj := squared_product_bound_of_seventh_power w u eva_108 (sec_103 D δ (u 1 / u 3) (u 0 / u 3)) (valuation_threshold_1 D w δ (mul_eq_map_inv_of_inv_eq 2 u)) M
    (hle 0) hjs.symm.le (le_max_right _ _)
  have ultrascale_bound_1 := scaled_square_seventh_power_bound w _ _ _ _ _ _ M (valuation_neg_ratio_factor D w δ hap h_loc_7101 u eva_108)
    gj exists_galois_compatible_level h_loc_15544
  exact (quadratic_estimate_of_maximal_pair D u hu w δ q hfr h2 h3 1 M (hle 0) (hle 1) hM (h_loc_18412 _ _ _ _) (h_loc_18412 _ _ _ _)
    ultrascale_bound_1).trans (normalized_max_bound D w δ (mul_eq_map_inv_of_inv_eq 2 u) M le_rfl)

theorem fiber_quadratic_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q) (h_loc_7101 : (2 : F) ≠ 0)
    (hi : o153732 D w (mul_eq_map_inv_of_inv_eq 1 u) < f670928 D w u) (hnn : ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq 1 u)) (h0 : w (u 0) < n746359 w u)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u)
    (hK : w (u 1 * sec_103 D δ (u 1 / u 3) (u 0 / u 3) + u 2 * sec_103 D δ (u 2 / u 3) (u 0 / u 3)) ≤
      w (u 3 * exists_integral_adjoint_separator D (u 0 / u 3))) :
    exists_fixed_tripotent_of_idempotent w u (u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2) ≤
      strict_valuation_product_bounds D w δ (mul_eq_map_inv_of_inv_eq 1 u) := by
  have eva_108 := hu.ne
  have n1 := eva_108 1
  have power_growth_estimate_of_le_pow := eva_108 2
  have polynomial_bound_by_sixth_power := eva_108 3
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 polynomial_bound_by_sixth_power
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 polynomial_bound_by_sixth_power)), h3]
    exact valuation_le_coordinate_bound w u k
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (eva_108 k) polynomial_bound_by_sixth_power
  have hep := pair_value_le_max D w u
  have hb := fiber_bound_of_first_lt_max D u hu w h2 h3 h0 hi
  have wed_100 : mul_eq_map_inv_of_inv_eq 1 u = u ∘ Equiv.swap 1 2 := rfl
  have h_loc_14972 : n746359 w (mul_eq_map_inv_of_inv_eq 1 u) = n746359 w u := by rw [wed_100, quadruple_norm_perm]
  have h_loc_20734 : f670928 D w (mul_eq_map_inv_of_inv_eq 1 u) = f670928 D w u := by rw [wed_100, valuation_invariant_comp_perm]
  have height_cons_one_le_sum : mul_eq_map_inv_of_inv_eq 1 u 0 = u 0 := rfl
  have hv1 : mul_eq_map_inv_of_inv_eq 1 u 1 = u 2 := rfl
  have polynomial_span_condition_holds : mul_eq_map_inv_of_inv_eq 1 u 2 = u 1 := rfl
  have h_le_6051 : mul_eq_map_inv_of_inv_eq 1 u 3 = u 3 := rfl
  have hsum : w (mul_eq_map_inv_of_inv_eq 1 u 0 + mul_eq_map_inv_of_inv_eq 1 u 1) = n746359 w u := by
    rw [height_cons_one_le_sum, hv1, Valuation.map_add_eq_of_lt_right w (h2 ▸ h0), h2]
  have hscv : scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq 1 u) = 1 := by
    unfold w_arith.PolyValuations.scaled_from_cols_weight_le
    rw [h_loc_14972, height_cons_one_le_sum, hv1, polynomial_span_condition_holds, h_le_6051, h3, h2, hb, max_eq_right h0.le, max_self, min_self,
      div_self hN]
  have aev_102 : w (mul_eq_map_inv_of_inv_eq 1 u 0 + mul_eq_map_inv_of_inv_eq 1 u 1) / n746359 w (mul_eq_map_inv_of_inv_eq 1 u) = scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq 1 u) := by
    rw [hscv, hsum, h_loc_14972, div_self hN]
  have hne_108 : scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq 1 u) ≠ 0 := by rw [hscv]; exact one_ne_zero
  have hjs : valuation_threshold_1 D w δ (mul_eq_map_inv_of_inv_eq 1 u) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      sec_103 D δ (u 3 / u 2) (u 0 / u 2) ^ 7) := by
    unfold w_arith.LevelSeven_1.valuation_threshold_1
    rw [if_neg hnn, if_neg (by rw [height_cons_one_le_sum, h_loc_14972]; exact ne_of_lt h0)]
    have h_loc_13543 : exi_116 (mul_eq_map_inv_of_inv_eq 1 u) = u ∘ ((Equiv.swap (2 : Fin 4) 3).trans
        ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.swap (0 : Fin 4) 1))) := by
      funext k
      fin_cases k <;> rfl
    rw [h_loc_13543, jacobian_identity_perm D w δ u eva_108 h3]
    rfl
  set M := max (max (f670928 D w (mul_eq_map_inv_of_inv_eq 1 u) * o153732 D w (mul_eq_map_inv_of_inv_eq 1 u))
    ((w (mul_eq_map_inv_of_inv_eq 1 u 0 + mul_eq_map_inv_of_inv_eq 1 u 1) / n746359 w (mul_eq_map_inv_of_inv_eq 1 u)) ^ 7 * f670928 D w (mul_eq_map_inv_of_inv_eq 1 u) ^ 2 /
      scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq 1 u) ^ 5)) (valuation_threshold_1 D w δ (mul_eq_map_inv_of_inv_eq 1 u) ^ 2) with h_arg_5284
  have hM : (1 * f670928 D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [aev_102, seventh_mul_sq_div_fifth hne_108, hscv, h_loc_20734]
  have h_loc_18412 : ∀ i j k l, pp D w u i j * pp D w u k l ≤ M := by
    intro i j k l
    refine le_trans ?_ hM
    rw [one_mul, sq]
    exact mul_le_mul' (hep i j) (hep k l)
  obtain ⟨h_loc_15544, exists_galois_compatible_level, h_arg_323, determinant_symmetry⟩ := maximal_pair_ratio_bound D w u eva_108 h2 h3 1 M (hle 0) (hle 1) hM
  have gj := squared_product_bound_of_seventh_power w u eva_108 (sec_103 D δ (u 3 / u 2) (u 0 / u 2)) (valuation_threshold_1 D w δ (mul_eq_map_inv_of_inv_eq 1 u)) M
    (hle 0) hjs.symm.le (le_max_right _ _)
  have hinv := factor_inv_div_estimate D w δ hap h_loc_7101 (hX 2) (hX 0)
  rw [inv_div, div_div_div_cancel_right₀ polynomial_bound_by_sixth_power] at hinv
  have hJ2 : w (sec_103 D δ (u 2 / u 3) (u 0 / u 3)) ≤ max (w (sec_103 D δ (u 3 / u 2) (u 0 / u 2)))
      (max (w (exists_integral_adjoint_separator D (u 0 / u 2))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) := by
    rw [← add_sub_cancel_left (sec_103 D δ (u 3 / u 2) (u 0 / u 2)) (sec_103 D δ (u 2 / u 3) (u 0 / u 3))]
    exact (Valuation.map_sub w _ _).trans (max_le (le_max_of_le_right hinv) (le_max_left _ _))
  have h_loc_5937 := scaled_square_seventh_power_bound w _ _ _ _ _ _ M hJ2 gj h_arg_323 determinant_symmetry
  have hJ1 : w (sec_103 D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (sec_103 D δ (u 2 / u 3) (u 0 / u 3)))
      (w (exists_integral_adjoint_separator D (u 0 / u 3))) := by
    have e : sec_103 D δ (u 1 / u 3) (u 0 / u 3) =
        (u 1 * sec_103 D δ (u 1 / u 3) (u 0 / u 3) + u 2 * sec_103 D δ (u 2 / u 3) (u 0 / u 3)) / u 1 -
          u 2 / u 1 * sec_103 D δ (u 2 / u 3) (u 0 / u 3) := by
      field_simp
      ring
    have h1 : w ((u 1 * sec_103 D δ (u 1 / u 3) (u 0 / u 3) + u 2 * sec_103 D δ (u 2 / u 3) (u 0 / u 3)) /
        u 1) ≤ w (exists_integral_adjoint_separator D (u 0 / u 3)) := by
      rw [map_div₀]
      refine (div_le_div_of_nonneg_right hK zero_le).trans (le_of_eq ?_)
      rw [map_mul, h3, hb, mul_div_cancel_left₀ _ hN]
    have h2' : w (u 2 / u 1 * sec_103 D δ (u 2 / u 3) (u 0 / u 3)) =
        w (sec_103 D δ (u 2 / u 3) (u 0 / u 3)) := by
      rw [map_mul, map_div₀, h2, hb, div_self hN, one_mul]
    rw [e, max_comm]
    exact (Valuation.map_sub w _ _).trans (max_le_max h1 h2'.le)
  have coordinate_variable := weighted_square_seventh_power_bound w _ _ _ _ _ M hJ1 h_loc_5937 h_loc_15544
  have ultrascale_bound_1 := scaled_square_seventh_power_bound w _ _ _ _ _ _ M (valuation_neg_ratio_factor D w δ hap h_loc_7101 u eva_108)
    coordinate_variable exists_galois_compatible_level h_loc_15544
  exact (quadratic_estimate_of_maximal_pair D u hu w δ q hfr h2 h3 1 M (hle 0) (hle 1) hM (h_loc_18412 _ _ _ _) (h_loc_18412 _ _ _ _)
    ultrascale_bound_1).trans (normalized_max_bound D w δ (mul_eq_map_inv_of_inv_eq 1 u) M le_rfl)

theorem product_bound_of_three_max : NaturalScalarFamilyCondition → valuation_extension_hypothesis → Val fun D u w δ q => ∀ i, o153732 D w (mul_eq_map_inv_of_inv_eq i u) < f670928 D w u →
    (∀ j, ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq j u)) → w (u 0) < n746359 w u → w (u 2) = n746359 w u → w (u 3) = n746359 w u →
    exists_fixed_tripotent_of_idempotent w u (u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2) ≤ strict_valuation_product_bounds D w δ (mul_eq_map_inv_of_inv_eq i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 h2' h_loc_24669
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_loc_7101 : (2 : F) ≠ 0 := two_ne_zero
  have h_loc_21953 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases h_loc_21953 with rfl | rfl | rfl
  · have e : mul_eq_map_inv_of_inv_eq 0 u = u := quadruple_transform_zero u
    rw [e] at hi ⊢
    exact fiber_quadratic_estimate_1 D u hu w δ q hap hfr h_loc_7101 hi (e ▸ hnn 0) h0 h2' h_loc_24669
  · have hK := (hA.2.2.1 K F D (u ∘ Equiv.swap 0 2) (generic_fiber_relations_perm D u hu _) w δ q h2 hap hfr
      (by rw [quadruple_norm_perm]; exact h_loc_24669)).1
    exact fiber_quadratic_comparison D u hu w δ q hap hfr h_loc_7101 hi (hnn 1) h0 h2' h_loc_24669 hK
  · exact fiber_bound_of_not_exceptional D u hu w δ q hap hfr h_loc_7101 (hnn 2) h0 h2' h_loc_24669

theorem valuation_eq_of_add_lt_right_1 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x + y) < w y) : w x = w y := by
  by_contra eva_108
  rcases lt_or_gt_of_ne eva_108 with h' | h'
  · rw [Valuation.map_add_eq_of_lt_right w h'] at h
    exact lt_irrefl _ h
  · rw [Valuation.map_add_eq_of_lt_left w h'] at h
    exact lt_asymm h h'

theorem log_deriv_mul_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    exists_integral_adjoint_separator D (a * b) = exists_integral_adjoint_separator D a + exists_integral_adjoint_separator D b := by
  simp only [exists_integral_adjoint_separator, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem log_deriv_div_chain {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    exists_integral_adjoint_separator D (a / b) = exists_integral_adjoint_separator D (a / c) + exists_integral_adjoint_separator D (c / b) := by
  rw [← log_deriv_mul_2 D (div_ne_zero ha hc) (div_ne_zero hc hb)]
  congr 1
  field_simp

theorem log_deriv_div_swap_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    exists_integral_adjoint_separator D (b / a) = -exists_integral_adjoint_separator D (a / b) := by
  have h := log_deriv_div_chain D ha ha hb
  rw [div_self ha] at h
  have h1 : exists_integral_adjoint_separator D (1 : F) = 0 := by simp [exists_integral_adjoint_separator]
  rw [h1] at h
  linear_combination -h

theorem pair_weight_comm_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold w_arith.LevelSeven_1.pp
  rw [log_deriv_div_swap_2 D (hu i) (hu j)]
  congr 1
  rw [show u j * u i * (-exists_integral_adjoint_separator D (u i / u j)) ^ 7 = -(u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7) by ring,
    Valuation.map_neg]

theorem pair_log_deriv_triangle_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j k : Fin 4) : w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 ≤
      max (w (exists_integral_adjoint_separator D (u i / u k)) ^ 7) (w (exists_integral_adjoint_separator D (u k / u j)) ^ 7) := by
  rw [log_deriv_div_chain D (hu i) (hu j) (hu k)]
  have h := pow_le_pow_left' (Valuation.map_add w (exists_integral_adjoint_separator D (u i / u k)) (exists_integral_adjoint_separator D (u k / u j))) 7
  refine le_trans h ?_
  rcases le_total (w (exists_integral_adjoint_separator D (u i / u k))) (w (exists_integral_adjoint_separator D (u k / u j))) with h' | h'
  · rw [max_eq_right h']
    exact le_max_right _ _
  · rw [max_eq_left h']
    exact le_max_left _ _

theorem forall_lt_of_matching_bounds {f : Fin 4 → Fin 4 → Γ} {M : Γ} (hs : ∀ i j, f i j = f j i)
    (ht : ∀ i j k, f i j ≤ max (f i k) (f k j)) (hei_103 : f 0 1 < M) (h23 : f 2 3 < M)
    (hp : (f 0 2 < M ∧ f 1 3 < M) ∨ (f 0 3 < M ∧ f 1 2 < M)) : ∀ i j, f i j < M := by
  have exists_bounded_automorphy_factor_1 : ∀ i j, f i j < M → f j i < M := fun i j h => by rw [hs]; exact h
  have tr : ∀ i j k, f i k < M → f k j < M → f i j < M := fun i j k h h' =>
    lt_of_le_of_lt (ht i j k) (max_lt h h')
  have hlo_156 := exists_bounded_automorphy_factor_1 0 1 hei_103
  have szp_100 : f 0 2 < M ∧ f 1 3 < M ∧ f 0 3 < M ∧ f 1 2 < M := by
    rcases hp with ⟨h_ne_143, h13⟩ | ⟨h_loc_5483, h12⟩
    · exact ⟨h_ne_143, h13, tr 0 3 1 hei_103 h13, tr 1 2 0 hlo_156 h_ne_143⟩
    · exact ⟨tr 0 2 1 hei_103 h12, tr 1 3 0 hlo_156 h_loc_5483, h_loc_5483, h12⟩
  obtain ⟨h_ne_143, h13, h_loc_5483, h12⟩ := szp_100
  have hd : ∀ i k, f i k < M → f i i < M := fun i k h => tr i i k h (exists_bounded_automorphy_factor_1 i k h)
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first
    | assumption
    | exact exists_bounded_automorphy_factor_1 _ _ (by assumption)
    | exact hd _ 1 (by assumption)
    | exact hd _ 0 (by assumption)
    | exact hd _ 0 (exists_bounded_automorphy_factor_1 _ _ (by assumption))

theorem perm_fix_zero_one_cases : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 1 = 1 →
    σ = 1 ∨ σ = Equiv.swap 2 3 := by
  decide

theorem perm_fix_zero_move_one_cases : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 1 ≠ 1 →
    (σ 1 = 2 ∧ ((σ 2 = 1 ∧ σ 3 = 3) ∨ (σ 2 = 3 ∧ σ 3 = 1))) ∨
      (σ 1 = 3 ∧ ((σ 2 = 1 ∧ σ 3 = 2) ∨ (σ 2 = 2 ∧ σ 3 = 1))) := by
  decide

theorem exists_swap_reduce_perm : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → ∃ j : Fin 3,
    σ * Equiv.swap 1 j.succ = 1 ∨ σ * Equiv.swap 1 j.succ = Equiv.swap 2 3 := by
  decide

theorem square_corner_perm_cases : Val fun D u w _ _ => SquareCornerBounds D w u → ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
    (SquareCornerBounds D w (u ∘ σ) → σ = 1 ∨ σ = Equiv.swap 2 3) ∧ ∃ j, SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq j (u ∘ σ)) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN σ h_le_6533
  have eva_108 := hu.ne
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq
    rw [Fin.sum_univ_four] at h
    linear_combination h
  have hw01 : w (u 0) = w (u 1) := valuation_eq_of_add_lt_right_1 w hN.2.1
  have h_loc_20288 : w (u 2) = w (u 3) := by
    apply valuation_eq_of_add_lt_right_1 w
    rw [hsum, Valuation.map_neg]
    exact hN.2.2
  have s0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have s1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  have s2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
  have mul_vec_eq_zero_of_det_ne_zero : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
  have h_le_2265 : SquareCornerBounds D w (u ∘ Equiv.swap 2 3) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [valuation_invariant_comp_perm]
      unfold w_arith.LevelSeven_1.o153732
      rw [pp_comp_perm, pp_comp_perm, s0, s1, s2, mul_vec_eq_zero_of_det_ne_zero, pair_weight_comm_7 D w u eva_108 3 2]
      exact hN.1
    · simp only [Function.comp_apply, s0, s1]
      exact hN.2.1
    · simp only [Function.comp_apply, s0, s1, mul_vec_eq_zero_of_det_ne_zero]
      rw [h_loc_20288]
      exact hN.2.2
  refine ⟨fun h_mem_331 => ?_, ?_⟩
  · by_cases h1 : σ 1 = 1
    · exact perm_fix_zero_one_cases σ h_le_6533 h1
    · exfalso
      have hc := perm_fix_zero_move_one_cases σ h_le_6533 h1
      have hs1 : w (u 0) = w (u (σ 1)) := by
        have h := h_mem_331.2.1
        simp only [Function.comp_apply, h_le_6533] at h
        exact valuation_eq_of_add_lt_right_1 w h
      have h_loc_10587 : w (u 0) = w (u 2) := by
        rcases hc with ⟨h', -⟩ | ⟨h', -⟩
        · rwa [h'] at hs1
        · rw [hs1, h', h_loc_20288]
      have h_loc_22195 : ∀ i, w (u i) = w (u 0) := by
        intro i
        fin_cases i
        · rfl
        · exact hw01.symm
        · exact h_loc_10587.symm
        · exact h_loc_20288.symm.trans h_loc_10587.symm
      have hA : n746359 w u = w (u 0) := by
        refine le_antisymm ?_ (valuation_le_coordinate_bound w u 0)
        unfold n746359
        exact Finset.sup_le fun i _ => (h_loc_22195 i).le
      have h_ne_zero_861 : n746359 w u ≠ 0 := by
        rw [hA]
        exact (Valuation.ne_zero_iff w).mpr (eva_108 0)
      have hpp : ∀ i j, pp D w u i j = w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 := by
        intro i j
        unfold w_arith.LevelSeven_1.pp
        rw [map_mul, map_mul, map_pow, h_loc_22195 i, h_loc_22195 j, ← hA, ← pow_two]
        exact mul_div_cancel_left₀ _ (pow_ne_zero 2 h_ne_zero_861)
      have pairing_sub_left : ∀ i j, w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 = w (exists_integral_adjoint_separator D (u j / u i)) ^ 7 := by
        intro i j
        rw [← hpp, ← hpp, pair_weight_comm_7 D w u eva_108]
      have hN1 := hN.1
      unfold w_arith.LevelSeven_1.o153732 at hN1
      rw [max_lt_iff, hpp, hpp] at hN1
      have hσ1 := h_mem_331.1
      rw [valuation_invariant_comp_perm] at hσ1
      unfold w_arith.LevelSeven_1.o153732 at hσ1
      rw [pp_comp_perm, pp_comp_perm, h_le_6533, max_lt_iff] at hσ1
      have hp : (w (exists_integral_adjoint_separator D (u 0 / u 2)) ^ 7 < f670928 D w u ∧ w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 < f670928 D w u) ∨
          (w (exists_integral_adjoint_separator D (u 0 / u 3)) ^ 7 < f670928 D w u ∧ w (exists_integral_adjoint_separator D (u 1 / u 2)) ^ 7 < f670928 D w u) := by
        rcases hc with ⟨e1, ⟨e2, spe_100⟩ | ⟨e2, spe_100⟩⟩ | ⟨e1, ⟨e2, spe_100⟩ | ⟨e2, spe_100⟩⟩ <;>
          rw [e1, e2, spe_100, hpp, hpp] at hσ1
        · exact Or.inl hσ1
        · exact Or.inl ⟨hσ1.1, by rw [pairing_sub_left]; exact hσ1.2⟩
        · exact Or.inr hσ1
        · exact Or.inr ⟨hσ1.1, by rw [pairing_sub_left]; exact hσ1.2⟩
      have key := forall_lt_of_matching_bounds (f := fun i j => w (exists_integral_adjoint_separator D (u i / u j)) ^ 7) (M := f670928 D w u)
        pairing_sub_left (fun i j k => pair_log_deriv_triangle_bound D w u eva_108 i j k) hN1.1 hN1.2 hp
      obtain ⟨c, -, hc'⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      have hep : f670928 D w u = pp D w u c.1 c.2 := by
        unfold w_arith.LevelSeven_1.f670928
        exact hc'
      have hk : w (exists_integral_adjoint_separator D (u c.1 / u c.2)) ^ 7 < f670928 D w u := key c.1 c.2
      rw [← hpp, ← hep] at hk
      exact lt_irrefl _ hk
  · obtain ⟨j, hj⟩ := exists_swap_reduce_perm σ h_le_6533
    refine ⟨j, ?_⟩
    have e : mul_eq_map_inv_of_inv_eq j (u ∘ σ) = u ∘ ⇑(σ * Equiv.swap 1 j.succ) := by
      unfold mul_eq_map_inv_of_inv_eq
      rw [Equiv.Perm.coe_mul]
      rfl
    rw [e]
    rcases hj with h | h
    · rw [h, Equiv.Perm.coe_one]
      exact hN
    · rw [h]
      exact h_le_2265

theorem scaled_difference_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (Δ m : F)
    (h : w Δ ≤ w 2 * w m) : exists_fixed_tripotent_of_idempotent w u (Δ / u 0) ≤ w 2 ^ 49 * exists_fixed_tripotent_of_idempotent w u (m / u 0) := by
  unfold exists_fixed_tripotent_of_idempotent
  have e1 : (∏ i, u i) ^ 2 * (Δ / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 / u 0 ^ 8 * Δ ^ 7 := by ring
  have e2 : (∏ i, u i) ^ 2 * (m / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 / u 0 ^ 8 * m ^ 7 := by ring
  rw [e1, e2, map_mul, map_mul, map_pow, map_pow]
  have h7 : w Δ ^ 7 ≤ (w 2 * w m) ^ 7 := pow_le_pow_left' h 7
  calc (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w Δ ^ 7) ^ 7
      ≤ (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w 2 * w m) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right h7 _) 7
    _ = w 2 ^ 49 * (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w m ^ 7) ^ 7 := by
        simp only [mul_pow, ← pow_mul]
        exact mul_left_comm _ _ _

namespace normalized_swap_difference_le

theorem valuation_mul_right_cancel_le {F : Type} [Field F] (w : Valuation F Γ) (x y c : F) (hc : c ≠ 0)
    (h : w (x * c) ≤ w (y * c)) : w x ≤ w y := by
  rw [map_mul, map_mul] at h
  exact (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc))).1 h

theorem factor_alternating {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ g h, sec_103 D δ h g = -sec_103 D δ g h) ∧ (∀ g, sec_103 D δ g g = 0) ∧
    (∀ g g' h, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h) ≤ w (exists_integral_adjoint_separator D h)) ∧
    (∀ h, h ≠ 0 → w (sec_103 D δ (-1) h) ≤ w (exists_integral_adjoint_separator D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * sec_103 D δ (1 + g) h - g * sec_103 D δ g h) ≤ w (exists_integral_adjoint_separator D h)) := by
  obtain ⟨log_height_add_le_of_finrank_le, hmul, -⟩ := hap
  simp only [Nat.cast_ofNat] at log_height_add_le_of_finrank_le hmul
  have h0 : δ 0 = 0 := by
    have := log_height_add_le_of_finrank_le 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg,
      le_zero_iff, Valuation.zero_iff] at this
    exact this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by rw [add_neg_cancel, h0]; ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ h1
    rw [Valuation.map_neg]
    refine (log_height_add_le_of_finrank_le 1 (-1)).trans ?_
    simp [Valuation.map_neg]
  have hneg : ∀ h, h ≠ 0 → w (sec_103 D δ (-1) h) ≤ w (exists_integral_adjoint_separator D h) := by
    intro h hh
    refine valuation_mul_right_cancel_le w _ _ 2 h2 ?_
    have e : sec_103 D δ (-1) h * 2 = -δ (-1) * exists_integral_adjoint_separator D h := by
      simp only [sec_103, symbol, exists_integral_adjoint_separator, Derivation.map_neg, Derivation.map_one_eq_zero, neg_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, mul_comm (w (exists_integral_adjoint_separator D h))]
    exact mul_le_mul' hm1 le_rfl
  refine ⟨fun g h => ?_, fun g => ?_, fun g g' h hg hg' hh => ?_, hneg, fun g h hg hh hw => ?_⟩
  · simp only [sec_103, symbol]
    ring
  · simp [sec_103, symbol]
  · refine valuation_mul_right_cancel_le w _ _ (2 * (g * g')) (mul_ne_zero h2 (mul_ne_zero hg hg')) ?_
    have e : (sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h) * (2 * (g * g')) =
        exists_integral_adjoint_separator D h * (δ (g * g') - g * δ g' - g' * δ g) := by
      simp only [sec_103, symbol, exists_integral_adjoint_separator, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e, map_mul, map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, map_mul]
    exact hmul g g'
  · by_cases hg1 : 1 + g = 0
    · have eg : g = -1 := by linear_combination hg1
      rw [hg1, zero_mul, zero_sub, eg, neg_one_mul, neg_neg]
      exact hneg h hh
    · refine valuation_mul_right_cancel_le w _ _ 2 h2 ?_
      have e : ((1 + g) * sec_103 D δ (1 + g) h - g * sec_103 D δ g h) * 2 =
          (δ (1 + g) - δ g) * exists_integral_adjoint_separator D h := by
        simp only [sec_103, symbol, exists_integral_adjoint_separator, Derivation.map_add, Derivation.map_one_eq_zero, zero_add]
        field_simp
        ring
      rw [e, map_mul, map_mul, mul_comm (w (exists_integral_adjoint_separator D h))]
      refine mul_le_mul' ?_ le_rfl
      have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
      rw [e2]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
      refine (log_height_add_le_of_finrank_le 1 g).trans ?_
      rw [map_one, max_eq_left hw, mul_one]

theorem automorphy_complement_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (h2 : (2 : F) ≠ 0) (b V X : F) (M : Γ) (analytic_polynomial_condition_of_special_linear : b ≠ 0) (hV : V ≠ 0) (hX : 1 + b = -X)
    (hb : w b < 1) (hM1 : w (b * sec_103 D δ V b) ≤ M) (hM2 : w (b * exists_integral_adjoint_separator D V) ≤ M)
    (hM3 : w (exists_integral_adjoint_separator D X) ≤ M) :
    w (b * exists_integral_adjoint_separator D (-V)) ≤ M ∧ w (b * exists_integral_adjoint_separator D b) ≤ M ∧ w (b * exists_integral_adjoint_separator D (1 + b)) ≤ M ∧
    w (b * sec_103 D δ (-V) b) ≤ M ∧ w (b * sec_103 D δ b (-V)) ≤ M ∧
    w (b * sec_103 D δ (1 + b) (-V)) ≤ M ∧ w (b * sec_103 D δ (-V) (1 + b)) ≤ M ∧
    w (b * sec_103 D δ (1 + b) b) ≤ M ∧ w (b * sec_103 D δ b (1 + b)) ≤ M := by
  obtain ⟨hanti, homogeneous_component_eq_self_1, log_height_add_le_of_finrank_le, hneg, hshift⟩ := factor_alternating D w δ hap h2
  have h1b : w (1 + b) = 1 := w.map_one_add_of_lt hb
  have h_loc_11299 : w b ≤ 1 := hb.le
  have h_ne_zero_801 : 1 + b ≠ 0 := by
    intro h
    rw [h, map_zero] at h1b
    exact zero_ne_one h1b
  have h_loc_24386 : X ≠ 0 := by
    intro h
    rw [h, neg_zero] at hX
    exact h_ne_zero_801 hX
  have h_mem_432 : w X = 1 := by
    rw [show X = -(1 + b) by rw [hX, neg_neg], w.map_neg, h1b]
  have h_loc_12249 : ∀ g : F, exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
    intro g
    unfold exists_integral_adjoint_separator
    rw [map_neg, neg_div_neg_eq]
  have h_loc_20842 : D b = -D X := by
    rw [show b = -X - 1 by linear_combination hX, map_sub, map_neg,
      Derivation.map_one_eq_zero, sub_zero]
  have h_loc_14290 : b * exists_integral_adjoint_separator D b = D b := by
    unfold exists_integral_adjoint_separator
    field_simp
  have hDX : D X = X * exists_integral_adjoint_separator D X := by
    unfold exists_integral_adjoint_separator
    field_simp
  have e2 : w (b * exists_integral_adjoint_separator D b) ≤ M := by
    rw [h_loc_14290, h_loc_20842, w.map_neg, hDX, map_mul, h_mem_432, one_mul]
    exact hM3
  have e1 : w (b * exists_integral_adjoint_separator D (-V)) ≤ M := by
    rw [h_loc_12249]
    exact hM2
  have h_loc_20825 : exists_integral_adjoint_separator D (1 + b) = D b / (1 + b) := by
    unfold exists_integral_adjoint_separator
    rw [map_add, Derivation.map_one_eq_zero, zero_add]
  have spe_100 : w (b * exists_integral_adjoint_separator D (1 + b)) ≤ M := by
    calc w (b * exists_integral_adjoint_separator D (1 + b)) = w b * w (b * exists_integral_adjoint_separator D b) := by
          rw [h_loc_20825, h_loc_14290, map_mul, map_div₀, h1b, div_one]
      _ ≤ w (b * exists_integral_adjoint_separator D b) := mul_le_of_le_one_left' h_loc_11299
      _ ≤ M := e2
  have hdiff : w (sec_103 D δ (-V) b - sec_103 D δ V b) ≤ w (exists_integral_adjoint_separator D b) := by
    have hA := log_height_add_le_of_finrank_le (-1) V b (neg_ne_zero.mpr one_ne_zero) hV analytic_polynomial_condition_of_special_linear
    have hB := hneg b analytic_polynomial_condition_of_special_linear
    rw [show sec_103 D δ (-V) b - sec_103 D δ V b =
      (sec_103 D δ ((-1) * V) b - sec_103 D δ (-1) b - sec_103 D δ V b) + sec_103 D δ (-1) b by
        rw [neg_one_mul]; ring]
    exact w.map_add_le hA hB
  have finite_prime_condition_of_max_valuation_diff : w (b * sec_103 D δ (-V) b) ≤ M := by
    rw [show b * sec_103 D δ (-V) b = b * (sec_103 D δ (-V) b - sec_103 D δ V b) + b * sec_103 D δ V b by ring]
    refine w.map_add_le ?_ hM1
    calc w (b * (sec_103 D δ (-V) b - sec_103 D δ V b)) ≤ w b * w (exists_integral_adjoint_separator D b) := by
          rw [map_mul]; exact mul_le_mul_right hdiff _
      _ = w (b * exists_integral_adjoint_separator D b) := (map_mul w b _).symm
      _ ≤ M := e2
  have integral_polynomial_hypothesis_of_aux_conditions : w (b * sec_103 D δ b (-V)) ≤ M := by
    rw [hanti (-V) b, mul_neg, w.map_neg]
    exact finite_prime_condition_of_max_valuation_diff
  have key : ∀ h : F, h ≠ 0 → w (b * exists_integral_adjoint_separator D h) ≤ M → w (b * sec_103 D δ b h) ≤ M →
      w (b * sec_103 D δ (1 + b) h) ≤ M := by
    intro h hh hom h_loc_15441
    have hS := hshift b h analytic_polynomial_condition_of_special_linear hh h_loc_11299
    have hw : w (b * sec_103 D δ (1 + b) h) = w (b * ((1 + b) * sec_103 D δ (1 + b) h)) := by
      simp only [map_mul, h1b, one_mul]
    rw [hw, show b * ((1 + b) * sec_103 D δ (1 + b) h) =
      b * ((1 + b) * sec_103 D δ (1 + b) h - b * sec_103 D δ b h) + b * (b * sec_103 D δ b h) by ring]
    refine w.map_add_le ?_ ?_
    · calc w (b * ((1 + b) * sec_103 D δ (1 + b) h - b * sec_103 D δ b h)) ≤ w b * w (exists_integral_adjoint_separator D h) := by
            rw [map_mul]; exact mul_le_mul_right hS _
        _ = w (b * exists_integral_adjoint_separator D h) := (map_mul w b _).symm
        _ ≤ M := hom
    · rw [map_mul]
      exact (mul_le_of_le_one_left' h_loc_11299).trans h_loc_15441
  have eval_zero_combination_eq_sq := key (-V) (neg_ne_zero.mpr hV) e1 integral_polynomial_hypothesis_of_aux_conditions
  have differential_control_of_integrality := key b analytic_polynomial_condition_of_special_linear e2 (by rw [homogeneous_component_eq_self_1, mul_zero, map_zero]; exact zero_le)
  have h_loc_14860 : w (b * sec_103 D δ (-V) (1 + b)) ≤ M := by
    rw [hanti (1 + b) (-V), mul_neg, w.map_neg]
    exact eval_zero_combination_eq_sq
  have field_condition_of_matrix_valuation : w (b * sec_103 D δ b (1 + b)) ≤ M := by
    rw [hanti (1 + b) b, mul_neg, w.map_neg]
    exact differential_control_of_integrality
  exact ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq, h_loc_14860, differential_control_of_integrality, field_condition_of_matrix_valuation⟩


theorem log_deriv_ratio_le_max : Val fun D u w δ _ => SquareCornerBounds D w u →
    w ((u 0 + u 1) / u 3) < 1 ∧ w (1 + ((u 0 + u 1) / u 3)) = 1 ∧
    w (((u 0 + u 1) / u 3) * exists_integral_adjoint_separator D (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * exists_integral_adjoint_separator D (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * sec_103 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * sec_103 D δ ((u 0 + u 1) / u 3) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * sec_103 D δ (1 + ((u 0 + u 1) / u 3)) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * sec_103 D δ (-u 1 / u 3) (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * sec_103 D δ (1 + ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * sec_103 D δ ((u 0 + u 1) / u 3) (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have dimension_eq_1 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := by rw [map_ofNat]
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have analytic_polynomial_condition_of_special_linear : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) hu3
  have hV : u 1 / u 3 ≠ 0 := div_ne_zero (hu.ne 1) hu3
  have hX : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by
    field_simp
    linear_combination hsum
  have hb : w ((u 0 + u 1) / u 3) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (w.pos_iff.mpr hu3)).mpr hN.2.2
  have h1b : w (1 + (u 0 + u 1) / u 3) = 1 := w.map_one_add_of_lt hb
  obtain ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq, h_loc_14860, differential_control_of_integrality, field_condition_of_matrix_valuation⟩ := automorphy_complement_bound D w δ hap dimension_eq_1
    ((u 0 + u 1) / u 3) (u 1 / u 3) (u 2 / u 3)
    (max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3))))) analytic_polynomial_condition_of_special_linear hV hX hb (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  simp only [neg_div] at *
  exact ⟨hb, h1b, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq, h_loc_14860, differential_control_of_integrality, field_condition_of_matrix_valuation⟩

theorem log_deriv_div_antisymm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    exists_integral_adjoint_separator D (x / y) = -exists_integral_adjoint_separator D (y / x) := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem log_deriv_product_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    exists_integral_adjoint_separator D (g * h) = exists_integral_adjoint_separator D g + exists_integral_adjoint_separator D h := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem corner_scaled_log_deriv_bound : Val fun D u w δ _ => SquareCornerBounds D w u →
    w (((u 0 + u 1) / u 3) * exists_integral_adjoint_separator D (u 3 / u 2)) ≤
      max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * exists_integral_adjoint_separator D (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * sec_103 D δ (u 3 / u 2) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * sec_103 D δ (u 3 / u 2) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * sec_103 D δ ((u 0 + u 1) / u 3) (u 3 / u 2)) ≤
      max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * sec_103 D δ (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * sec_103 D δ (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨hb1, h_arg_6559, hU, h_ne_zero_1195, -, -, h_arg_704, h_arg_11601, -, h_lt_456, -⟩ :=
    log_deriv_ratio_le_max K F D u hu w δ q h2 hap hfr hN
  have h_loc_9568 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  obtain ⟨hanti, homogeneous_component_eq_self_1, log_height_add_le_of_finrank_le, hneg, -⟩ := factor_alternating D w δ hap h_loc_9568
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hne_101 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have hUne : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have h_loc_8593 : u 3 / u 2 ≠ 0 := div_ne_zero (hu.ne 3) (hu.ne 2)
  have h_ne_zero_552 : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h
    rw [h, map_zero] at h_arg_6559
    exact zero_ne_one h_arg_6559
  have h_loc_25122 : (1 + (u 0 + u 1) / u 3) * (u 3 / u 2) = -1 := by
    have e : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
      field_simp [hu.ne 3]
      linear_combination hs
    rw [e]
    field_simp [hu.ne 3, hu.ne 2]
  have h_loc_1525 : exists_integral_adjoint_separator D (u 3 / u 2) = -exists_integral_adjoint_separator D (u 2 / u 3) :=
    log_deriv_div_antisymm D _ _ (hu.ne 3) (hu.ne 2)
  set b := (u 0 + u 1) / u 3 with h_arg_12842
  set U := -u 1 / u 3 with h_arg_1752
  set W := u 3 / u 2 with h_loc_14994
  set M := max (w (b * sec_103 D δ (u 1 / u 3) b))
    (max (w (b * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) with hM
  have hC : w (exists_integral_adjoint_separator D (u 2 / u 3)) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hmul : ∀ x y : F, w x ≤ w y → w (b * x) ≤ w (b * y) := fun x y h => by
    rw [map_mul, map_mul]
    gcongr
  have h_le_2441 : w (b * sec_103 D δ (-1) U) ≤ M := (hmul _ _ (hneg U hUne)).trans hU
  have h_le_3800 : w (b * sec_103 D δ (-1) b) ≤ M := (hmul _ _ (hneg b hne_101)).trans h_ne_zero_1195
  have g1 : w (b * exists_integral_adjoint_separator D W) ≤ M := by
    rw [h_loc_1525, mul_neg, Valuation.map_neg, map_mul]
    exact (mul_le_of_le_one_left' hb1.le).trans hC
  have g2 : w (b * exists_integral_adjoint_separator D (b * W)) ≤ M := by
    rw [log_deriv_product_1 D b W hne_101 h_loc_8593, mul_add]
    exact Valuation.map_add_le _ h_ne_zero_1195 g1
  have lift_compatibility_of_intertwining : w (b * sec_103 D δ W U) ≤ M := by
    have e : b * sec_103 D δ W U = b * sec_103 D δ (-1) U - b * sec_103 D δ (1 + b) U -
        b * (sec_103 D δ ((1 + b) * W) U - sec_103 D δ (1 + b) U - sec_103 D δ W U) := by
      rw [h_loc_25122]
      ring
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ h_le_2441 h_arg_11601)
      ((hmul _ _ (log_height_add_le_of_finrank_le _ _ _ h_ne_zero_552 h_loc_8593 hUne)).trans hU)
  have level_subgroup_of_matrix_and_polynomial : w (b * sec_103 D δ W b) ≤ M := by
    have e : b * sec_103 D δ W b = b * sec_103 D δ (-1) b - b * sec_103 D δ (1 + b) b -
        b * (sec_103 D δ ((1 + b) * W) b - sec_103 D δ (1 + b) b - sec_103 D δ W b) := by
      rw [h_loc_25122]
      ring
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ h_le_3800 h_lt_456)
      ((hmul _ _ (log_height_add_le_of_finrank_le _ _ _ h_ne_zero_552 h_loc_8593 hne_101)).trans h_ne_zero_1195)
  have polynomial_bound_of_joint_filtration : w (b * sec_103 D δ b W) ≤ M := by
    rw [hanti W b, mul_neg, Valuation.map_neg]
    exact level_subgroup_of_matrix_and_polynomial
  have determinant_bounds_of_local_subgroups : w (b * sec_103 D δ U (b * W)) ≤ M := by
    have e : b * sec_103 D δ U (b * W) = -(b * sec_103 D δ b U + b * sec_103 D δ W U +
        b * (sec_103 D δ (b * W) U - sec_103 D δ b U - sec_103 D δ W U)) := by
      rw [hanti (b * W) U]
      ring
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ h_arg_704 lift_compatibility_of_intertwining)
      ((hmul _ _ (log_height_add_le_of_finrank_le _ _ _ hne_101 h_loc_8593 hUne)).trans hU)
  have continuous_polynomial_of_lie_reduction : w (b * sec_103 D δ W (b * W)) ≤ M := by
    have e : b * sec_103 D δ W (b * W) = -(b * sec_103 D δ b W +
        b * (sec_103 D δ (b * W) W - sec_103 D δ b W - sec_103 D δ W W)) := by
      rw [hanti (b * W) W, homogeneous_component_eq_self_1 W]
      ring
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_le _ polynomial_bound_of_joint_filtration ((hmul _ _ (log_height_add_le_of_finrank_le _ _ _ hne_101 h_loc_8593 h_loc_8593)).trans g1)
  exact ⟨g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, continuous_polynomial_of_lie_reduction⟩

theorem log_deriv_mul_nonzero_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    exists_integral_adjoint_separator D (x * y) = exists_integral_adjoint_separator D x + exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem gram_form_symmetric {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (x y : F) : gram_form_eq_quadratic_of_sum D δ q x y = gram_form_eq_quadratic_of_sum D δ q y x := by
  unfold gram_form_eq_quadratic_of_sum sec_103 symbol
  ring

theorem valuation_test_element_sub_swap : IterateGrowthBounds fun {_ F} _ _ _ D u => ∀ δ q : F → F,
    valuation_test_element D δ q u - valuation_test_element D δ q (u ∘ Equiv.swap 2 3) = -(((u 0 + u 1) / u 3) ^ 2 * ((gram_form_eq_quadratic_of_sum D δ q ((-u 1 / u 3) * (u 3 / u 2)) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - gram_form_eq_quadratic_of_sum D δ q (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) +
      (gram_form_eq_quadratic_of_sum D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (-u 1 / u 3) - gram_form_eq_quadratic_of_sum D δ q ((u 0 + u 1) / u 3) (-u 1 / u 3) - gram_form_eq_quadratic_of_sum D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (gram_form_eq_quadratic_of_sum D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (u 3 / u 2) - gram_form_eq_quadratic_of_sum D δ q ((u 0 + u 1) / u 3) (u 3 / u 2) - gram_form_eq_quadratic_of_sum D δ q (u 3 / u 2) (u 3 / u 2)) +
      (gram_form_eq_quadratic_of_sum D δ q (u 3 / u 2) (u 3 / u 2) - exists_integral_adjoint_separator D (u 3 / u 2) ^ 2) -
      (gram_form_eq_quadratic_of_sum D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) (-u 1 / u 3) - gram_form_eq_quadratic_of_sum D δ q (1 + ((u 0 + u 1) / u 3)) (-u 1 / u 3) - gram_form_eq_quadratic_of_sum D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (gram_form_eq_quadratic_of_sum D δ q (-1) (-u 1 / u 3) - exists_integral_adjoint_separator D (-u 1 / u 3) ^ 2) -
      (gram_form_eq_quadratic_of_sum D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) ((u 0 + u 1) / u 3) - gram_form_eq_quadratic_of_sum D δ q (1 + ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3) - gram_form_eq_quadratic_of_sum D δ q (u 3 / u 2) ((u 0 + u 1) / u 3)) +
      (gram_form_eq_quadratic_of_sum D δ q (-1) ((u 0 + u 1) / u 3) - exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) ^ 2))) +
      ((((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * exists_integral_adjoint_separator D (-u 1 / u 3) * (exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) - exists_integral_adjoint_separator D (-u 1 / u 3))) +
      ((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * gram_form_eq_quadratic_of_sum D δ q ((u 0 + u 1) / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * gram_form_eq_quadratic_of_sum D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) * (exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) - exists_integral_adjoint_separator D ((u 0 + u 1) / u 3))) +
      ((u 0 + u 1) / u 3) ^ 4 * (gram_form_eq_quadratic_of_sum D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) ^ 2)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) +
      (-2 * (((u 0 + u 1) / u 3) * (1 + 2 * ((u 0 + u 1) / u 3) + 3 * ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3) * exists_integral_adjoint_separator D (-u 1 / u 3) * (exists_integral_adjoint_separator D (-u 1 / u 3) - exists_integral_adjoint_separator D ((u 0 + u 1) / u 3)) +
      ((u 0 + u 1) / u 3) ^ 2 * (1 + ((u 0 + u 1) / u 3)) ^ 2 * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3 * gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) := by
  intro K F _ _ _ _ _ D u hu δ q
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hei_103 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hswap : valuation_test_element D δ q (u ∘ Equiv.swap 2 3) =
      (((u 0 + u 1) / u 2) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 2) ((u 0 + u 1) / u 2) +
        (u 0 + u 1) / u 2 * exists_integral_adjoint_separator D (-u 1 / u 2) *
          (exists_integral_adjoint_separator D ((u 0 + u 1) / u 2) - exists_integral_adjoint_separator D (-u 1 / u 2))) / (1 + (u 0 + u 1) / u 2) ^ 2 := by
    unfold valuation_test_element
    simp only [Function.comp_apply]
    rw [show Equiv.swap (2 : Fin 4) 3 0 = 0 from by decide,
      show Equiv.swap (2 : Fin 4) 3 1 = 1 from by decide,
      show Equiv.swap (2 : Fin 4) 3 3 = 2 from by decide]
  have h_loc_25122 : (u 0 + u 1) / u 2 = (u 0 + u 1) / u 3 * (u 3 / u 2) := by
    field_simp
  have hUW : -u 1 / u 2 = -u 1 / u 3 * (u 3 / u 2) := by
    field_simp
  have hm1 : (1 + (u 0 + u 1) / u 3) * (u 3 / u 2) = -1 := by
    field_simp
    linear_combination hs
  rw [hswap, h_loc_25122, hUW, hm1]
  dsimp only [valuation_test_element]
  set b := (u 0 + u 1) / u 3 with h_arg_12842
  set U := -u 1 / u 3 with h_arg_1752
  set W := u 3 / u 2 with h_loc_14994
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := div_ne_zero hei_103 h3
  have h_loc_10578 : U ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) h3
  have h_ne_zero_699 : W ≠ 0 := div_ne_zero h3 h2
  have hb1 : 1 + b ≠ 0 := by
    intro h
    rw [h, zero_mul] at hm1
    exact one_ne_zero (neg_eq_zero.mp hm1.symm)
  have hD : D ((1 + b) * W) = 0 := by
    rw [hm1, map_neg, Derivation.map_one_eq_zero, neg_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.map_one_eq_zero,
    zero_add] at hD
  have h_loc_2549 : D W = -(W * D b) / (1 + b) := by
    field_simp
    linear_combination hD
  have h_loc_1525 : exists_integral_adjoint_separator D W = -(b * exists_integral_adjoint_separator D b) / (1 + b) := by
    unfold exists_integral_adjoint_separator
    rw [h_loc_2549]
    field_simp
  have hW : W = -1 / (1 + b) := by
    field_simp
    linear_combination hm1
  rw [log_deriv_mul_nonzero_1 D U W h_loc_10578 h_ne_zero_699, log_deriv_mul_nonzero_1 D b W analytic_polynomial_condition_of_special_linear h_ne_zero_699, h_loc_1525,
    gram_form_symmetric D δ q (b * W) U, gram_form_symmetric D δ q (b * W) W,
    gram_form_symmetric D δ q b U, gram_form_symmetric D δ q W b,
    gram_form_symmetric D δ q (1 + b) U, gram_form_symmetric D δ q (1 + b) b]
  clear_value b U W
  generalize gram_form_eq_quadratic_of_sum D δ q (U * W) (b * W) = f1
  generalize gram_form_eq_quadratic_of_sum D δ q U (b * W) = f2
  generalize gram_form_eq_quadratic_of_sum D δ q W (b * W) = map_ring_bifiltration_exp_mul_exp
  generalize gram_form_eq_quadratic_of_sum D δ q U b = lie_bracket_matrix_intertwine
  generalize gram_form_eq_quadratic_of_sum D δ q W U = bracket_eq_zero_of_fixed
  generalize gram_form_eq_quadratic_of_sum D δ q b W = bracket_map_of_fixed_vector
  generalize gram_form_eq_quadratic_of_sum D δ q W W = trace_matrix_mul_vec_eq_zero
  generalize gram_form_eq_quadratic_of_sum D δ q U (1 + b) = measure_bound_at_eight
  generalize gram_form_eq_quadratic_of_sum D δ q (-1) U = measure_condition_nine
  generalize gram_form_eq_quadratic_of_sum D δ q b (1 + b) = joint_observable_some_none
  generalize gram_form_eq_quadratic_of_sum D δ q (-1) b = h_loc_14114
  generalize gram_form_eq_quadratic_of_sum D δ q b b = h_loc_22368
  generalize exists_integral_adjoint_separator D U = logarithmic_error_bound
  generalize exists_integral_adjoint_separator D b = permuted_coordinate_valuation_gap
  subst hW
  field_simp
  ring

theorem valuation_sq_mul_error_le_1 {F : Type} [Field F] (w : Valuation F Γ) (b E : F) (s M : Γ)
    (hE : w E ≤ w 2 * s ^ 2) (hs : w b * s ≤ M) : w (b ^ 2 * E) ≤ w 2 * M ^ 2 := by
  rw [map_mul, map_pow]
  calc w b ^ 2 * w E ≤ w b ^ 2 * (w 2 * s ^ 2) := mul_le_mul_right hE _
    _ = w 2 * (w b * s) ^ 2 := by rw [mul_pow]; exact mul_left_comm _ _ _
    _ ≤ w 2 * M ^ 2 := mul_le_mul_right (pow_le_pow_left' hs 2) _

theorem mul_max_le_of_both (a x y M : Γ) (hx : a * x ≤ M) (hy : a * y ≤ M) :
    a * max x y ≤ M := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem scaled_automorphy_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b g h : F) (M : Γ)
    (h1 : w (b * sec_103 D δ g h) ≤ M) (h2 : w (b * exists_integral_adjoint_separator D g) ≤ M) (h3 : w (b * exists_integral_adjoint_separator D h) ≤ M) :
    w b * size D w δ g h ≤ M := by
  unfold size
  rw [map_mul] at h1 h2 h3
  exact mul_max_le_of_both _ _ _ _ h1 (mul_max_le_of_both _ _ _ _ h2 h3)

theorem weighted_error_sum_bound {F : Type} [Field F] (w : Valuation F Γ)
    (b e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq h_loc_14860 differential_control_of_integrality : F) (T : Γ)
    (h1 : w (b ^ 2 * e1) ≤ T) (h2 : w (b ^ 2 * e2) ≤ T) (h3 : w (b ^ 2 * spe_100) ≤ T)
    (h4 : w (b ^ 2 * finite_prime_condition_of_max_valuation_diff) ≤ T) (h5 : w (b ^ 2 * integral_polynomial_hypothesis_of_aux_conditions) ≤ T) (abv_100 : w (b ^ 2 * eval_zero_combination_eq_sq) ≤ T)
    (h7 : w (b ^ 2 * h_loc_14860) ≤ T) (h_loc_9582 : w (b ^ 2 * differential_control_of_integrality) ≤ T) :
    w (b ^ 2 * (e1 + e2 + spe_100 + finite_prime_condition_of_max_valuation_diff - integral_polynomial_hypothesis_of_aux_conditions + eval_zero_combination_eq_sq - h_loc_14860 + differential_control_of_integrality)) ≤ T := by
  rw [show b ^ 2 * (e1 + e2 + spe_100 + finite_prime_condition_of_max_valuation_diff - integral_polynomial_hypothesis_of_aux_conditions + eval_zero_combination_eq_sq - h_loc_14860 + differential_control_of_integrality) = b ^ 2 * e1 + b ^ 2 * e2
      + b ^ 2 * spe_100 + b ^ 2 * finite_prime_condition_of_max_valuation_diff - b ^ 2 * integral_polynomial_hypothesis_of_aux_conditions + b ^ 2 * eval_zero_combination_eq_sq - b ^ 2 * h_loc_14860 + b ^ 2 * differential_control_of_integrality by ring]
  exact w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le
    (w.map_add_le (w.map_add_le h1 h2) h3) h4) h5) abv_100) h7) h_loc_9582

theorem corner_gram_bound : NaturalScalarFamilyCondition → Val fun D u w δ q => SquareCornerBounds D w u →
    w (((u 0 + u 1) / u 3) ^ 2 * ((gram_form_eq_quadratic_of_sum D δ q ((-u 1 / u 3) * (u 3 / u 2)) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - gram_form_eq_quadratic_of_sum D δ q (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) +
      (gram_form_eq_quadratic_of_sum D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (-u 1 / u 3) - gram_form_eq_quadratic_of_sum D δ q ((u 0 + u 1) / u 3) (-u 1 / u 3) - gram_form_eq_quadratic_of_sum D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (gram_form_eq_quadratic_of_sum D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (u 3 / u 2) - gram_form_eq_quadratic_of_sum D δ q ((u 0 + u 1) / u 3) (u 3 / u 2) - gram_form_eq_quadratic_of_sum D δ q (u 3 / u 2) (u 3 / u 2)) +
      (gram_form_eq_quadratic_of_sum D δ q (u 3 / u 2) (u 3 / u 2) - exists_integral_adjoint_separator D (u 3 / u 2) ^ 2) -
      (gram_form_eq_quadratic_of_sum D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) (-u 1 / u 3) - gram_form_eq_quadratic_of_sum D δ q (1 + ((u 0 + u 1) / u 3)) (-u 1 / u 3) - gram_form_eq_quadratic_of_sum D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (gram_form_eq_quadratic_of_sum D δ q (-1) (-u 1 / u 3) - exists_integral_adjoint_separator D (-u 1 / u 3) ^ 2) -
      (gram_form_eq_quadratic_of_sum D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) ((u 0 + u 1) / u 3) - gram_form_eq_quadratic_of_sum D δ q (1 + ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3) - gram_form_eq_quadratic_of_sum D δ q (u 3 / u 2) ((u 0 + u 1) / u 3)) +
      (gram_form_eq_quadratic_of_sum D δ q (-1) ((u 0 + u 1) / u 3) - exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) ^ 2))) ≤
      w 2 * (max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3))))) ^ 2 := by
  intro hAlg K F _ _ _ _ _ D u hme_100 w δ q exists_norm_reduction hap h_loc_15541 h_loc_19040
  obtain ⟨-, submodule_independence, finite_module_eq, finsupp_identity, matrix_submodule_bound, -, h_le_1064, h_loc_21539, -, h_ne_zero_141, -⟩ :=
    log_deriv_ratio_le_max K F D u hme_100 w δ q exists_norm_reduction hap h_loc_15541 h_loc_19040
  obtain ⟨integral_finset, finite_group_eq, matrix_geometry_identity, submodule_geometry_eq, submodule_geometry, h_le_2747, h_loc_21658⟩ :=
    corner_scaled_log_deriv_bound K F D u hme_100 w δ q exists_norm_reduction hap h_loc_15541 h_loc_19040
  have hL := hAlg.2.1 K F D u hme_100 w δ q exists_norm_reduction hap h_loc_15541
  have h3 : u 3 ≠ 0 := hme_100.ne 3
  have hb : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hme_100.off 0 1 (by decide)) h3
  have hb1 : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h; rw [h, map_zero] at submodule_independence; exact zero_ne_one submodule_independence
  have hU : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hme_100.ne 1)) h3
  have hW : u 3 / u 2 ≠ 0 := div_ne_zero h3 (hme_100.ne 2)
  have h_loc_25122 := mul_ne_zero hb hW
  set M := max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
    (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) with hM
  have h_le_3896 : w ((u 0 + u 1) / u 3 * sec_103 D δ (u 3 / u 2) (u 3 / u 2)) ≤ M := by
    simp [sec_103, symbol]
  have hS := scaled_automorphy_bound D w δ ((u 0 + u 1) / u 3)
  have hX := mul_max_le_of_both (w ((u 0 + u 1) / u 3))
  have hT := valuation_sq_mul_error_le_1 w ((u 0 + u 1) / u 3)
  apply weighted_error_sum_bound
  · exact hT _ _ _ (hL _ _ _ hU h_loc_25122 hW).1
      (hX _ _ _ (hS _ _ _ h_le_2747 finite_module_eq finite_group_eq) (hS _ _ _ h_loc_21658 integral_finset finite_group_eq))
  · exact hT _ _ _ (hL _ _ _ hb hU hW).1
      (hX _ _ _ (hS _ _ _ h_le_1064 finsupp_identity finite_module_eq) (hS _ _ _ matrix_geometry_identity integral_finset finite_module_eq))
  · exact hT _ _ _ (hL _ _ _ hb hW hW).1
      (hX _ _ _ (hS _ _ _ submodule_geometry finsupp_identity integral_finset) (hS _ _ _ h_le_3896 integral_finset integral_finset))
  · exact hT _ _ _ (hL _ _ _ hW hW hW).2.2.1 (by rw [← map_mul]; exact integral_finset)
  · exact hT _ _ _ (hL _ _ _ hb1 hU hW).1
      (hX _ _ _ (hS _ _ _ h_loc_21539 matrix_submodule_bound finite_module_eq) (hS _ _ _ matrix_geometry_identity integral_finset finite_module_eq))
  · exact hT _ _ _ (hL _ _ _ hU hU hU).2.1 (by rw [← map_mul]; exact finite_module_eq)
  · exact hT _ _ _ (hL _ _ _ hb1 hb hW).1
      (hX _ _ _ (hS _ _ _ h_ne_zero_141 matrix_submodule_bound finsupp_identity) (hS _ _ _ submodule_geometry_eq integral_finset finsupp_identity))
  · exact hT _ _ _ (hL _ _ _ hb hb hb).2.1 (by rw [← map_mul]; exact finsupp_identity)

theorem valuation_sq_mul_error_le {F : Type} [Field F] (w : Valuation F Γ) (b E j o : F) (M : Γ)
    (hE : w E ≤ w 2 * max (w j) (w o) * w o) (hj : w (b * j) ≤ M) (ho : w (b * o) ≤ M) :
    w (b ^ 2 * E) ≤ w 2 * M ^ 2 := by
  have hm : w b * max (w j) (w o) ≤ M := by
    rcases max_choice (w j) (w o) with h | h <;> rw [h, ← map_mul] <;> assumption
  have ho' : w b * w o ≤ M := by rw [← map_mul]; exact ho
  calc w (b ^ 2 * E) = w b ^ 2 * w E := by rw [map_mul, map_pow]
    _ ≤ w b ^ 2 * (w 2 * max (w j) (w o) * w o) := mul_le_mul_right hE _
    _ = w 2 * ((w b * max (w j) (w o)) * (w b * w o)) := by simp only [sq]; ac_rfl
    _ ≤ w 2 * (M * M) := mul_le_mul_right (mul_le_mul' hm ho') _
    _ = w 2 * M ^ 2 := by rw [sq]

theorem valuation_fourth_mul_error_le {F : Type} [Field F] (w : Valuation F Γ) (b E o : F) (M : Γ)
    (hb : w b ≤ 1) (hE : w E ≤ w 2 * w o ^ 2) (ho : w (b * o) ≤ M) :
    w (b ^ 4 * E) ≤ w 2 * M ^ 2 := by
  have ho' : w b * w o ≤ M := by rw [← map_mul]; exact ho
  calc w (b ^ 4 * E) = w b ^ 4 * w E := by rw [map_mul, map_pow]
    _ ≤ w b ^ 4 * (w 2 * w o ^ 2) := mul_le_mul_right hE _
    _ = w b ^ 2 * (w 2 * (w b * w o) ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ 1 * (w 2 * M ^ 2) :=
        mul_le_mul' (pow_le_one' hb 2) (mul_le_mul_right (pow_le_pow_left' ho' 2) _)
    _ = w 2 * M ^ 2 := one_mul _

theorem corner_scaled_gram_bound : NaturalScalarFamilyCondition → Val fun D u w δ q => SquareCornerBounds D w u →
    w ((((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * exists_integral_adjoint_separator D (-u 1 / u 3) * (exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) - exists_integral_adjoint_separator D (-u 1 / u 3))) +
      ((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * gram_form_eq_quadratic_of_sum D δ q ((u 0 + u 1) / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * gram_form_eq_quadratic_of_sum D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) * (exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) - exists_integral_adjoint_separator D ((u 0 + u 1) / u 3))) +
      ((u 0 + u 1) / u 3) ^ 4 * (gram_form_eq_quadratic_of_sum D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) ^ 2)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) ≤
      w 2 * (max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3))))) ^ 2 := by
  intro hA K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, hL, -, -⟩ := hA
  have h_loc_2020 := hL K F D u hu w δ q h2 hap hfr
  obtain ⟨hb1, hb2, hU, h_ne_zero_1195, -, -, -, -, h_lt_414, -, h_loc_6251⟩ :=
    log_deriv_ratio_le_max K F D u hu w δ q h2 hap hfr hN
  set b := (u 0 + u 1) / u 3 with h_arg_12842
  set U := -u 1 / u 3 with h_arg_1752
  set M := max (w (b * sec_103 D δ (u 1 / u 3) b)) (max (w (b * exists_integral_adjoint_separator D (u 1 / u 3)))
    (w (exists_integral_adjoint_separator D (u 2 / u 3)))) with h_arg_5284
  by_cases analytic_polynomial_condition_of_special_linear : b = 0
  · rw [analytic_polynomial_condition_of_special_linear]; simp
  have h_loc_10578 : U ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have h_loc_11299 : w b ≤ 1 := le_of_lt hb1
  have hi := (h_loc_2020 U b U h_loc_10578 analytic_polynomial_condition_of_special_linear h_loc_10578).2.2.2 h_loc_11299 hb2
  have hj := (h_loc_2020 b b b analytic_polynomial_condition_of_special_linear analytic_polynomial_condition_of_special_linear analytic_polynomial_condition_of_special_linear).2.2.2 h_loc_11299 hb2
  have hk := (h_loc_2020 b b b analytic_polynomial_condition_of_special_linear analytic_polynomial_condition_of_special_linear analytic_polynomial_condition_of_special_linear).2.2.1
  have e1 := valuation_sq_mul_error_le w b _ _ _ M hi h_lt_414 hU
  have e2 := valuation_sq_mul_error_le w b _ _ _ M hj h_loc_6251 h_ne_zero_1195
  have spe_100 := valuation_fourth_mul_error_le w b _ _ M h_loc_11299 hk h_ne_zero_1195
  rw [map_div₀, map_pow, hb2, one_pow, div_one]
  exact Valuation.map_add_le w (Valuation.map_add_le w e1 e2) spe_100

theorem valuation_cubic_le_one {F : Type} [Field F] (w : Valuation F Γ) (x : F) (hx : w x ≤ 1) :
    w (1 + 2 * x + 3 * x ^ 2 + x ^ 3) ≤ 1 := by
  have e : (1 + 2 * x + 3 * x ^ 2 + x ^ 3 : F) =
      1 + (x + x) + (x ^ 2 + x ^ 2 + x ^ 2) + x ^ 3 := by ring
  have h2 : w (x ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx 2
  have h3 : w (x ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx 3
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_add_le (le_of_eq w.map_one) ?_) ?_) h3
  · exact w.map_add_le hx hx
  · exact w.map_add_le (w.map_add_le h2 h2) h2

theorem valuation_div_sq_le_one {F : Type} [Field F] (w : Valuation F Γ) (q : F → F) (g : F)
    (hb : ∀ g, w (q g) ≤ w g ^ 2) (hg : g ≠ 0) : w (q g / g ^ 2) ≤ 1 := by
  have hpos : 0 < w g ^ 2 := pow_pos ((Valuation.pos_iff w).mpr hg) 2
  rw [map_div₀, map_pow, div_le_iff₀ hpos, one_mul]
  exact hb g

theorem weighted_log_error_bound {F : Type} [Field F] (w : Valuation F Γ)
    (b logarithmic_error_bound permuted_coordinate_valuation_gap j h_mem_213 Alg_100 P A : F) (M : Γ) (hb : w b ≤ 1) (h1b : w (1 + b) = 1)
    (hU : w (b * logarithmic_error_bound) ≤ M) (h_loc_25128 : w (b * permuted_coordinate_valuation_gap) ≤ M) (hj : w (b * j) ≤ M)
    (h_loc_3196 : w h_mem_213 ≤ 1) (hQb : w Alg_100 ≤ 1) (hP : b * (logarithmic_error_bound - permuted_coordinate_valuation_gap) = -P) (hA : w (P * logarithmic_error_bound) = w A) :
    w (-2 * (b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * logarithmic_error_bound * (logarithmic_error_bound - permuted_coordinate_valuation_gap) +
      b ^ 2 * (1 + b) ^ 2 * permuted_coordinate_valuation_gap ^ 2 + b ^ 3 * (j ^ 2 + h_mem_213 * permuted_coordinate_valuation_gap ^ 2 + Alg_100 * logarithmic_error_bound ^ 2 + logarithmic_error_bound * permuted_coordinate_valuation_gap)) /
      (1 + b) ^ 2) ≤ w 2 * max (w A) (M ^ 2) := by
  have e : b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * logarithmic_error_bound * (logarithmic_error_bound - permuted_coordinate_valuation_gap) +
      b ^ 2 * (1 + b) ^ 2 * permuted_coordinate_valuation_gap ^ 2 + b ^ 3 * (j ^ 2 + h_mem_213 * permuted_coordinate_valuation_gap ^ 2 + Alg_100 * logarithmic_error_bound ^ 2 + logarithmic_error_bound * permuted_coordinate_valuation_gap) =
      -((1 + 2 * b + 3 * b ^ 2 + b ^ 3) * (P * logarithmic_error_bound)) + ((1 + b) ^ 2 * (b * permuted_coordinate_valuation_gap) ^ 2 +
        (b * (b * j) ^ 2 + b * h_mem_213 * (b * permuted_coordinate_valuation_gap) ^ 2 + b * Alg_100 * (b * logarithmic_error_bound) ^ 2 +
          b * (b * logarithmic_error_bound) * (b * permuted_coordinate_valuation_gap))) := by
    linear_combination ((1 + 2 * b + 3 * b ^ 2 + b ^ 3) * logarithmic_error_bound) * hP
  have hM2 : ∀ x y : F, w x ≤ M → w y ≤ M → w (x * y) ≤ M ^ 2 := fun x y hx hy => by
    rw [map_mul, pow_two]; exact mul_le_mul' hx hy
  have hsq : ∀ c : F, w c ≤ M → w (c ^ 2) ≤ M ^ 2 := fun c hc => by
    rw [map_pow]; exact pow_le_pow_left' hc 2
  have h_le_6898 : ∀ c : F, w c ≤ M ^ 2 → w (b * c) ≤ M ^ 2 := fun c hc => by
    rw [map_mul]; exact (mul_le_mul' hb hc).trans (by rw [one_mul])
  have h_le_1633 : ∀ Q c : F, w Q ≤ 1 → w c ≤ M → w (b * Q * c ^ 2) ≤ M ^ 2 := fun Q c hQ hc => by
    rw [mul_assoc]; refine h_le_6898 _ ?_
    rw [map_mul]; refine (mul_le_mul' hQ (hsq c hc)).trans ?_
    rw [one_mul]
  have hX : w (b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * logarithmic_error_bound * (logarithmic_error_bound - permuted_coordinate_valuation_gap) +
      b ^ 2 * (1 + b) ^ 2 * permuted_coordinate_valuation_gap ^ 2 + b ^ 3 * (j ^ 2 + h_mem_213 * permuted_coordinate_valuation_gap ^ 2 + Alg_100 * logarithmic_error_bound ^ 2 + logarithmic_error_bound * permuted_coordinate_valuation_gap)) ≤
      max (w A) (M ^ 2) := by
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [Valuation.map_neg, map_mul, ← hA]
      exact ((mul_le_mul' (valuation_cubic_le_one w b hb) le_rfl).trans (by rw [one_mul])).trans
        (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      refine w.map_add_le ?_ ?_
      · rw [map_mul, map_pow, h1b, one_pow, one_mul]
        exact hsq _ h_loc_25128
      · refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
        · exact h_le_6898 _ (hsq _ hj)
        · exact h_le_1633 h_mem_213 _ h_loc_3196 h_loc_25128
        · exact h_le_1633 Alg_100 _ hQb hU
        · rw [mul_assoc]; exact h_le_6898 _ (hM2 _ _ hU h_loc_25128)
  rw [map_div₀, map_pow, h1b, one_pow, div_one, map_mul, Valuation.map_neg]
  exact mul_le_mul' le_rfl hX

theorem corner_cubic_error_bound : Val fun D u w δ q => SquareCornerBounds D w u →
    w (-2 * (((u 0 + u 1) / u 3) * (1 + 2 * ((u 0 + u 1) / u 3) + 3 * ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3) * exists_integral_adjoint_separator D (-u 1 / u 3) * (exists_integral_adjoint_separator D (-u 1 / u 3) - exists_integral_adjoint_separator D ((u 0 + u 1) / u 3)) +
      ((u 0 + u 1) / u 3) ^ 2 * (1 + ((u 0 + u 1) / u 3)) ^ 2 * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3 * gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) ≤
      w 2 * max (w (u 0 / u 3 * exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1)))
        ((max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3))))) ^ 2) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨hb1, h_arg_6559, h_subset_15, h_ne_zero_1195, -, h_lt_414, -⟩ := log_deriv_ratio_le_max K F D u hu w δ q h2 hap hfr hN
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have hei_103 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_loc_10578 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) h3
  have analytic_polynomial_condition_of_special_linear : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero hei_103 h3
  have hP : (u 0 + u 1) / u 3 * (exists_integral_adjoint_separator D (-u 1 / u 3) - exists_integral_adjoint_separator D ((u 0 + u 1) / u 3)) =
      -(u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 1)) := by
    unfold exists_integral_adjoint_separator
    simp only [Derivation.leibniz_div, map_add, map_neg, smul_eq_mul]
    field_simp
    ring
  have hA : w (u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 1) * exists_integral_adjoint_separator D (-u 1 / u 3)) =
      w (u 0 / u 3 * exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1)) := by
    have h_loc_13606 : exists_integral_adjoint_separator D (-u 1 / u 3) = exists_integral_adjoint_separator D (u 1 / u 3) := by
      unfold exists_integral_adjoint_separator; rw [neg_div, map_neg, neg_div_neg_eq]
    rw [h_loc_13606, mul_right_comm]
  unfold gram_form_eq_quadratic_of_sum
  exact weighted_log_error_bound w _ _ _ _ _ _ _ _ _ hb1.le h_arg_6559 h_subset_15 h_ne_zero_1195 h_lt_414
    (valuation_div_sq_le_one w q _ hfr.bound h_loc_10578) (valuation_div_sq_le_one w q _ hfr.bound analytic_polynomial_condition_of_special_linear) hP hA

theorem weighted_log_deriv_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Com_101 D u) :
    (u 0 + u 1) * exists_integral_adjoint_separator D (u 1 / u 3) = -(u 0 * exists_integral_adjoint_separator D (u 0 / u 1) + u 2 * exists_integral_adjoint_separator D (u 2 / u 3)) := by
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hs : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = -1 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    field_simp
    linear_combination e
  have hD : D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3) = 0 := by
    have e := congrArg D hs
    rwa [D.map_add, D.map_add, D.map_neg, D.map_one_eq_zero, neg_zero] at e
  have hl := D.leibniz (u 0 / u 1) (u 1 / u 3)
  rw [show u 0 / u 1 * (u 1 / u 3) = u 0 / u 3 by field_simp, smul_eq_mul, smul_eq_mul] at hl
  have he : D (u 0 / u 1) = (D (u 0 / u 3) - u 0 / u 1 * D (u 1 / u 3)) * (u 3 / u 1) := by
    rw [hl]
    field_simp
    ring
  have key : (u 0 + u 1) * exists_integral_adjoint_separator D (u 1 / u 3) + (u 0 * exists_integral_adjoint_separator D (u 0 / u 1) + u 2 * exists_integral_adjoint_separator D (u 2 / u 3)) =
      u 3 * (D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3)) := by
    unfold w_arith.LevelSeven_1.exists_integral_adjoint_separator
    rw [he]
    field_simp
    ring
  rw [hD, mul_zero] at key
  linear_combination key

theorem valuation_mul_of_unit_right {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (hb : w b = 1) :
    w (a * b) = w a := by
  rw [map_mul, hb, mul_one]

theorem pair_height_eq_of_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k : Fin 4) (hk : n746359 w u = w (u k)) :
    pp D w u i j = w (u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7 / u k ^ 2) := by
  unfold w_arith.LevelSeven_1.pp
  rw [hk, map_div₀, map_pow]

theorem corner_ratio_product_bound : Val fun D u w δ _ => SquareCornerBounds D w u →
    exists_fixed_tripotent_of_idempotent w u (u 0 / u 3 * exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1) / u 0) ≤ strict_valuation_product_bounds D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q _ _ _ hN
  obtain ⟨-, hb1, h_mem_2364⟩ := hN
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have eva_108 : ∀ i, w (u i) ≠ 0 := fun i h => hu.ne i ((Valuation.zero_iff w).1 h)
  have hs := hu.eq
  rw [Fin.sum_univ_four] at hs
  have hei_103 : w (u 0) = w (u 1) := by
    have e := Valuation.map_add_eq_of_lt_left w (x := -u 1) (y := u 0 + u 1)
      (by rwa [Valuation.map_neg])
    rwa [show -u 1 + (u 0 + u 1) = u 0 by ring, Valuation.map_neg] at e
  have h_loc_20595 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
  have h23 : w (u 2) = w (u 3) := by
    have e := Valuation.map_add_eq_of_lt_left w (x := -u 3) (y := u 2 + u 3)
      (by rwa [Valuation.map_neg, h_loc_20595, Valuation.map_neg])
    rwa [show -u 3 + (u 2 + u 3) = u 2 by ring, Valuation.map_neg] at e
  have h_ne_zero_646 : w (u 1 / u 0) = 1 := by rw [map_div₀, hei_103, div_self (eva_108 1)]
  have h_loc_1376 : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self (eva_108 3)]
  have hnA : n746359 w u = max (w (u 1)) (w (u 3)) := by
    apply le_antisymm
    · unfold w_arith.PolyValuations.n746359
      refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hei_103, h23]
    · exact max_le (valuation_le_coordinate_bound w u 1) (valuation_le_coordinate_bound w u 3)
  have hep : ∀ i j, pp D w u i j ≤ f670928 D w u := fun i j => by
    unfold w_arith.LevelSeven_1.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have coordinate_height_bound_one : (f670928 D w u * o153732 D w u) ^ 7 ≤ strict_valuation_product_bounds D w δ u := by
    unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hz2 : ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) ^ 7 ≤
      strict_valuation_product_bounds D w δ u := by
    unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hX : exists_fixed_tripotent_of_idempotent w u (u 0 / u 3 * exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1) / u 0) =
      w ((u 0 * exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7 *
        (u 1 ^ 2 * u 2 ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) ^ 7 := by
    unfold w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent
    rw [Fin.prod_univ_four]
    congr 2
    field_simp
  rw [hX]
  rcases le_or_gt (w (u 1)) (w (u 3)) with h_le_4758 | hga
  · have hk : n746359 w u = w (u 3) := by rw [hnA, max_eq_right h_le_4758]
    refine le_trans (pow_le_pow_left'      ?_ 7) coordinate_height_bound_one
    calc w ((u 0 * exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7 *
          (u 1 ^ 2 * u 2 ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
        = w (u 1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / u 3 ^ 2 *
          (u 0 * u 1 * exists_integral_adjoint_separator D (u 0 / u 1) ^ 7 / u 3 ^ 2) * (u 2 / u 3) ^ 2) := by
          congr 1
          field_simp
      _ = pp D w u 1 3 * pp D w u 0 1      := by
          rw [valuation_mul_of_unit_right w _ ((u              2 / u 3) ^ 2) (by rw [map_pow, h_loc_1376, one_pow]),
            pair_height_eq_of_max D w u 1                3 3 hk, pair_height_eq_of_max D w u 0 1 3 hk, ← map_mul]
      _ ≤ f670928 D w u * o153732 D w u := mul_le_mul' (hep 1 3) (le_max_left _ _)
  · have hk : n746359 w u = w (u 1) := by rw [hnA, max_eq_left hga.le]
    have aev_102 : scaled_from_cols_weight_le w u = w (u 3 / u 1) := by
      unfold w_arith.PolyValuations.scaled_from_cols_weight_le
      rw [hei_103, h23, max_self, max_self, min_eq_right hga.le, hk, map_div₀]
    have local_valuation_transfer_of_variable_family := weighted_log_deriv_identity D u            hu
    rcases le_or_gt (w (u 0 * exists_integral_adjoint_separator D (u 0 / u 1))) (w (u 2 * exists_integral_adjoint_separator D (u 2 / u 3))) with hle | hlt
    · refine le_trans (pow_le_pow_left'    ?_ 7) coordinate_height_bound_one
      have h_loc_18716 : w (u 3 / u 1) ≤ 1     := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.2  (eva_108 1))).2 hga.le
      calc w ((u 0 * exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
          = w ((u 0 * exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7) *
            w (u 1 ^ 2 * u 2 ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)) := map_mul _ _ _
        _ ≤ w ((u 2 * exists_integral_adjoint_separator D (u 2 / u 3)) ^ 7) *
            w (u 1 ^ 2 * u 2 ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)) := by
            refine mul_le_mul' ?_ le_rfl
            rw [map_pow, map_pow]
            exact pow_le_pow_left' hle     7
        _ = w ((u 2 * exists_integral_adjoint_separator D (u 2 / u 3)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) :=
            (map_mul _ _ _).symm
        _ = w (u 1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7 / u 1 ^ 2) *
            ((u 1 / u 0) ^ 6 * (u 2 /      u 3) ^ 8) * (u 3 / u 1)) := by
            congr 1
            field_simp
        _ = w (u 1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7 / u 1 ^ 2)) * w (u 3 / u 1) := by
            rw [map_mul w (u 1 * u 3 *     exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
              (u 2 * u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7 / u 1 ^ 2) *
              ((u 1 / u 0) ^ 6 * (u 2      / u 3) ^ 8)) (u 3 / u 1)]
            rw [valuation_mul_of_unit_right w _                ((u 1 / u 0) ^ 6 * (u 2 / u 3) ^ 8)
              (by rw [map_mul, map_pow,    map_pow, h_ne_zero_646, h_loc_1376, one_pow, one_pow, one_mul])]
        _ ≤ w (u 1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7 / u 1 ^ 2)) := mul_le_of_le_one_right' h_loc_18716
        _ = pp D w u 1 3 * pp D w u 2      3 := by
            rw [pair_height_eq_of_max D w                u 1 3 1 hk, pair_height_eq_of_max D w u 2 3 1 hk, ← map_mul]
        _ ≤ f670928 D w u * o153732 D w u := mul_le_mul' (hep 1 3) (le_max_right _ _)
    · have h_mem_1949 : w ((u 0 + u 1) * exists_integral_adjoint_separator D (u 1 / u 3)) = w (u 0 * exists_integral_adjoint_separator D (u 0 / u 1)) := by
        rw [local_valuation_transfer_of_variable_family, Valuation.map_neg, Valuation.map_add_eq_of_lt_left w hlt]
      refine le_trans (pow_le_pow_left'    ?_ 7) hz2
      calc w ((u 0 * exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
          = w (((u 0 + u 1) * exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) := by
            rw [map_mul, map_mul, map_pow, map_pow, h_mem_1949]
        _ = w (((u 0 + u 1) / u 1) ^ 7     * (u 1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / u 1 ^ 2) ^ 2 /
            (u 3 / u 1) ^ 5 * ((u 1 /      u 0) ^ 6 * (u 2 / u 3) ^ 2)) := by
            congr 1
            field_simp
        _ = (w (u 0 + u 1) / n746359 w u) ^ 7 * pp D w u 1 3 ^ 2 / scaled_from_cols_weight_le w u ^ 5 := by
            rw [valuation_mul_of_unit_right w _                ((u 1 / u 0) ^ 6 * (u 2 / u 3) ^ 2)
              (by rw [map_mul, map_pow,    map_pow, h_ne_zero_646, h_loc_1376, one_pow, one_pow, one_mul]),
              pair_height_eq_of_max D w u                1 3 1 hk, aev_102, hk]
            simp only [map_div₀, map_mul,  map_pow]
        _ ≤ (w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5 := by
            simp only [div_eq_mul_inv]
            exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (hep 1 3) 2)) le_rfl

theorem corner_sum_ratio_square_bound : Val fun D u w δ _ => SquareCornerBounds D w u →
    exists_fixed_tripotent_of_idempotent w u (((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 / u 0) ≤
      strict_valuation_product_bounds D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu3 := hu.ne 3
  have hei_103 : w (u 0) = w (u 1) := by
    have e : u 0 = (u 0 + u 1) + -u 1 := by ring
    calc w (u 0) = w ((u 0 + u 1) + -u 1) := congrArg w e
      _ = w (-u 1) := Valuation.map_add_eq_of_lt_right _ (by rw [Valuation.map_neg]; exact hN.2.1)
      _ = w (u 1) := Valuation.map_neg _ _
  have hz : valuation_threshold_1 D w δ u ^ 14 ≤ strict_valuation_product_bounds D w δ u := by
    unfold strict_valuation_product_bounds
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine le_trans ?_ hz
  simp only [valuation_threshold_1, hN, ↓reduceIte]
  have hE : (∏ i, u i) ^ 2 * (((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 /
      u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 * distinguished_field_element_5 D δ u ^ 14 * (u 1 ^ 14 / u 0 ^ 8) := by
    unfold distinguished_field_element_5
    field_simp
  have ha : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr hu0
  have abv_100 : w (u 1) ^ 14 / w (u 0) ^ 8 = w (u 0) ^ 6 := by
    rw [← hei_103, show (14 : ℕ) = 6 + 8 from rfl, pow_add, mul_div_assoc,
      div_self (pow_ne_zero _ ha), mul_one]
  unfold exists_fixed_tripotent_of_idempotent
  rw [hE, map_mul, map_mul, map_div₀, map_pow, map_pow, map_pow, map_pow, abv_100, map_mul, map_pow]
  have hle : w (u 0) ^ 6 ≤ n746359 w u ^ 6 := pow_le_pow_left' (valuation_le_coordinate_bound w u 0) 6
  calc (w (∏ i, u i) ^ 2 * w (distinguished_field_element_5 D δ u) ^ 14 * w (u 0) ^ 6) ^ 7
      ≤ (w (∏ i, u i) ^ 2 * w (distinguished_field_element_5 D δ u) ^ 14 * n746359 w u ^ 6) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right hle _) 7
    _ = (w (∏ i, u i) * w (distinguished_field_element_5 D δ u) ^ 7 * n746359 w u ^ 3) ^ 14 := by
        simp only [mul_pow, ← pow_mul]

theorem min_max_power_bound (a c e : Γ) (h_loc_7203 : e ≤ a) (normalized_weight_parameter_eq : e ≤ c) :
    e ^ 7 * max a c ^ 6 * min a c ^ 5 ≤ a ^ 6 * c ^ 12 := by
  rcases le_total a c with h | h
  · rw [max_eq_right h, min_eq_left h]
    have h7 : e ^ 7 ≤ a * c ^ 6 := by
      rw [pow_succ']
      exact (mul_le_mul_left h_loc_7203 _).trans (mul_le_mul_right (pow_le_pow_left' normalized_weight_parameter_eq 6) _)
    calc e ^ 7 * c ^ 6 * a ^ 5 ≤ a * c ^ 6 * c ^ 6 * a ^ 5 :=
          mul_le_mul_left (mul_le_mul_left h7 _) _
      _ = a ^ 6 * c ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · rw [max_eq_left h, min_eq_right h]
    calc e ^ 7 * a ^ 6 * c ^ 5 ≤ c ^ 7 * a ^ 6 * c ^ 5 :=
          mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' normalized_weight_parameter_eq 7) _) _
      _ = a ^ 6 * c ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem normalized_min_max_bound (a c e l : Γ) (ha : a ≠ 0) (hc : c ≠ 0) (h_loc_7203 : e ≤ a)
    (normalized_weight_parameter_eq : e ≤ c) :
    (a * a * c * c) ^ 2 * ((e / c * l) ^ 2 / a) ^ 7 / a ≤
      (e / max a c) ^ 7 * (a * c * l ^ 7 / max a c ^ 2) ^ 2 / (min a c / max a c) ^ 5 := by
  rcases eq_or_ne l 0 with hl | hl
  · simp [hl]
  rcases eq_or_ne e 0 with he | he
  · simp [he]
  have hN : max a c ≠ 0 := by rcases max_choice a c with h | h <;> rw [h] <;> assumption
  have hm : min a c ≠ 0 := by rcases min_choice a c with h | h <;> rw [h] <;> assumption
  have e1 : (a * a * c * c) ^ 2 * ((e / c * l) ^ 2 / a) ^ 7 / a =
      e ^ 14 * l ^ 14 / (a ^ 4 * c ^ 10) := by
    field_simp
  have e2 : (e / max a c) ^ 7 * (a * c * l ^ 7 / max a c ^ 2) ^ 2 / (min a c / max a c) ^ 5 =
      e ^ 7 * a ^ 2 * c ^ 2 * l ^ 14 / (max a c ^ 6 * min a c ^ 5) := by
    field_simp
  rw [e1, e2, div_le_div_iff₀ (zero_lt_iff.2 (by simp [ha, hc]))
    (zero_lt_iff.2 (by simp [hN, hm]))]
  calc e ^ 14 * l ^ 14 * (max a c ^ 6 * min a c ^ 5)
      = e ^ 7 * l ^ 14 * (e ^ 7 * max a c ^ 6 * min a c ^ 5) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ e ^ 7 * l ^ 14 * (a ^ 6 * c ^ 12) := mul_le_mul_right (min_max_power_bound a c e h_loc_7203 normalized_weight_parameter_eq) _
    _ = e ^ 7 * a ^ 2 * c ^ 2 * l ^ 14 * (a ^ 4 * c ^ 10) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem corner_log_square_bound : Val fun D u w δ _ => SquareCornerBounds D w u →
    exists_fixed_tripotent_of_idempotent w u (((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 / u 0) ≤ strict_valuation_product_bounds D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, hei_103, h_loc_5483⟩ := hN
  have det_eq_weight_two_minor : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have h_loc_17818 : w (u 0) = w (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right w hei_103]
  have h_mem_1088 : w (u 2) = w (u 3) := by
    have : u 2 = (u 2 + u 3) - u 3 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right w (by rw [det_eq_weight_two_minor, Valuation.map_neg]; exact h_loc_5483)]
  have hnA : w_arith.PolyValuations.n746359 w u = max (w (u 1)) (w (u 3)) := by
    unfold w_arith.PolyValuations.n746359
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [h_loc_17818, h_mem_1088]
    · exact max_le (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
  have aev_102 : w_arith.PolyValuations.scaled_from_cols_weight_le w u = min (w (u 1)) (w (u 3)) / w_arith.PolyValuations.n746359 w u := by
    unfold w_arith.PolyValuations.scaled_from_cols_weight_le
    rw [h_loc_17818, h_mem_1088, max_self, max_self]
  have hep : w_arith.LevelSeven_1.pp D w u 1 3 ≤ w_arith.LevelSeven_1.f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w u c.1 c.2)
      (Finset.mem_univ (1, 3))
  unfold w_arith.LevelSeven_1.pp at hep
  unfold exists_fixed_tripotent_of_idempotent w_arith.LevelSeven_1.strict_valuation_product_bounds
  refine le_max_of_le_left (le_max_of_le_right (pow_le_pow_left' ?_ 7))
  have h_le_3187 : w (u 1) * w (u 3) * w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 / max (w (u 1)) (w (u 3)) ^ 2 ≤
      w_arith.LevelSeven_1.f670928 D w u := by
    rw [← hnA]
    simpa only [map_mul, map_pow] using hep
  rw [aev_102, hnA]
  calc _ = (w (u 1) * w (u 1) * w (u 3) * w (u 3)) ^ 2 *
        ((w (u 0 + u 1) / w (u 3) * w (exists_integral_adjoint_separator D (u 1 / u 3))) ^ 2 / w (u 1)) ^ 7 / w (u 1) := by
        simp only [Fin.prod_univ_four, map_mul, map_div₀, map_pow, h_loc_17818, h_mem_1088]
    _ ≤ _ := normalized_min_max_bound _ _ _ _ ((map_ne_zero w).2 (hu.ne 1))
        ((map_ne_zero w).2 (hu.ne 3))
        hei_103.le h_loc_5483.le
    _ ≤ _ := by
        simp only [div_eq_mul_inv]
        have h2 := pow_le_pow_left' (by simpa only [div_eq_mul_inv] using h_le_3187) 2
        exact mul_le_mul_left (mul_le_mul_right h2 _) _

theorem max_coordinate_eq_max_pair {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hlo_156 : w (u 1) = w (u 0)) (h23 : w (u 2) = w (u 3)) :
    n746359 w u = max (w (u 0)) (w (u 3)) := by
  apply le_antisymm
  · unfold n746359
    refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [hlo_156, h23]
  · unfold n746359
    exact max_le (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))

theorem log_deriv_pair_sum_identity_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (h0 : u 0 ≠ 0)
    (h1 : u 1 ≠ 0) (h2 : u 2 ≠ 0) (h3 : u 3 ≠ 0) :
    -u 2 * exists_integral_adjoint_separator D (u 2 / u 3) = (u 0 + u 1) * exists_integral_adjoint_separator D (u 1 / u 3) + u 0 * exists_integral_adjoint_separator D (u 0 / u 1) := by
  have e : u 2 / u 3 = -1 - u 1 / u 3 - u 0 / u 1 * (u 1 / u 3) := by
    field_simp
    linear_combination hs
  have hD : D (u 2 / u 3) =
      -D (u 1 / u 3) - (u 0 / u 1 * D (u 1 / u 3) + u 1 / u 3 * D (u 0 / u 1)) := by
    rw [e, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]
    ring
  unfold exists_integral_adjoint_separator
  rw [hD]
  field_simp
  ring

theorem corner_last_log_square_bound : Val fun D u w δ _ => SquareCornerBounds D w u →
    exists_fixed_tripotent_of_idempotent w u (exists_integral_adjoint_separator D (u 2 / u 3) ^ 2 / u 0) ≤ strict_valuation_product_bounds D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, hb1, h_mem_2364⟩ := hN
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have eva_108 := hu.ne
  have hlo_156 : w (u 1) = w (u 0) := by
    have := Valuation.map_sub_eq_of_lt_right w hb1
    rw [add_sub_cancel_right] at this
    exact this.symm
  have h23 : w (u 2) = w (u 3) := by
    rw [show u 2 = -(u 0 + u 1) - u 3 by linear_combination hs]
    exact Valuation.map_sub_eq_of_lt_right w (by rwa [Valuation.map_neg])
  have h_loc_7145 : ∀ i, w (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (eva_108 i)
  have hA := max_coordinate_eq_max_pair w u hlo_156 h23
  have coordinate_height_bound_one : (f670928 D w u * o153732 D w u) ^ 7 ≤ strict_valuation_product_bounds D w δ u := by
    unfold strict_valuation_product_bounds
    exact le_max_of_le_left (le_max_left _ _)
  have hep : ∀ i j, pp D w u i j ≤ f670928 D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  unfold exists_fixed_tripotent_of_idempotent
  rw [Fin.prod_univ_four]
  rcases le_or_gt (w (u 3)) (w (u 0)) with hle | hlt
  · have hA' : n746359 w u = w (u 0) := by rw [hA, max_eq_left hle]
    have e : (u 0 * u 1 * u 2 * u 3) ^      2 * (exists_integral_adjoint_separator D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
        (u 2 * u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7 / u 0 ^ 2) ^ 2 * (u 1 / u 0) ^ 2 := by
      field_simp [eva_108 0]
    have hp : w (u 2 * u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 2 3 := by
      unfold pp
      rw [hA', Valuation.map_div, Valuation.map_pow]
    have h1 : w (u 1 / u 0) = 1 := by rw    [Valuation.map_div, hlo_156, div_self (h_loc_7145 0)]
    rw [e, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hp, h1, one_pow, mul_one]
    refine le_trans (pow_le_pow_left' ?_    7) coordinate_height_bound_one
    rw [sq]
    exact mul_le_mul' (hep 2 3) (le_max_right _ _)
  · have hA' : n746359 w u = w (u 3) := by rw [hA, max_eq_right hlt.le]
    by_cases ho : exists_integral_adjoint_separator D (u 2 / u 3) = 0
    · rw [ho]
      simp
    have local_valuation_transfer_of_variable_family := log_deriv_pair_sum_identity_1 D u hs          (eva_108 0) (eva_108 1) (eva_108 2) (eva_108 3)
    have noe_100 : w (u 2 * exists_integral_adjoint_separator D (u 2 / u 3)) ≤
        max (w ((u 0 + u 1) * exists_integral_adjoint_separator D (u 1 / u 3))) (w (u 0 * exists_integral_adjoint_separator D (u 0 / u 1))) := by
      rw [← Valuation.map_neg, ← neg_mul,   local_valuation_transfer_of_variable_family]
      exact Valuation.map_add w _ _
    have hpos : w (u 2 * exists_integral_adjoint_separator D (u 2 / u 3)) ≠ 0 :=
      (Valuation.ne_zero_iff w).2 (mul_ne_zero (eva_108 2) ho)
    have h_lt_1150 : 0 < w (u 2 * exists_integral_adjoint_separator D (u 2 / u 3)) := lt_of_le_of_ne zero_le (Ne.symm hpos)
    have h32 : w (u 3 / u 2) = 1 := by      rw [Valuation.map_div, h23, div_self (h_loc_7145 3)]
    have h_le_4175 : 0 < w (u 3) := lt_of_le_of_ne zero_le (Ne.symm (h_loc_7145 3))
    rcases le_max_iff.1 noe_100 with hc | hc
    · have hL : exists_integral_adjoint_separator D (u 1 / u 3) ≠ 0 := by
        rintro hL
        rw [hL, mul_zero, Valuation.map_zero] at hc
        exact hpos (le_antisymm hc zero_le)
      have hei_103 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
      have e : (u 0 * u 1 * u 2 * u 3)      ^ 2 * (exists_integral_adjoint_separator D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
          ((u 0 + u 1) / u 3) ^ 7 * (u      1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / u 3 ^ 2) ^ 2 /
            (u 0 / u 3) ^ 5 *
          (u 2 * exists_integral_adjoint_separator D (u 2 / u 3) / ((u 0 + u 1) * exists_integral_adjoint_separator D (u 1 / u 3))) ^ 14 *
          ((u 0 + u 1) / u 3) ^ 6 * ((u     0 + u 1) / u 0) * (u 3 / u 2) ^ 12 := by
        field_simp [eva_108 0, eva_108 1, eva_108 2, eva_108 3]
      have exists_bounded_analytic_order : w (u 2 * exists_integral_adjoint_separator D (u 2 / u 3) / ((u 0 + u 1) * exists_integral_adjoint_separator D (u 1 / u 3))) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_lt_of_le  h_lt_1150 hc)).2 hc
      have exists_diagonalizing_matrix : w ((u 0 + u 1) / u 3) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ h_le_4175).2 h_mem_2364.le
      have theta_valuation_criterion : w ((u 0 + u 1) / u 0) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_le_of_ne  zero_le (Ne.symm (h_loc_7145 0)))).2
          ((Valuation.map_add w _ _).trans  (by rw [hlo_156, max_self]))
      have hY : w (((u 0 + u 1) / u 3)      ^ 7 * (u 1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / u 3 ^ 2) ^ 2 /
            (u 0 / u 3) ^ 5) =
          (w (u 0 + u 1) / n746359 w u) ^ 7 * pp D w u 1 3 ^ 2 / (w (u 0) / w (u 3)) ^ 5 := by
        unfold pp
        rw [hA']
        simp only [Valuation.map_div, Valuation.map_mul, Valuation.map_pow]
      have aev_102 : scaled_from_cols_weight_le w u = w (u 0) / w (u 3) := by
        unfold scaled_from_cols_weight_le
        rw [hlo_156, h23, max_self, max_self, min_eq_left hlt.le, hA']
      have mem_base_of_mem_dvr_localizations : ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) ^ 7 ≤
          strict_valuation_product_bounds D w δ u := by
        unfold strict_valuation_product_bounds
        exact le_max_of_le_left (le_max_right _ _)
      refine le_trans (pow_le_pow_left'     ?_ 7) mem_base_of_mem_dvr_localizations
      rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
        Valuation.map_pow, Valuation.map_pow, Valuation.map_pow, h32, one_pow, mul_one, hY, aev_102]
      refine le_trans (mul_le_one' (mul_le_one' (mul_le_one' le_rfl (pow_le_one' exists_bounded_analytic_order 14))
        (pow_le_one' exists_diagonalizing_matrix 6)) theta_valuation_criterion) ?_
      simp only [div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' (hep 1 3) 2) _) _
    · have hO : exists_integral_adjoint_separator D (u 0 / u 1) ≠ 0 := by
        rintro hO
        rw [hO, mul_zero, Valuation.map_zero] at hc
        exact hpos (le_antisymm hc zero_le)
      have e : (u 0 * u 1 * u 2 * u 3)      ^ 2 * (exists_integral_adjoint_separator D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
          u 2 * u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7 / u 3 ^ 2 *
            (u 0 * u 1 * exists_integral_adjoint_separator D (u 0 / u 1) ^ 7 / u 3 ^ 2) *
          (u 2 * exists_integral_adjoint_separator D (u 2 / u 3) / (u 0 * exists_integral_adjoint_separator D (u 0 / u 1))) ^ 7 *
          (u 1 / u 3) * (u 3 / u 2) ^ 6     := by
        field_simp [eva_108 0, eva_108 1, eva_108 2, eva_108 3]
      have exists_bounded_analytic_order : w (u 2 * exists_integral_adjoint_separator D (u 2 / u 3) / (u 0 * exists_integral_adjoint_separator D (u 0 / u 1))) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_lt_of_le  h_lt_1150 hc)).2 hc
      have h_le_7922 : w (u 1 / u 3) ≤ 1 := by
        rw [Valuation.map_div, hlo_156]
        exact (div_le_one₀ h_le_4175).2 hlt.le
      have h_loc_6044 : w (u 2 * u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7 / u 3 ^ 2) = pp D w u 2 3 := by
        unfold pp
        rw [hA', Valuation.map_div, Valuation.map_pow]
      have h_lt_370 : w (u 0 * u 1 * exists_integral_adjoint_separator D (u 0 / u 1) ^ 7 / u 3 ^ 2) = pp D w u 0 1 := by
        unfold pp
        rw [hA', Valuation.map_div, Valuation.map_pow]
      refine le_trans (pow_le_pow_left'     ?_ 7) coordinate_height_bound_one
      rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
        Valuation.map_pow, Valuation.map_pow, h32, one_pow, mul_one, h_loc_6044, h_lt_370]
      refine le_trans (mul_le_one' (mul_le_one' le_rfl (pow_le_one' exists_bounded_analytic_order 7)) h_le_7922) ?_
      exact mul_le_mul' (hep 2 3) (le_max_left _ _)

end normalized_swap_difference_le

theorem corner_test_element_bound : NaturalScalarFamilyCondition → Val fun D u w δ q => SquareCornerBounds D w u →
    w (valuation_test_element D δ q u - valuation_test_element D δ q (u ∘ Equiv.swap 2 3)) ≤ w 2 * max
      (w (u 0 / u 3 * exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1)))
      (max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) ^ 2) := by
  intro hA K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  rw [normalized_swap_difference_le.valuation_test_element_sub_swap K F D u hu δ q]
  have hE := normalized_swap_difference_le.corner_gram_bound hA K F D u hu w δ q h2 hap hfr hN
  have hF := normalized_swap_difference_le.corner_scaled_gram_bound hA K F D u hu w δ q h2 hap hfr hN
  have hG := normalized_swap_difference_le.corner_cubic_error_bound K F D u hu w δ q h2 hap hfr hN
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) hG)
  · rw [Valuation.map_neg]
    exact hE.trans (mul_le_mul_right (le_max_right _ _) _)
  · exact hF.trans (mul_le_mul_right (le_max_right _ _) _)


theorem normalized_swap_difference_le : NaturalScalarFamilyCondition → valuation_extension_hypothesis → Val fun D u w δ q => SquareCornerBounds D w u →
    exists_fixed_tripotent_of_idempotent w u (valuation_test_element D δ q u / u 0 - valuation_test_element D δ q (u ∘ Equiv.swap 2 3) / u 0) ≤ w 2 ^ 49 * strict_valuation_product_bounds D w δ u := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have hΔ := corner_test_element_bound hA K F D u hu w δ q h2 hap hfr hN
  rw [← sub_div]
  have key : ∀ m : F, w (valuation_test_element D δ q u - valuation_test_element D δ q (u ∘ Equiv.swap 2 3)) ≤ w 2 * w m →
      exists_fixed_tripotent_of_idempotent w u (m / u 0) ≤ strict_valuation_product_bounds D w δ u →
      exists_fixed_tripotent_of_idempotent w u ((valuation_test_element D δ q u - valuation_test_element D δ q (u ∘ Equiv.swap 2 3)) / u 0) ≤ w 2 ^ 49 * strict_valuation_product_bounds D w δ u :=
    fun m h1 h3 => (scaled_difference_bound w u _ m h1).trans (mul_le_mul_right h3 _)
  rcases le_total (max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) ^ 2)
      (w (u 0 / u 3 * exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1))) with hx | hx
  · rw [max_eq_left hx] at hΔ
    exact key _ hΔ (normalized_swap_difference_le.corner_ratio_product_bound K F D u hu w δ q h2 hap hfr hN)
  · rw [max_eq_right hx] at hΔ
    rcases max_choice (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (max (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) with hj | hj
    · rw [hj, ← map_pow] at hΔ
      exact key _ hΔ (normalized_swap_difference_le.corner_sum_ratio_square_bound K F D u hu w δ q h2 hap hfr hN)
    · rw [hj] at hΔ
      rcases max_choice (w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))
        with hc | hc
      · rw [hc, ← map_pow] at hΔ
        exact key _ hΔ (normalized_swap_difference_le.corner_log_square_bound K F D u hu w δ q h2 hap hfr hN)
      · rw [hc, ← map_pow] at hΔ
        exact key _ hΔ (normalized_swap_difference_le.corner_last_log_square_bound K F D u hu w δ q h2 hap hfr hN)

theorem delta_map_zero {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : WeightedFiberEstimate 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
  exact (map_eq_zero w).1 (le_antisymm h zero_le)

theorem valuation_delta_units_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : WeightedFiberEstimate 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at h
    rwa [sub_self, zero_sub, Valuation.map_neg] at h
  refine ⟨h1, ?_⟩
  have h := hap.add 1 (-1)
  rw [add_neg_cancel, Valuation.map_neg, map_one, max_self, mul_one] at h
  rw [show δ (-1) = -(δ 0 - δ 1 - δ (-1)) - δ 1 by rw [delta_map_zero hap]; ring]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) h1

theorem two_ne_zero_of_char_zero_2 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (show (2 : K) ≠ 0 from two_ne_zero)
  rwa [map_ofNat, map_zero] at h

theorem log_deriv_neg_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  unfold w_arith.LevelSeven_1.exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem log_deriv_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) : exists_integral_adjoint_separator D 1 = 0 := by
  unfold w_arith.LevelSeven_1.exists_integral_adjoint_separator
  rw [Derivation.map_one_eq_zero, zero_div]

theorem log_deriv_one_div_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : exists_integral_adjoint_separator D (1 / g) = -exists_integral_adjoint_separator D g := by
  have h := D.leibniz g (1 / g)
  rw [mul_one_div_cancel hg, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  unfold w_arith.LevelSeven_1.exists_integral_adjoint_separator
  rw [div_div_eq_mul_div, div_one]
  linear_combination (-1 : F) * h

theorem automorphy_factor_swap_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : sec_103 D δ h g = -sec_103 D δ g h := by
  unfold w_arith.LevelSeven_1.sec_103 w_arith.PolyValuations.symbol
  ring

theorem automorphy_diagonal {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : sec_103 D δ g g = 0 := by
  unfold w_arith.LevelSeven_1.sec_103 w_arith.PolyValuations.symbol
  simp

theorem gram_form_symmetric_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : gram_form_eq_quadratic_of_sum D δ q g h = gram_form_eq_quadratic_of_sum D δ q h g := by
  unfold w_arith.LevelSeven_1.gram_form_eq_quadratic_of_sum
  rw [automorphy_factor_swap_2 D δ g h]
  ring

theorem mul_div_div_le {x y c d : Γ} (hc : c ≠ 0) (hd : d ≠ 0) (hx : x ≤ d * c) :
    x * y / c / d ≤ y := by
  rw [div_le_iff₀ (zero_lt_iff.2 hd), div_le_iff₀ (zero_lt_iff.2 hc)]
  calc x * y ≤ d * c * y := mul_le_mul_left hx y
    _ = y * d * c := by rw [mul_comm, ← mul_assoc]

theorem factor_unit_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h_loc_7101 : (2 : F) ≠ 0) (c h : F)
    (hc : D c = 0) (hwc : w c = 1) (hδ : w (δ c) ≤ w 2) :
    w (sec_103 D δ c h) ≤ w (exists_integral_adjoint_separator D h) := by
  have e : sec_103 D δ c h = δ c * exists_integral_adjoint_separator D h / c / 2 := by
    unfold w_arith.LevelSeven_1.sec_103 w_arith.PolyValuations.symbol w_arith.LevelSeven_1.exists_integral_adjoint_separator
    simp only [hc, mul_zero, sub_zero]
    ring
  rw [e, map_div₀, map_div₀, map_mul, hwc]
  exact mul_div_div_le one_ne_zero ((Valuation.ne_zero_iff w).2 h_loc_7101) (by rwa [mul_one])

theorem automorphy_factor_mul_bound_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (h_loc_7101 : (2 : F) ≠ 0) (g g' h : F) (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h) ≤ w (exists_integral_adjoint_separator D h) := by
  have e : sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) * exists_integral_adjoint_separator D h / (g * g') / 2 := by
    unfold w_arith.LevelSeven_1.sec_103 w_arith.PolyValuations.symbol w_arith.LevelSeven_1.exists_integral_adjoint_separator
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e, map_div₀, map_div₀, map_mul]
  exact mul_div_div_le ((Valuation.ne_zero_iff w).2 (mul_ne_zero hg hg'))
    ((Valuation.ne_zero_iff w).2 h_loc_7101) (by rw [map_mul]; exact hap.mul g g')

theorem valuation_le_of_sub_sub_le {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} {T : Γ}
    (h : w (x - y - z) ≤ T) (hy : w y ≤ T) (hz : w z ≤ T) : w x ≤ T := by
  rw [show x = x - y - z + y + z by ring]
  exact Valuation.map_add_le w (Valuation.map_add_le w h hy) hz

theorem valuation_le_of_sub_sub_le_2 {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} {T : Γ}
    (h : w (x - y - z) ≤ T) (hx : w x ≤ T) (hy : w y ≤ T) : w z ≤ T := by
  rw [show z = x - y - (x - y - z) by ring]
  exact Valuation.map_sub_le w (Valuation.map_sub_le w hx hy) h

theorem valuation_gram_le_size_sq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : QuadraticValuationEstimates w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) : w (gram_form_eq_quadratic_of_sum D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hj : w (sec_103 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hg' : w (exists_integral_adjoint_separator D g) ≤ size D w δ g h := le_trans (le_max_left _ _) (le_max_right _ _)
  have hh' : w (exists_integral_adjoint_separator D h) ≤ size D w δ g h := le_trans (le_max_right _ _) (le_max_right _ _)
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow,
      div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hx))), one_mul]
    exact hfr.bound x
  unfold w_arith.LevelSeven_1.gram_form_eq_quadratic_of_sum
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' hj 2
  · rw [map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_left' (hq g hg)) (pow_le_pow_left' hh' 2)
  · rw [map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_left' (hq h hh)) (pow_le_pow_left' hg' 2)
  · rw [map_mul, sq]
    exact mul_le_mul' hg' hh'

theorem differential_size_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {g h : F} {T : Γ}
    (hj : w (sec_103 D δ g h) ≤ T) (hg : w (exists_integral_adjoint_separator D g) ≤ T) (hh : w (exists_integral_adjoint_separator D h) ≤ T) :
    size D w δ g h ≤ T :=
  max_le hj (max_le hg hh)

theorem dyadic_quadratic_estimate_1 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q) (hL : EquivariantRadialContraction)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    w (gram_form_eq_quadratic_of_sum D δ q (-a / b) (-1 / b) - gram_form_eq_quadratic_of_sum D δ q (-a) (-b)) ≤
      w 2 * max (w (sec_103 D δ a b)) (max (w (exists_integral_adjoint_separator D a)) (w (exists_integral_adjoint_separator D b))) ^ 2 := by
  have hL' := hL K F D u hu w δ q h2 hap hfr
  have h_loc_7101 : (2 : F) ≠ 0 := two_ne_zero_of_char_zero_2 (K := K)
  have h_loc_547 : w (sec_103 D δ a b) ≤ max (w (sec_103 D δ a b)) (max (w (exists_integral_adjoint_separator D a)) (w (exists_integral_adjoint_separator D b))) :=
    le_max_left _ _
  have h_le_4924 : w (exists_integral_adjoint_separator D a) ≤ max (w (sec_103 D δ a b)) (max (w (exists_integral_adjoint_separator D a)) (w (exists_integral_adjoint_separator D b))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hle_123 : w (exists_integral_adjoint_separator D b) ≤ max (w (sec_103 D δ a b)) (max (w (exists_integral_adjoint_separator D a)) (w (exists_integral_adjoint_separator D b))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  generalize max (w (sec_103 D δ a b)) (max (w (exists_integral_adjoint_separator D a)) (w (exists_integral_adjoint_separator D b))) = T at h_loc_547 h_le_4924 hle_123 ⊢
  have h1 : (1 : F) ≠ 0 := one_ne_zero
  have hm : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hA : -a ≠ 0 := neg_ne_zero.2 ha
  have hB : -b ≠ 0 := neg_ne_zero.2 hb
  have int_109 : -1 / b ≠ 0 := div_ne_zero hm hb
  have h_loc_6305 : -(-1 / b) ≠ 0 := neg_ne_zero.2 int_109
  have hz : ∀ x : F, exists_integral_adjoint_separator D x = 0 → w (exists_integral_adjoint_separator D x) ≤ T := fun x hx => by
    rw [hx, map_zero]
    exact zero_le
  have h_loc_16640 : w (exists_integral_adjoint_separator D (-a)) ≤ T := by rw [log_deriv_neg_1]; exact h_le_4924
  have h_loc_11509 : w (exists_integral_adjoint_separator D (-b)) ≤ T := by rw [log_deriv_neg_1]; exact hle_123
  have h_le_585 : w (exists_integral_adjoint_separator D (-1 / b)) ≤ T := by
    rw [neg_div, log_deriv_neg_1, log_deriv_one_div_1 D b hb, Valuation.map_neg]
    exact hle_123
  have h_loc_18455 : w (exists_integral_adjoint_separator D (-(-1 / b))) ≤ T := by rw [log_deriv_neg_1]; exact h_le_585
  have def_101 : exists_integral_adjoint_separator D 1 = 0 := log_deriv_one D
  have characteristic_locus_compatibility : exists_integral_adjoint_separator D (-1) = 0 := by rw [log_deriv_neg_1]; exact def_101
  obtain ⟨d1, identity_auxiliary_minor⟩ := valuation_delta_units_le hap
  have determinant_valuation_le : ∀ x, w (sec_103 D δ 1 x) ≤ w (exists_integral_adjoint_separator D x) := fun x =>
    factor_unit_bound D w δ h_loc_7101 1 x (Derivation.map_one_eq_zero D) (map_one w) d1
  have h_le_8464 : ∀ x, w (sec_103 D δ (-1) x) ≤ w (exists_integral_adjoint_separator D x) := fun x =>
    factor_unit_bound D w δ h_loc_7101 (-1) x (by rw [map_neg, Derivation.map_one_eq_zero, neg_zero])
      (by rw [Valuation.map_neg, map_one]) identity_auxiliary_minor
  have h_le_6391 : w (sec_103 D δ (-b) a) ≤ T := by
    have e := automorphy_factor_mul_bound_1 D w δ hap h_loc_7101 (-1) b a hm hb ha
    rw [neg_one_mul] at e
    refine valuation_le_of_sub_sub_le w (le_trans e h_le_4924) (le_trans (h_le_8464 a) h_le_4924) ?_
    rw [automorphy_factor_swap_2, Valuation.map_neg]
    exact h_loc_547
  have h_le_7432 : w (sec_103 D δ (-a) (-b)) ≤ T := by
    have e := automorphy_factor_mul_bound_1 D w δ hap h_loc_7101 (-1) a (-b) hm ha hB
    rw [neg_one_mul] at e
    refine valuation_le_of_sub_sub_le w (le_trans e h_loc_11509) (le_trans (h_le_8464 (-b)) h_loc_11509) ?_
    rw [automorphy_factor_swap_2, Valuation.map_neg]
    exact h_le_6391
  have h_le_7028 : w (sec_103 D δ (-b) (-a)) ≤ T := by
    rw [automorphy_factor_swap_2, Valuation.map_neg]
    exact h_le_7432
  have h_le_7445 : w (sec_103 D δ (-1 / b) (-a)) ≤ T := by
    have e := automorphy_factor_mul_bound_1 D w δ hap h_loc_7101 (-b) (-1 / b) (-a) hB int_109 hA
    rw [show -b * (-1 / b) = 1 by field_simp] at e
    exact valuation_le_of_sub_sub_le_2 w (le_trans e h_loc_16640) (le_trans (determinant_valuation_le (-a)) h_loc_16640) h_le_7028
  have h_le_3991 : w (sec_103 D δ (-a) (-1 / b)) ≤ T := by
    rw [automorphy_factor_swap_2, Valuation.map_neg]
    exact h_le_7445
  have h_le_1266 : w (sec_103 D δ (-1 / b) (-1 / b)) ≤ T := by
    rw [automorphy_diagonal, map_zero]
    exact zero_le
  have h_le_3838 : w (sec_103 D δ (-(-1 / b)) (-1 / b)) ≤ T := by
    have e := automorphy_factor_mul_bound_1 D w δ hap h_loc_7101 (-1) (-1 / b) (-1 / b) hm int_109 int_109
    rw [neg_one_mul] at e
    exact valuation_le_of_sub_sub_le w (le_trans e h_le_585) (le_trans (h_le_8464 _) h_le_585) h_le_1266
  have s1 := differential_size_bound D w δ h_le_3991 h_loc_16640 h_le_585
  have s2 := differential_size_bound D w δ h_le_3838 h_loc_18455 h_le_585
  have mul_vec_eq_zero_of_det_ne_zero := differential_size_bound D w δ (le_trans (h_le_8464 _) h_le_585) (hz _ characteristic_locus_compatibility) h_le_585
  have determinant_product_equations_of_pos := differential_size_bound D w δ h_le_1266 h_le_585 h_le_585
  have det_102 := differential_size_bound D w δ h_le_7028 h_loc_11509 h_loc_16640
  have dominates_ackermann_of_graded_generators := differential_size_bound D w δ h_le_7445 h_le_585 h_loc_16640
  have inv_seven_mem_valuation_subring := differential_size_bound D w δ (le_trans (determinant_valuation_le _) h_loc_16640) (hz _ def_101) h_loc_16640
  have h_loc_5823 := differential_size_bound D w δ h_le_7432 h_loc_16640 h_loc_11509
  have hR : ∀ {x y : Γ}, x ≤ T → y ≤ T → w 2 * max x y ^ 2 ≤ w 2 * T ^ 2 := fun hx hy =>
    mul_le_mul_right (pow_le_pow_left' (max_le hx hy) 2) _
  have hO : w 2 * w (exists_integral_adjoint_separator D (-1 / b)) ^ 2 ≤ w 2 * T ^ 2 :=
    mul_le_mul_right (pow_le_pow_left' h_le_585 2) _
  have e1 := (hL' (-a) (-1 / b) (-(-1 / b)) hA int_109 h_loc_6305).1
  rw [show -a * -(-1 / b) = -a / b by ring] at e1
  have e2 := (hL' (-1) (-1 / b) (-1 / b) hm int_109 int_109).1
  rw [show (-1 : F) * (-1 / b) = -(-1 / b) by ring] at e2
  have h_loc_4531 := (hL' 1 (-1 / b) 1 h1 int_109 h1).2
  have integral_polynomial_hypothesis_of_aux_conditions := (hL' (-b) (-a) (-1 / b) hB hA int_109).1
  rw [show -b * (-1 / b) = 1 by field_simp] at integral_polynomial_hypothesis_of_aux_conditions
  have eval_zero_combination_eq_sq := (hL' 1 (-a) 1 h1 hA h1).1
  rw [mul_one] at eval_zero_combination_eq_sq
  have key : gram_form_eq_quadratic_of_sum D δ q (-a / b) (-1 / b) - gram_form_eq_quadratic_of_sum D δ q (-a) (-b) =
      (gram_form_eq_quadratic_of_sum D δ q (-a / b) (-1 / b) - gram_form_eq_quadratic_of_sum D δ q (-a) (-1 / b) -
        gram_form_eq_quadratic_of_sum D δ q (-(-1 / b)) (-1 / b)) +
      (gram_form_eq_quadratic_of_sum D δ q (-(-1 / b)) (-1 / b) - gram_form_eq_quadratic_of_sum D δ q (-1) (-1 / b) -
        gram_form_eq_quadratic_of_sum D δ q (-1 / b) (-1 / b)) +
      (gram_form_eq_quadratic_of_sum D δ q (-1) (-1 / b) - exists_integral_adjoint_separator D (-1 / b) ^ 2) +
      (gram_form_eq_quadratic_of_sum D δ q (-1 / b) (-1 / b) - exists_integral_adjoint_separator D (-1 / b) ^ 2) + 2 * exists_integral_adjoint_separator D (-1 / b) ^ 2 -
      (gram_form_eq_quadratic_of_sum D δ q 1 (-a) - gram_form_eq_quadratic_of_sum D δ q (-b) (-a) - gram_form_eq_quadratic_of_sum D δ q (-1 / b) (-a)) -
      (gram_form_eq_quadratic_of_sum D δ q 1 (-a) - gram_form_eq_quadratic_of_sum D δ q 1 (-a) - gram_form_eq_quadratic_of_sum D δ q 1 (-a)) -
      2 * gram_form_eq_quadratic_of_sum D δ q (-a) (-b) := by
    rw [gram_form_symmetric_3 D δ q (-b) (-a), gram_form_symmetric_3 D δ q (-1 / b) (-a)]
    ring
  rw [key]
  refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact le_trans e1 (hR s1 s2)
  · exact le_trans e2 (hR mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos)
  · exact le_trans h_loc_4531.1 hO
  · exact le_trans h_loc_4531.2.1 hO
  · rw [map_mul, map_pow]
    exact hO
  · exact le_trans integral_polynomial_hypothesis_of_aux_conditions (hR det_102 dominates_ackermann_of_graded_generators)
  · exact le_trans eval_zero_combination_eq_sq (hR inv_seven_mem_valuation_subring inv_seven_mem_valuation_subring)
  · rw [map_mul]
    exact mul_le_mul_right (le_trans (valuation_gram_le_size_sq D w δ q hfr _ _ hA hB)
      (pow_le_pow_left' h_loc_5823 2)) _

theorem perm_fix_zero_cases : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ = 1 ∨ σ = swap 1 2 ∨
    σ = swap 2 3 ∨ σ = swap 1 3 ∨ σ = swap 1 2 * swap 2 3 ∨ σ = swap 2 3 * swap 1 2 := by
  decide

theorem generic_fiber_valuation_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q) (hL : EquivariantRadialContraction)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) :
    w (transfer_derivation_bounds D δ q u - transfer_derivation_bounds D δ q (u ∘ σ)) ≤ w 2 * max (w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) ^ 2 := by
  have n1 := hu.ne 1
  have power_growth_estimate_of_le_pow := hu.ne 2
  have polynomial_bound_by_sixth_power := hu.ne 3
  have ha : u 1 / u 3 ≠ 0 := div_ne_zero n1 polynomial_bound_by_sixth_power
  have hb : u 2 / u 3 ≠ 0 := div_ne_zero power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power
  have extend_with_witnesses := dyadic_quadratic_estimate_1 D u hu w δ q h2 hap hfr hL _ _ ha hb
  have G2 := dyadic_quadratic_estimate_1 D u hu w δ q h2 hap hfr hL _ _ hb ha
  rw [automorphy_factor_swap_2, Valuation.map_neg, max_comm (w (exists_integral_adjoint_separator D (u 2 / u 3))),
    gram_form_symmetric_3 D δ q (-(u 2 / u 3))] at G2
  have h0 : transfer_derivation_bounds D δ q u = gram_form_eq_quadratic_of_sum D δ q (-(u 1 / u 3)) (-(u 2 / u 3)) := by
    show gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (-u 2 / u 3) = _
    rw [neg_div, neg_div]
  have hc : transfer_derivation_bounds D δ q (u ∘ σ) = gram_form_eq_quadratic_of_sum D δ q (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) := rfl
  have A1 : gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 2) (-u 3 / u 2) =
      gram_form_eq_quadratic_of_sum D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-1 / (u 2 / u 3)) := by
    congr 1 <;> field_simp
  have A2 : gram_form_eq_quadratic_of_sum D δ q (-u 2 / u 1) (-u 3 / u 1) =
      gram_form_eq_quadratic_of_sum D δ q (-(u 2 / u 3) / (u 1 / u 3)) (-1 / (u 1 / u 3)) := by
    congr 1 <;> field_simp
  rw [hc, h0]
  rcases perm_fix_zero_cases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (1 : Equiv.Perm (Fin 4)) 1 = 1 from rfl, show (1 : Equiv.Perm (Fin 4)) 2 = 2 from rfl,
      show (1 : Equiv.Perm (Fin 4)) 3 = 3 from rfl, ← neg_div, ← neg_div, sub_self, map_zero]
    exact zero_le
  · rw [show (swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
      show (swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
      show (swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 by decide, gram_form_symmetric_3 D δ q (-u 2 / u 3),
      ← neg_div, ← neg_div, sub_self, map_zero]
    exact zero_le
  · rw [show (swap 2 3 : Equiv.Perm (Fin 4)) 1 = 1 by decide,
      show (swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
      show (swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide, A1, ← neg_sub, Valuation.map_neg]
    exact extend_with_witnesses
  · rw [show (swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
      show (swap 1 3 : Equiv.Perm (Fin 4)) 2 = 2 by decide,
      show (swap 1 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide, gram_form_symmetric_3 D δ q (-u 3 / u 1),
      A2, ← neg_sub, Valuation.map_neg]
    exact G2
  · rw [show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
      show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
      show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide,
      A2, ← neg_sub, Valuation.map_neg]
    exact G2
  · rw [show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
      show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
      show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 3 = 2 by decide,
      gram_form_symmetric_3 D δ q (-u 3 / u 2), A1, ← neg_sub, Valuation.map_neg]
    exact extend_with_witnesses

theorem exists_swap_matching_perm : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → ∃ j : Fin 3,
    τ 1 = swap 1 j.succ 1 ∧ ((τ 2 = swap 1 j.succ 2 ∧ τ 3 = swap 1 j.succ 3) ∨
      (τ 2 = swap 1 j.succ 3 ∧ τ 3 = swap 1 j.succ 2)) := by
  decide

theorem pair_weight_comm_of_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold w_arith.LevelSeven_1.pp
  rw [show u j / u i = 1 / (u i / u j) by rw [one_div_div],
    log_deriv_one_div_1 D _ (div_ne_zero (hu i) (hu j)), Odd.neg_pow (show Odd 7 from ⟨3, rfl⟩),
    mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem exists_reindex_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0) : ∃ j, o153732 D w (u ∘ τ) = o153732 D w (mul_eq_map_inv_of_inv_eq j u) := by
  obtain ⟨j, h1, h23⟩ := exists_swap_matching_perm τ hτ
  refine ⟨j, ?_⟩
  have h0 : (swap 1 j.succ : Equiv.Perm (Fin 4)) 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm
  show o153732 D w (u ∘ τ) = o153732 D w (u ∘ (swap 1 j.succ : Equiv.Perm (Fin 4)))
  unfold w_arith.LevelSeven_1.o153732
  rw [pp_comp_perm, pp_comp_perm, pp_comp_perm, pp_comp_perm, hτ, h0, h1]
  rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2, h3]
  · rw [h2, h3, pair_weight_comm_of_ne_zero D w u hu (swap 1 j.succ 3)]

theorem not_square_corner_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hz : ¬ exists_transformed_value_lt_threshold D w u) (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) : ¬ SquareCornerBounds D w (u ∘ σ) := by
  intro hN
  obtain ⟨i, hi⟩ := finite_valuation_of_square_corner_bounds D w (u ∘ σ) hN
  apply hz
  have hτ : (σ * swap 1 i.succ) 0 = 0 := by
    rw [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hσ]
  obtain ⟨j, hj⟩ := exists_reindex_pair_bound D w u hu _ hτ
  refine ⟨j, ?_⟩
  rw [← hj, ← valuation_invariant_comp_perm D w u σ]
  exact hi

theorem seventh_mul_four_le {x y z v t M N : Γ} (hp : x * y * t ^ 7 ≤ M * N ^ 2) (hz : z ≤ N)
    (wed_100 : v ≤ N) : t ^ 7 * (x * y * (z * v)) ≤ M * N ^ 4 := by
  calc t ^ 7 * (x * y * (z * v)) = x * y * t ^ 7 * (z * v) := by ac_rfl
    _ ≤ M * N ^ 2 * (N * N) := mul_le_mul' hp (mul_le_mul' hz wed_100)
    _ = M * N ^ 4 := by rw [mul_assoc, ← sq, ← pow_add]

theorem ratio_log_deriv_max_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hN : n746359 w u ≠ 0) :
    max (w (sec_103 D δ (u 1 / u 3) (u 2 / u 3))) (max (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3))))
      ^ 7 * w (∏ i, u i) ≤ max (f670928 D w u)
        (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) * n746359 w u ^ 4 := by
  have lie_103 : 0 < n746359 w u := zero_lt_iff.2 hN
  generalize hM : max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) = M
  have hjk : jacobian_matrix_identity D w δ u ≤ M := by
    rw [← hM]
    refine le_trans ?_ (le_max_right _ _)
    simpa using Finset.le_sup (f := fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
  have hpp : ∀ i j, pp D w u i j ≤ M := fun i j => by
    rw [← hM]
    exact le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))) (le_max_left _ _)
  have hP : w (∏ i, u i) = w (u 0) * w (u 1) * w (u 2) * w (u 3) := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul]
  have integral_matrix_hypotheses_transfer : w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * n746359 w u ^ 4 := by
    unfold w_arith.LevelSeven_1.jacobian_matrix_identity at hjk
    rw [div_le_iff₀ (pow_pos lie_103 4), map_mul, map_pow, mul_comm] at hjk
    exact hjk
  have h_le_6086 : w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * n746359 w u ^ 4 := by
    have h := hpp 1 3
    unfold w_arith.LevelSeven_1.pp at h
    rw [div_le_iff₀ (pow_pos lie_103 2), map_mul, map_mul, map_pow] at h
    rw [hP, show w (u 0) * w (u 1) * w (u 2) * w (u 3) =
      w (u 1) * w (u 3) * (w (u 0) * w (u 2)) by ac_rfl]
    exact seventh_mul_four_le h (valuation_le_coordinate_bound w u 0) (valuation_le_coordinate_bound w u 2)
  have h_le_4899 : w (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * n746359 w u ^ 4 := by
    have h := hpp 2 3
    unfold w_arith.LevelSeven_1.pp at h
    rw [div_le_iff₀ (pow_pos lie_103 2), map_mul, map_mul, map_pow] at h
    rw [hP, show w (u 0) * w (u 1) * w (u 2) * w (u 3) =
      w (u 2) * w (u 3) * (w (u 0) * w (u 1)) by ac_rfl]
    exact seventh_mul_four_le h (valuation_le_coordinate_bound w u 0) (valuation_le_coordinate_bound w u 1)
  rcases max_choice (w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)))
    (max (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) with h | h <;> rw [h]
  · exact integral_matrix_hypotheses_transfer
  · rcases max_choice (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) with h' | h' <;> rw [h']
    · exact h_le_6086
    · exact h_le_4899

theorem normalized_power_product_bound {P N d T M t : Γ} (hN : N ≠ 0) (hd : d ≤ t * T ^ 2)
    (hk : T ^ 7 * P ≤ M * N ^ 4) : (P ^ 2 * (d / N) ^ 7 / N) ^ 7 ≤ t ^ 49 * M ^ 14 := by
  have lie_103 : 0 < N := zero_lt_iff.2 hN
  calc (P ^ 2 * (d / N) ^ 7 / N) ^ 7 ≤ (t ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' ?_ 7
    _ = t ^ 49 * M ^ 14 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [div_le_iff₀ lie_103, div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos lie_103 7)]
  calc P ^ 2 * d ^ 7 ≤ P ^ 2 * (t * T ^ 2) ^ 7 := mul_le_mul_right (pow_le_pow_left' hd 7) _
    _ = t ^ 7 * (T ^ 7 * P) ^ 2 := by
      have e : (T ^ 2) ^ 7 = (T ^ 7) ^ 2 := by rw [← pow_mul, ← pow_mul]
      rw [mul_pow, e, mul_pow, mul_left_comm, mul_comm (P ^ 2)]
    _ ≤ t ^ 7 * (M * N ^ 4) ^ 2 := mul_le_mul_right (pow_le_pow_left' hk 2) _
    _ = t ^ 7 * M ^ 2 * N * N ^ 7 := by
      have e : (N ^ 4) ^ 2 = N * N ^ 7 := by rw [← pow_mul, ← pow_succ']
      rw [mul_pow, e, ← mul_assoc, ← mul_assoc]

theorem constraint_difference_bound : NaturalScalarFamilyCondition → valuation_extension_hypothesis → Val fun D u w δ q => ¬ exists_transformed_value_lt_threshold D w u → w (u 0) = n746359 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → valuation_constraint D w δ q u E → valuation_constraint D w δ q (u ∘ σ) E' →
      exists_fixed_tripotent_of_idempotent w u (E - E') ≤ w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE hle_121
  have h_loc_1940 : E = transfer_derivation_bounds D δ q u / u 0 := by
    rcases hE with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨hlt, -⟩⟩
    · exact absurd (finite_valuation_of_square_corner_bounds D w u hN) hz
    · exact h
    · exact absurd h0 (ne_of_lt hlt)
  have e0 : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have h_ne_zero_1026 : E' = transfer_derivation_bounds D δ q (u ∘ σ) / u 0 := by
    rcases hle_121 with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨hlt, -⟩⟩
    · exact absurd hN (not_square_corner_comp_perm D w u hu.ne hz σ hσ)
    · rw [h, e0]
    · rw [e0, quadruple_norm_perm, h0] at hlt
      exact absurd hlt (lt_irrefl _)
  subst h_loc_1940 h_ne_zero_1026
  rw [← sub_div]
  have hN : n746359 w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 (hu.ne 0)
  have hd := generic_fiber_valuation_estimate D u hu w δ q h2 hap hfr hA.2.1 σ hσ
  have hk := ratio_log_deriv_max_bound D w δ u hN
  unfold w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent
  rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, h0]
  exact normalized_power_product_bound hN hd hk

theorem exists_swap_of_fix_zero : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → ∃ i : Fin 3,
    σ 1 = Equiv.swap (1 : Fin 4) i.succ 1 ∧
    ((σ 2 = Equiv.swap (1 : Fin 4) i.succ 2 ∧ σ 3 = Equiv.swap (1 : Fin 4) i.succ 3) ∨
      (σ 2 = Equiv.swap (1 : Fin 4) i.succ 3 ∧ σ 3 = Equiv.swap (1 : Fin 4) i.succ 2)) := by
  decide

theorem perm_cases_of_avoid_one : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 2 ≠ 1 → σ 3 ≠ 1 →
    σ = 1 ∨ σ = Equiv.swap 2 3 := by
  decide

theorem log_deriv_inv_eq_neg_log_deriv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : exists_integral_adjoint_separator D g⁻¹ = - exists_integral_adjoint_separator D g := by
  unfold w_arith.LevelSeven_1.exists_integral_adjoint_separator
  by_cases hg : g = 0
  · simp [hg]
  · rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem level_pair_weight_comm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    w_arith.LevelSeven_1.pp D w u i j = w_arith.LevelSeven_1.pp D w u j i := by
  unfold w_arith.LevelSeven_1.pp
  have h : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  rw [h, log_deriv_inv_eq_neg_log_deriv, mul_comm (u j) (u i)]
  congr 1
  rw [show (-exists_integral_adjoint_separator D (u i / u j)) ^ 7 = -(exists_integral_adjoint_separator D (u i / u j) ^ 7) by ring, mul_neg, Valuation.map_neg]

theorem permuted_pair_max {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    w_arith.LevelSeven_1.o153732 D w (u ∘ σ) =
      max (w_arith.LevelSeven_1.pp D w u (σ 0) (σ 1)) (w_arith.LevelSeven_1.pp D w u (σ 2) (σ 3)) := by
  unfold w_arith.LevelSeven_1.o153732
  rw [pp_comp_perm, pp_comp_perm]

theorem not_square_corner_of_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ exists_transformed_value_lt_threshold D w u)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) : ¬ SquareCornerBounds D w (u ∘ σ) := by
  intro hN
  obtain ⟨i, h1, h23⟩ := exists_swap_of_fix_zero σ hσ
  apply hz
  refine ⟨i, ?_⟩
  have hl := hN.1
  rw [valuation_invariant_comp_perm, permuted_pair_max] at hl
  have e : w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq i u) = w_arith.LevelSeven_1.o153732 D w (u ∘ σ) := by
    unfold mul_eq_map_inv_of_inv_eq
    rw [permuted_pair_max, permuted_pair_max]
    have s0 : Equiv.swap (1 : Fin 4) i.succ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm
    rw [s0, hσ, h1]
    rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3]
    · rw [h2, h3, level_pair_weight_comm D w u (Equiv.swap (1 : Fin 4) i.succ 3)]
  rw [e, permuted_pair_max]
  exact hl

theorem perm_fix_zero_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hz : ¬ exists_transformed_value_lt_threshold D w u) (h0 : w (u 0) < n746359 w u) (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0)
    (E : F) (hE : valuation_constraint D w δ q (u ∘ σ) E) :
    w (u (σ 2)) = n746359 w u ∧ w (u (σ 3)) = n746359 w u ∧
      E = (u ∘ σ) 0 * transfer_derivation_bounds D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
        exists_integral_adjoint_separator D ((u ∘ σ) 1 / (u ∘ σ) 3) * recursive_weight_bound D (u ∘ σ) / (u ∘ σ) 2 := by
  rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h2, h3, rfl⟩⟩
  · exact absurd hN (not_square_corner_of_perm D w u hz σ hσ)
  · rw [quadruple_norm_perm] at h
    simp only [Function.comp_apply, hσ] at h
    exact absurd h (ne_of_lt h0)
  · rw [quadruple_norm_perm] at h2 h3
    exact ⟨h2, h3, rfl⟩

theorem second_last_max_of_constraint {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hz : ¬ exists_transformed_value_lt_threshold D w u) (h0 : w (u 0) < n746359 w u) (E : F) (hE : valuation_constraint D w δ q u E) :
    w (u 2) = n746359 w u ∧ w (u 3) = n746359 w u ∧
      E = u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2 :=
  perm_fix_zero_estimate D w δ q u hz h0 1 rfl E hE

theorem constraint_comparison_of_difference
    (ha : NaturalScalarFamilyCondition → valuation_extension_hypothesis → Val fun D u w δ q => ¬ exists_transformed_value_lt_threshold D w u → w (u 0) < n746359 w u →
      w (u 2) = n746359 w u → w (u 3) = n746359 w u →
      exists_fixed_tripotent_of_idempotent w u ((u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2) -
        ((u ∘ Equiv.swap 2 3) 0 * transfer_derivation_bounds D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
          (u ∘ Equiv.swap 2 3) 2 ^ 2 + exists_integral_adjoint_separator D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
            recursive_weight_bound D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤
        w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) ^ 14)
    (hb : NaturalScalarFamilyCondition → valuation_extension_hypothesis → Val fun D u w δ q => ¬ exists_transformed_value_lt_threshold D w u → w (u 0) < n746359 w u →
      w (u 1) = n746359 w u → w (u 2) = n746359 w u → w (u 3) = n746359 w u →
      ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
      exists_fixed_tripotent_of_idempotent w u ((u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2) -
        ((u ∘ σ) 0 * transfer_derivation_bounds D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
          exists_integral_adjoint_separator D ((u ∘ σ) 1 / (u ∘ σ) 3) * recursive_weight_bound D (u ∘ σ) / (u ∘ σ) 2)) ≤
        w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) ^ 14) :
    NaturalScalarFamilyCondition → valuation_extension_hypothesis → Val fun D u w δ q => ¬ exists_transformed_value_lt_threshold D w u → w (u 0) < n746359 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → valuation_constraint D w δ q u E → valuation_constraint D w δ q (u ∘ σ) E' →
      exists_fixed_tripotent_of_idempotent w u (E - E') ≤ w 2 ^ 49 *
        max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE hle_121
  obtain ⟨h2u, h_le_5535, rfl⟩ := second_last_max_of_constraint D w δ q u hz h0 E hE
  obtain ⟨h2s, h3s, rfl⟩ := perm_fix_zero_estimate D w δ q u hz h0 σ hσ E' hle_121
  by_cases h1 : w (u 1) = n746359 w u
  · exact hb hA hS K F D u hu w δ q h2 hap hfr hz h0 h1 h2u h_le_5535 σ hσ
  · have power_growth_estimate_of_le_pow : σ 2 ≠ 1 := fun e => h1 (by rw [← e]; exact h2s)
    have polynomial_bound_by_sixth_power : σ 3 ≠ 1 := fun e => h1 (by rw [← e]; exact h3s)
    rcases perm_cases_of_avoid_one σ hσ power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power with rfl | rfl
    · have e1 : (u ∘ ⇑(1 : Equiv.Perm (Fin 4))) = u := rfl
      rw [e1, sub_self, valuation_transform_zero]
      exact zero_le
    · exact ha hA hS K F D u hu w δ q h2 hap hfr hz h0 h2u h_le_5535

def differential_expression_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) : F :=
  v 0 * transfer_derivation_bounds D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + exists_integral_adjoint_separator D (v 1 / v 3) * recursive_weight_bound D v / v 2

def differential_valuation_weight {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) : Γ :=
  max (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (exists_integral_adjoint_separator D (u c.1 / u c.2)))
    (max (w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (sec_103 D δ (u 0 / u 3) (u 2 / u 3))) (w (sec_103 D δ (u 1 / u 3) (u 0 / u 3)))))

namespace valuation_sub_le_of_perm_fix_zero

theorem valuation_scaled_deriv_le_log_deriv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (E c k : F) (hc : c ≠ 0) (hk : k ≠ 0)
    (h2 : (2 : F) ≠ 0) (hE : w E ≤ w 2 * w c) : w (E * D k / (c * k * 2)) ≤ w (exists_integral_adjoint_separator D k) := by
  have heq : E * D k / (c * k * 2) * (c * 2) = E * exists_integral_adjoint_separator D k := by
    unfold exists_integral_adjoint_separator; field_simp
  have hw := congrArg w heq
  simp only [map_mul] at hw
  have hpos : (0 : Γ) < w c * w 2 :=
    zero_lt_iff.2 (mul_ne_zero ((Valuation.ne_zero_iff w).2 hc) ((Valuation.ne_zero_iff w).2 h2))
  refine (mul_le_mul_iff_left₀ hpos).1 ?_
  rw [hw]
  calc w E * w (exists_integral_adjoint_separator D k) ≤ w 2 * w c * w (exists_integral_adjoint_separator D k) := mul_le_mul_left hE _
    _ = w (exists_integral_adjoint_separator D k) * (w c * w 2) := by rw [mul_comm (w 2) (w c)]; exact mul_comm _ _

theorem automorphy_factor_bounds_and_skew_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (g g' k : F) (hg : g ≠ 0)
    (hg' : g' ≠ 0) (hk : k ≠ 0) :
    w (sec_103 D δ (g * g') k - sec_103 D δ g k - sec_103 D δ g' k) ≤ w (exists_integral_adjoint_separator D k) ∧
      w (sec_103 D δ (-1) k) ≤ w (exists_integral_adjoint_separator D k) ∧ w (sec_103 D δ 1 k) ≤ w (exists_integral_adjoint_separator D k) ∧
      sec_103 D δ g k = -sec_103 D δ k g := by
  by_cases h2 : (2 : F) = 0
  · have hz : ∀ a b, sec_103 D δ a b = 0 := fun a b => by simp [sec_103, h2]
    simp [hz]
  have hp : w ((2 : ℕ) : F) = w 2 := by norm_num
  have h0 : δ 0 = 0 := by
    have h := hap.add 0 0
    simp only [add_zero, sub_self, zero_sub, Valuation.map_neg, map_zero, max_self,
      mul_zero, le_zero_iff, Valuation.zero_iff] at h
    exact h
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one, hp] at h
    exact h
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have h := hap.add 1 (-1)
    simp only [add_neg_cancel, h0, Valuation.map_neg, map_one, max_self, mul_one, hp] at h
    have he : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [he]
    exact Valuation.map_sub_le w (by rw [Valuation.map_neg]; exact h) h1
  have hD1 : D (-1) = 0 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : sec_103 D δ (g * g') k - sec_103 D δ g k - sec_103 D δ g' k =
        (δ (g * g') - g * δ g' - g' * δ g) * D k / (g * g' * k * 2) := by
      unfold sec_103 symbol
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [he]
    refine valuation_scaled_deriv_le_log_deriv D w _ _ k (mul_ne_zero hg hg') hk h2 ?_
    have h := hap.mul g g'
    rw [hp] at h
    rw [map_mul]
    exact h
  · have he : sec_103 D δ (-1) k = δ (-1) * D k / (-1 * k * 2) := by
      unfold sec_103 symbol
      rw [hD1, mul_zero, sub_zero]
      field_simp
    rw [he]
    refine valuation_scaled_deriv_le_log_deriv D w _ _ k (by norm_num) hk h2 ?_
    simpa using hm1
  · have he : sec_103 D δ 1 k = δ 1 * D k / (1 * k * 2) := by
      unfold sec_103 symbol
      rw [Derivation.map_one_eq_zero]
      ring
    rw [he]
    refine valuation_scaled_deriv_le_log_deriv D w _ _ k one_ne_zero hk h2 ?_
    simpa using h1
  · unfold sec_103 symbol
    ring

theorem mul_le_sq_of_le {a b B : Γ} (ha : a ≤ B) (hb : b ≤ B) : a * b ≤ B ^ 2 := by
  rw [sq]; exact mul_le_mul' ha hb

theorem sq_le_sq_of_le {a B : Γ} (ha : a ≤ B) : a ^ 2 ≤ B ^ 2 := by
  rw [sq]; exact mul_le_sq_of_le ha ha

theorem gram_bound_of_section_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : QuadraticValuationEstimates w δ q) (x k : F)
    (B : Γ) (hx : x ≠ 0) (hk : k ≠ 0) (hj : w (sec_103 D δ x k) ≤ B) (h_le_1941 : w (exists_integral_adjoint_separator D x) ≤ B)
    (h_loc_2816 : w (exists_integral_adjoint_separator D k) ≤ B) : w (gram_form_eq_quadratic_of_sum D δ q x k) ≤ B ^ 2 := by
  have hq : ∀ y : F, y ≠ 0 → w (q y / y ^ 2) ≤ 1 := by
    intro y hy
    calc w (q y / y ^ 2) = w (q y) * (w y ^ 2)⁻¹ := by rw [map_div₀, map_pow, div_eq_mul_inv]
      _ ≤ w y ^ 2 * (w y ^ 2)⁻¹ := mul_le_mul_left (hfr.bound y) _
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ ((Valuation.ne_zero_iff w).2 hy))
  unfold w_arith.LevelSeven_1.gram_form_eq_quadratic_of_sum
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]; exact sq_le_sq_of_le hj
  · rw [map_mul, map_pow, ← one_mul (B ^ 2)]
    exact mul_le_mul' (hq x hx) (sq_le_sq_of_le h_loc_2816)
  · rw [map_mul, map_pow, ← one_mul (B ^ 2)]
    exact mul_le_mul' (hq k hk) (sq_le_sq_of_le h_le_1941)
  · rw [map_mul]; exact mul_le_sq_of_le h_le_1941 h_loc_2816

theorem factor_inv_bound : EquivariantRadialContraction → Val fun {_ F} _ _ _ D _ w δ q => ∀ (g k : F) (B : Γ), g ≠ 0 →
    k ≠ 0 → w (exists_integral_adjoint_separator D g) ≤ B → w (exists_integral_adjoint_separator D k) ≤ B → w (sec_103 D δ g k) ≤ B → w (sec_103 D δ g⁻¹ k) ≤ B →
    w (sec_103 D δ 1 k) ≤ B → w (sec_103 D δ (-1) k) ≤ B →
    gram_form_eq_quadratic_of_sum D δ q g k = gram_form_eq_quadratic_of_sum D δ q k g ∧ w (gram_form_eq_quadratic_of_sum D δ q g k) ≤ B ^ 2 ∧
      w (gram_form_eq_quadratic_of_sum D δ q g⁻¹ k - gram_form_eq_quadratic_of_sum D δ q g k) ≤ w 2 * B ^ 2 ∧
      w (gram_form_eq_quadratic_of_sum D δ q (-g) k - gram_form_eq_quadratic_of_sum D δ q g k - exists_integral_adjoint_separator D k ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr g k B hg hk h_ne_zero_940 h_loc_2816 h_le_8357 h_arg_13867 hj1 h_lt_1037
  have h_le_5674 := hL K F D u hu w δ q h2 hap hfr
  have hom1 : exists_integral_adjoint_separator D (1 : F) = 0 := by simp [w_arith.LevelSeven_1.exists_integral_adjoint_separator]
  have h_loc_16500 : exists_integral_adjoint_separator D (-1 : F) = 0 := by simp [w_arith.LevelSeven_1.exists_integral_adjoint_separator]
  have h_le_39 : w (exists_integral_adjoint_separator D g⁻¹) ≤ B := by rw [log_deriv_inv_eq_neg_log_deriv, Valuation.map_neg]; exact h_ne_zero_940
  have h_loc_6961 : w (0 : F) ≤ B := by rw [map_zero]; exact zero_le
  have log_height_le_of_size_bound : ∀ x, w (sec_103 D δ x k) ≤ B → w (exists_integral_adjoint_separator D x) ≤ B → size D w δ x k ≤ B := by
    intro x h1 h_loc_21736
    unfold w_arith.LevelSeven_1.size
    exact max_le h1 (max_le h_loc_21736 h_loc_2816)
  have hmax : ∀ a b : Γ, a ≤ B → b ≤ B → w 2 * max a b ^ 2 ≤ w 2 * B ^ 2 := fun a b ha hb =>
    mul_le_mul_right (sq_le_sq_of_le (max_le ha hb)) _
  have hfg := gram_bound_of_section_bound D w δ q hfr g k B hg hk h_le_8357 h_ne_zero_940 h_loc_2816
  refine ⟨?_, hfg, ?_, ?_⟩
  · unfold w_arith.LevelSeven_1.gram_form_eq_quadratic_of_sum w_arith.LevelSeven_1.sec_103 w_arith.PolyValuations.symbol
    ring
  · have e1 := (h_le_5674 g k g⁻¹ hg hk (inv_ne_zero hg)).1
    rw [mul_inv_cancel₀ hg] at e1
    have e2 := (h_le_5674 1 k 1 one_ne_zero hk one_ne_zero).1
    rw [mul_one] at e2
    have hs1 : size D w δ 1 k ≤ B := log_height_le_of_size_bound 1 hj1 (by rw [hom1]; exact h_loc_6961)
    have hf1 : w (gram_form_eq_quadratic_of_sum D δ q 1 k) ≤ w 2 * B ^ 2 := by
      have he : gram_form_eq_quadratic_of_sum D δ q 1 k - gram_form_eq_quadratic_of_sum D δ q 1 k - gram_form_eq_quadratic_of_sum D δ q 1 k = -gram_form_eq_quadratic_of_sum D δ q 1 k := by ring
      rw [he, Valuation.map_neg] at e2
      exact e2.trans (hmax _ _ hs1 hs1)
    have h_loc_19995 := e1.trans (hmax _ _ (log_height_le_of_size_bound g h_le_8357 h_ne_zero_940) (log_height_le_of_size_bound g⁻¹ h_arg_13867 h_le_39))
    have hf2 : w (2 * gram_form_eq_quadratic_of_sum D δ q g k) ≤ w 2 * B ^ 2 := by
      rw [map_mul]; exact mul_le_mul_right hfg _
    have he : gram_form_eq_quadratic_of_sum D δ q g⁻¹ k - gram_form_eq_quadratic_of_sum D δ q g k = gram_form_eq_quadratic_of_sum D δ q 1 k - 2 * gram_form_eq_quadratic_of_sum D δ q g k -
        (gram_form_eq_quadratic_of_sum D δ q 1 k - gram_form_eq_quadratic_of_sum D δ q g k - gram_form_eq_quadratic_of_sum D δ q g⁻¹ k) := by ring
    rw [he]
    exact Valuation.map_sub_le w (Valuation.map_sub_le w hf1 hf2) h_loc_19995
  · have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
    have spe_100 := (h_le_5674 (-1) k g hm1 hk hg).1
    rw [neg_one_mul] at spe_100
    have finite_prime_condition_of_max_valuation_diff := (h_le_5674 (-1) k g hm1 hk hg).2.1
    have he : gram_form_eq_quadratic_of_sum D δ q (-g) k - gram_form_eq_quadratic_of_sum D δ q g k - exists_integral_adjoint_separator D k ^ 2 =
        (gram_form_eq_quadratic_of_sum D δ q (-g) k - gram_form_eq_quadratic_of_sum D δ q (-1) k - gram_form_eq_quadratic_of_sum D δ q g k) +
          (gram_form_eq_quadratic_of_sum D δ q (-1) k - exists_integral_adjoint_separator D k ^ 2) := by ring
    rw [he]
    refine Valuation.map_add_le w
      (spe_100.trans (hmax _ _ (log_height_le_of_size_bound (-1) h_lt_1037 (by rw [h_loc_16500]; exact h_loc_6961)) (log_height_le_of_size_bound g h_le_8357 h_ne_zero_940))) ?_
    exact finite_prime_condition_of_max_valuation_diff.trans (mul_le_mul_right (sq_le_sq_of_le h_loc_2816) _)

theorem log_deriv_mul_eq_add_of_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    exists_integral_adjoint_separator D (g * h) = exists_integral_adjoint_separator D g + exists_integral_adjoint_separator D h := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem log_deriv_inv_of_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : exists_integral_adjoint_separator D g⁻¹ = -exists_integral_adjoint_separator D g := by
  have h := log_deriv_mul_eq_add_of_ne_zero D g g⁻¹ hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at h
  have h1 : exists_integral_adjoint_separator D (1 : F) = 0 := by simp [exists_integral_adjoint_separator]
  rw [h1] at h
  linear_combination -h

theorem log_deriv_neg_eq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem log_deriv_div_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    exists_integral_adjoint_separator D (g / h) = exists_integral_adjoint_separator D g - exists_integral_adjoint_separator D h := by
  rw [div_eq_mul_inv, log_deriv_mul_eq_add_of_ne_zero D g h⁻¹ hg (inv_ne_zero hh),
    log_deriv_inv_of_ne_zero D h hh]
  ring

theorem log_deriv_closure_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (B : Γ) (s : Set Fˣ)
    (hs : ∀ a ∈ s, w (exists_integral_adjoint_separator D (a : F)) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), w (exists_integral_adjoint_separator D (a : F)) ≤ B := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · simp [exists_integral_adjoint_separator]
    · exact hs x hx
  | one => simp [exists_integral_adjoint_separator]
  | mul x y _ _ ihx ihy =>
    rw [Units.val_mul, log_deriv_mul_eq_add_of_ne_zero D _ _ x.ne_zero y.ne_zero]
    exact Valuation.map_add_le w ihx ihy
  | inv x _ ih =>
    rw [Units.val_inv_eq_inv_val, log_deriv_inv_of_ne_zero D _ x.ne_zero, Valuation.map_neg]
    exact ih

theorem factor_closure_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (B : Γ) (k : F)
    (hk : k ≠ 0) (h_loc_22556 : w (exists_integral_adjoint_separator D k) ≤ B) (s : Set Fˣ) (hs : ∀ a ∈ s, w (sec_103 D δ (a : F) k) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), w (sec_103 D δ (a : F) k) ≤ B := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · have h := (automorphy_factor_bounds_and_skew_symmetry D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.1
      simpa using h.trans h_loc_22556
    · exact hs x hx
  | one =>
    have h := (automorphy_factor_bounds_and_skew_symmetry D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.2.1
    simpa using h.trans h_loc_22556
  | mul x y _ _ ihx ihy =>
    have h := (automorphy_factor_bounds_and_skew_symmetry D w δ hap _ _ k x.ne_zero y.ne_zero hk).1
    have e : sec_103 D δ ((x : F) * y) k =
        (sec_103 D δ ((x : F) * y) k - sec_103 D δ x k - sec_103 D δ y k) + sec_103 D δ x k + sec_103 D δ y k := by ring
    rw [Units.val_mul, e]
    exact Valuation.map_add_le w (Valuation.map_add_le w (h.trans h_loc_22556) ihx) ihy
  | inv x _ ih =>
    have hx : (x : F) ≠ 0 := x.ne_zero
    have h := (automorphy_factor_bounds_and_skew_symmetry D w δ hap _ _ k hx (inv_ne_zero hx) hk).1
    have h1 := (automorphy_factor_bounds_and_skew_symmetry D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.2.1
    have e : sec_103 D δ (x : F)⁻¹ k =
        sec_103 D δ 1 k - (sec_103 D δ ((x : F) * (x : F)⁻¹) k - sec_103 D δ x k - sec_103 D δ (x : F)⁻¹ k) -
          sec_103 D δ x k := by
      rw [mul_inv_cancel₀ hx]
      ring
    rw [Units.val_inv_eq_inv_val, e]
    exact Valuation.map_sub_le w (Valuation.map_sub_le w (h1.trans h_loc_22556) (h.trans h_loc_22556)) ih

theorem finite_section_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (B : Γ)
    (s : Set Fˣ) (hO : ∀ a ∈ s, w (exists_integral_adjoint_separator D (a : F)) ≤ B)
    (blo_104 : ∀ a ∈ s, ∀ b ∈ s, w (sec_103 D δ (a : F) b) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), ∀ b ∈ Subgroup.closure (insert (-1) s),
      w (sec_103 D δ (a : F) b) ≤ B := by
  intro a ha b hb
  have h1 : ∀ c ∈ s, w (sec_103 D δ (b : F) c) ≤ B := fun c hc =>
    factor_closure_le D w δ hap B c c.ne_zero (hO c hc) s (fun x hx => blo_104 x hx c hc) b hb
  have h2 : ∀ c ∈ s, w (sec_103 D δ (c : F) b) ≤ B := by
    intro c hc
    rw [(automorphy_factor_bounds_and_skew_symmetry D w δ hap _ _ _ c.ne_zero c.ne_zero b.ne_zero).2.2.2, Valuation.map_neg]
    exact h1 c hc
  exact factor_closure_le D w δ hap B b b.ne_zero (log_deriv_closure_le D w B s hO b hb) s h2
    a ha

theorem gram_form_symm_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : WeightedFiberEstimate 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) : gram_form_eq_quadratic_of_sum D δ q g k = gram_form_eq_quadratic_of_sum D δ q k g := by
  unfold gram_form_eq_quadratic_of_sum
  rw [(automorphy_factor_bounds_and_skew_symmetry D w δ hap g g k hg hg hk).2.2.2]
  ring

theorem automorphy_self_of_ne_zero {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (g : F)
    (hg : g ≠ 0) : sec_103 D δ g g = 0 := by
  have h := (automorphy_factor_bounds_and_skew_symmetry D w δ hap g g g hg hg hg).2.2.2
  have h2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at this
  have h3 : (2 : F) * sec_103 D δ g g = 0 := by linear_combination h
  exact (mul_eq_zero.1 h3).resolve_left h2

theorem section_bounds_of_radial_contraction : EquivariantRadialContraction → Val fun {_ F} _ _ _ D _ w δ q => ∀ (x y z : F) (B : Γ), x ≠ 0 →
    y ≠ 0 → z ≠ 0 → w (exists_integral_adjoint_separator D x) ≤ B → w (exists_integral_adjoint_separator D y) ≤ B → w (exists_integral_adjoint_separator D z) ≤ B → w (sec_103 D δ x y) ≤ B →
    w (sec_103 D δ x z) ≤ B → w (sec_103 D δ z y) ≤ B →
    w (gram_form_eq_quadratic_of_sum D δ q (-x / z) (-y / z) - gram_form_eq_quadratic_of_sum D δ q (-x) (-y) - gram_form_eq_quadratic_of_sum D δ q (-x) (-z) -
      gram_form_eq_quadratic_of_sum D δ q (-z) (-y) - exists_integral_adjoint_separator D (x / z) ^ 2 - exists_integral_adjoint_separator D (y / z) ^ 2 - exists_integral_adjoint_separator D z ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y z B hx hy hz h_le_1941 h_le_4711 h_loc_19604 hxy hxz hzy
  have h_loc_19450 := hL K F D u hu w δ q h2 hap hfr
  have hB := factor_inv_bound hL K F D u hu w δ q h2 hap hfr
  have h_loc_7349 : ∀ a ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      w (exists_integral_adjoint_separator D (a : F)) ≤ B := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl <;> simpa
  have alt : ∀ g k : F, g ≠ 0 → k ≠ 0 → sec_103 D δ g k = -sec_103 D δ k g := fun g k hg hk =>
    (automorphy_factor_bounds_and_skew_symmetry D w δ hap g g k hg hg hk).2.2.2
  have dg : ∀ g : F, g ≠ 0 → w (sec_103 D δ g g) ≤ B := fun g hg => by
    rw [automorphy_self_of_ne_zero D w δ hap g hg, Valuation.map_zero]
    exact zero_le
  have h_le_3003 : ∀ a ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      ∀ b ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      w (sec_103 D δ (a : F) b) ≤ B := by
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp only [Units.val_mk0]
    · exact dg x hx
    · exact hxy
    · exact hxz
    · rw [alt y x hy hx, Valuation.map_neg]; exact hxy
    · exact dg y hy
    · rw [alt y z hy hz, Valuation.map_neg]; exact hzy
    · rw [alt z x hz hx, Valuation.map_neg]; exact hxz
    · exact hzy
    · exact dg z hz
  have blo_104 := finite_section_bound D w δ hap B _ h_loc_7349 h_le_3003
  have hO := log_deriv_closure_le D w B _ h_loc_7349
  have m1 : (-1 : Fˣ) ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have homogeneous_relation_matrix : Units.mk0 x hx ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have my : Units.mk0 y hy ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have prime_ideal_matrix_lift : Units.mk0 z hz ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have mem_span_variables_of_constant_coeff_zero := Subgroup.mul_mem _ m1 homogeneous_relation_matrix
  have measure_normalization_constant := Subgroup.mul_mem _ m1 my
  have h_loc_16755 := Subgroup.inv_mem _ prime_ideal_matrix_lift
  have h_loc_17329 := Subgroup.mul_mem _ measure_normalization_constant h_loc_16755
  have local_congruence_of_intertwining := Subgroup.one_mem (Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)))
  have total_degree_X_and_coeff_le_one : ((-1 * Units.mk0 x hx : Fˣ) : F) = -x := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]; ring
  have weierstrass_coordinate_data : ((-1 * Units.mk0 y hy : Fˣ) : F) = -y := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]; ring
  have h_loc_4864 : (((Units.mk0 z hz)⁻¹ : Fˣ) : F) = z⁻¹ := by
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
  have h_loc_6216 : ((-1 * Units.mk0 y hy * (Units.mk0 z hz)⁻¹ : Fˣ) : F) = -y / z := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_inv_eq_inv_val,
      Units.val_mk0]
    ring
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ((Units.mk0 z hz : Fˣ) : F) = z := Units.val_mk0 hz
  have c1 : ((1 : Fˣ) : F) = 1 := Units.val_one
  have minimal_prime_component_bound : ((-1 : Fˣ) : F) = -1 := by simp
  have period_pairing_condition_1 : ∀ (a b : Fˣ) (g k : F), a ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      b ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      (a : F) = g → (b : F) = k → w (sec_103 D δ g k) ≤ B := by
    rintro a b g k ha hb rfl rfl
    exact blo_104 a ha b hb
  have h_loc_10933 : ∀ (a : Fˣ) (g : F), a ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      (a : F) = g → w (exists_integral_adjoint_separator D g) ≤ B := by
    rintro a g ha rfl
    exact hO a ha
  have hX : -x ≠ 0 := neg_ne_zero.2 hx
  have hY : -y ≠ 0 := neg_ne_zero.2 hy
  have hzi : z⁻¹ ≠ 0 := inv_ne_zero hz
  have h_loc_12204 : -y / z ≠ 0 := div_ne_zero hY hz
  have h_loc_13500 := h_loc_10933 _ _ mem_span_variables_of_constant_coeff_zero total_degree_X_and_coeff_le_one
  have h_loc_11384 := h_loc_10933 _ _ measure_normalization_constant weierstrass_coordinate_data
  have h_loc_18020 := h_loc_10933 _ _ h_loc_16755 h_loc_4864
  have h_loc_12688 := h_loc_10933 _ _ h_loc_17329 h_loc_6216
  have sz : ∀ g k : F, w (sec_103 D δ g k) ≤ B → w (exists_integral_adjoint_separator D g) ≤ B → w (exists_integral_adjoint_separator D k) ≤ B →
      size D w δ g k ≤ B := fun g k h1 h2 h3 => max_le h1 (max_le h2 h3)
  have partial_derivative_relation_sum : ∀ a b : Γ, a ≤ B → b ≤ B → w 2 * max a b ^ 2 ≤ w 2 * B ^ 2 := fun a b ha hb =>
    mul_le_mul' le_rfl (pow_le_pow_left' (max_le ha hb) 2)
  have e1 := ((h_loc_19450 (-x) (-y / z) z⁻¹ hX h_loc_12204 hzi).1).trans (partial_derivative_relation_sum _ _
    (sz _ _ (period_pairing_condition_1 _ _ _ _ mem_span_variables_of_constant_coeff_zero h_loc_17329 total_degree_X_and_coeff_le_one h_loc_6216) h_loc_13500 h_loc_12688) (sz _ _ (period_pairing_condition_1 _ _ _ _ h_loc_16755 h_loc_17329 h_loc_4864 h_loc_6216) h_loc_18020 h_loc_12688))
  have e2 := ((h_loc_19450 (-y) (-x) z⁻¹ hY hX hzi).1).trans (partial_derivative_relation_sum _ _
    (sz _ _ (period_pairing_condition_1 _ _ _ _ measure_normalization_constant mem_span_variables_of_constant_coeff_zero weierstrass_coordinate_data total_degree_X_and_coeff_le_one) h_loc_11384 h_loc_13500) (sz _ _ (period_pairing_condition_1 _ _ _ _ h_loc_16755 mem_span_variables_of_constant_coeff_zero h_loc_4864 total_degree_X_and_coeff_le_one) h_loc_18020 h_loc_13500))
  have spe_100 := ((h_loc_19450 (-y) z⁻¹ z⁻¹ hY hzi hzi).1).trans (partial_derivative_relation_sum _ _
    (sz _ _ (period_pairing_condition_1 _ _ _ _ measure_normalization_constant h_loc_16755 weierstrass_coordinate_data h_loc_4864) h_loc_11384 h_loc_18020) (sz _ _ (period_pairing_condition_1 _ _ _ _ h_loc_16755 h_loc_16755 h_loc_4864 h_loc_4864) h_loc_18020 h_loc_18020))
  have finite_prime_condition_of_max_valuation_diff := ((h_loc_19450 z⁻¹ z⁻¹ z⁻¹ hzi hzi hzi).2.2.1).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' h_loc_18020 2))
  have variable_degree_and_coeff_sum_le := hB z (-x) B hz hX h_loc_19604 h_loc_13500 (period_pairing_condition_1 _ _ _ _ prime_ideal_matrix_lift mem_span_variables_of_constant_coeff_zero prime_dvd_of_deriv_eq_zero_of_residue_eq_zero total_degree_X_and_coeff_le_one) (period_pairing_condition_1 _ _ _ _ h_loc_16755 mem_span_variables_of_constant_coeff_zero h_loc_4864 total_degree_X_and_coeff_le_one)
    (period_pairing_condition_1 _ _ _ _ local_congruence_of_intertwining mem_span_variables_of_constant_coeff_zero c1 total_degree_X_and_coeff_le_one) (period_pairing_condition_1 _ _ _ _ m1 mem_span_variables_of_constant_coeff_zero minimal_prime_component_bound total_degree_X_and_coeff_le_one)
  have index_scale := hB z (-y) B hz hY h_loc_19604 h_loc_11384 (period_pairing_condition_1 _ _ _ _ prime_ideal_matrix_lift measure_normalization_constant prime_dvd_of_deriv_eq_zero_of_residue_eq_zero weierstrass_coordinate_data) (period_pairing_condition_1 _ _ _ _ h_loc_16755 measure_normalization_constant h_loc_4864 weierstrass_coordinate_data)
    (period_pairing_condition_1 _ _ _ _ local_congruence_of_intertwining measure_normalization_constant c1 weierstrass_coordinate_data) (period_pairing_condition_1 _ _ _ _ m1 measure_normalization_constant minimal_prime_component_bound weierstrass_coordinate_data)
  have integral_polynomial_hypothesis_of_aux_conditions := variable_degree_and_coeff_sum_le.2.2.1
  have eval_zero_combination_eq_sq := variable_degree_and_coeff_sum_le.2.2.2
  have h_loc_14860 := index_scale.2.2.1
  have differential_control_of_integrality := index_scale.2.2.2
  rw [← div_eq_mul_inv, gram_form_symm_1 D w δ q hap (-x) (-y / z) hX h_loc_12204,
    gram_form_symm_1 D w δ q hap z⁻¹ (-y / z) hzi h_loc_12204] at e1
  rw [← div_eq_mul_inv, gram_form_symm_1 D w δ q hap (-y) (-x) hY hX] at e2
  rw [← div_eq_mul_inv, gram_form_symm_1 D w δ q hap (-y) z⁻¹ hY hzi] at spe_100
  rw [log_deriv_inv_of_ne_zero D z hz] at finite_prime_condition_of_max_valuation_diff
  rw [gram_form_symm_1 D w δ q hap (-z) (-x) (neg_ne_zero.2 hz) hX,
    log_deriv_neg_eq_2 D x] at eval_zero_combination_eq_sq
  rw [log_deriv_neg_eq_2 D y] at differential_control_of_integrality
  have pr : ∀ g k : F, w g ≤ B → w k ≤ B → w (g * k) ≤ B ^ 2 := fun g k hg hk => by
    rw [Valuation.map_mul, sq]
    exact mul_le_mul' hg hk
  have projection_relations_vanish : w (2 * (-(exists_integral_adjoint_separator D x * exists_integral_adjoint_separator D x) - exists_integral_adjoint_separator D y * exists_integral_adjoint_separator D y + exists_integral_adjoint_separator D x * exists_integral_adjoint_separator D z + exists_integral_adjoint_separator D y * exists_integral_adjoint_separator D z -
      exists_integral_adjoint_separator D z * exists_integral_adjoint_separator D z)) ≤ w 2 * B ^ 2 := by
    rw [Valuation.map_mul]
    refine mul_le_mul' le_rfl ?_
    refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_sub_le w ?_ (pr _ _ h_le_4711 h_le_4711)) (pr _ _ h_le_1941 h_loc_19604)) (pr _ _ h_le_4711 h_loc_19604))
      (pr _ _ h_loc_19604 h_loc_19604)
    rw [Valuation.map_neg]
    exact pr _ _ h_le_1941 h_le_1941
  have s1 := Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w e1 e2) integral_polynomial_hypothesis_of_aux_conditions) eval_zero_combination_eq_sq
  have s2 := Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w s1 spe_100) h_loc_14860) differential_control_of_integrality
  have hsum := Valuation.map_add_le w (Valuation.map_add_le w s2 finite_prime_condition_of_max_valuation_diff) projection_relations_vanish
  refine le_trans (le_of_eq (congrArg w ?_)) hsum
  rw [log_deriv_div_14 D x z hx hz, log_deriv_div_14 D y z hy hz]
  ring

theorem gram_form_comm_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g k : F) :
    gram_form_eq_quadratic_of_sum D δ q g k = gram_form_eq_quadratic_of_sum D δ q k g := by
  unfold w_arith.LevelSeven_1.gram_form_eq_quadratic_of_sum w_arith.LevelSeven_1.sec_103 w_arith.PolyValuations.symbol
  ring

theorem log_deriv_mul_eq_add {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    exists_integral_adjoint_separator D (a * b) = exists_integral_adjoint_separator D a + exists_integral_adjoint_separator D b := by
  unfold w_arith.LevelSeven_1.exists_integral_adjoint_separator
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem log_deriv_neg_invariant_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  unfold w_arith.LevelSeven_1.exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem automorphy_factor_bound_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (g k : F)
    (B : Γ) (hg : g ≠ 0) (hk : k ≠ 0) (h_loc_2816 : w (exists_integral_adjoint_separator D k) ≤ B) (hj : w (sec_103 D δ g k) ≤ B) :
    w (sec_103 D δ (-g) k) ≤ B ∧ w (sec_103 D δ g⁻¹ k) ≤ B ∧ w (sec_103 D δ k g) ≤ B := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := automorphy_factor_bounds_and_skew_symmetry D w δ hap (-1) g k (by norm_num) hg hk
    have e : sec_103 D δ (-g) k = (sec_103 D δ (-1 * g) k - sec_103 D δ (-1) k - sec_103 D δ g k) +
        sec_103 D δ (-1) k + sec_103 D δ g k := by
      rw [neg_one_mul]; ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (h1.trans h_loc_2816) (h2.trans h_loc_2816)) hj
  · obtain ⟨h1, -, h3, -⟩ := automorphy_factor_bounds_and_skew_symmetry D w δ hap g⁻¹ g k (inv_ne_zero hg) hg hk
    have e : sec_103 D δ g⁻¹ k = -(sec_103 D δ (g⁻¹ * g) k - sec_103 D δ g⁻¹ k - sec_103 D δ g k) +
        sec_103 D δ 1 k - sec_103 D δ g k := by
      rw [inv_mul_cancel₀ hg]; ring
    rw [e]
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ (h3.trans h_loc_2816)) hj
    rw [Valuation.map_neg]
    exact h1.trans h_loc_2816
  · have e : sec_103 D δ k g = -sec_103 D δ g k := by
      unfold w_arith.LevelSeven_1.sec_103 w_arith.PolyValuations.symbol
      ring
    rw [e, Valuation.map_neg]
    exact hj

theorem automorphy_bound_of_log_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (g k : F)
    (B : Γ) (hg : g ≠ 0) (hk : k ≠ 0) (h_ne_zero_940 : w (exists_integral_adjoint_separator D g) ≤ B) (h_loc_2816 : w (exists_integral_adjoint_separator D k) ≤ B)
    (hj : w (sec_103 D δ g k) ≤ B) :
    w (exists_integral_adjoint_separator D (-g)) ≤ B ∧ w (exists_integral_adjoint_separator D (-k)) ≤ B ∧ w (sec_103 D δ (-g) (-k)) ≤ B ∧
      w (sec_103 D δ (-g)⁻¹ (-k)) ≤ B ∧ w (sec_103 D δ 1 (-k)) ≤ B ∧ w (sec_103 D δ (-1) (-k)) ≤ B := by
  have polynomial_family_relation_of_det_bound : -g ≠ 0 := neg_ne_zero.2 hg
  have local_test_mul_left : -k ≠ 0 := neg_ne_zero.2 hk
  have mem_of_compatible_ring_lift : w (exists_integral_adjoint_separator D (-g)) ≤ B := by rw [log_deriv_neg_invariant_1]; exact h_ne_zero_940
  have ok : w (exists_integral_adjoint_separator D (-k)) ≤ B := by rw [log_deriv_neg_invariant_1]; exact h_loc_2816
  have a1 := (automorphy_factor_bound_1 D w δ hap g k B hg hk h_loc_2816 hj).1
  have a2 := (automorphy_factor_bound_1 D w δ hap (-g) k B polynomial_family_relation_of_det_bound hk h_loc_2816 a1).2.2
  have a3 := (automorphy_factor_bound_1 D w δ hap k (-g) B hk polynomial_family_relation_of_det_bound mem_of_compatible_ring_lift a2).1
  have le_one_sub_inv_mul := (automorphy_factor_bound_1 D w δ hap (-k) (-g) B local_test_mul_left polynomial_family_relation_of_det_bound mem_of_compatible_ring_lift a3).2.2
  have iterate_two_pow_le_ack := (automorphy_factor_bound_1 D w δ hap (-g) (-k) B polynomial_family_relation_of_det_bound local_test_mul_left ok le_one_sub_inv_mul).2.1
  obtain ⟨-, h2, h3, -⟩ := automorphy_factor_bounds_and_skew_symmetry D w δ hap 1 1 (-k) one_ne_zero one_ne_zero local_test_mul_left
  exact ⟨mem_of_compatible_ring_lift, ok, le_one_sub_inv_mul, iterate_two_pow_le_ack, h3.trans ok, h2.trans ok⟩

theorem ratio_bounds_of_radial_contraction : EquivariantRadialContraction → Val fun D u w δ q => ∀ B : Γ, (∀ i j, w (exists_integral_adjoint_separator D (u i / u j)) ≤ B) →
    w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) ≤ B → w (sec_103 D δ (u 0 / u 3) (u 2 / u 3)) ≤ B →
    w (sec_103 D δ (u 1 / u 3) (u 0 / u 3)) ≤ B →
    w (transfer_derivation_bounds D δ q u + transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 1) + transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) +
      transfer_derivation_bounds D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) - recursive_weight_bound D u ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr B hom hj1 hj2 h_loc_7593
  have eva_108 := hu.ne
  have h_loc_2434 : u 1 / u 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have h_ne_zero_488 : u 0 / u 3 ≠ 0 := div_ne_zero (eva_108 0) (eva_108 3)
  have h_loc_10939 : u 2 / u 3 ≠ 0 := div_ne_zero (eva_108 2) (eva_108 3)
  have hC := section_bounds_of_radial_contraction hL K F D u hu w δ q h2 hap hfr (u 1 / u 3) (u 0 / u 3) (u 2 / u 3) B
    h_loc_2434 h_ne_zero_488 h_loc_10939 (hom 1 3) (hom 0 3) (hom 2 3) h_loc_7593 hj1
    (automorphy_factor_bound_1 D w δ hap _ _ B h_ne_zero_488 h_loc_10939 (hom 2 3) hj2).2.2
  have e1 : -(u 1 / u 3) / (u 2 / u 3) = -u 1 / u 2 := by field_simp [eva_108 3]
  have e2 : -(u 0 / u 3) / (u 2 / u 3) = -u 0 / u 2 := by field_simp [eva_108 3]
  have spe_100 : u 1 / u 3 / (u 2 / u 3) = u 1 / u 2 := by field_simp [eva_108 3]
  have finite_prime_condition_of_max_valuation_diff : u 0 / u 3 / (u 2 / u 3) = u 0 / u 2 := by field_simp [eva_108 3]
  rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff] at hC
  simp only [← neg_div] at hC
  rw [gram_form_comm_4 D δ q (-u 2 / u 3) (-u 0 / u 3)] at hC
  have h0 : transfer_derivation_bounds D δ q u = gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
  have h1 : transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 1) = gram_form_eq_quadratic_of_sum D δ q (-u 0 / u 3) (-u 2 / u 3) := rfl
  have h2' : transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) = gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (-u 0 / u 3) := rfl
  have h_loc_24669 : transfer_derivation_bounds D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) =
      gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 2) (-u 0 / u 2) := rfl
  have hg : exists_integral_adjoint_separator D (u 0 / u 1) = exists_integral_adjoint_separator D (u 0 / u 2) - exists_integral_adjoint_separator D (u 1 / u 2) := by
    have e : u 0 / u 2 = u 0 / u 1 * (u 1 / u 2) := by field_simp [eva_108 1, eva_108 2]
    rw [e, log_deriv_mul_eq_add D _ _ (div_ne_zero (eva_108 0) (eva_108 1))
      (div_ne_zero (eva_108 1) (eva_108 2))]
    ring
  have key : transfer_derivation_bounds D δ q u + transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 1) + transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) +
      transfer_derivation_bounds D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) - recursive_weight_bound D u ^ 2 =
      (gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 2) (-u 0 / u 2) - gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (-u 0 / u 3) -
        gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (-u 2 / u 3) - gram_form_eq_quadratic_of_sum D δ q (-u 0 / u 3) (-u 2 / u 3) -
        exists_integral_adjoint_separator D (u 1 / u 2) ^ 2 - exists_integral_adjoint_separator D (u 0 / u 2) ^ 2 - exists_integral_adjoint_separator D (u 2 / u 3) ^ 2) +
      2 * (gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (-u 2 / u 3) + gram_form_eq_quadratic_of_sum D δ q (-u 0 / u 3) (-u 2 / u 3) +
        gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (-u 0 / u 3) + exists_integral_adjoint_separator D (u 1 / u 2) * exists_integral_adjoint_separator D (u 0 / u 2) -
        exists_integral_adjoint_separator D (u 0 / u 2) * exists_integral_adjoint_separator D (u 2 / u 3) + exists_integral_adjoint_separator D (u 1 / u 2) * exists_integral_adjoint_separator D (u 2 / u 3)) := by
    rw [h0, h1, h2', h_loc_24669]
    unfold w_arith.LevelSeven_1.recursive_weight_bound
    rw [hg]
    ring
  rw [key]
  have hF : ∀ g k : F, g ≠ 0 → k ≠ 0 → w (exists_integral_adjoint_separator D g) ≤ B → w (exists_integral_adjoint_separator D k) ≤ B →
      w (sec_103 D δ g k) ≤ B → w (gram_form_eq_quadratic_of_sum D δ q (-g) (-k)) ≤ B ^ 2 := by
    intro g k hg hk h_ne_zero_940 h_loc_2816 hj
    obtain ⟨a, b, c, d, e, f⟩ := automorphy_bound_of_log_bounds D w δ hap g k B hg hk h_ne_zero_940 h_loc_2816 hj
    exact (factor_inv_bound hL K F D u hu w δ q h2 hap hfr (-g) (-k) B (neg_ne_zero.2 hg)
      (neg_ne_zero.2 hk) a b c d e f).2.1
  have constraint_indicator_product := hF _ _ h_loc_2434 h_loc_10939 (hom 1 3) (hom 2 3) hj1
  have joint_observable_filtration := hF _ _ h_ne_zero_488 h_loc_10939 (hom 0 3) (hom 2 3) hj2
  have binary_cubic_value_1 := hF _ _ h_loc_2434 h_ne_zero_488 (hom 1 3) (hom 0 3) h_loc_7593
  simp only [← neg_div] at constraint_indicator_product joint_observable_filtration binary_cubic_value_1
  have submodule_independence : ∀ i j k l : Fin 4, w (exists_integral_adjoint_separator D (u i / u j) * exists_integral_adjoint_separator D (u k / u l)) ≤ B ^ 2 := by
    intro i j k l
    rw [map_mul, sq]
    exact mul_le_mul' (hom i j) (hom k l)
  have hX : w (gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (-u 2 / u 3) + gram_form_eq_quadratic_of_sum D δ q (-u 0 / u 3) (-u 2 / u 3) +
      gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (-u 0 / u 3) + exists_integral_adjoint_separator D (u 1 / u 2) * exists_integral_adjoint_separator D (u 0 / u 2) -
      exists_integral_adjoint_separator D (u 0 / u 2) * exists_integral_adjoint_separator D (u 2 / u 3) + exists_integral_adjoint_separator D (u 1 / u 2) * exists_integral_adjoint_separator D (u 2 / u 3)) ≤ B ^ 2 := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _
      (Valuation.map_add_le _ (Valuation.map_add_le _ constraint_indicator_product joint_observable_filtration) binary_cubic_value_1) (submodule_independence 1 2 0 2)) (submodule_independence 0 2 2 3)) (submodule_independence 1 2 2 3)
  refine Valuation.map_add_le _ hC ?_
  rw [map_mul]
  exact mul_le_mul' le_rfl hX

theorem automorphy_factor_skew_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : sec_103 D δ g h = -sec_103 D δ h g := by
  unfold w_arith.LevelSeven_1.sec_103 w_arith.PolyValuations.symbol
  ring

theorem gram_form_symm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : gram_form_eq_quadratic_of_sum D δ q g h = gram_form_eq_quadratic_of_sum D δ q h g := by
  unfold w_arith.LevelSeven_1.gram_form_eq_quadratic_of_sum
  rw [automorphy_factor_skew_3 D δ g h]
  ring

theorem size_le_of_log_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g h : F) (B : Γ)
    (hg : w (exists_integral_adjoint_separator D g) ≤ B) (hh' : w (exists_integral_adjoint_separator D h) ≤ B) (hj : w (sec_103 D δ h g) ≤ B) :
    size D w δ g h ≤ B := by
  unfold w_arith.LevelSeven_1.size
  rw [automorphy_factor_skew_3 D δ g h, Valuation.map_neg]
  exact max_le hj (max_le hg hh')

theorem valuation_div_last_sq_le {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu3 : u 3 ≠ 0) (h3 : w (u 3) = n746359 w u) (X : F) (B : Γ)
    (hX : w X ≤ w 2 * (n746359 w u * B) ^ 2) : w (X / u 3 ^ 2) ≤ w 2 * B ^ 2 := by
  have eva_108 : n746359 w u ^ 2 ≠ 0 := pow_ne_zero _ (h3 ▸ (Valuation.ne_zero_iff w).2 hu3)
  rw [map_div₀, map_pow, h3, div_eq_mul_inv]
  calc w X * (n746359 w u ^ 2)⁻¹ ≤ (w 2 * B ^ 2 * n746359 w u ^ 2) * (n746359 w u ^ 2)⁻¹ :=
        mul_le_mul' (by rw [mul_pow, mul_comm (n746359 w u ^ 2), ← mul_assoc] at hX; exact hX) le_rfl
    _ = w 2 * B ^ 2 := by rw [mul_assoc _ (n746359 w u ^ 2), mul_inv_cancel₀ eva_108, mul_one]

theorem weighted_max_le {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h3 : w (u 3) = n746359 w u) (a b : Fin 4) (s t : Γ) (x : F) (B : Γ) (hs : s ≤ B)
    (ht : t ≤ B) (ho : w x ≤ B) :
    w 2 * max (max (w (u a) * s) (w (u b) * t)) (w (u 3 * x)) ^ 2 ≤ w 2 * (n746359 w u * B) ^ 2 := by
  refine mul_le_mul' le_rfl (pow_le_pow_left' ?_ 2)
  refine max_le (max_le ?_ ?_) ?_
  · exact mul_le_mul' (valuation_le_coordinate_bound w u a) hs
  · exact mul_le_mul' (valuation_le_coordinate_bound w u b) ht
  · rw [map_mul, h3]; exact mul_le_mul' le_rfl ho

theorem ratio_bounds_of_local_generators : LocalGeneratingSystemBounds → Val fun D u w δ q => w (u 3) = n746359 w u → ∀ B : Γ,
    (∀ i j, w (exists_integral_adjoint_separator D (u i / u j)) ≤ B) →
    w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) ≤ B → w (sec_103 D δ (u 0 / u 3) (u 2 / u 3)) ≤ B →
    w (sec_103 D δ (u 1 / u 3) (u 0 / u 3)) ≤ B →
    w ((u 2 / u 3) ^ 2 * transfer_derivation_bounds D δ q u + (u 0 / u 3) ^ 2 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) -
      u 0 / u 3 * (u 2 / u 3) * exists_integral_adjoint_separator D (u 1 / u 3) * (exists_integral_adjoint_separator D (u 0 / u 2) + exists_integral_adjoint_separator D (u 1 / u 3))) ≤
        w 2 * B ^ 2 ∧
    w ((u 2 / u 3) ^ 2 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 1) +
      (u 1 / u 3) ^ 2 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) -
      u 1 / u 3 * (u 2 / u 3) * exists_integral_adjoint_separator D (u 0 / u 3) * (exists_integral_adjoint_separator D (u 1 / u 2) + exists_integral_adjoint_separator D (u 0 / u 3))) ≤
        w 2 * B ^ 2 := by
  intro hK K F _ _ _ _ _ D u hu w δ q h2 hap hfr h3 B hom h_arg_10528 h_arg_8413 h_arg_3492
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have a0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have a1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
  have a2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
  have a3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  have evr_100 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
  have blm_100 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have def_100 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  obtain ⟨c, c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ : ∃ c : Equiv.Perm (Fin 4), c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 0 ∧ c 3 = 3 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by decide⟩
  have d1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
  have d2 : Equiv.swap (0 : Fin 4) 2 2 = 0 := by decide
  have d3 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by decide
  have hjs : ∀ g h : F, w (sec_103 D δ h g) = w (sec_103 D δ g h) := fun g h => by
    rw [automorphy_factor_skew_3 D δ h g, Valuation.map_neg]
  constructor
  · have k := (hK K F D (u ∘ Equiv.swap 1 2) (generic_fiber_relations_perm D u hu _) w δ q h2 hap hfr
      (by rw [quadruple_norm_perm]; simpa [a3] using h3)).2
    simp only [Function.comp_apply, w_arith.LevelSeven_1.transfer_derivation_bounds, w_arith.LevelSeven_1.recursive_weight_bound, a0, a1, a2, a3, evr_100, blm_100,
      def_100] at k
    have e : (u 2 / u 3) ^ 2 * transfer_derivation_bounds D δ q u + (u 0 / u 3) ^ 2 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) -
        u 0 / u 3 * (u 2 / u 3) * exists_integral_adjoint_separator D (u 1 / u 3) * (exists_integral_adjoint_separator D (u 0 / u 2) + exists_integral_adjoint_separator D (u 1 / u 3)) =
        (u 2 ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-u 2 / u 3) (-u 1 / u 3) + u 0 ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-u 0 / u 3)
          (-u 1 / u 3) - u 0 * u 2 * exists_integral_adjoint_separator D (u 1 / u 3) * (exists_integral_adjoint_separator D (u 0 / u 2) + exists_integral_adjoint_separator D (u 1 / u 3))) /
          u 3 ^ 2 := by
      simp only [w_arith.LevelSeven_1.transfer_derivation_bounds, Function.comp_apply, d1, d2, d3]
      rw [gram_form_symm D δ q (-u 2 / u 3), gram_form_symm D δ q (-u 0 / u 3)]
      ring
    rw [e]
    refine valuation_div_last_sq_le w u hu3 h3 _ B (le_trans k ?_)
    refine weighted_max_le w u h3 2 0 _ _ _ B ?_ ?_ (hom 1 3)
    · exact size_le_of_log_bounds D w δ _ _ B (hom 2 3) (hom 1 3) h_arg_10528
    · exact size_le_of_log_bounds D w δ _ _ B (hom 0 3) (hom 1 3) h_arg_3492
  · have k := (hK K F D (u ∘ c) (generic_fiber_relations_perm D u hu _) w δ q h2 hap
      hfr (by rw [quadruple_norm_perm]; simpa [curve_point_vanishing_of_fiber_hypotheses] using h3)).2
    simp only [Function.comp_apply, w_arith.LevelSeven_1.transfer_derivation_bounds, w_arith.LevelSeven_1.recursive_weight_bound, c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses, evr_100, blm_100,
      def_100] at k
    have e : (u 2 / u 3) ^ 2 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 1) +
        (u 1 / u 3) ^ 2 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) -
        u 1 / u 3 * (u 2 / u 3) * exists_integral_adjoint_separator D (u 0 / u 3) * (exists_integral_adjoint_separator D (u 1 / u 2) + exists_integral_adjoint_separator D (u 0 / u 3)) =
        (u 2 ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-u 2 / u 3) (-u 0 / u 3) + u 1 ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3)
          (-u 0 / u 3) - u 1 * u 2 * exists_integral_adjoint_separator D (u 0 / u 3) * (exists_integral_adjoint_separator D (u 1 / u 2) + exists_integral_adjoint_separator D (u 0 / u 3))) /
          u 3 ^ 2 := by
      simp only [w_arith.LevelSeven_1.transfer_derivation_bounds, Function.comp_apply, evr_100, blm_100, def_100, d1, d2, d3]
      rw [gram_form_symm D δ q (-u 0 / u 3) (-u 2 / u 3)]
      ring
    rw [e]
    refine valuation_div_last_sq_le w u hu3 h3 _ B (le_trans k ?_)
    refine weighted_max_le w u h3 2 1 _ _ _ B ?_ ?_ (hom 0 3)
    · exact size_le_of_log_bounds D w δ _ _ B (hom 2 3) (hom 0 3) h_arg_8413
    · exact size_le_of_log_bounds D w δ _ _ B (hom 1 3) (hom 0 3) (by rw [hjs]; exact h_arg_3492)

theorem log_deriv_div_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) : exists_integral_adjoint_separator D (a / c) = exists_integral_adjoint_separator D a - exists_integral_adjoint_separator D c := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem weighted_log_deriv_sum_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (eva_108 : ∀ i, u i ≠ 0) :
    u 0 * exists_integral_adjoint_separator D (u 0) + u 1 * exists_integral_adjoint_separator D (u 1) + u 2 * exists_integral_adjoint_separator D (u 2) + u 3 * exists_integral_adjoint_separator D (u 3) = 0 := by
  have h : ∀ i, u i * exists_integral_adjoint_separator D (u i) = D (u i) := fun i => by
    unfold exists_integral_adjoint_separator
    exact mul_div_cancel₀ _ (eva_108 i)
  rw [h, h, h, h, ← map_add, ← map_add, ← map_add]
  rw [Fin.sum_univ_four] at hsum
  rw [hsum, map_zero]

theorem linear_combination_eq_zero {F : Type} [Field F] (exi_122 evr_100 blm_100 wei_121 tez_100 twm_100 analytic_tensor_entry H0 H1 H2 binary_cubic_covariant : F)
    (hs : exi_122 + evr_100 + blm_100 + 1 = 0) (ht : exi_122 * wei_121 + evr_100 * tez_100 + blm_100 * twm_100 + analytic_tensor_entry = 0) :
    H2 - blm_100 ^ 2 * binary_cubic_covariant + blm_100 * (wei_121 - tez_100) * ((wei_121 - tez_100) + (twm_100 - analytic_tensor_entry)) =
      -blm_100 ^ 2 * (H0 + H1 + H2 + binary_cubic_covariant - ((wei_121 - tez_100) + (twm_100 - analytic_tensor_entry)) ^ 2) +
        (blm_100 ^ 2 * H0 + exi_122 ^ 2 * H2 - exi_122 * blm_100 * (tez_100 - analytic_tensor_entry) * ((wei_121 - twm_100) + (tez_100 - analytic_tensor_entry))) +
        (blm_100 ^ 2 * H1 + evr_100 ^ 2 * H2 - evr_100 * blm_100 * (wei_121 - analytic_tensor_entry) * ((tez_100 - twm_100) + (wei_121 - analytic_tensor_entry))) +
        2 * (exi_122 * evr_100 - blm_100) * H2 +
        2 * (blm_100 * ((tez_100 - twm_100) * (exi_122 * (tez_100 - analytic_tensor_entry) + evr_100 * (wei_121 - analytic_tensor_entry)) -
          ((wei_121 - tez_100) + (twm_100 - analytic_tensor_entry)) * (exi_122 * (wei_121 - tez_100) + blm_100 * ((wei_121 - tez_100) + (twm_100 - analytic_tensor_entry))))) := by
  linear_combination
    (-H2*exi_122 - H2*evr_100 + H2*blm_100 + H2 + exi_122^2*blm_100*wei_121^2 + 2*exi_122*evr_100*blm_100*wei_121*tez_100 + 2*exi_122*blm_100^2*wei_121*twm_100
      + 2*exi_122*blm_100*wei_121^2 - 2*exi_122*blm_100*wei_121*tez_100 + exi_122*blm_100*wei_121*twm_100 + evr_100^2*blm_100*tez_100^2 + 2*evr_100*blm_100^2*tez_100*twm_100
      + 2*evr_100*blm_100*wei_121*tez_100 - 2*evr_100*blm_100*tez_100^2 + evr_100*blm_100*tez_100*twm_100 + blm_100^3*twm_100^2 + 2*blm_100^2*wei_121*twm_100 - 2*blm_100^2*tez_100*twm_100
      + blm_100^2*twm_100^2 + blm_100*wei_121^2 - 2*blm_100*wei_121*tez_100 + blm_100*wei_121*twm_100 + blm_100*tez_100^2 - blm_100*tez_100*twm_100) * hs +
    (-blm_100*(exi_122^2*wei_121 + exi_122*evr_100*wei_121 + exi_122*evr_100*tez_100 + exi_122*blm_100*wei_121 + exi_122*blm_100*twm_100 + 3*exi_122*wei_121 - 2*exi_122*tez_100 + exi_122*twm_100
      - exi_122*analytic_tensor_entry + evr_100^2*tez_100 + evr_100*blm_100*tez_100 + evr_100*blm_100*twm_100 + 2*evr_100*wei_121 - evr_100*tez_100 + evr_100*twm_100 - evr_100*analytic_tensor_entry + blm_100^2*twm_100
      + 2*blm_100*wei_121 - 2*blm_100*tez_100 + 2*blm_100*twm_100 - blm_100*analytic_tensor_entry + wei_121 - tez_100)) * ht

theorem ratio_bound_of_last_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (H0 H1 H2 binary_cubic_covariant : F) (B : Γ) (hsum : ∑ i, u i = 0)
    (eva_108 : ∀ i, u i ≠ 0) (h3 : w (u 3) = n746359 w u) (hom : ∀ i j, w (exists_integral_adjoint_separator D (u i / u j)) ≤ B)
    (hle_122 : w H2 ≤ B ^ 2) (hC : w (H0 + H1 + H2 + binary_cubic_covariant - recursive_weight_bound D u ^ 2) ≤ w 2 * B ^ 2)
    (h_ne_143 : w ((u 2 / u 3) ^ 2 * H0 + (u 0 / u 3) ^ 2 * H2 -
      u 0 / u 3 * (u 2 / u 3) * exists_integral_adjoint_separator D (u 1 / u 3) * (exists_integral_adjoint_separator D (u 0 / u 2) + exists_integral_adjoint_separator D (u 1 / u 3))) ≤
        w 2 * B ^ 2)
    (h12 : w ((u 2 / u 3) ^ 2 * H1 + (u 1 / u 3) ^ 2 * H2 -
      u 1 / u 3 * (u 2 / u 3) * exists_integral_adjoint_separator D (u 0 / u 3) * (exists_integral_adjoint_separator D (u 1 / u 2) + exists_integral_adjoint_separator D (u 0 / u 3))) ≤
        w 2 * B ^ 2) :
    w (H2 - (u 2 / u 3) ^ 2 * binary_cubic_covariant + u 2 / u 3 * exists_integral_adjoint_separator D (u 0 / u 1) * recursive_weight_bound D u) ≤ w 2 * B ^ 2 := by
  have hω : ∀ i j, exists_integral_adjoint_separator D (u i / u j) = exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j) := fun i j =>
    log_deriv_div_13 D (eva_108 i) (eva_108 j)
  have h_loc_15913 := eva_108 3
  have hs : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 + 1 = 0 := by
    have h := hsum
    rw [Fin.sum_univ_four] at h
    field_simp
    linear_combination h
  have ht : u 0 / u 3 * exists_integral_adjoint_separator D (u 0) + u 1 / u 3 * exists_integral_adjoint_separator D (u 1) + u 2 / u 3 * exists_integral_adjoint_separator D (u 2) +
      exists_integral_adjoint_separator D (u 3) = 0 := by
    have h := weighted_log_deriv_sum_eq_zero D u hsum eva_108
    field_simp
    linear_combination h
  have e := linear_combination_eq_zero (u 0 / u 3) (u 1 / u 3) (u 2 / u 3) (exists_integral_adjoint_separator D (u 0)) (exists_integral_adjoint_separator D (u 1))
    (exists_integral_adjoint_separator D (u 2)) (exists_integral_adjoint_separator D (u 3)) H0 H1 H2 binary_cubic_covariant hs ht
  rw [← hω 0 1, ← hω 2 3, ← hω 1 3, ← hω 0 2, ← hω 0 3, ← hω 1 2] at e
  unfold recursive_weight_bound at hC ⊢
  rw [e]
  have hpos : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h_loc_15913)
  have hb : ∀ i, w (u i / u 3) ≤ 1 := fun i => by
    rw [map_div₀]
    exact (div_le_one₀ hpos).2 (h3 ▸ valuation_le_coordinate_bound w u i)
  have hm : ∀ x y : F, w x ≤ 1 → w y ≤ B → w (x * y) ≤ B := fun x y hx hy => by
    rw [map_mul]
    simpa using mul_le_mul' hx hy
  have hga : w (exists_integral_adjoint_separator D (u 0 / u 1) + exists_integral_adjoint_separator D (u 2 / u 3)) ≤ B := w.map_add_le (hom 0 1) (hom 2 3)
  have h_loc_20404 : ∀ x y : F, w x ≤ B → w y ≤ B → w (x * y) ≤ B ^ 2 := fun x y hx hy => by
    rw [map_mul, pow_two]
    exact mul_le_mul' hx hy
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ h_ne_143) h12) ?_) ?_
  · rw [map_mul, Valuation.map_neg, map_pow]
    calc _ ≤ 1 * (w 2 * B ^ 2) := mul_le_mul' (pow_le_one' (hb 2) 2) hC
      _ = _ := one_mul _
  · have hb01 : w (u 0 / u 3 * (u 1 / u 3) - u 2 / u 3) ≤ 1 :=
      w.map_sub_le (by rw [map_mul]; exact mul_le_one' (hb 0) (hb 1)) (hb 2)
    rw [map_mul, map_mul]
    calc _ ≤ w 2 * 1 * B ^ 2 := mul_le_mul' (mul_le_mul' le_rfl hb01) hle_122
      _ = _ := by rw [mul_one]
  · rw [map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul]
    calc _ ≤ 1 * B ^ 2 := by
          refine mul_le_mul' (hb 2) (w.map_sub_le (h_loc_20404 _ _ (hom 1 2) ?_) (h_loc_20404 _ _ hga ?_))
          · exact w.map_add_le (hm _ _ (hb 0) (hom 1 3)) (hm _ _ (hb 1) (hom 0 3))
          · exact w.map_add_le (hm _ _ (hb 0) (hom 0 1)) (hm _ _ (hb 2) hga)
      _ = _ := one_mul _

theorem log_deriv_div_of_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    exists_integral_adjoint_separator D (a / b) = exists_integral_adjoint_separator D a - exists_integral_adjoint_separator D b := by
  unfold w_arith.LevelSeven_1.exists_integral_adjoint_separator
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem weighted_log_deriv_difference {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (eva_108 : ∀ i, u i ≠ 0) :
    u 0 * (exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 1)) + u 2 * (exists_integral_adjoint_separator D (u 2) - exists_integral_adjoint_separator D (u 1)) +
      u 3 * (exists_integral_adjoint_separator D (u 3) - exists_integral_adjoint_separator D (u 1)) = 0 := by
  have hD : ∑ i, D (u i) = 0 := by rw [← map_sum, hsum, map_zero]
  have hw : ∀ i, D (u i) = u i * exists_integral_adjoint_separator D (u i) := fun i => by
    unfold w_arith.LevelSeven_1.exists_integral_adjoint_separator
    field_simp [eva_108 i]
  rw [Fin.sum_univ_four] at hsum hD
  rw [hw, hw, hw, hw] at hD
  linear_combination hD - exists_integral_adjoint_separator D (u 1) * hsum

theorem field_expression_sub_swap_last {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (eva_108 : ∀ i, u i ≠ 0) :
    differential_expression_1 D δ q u - differential_expression_1 D δ q (u ∘ Equiv.swap 2 3) =
      u 0 / u 2 ^ 2 * (transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) -
        (u 2 / u 3) ^ 2 * transfer_derivation_bounds D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) +
        u 2 / u 3 * exists_integral_adjoint_separator D (u 0 / u 1) * recursive_weight_bound D u) - 2 * exists_integral_adjoint_separator D (u 0 / u 1) * exists_integral_adjoint_separator D (u 1 / u 2) / u 3 := by
  have e0 : (u ∘ Equiv.swap 2 3) 0 = u 0 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (u ∘ Equiv.swap 2 3) 1 = u 1 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (u ∘ Equiv.swap 2 3) 2 = u 3 := by simp
  have spe_100 : (u ∘ Equiv.swap 2 3) 3 = u 2 := by simp
  have hE := weighted_log_deriv_difference D u hsum eva_108
  unfold differential_expression_1 w_arith.LevelSeven_1.recursive_weight_bound
  rw [e0, e1, e2, spe_100, log_deriv_div_of_ne_zero D (eva_108 1) (eva_108 3),
    log_deriv_div_of_ne_zero D (eva_108 1) (eva_108 2), log_deriv_div_of_ne_zero D (eva_108 0) (eva_108 1),
    log_deriv_div_of_ne_zero D (eva_108 2) (eva_108 3), log_deriv_div_of_ne_zero D (eva_108 3) (eva_108 2)]
  have h2 := eva_108 2
  have h3 := eva_108 3
  generalize transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) = X at *
  generalize transfer_derivation_bounds D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) = Y at *
  generalize exists_integral_adjoint_separator D (u 0) = a at *
  generalize exists_integral_adjoint_separator D (u 1) = b at *
  generalize exists_integral_adjoint_separator D (u 2) = c at *
  generalize exists_integral_adjoint_separator D (u 3) = d at *
  rw [← sub_eq_zero]
  have hz : -(a - b + (c - d)) * (u 0 * (a - b) + u 2 * (c - b) + u 3 * (d - b)) /
      (u 2 * u 3) = 0 := by rw [hE]; simp
  rw [← hz]
  field_simp
  ring

theorem log_deriv_ratio_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  unfold w_arith.LevelSeven_1.exists_integral_adjoint_separator
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem mul_log_deriv_cancel {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) (hx : x ≠ 0) : x * exists_integral_adjoint_separator D x = D x := by
  unfold w_arith.LevelSeven_1.exists_integral_adjoint_separator
  field_simp

theorem field_expression_sub_swap_middle {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) (hsum : ∑ i, v i = 0) (eva_108 : ∀ i, v i ≠ 0) :
    differential_expression_1 D δ q v - differential_expression_1 D δ q (v ∘ Equiv.swap 1 2) =
      v 0 / (v 1 ^ 2 * v 2 ^ 2) * (v 1 ^ 2 * transfer_derivation_bounds D δ q (v ∘ Equiv.swap 0 2) -
        v 2 ^ 2 * transfer_derivation_bounds D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) -
        v 1 * v 2 * exists_integral_adjoint_separator D (v 0 / v 3) * recursive_weight_bound D v) - 2 * exists_integral_adjoint_separator D (v 0 / v 3) * exists_integral_adjoint_separator D (v 2 / v 3) / v 1 := by
  have wed_100 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have hS : v 0 * exists_integral_adjoint_separator D (v 0) + v 1 * exists_integral_adjoint_separator D (v 1) + v 2 * exists_integral_adjoint_separator D (v 2) + v 3 * exists_integral_adjoint_separator D (v 3) = 0 := by
    rw [mul_log_deriv_cancel D _ (eva_108 0), mul_log_deriv_cancel D _ (eva_108 1),
      mul_log_deriv_cancel D _ (eva_108 2), mul_log_deriv_cancel D _ (eva_108 3), ← map_add, ← map_add,
      ← map_add, wed_100, map_zero]
  have e1 : transfer_derivation_bounds D δ q (v ∘ Equiv.swap 0 2) = gram_form_eq_quadratic_of_sum D δ q (-v 1 / v 3) (-v 0 / v 3) := by
    unfold w_arith.LevelSeven_1.transfer_derivation_bounds
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : transfer_derivation_bounds D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) =
      gram_form_eq_quadratic_of_sum D δ q (-v 2 / v 3) (-v 0 / v 3) := by
    unfold w_arith.LevelSeven_1.transfer_derivation_bounds
    simp [Equiv.swap_apply_of_ne_of_ne]
  have spe_100 : recursive_weight_bound D (v ∘ Equiv.swap 1 2) = exists_integral_adjoint_separator D (v 0 / v 2) + exists_integral_adjoint_separator D (v 1 / v 3) := by
    unfold w_arith.LevelSeven_1.recursive_weight_bound
    simp [Equiv.swap_apply_of_ne_of_ne]
  have finite_prime_condition_of_max_valuation_diff : (v ∘ Equiv.swap 1 2) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have integral_polynomial_hypothesis_of_aux_conditions : (v ∘ Equiv.swap 1 2) 1 = v 2 := by simp
  have eval_zero_combination_eq_sq : (v ∘ Equiv.swap 1 2) 2 = v 1 := by simp
  have h_loc_14860 : (v ∘ Equiv.swap 1 2) 3 = v 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  unfold differential_expression_1
  rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq, h_loc_14860]
  unfold w_arith.LevelSeven_1.recursive_weight_bound
  have form_nonneg_of_mem := eva_108 0
  have hn1 := eva_108 1
  have hn2 := eva_108 2
  have hn3 := eva_108 3
  rw [log_deriv_ratio_1 D _ _ hn1 hn3, log_deriv_ratio_1 D _ _ form_nonneg_of_mem hn1,
    log_deriv_ratio_1 D _ _ hn2 hn3, log_deriv_ratio_1 D _ _ form_nonneg_of_mem hn2,
    log_deriv_ratio_1 D _ _ form_nonneg_of_mem hn3]
  generalize gram_form_eq_quadratic_of_sum D δ q (-v 1 / v 3) (-v 0 / v 3) = f1
  generalize gram_form_eq_quadratic_of_sum D δ q (-v 2 / v 3) (-v 0 / v 3) = f2
  generalize exists_integral_adjoint_separator D (v 0) = a at hS ⊢
  generalize exists_integral_adjoint_separator D (v 1) = b at hS ⊢
  generalize exists_integral_adjoint_separator D (v 2) = c at hS ⊢
  generalize exists_integral_adjoint_separator D (v 3) = d at hS ⊢
  have hT : v 0 * a + v 1 * b + v 2 * c + v 3 * d - d * (v 0 + v 1 + v 2 + v 3) = 0 := by
    rw [hS, wed_100]
    ring
  linear_combination (norm := skip) ((a - d) - (b - d) + (c - d)) / (v 1 * v 2) * hT
  field_simp
  ring

theorem neg_log_deriv_eq_self {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : F) : exists_integral_adjoint_separator D (-a) = exists_integral_adjoint_separator D a := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem section_bound_of_log_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (B : Γ) (h_le_4113 : w (exists_integral_adjoint_separator D a) ≤ B) (h_loc_25128 : w (exists_integral_adjoint_separator D b) ≤ B) (hba : w (sec_103 D δ b a) ≤ B) :
    w (sec_103 D δ a b) ≤ B ∧ w (sec_103 D δ (-a) (-b)) ≤ B := by
  have hab := (valuation_sub_le_of_perm_fix_zero.automorphy_factor_bounds_and_skew_symmetry D w δ hap a 1 b ha one_ne_zero hb).2.2.2
  have hnb := (valuation_sub_le_of_perm_fix_zero.automorphy_factor_bounds_and_skew_symmetry D w δ hap a 1 (-b) ha one_ne_zero (neg_ne_zero.2 hb)).2.2.2
  obtain ⟨h1, h2, -, -⟩ :=
    valuation_sub_le_of_perm_fix_zero.automorphy_factor_bounds_and_skew_symmetry D w δ hap (-1) a (-b) (by norm_num) ha (neg_ne_zero.2 hb)
  obtain ⟨h3, h4, -, -⟩ :=
    valuation_sub_le_of_perm_fix_zero.automorphy_factor_bounds_and_skew_symmetry D w δ hap (-1) b a (by norm_num) hb ha
  rw [neg_log_deriv_eq_self, neg_one_mul] at h1
  rw [neg_log_deriv_eq_self] at h2
  rw [neg_one_mul] at h3
  refine ⟨by rw [hab, Valuation.map_neg]; exact hba, ?_⟩
  have hX : w (sec_103 D δ (-b) a) ≤ B := by
    have e : sec_103 D δ (-b) a =
        (sec_103 D δ (-b) a - sec_103 D δ (-1) a - sec_103 D δ b a) + sec_103 D δ (-1) a + sec_103 D δ b a := by ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (h3.trans h_le_4113) (h4.trans h_le_4113)) hba
  rw [hnb] at h1
  have e' : sec_103 D δ (-a) (-b) =
      (sec_103 D δ (-a) (-b) - sec_103 D δ (-1) (-b) - -sec_103 D δ (-b) a) + sec_103 D δ (-1) (-b) -
        sec_103 D δ (-b) a := by ring
  rw [e']
  exact Valuation.map_sub_le _ (Valuation.map_add_le _ (h1.trans h_loc_25128) (h2.trans h_loc_25128)) hX

theorem gram_bound_of_pair_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : QuadraticValuationEstimates w δ q) (g h : F)
    (hg : g ≠ 0) (hh' : h ≠ 0) (B : Γ) (hj : w (sec_103 D δ g h) ≤ B) (h_ne_zero_940 : w (exists_integral_adjoint_separator D g) ≤ B)
    (h_le_5712 : w (exists_integral_adjoint_separator D h) ≤ B) : w (gram_form_eq_quadratic_of_sum D δ q g h) ≤ B ^ 2 := by
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ (hfr.bound x) zero_le
  unfold gram_form_eq_quadratic_of_sum
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left' hj 2
  · rw [map_mul, map_pow]
    calc w (q g / g ^ 2) * w (exists_integral_adjoint_separator D h) ^ 2 ≤ 1 * B ^ 2 :=
          mul_le_mul' (hq g hg) (pow_le_pow_left' h_le_5712 2)
      _ = B ^ 2 := one_mul _
  · rw [map_mul, map_pow]
    calc w (q h / h ^ 2) * w (exists_integral_adjoint_separator D g) ^ 2 ≤ 1 * B ^ 2 :=
          mul_le_mul' (hq h hh') (pow_le_pow_left' h_ne_zero_940 2)
      _ = B ^ 2 := one_mul _
  · rw [map_mul, pow_two]; exact mul_le_mul' h_ne_zero_940 h_le_5712

theorem log_deriv_div_eq_sub_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    exists_integral_adjoint_separator D (a / b) = exists_integral_adjoint_separator D a - exists_integral_adjoint_separator D b := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c * b := ⟨a / b, (div_mul_cancel₀ a hb).symm⟩
  have hc : c ≠ 0 := left_ne_zero_of_mul ha
  rw [mul_div_cancel_right₀ c hb]
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem local_generator_ratio_estimate : LocalGeneratingSystemBounds → Val fun D v w δ q => w (v 3) = n746359 w v → ∀ B : Γ,
    (∀ i j, w (exists_integral_adjoint_separator D (v i / v j)) ≤ B) →
    w (sec_103 D δ (v 1 / v 3) (v 2 / v 3)) ≤ B → w (sec_103 D δ (v 0 / v 3) (v 2 / v 3)) ≤ B →
    w (sec_103 D δ (v 1 / v 3) (v 0 / v 3)) ≤ B →
    w (v 1 ^ 2 * transfer_derivation_bounds D δ q (v ∘ Equiv.swap 0 2) -
      v 2 ^ 2 * transfer_derivation_bounds D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) -
      v 1 * v 2 * exists_integral_adjoint_separator D (v 0 / v 3) * recursive_weight_bound D v) ≤ w 2 * (n746359 w v * B) ^ 2 := by
  intro hK K F _ _ _ _ _ D v wed_100 w δ q h2 hap hfr h3 B hom hj1 hj2 h_loc_7593
  have eva_108 : ∀ i, v i ≠ 0 := wed_100.ne
  set v' := (v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2 with hv'
  have e0 : v' 0 = v 1 := congrArg v (by decide)
  have e1 : v' 1 = v 2 := congrArg v (by decide)
  have e2 : v' 2 = v 0 := congrArg v (by decide)
  have spe_100 : v' 3 = v 3 := congrArg v (by decide)
  have hs' : Com_101 D v' := generic_fiber_relations_perm D _ (generic_fiber_relations_perm D v wed_100 _) _
  have hn' : n746359 w v' = n746359 w v := by rw [hv', quadruple_norm_perm, quadruple_norm_perm]
  have h_loc_24669 : w (v' 3) = n746359 w v' := by rw [spe_100, hn', h3]
  obtain ⟨-, hk⟩ := hK K F D v' hs' w δ q h2 hap hfr h_loc_24669
  have hH : transfer_derivation_bounds D δ q (v' ∘ Equiv.swap 0 1) = transfer_derivation_bounds D δ q (v ∘ Equiv.swap 0 2) := by
    unfold transfer_derivation_bounds
    simp [v', Equiv.swap_apply_def]
  have hg' : recursive_weight_bound D v' = exists_integral_adjoint_separator D (v 1 / v 2) + exists_integral_adjoint_separator D (v 0 / v 3) := by
    unfold recursive_weight_bound
    rw [e0, e1, e2, spe_100]
  have hg : recursive_weight_bound D v = exists_integral_adjoint_separator D (v 1 / v 2) + exists_integral_adjoint_separator D (v 0 / v 3) + 2 * exists_integral_adjoint_separator D (v 2 / v 1) := by
    unfold recursive_weight_bound
    simp only [log_deriv_div_eq_sub_5 D _ _ (eva_108 _) (eva_108 _)]
    ring
  rw [e0, e1, e2, spe_100, hH, hg'] at hk
  obtain ⟨h_arg_8204, h_arg_11555⟩ := section_bound_of_log_bounds D w δ hap (v 2 / v 3) (v 0 / v 3)
    (div_ne_zero (eva_108 2) (eva_108 3)) (div_ne_zero (eva_108 0) (eva_108 3)) B (hom 2 3) (hom 0 3) hj2
  have h_le_7260 : w (transfer_derivation_bounds D δ q v') ≤ B ^ 2 := by
    unfold transfer_derivation_bounds
    rw [e1, e2, spe_100, neg_div, neg_div]
    refine gram_bound_of_pair_bounds D w δ q hfr _ _ (neg_ne_zero.2 (div_ne_zero (eva_108 2) (eva_108 3)))
      (neg_ne_zero.2 (div_ne_zero (eva_108 0) (eva_108 3))) B h_arg_11555 ?_ ?_
    · rw [neg_log_deriv_eq_self]; exact hom 2 3
    · rw [neg_log_deriv_eq_self]; exact hom 0 3
  have h_loc_18471 : ∀ i, w (v i) ≤ n746359 w v := fun i => valuation_le_coordinate_bound w v i
  have h_loc_11426 : size D w δ (v 2 / v 3) (v 0 / v 3) ≤ B :=
    max_le h_arg_8204 (max_le (hom 2 3) (hom 0 3))
  have h_loc_20439 : size D w δ (v 1 / v 3) (v 0 / v 3) ≤ B :=
    max_le h_loc_7593 (max_le (hom 1 3) (hom 0 3))
  have hM : max (max (w (v 2) * size D w δ (v 2 / v 3) (v 0 / v 3))
      (w (v 1) * size D w δ (v 1 / v 3) (v 0 / v 3))) (w (v 3 * exists_integral_adjoint_separator D (v 0 / v 3))) ≤
      n746359 w v * B := by
    refine max_le (max_le (mul_le_mul' (h_loc_18471 2) h_loc_11426) (mul_le_mul' (h_loc_18471 1) h_loc_20439)) ?_
    rw [map_mul]
    exact mul_le_mul' (h_loc_18471 3) (hom 0 3)
  have hK' : w (v 2 ^ 2 * transfer_derivation_bounds D δ q v' + v 1 ^ 2 * transfer_derivation_bounds D δ q (v ∘ Equiv.swap 0 2) -
      v 1 * v 2 * exists_integral_adjoint_separator D (v 0 / v 3) * (exists_integral_adjoint_separator D (v 1 / v 2) + exists_integral_adjoint_separator D (v 0 / v 3))) ≤
      w 2 * (n746359 w v * B) ^ 2 :=
    hk.trans (mul_le_mul_right (pow_le_pow_left' hM 2) _)
  have hX : w (2 * v 2 ^ 2 * transfer_derivation_bounds D δ q v') ≤ w 2 * (n746359 w v * B) ^ 2 := by
    simp only [map_mul, map_pow, mul_pow, mul_assoc]
    exact mul_le_mul_right (mul_le_mul' (pow_le_pow_left' (h_loc_18471 2) 2) h_le_7260) _
  have hY : w (2 * v 1 * v 2 * exists_integral_adjoint_separator D (v 0 / v 3) * exists_integral_adjoint_separator D (v 2 / v 1)) ≤
      w 2 * (n746359 w v * B) ^ 2 := by
    have e : 2 * v 1 * v 2 * exists_integral_adjoint_separator D (v 0 / v 3) * exists_integral_adjoint_separator D (v 2 / v 1) =
        2 * ((v 1 * exists_integral_adjoint_separator D (v 0 / v 3)) * (v 2 * exists_integral_adjoint_separator D (v 2 / v 1))) := by ring
    rw [e, map_mul, map_mul, pow_two]
    refine mul_le_mul_right (mul_le_mul' ?_ ?_) _
    · rw [map_mul]; exact mul_le_mul' (h_loc_18471 1) (hom 0 3)
    · rw [map_mul]; exact mul_le_mul' (h_loc_18471 2) (hom 2 1)
  have hT : v 1 ^ 2 * transfer_derivation_bounds D δ q (v ∘ Equiv.swap 0 2) - v 2 ^ 2 * transfer_derivation_bounds D δ q v' -
      v 1 * v 2 * exists_integral_adjoint_separator D (v 0 / v 3) * recursive_weight_bound D v =
      (v 2 ^ 2 * transfer_derivation_bounds D δ q v' + v 1 ^ 2 * transfer_derivation_bounds D δ q (v ∘ Equiv.swap 0 2) -
        v 1 * v 2 * exists_integral_adjoint_separator D (v 0 / v 3) * (exists_integral_adjoint_separator D (v 1 / v 2) + exists_integral_adjoint_separator D (v 0 / v 3))) -
      2 * v 2 ^ 2 * transfer_derivation_bounds D δ q v' - 2 * v 1 * v 2 * exists_integral_adjoint_separator D (v 0 / v 3) * exists_integral_adjoint_separator D (v 2 / v 1) := by
    rw [hg]; ring
  rw [hT]
  exact Valuation.map_sub_le _ (Valuation.map_sub_le _ hK' hX) hY

theorem automorphy_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g k : F) : sec_103 D δ k g = -sec_103 D δ g k := by
  unfold sec_103 symbol
  rw [mul_comm k g]
  ring

theorem automorphy_self_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : sec_103 D δ g g = 0 := by
  unfold sec_103 symbol
  simp

theorem swapped_section_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g k : F) (B : Γ)
    (h : w (sec_103 D δ g k) ≤ B) : w (sec_103 D δ k g) ≤ B := by
  rw [automorphy_swap, Valuation.map_neg]
  exact h

theorem factor_mul_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (g g' k : F)
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (sec_103 D δ g k) ≤ B)
    (h2 : w (sec_103 D δ g' k) ≤ B) (hk' : w (exists_integral_adjoint_separator D k) ≤ B) : w (sec_103 D δ (g * g') k) ≤ B := by
  have hA := (automorphy_factor_bounds_and_skew_symmetry D w δ hap g g' k hg hg' hk).1
  have e : sec_103 D δ (g * g') k =
      (sec_103 D δ (g * g') k - sec_103 D δ g k - sec_103 D δ g' k) + sec_103 D δ g k + sec_103 D δ g' k := by ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le (hA.trans hk') h1)) h2)

theorem automorphy_bound_of_pair_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (sec_103 D δ g k) ≤ B) (hk' : w (exists_integral_adjoint_separator D k) ≤ B) :
    w (sec_103 D δ g⁻¹ k) ≤ B := by
  obtain ⟨hA, -, h_loc_12961, -⟩ := automorphy_factor_bounds_and_skew_symmetry D w δ hap g g⁻¹ k hg (inv_ne_zero hg) hk
  rw [mul_inv_cancel₀ hg] at hA
  have e : sec_103 D δ g⁻¹ k =
      sec_103 D δ 1 k - sec_103 D δ g k - (sec_103 D δ 1 k - sec_103 D δ g k - sec_103 D δ g⁻¹ k) := by ring
  rw [e]
  exact le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
    (max_le (h_loc_12961.trans hk') h1)) (hA.trans hk'))

theorem factor_log_deriv_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (sec_103 D δ g k) ≤ B) (hk' : w (exists_integral_adjoint_separator D k) ≤ B) :
    w (sec_103 D δ (-g) k) ≤ B := by
  have h := (automorphy_factor_bounds_and_skew_symmetry D w δ hap (-1) g k (neg_ne_zero.2 one_ne_zero) hg hk).2.1
  rw [neg_eq_neg_one_mul g]
  exact factor_mul_bound D w δ hap (-1) g k (neg_ne_zero.2 one_ne_zero) hg hk B (h.trans hk')
    h1 hk'

theorem log_deriv_invariant_under_neg {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.map_neg, neg_div_neg_eq]

theorem quadratic_ratio_le_one {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F)
    (hq : QuadraticValuationEstimates w δ q) (g : F) (hg : g ≠ 0) : w (q g / g ^ 2) ≤ 1 := by
  have h0 : w g ^ 2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff w).2 hg)
  rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 h0)]
  exact hq.bound g

theorem gram_estimate_of_pair_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : QuadraticValuationEstimates w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (B : Γ) (hj : w (sec_103 D δ g h) ≤ B) (h_ne_zero_940 : w (exists_integral_adjoint_separator D g) ≤ B)
    (h_le_5712 : w (exists_integral_adjoint_separator D h) ≤ B) : w (gram_form_eq_quadratic_of_sum D δ q g h) ≤ B ^ 2 := by
  unfold gram_form_eq_quadratic_of_sum
  have t1 : w (sec_103 D δ g h ^ 2) ≤ B ^ 2 := by rw [map_pow]; exact pow_le_pow_left' hj 2
  have t2 : w (q g / g ^ 2 * exists_integral_adjoint_separator D h ^ 2) ≤ B ^ 2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul' (quadratic_ratio_le_one w δ q hq g hg) (pow_le_pow_left' h_le_5712 2)).trans_eq
      (one_mul _)
  have matrix_submodule_bound_combined : w (q h / h ^ 2 * exists_integral_adjoint_separator D g ^ 2) ≤ B ^ 2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul' (quadratic_ratio_le_one w δ q hq h hh) (pow_le_pow_left' h_ne_zero_940 2)).trans_eq
      (one_mul _)
  have integral_base_of_positive_level : w (exists_integral_adjoint_separator D g * exists_integral_adjoint_separator D h) ≤ B ^ 2 := by
    rw [map_mul, sq]; exact mul_le_mul' h_ne_zero_940 h_le_5712
  exact le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le (le_trans (Valuation.map_add _ _ _) (max_le t1 t2)) matrix_submodule_bound_combined)) integral_base_of_positive_level)

theorem pair_log_deriv_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0)
    (B : Γ) (hom : ∀ i j, w (exists_integral_adjoint_separator D (u i / u j)) ≤ B) (hj1 : w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) ≤ B)
    (hj2 : w (sec_103 D δ (u 0 / u 3) (u 2 / u 3)) ≤ B) (h_loc_7593 : w (sec_103 D δ (u 1 / u 3) (u 0 / u 3)) ≤ B)
    (a b c : Fin 4) : w (sec_103 D δ (u a / u c) (u b / u c)) ≤ B ∧
      ∀ q : F → F, QuadraticValuationEstimates w δ q → w (gram_form_eq_quadratic_of_sum D δ q (-u a / u c) (-u b / u c)) ≤ B ^ 2 := by
  have h3 : u 3 ≠ 0 := eva_108 3
  have h_mem_2113 : ∀ i, u i / u 3 ≠ 0 := fun i => div_ne_zero (eva_108 i) h3
  have hX : ∀ i j, w (sec_103 D δ (u i / u 3) (u j / u 3)) ≤ B := by
    have h_loc_14523 : u 3 / u 3 = 1 := div_self h3
    have bounded_field_representation_one : ∀ j, w (sec_103 D δ 1 (u j / u 3)) ≤ B := fun j =>
      ((automorphy_factor_bounds_and_skew_symmetry D w δ hap 1 1 (u j / u 3) one_ne_zero one_ne_zero
        (h_mem_2113 j)).2.2.1).trans (hom j 3)
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | (rw [automorphy_self_eq_zero, Valuation.map_zero]; exact zero_le)
      | exact hj1 | exact hj2 | exact h_loc_7593
      | exact swapped_section_bound D w δ _ _ B hj1
      | exact swapped_section_bound D w δ _ _ B hj2
      | exact swapped_section_bound D w δ _ _ B h_loc_7593
      | (simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at *
         first
         | (rw [h_loc_14523]; exact bounded_field_representation_one _)
         | (rw [h_loc_14523]; exact swapped_section_bound D w δ _ _ B (bounded_field_representation_one _)))
  have hr : ∀ a c, u a / u c = u a / u 3 * (u c / u 3)⁻¹ := fun a c => by
    have := eva_108 a; have := eva_108 c; field_simp
  have hL : ∀ k : F, k ≠ 0 → w (exists_integral_adjoint_separator D k) ≤ B → (∀ i, w (sec_103 D δ (u i / u 3) k) ≤ B) →
      ∀ a c, w (sec_103 D δ (u a / u c) k) ≤ B := by
    intro k hk h_loc_2816 hik a c
    rw [hr a c]
    exact factor_mul_bound D w δ hap _ _ k (h_mem_2113 a) (inv_ne_zero (h_mem_2113 c)) hk B (hik a)
      (automorphy_bound_of_pair_bounds D w δ hap _ k (h_mem_2113 c) hk B (hik c) h_loc_2816) h_loc_2816
  have blo_104 : ∀ a b c, w (sec_103 D δ (u a / u c) (u b / u c)) ≤ B := by
    intro a b c
    refine hL _ (div_ne_zero (eva_108 b) (eva_108 c)) (hom b c) (fun i => ?_) a c
    exact swapped_section_bound D w δ _ _ B
      (hL _ (h_mem_2113 i) (hom i 3) (fun j => hX j i) b c)
  refine ⟨blo_104 a b c, fun q hq => ?_⟩
  have hx : u a / u c ≠ 0 := div_ne_zero (eva_108 a) (eva_108 c)
  have hy : u b / u c ≠ 0 := div_ne_zero (eva_108 b) (eva_108 c)
  rw [neg_div, neg_div]
  refine gram_estimate_of_pair_bounds D w δ q hq _ _ (neg_ne_zero.2 hx) (neg_ne_zero.2 hy) B ?_
    (by rw [log_deriv_invariant_under_neg]; exact hom a c) (by rw [log_deriv_invariant_under_neg]; exact hom b c)
  have hxy : w (sec_103 D δ (-(u a / u c)) (u b / u c)) ≤ B :=
    factor_log_deriv_bound D w δ hap _ _ hx hy B (blo_104 a b c) (hom b c)
  have hyx : w (sec_103 D δ (-(u b / u c)) (-(u a / u c))) ≤ B :=
    factor_log_deriv_bound D w δ hap _ _ hy (neg_ne_zero.2 hx) B (swapped_section_bound D w δ _ _ B hxy)
      (by rw [log_deriv_invariant_under_neg]; exact hom a c)
  exact swapped_section_bound D w δ _ _ B hyx

theorem first_pair_product_minimal {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) (i j : Fin 4) (hij : i ≠ j) :
    w (u 0) * w (u 1) ≤ w (u i) * w (u j) := by
  have ha := valuation_le_coordinate_bound w u 0
  have hb := valuation_le_coordinate_bound w u 1
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h2, h3]
       first
        | exact le_rfl
        | exact (mul_comm _ _).le
        | exact mul_le_mul_right hb _
        | exact (mul_le_mul_right hb _).trans (mul_comm _ _).le
        | exact mul_le_mul_left ha _
        | exact (mul_le_mul_left ha _).trans (mul_comm _ _).le
        | exact mul_le_mul' ha hb)

theorem finite_valuation_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0) (h2 : w (u 2) = n746359 w u)
    (h3 : w (u 3) = n746359 w u) :
    differential_valuation_weight D w δ u ^ 7 * (w (u 0) * w (u 1)) ≤
      max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) * n746359 w u ^ 2 := by
  set M := max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) with hM
  set N := n746359 w u with hN
  have lie_103 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (eva_108 2)
  have h_lt_359 : 0 < N := zero_lt_iff.mpr lie_103
  have height_bound_prod : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  have hom : ∀ c : Fin 4 × Fin 4,
      w (exists_integral_adjoint_separator D (u c.1 / u c.2)) ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      have : exists_integral_adjoint_separator D (u i / u i) = 0 := by
        rw [div_self (eva_108 i)]; unfold w_arith.LevelSeven_1.exists_integral_adjoint_separator; simp
      rw [this, map_zero, zero_pow (by norm_num), zero_mul]
      exact zero_le
    · have hpp : pp D w u i j ≤ M :=
        le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
          (Finset.mem_univ (i, j))) (le_max_left _ _)
      unfold w_arith.LevelSeven_1.pp at hpp
      rw [div_le_iff₀ (pow_pos h_lt_359 2), map_mul, map_mul, map_pow] at hpp
      calc w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 * (w (u 0) * w (u 1))
          ≤ w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 * (w (u i) * w (u j)) :=
            mul_le_mul_right (first_pair_product_minimal w u h2 h3 i j hij) _
        _ = w (u i) * w (u j) * w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 := mul_comm _ _
        _ ≤ M * N ^ 2 := hpp
  have hjk : ∀ k : Fin 4, w (sec_103 D δ ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro k
    have hj : jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k) ≤ M :=
      le_trans (Finset.le_sup (f := fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k))
        (le_max_right _ _)
    unfold w_arith.LevelSeven_1.jacobian_matrix_identity at hj
    have hpc : ∏ i, (u ∘ Equiv.swap 0 k) i = ∏ i, u i := Equiv.prod_comp (Equiv.swap 0 k) u
    rw [quadruple_norm_perm, ← hN, hpc, div_le_iff₀ (pow_pos h_lt_359 4), map_mul, map_pow, height_bound_prod] at hj
    rw [← mul_le_mul_iff_left₀ (pow_pos h_lt_359 2)]
    convert hj using 1
    · ac_rfl
    · rw [mul_assoc, ← pow_add]
  have matrix_comparison_of_local_data := hjk 0
  have val_151 := hjk 1
  have valuation_condition_of_analytic_hypotheses := hjk 2
  simp only [Equiv.swap_self, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.swap_apply_def]
    at matrix_comparison_of_local_data val_151 valuation_condition_of_analytic_hypotheses
  simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true] at matrix_comparison_of_local_data val_151 valuation_condition_of_analytic_hypotheses
  unfold differential_valuation_weight
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => w (exists_integral_adjoint_separator D (u c.1 / u c.2)))
  rw [hc]
  have key : ∀ x y : Γ, x ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 →
      y ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 → max x y ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro x y hx hy
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  exact key _ _ (hom c) (key _ _ matrix_comparison_of_local_data (key _ _ val_151 valuation_condition_of_analytic_hypotheses))

theorem maximal_pair_normalization {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0) (h2 : w (u 2) = n746359 w u)
    (h3 : w (u 3) = n746359 w u) (X : F)
    (hX : w X ≤ w 2 * (w (u 0) * differential_valuation_weight D w δ u ^ 2 / n746359 w u ^ 2)) :
    exists_fixed_tripotent_of_idempotent w u X ≤ w 2 ^ 49 *
      max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  set M := max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) with hM
  have hB := finite_valuation_power_bound D w δ u eva_108 h2 h3
  rw [← hM] at hB
  set N := n746359 w u with hN
  set coordinate_scale_bound := differential_valuation_weight D w δ u with h_loc_12674
  have lie_103 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (eva_108 2)
  have h_lt_359 : 0 < N := zero_lt_iff.mpr lie_103
  have ha0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (eva_108 0)
  have hap : 0 < w (u 0) := zero_lt_iff.mpr ha0
  have height_bound_prod : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  have key : w (∏ i, u i) ^ 2 * w X ^ 7 / w (u 0) ≤ w 2 ^ 7 * M ^ 2 := by
    rw [div_le_iff₀ hap, height_bound_prod]
    calc (w (u 0) * w (u 1) * N ^ 2) ^ 2 * w X ^ 7
        ≤ (w (u 0) * w (u 1) * N ^ 2) ^ 2 * (w 2 * (w (u 0) * coordinate_scale_bound ^ 2 / N ^ 2)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left' hX 7) _
      _ = w 2 ^ 7 * w (u 0) * (coordinate_scale_bound ^ 7 * (w (u 0) * w (u 1))) ^ 2 * (w (u 0) ^ 6 / N ^ 10) := by
          field_simp
      _ ≤ w 2 ^ 7 * w (u 0) * (M * N ^ 2) ^ 2 * (w (u 0) ^ 6 / N ^ 10) :=
          mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' hB 2) _) _
      _ = w 2 ^ 7 * M ^ 2 * w (u 0) * (w (u 0) ^ 6 / N ^ 6) := by field_simp
      _ ≤ w 2 ^ 7 * M ^ 2 * w (u 0) * 1 :=
          mul_le_mul_right ((div_le_one₀ (pow_pos h_lt_359 6)).mpr (pow_le_pow_left' (valuation_le_coordinate_bound w u 0) 6)) _
      _ = w 2 ^ 7 * M ^ 2 * w (u 0) := mul_one _
  unfold exists_fixed_tripotent_of_idempotent
  simp only [map_div₀, map_mul, map_pow]
  calc _ ≤ (w 2 ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' key 7
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem weighted_pair_le_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0) (i j : Fin 4) :
    w (u i) * w (u j) * w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 ≤
      max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) * n746359 w u ^ 2 := by
  have hN : 0 < n746359 w u :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (eva_108 0))) (valuation_le_coordinate_bound w u 0)
  have hpp : pp D w u i j ≤
      max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) :=
    le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))) (le_max_left _ _)
  unfold w_arith.LevelSeven_1.pp at hpp
  rwa [div_le_iff₀ (pow_pos hN 2), map_mul, map_mul, map_pow] at hpp

theorem maximal_pair_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0) (h2 : w (u 2) = n746359 w u)
    (h3 : w (u 3) = n746359 w u) (a b : Fin 4) (ha : a = 1 ∨ w (u a) = n746359 w u)
    (hb : w (u b) = n746359 w u) (X : F)
    (hX : w X ≤ w 2 * (w (exists_integral_adjoint_separator D (u 0 / u a)) * w (exists_integral_adjoint_separator D (u a / u b)) / n746359 w u)) :
    exists_fixed_tripotent_of_idempotent w u X ≤ w 2 ^ 49 *
      max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have h_mem_956 : w (u 1) ≤ w (u a) := by
    rcases ha with rfl | ha
    · exact le_rfl
    · rw [ha]; exact valuation_le_coordinate_bound w u 1
  have h1 := weighted_pair_le_max D w δ u eva_108 0 a
  have h2' := weighted_pair_le_max D w δ u eva_108 a b
  rw [hb] at h2'
  set M := max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) with hM
  set N := n746359 w u with hN
  have lie_103 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (eva_108 2)
  have h_lt_359 : 0 < N := zero_lt_iff.mpr lie_103
  have h_diff : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (eva_108 0)
  have h_mem_666 : 0 < w (u 0) := zero_lt_iff.mpr h_diff
  have h_ne_zero_861 : w (u a) ≠ 0 := (Valuation.ne_zero_iff w).mpr (eva_108 a)
  have h_loc_15843 : 0 < w (u a) := zero_lt_iff.mpr h_ne_zero_861
  have height_bound_prod : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  set finite_witnesses_for_derivation_defect_drop := w (exists_integral_adjoint_separator D (u 0 / u a)) with h_loc_15053
  set analytic_subfield_condition := w (exists_integral_adjoint_separator D (u a / u b)) with h_loc_2182
  set Z := w (u 0) with int_109
  set Y := w (u 1) with hY
  set A := w (u a) with hA
  have key : w (∏ i, u i) ^ 2 * w X ^ 7 / Z ≤ w 2 ^ 7 * M ^ 2 := by
    rw [div_le_iff₀ h_mem_666, height_bound_prod]
    calc (Z * Y * N ^ 2) ^ 2 * w X ^ 7
        ≤ (Z * Y * N ^ 2) ^ 2 * (w 2 * (finite_witnesses_for_derivation_defect_drop * analytic_subfield_condition / N)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left' hX 7) _
      _ = w 2 ^ 7 * Z * ((Z * A * finite_witnesses_for_derivation_defect_drop ^ 7) * (A * N * analytic_subfield_condition ^ 7)) * (Y ^ 2 / (A ^ 2 * N ^ 4)) := by
          field_simp
      _ ≤ w 2 ^ 7 * Z * ((M * N ^ 2) * (M * N ^ 2)) * (Y ^ 2 / (A ^ 2 * N ^ 4)) :=
          mul_le_mul_left (mul_le_mul_right (mul_le_mul' h1 h2') _) _
      _ = w 2 ^ 7 * M ^ 2 * Z * (Y ^ 2 / A ^ 2) := by field_simp
      _ ≤ w 2 ^ 7 * M ^ 2 * Z * 1 :=
          mul_le_mul_right ((div_le_one₀ (pow_pos h_loc_15843 2)).mpr (pow_le_pow_left' h_mem_956 2)) _
      _ = w 2 ^ 7 * M ^ 2 * Z := mul_one _
  unfold exists_fixed_tripotent_of_idempotent
  simp only [map_div₀, map_mul, map_pow]
  calc _ ≤ (w 2 ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' key 7
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]

end valuation_sub_le_of_perm_fix_zero

theorem weighted_valuation_mono {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F)
    (h : w X ≤ w Y) : exists_fixed_tripotent_of_idempotent w u X ≤ exists_fixed_tripotent_of_idempotent w u Y := by
  unfold exists_fixed_tripotent_of_idempotent
  apply pow_le_pow_left'
  simp only [map_mul, map_pow, div_eq_mul_inv]
  exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _

theorem weighted_valuation_add_le_max_1 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) :
    exists_fixed_tripotent_of_idempotent w u (X - Y) ≤ max (exists_fixed_tripotent_of_idempotent w u X) (exists_fixed_tripotent_of_idempotent w u Y) := by
  rcases le_total (w X) (w Y) with h | h
  · refine le_max_of_le_right (weighted_valuation_mono w u _ _ ((w.map_sub X Y).trans ?_))
    exact max_le h le_rfl
  · refine le_max_of_le_left (weighted_valuation_mono w u _ _ ((w.map_sub X Y).trans ?_))
    exact max_le le_rfl h

theorem log_deriv_div_le_family_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) :
    w (exists_integral_adjoint_separator D (u i / u j)) ≤ differential_valuation_weight D w δ u :=
  le_max_of_le_left (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (exists_integral_adjoint_separator D (u c.1 / u c.2)))
    (Finset.mem_univ (i, j)))

theorem dyadic_factor_estimate (hA : NaturalScalarFamilyCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q)
    (hu2 : w (u 2) = n746359 w u) (hu3 : w (u 3) = n746359 w u) (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0)
    (mem_base_of_mem_dvr_localizations : τ 1 = 1 ∨ w (u (τ 1)) = n746359 w u) (height_pair_one : w (u (τ 2)) = n746359 w u)
    (height_affine_pair_le : w (u (τ 3)) = n746359 w u) :
    exists_fixed_tripotent_of_idempotent w u (differential_expression_1 D δ q (u ∘ τ) - differential_expression_1 D δ q ((u ∘ τ) ∘ Equiv.swap 2 3)) ≤
      w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have wed_100 : Com_101 D (u ∘ τ) := generic_fiber_relations_perm D u hu τ
  have h_loc_21909 : n746359 w (u ∘ τ) = n746359 w u := quadruple_norm_perm w u τ
  have hom : ∀ i j, w (exists_integral_adjoint_separator D ((u ∘ τ) i / (u ∘ τ) j)) ≤ differential_valuation_weight D w δ u :=
    fun i j => log_deriv_div_le_family_bound D w δ u (τ i) (τ j)
  have blo_104 := valuation_sub_le_of_perm_fix_zero.pair_log_deriv_estimate D w δ hap u hu.ne (differential_valuation_weight D w δ u)
    (log_deriv_div_le_family_bound D w δ u) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hj1 : w (sec_103 D δ ((u ∘ τ) 1 / (u ∘ τ) 3) ((u ∘ τ) 2 / (u ∘ τ) 3)) ≤ differential_valuation_weight D w δ u :=
    (blo_104 (τ 1) (τ 2) (τ 3)).1
  have hj2 : w (sec_103 D δ ((u ∘ τ) 0 / (u ∘ τ) 3) ((u ∘ τ) 2 / (u ∘ τ) 3)) ≤ differential_valuation_weight D w δ u :=
    (blo_104 (τ 0) (τ 2) (τ 3)).1
  have h_loc_7593 : w (sec_103 D δ ((u ∘ τ) 1 / (u ∘ τ) 3) ((u ∘ τ) 0 / (u ∘ τ) 3)) ≤ differential_valuation_weight D w δ u :=
    (blo_104 (τ 1) (τ 0) (τ 3)).1
  have h_le_6051 : w ((u ∘ τ) 3) = n746359 w (u ∘ τ) := by rw [h_loc_21909]; exact height_affine_pair_le
  have hC := valuation_sub_le_of_perm_fix_zero.ratio_bounds_of_radial_contraction hA.2.1 K F D (u ∘ τ) wed_100 w δ q h2 hap hfr _ hom hj1 hj2 h_loc_7593
  obtain ⟨h_arg_133, h_arg_10090⟩ := valuation_sub_le_of_perm_fix_zero.ratio_bounds_of_local_generators hA.2.2.1 K F D (u ∘ τ) wed_100 w δ q h2 hap hfr h_le_6051
    _ hom hj1 hj2 h_loc_7593
  have hle_122 : w (transfer_derivation_bounds D δ q ((u ∘ τ) ∘ Equiv.swap 0 2)) ≤ differential_valuation_weight D w δ u ^ 2 :=
    (blo_104 (τ 1) (τ 0) (τ 3)).2 q hfr
  have hKx := valuation_sub_le_of_perm_fix_zero.ratio_bound_of_last_max D w (u ∘ τ) _ _ _ _ _ wed_100.eq wed_100.ne h_le_6051 hom hle_122 hC h_arg_133 h_arg_10090
  rw [valuation_sub_le_of_perm_fix_zero.field_expression_sub_swap_last D δ q (u ∘ τ) wed_100.eq wed_100.ne]
  have form_nonneg_of_mem : n746359 w u ≠ 0 := by rw [← hu2]; exact (Valuation.ne_zero_iff w).2 (hu.ne 2)
  refine (weighted_valuation_add_le_max_1 w u _ _).trans (max_le ?_ ?_)
  · apply valuation_sub_le_of_perm_fix_zero.maximal_pair_normalization D w δ u hu.ne hu2 hu3
    show w (u (τ 0) / u (τ 2) ^ 2 * _) ≤ _
    rw [hτ, map_mul, map_div₀, map_pow, height_pair_one]
    calc w (u 0) / n746359 w u ^ 2 * w _ ≤ w (u 0) / n746359 w u ^ 2 * (w 2 * differential_valuation_weight D w δ u ^ 2) :=
          mul_le_mul_right hKx _
      _ = _ := by simp only [div_eq_mul_inv]; ac_rfl
  · apply valuation_sub_le_of_perm_fix_zero.maximal_pair_estimate D w δ u hu.ne hu2 hu3 (τ 1) (τ 2) mem_base_of_mem_dvr_localizations height_pair_one
    show w (2 * exists_integral_adjoint_separator D (u (τ 0) / u (τ 1)) * exists_integral_adjoint_separator D (u (τ 1) / u (τ 2)) / u (τ 3)) ≤ _
    rw [hτ, map_div₀, map_mul, map_mul, height_affine_pair_le, mul_assoc, mul_div_assoc]

theorem parametric_fiber_bound (hA : NaturalScalarFamilyCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q)
    (hu2 : w (u 2) = n746359 w u) (hu3 : w (u 3) = n746359 w u) (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0)
    (mem_base_of_mem_dvr_localizations : w (u (τ 1)) = n746359 w u) (height_pair_one : w (u (τ 2)) = n746359 w u) (height_affine_pair_le : w (u (τ 3)) = n746359 w u) :
    exists_fixed_tripotent_of_idempotent w u (differential_expression_1 D δ q (u ∘ τ) - differential_expression_1 D δ q ((u ∘ τ) ∘ Equiv.swap 1 2)) ≤
      w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have wed_100 : Com_101 D (u ∘ τ) := generic_fiber_relations_perm D u hu τ
  have h_loc_21909 : n746359 w (u ∘ τ) = n746359 w u := quadruple_norm_perm w u τ
  have hom : ∀ i j, w (exists_integral_adjoint_separator D ((u ∘ τ) i / (u ∘ τ) j)) ≤ differential_valuation_weight D w δ u :=
    fun i j => log_deriv_div_le_family_bound D w δ u (τ i) (τ j)
  have blo_104 := valuation_sub_le_of_perm_fix_zero.pair_log_deriv_estimate D w δ hap u hu.ne (differential_valuation_weight D w δ u)
    (log_deriv_div_le_family_bound D w δ u) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have h_le_6051 : w ((u ∘ τ) 3) = n746359 w (u ∘ τ) := by rw [h_loc_21909]; exact height_affine_pair_le
  have hR := valuation_sub_le_of_perm_fix_zero.local_generator_ratio_estimate hA.2.2.1 K F D (u ∘ τ) wed_100 w δ q h2 hap hfr h_le_6051 _ hom
    (blo_104 (τ 1) (τ 2) (τ 3)).1 (blo_104 (τ 0) (τ 2) (τ 3)).1 (blo_104 (τ 1) (τ 0) (τ 3)).1
  rw [h_loc_21909] at hR
  rw [valuation_sub_le_of_perm_fix_zero.field_expression_sub_swap_middle D δ q (u ∘ τ) wed_100.eq wed_100.ne]
  have form_nonneg_of_mem : n746359 w u ≠ 0 := by rw [← hu2]; exact (Valuation.ne_zero_iff w).2 (hu.ne 2)
  refine (weighted_valuation_add_le_max_1 w u _ _).trans (max_le ?_ ?_)
  · apply valuation_sub_le_of_perm_fix_zero.maximal_pair_normalization D w δ u hu.ne hu2 hu3
    show w (u (τ 0) / (u (τ 1) ^ 2 * u (τ 2) ^ 2) * _) ≤ _
    rw [hτ, map_mul, map_div₀, map_mul, map_pow, map_pow, mem_base_of_mem_dvr_localizations, height_pair_one]
    calc w (u 0) / (n746359 w u ^ 2 * n746359 w u ^ 2) * w _ ≤
          w (u 0) / (n746359 w u ^ 2 * n746359 w u ^ 2) * (w 2 * (n746359 w u * differential_valuation_weight D w δ u) ^ 2) :=
          mul_le_mul_right hR _
      _ = _ := by
        rw [mul_pow]
        field_simp
  · apply valuation_sub_le_of_perm_fix_zero.maximal_pair_estimate D w δ u hu.ne hu2 hu3 (τ 3) (τ 2) (Or.inr height_affine_pair_le) height_pair_one
    show w (2 * exists_integral_adjoint_separator D (u (τ 0) / u (τ 3)) * exists_integral_adjoint_separator D (u (τ 2) / u (τ 3)) / u (τ 1)) ≤ _
    rw [hτ, map_div₀, map_mul, map_mul, mem_base_of_mem_dvr_localizations, ← inv_div (u (τ 2)) (u (τ 3)), log_deriv_inv_eq_neg_log_deriv,
      Valuation.map_neg, mul_assoc, mul_div_assoc]

theorem weighted_valuation_add_le_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) :
    exists_fixed_tripotent_of_idempotent w u (X + Y) ≤ max (exists_fixed_tripotent_of_idempotent w u X) (exists_fixed_tripotent_of_idempotent w u Y) := by
  have h := weighted_valuation_add_le_max_1 w u X (-Y)
  rw [sub_neg_eq_add] at h
  exact h.trans (max_le_max le_rfl (weighted_valuation_mono w u _ _ (by rw [Valuation.map_neg])))

theorem perm_fix_zero_swap_products : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
    σ = 1 ∨ σ = 1 * Equiv.swap 2 3 ∨ σ = 1 * Equiv.swap 1 2 ∨
      σ = 1 * Equiv.swap 2 3 * Equiv.swap 1 2 ∨ σ = 1 * Equiv.swap 1 2 * Equiv.swap 2 3 ∨
      σ = 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 1 2 := by
  decide

theorem fin_four_ne_zero_cases : ∀ j : Fin 4, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3 := by
  decide

theorem parametric_fiber_estimate (hA : NaturalScalarFamilyCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q)
    (hu1 : w (u 1) = n746359 w u) (hu2 : w (u 2) = n746359 w u) (hu3 : w (u 3) = n746359 w u)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) :
    exists_fixed_tripotent_of_idempotent w u (differential_expression_1 D δ q u - differential_expression_1 D δ q (u ∘ σ)) ≤ w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have h_loc_15676 : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → ∀ i : Fin 4, i ≠ 0 → w (u (τ i)) = n746359 w u := by
    intro τ hτ i hi
    have h0 : τ i ≠ 0 := fun h => hi (τ.injective (h.trans hτ.symm))
    rcases fin_four_ne_zero_cases _ h0 with h | h | h <;> rw [h]
    · exact hu1
    · exact hu2
    · exact hu3
  have ext : ∀ τ s : Equiv.Perm (Fin 4), τ 0 = 0 → (s = Equiv.swap 2 3 ∨ s = Equiv.swap 1 2) →
      exists_fixed_tripotent_of_idempotent w u (differential_expression_1 D δ q u - differential_expression_1 D δ q (u ∘ τ)) ≤ w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) ^ 14 →
      exists_fixed_tripotent_of_idempotent w u (differential_expression_1 D δ q u - differential_expression_1 D δ q (u ∘ ⇑(τ * s))) ≤ w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
    intro τ s hτ hs hP
    have e : differential_expression_1 D δ q u - differential_expression_1 D δ q (u ∘ ⇑(τ * s)) =
        (differential_expression_1 D δ q u - differential_expression_1 D δ q (u ∘ τ)) +
          (differential_expression_1 D δ q (u ∘ τ) - differential_expression_1 D δ q ((u ∘ τ) ∘ s)) := by
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc]
      ring
    rw [e]
    refine (weighted_valuation_add_le_max w u _ _).trans (max_le hP ?_)
    rcases hs with rfl | rfl
    · exact dyadic_factor_estimate hA D u hu w δ q h2 hap hfr hu2 hu3 τ hτ
        (Or.inr (h_loc_15676 τ hτ 1 (by decide))) (h_loc_15676 τ hτ 2 (by decide)) (h_loc_15676 τ hτ 3 (by decide))
    · exact parametric_fiber_bound hA D u hu w δ q h2 hap hfr hu2 hu3 τ hτ
        (h_loc_15676 τ hτ 1 (by decide)) (h_loc_15676 τ hτ 2 (by decide)) (h_loc_15676 τ hτ 3 (by decide))
  have scaled_corrections_mem_valuation_subring : exists_fixed_tripotent_of_idempotent w u (differential_expression_1 D δ q u - differential_expression_1 D δ q (u ∘ ⇑(1 : Equiv.Perm (Fin 4)))) ≤
      w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
    have e1 : (u ∘ ⇑(1 : Equiv.Perm (Fin 4))) = u := rfl
    rw [e1, sub_self, valuation_transform_zero]
    exact zero_le
  have A1 := ext 1 (Equiv.swap 2 3) rfl (Or.inl rfl) scaled_corrections_mem_valuation_subring
  have A2 := ext 1 (Equiv.swap 1 2) rfl (Or.inr rfl) scaled_corrections_mem_valuation_subring
  have root_pairing_trichotomy_2 := ext _ (Equiv.swap 1 2) (by decide) (Or.inr rfl) A1
  have derivative_independence := ext _ (Equiv.swap 2 3) (by decide) (Or.inl rfl) A2
  have differential_independence_3 := ext _ (Equiv.swap 1 2) (by decide) (Or.inr rfl) derivative_independence
  rcases perm_fix_zero_swap_products σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact scaled_corrections_mem_valuation_subring
  · exact A1
  · exact A2
  · exact root_pairing_trichotomy_2
  · exact derivative_independence
  · exact differential_independence_3

theorem valuation_sub_le_of_perm_fix_zero : NaturalScalarFamilyCondition → valuation_extension_hypothesis → Val fun D u w δ q => ¬ exists_transformed_value_lt_threshold D w u → w (u 0) < n746359 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → valuation_constraint D w δ q u E → valuation_constraint D w δ q (u ∘ σ) E' →
      exists_fixed_tripotent_of_idempotent w u (E - E') ≤ w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  refine constraint_comparison_of_difference ?_ ?_
  · intro hA _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr _ _ h2u h_le_5535
    exact dyadic_factor_estimate hA D u hu w δ q h2 hap hfr h2u h_le_5535 1 rfl (Or.inl rfl) h2u h_le_5535
  · intro hA _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr _ _ h_loc_20071 h2u h_le_5535 σ hσ
    exact parametric_fiber_estimate hA D u hu w δ q h2 hap hfr h_loc_20071 h2u h_le_5535 σ hσ

theorem valuation_list_sum_le {F : Type} [Field F] (w : Valuation F Γ) (B : Γ) :
    ∀ (l : List F), (∀ y ∈ l, w y ≤ B) → w l.sum ≤ B
  | [], _ => by rw [List.sum_nil, Valuation.map_zero]; exact zero_le
  | y :: l, h => by
    rw [List.sum_cons]
    exact (Valuation.map_add w _ _).trans (max_le (h y (by simp))
      (valuation_list_sum_le w B l fun z hz => h z (by simp [hz])))

theorem valuation_list_sum_le_1 {F : Type} [Field F] (w : Valuation F Γ) (B : Γ) {x : F}
    (l : List F) (hx : x = l.sum) (h : ∀ y ∈ l, w y ≤ B) : w x ≤ B := by
  rw [hx]
  exact valuation_list_sum_le w B l h

theorem two_ne_zero_of_algebra {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h : (algebraMap K F) 2 = 2 := map_ofNat _ 2
  rw [← h]
  exact (_root_.map_ne_zero _).mpr two_ne_zero

theorem delta_zero_of_dyadic_estimate {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simpa using h

theorem valuation_delta_one_le_two_1 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [mul_one, one_mul, Valuation.map_one, Nat.cast_ofNat] at h
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h

theorem delta_neg_one_bound_1 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  simp only [add_neg_cancel, Valuation.map_one, Valuation.map_neg, max_self, mul_one,
    Nat.cast_ofNat, delta_zero_of_dyadic_estimate w δ hap] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact (Valuation.map_sub w _ _).trans
    (max_le (by rwa [Valuation.map_neg]) (valuation_delta_one_le_two_1 w δ hap))

theorem log_deriv_product_eq_add {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (log_height_linear_family : h ≠ 0) :
    exists_integral_adjoint_separator D (g * h) = exists_integral_adjoint_separator D g + exists_integral_adjoint_separator D h := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem log_deriv_neg_eq_self_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem log_deriv_div_swap_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    exists_integral_adjoint_separator D (b / a) = -exists_integral_adjoint_separator D (a / b) := by
  have h := log_deriv_product_eq_add D (div_ne_zero hb ha) (div_ne_zero ha hb)
  rw [show b / a * (a / b) = 1 by field_simp] at h
  have h1 : exists_integral_adjoint_separator D (1 : F) = 0 := by simp [exists_integral_adjoint_separator]
  rw [h1] at h
  linear_combination -h

theorem section_automorphy_factor_skew {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : sec_103 D δ g h = -sec_103 D δ h g := by
  unfold sec_103 symbol
  ring

theorem automorphy_factor_self_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : sec_103 D δ g g = 0 := by
  unfold sec_103 symbol
  ring

theorem automorphy_mul_left_error {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (log_height_linear_family : h ≠ 0) (h2 : (2 : F) ≠ 0) :
    sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (2 * (g * g')) * exists_integral_adjoint_separator D h := by
  unfold sec_103 symbol exists_integral_adjoint_separator
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem automorphy_factor_mul_valuation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (h2 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (log_height_linear_family : h ≠ 0) :
    w (sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h) ≤ w (exists_integral_adjoint_separator D h) := by
  rw [automorphy_mul_left_error D δ hg hg' log_height_linear_family h2, Valuation.map_mul, Valuation.map_div,
    Valuation.map_mul]
  have hm := hap.mul g g'
  simp only [Nat.cast_ofNat] at hm
  have hw : w 2 * w (g * g') ≠ 0 := by
    rw [← Valuation.map_mul]
    exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero h2 (mul_ne_zero hg hg'))
  have hle : w (δ (g * g') - g * δ g' - g' * δ g) / (w 2 * w (g * g')) ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hw), one_mul, Valuation.map_mul]
    exact hm
  calc _ ≤ 1 * w (exists_integral_adjoint_separator D h) := mul_le_mul' hle le_rfl
    _ = _ := one_mul _

theorem constant_automorphy_factor_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : (2 : F) ≠ 0) {c h : F}
    (hc : w c = 1) (h_loc_1476 : D c = 0) (hδ : w (δ c) ≤ w 2) :
    w (sec_103 D δ c h) ≤ w (exists_integral_adjoint_separator D h) := by
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hc
    exact zero_ne_one hc
  by_cases log_height_linear_family : h = 0
  · subst log_height_linear_family
    simp [sec_103, symbol]
  have e : sec_103 D δ c h = δ c / (2 * c) * exists_integral_adjoint_separator D h := by
    unfold sec_103 symbol exists_integral_adjoint_separator
    rw [h_loc_1476, mul_zero, sub_zero]
    field_simp
  rw [e, Valuation.map_mul, Valuation.map_div, Valuation.map_mul, hc, mul_one]
  have hw : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hle : w (δ c) / w 2 ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hw), one_mul]
    exact hδ
  calc _ ≤ 1 * w (exists_integral_adjoint_separator D h) := mul_le_mul' hle le_rfl
    _ = _ := one_mul _

theorem gram_form_swap_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : gram_form_eq_quadratic_of_sum D δ q g h = gram_form_eq_quadratic_of_sum D δ q h g := by
  unfold gram_form_eq_quadratic_of_sum
  rw [section_automorphy_factor_skew D δ g h]
  ring

theorem gram_valuation_le_size_sq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : QuadraticValuationEstimates w δ q) (g h : F) :
    w (gram_form_eq_quadratic_of_sum D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hq : ∀ x : F, w (q x / x ^ 2) ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr
      ((Valuation.ne_zero_iff w).mpr (pow_ne_zero 2 hx))), one_mul]
    simpa using hfr.bound x
  have hj : w (sec_103 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have h_ne_zero_940 : w (exists_integral_adjoint_separator D g) ≤ size D w δ g h := (le_max_left _ _).trans (le_max_right _ _)
  have h_le_5712 : w (exists_integral_adjoint_separator D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
  unfold gram_form_eq_quadratic_of_sum
  refine valuation_list_sum_le_1 w _ [sec_103 D δ g h ^ 2, q g / g ^ 2 * exists_integral_adjoint_separator D h ^ 2,
    q h / h ^ 2 * exists_integral_adjoint_separator D g ^ 2, exists_integral_adjoint_separator D g * exists_integral_adjoint_separator D h] (by simp only [List.sum_cons, List.sum_nil]; ring) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · rw [Valuation.map_pow]; exact pow_le_pow_left' hj 2
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hq g) (pow_le_pow_left' h_le_5712 2)
      _ = _ := one_mul _
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hq h) (pow_le_pow_left' h_ne_zero_940 2)
      _ = _ := one_mul _
  · rw [Valuation.map_mul, sq]; exact mul_le_mul' h_ne_zero_940 h_le_5712

theorem dyadic_gram_estimate (hA : NaturalScalarFamilyCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q) {a b c : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (gram_form_eq_quadratic_of_sum D δ q (-a / b) (-c / b) - gram_form_eq_quadratic_of_sum D δ q (-a / c) (-b / c)) ≤
      w 2 * size D w δ (-a / c) (-b / c) ^ 2 := by
  have hL := hA.2.1 K F D u hu w δ q h2 hap hfr
  have ht : (2 : F) ≠ 0 := two_ne_zero_of_algebra (K := K)
  set x := -a / c with hxd
  set y := -b / c with h_loc_14963
  set m := -c / b with h_le_3771
  set Z := size D w δ x y with int_109
  have hx0 : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hc
  have hy0 : y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) hc
  have hm0 : m ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hb
  have map_coordinate_expansion : -a / b = x * -m := by rw [hxd, h_le_3771]; field_simp
  have h_loc_24561 : y * m = 1 := by rw [h_loc_14963, h_le_3771]; field_simp
  have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have characteristic_locus_compatibility : exists_integral_adjoint_separator D (1 : F) = 0 := by simp [exists_integral_adjoint_separator]
  have h_loc_17064 : exists_integral_adjoint_separator D (-1 : F) = 0 := by rw [log_deriv_neg_eq_self_2, characteristic_locus_compatibility]
  have h_loc_8707 : exists_integral_adjoint_separator D m = -exists_integral_adjoint_separator D y := by
    have h := log_deriv_product_eq_add D hy0 hm0
    rw [h_loc_24561, characteristic_locus_compatibility] at h
    linear_combination -h
  have h_le_1941 : w (exists_integral_adjoint_separator D x) ≤ Z := (le_max_left _ _).trans (le_max_right _ _)
  have h_le_4711 : w (exists_integral_adjoint_separator D y) ≤ Z := (le_max_right _ _).trans (le_max_right _ _)
  have hom : w (exists_integral_adjoint_separator D m) ≤ Z := by rw [h_loc_8707, Valuation.map_neg]; exact h_le_4711
  have h_le_5892 : w (exists_integral_adjoint_separator D (-m)) ≤ Z := by rw [log_deriv_neg_eq_self_2]; exact hom
  have h_loc_8439 : w (0 : F) ≤ Z := by rw [Valuation.map_zero]; exact zero_le
  have h_le_3372 : w (sec_103 D δ x y) ≤ Z := le_max_left _ _
  have h_le_6619 : w (sec_103 D δ y x) ≤ Z := by
    rw [section_automorphy_factor_skew, Valuation.map_neg]; exact h_le_3372
  have exists_normalized_moment_derivative : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have h_loc_11636 : D (-1 : F) = 0 := by rw [map_neg, exists_normalized_moment_derivative, neg_zero]
  have hj1 : ∀ h : F, w (sec_103 D δ 1 h) ≤ w (exists_integral_adjoint_separator D h) := fun h =>
    constant_automorphy_factor_le D w δ ht (Valuation.map_one w) exists_normalized_moment_derivative (valuation_delta_one_le_two_1 w δ hap)
  have h_loc_10624 : ∀ h : F, w (sec_103 D δ (-1) h) ≤ w (exists_integral_adjoint_separator D h) := fun h =>
    constant_automorphy_factor_le D w δ ht (by rw [Valuation.map_neg, Valuation.map_one]) h_loc_11636
      (delta_neg_one_bound_1 w δ hap)
  have h_le_7862 : w (sec_103 D δ (-m) m) ≤ Z := by
    have h := automorphy_factor_mul_valuation D w δ hap ht hn1 hm0 hm0
    rw [neg_one_mul, automorphy_factor_self_1, sub_zero] at h
    have e : sec_103 D δ (-m) m = (sec_103 D δ (-m) m - sec_103 D δ (-1) m) + sec_103 D δ (-1) m := by ring
    rw [e]
    exact (Valuation.map_add w _ _).trans (max_le (h.trans hom) ((h_loc_10624 m).trans hom))
  have h_le_8064 : w (sec_103 D δ x m) ≤ Z := by
    have h := automorphy_factor_mul_valuation D w δ hap ht hy0 hm0 hx0
    rw [h_loc_24561] at h
    rw [section_automorphy_factor_skew, Valuation.map_neg]
    have e : sec_103 D δ m x = sec_103 D δ 1 x - sec_103 D δ y x - (sec_103 D δ 1 x - sec_103 D δ y x - sec_103 D δ m x) := by
      ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le ((Valuation.map_sub w _ _).trans
      (max_le ((hj1 x).trans h_le_1941) h_le_6619)) (h.trans h_le_1941))
  have hs : ∀ {g h : F}, w (sec_103 D δ g h) ≤ Z → w (exists_integral_adjoint_separator D g) ≤ Z → w (exists_integral_adjoint_separator D h) ≤ Z →
      size D w δ g h ≤ Z := fun h1 h2 h3 => max_le h1 (max_le h2 h3)
  have hsq : ∀ s t : Γ, s ≤ Z → t ≤ Z → w 2 * max s t ^ 2 ≤ w 2 * Z ^ 2 := fun s t hs ht =>
    mul_le_mul' le_rfl (pow_le_pow_left' (max_le hs ht) 2)
  have h_le_7972 : ∀ s : Γ, s ≤ Z → w 2 * s ^ 2 ≤ w 2 * Z ^ 2 := fun s hs =>
    mul_le_mul' le_rfl (pow_le_pow_left' hs 2)
  have h_le_7917 : size D w δ x m ≤ Z := hs h_le_8064 h_le_1941 hom
  have h_le_2337 : size D w δ (-m) m ≤ Z := hs h_le_7862 h_le_5892 hom
  have h_le_2362 : size D w δ (-1) m ≤ Z := hs ((h_loc_10624 m).trans hom) (by rw [h_loc_17064]; exact h_loc_8439) hom
  have h_le_2420 : size D w δ m m ≤ Z := hs (by rw [automorphy_factor_self_1]; exact h_loc_8439) hom hom
  have h_le_6207 : size D w δ y x ≤ Z := hs h_le_6619 h_le_4711 h_le_1941
  have h_le_3489 : size D w δ m x ≤ Z := hs (by rw [section_automorphy_factor_skew, Valuation.map_neg]; exact h_le_8064)
    hom h_le_1941
  have h_le_6126 : size D w δ 1 x ≤ Z := hs ((hj1 x).trans h_le_1941) (by rw [characteristic_locus_compatibility]; exact h_loc_8439) h_le_1941
  have p1 := (hL x m (-m) hx0 hm0 (neg_ne_zero.mpr hm0)).1
  have p2 := (hL (-1) m m hn1 hm0 hm0).1
  have projection_eq_of_bracket_eq_zero := (hL x m x hx0 hm0 hx0).2.1
  have transpose_mul_form_eq_form_mul := (hL x m x hx0 hm0 hx0).2.2.1
  have mul_vec_mem := (hL y x m hy0 hx0 hm0).1
  have meromorphic_data := (hL 1 x 1 one_ne_zero hx0 one_ne_zero).1
  rw [neg_one_mul] at p2
  rw [h_loc_24561] at mul_vec_mem
  rw [one_mul] at meromorphic_data
  have hxm := gram_form_swap_1 D δ q x m
  have hyx := gram_form_swap_1 D δ q y x
  have exists_norm_reduction : w (2 : F) ≤ w 2 := le_rfl
  rw [map_coordinate_expansion]
  refine valuation_list_sum_le_1 w _
    [gram_form_eq_quadratic_of_sum D δ q (x * -m) m - gram_form_eq_quadratic_of_sum D δ q x m - gram_form_eq_quadratic_of_sum D δ q (-m) m,
     gram_form_eq_quadratic_of_sum D δ q (-m) m - gram_form_eq_quadratic_of_sum D δ q (-1) m - gram_form_eq_quadratic_of_sum D δ q m m,
     gram_form_eq_quadratic_of_sum D δ q (-1) m - exists_integral_adjoint_separator D m ^ 2, gram_form_eq_quadratic_of_sum D δ q m m - exists_integral_adjoint_separator D m ^ 2, 2 * exists_integral_adjoint_separator D m ^ 2,
     -(gram_form_eq_quadratic_of_sum D δ q 1 x - gram_form_eq_quadratic_of_sum D δ q y x - gram_form_eq_quadratic_of_sum D δ q m x),
     -(gram_form_eq_quadratic_of_sum D δ q 1 x - gram_form_eq_quadratic_of_sum D δ q 1 x - gram_form_eq_quadratic_of_sum D δ q 1 x), -(2 * gram_form_eq_quadratic_of_sum D δ q x y)]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination hxm - hyx) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p1.trans (hsq _ _ h_le_7917 h_le_2337)
  · exact p2.trans (hsq _ _ h_le_2362 h_le_2420)
  · exact projection_eq_of_bracket_eq_zero.trans (h_le_7972 _ hom)
  · exact transpose_mul_form_eq_form_mul.trans (h_le_7972 _ hom)
  · rw [Valuation.map_mul, Valuation.map_pow]; exact h_le_7972 _ hom
  · rw [Valuation.map_neg]; exact mul_vec_mem.trans (hsq _ _ h_le_6207 h_le_3489)
  · rw [Valuation.map_neg]; exact meromorphic_data.trans (hsq _ _ h_le_6126 h_le_6126)
  · rw [Valuation.map_neg, Valuation.map_mul]
    exact mul_le_mul' le_rfl (gram_valuation_le_size_sq D w δ q hfr x y)

theorem automorphy_mul_neg_one_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (ht : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (log_height_linear_family : h ≠ 0) :
    w (sec_103 D δ ((-1) * g) ((-1) * h)) ≤ max (w (sec_103 D δ g h)) (max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h))) := by
  have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h_loc_6109 : (-1) * h ≠ 0 := mul_ne_zero hn1 log_height_linear_family
  have exists_normalized_moment_derivative : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have h_loc_11636 : D (-1 : F) = 0 := by rw [map_neg, exists_normalized_moment_derivative, neg_zero]
  have h_loc_10624 : ∀ k : F, w (sec_103 D δ (-1) k) ≤ w (exists_integral_adjoint_separator D k) := fun k =>
    constant_automorphy_factor_le D w δ ht (by rw [Valuation.map_neg, Valuation.map_one]) h_loc_11636
      (delta_neg_one_bound_1 w δ hap)
  have h_loc_24523 : exists_integral_adjoint_separator D ((-1) * h) = exists_integral_adjoint_separator D h := by rw [neg_one_mul, log_deriv_neg_eq_self_2]
  have e1 := automorphy_factor_mul_valuation D w δ hap ht hn1 hg h_loc_6109
  have e2 := automorphy_factor_mul_valuation D w δ hap ht hn1 log_height_linear_family hg
  rw [h_loc_24523] at e1
  set M := max (w (sec_103 D δ g h)) (max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h)))
  have h_ne_zero_940 : w (exists_integral_adjoint_separator D g) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h_le_5712 : w (exists_integral_adjoint_separator D h) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hj : w (sec_103 D δ g h) ≤ M := le_max_left _ _
  have a1 := section_automorphy_factor_skew D δ g ((-1) * h)
  have a2 := section_automorphy_factor_skew D δ h g
  refine valuation_list_sum_le_1 w M
    [sec_103 D δ ((-1) * g) ((-1) * h) - sec_103 D δ (-1) ((-1) * h) - sec_103 D δ g ((-1) * h),
     sec_103 D δ (-1) ((-1) * h),
     -(sec_103 D δ ((-1) * h) g - sec_103 D δ (-1) g - sec_103 D δ h g), -sec_103 D δ (-1) g, sec_103 D δ g h]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination a1 - a2) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl | rfl
  · exact e1.trans h_le_5712
  · exact (h_loc_10624 _).trans (by rw [h_loc_24523]; exact h_le_5712)
  · rw [Valuation.map_neg]; exact e2.trans h_ne_zero_940
  · rw [Valuation.map_neg]; exact (h_loc_10624 g).trans h_ne_zero_940
  · exact hj

theorem automorphy_of_inverse_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (ht : (2 : F) ≠ 0) {g h k : F} (hg : g ≠ 0) (log_height_linear_family : h ≠ 0) (hk : k ≠ 0) (hgk : g * k = 1) :
    w (sec_103 D δ g h) ≤ max (w (sec_103 D δ k (h * k))) (max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h))) := by
  have exists_normalized_moment_derivative : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have characteristic_locus_compatibility : exists_integral_adjoint_separator D (1 : F) = 0 := by simp [exists_integral_adjoint_separator]
  have h_loc_12243 : exists_integral_adjoint_separator D k = -exists_integral_adjoint_separator D g := by
    have h := log_deriv_product_eq_add D hg hk
    rw [hgk, characteristic_locus_compatibility] at h
    linear_combination -h
  have e1 := automorphy_factor_mul_valuation D w δ hap ht log_height_linear_family hk hk
  have e2 := automorphy_factor_mul_valuation D w δ hap ht hg hk log_height_linear_family
  rw [automorphy_factor_self_1, sub_zero] at e1
  rw [hgk] at e2
  have hj1 : w (sec_103 D δ 1 h) ≤ w (exists_integral_adjoint_separator D h) :=
    constant_automorphy_factor_le D w δ ht (Valuation.map_one w) exists_normalized_moment_derivative (valuation_delta_one_le_two_1 w δ hap)
  set M := max (w (sec_103 D δ k (h * k))) (max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h)))
  have h_ne_zero_940 : w (exists_integral_adjoint_separator D g) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h_le_5712 : w (exists_integral_adjoint_separator D h) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have h_loc_2816 : w (exists_integral_adjoint_separator D k) ≤ M := by rw [h_loc_12243, Valuation.map_neg]; exact h_ne_zero_940
  have a1 := section_automorphy_factor_skew D δ k (h * k)
  have a2 := section_automorphy_factor_skew D δ k h
  refine valuation_list_sum_le_1 w M
    [sec_103 D δ 1 h, -(sec_103 D δ 1 h - sec_103 D δ g h - sec_103 D δ k h),
     -(sec_103 D δ (h * k) k - sec_103 D δ h k), -sec_103 D δ k (h * k)]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination a1 - a2) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl
  · exact hj1.trans h_le_5712
  · rw [Valuation.map_neg]; exact e2.trans h_le_5712
  · rw [Valuation.map_neg]; exact e1.trans h_loc_2816
  · rw [Valuation.map_neg]; exact le_max_left _ _

theorem size_comm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g h : F) :
    size D w δ g h = size D w δ h g := by
  unfold size
  rw [section_automorphy_factor_skew D δ g h, Valuation.map_neg, max_comm (w (exists_integral_adjoint_separator D g))]

theorem pair_weight_symmetric {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (eva_108 : ∀ k, u k ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold w_arith.LevelSeven_1.pp
  rw [log_deriv_div_swap_1 D (eva_108 i) (eva_108 j), Odd.neg_pow (by decide : Odd 7), mul_neg,
    Valuation.map_neg,
    mul_comm (u j) (u i)]

theorem square_corner_of_swap_last {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (eva_108 : ∀ k, v k ≠ 0)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (h : SquareCornerBounds D w (v ∘ Equiv.swap 2 3)) : SquareCornerBounds D w v := by
  obtain ⟨h1, h2, h3⟩ := h
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have spe_100 : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  rw [e0, e1] at h2 h3
  rw [spe_100] at h3
  refine ⟨?_, h2, ?_⟩
  · have hn : o153732 D w (v ∘ Equiv.swap 2 3) = o153732 D w v := by
      unfold w_arith.LevelSeven_1.o153732
      rw [pp_comp_perm, pp_comp_perm]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        pair_weight_symmetric D w v eva_108 3 2]
    rw [← hn, ← valuation_invariant_comp_perm D w v (Equiv.swap 2 3)]
    exact h1
  · have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hsum
    rw [e, Valuation.map_neg] at h3 ⊢
    by_contra hc
    have h_ne_49 : w (v 2) ≠ w (v 3) := by
      intro h23
      rw [← h23] at hc
      exact hc h3
    rw [Valuation.map_add_of_distinct_val w h_ne_49] at h3
    exact absurd (le_max_left _ _) (not_le.mpr h3)

theorem max_three_pow_seven_le {a b c Z : Γ} (ha : a ^ 7 ≤ Z) (hb : b ^ 7 ≤ Z) (hc : c ^ 7 ≤ Z) :
    max a (max b c) ^ 7 ≤ Z := by
  have hmono : ∀ x y : Γ, x ^ 7 ≤ Z → y ^ 7 ≤ Z → max x y ^ 7 ≤ Z := fun x y hx hy => by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact hy
    · rw [max_eq_left h]; exact hx
  exact hmono _ _ ha (hmono _ _ hb hc)

theorem first_max_zero_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (eva_108 : ∀ k, v k ≠ 0) (hsum : v 0 + v 1 + v 2 + v 3 = 0) (h0 : w (v 0) = n746359 w v)
    (hN : ¬ SquareCornerBounds D w v) (hn : o153732 D w v < f670928 D w v) :
    max (f670928 D w v * o153732 D w v) (max ((scaled_from_cols_weight_le w v * f670928 D w v) ^ 2) (jacobian_matrix_identity D w δ v ^ 2)) ^ 7 ≤
      strict_valuation_product_bounds D w δ v ∧ w (v 2) ≤ scaled_from_cols_weight_le w v * n746359 w v ∧ w (v 3) ≤ scaled_from_cols_weight_le w v * n746359 w v := by
  set N := n746359 w v with h_loc_1758
  set M := max (w (v 2)) (w (v 3)) with h_loc_14898
  have hw : ∀ k, w (v k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (eva_108 k)
  have lie_103 : N ≠ 0 := by rw [← h0]; exact hw 0
  have hM : M ≤ N := max_le (valuation_le_coordinate_bound w v 2) (valuation_le_coordinate_bound w v 3)
  have hmax : max (w (v 0)) (w (v 1)) = N := by rw [h0]; exact max_eq_left (valuation_le_coordinate_bound w v 1)
  have aev_102 : scaled_from_cols_weight_le w v = M / N := by
    unfold w_arith.PolyValuations.scaled_from_cols_weight_le
    rw [hmax, min_eq_right hM]
  have h_loc_548 : scaled_from_cols_weight_le w v * N = M := by rw [aev_102]; exact div_mul_cancel₀ M lie_103
  have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hsum
  have h_loc_6181 : w (v 0 + v 1) = M := by
    apply le_antisymm
    · rw [e, Valuation.map_neg]; exact Valuation.map_add w _ _
    by_contra hlt
    push Not at hlt
    apply hN
    have h_loc_6654 : w (v 0 + v 1) < w (v 0) := by rw [h0]; exact lt_of_lt_of_le hlt hM
    have h1 : w (v 0 + v 1) < w (v 1) := by
      have height_cons_one_le_sum : w (v 0) ≤ max (w (v 0 + v 1)) (w (v 1)) := by
        have := Valuation.map_sub w (v 0 + v 1) (v 1)
        rwa [add_sub_cancel_right] at this
      rcases le_max_iff.mp height_cons_one_le_sum with h | h
      · exact absurd h (not_le.mpr h_loc_6654)
      · exact lt_of_lt_of_le h_loc_6654 h
    refine ⟨hn, h1, ?_⟩
    by_contra h3
    push Not at h3
    have h32 : w (v 3) < w (v 2) := by
      have h_lt_875 : w (v 3) < M := lt_of_le_of_lt h3 hlt
      rcases le_total (w (v 2)) (w (v 3)) with h | h
      · rw [h_loc_14898, max_eq_right h] at h_lt_875; exact absurd h_lt_875 (lt_irrefl _)
      · exact lt_of_le_of_ne h (fun h' => by rw [h_loc_14898, h', max_self] at h_lt_875; exact lt_irrefl _ h_lt_875)
    have h_loc_65 : w (v 2 + v 3) = M := by
      rw [Valuation.map_add_of_distinct_val w (ne_of_gt h32)]
    rw [e, Valuation.map_neg, h_loc_65] at hlt
    exact lt_irrefl _ hlt
  have first_period_eq : M ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 2)) (le_max_left _ _))
  have hne_108 : scaled_from_cols_weight_le w v ≠ 0 := by
    intro h
    rw [h, zero_mul] at h_loc_548
    exact first_period_eq h_loc_548.symm
  have hjs : valuation_threshold_1 D w δ v = jacobian_matrix_identity D w δ v := by
    unfold w_arith.LevelSeven_1.valuation_threshold_1
    rw [if_neg hN, if_pos h0]
  refine ⟨max_three_pow_seven_le ?_ ?_ ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · have mem_base_of_mem_dvr_localizations : ((w (v 0 + v 1) / N) ^ 7 * f670928 D w v ^ 2 / scaled_from_cols_weight_le w v ^ 5) ^ 7 =
        ((scaled_from_cols_weight_le w v * f670928 D w v) ^ 2) ^ 7 := by
      congr 1
      rw [h_loc_6181, ← aev_102, mul_pow, show scaled_from_cols_weight_le w v ^ 7 = scaled_from_cols_weight_le w v ^ 5 * scaled_from_cols_weight_le w v ^ 2 by rw [← pow_add],
        mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 5 hne_108)]
    rw [← mem_base_of_mem_dvr_localizations]
    exact (le_max_right _ _).trans (le_max_left _ _)
  · rw [← pow_mul, ← hjs]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · rw [h_loc_548]; exact le_max_left _ _
  · rw [h_loc_548]; exact le_max_right _ _

theorem square_product_power_identity (N p : Γ) : (N * N) ^ 2 * (p * N ^ 2) ^ 2 = p ^ 2 * N ^ 8 := by
  simp only [mul_pow, ← pow_mul, Nat.reduceMul]
  rw [show N ^ 8 = N ^ 2 * N ^ 2 * N ^ 4 by rw [← pow_add, ← pow_add]]
  simp only [mul_left_comm, mul_assoc]

theorem square_scale_identity (N s e : Γ) :
    (N * (s * N)) ^ 2 * (e * N ^ 2) ^ 2 = (s * e) ^ 2 * N ^ 8 := by
  simp only [mul_pow, ← pow_mul, Nat.reduceMul]
  rw [show N ^ 8 = N ^ 2 * N ^ 2 * N ^ 4 by rw [← pow_add, ← pow_add]]
  simp only [mul_left_comm, mul_assoc]

theorem coordinate_product_square_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (a b c d : Fin 4)
    (hP : ∏ i, v i = v c * v d * (v a * v b)) (lie_103 : n746359 w v ≠ 0) :
    w (∏ i, v i) ^ 2 * w (exists_integral_adjoint_separator D (v a / v b)) ^ 14 =
      (w (v c) * w (v d)) ^ 2 * (pp D w v a b * n746359 w v ^ 2) ^ 2 := by
  have hpp : pp D w v a b * n746359 w v ^ 2 = w (v a * v b * exists_integral_adjoint_separator D (v a / v b) ^ 7) := by
    unfold w_arith.LevelSeven_1.pp
    exact div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)
  have e : (∏ i, v i) ^ 2 * exists_integral_adjoint_separator D (v a / v b) ^ 14 =
      (v c * v d) ^ 2 * (v a * v b * exists_integral_adjoint_separator D (v a / v b) ^ 7) ^ 2 := by
    rw [hP]; ring
  rw [hpp, ← Valuation.map_mul, ← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_pow,
    ← Valuation.map_mul, ← Valuation.map_pow, ← Valuation.map_mul, e]

theorem scaled_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (eva_108 : ∀ k, v k ≠ 0) (h2 : w (v 2) ≤ scaled_from_cols_weight_le w v * n746359 w v) (h3 : w (v 3) ≤ scaled_from_cols_weight_le w v * n746359 w v) :
    w (∏ i, v i) ^ 2 * max (w (sec_103 D δ (v 1 / v 3) (v 2 / v 3))) (max (w (exists_integral_adjoint_separator D (v 1 / v 2)))
      (max (w (exists_integral_adjoint_separator D (v 1 / v 3))) (w (exists_integral_adjoint_separator D (v 2 / v 3))))) ^ 14 ≤
      max (f670928 D w v * o153732 D w v) (max ((scaled_from_cols_weight_le w v * f670928 D w v) ^ 2) (jacobian_matrix_identity D w δ v ^ 2)) * n746359 w v ^ 8 := by
  set N := n746359 w v with h_loc_1758
  set T := max (f670928 D w v * o153732 D w v) (max ((scaled_from_cols_weight_le w v * f670928 D w v) ^ 2) (jacobian_matrix_identity D w δ v ^ 2))
  have lie_103 : N ≠ 0 := by
    intro h
    have := valuation_le_coordinate_bound w v 0
    rw [← h_loc_1758, h, le_zero_iff, Valuation.zero_iff] at this
    exact eva_108 0 this
  have h_le_8635 : ∀ k, w (v k) ≤ N := fun k => valuation_le_coordinate_bound w v k
  have hep : ∀ a b, pp D w v a b ≤ f670928 D w v := fun a b => by
    unfold w_arith.LevelSeven_1.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, b))
  have pol_110 : f670928 D w v * o153732 D w v ≤ T := le_max_left _ _
  have polynomial_relation_iff : (scaled_from_cols_weight_le w v * f670928 D w v) ^ 2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have combined_bound_eq : jacobian_matrix_identity D w δ v ^ 2 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hP := Fin.prod_univ_four v
  have blo_104 : w (∏ i, v i) ^ 2 * w (sec_103 D δ (v 1 / v 3) (v 2 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    have hjk : jacobian_matrix_identity D w δ v * N ^ 4 = w ((∏ i, v i) * sec_103 D δ (v 1 / v 3) (v 2 / v 3) ^ 7) := by
      unfold w_arith.LevelSeven_1.jacobian_matrix_identity
      exact div_mul_cancel₀ _ (pow_ne_zero 4 lie_103)
    have e : w (∏ i, v i) ^ 2 * w (sec_103 D δ (v 1 / v 3) (v 2 / v 3)) ^ 14 =
        jacobian_matrix_identity D w δ v ^ 2 * N ^ 8 := by
      rw [show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul], ← mul_pow, hjk, Valuation.map_mul,
        Valuation.map_pow, mul_pow, ← pow_mul]
    rw [e]
    exact mul_le_mul' combined_bound_eq le_rfl
  have h_le_6274 : w (∏ i, v i) ^ 2 * w (exists_integral_adjoint_separator D (v 2 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    rw [coordinate_product_square_estimate D w v 2 3 0 1 (by rw [hP]; ring) lie_103]
    have hnn : pp D w v 2 3 ≤ o153732 D w v := le_max_right _ _
    calc _ ≤ (N * N) ^ 2 * (pp D w v 2 3 * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (h_le_8635 0) (h_le_8635 1)) 2) le_rfl
      _ = pp D w v 2 3 ^ 2 * N ^ 8 := square_product_power_identity N _
      _ ≤ T * N ^ 8 := mul_le_mul' ((sq (pp D w v 2 3)).le.trans
          ((mul_le_mul' (hep 2 3) hnn).trans pol_110)) le_rfl
  have h_le_7805 : w (∏ i, v i) ^ 2 * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    rw [coordinate_product_square_estimate D w v 1 3 0 2 (by rw [hP]; ring) lie_103]
    calc _ ≤ (N * (scaled_from_cols_weight_le w v * N)) ^ 2 * (f670928 D w v * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (h_le_8635 0) h2) 2)
            (pow_le_pow_left' (mul_le_mul' (hep 1 3) le_rfl) 2)
      _ = (scaled_from_cols_weight_le w v * f670928 D w v) ^ 2 * N ^ 8 := square_scale_identity N _ _
      _ ≤ T * N ^ 8 := mul_le_mul' polynomial_relation_iff le_rfl
  have h_le_2963 : w (∏ i, v i) ^ 2 * w (exists_integral_adjoint_separator D (v 1 / v 2)) ^ 14 ≤ T * N ^ 8 := by
    rw [coordinate_product_square_estimate D w v 1 2 0 3 (by rw [hP]; ring) lie_103]
    calc _ ≤ (N * (scaled_from_cols_weight_le w v * N)) ^ 2 * (f670928 D w v * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (h_le_8635 0) h3) 2)
            (pow_le_pow_left' (mul_le_mul' (hep 1 2) le_rfl) 2)
      _ = (scaled_from_cols_weight_le w v * f670928 D w v) ^ 2 * N ^ 8 := square_scale_identity N _ _
      _ ≤ T * N ^ 8 := mul_le_mul' polynomial_relation_iff le_rfl
  rcases max_choice (w (exists_integral_adjoint_separator D (v 1 / v 3))) (w (exists_integral_adjoint_separator D (v 2 / v 3))) with h | h <;> rw [h] <;>
    rcases max_choice (w (exists_integral_adjoint_separator D (v 1 / v 2))) _ with h' | h' <;> rw [h'] <;>
    rcases max_choice (w (sec_103 D δ (v 1 / v 3) (v 2 / v 3))) _ with h'' | h'' <;> rw [h''] <;>
    assumption

theorem weighted_product_estimate {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (d : F)
    {Z AnalyticActionHypotheses T R : Γ} (lie_103 : n746359 w u ≠ 0) (h0 : w (u 0) = n746359 w u) (hd : w d ≤ w 2 * Z ^ 2)
    (int_109 : Z ≤ AnalyticActionHypotheses) (hG : w (∏ i, u i) ^ 2 * AnalyticActionHypotheses ^ 14 ≤ T * n746359 w u ^ 8) (hT : T ^ 7 ≤ R) :
    exists_fixed_tripotent_of_idempotent w u (d / u 0) ≤ w 2 ^ 49 * R := by
  have e : (∏ i, u i) ^ 2 * (d / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 * d ^ 7 / u 0 ^ 8 := by ring
  unfold w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent
  rw [e, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
    Valuation.map_pow, h0]
  have hX : w (∏ i, u i) ^ 2 * w d ^ 7 / n746359 w u ^ 8 ≤ w 2 ^ 7 * T := by
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 8 lie_103))]
    calc w (∏ i, u i) ^ 2 * w d ^ 7 ≤ w (∏ i, u i) ^ 2 * (w 2 * AnalyticActionHypotheses ^ 2) ^ 7 :=
          mul_le_mul' le_rfl (pow_le_pow_left'
            (hd.trans (mul_le_mul' le_rfl (pow_le_pow_left' int_109 2))) 7)
      _ = w 2 ^ 7 * (w (∏ i, u i) ^ 2 * AnalyticActionHypotheses ^ 14) := by
          simp only [mul_pow, ← pow_mul, Nat.reduceMul]; exact mul_left_comm _ _ _
      _ ≤ w 2 ^ 7 * (T * n746359 w u ^ 8) := mul_le_mul' le_rfl hG
      _ = w 2 ^ 7 * T * n746359 w u ^ 8 := (mul_assoc _ _ _).symm
  calc (w (∏ i, u i) ^ 2 * w d ^ 7 / n746359 w u ^ 8) ^ 7 ≤ (w 2 ^ 7 * T) ^ 7 := pow_le_pow_left' hX 7
    _ = w 2 ^ 49 * T ^ 7 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    _ ≤ w 2 ^ 49 * R := mul_le_mul' le_rfl hT

theorem size_neg_div {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (ht : (2 : F) ≠ 0) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    size D w δ (-a / c) (-b / c) ≤
      max (w (sec_103 D δ (a / c) (b / c))) (max (w (exists_integral_adjoint_separator D (a / c))) (w (exists_integral_adjoint_separator D (b / c)))) := by
  have complex_linear_part_basis : -a / c = (-1) * (a / c) := by ring
  have antilinear_part_eq : -b / c = (-1) * (b / c) := by ring
  unfold size
  rw [complex_linear_part_basis, antilinear_part_eq, neg_one_mul, neg_one_mul, log_deriv_neg_eq_self_2, log_deriv_neg_eq_self_2, ← neg_one_mul,
    ← neg_one_mul (b / c)]
  exact max_le (automorphy_mul_neg_one_bound D w δ hap ht (div_ne_zero ha hc) (div_ne_zero hb hc))
    (max_le_max (le_refl _) (le_refl _) |>.trans (le_max_right _ _))

theorem weighted_constraint_difference_bound : NaturalScalarFamilyCondition → valuation_extension_hypothesis → Val fun D u w δ q => ∀ i, o153732 D w (mul_eq_map_inv_of_inv_eq i u) < f670928 D w u →
    (∀ j, ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq j u)) → w (u 0) = n746359 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → valuation_constraint D w δ q u E → valuation_constraint D w δ q (u ∘ σ) E' →
      exists_fixed_tripotent_of_idempotent w u (E - E') ≤ w 2 ^ 49 * strict_valuation_product_bounds D w δ (mul_eq_map_inv_of_inv_eq i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ hE hle_121
  have ht : (2 : F) ≠ 0 := two_ne_zero_of_algebra (K := K)
  have eva_108 : ∀ k, u k ≠ 0 := hu.ne
  have lie_103 : n746359 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (eva_108 0)
  have h_loc_1940 : E = transfer_derivation_bounds D δ q u / u 0 := by
    rcases hE with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd (by rw [quadruple_transform_zero]; exact hN) (hnn 0)
    · exact h
    · exact absurd h0 (ne_of_lt h)
  have hcases : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → τ = 1 ∨ τ = Equiv.swap 2 3 ∨
      τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 1 2 * Equiv.swap 2 3 ∨ τ = Equiv.swap 1 3 ∨
      τ = Equiv.swap 1 3 * Equiv.swap 2 3 := by decide
  have h_loc_12600 : ∀ τ : Equiv.Perm (Fin 4),
      (u ∘ τ) 0 + (u ∘ τ) 1 + (u ∘ τ) 2 + (u ∘ τ) 3 = 0 := by
    intro τ
    have := (generic_fiber_relations_perm D u hu τ).eq
    rwa [Fin.sum_univ_four] at this
  have h_loc_8729 : ∀ τ : Equiv.Perm (Fin 4), ∀ k, (u ∘ τ) k ≠ 0 := fun τ k => eva_108 (τ k)
  have t1 : mul_eq_map_inv_of_inv_eq 1 u = u ∘ Equiv.swap 1 2 := rfl
  have t2 : mul_eq_map_inv_of_inv_eq 2 u = u ∘ Equiv.swap 1 3 := rfl
  have h_le_5838 : ¬ SquareCornerBounds D w (u ∘ σ) := by
    have hlo_119 : ∀ τ : Equiv.Perm (Fin 4), ¬ SquareCornerBounds D w (u ∘ τ) →
        ¬ SquareCornerBounds D w (u ∘ ⇑(τ * Equiv.swap 2 3 : Equiv.Perm (Fin 4))) := by
      intro τ h hN
      have e : u ∘ ⇑(τ * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) = (u ∘ τ) ∘ Equiv.swap 2 3 := rfl
      rw [e] at hN
      exact h (square_corner_of_swap_last D w (u ∘ τ) (h_loc_8729 τ) (h_loc_12600 τ) hN)
    have n0 : ¬ SquareCornerBounds D w (u ∘ (1 : Equiv.Perm (Fin 4))) := by
      have := hnn 0
      rwa [quadruple_transform_zero] at this
    have n1 : ¬ SquareCornerBounds D w (u ∘ Equiv.swap 1 2) := by rw [← t1]; exact hnn 1
    have power_growth_estimate_of_le_pow : ¬ SquareCornerBounds D w (u ∘ Equiv.swap 1 3) := by rw [← t2]; exact hnn 2
    rcases hcases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n0
    · have := hlo_119 1 n0
      rwa [one_mul] at this
    · exact n1
    · exact hlo_119 _ n1
    · exact power_growth_estimate_of_le_pow
    · exact hlo_119 _ power_growth_estimate_of_le_pow
  have h_loc_22851 : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have h_le_126 : E' = transfer_derivation_bounds D δ q (u ∘ σ) / u 0 := by
    rcases hle_121 with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd hN h_le_5838
    · rw [h, h_loc_22851]
    · rw [h_loc_22851, quadruple_norm_perm] at h
      exact absurd h0 (ne_of_lt h)
  have vector_submodule_of_matrix : w (gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (-u 2 / u 3) - gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 2) (-u 3 / u 2)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_sub_swap]
    exact dyadic_gram_estimate hA D u hu w δ q h2 hap hfr (eva_108 1) (eva_108 2) (eva_108 3)
  have differential_field_condition_11 : w (gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (-u 2 / u 3) - gram_form_eq_quadratic_of_sum D δ q (-u 2 / u 1) (-u 3 / u 1)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_sub_swap, gram_form_swap_1 D δ q (-u 1 / u 3),
      size_comm D w δ (-u 1 / u 3)]
    exact dyadic_gram_estimate hA D u hu w δ q h2 hap hfr (eva_108 2) (eva_108 1) (eva_108 3)
  have house_zero_2 : w (0 : F) ≤ w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_zero]; exact zero_le
  have hdiff : w (transfer_derivation_bounds D δ q u - transfer_derivation_bounds D δ q (u ∘ σ)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    have complex_function_pairing : ∀ τ : Equiv.Perm (Fin 4), transfer_derivation_bounds D δ q (u ∘ τ) =
        gram_form_eq_quadratic_of_sum D δ q (-u (τ 1) / u (τ 3)) (-u (τ 2) / u (τ 3)) := fun τ => rfl
    have h_le_3400 : transfer_derivation_bounds D δ q u = gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
    rw [complex_function_pairing σ, h_le_3400]
    rcases hcases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Equiv.Perm.one_apply, sub_self]; exact house_zero_2
    · rw [show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 1 by decide,
        show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
        show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide]
      exact vector_submodule_of_matrix
    · rw [show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
        show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
        show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 by decide,
        gram_form_swap_1 D δ q (-u 2 / u 3), sub_self]
      exact house_zero_2
    · rw [show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
        show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
        show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide]
      exact differential_field_condition_11
    · rw [show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
        show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 2 = 2 by decide,
        show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide,
        gram_form_swap_1 D δ q (-u 3 / u 1)]
      exact differential_field_condition_11
    · rw [show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
        show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
        show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide,
        gram_form_swap_1 D δ q (-u 3 / u 2)]
      exact vector_submodule_of_matrix
  have hd' : E - E' = (transfer_derivation_bounds D δ q u - transfer_derivation_bounds D δ q (u ∘ σ)) / u 0 := by rw [h_loc_1940, h_le_126, sub_div]
  have height_cons_one_le_sum : (mul_eq_map_inv_of_inv_eq i u) 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have h_loc_14972 : n746359 w (mul_eq_map_inv_of_inv_eq i u) = n746359 w u := quadruple_norm_perm w u _
  have h_loc_20734 : f670928 D w (mul_eq_map_inv_of_inv_eq i u) = f670928 D w u := valuation_invariant_comp_perm D w u _
  have height_bound_prod : ∏ k, (mul_eq_map_inv_of_inv_eq i u) k = ∏ k, u k := Equiv.prod_comp _ u
  have hz := first_max_zero_sum_bound D w δ (mul_eq_map_inv_of_inv_eq i u) (h_loc_8729 _) (h_loc_12600 _) (by rw [height_cons_one_le_sum, h_loc_14972]; exact h0)
    (hnn i) (by rw [h_loc_20734]; exact hi)
  have hG := scaled_coordinate_bound D w δ (mul_eq_map_inv_of_inv_eq i u) (h_loc_8729 _) hz.2.1 hz.2.2
  rw [height_bound_prod, h_loc_14972] at hG
  rw [hd']
  refine weighted_product_estimate w u _ lie_103 h0 hdiff ?_ hG hz.1
  refine (size_neg_div D w δ hap ht (eva_108 1) (eva_108 2) (eva_108 3)).trans ?_
  have key : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases key i with rfl | rfl | rfl
  · show _ ≤ max (w (sec_103 D δ (u 1 / u 3) (u 2 / u 3))) (max (w (exists_integral_adjoint_separator D (u 1 / u 2)))
      (max (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))))
    exact max_le_max le_rfl (le_max_right _ _)
  · show _ ≤ max (w (sec_103 D δ (u 2 / u 3) (u 1 / u 3))) (max (w (exists_integral_adjoint_separator D (u 2 / u 1)))
      (max (w (exists_integral_adjoint_separator D (u 2 / u 3))) (w (exists_integral_adjoint_separator D (u 1 / u 3)))))
    rw [section_automorphy_factor_skew D δ (u 2 / u 3), Valuation.map_neg, max_comm (w (exists_integral_adjoint_separator D (u 2 / u 3)))]
    exact max_le_max le_rfl (le_max_right _ _)
  · show _ ≤ max (w (sec_103 D δ (u 3 / u 1) (u 2 / u 1))) (max (w (exists_integral_adjoint_separator D (u 3 / u 2)))
      (max (w (exists_integral_adjoint_separator D (u 3 / u 1))) (w (exists_integral_adjoint_separator D (u 2 / u 1)))))
    have hk : u 1 / u 3 * (u 3 / u 1) = 1 := by
      rw [div_mul_div_comm, mul_comm (u 3) (u 1), div_self (mul_ne_zero (eva_108 1) (eva_108 3))]
    have hhk : u 2 / u 3 * (u 3 / u 1) = u 2 / u 1 := by
      rw [div_mul_div_comm, mul_comm (u 3) (u 1), mul_div_mul_right _ _ (eva_108 3)]
    have hj := automorphy_of_inverse_bound D w δ hap ht (div_ne_zero (eva_108 1) (eva_108 3))
      (div_ne_zero (eva_108 2) (eva_108 3)) (div_ne_zero (eva_108 3) (eva_108 1)) hk
    rw [hhk] at hj
    have first_threshold_lower_bound : w (exists_integral_adjoint_separator D (u 1 / u 3)) = w (exists_integral_adjoint_separator D (u 3 / u 1)) := by
      rw [log_deriv_div_swap_1 D (eva_108 1) (eva_108 3), Valuation.map_neg]
    have h_le_3729 : w (exists_integral_adjoint_separator D (u 2 / u 3)) ≤ max (w (exists_integral_adjoint_separator D (u 2 / u 1))) (w (exists_integral_adjoint_separator D (u 3 / u 1))) := by
      have e := log_deriv_product_eq_add D (div_ne_zero (eva_108 2) (eva_108 1)) (div_ne_zero (eva_108 1) (eva_108 3))
      rw [show u 2 / u 1 * (u 1 / u 3) = u 2 / u 3 by
        rw [div_mul_div_comm, mul_comm (u 2) (u 1), mul_div_mul_left _ _ (eva_108 1)]] at e
      rw [e, ← first_threshold_lower_bound]
      exact Valuation.map_add w _ _
    set AnalyticActionHypotheses := max (w (sec_103 D δ (u 3 / u 1) (u 2 / u 1))) (max (w (exists_integral_adjoint_separator D (u 3 / u 2)))
      (max (w (exists_integral_adjoint_separator D (u 3 / u 1))) (w (exists_integral_adjoint_separator D (u 2 / u 1)))))
    have blo_104 : w (sec_103 D δ (u 3 / u 1) (u 2 / u 1)) ≤ AnalyticActionHypotheses := le_max_left _ _
    have h31 : w (exists_integral_adjoint_separator D (u 3 / u 1)) ≤ AnalyticActionHypotheses :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h21 : w (exists_integral_adjoint_separator D (u 2 / u 1)) ≤ AnalyticActionHypotheses :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h13 : w (exists_integral_adjoint_separator D (u 1 / u 3)) ≤ AnalyticActionHypotheses := first_threshold_lower_bound ▸ h31
    have h23 : w (exists_integral_adjoint_separator D (u 2 / u 3)) ≤ AnalyticActionHypotheses := h_le_3729.trans (max_le h21 h31)
    exact max_le (hj.trans (max_le blo_104 (max_le h13 h23))) (max_le h13 h23)


theorem log_deriv_div_eq_sub_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) :
    exists_integral_adjoint_separator D (a / c) = D a / a - D c / c := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem four_term_log_deriv_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a + b + c + d = 0) (hD : D a + D b + D c + D d = 0) :
    (a + b) * exists_integral_adjoint_separator D (a / c) = b * exists_integral_adjoint_separator D (a / b) - d * exists_integral_adjoint_separator D (d / c) := by
  rw [log_deriv_div_eq_sub_1 D ha hc, log_deriv_div_eq_sub_1 D ha hb, log_deriv_div_eq_sub_1 D hd hc]
  field_simp
  linear_combination (a * c) * hD - (a * D c) * hs

theorem four_term_log_deriv_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hs : a + b + c + d = 0) (hab : a + b ≠ 0) (M : Γ)
    (hM : w (a + b) = M) (haM : w a ≤ M) (h_le_6898 : w b ≤ M) (hcM : w c ≤ M) (h_loc_23842 : w d ≤ M) :
    w (a * c * exists_integral_adjoint_separator D (a / c) ^ 7) ≤
      max (w (a * b * exists_integral_adjoint_separator D (a / b) ^ 7)) (w (c * d * exists_integral_adjoint_separator D (c / d) ^ 7)) := by
  have hD : D a + D b + D c + D d = 0 := by
    rw [← map_add, ← map_add, ← map_add, hs, map_zero]
  have local_valuation_transfer_of_variable_family := congrArg w (four_term_log_deriv_identity D ha hb hc hd hs hD)
  have first_period_eq : 0 < M := by rw [← hM]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hab)
  have key : M * w (exists_integral_adjoint_separator D (a / c)) ≤ max (w b * w (exists_integral_adjoint_separator D (a / b))) (w d * w (exists_integral_adjoint_separator D (d / c))) := by
    rw [← hM, ← Valuation.map_mul, local_valuation_transfer_of_variable_family, ← Valuation.map_mul, ← Valuation.map_mul]
    exact Valuation.map_sub _ _ _
  have int_109 : w (exists_integral_adjoint_separator D (c / d)) = w (exists_integral_adjoint_separator D (d / c)) := by
    rw [log_deriv_div_eq_sub_1 D hc hd, log_deriv_div_eq_sub_1 D hd hc, ← Valuation.map_neg]
    congr 1
    ring
  have e : ∀ x y z : F, w (x * y * z ^ 7) = w x * w y * w z ^ 7 := fun x y z => by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
  rw [e, e, e, int_109]
  refine le_of_mul_le_mul_right (a := M ^ 7) ?_ (pow_pos first_period_eq 7)
  rcases le_max_iff.1 key with h | h
  · calc w a * w c * w (exists_integral_adjoint_separator D (a / c)) ^ 7 * M ^ 7
          = w a * w c * (M * w (exists_integral_adjoint_separator D (a / c))) ^ 7 := by
            rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w c * (w b * w (exists_integral_adjoint_separator D (a / b))) ^ 7 := by gcongr
      _ = w a * w b * w (exists_integral_adjoint_separator D (a / b)) ^ 7 * (w c * w b ^ 6) := by
            rw [mul_pow, pow_succ' (w b) 6]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w b * w (exists_integral_adjoint_separator D (a / b)) ^ 7 * (M * M ^ 6) := by gcongr
      _ ≤ max (w a * w b * w (exists_integral_adjoint_separator D (a / b)) ^ 7) (w c * w d * w (exists_integral_adjoint_separator D (d / c)) ^ 7) * M ^ 7 := by
        rw [← pow_succ']
        gcongr
        exact le_max_left _ _
  · calc w a * w c * w (exists_integral_adjoint_separator D (a / c)) ^ 7 * M ^ 7
          = w a * w c * (M * w (exists_integral_adjoint_separator D (a / c))) ^ 7 := by
            rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w c * (w d * w (exists_integral_adjoint_separator D (d / c))) ^ 7 := by gcongr
      _ = w c * w d * w (exists_integral_adjoint_separator D (d / c)) ^ 7 * (w a * w d ^ 6) := by
            rw [mul_pow, pow_succ' (w d) 6]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w c * w d * w (exists_integral_adjoint_separator D (d / c)) ^ 7 * (M * M ^ 6) := by gcongr
      _ ≤ max (w a * w b * w (exists_integral_adjoint_separator D (a / b)) ^ 7) (w c * w d * w (exists_integral_adjoint_separator D (d / c)) ^ 7) * M ^ 7 := by
        rw [← pow_succ']
        gcongr
        exact le_max_right _ _

theorem valuation_log_deriv_ratio_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    w (b * a * exists_integral_adjoint_separator D (b / a) ^ 7) = w (a * b * exists_integral_adjoint_separator D (a / b) ^ 7) := by
  have h : b * a * exists_integral_adjoint_separator D (b / a) ^ 7 = -(a * b * exists_integral_adjoint_separator D (a / b) ^ 7) := by
    rw [log_deriv_div_eq_sub_1 D hb ha, log_deriv_div_eq_sub_1 D ha hb]
    ring
  rw [h, Valuation.map_neg]

theorem pair_weight_symm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (wed_100 : ∀ i, v i ≠ 0)
    (i j : Fin 4) : pp D w v j i = pp D w v i j := by
  unfold w_arith.LevelSeven_1.pp
  rw [valuation_log_deriv_ratio_swap D w (wed_100 i) (wed_100 j)]

theorem pp_self_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (wed_100 : ∀ i, v i ≠ 0)
    (i : Fin 4) : pp D w v i i = 0 := by
  unfold w_arith.LevelSeven_1.pp exists_integral_adjoint_separator
  simp [div_self (wed_100 i)]

theorem pair_bound_le_global_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (wed_100 : Com_101 D v)
    (hM : w (v 0 + v 1) = n746359 w v) : f670928 D w v ≤ o153732 D w v := by
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by rw [← wed_100.eq, Fin.sum_univ_four]
  have hM' : w (v 2 + v 3) = n746359 w v := by
    rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination hs, Valuation.map_neg, hM]
  have hle := valuation_le_coordinate_bound w v
  have eva_108 := wed_100.ne
  have cr : ∀ a b c d : Fin 4, v a + v b + v c + v d = 0 → v a + v b ≠ 0 →
      w (v a + v b) = n746359 w v → pp D w v a c ≤ max (pp D w v a b) (pp D w v c d) := by
    intro a b c d hs' hab h_loc_9784
    unfold w_arith.LevelSeven_1.pp
    have := four_term_log_deriv_bound D w (eva_108 a) (eva_108 b) (eva_108 c) (eva_108 d) hs' hab _ h_loc_9784
      (hle a) (hle b) (hle c) (hle d)
    have exists_monic_division_degree_bound : ∀ x y n : Γ, x ≤ y → x / n ≤ y / n := fun x y n h => by
      rw [div_eq_mul_inv, div_eq_mul_inv]; gcongr
    rcases le_max_iff.1 this with h | h
    · exact le_max_of_le_left (exists_monic_division_degree_bound _ _ _ h)
    · exact le_max_of_le_right (exists_monic_division_degree_bound _ _ _ h)
  have prime_value_eq_inv : pp D w v 0 1 ≤ o153732 D w v := le_max_left _ _
  have h_le_8510 : pp D w v 2 3 ≤ o153732 D w v := le_max_right _ _
  have h_loc_2733 : pp D w v 1 0 ≤ o153732 D w v := (pair_weight_symm D w v eva_108 0 1).le.trans prime_value_eq_inv
  have h_le_8720 : pp D w v 3 2 ≤ o153732 D w v := (pair_weight_symm D w v eva_108 2 3).le.trans h_le_8510
  have h_ne_zero_217 : v 0 + v 1 ≠ 0 := wed_100.off 0 1 (by decide)
  have gamma_le_two_pow_index : v 1 + v 0 ≠ 0 := wed_100.off 1 0 (by decide)
  have h_le_3729 : v 2 + v 3 ≠ 0 := wed_100.off 2 3 (by decide)
  have h_ne_zero_100 : v 3 + v 2 ≠ 0 := wed_100.off 3 2 (by decide)
  have exponent_condition : w (v 1 + v 0) = n746359 w v := by rw [add_comm]; exact hM
  have height_budget_le : w (v 3 + v 2) = n746359 w v := by rw [add_comm]; exact hM'
  unfold w_arith.LevelSeven_1.f670928
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (le_of_eq (pp_self_eq_zero D w v eva_108 _)).trans zero_le
    | exact prime_value_eq_inv | exact h_loc_2733 | exact h_le_8510 | exact h_le_8720
    | exact (cr 0 1 2 3 (by linear_combination hs) h_ne_zero_217 hM).trans (max_le prime_value_eq_inv h_le_8510)
    | exact (cr 0 1 3 2 (by linear_combination hs) h_ne_zero_217 hM).trans (max_le prime_value_eq_inv h_le_8720)
    | exact (cr 1 0 2 3 (by linear_combination hs) gamma_le_two_pow_index exponent_condition).trans (max_le h_loc_2733 h_le_8510)
    | exact (cr 1 0 3 2 (by linear_combination hs) gamma_le_two_pow_index exponent_condition).trans (max_le h_loc_2733 h_le_8720)
    | exact (cr 2 3 0 1 (by linear_combination hs) h_le_3729 hM').trans (max_le h_le_8510 prime_value_eq_inv)
    | exact (cr 2 3 1 0 (by linear_combination hs) h_le_3729 hM').trans (max_le h_le_8510 h_loc_2733)
    | exact (cr 3 2 0 1 (by linear_combination hs) h_ne_zero_100 height_budget_le).trans (max_le h_le_8720 prime_value_eq_inv)
    | exact (cr 3 2 1 0 (by linear_combination hs) h_ne_zero_100 height_budget_le).trans (max_le h_le_8720 h_loc_2733)

theorem perm_fixing_zero_cases : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ = 1 ∨ σ = Equiv.swap 2 3 ∨
    ((σ 1 = 2 ∨ σ 1 = 3) ∧ (σ 2 = 1 ∨ σ 3 = 1)) := by
  decide

namespace valuation_sub_le_of_perm

theorem valuation_mul_le_cancel_right {F : Type} [Field F] (w : Valuation F Γ) (x y c : F) (hc : c ≠ 0)
    (h : w (x * c) ≤ w (y * c)) : w x ≤ w y := by
  rw [map_mul, map_mul] at h
  exact (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc))).1 h

theorem automorphy_factor_alternating {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ g h, sec_103 D δ h g = -sec_103 D δ g h) ∧ (∀ g, sec_103 D δ g g = 0) ∧
    (∀ g g' h, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h) ≤ w (exists_integral_adjoint_separator D h)) ∧
    (∀ h, h ≠ 0 → w (sec_103 D δ (-1) h) ≤ w (exists_integral_adjoint_separator D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * sec_103 D δ (1 + g) h - g * sec_103 D δ g h) ≤ w (exists_integral_adjoint_separator D h)) := by
  obtain ⟨log_height_add_le_of_finrank_le, hmul, -⟩ := hap
  simp only [Nat.cast_ofNat] at log_height_add_le_of_finrank_le hmul
  have h0 : δ 0 = 0 := by
    have := log_height_add_le_of_finrank_le 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg,
      le_zero_iff, Valuation.zero_iff] at this
    exact this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by rw [add_neg_cancel, h0]; ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ h1
    rw [Valuation.map_neg]
    refine (log_height_add_le_of_finrank_le 1 (-1)).trans ?_
    simp [Valuation.map_neg]
  have hneg : ∀ h, h ≠ 0 → w (sec_103 D δ (-1) h) ≤ w (exists_integral_adjoint_separator D h) := by
    intro h hh
    refine valuation_mul_le_cancel_right w _ _ 2 h2 ?_
    have e : sec_103 D δ (-1) h * 2 = -δ (-1) * exists_integral_adjoint_separator D h := by
      simp only [sec_103, symbol, exists_integral_adjoint_separator, Derivation.map_neg, Derivation.map_one_eq_zero, neg_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, mul_comm (w (exists_integral_adjoint_separator D h))]
    exact mul_le_mul' hm1 le_rfl
  refine ⟨fun g h => ?_, fun g => ?_, fun g g' h hg hg' hh => ?_, hneg, fun g h hg hh hw => ?_⟩
  · simp only [sec_103, symbol]
    ring
  · simp [sec_103, symbol]
  · refine valuation_mul_le_cancel_right w _ _ (2 * (g * g')) (mul_ne_zero h2 (mul_ne_zero hg hg')) ?_
    have e : (sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h) * (2 * (g * g')) =
        exists_integral_adjoint_separator D h * (δ (g * g') - g * δ g' - g' * δ g) := by
      simp only [sec_103, symbol, exists_integral_adjoint_separator, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e, map_mul, map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, map_mul]
    exact hmul g g'
  · by_cases hg1 : 1 + g = 0
    · have eg : g = -1 := by linear_combination hg1
      rw [hg1, zero_mul, zero_sub, eg, neg_one_mul, neg_neg]
      exact hneg h hh
    · refine valuation_mul_le_cancel_right w _ _ 2 h2 ?_
      have e : ((1 + g) * sec_103 D δ (1 + g) h - g * sec_103 D δ g h) * 2 =
          (δ (1 + g) - δ g) * exists_integral_adjoint_separator D h := by
        simp only [sec_103, symbol, exists_integral_adjoint_separator, Derivation.map_add, Derivation.map_one_eq_zero, zero_add]
        field_simp
        ring
      rw [e, map_mul, map_mul, mul_comm (w (exists_integral_adjoint_separator D h))]
      refine mul_le_mul' ?_ le_rfl
      have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
      rw [e2]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
      refine (log_height_add_le_of_finrank_le 1 g).trans ?_
      rw [map_one, max_eq_left hw, mul_one]

theorem valuation_symbol_add_error {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) (g h k : F)
    (hh : h ≠ 0) (hk : k ≠ 0) (hhk : h + k ≠ 0) :
    w ((h + k) * sec_103 D δ (h + k) g - h * sec_103 D δ h g - k * sec_103 D δ k g) ≤
      max (w h) (w k) * w (exists_integral_adjoint_separator D g) := by
  obtain ⟨log_height_add_le_of_finrank_le, -, -⟩ := hap
  simp only [Nat.cast_ofNat] at log_height_add_le_of_finrank_le
  by_cases hg : g = 0
  · subst hg
    simp [sec_103, symbol, exists_integral_adjoint_separator]
  have e : ((h + k) * sec_103 D δ (h + k) g - h * sec_103 D δ h g - k * sec_103 D δ k g) * 2 =
      (δ (h + k) - δ h - δ k) * exists_integral_adjoint_separator D g := by
    simp only [sec_103, symbol, exists_integral_adjoint_separator, Derivation.map_add]
    field_simp
    ring
  refine (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 h2))).1 ?_
  rw [← map_mul, e, map_mul]
  calc w (δ (h + k) - δ h - δ k) * w (exists_integral_adjoint_separator D g) ≤ w 2 * max (w h) (w k) * w (exists_integral_adjoint_separator D g) :=
        mul_le_mul' (log_height_add_le_of_finrank_le h k) le_rfl
    _ = max (w h) (w k) * w (exists_integral_adjoint_separator D g) * w 2 := by
        rw [mul_comm (w 2), mul_assoc, mul_assoc, mul_comm (w 2)]

theorem automorphy_factor_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ h, h ≠ 0 → w (sec_103 D δ 1 h) ≤ w (exists_integral_adjoint_separator D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w (sec_103 D δ g⁻¹ h + sec_103 D δ g h) ≤ w (exists_integral_adjoint_separator D h)) ∧
    (∀ x y, x ≠ 0 → y ≠ 0 →
      w (sec_103 D δ x y - sec_103 D δ (1 / y) (x / y)) ≤ max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) := by
  obtain ⟨hanti, homogeneous_component_eq_self_1, hmul, -, -⟩ := automorphy_factor_alternating D w δ hap h2
  obtain ⟨-, hmul', -⟩ := hap
  simp only [Nat.cast_ofNat] at hmul'
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul' 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have c1 : ∀ h, h ≠ 0 → w (sec_103 D δ 1 h) ≤ w (exists_integral_adjoint_separator D h) := by
    intro h hh
    refine valuation_mul_le_cancel_right w _ _ 2 h2 ?_
    have e : sec_103 D δ 1 h * 2 = δ 1 * exists_integral_adjoint_separator D h := by
      simp only [sec_103, symbol, exists_integral_adjoint_separator, Derivation.map_one_eq_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, mul_comm (w (exists_integral_adjoint_separator D h))]
    exact mul_le_mul' h1 le_rfl
  have c2 : ∀ g h, g ≠ 0 → h ≠ 0 → w (sec_103 D δ g⁻¹ h + sec_103 D δ g h) ≤ w (exists_integral_adjoint_separator D h) := by
    intro g h hg hh
    have hm := hmul g g⁻¹ h hg (inv_ne_zero hg) hh
    rw [mul_inv_cancel₀ hg] at hm
    have e : sec_103 D δ g⁻¹ h + sec_103 D δ g h =
        sec_103 D δ 1 h - (sec_103 D δ 1 h - sec_103 D δ g h - sec_103 D δ g⁻¹ h) := by ring
    rw [e]
    exact Valuation.map_sub_le _ (c1 h hh) hm
  have h_ne_zero_28 : ∀ y, y ≠ 0 → w (exists_integral_adjoint_separator D y⁻¹) = w (exists_integral_adjoint_separator D y) := by
    intro y hy
    have e := log_deriv_div_eq_sub_1 D (one_ne_zero : (1 : F) ≠ 0) hy
    rw [one_div, Derivation.map_one_eq_zero, zero_div, zero_sub] at e
    rw [e, Valuation.map_neg]
    rfl
  refine ⟨c1, c2, fun x y hx hy => ?_⟩
  have hyi : y⁻¹ ≠ 0 := inv_ne_zero hy
  have hA := hmul x y⁻¹ y⁻¹ hx hyi hyi
  rw [h_ne_zero_28 y hy] at hA
  have hB := c2 y x hy hx
  have e : sec_103 D δ x y - sec_103 D δ (1 / y) (x / y) =
      (sec_103 D δ (x * y⁻¹) y⁻¹ - sec_103 D δ x y⁻¹ - sec_103 D δ y⁻¹ y⁻¹) - (sec_103 D δ y⁻¹ x + sec_103 D δ y x) := by
    rw [one_div, div_eq_mul_inv]
    linear_combination (-1 : F) * hanti (x * y⁻¹) y⁻¹ + hanti y⁻¹ x + hanti x y + homogeneous_component_eq_self_1 y⁻¹
  rw [e]
  exact Valuation.map_sub_le _ (hA.trans (le_max_right _ _)) (hB.trans (le_max_left _ _))

theorem automorphy_factor_swap_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : sec_103 D δ h g = -sec_103 D δ g h := by
  simp only [sec_103, symbol]
  rw [mul_comm h g]
  ring

theorem log_deriv_inv_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : exists_integral_adjoint_separator D g⁻¹ = -exists_integral_adjoint_separator D g := by
  simp only [exists_integral_adjoint_separator]
  rw [D.leibniz_inv, smul_eq_mul]
  field_simp

theorem two_ne_zero_of_char_zero (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
  rwa [map_ofNat, map_zero] at h

theorem quadratic_ratio_mul_le {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F)
    (hfr : QuadraticValuationEstimates w δ q) (g x : F) (hg : g ≠ 0) : w (q g / g ^ 2 * x) ≤ w x := by
  rw [map_mul, map_div₀, map_pow]
  have hpos : (0 : Γ) < w g ^ 2 := pow_pos ((Valuation.pos_iff w).2 hg) 2
  have h1 : w (q g) / w g ^ 2 ≤ 1 := div_le_one_of_le₀ (hfr.bound g) (le_of_lt hpos)
  calc w (q g) / w g ^ 2 * w x ≤ 1 * w x := mul_le_mul' h1 le_rfl
    _ = w x := one_mul _

theorem gram_form_size_bounds : EquivariantRadialContraction → Val fun {_ F} _ _ _ D _ w δ q =>
    (∀ g h : F, gram_form_eq_quadratic_of_sum D δ q g h = gram_form_eq_quadratic_of_sum D δ q h g) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 → w (gram_form_eq_quadratic_of_sum D δ q g h) ≤ size D w δ g h ^ 2) ∧
    (∀ h : F, h ≠ 0 → w (gram_form_eq_quadratic_of_sum D δ q 1 h) ≤ w 2 * w (exists_integral_adjoint_separator D h) ^ 2) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 →
      w (gram_form_eq_quadratic_of_sum D δ q g⁻¹ h + gram_form_eq_quadratic_of_sum D δ q g h) ≤ w 2 * size D w δ g h ^ 2) := by
  intro hL K F _ _ _ _ _ D u hu w δ q exists_norm_reduction hap hfr
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_char_zero K F
  obtain ⟨hA1, hA2, -⟩ := automorphy_factor_bounds D w δ hap h2
  have h_loc_11455 := hL K F D u hu w δ q exists_norm_reduction hap hfr
  have hom1 : exists_integral_adjoint_separator D (1 : F) = 0 := by simp [exists_integral_adjoint_separator]
  have hsq : ∀ a b : Γ, a ≤ b → a ^ 2 ≤ b ^ 2 := fun a b hab => by
    rw [sq, sq]
    exact mul_le_mul' hab hab
  have bounded_field_representation_one : ∀ h : F, h ≠ 0 → w (gram_form_eq_quadratic_of_sum D δ q 1 h) ≤ w 2 * w (exists_integral_adjoint_separator D h) ^ 2 := by
    intro h hh
    have hs : size D w δ 1 h ≤ w (exists_integral_adjoint_separator D h) := by
      unfold size
      refine max_le (hA1 h hh) (max_le ?_ le_rfl)
      rw [hom1, map_zero]
      exact zero_le
    obtain ⟨hl, -⟩ := h_loc_11455 1 h 1 one_ne_zero hh one_ne_zero
    rw [mul_one, max_self] at hl
    have e : gram_form_eq_quadratic_of_sum D δ q 1 h - gram_form_eq_quadratic_of_sum D δ q 1 h - gram_form_eq_quadratic_of_sum D δ q 1 h = -gram_form_eq_quadratic_of_sum D δ q 1 h := by ring
    rw [e, Valuation.map_neg] at hl
    exact hl.trans (mul_le_mul' le_rfl (hsq _ _ hs))
  refine ⟨?_, ?_, bounded_field_representation_one, ?_⟩
  · intro g h
    simp only [gram_form_eq_quadratic_of_sum]
    rw [automorphy_factor_swap_3 D δ g h]
    ring
  · intro g h hg hh
    have hj : w (sec_103 D δ g h) ≤ size D w δ g h := le_max_left _ _
    have hg' : w (exists_integral_adjoint_separator D g) ≤ size D w δ g h := (le_max_left _ _).trans (le_max_right _ _)
    have hh' : w (exists_integral_adjoint_separator D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
    unfold gram_form_eq_quadratic_of_sum
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [map_pow]
      exact hsq _ _ hj
    · refine (quadratic_ratio_mul_le w δ q hfr g _ hg).trans ?_
      rw [map_pow]
      exact hsq _ _ hh'
    · refine (quadratic_ratio_mul_le w δ q hfr h _ hh).trans ?_
      rw [map_pow]
      exact hsq _ _ hg'
    · rw [map_mul, sq]
      exact mul_le_mul' hg' hh'
  · intro g h hg hh
    have hh' : w (exists_integral_adjoint_separator D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
    have log_height_le_of_size_bound : size D w δ g⁻¹ h ≤ size D w δ g h := by
      unfold size
      refine max_le ?_ (max_le ?_ (le_max_right _ _ |>.trans (le_max_right _ _)))
      · have e : sec_103 D δ g⁻¹ h = (sec_103 D δ g⁻¹ h + sec_103 D δ g h) - sec_103 D δ g h := by ring
        rw [e]
        exact Valuation.map_sub_le w ((hA2 g h hg hh).trans
          ((le_max_right _ _).trans (le_max_right _ _))) (le_max_left _ _)
      · rw [log_deriv_inv_9 D g hg, Valuation.map_neg]
        exact (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨hl, -⟩ := h_loc_11455 g h g⁻¹ hg hh (inv_ne_zero hg)
    rw [mul_inv_cancel₀ hg, max_eq_left log_height_le_of_size_bound] at hl
    have e : gram_form_eq_quadratic_of_sum D δ q g⁻¹ h + gram_form_eq_quadratic_of_sum D δ q g h =
        gram_form_eq_quadratic_of_sum D δ q 1 h - (gram_form_eq_quadratic_of_sum D δ q 1 h - gram_form_eq_quadratic_of_sum D δ q g h - gram_form_eq_quadratic_of_sum D δ q g⁻¹ h) := by ring
    rw [e]
    exact Valuation.map_sub_le w
      ((bounded_field_representation_one h hh).trans (mul_le_mul' le_rfl (hsq _ _ hh'))) hl

theorem small_pair_valuation_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) (x y : F)
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : w x < 1) (hy1 : w y < 1)
    (hb : w (x + y) = max (w x) (w y)) :
    x + y ≠ 0 ∧ 1 + (x + y) ≠ 0 ∧ w (1 + (x + y)) = 1 ∧
    w (exists_integral_adjoint_separator D (x + y)) ≤ max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) ∧
    w (exists_integral_adjoint_separator D (1 + (x + y))) ≤ max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) ∧
    w (sec_103 D δ x (x + y)) ≤ max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) ∧
    w (sec_103 D δ y (x + y)) ≤ max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) ∧
    w (sec_103 D δ x (1 + (x + y))) ≤ max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) ∧
    w (sec_103 D δ y (1 + (x + y))) ≤ max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) := by
  obtain ⟨dependent_of_height_axioms, homogeneous_component_eq_self_1, -, -, hshift⟩ := automorphy_factor_alternating D w δ hap h2
  have h_loc_12511 : w (sec_103 D δ x y) ≤ max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) :=
    le_max_left _ _
  have h_loc_19113 : w (exists_integral_adjoint_separator D x) ≤ max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) :=
    le_max_of_le_right (le_max_left _ _)
  have h_mem_436 : w (exists_integral_adjoint_separator D y) ≤ max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) :=
    le_max_of_le_right (le_max_right _ _)
  generalize max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) = M at h_loc_12511 h_loc_19113 h_mem_436 ⊢
  have hxpos : 0 < w x := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hx)
  have h_lt_1018 : 0 < w (x + y) := by rw [hb]; exact lt_max_of_lt_left hxpos
  have analytic_polynomial_condition_of_special_linear : x + y ≠ 0 := (Valuation.ne_zero_iff w).1 h_lt_1018.ne'
  have hb1 : w (x + y) < 1 := by rw [hb]; exact max_lt hx1 hy1
  have hxb : w x ≤ w (x + y) := by rw [hb]; exact le_max_left _ _
  have hyb : w y ≤ w (x + y) := by rw [hb]; exact le_max_right _ _
  have hP : w (1 + (x + y)) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rwa [map_one]), map_one]
  have hP0 : 1 + (x + y) ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [hP]; exact one_ne_zero)
  have cancel : ∀ t : Γ, w (x + y) * t ≤ w (x + y) * M → t ≤ M := fun t h =>
    (mul_le_mul_iff_of_pos_left h_lt_1018).1 h
  have h_loc_25128 : w (exists_integral_adjoint_separator D (x + y)) ≤ M := by
    have e1 : (x + y) * exists_integral_adjoint_separator D (x + y) = x * exists_integral_adjoint_separator D x + y * exists_integral_adjoint_separator D y := by
      simp only [exists_integral_adjoint_separator]
      rw [map_add D x y]
      field_simp
    apply cancel
    rw [← Valuation.map_mul, e1]
    refine Valuation.map_add_le w ?_ ?_
    · rw [Valuation.map_mul]; exact mul_le_mul' hxb h_loc_19113
    · rw [Valuation.map_mul]; exact mul_le_mul' hyb h_mem_436
  have h_le_4539 : w (exists_integral_adjoint_separator D (1 + (x + y))) ≤ M := by
    have e2 : (1 + (x + y)) * exists_integral_adjoint_separator D (1 + (x + y)) = (x + y) * exists_integral_adjoint_separator D (x + y) := by
      simp only [exists_integral_adjoint_separator]
      rw [map_add D 1 (x + y), Derivation.map_one_eq_zero, zero_add]
      field_simp
    have h3 := congrArg w e2
    rw [Valuation.map_mul w (1 + (x + y)), hP, one_mul, Valuation.map_mul] at h3
    rw [h3]
    calc w (x + y) * w (exists_integral_adjoint_separator D (x + y)) ≤ 1 * M := mul_le_mul' hb1.le h_loc_25128
      _ = M := one_mul M
  have h_loc_6251 : ∀ g, g ≠ 0 → w (exists_integral_adjoint_separator D g) ≤ M → w (x * sec_103 D δ x g) ≤ w (x + y) * M →
      w (y * sec_103 D δ y g) ≤ w (x + y) * M → w (sec_103 D δ (x + y) g) ≤ M := by
    intro g hg h_le_8841 h1 h3
    apply cancel
    rw [← Valuation.map_mul]
    have s := valuation_symbol_add_error D w δ hap h2 g x y hx hy analytic_polynomial_condition_of_special_linear
    rw [← hb] at s
    have e : (x + y) * sec_103 D δ (x + y) g = ((x + y) * sec_103 D δ (x + y) g - x * sec_103 D δ x g -
        y * sec_103 D δ y g) + x * sec_103 D δ x g + y * sec_103 D δ y g := by ring
    rw [e]
    refine Valuation.map_add_le w (Valuation.map_add_le w (s.trans ?_) h1) h3
    exact mul_le_mul' le_rfl h_le_8841
  have h_le_3323 : w (sec_103 D δ (x + y) x) ≤ M := by
    refine h_loc_6251 x hx h_loc_19113 ?_ ?_
    · rw [homogeneous_component_eq_self_1 x, mul_zero, map_zero]; exact zero_le
    · rw [dependent_of_height_axioms x y, Valuation.map_mul, Valuation.map_neg]; exact mul_le_mul' hyb h_loc_12511
  have h_le_3529 : w (sec_103 D δ (x + y) y) ≤ M := by
    refine h_loc_6251 y hy h_mem_436 ?_ ?_
    · rw [Valuation.map_mul]; exact mul_le_mul' hxb h_loc_12511
    · rw [homogeneous_component_eq_self_1 y, mul_zero, map_zero]; exact zero_le
  have h_loc_1105 : ∀ g, g ≠ 0 → w (exists_integral_adjoint_separator D g) ≤ M → w (sec_103 D δ (x + y) g) ≤ M →
      w (sec_103 D δ (1 + (x + y)) g) ≤ M := by
    intro g hg h_le_8841 hbg
    have s := hshift (x + y) g analytic_polynomial_condition_of_special_linear hg hb1.le
    have e : (1 + (x + y)) * sec_103 D δ (1 + (x + y)) g = ((1 + (x + y)) * sec_103 D δ (1 + (x + y)) g -
        (x + y) * sec_103 D δ (x + y) g) + (x + y) * sec_103 D δ (x + y) g := by ring
    have h3 := congrArg w e
    rw [Valuation.map_mul w (1 + (x + y)), hP, one_mul] at h3
    rw [h3]
    refine Valuation.map_add_le w (s.trans h_le_8841) ?_
    rw [Valuation.map_mul]
    calc w (x + y) * w (sec_103 D δ (x + y) g) ≤ 1 * M := mul_le_mul' hb1.le hbg
      _ = M := one_mul M
  refine ⟨analytic_polynomial_condition_of_special_linear, hP0, hP, h_loc_25128, h_le_4539, ?_, ?_, ?_, ?_⟩
  · rw [dependent_of_height_axioms (x + y) x, Valuation.map_neg]; exact h_le_3323
  · rw [dependent_of_height_axioms (x + y) y, Valuation.map_neg]; exact h_le_3529
  · rw [dependent_of_height_axioms (1 + (x + y)) x, Valuation.map_neg]; exact h_loc_1105 x hx h_loc_19113 h_le_3323
  · rw [dependent_of_height_axioms (1 + (x + y)) y, Valuation.map_neg]; exact h_loc_1105 y hy h_mem_436 h_le_3529

theorem gram_neg_swap_error_bound : EquivariantRadialContraction → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y : F, x ≠ 0 → y ≠ 0 →
    w (gram_form_eq_quadratic_of_sum D δ q (-y) (-x) - (gram_form_eq_quadratic_of_sum D δ q x y + exists_integral_adjoint_separator D x ^ 2 + exists_integral_adjoint_separator D y ^ 2)) ≤
      w 2 * max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q exists_norm_reduction hap hfr x y hx hy
  have hL' := hL K F D u hu w δ q exists_norm_reduction hap hfr
  have h2 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  obtain ⟨halt, -, hmul, hneg, -⟩ := automorphy_factor_alternating D w δ hap h2
  set M := max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) with hM
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hnx : -x ≠ 0 := neg_ne_zero.2 hx
  have hom : exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by simp only [exists_integral_adjoint_separator, map_neg, neg_div_neg_eq]
  have hom1 : exists_integral_adjoint_separator D (-1 : F) = 0 := by simp [exists_integral_adjoint_separator]
  have h_loc_12511 : w (sec_103 D δ x y) ≤ M := le_max_left _ _
  have h_loc_19113 : w (exists_integral_adjoint_separator D x) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h_mem_436 : w (exists_integral_adjoint_separator D y) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hsym : ∀ g h : F, gram_form_eq_quadratic_of_sum D δ q g h = gram_form_eq_quadratic_of_sum D δ q h g := by
    intro g h
    simp only [gram_form_eq_quadratic_of_sum]
    rw [halt g h]
    ring
  have h_loc_13677 : w (sec_103 D δ (-x) y) ≤ M := by
    have e : sec_103 D δ (-x) y = (sec_103 D δ ((-1) * x) y - sec_103 D δ (-1) y - sec_103 D δ x y) +
        sec_103 D δ (-1) y + sec_103 D δ x y := by rw [neg_one_mul]; ring
    rw [e]
    refine (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) h_loc_12511)
    · exact (hmul (-1) x y hm1 hx hy).trans h_mem_436
    · exact (hneg y hy).trans h_mem_436
  have s1 : size D w δ (-1) (-x) ≤ M := by
    refine max_le ((hneg (-x) hnx).trans ?_) (max_le ?_ ?_)
    · rw [hom]; exact h_loc_19113
    · rw [hom1, map_zero]; exact zero_le
    · rw [hom]; exact h_loc_19113
  have s2 : size D w δ y (-x) ≤ M := by
    refine max_le ?_ (max_le h_mem_436 ?_)
    · rw [halt (-x) y, Valuation.map_neg]; exact h_loc_13677
    · rw [hom]; exact h_loc_19113
  have mul_vec_eq_zero_of_det_ne_zero : size D w δ (-1) y ≤ M := by
    refine max_le ((hneg y hy).trans h_mem_436) (max_le ?_ h_mem_436)
    rw [hom1, map_zero]; exact zero_le
  have determinant_product_equations_of_pos : size D w δ x y ≤ M := le_rfl
  have e1 := (hL' (-1) (-x) y hm1 hnx hy).1
  have e2 := (hL' (-1) (-x) y hm1 hnx hy).2.1
  have spe_100 := (hL' (-1) y x hm1 hy hx).1
  have finite_prime_condition_of_max_valuation_diff := (hL' (-1) y x hm1 hy hx).2.1
  have evr_100 : w (gram_form_eq_quadratic_of_sum D δ q ((-1) * y) (-x) - gram_form_eq_quadratic_of_sum D δ q (-1) (-x) - gram_form_eq_quadratic_of_sum D δ q y (-x)) ≤
      w 2 * M ^ 2 := e1.trans (by gcongr; exact max_le s1 s2)
  have blm_100 : w (gram_form_eq_quadratic_of_sum D δ q (-1) (-x) - exists_integral_adjoint_separator D (-x) ^ 2) ≤ w 2 * M ^ 2 := by
    refine e2.trans ?_
    rw [hom]
    gcongr
  have def_100 : w (gram_form_eq_quadratic_of_sum D δ q ((-1) * x) y - gram_form_eq_quadratic_of_sum D δ q (-1) y - gram_form_eq_quadratic_of_sum D δ q x y) ≤ w 2 * M ^ 2 :=
    spe_100.trans (by gcongr; exact max_le mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos)
  have par_102 : w (gram_form_eq_quadratic_of_sum D δ q (-1) y - exists_integral_adjoint_separator D y ^ 2) ≤ w 2 * M ^ 2 := finite_prime_condition_of_max_valuation_diff.trans (by gcongr)
  have key : gram_form_eq_quadratic_of_sum D δ q (-y) (-x) - (gram_form_eq_quadratic_of_sum D δ q x y + exists_integral_adjoint_separator D x ^ 2 + exists_integral_adjoint_separator D y ^ 2) =
      ((gram_form_eq_quadratic_of_sum D δ q ((-1) * y) (-x) - gram_form_eq_quadratic_of_sum D δ q (-1) (-x) - gram_form_eq_quadratic_of_sum D δ q y (-x)) +
        (gram_form_eq_quadratic_of_sum D δ q (-1) (-x) - exists_integral_adjoint_separator D (-x) ^ 2)) +
      ((gram_form_eq_quadratic_of_sum D δ q ((-1) * x) y - gram_form_eq_quadratic_of_sum D δ q (-1) y - gram_form_eq_quadratic_of_sum D δ q x y) +
        (gram_form_eq_quadratic_of_sum D δ q (-1) y - exists_integral_adjoint_separator D y ^ 2)) := by
    rw [neg_one_mul, neg_one_mul, hom, hsym y (-x)]
    ring
  rw [key]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ evr_100 blm_100) (Valuation.map_add_le _ def_100 par_102)

theorem log_deriv_inv_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : exists_integral_adjoint_separator D g⁻¹ = -exists_integral_adjoint_separator D g := by
  simp only [exists_integral_adjoint_separator, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem log_deriv_mul_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    exists_integral_adjoint_separator D (g * h) = exists_integral_adjoint_separator D g + exists_integral_adjoint_separator D h := by
  simp only [exists_integral_adjoint_separator, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem gram_normalized_swap_bound : EquivariantRadialContraction → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) →
    w (gram_form_eq_quadratic_of_sum D δ q (y / (1 + (x + y))) (x / (1 + (x + y))) - (gram_form_eq_quadratic_of_sum D δ q x y -
      gram_form_eq_quadratic_of_sum D δ q x (1 + (x + y)) - gram_form_eq_quadratic_of_sum D δ q y (1 + (x + y)) + exists_integral_adjoint_separator D (1 + (x + y)) ^ 2)) ≤
      w 2 * max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y hx hy hx1 hy1 hb
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  obtain ⟨-, hP0, -, -, h_le_4539, -, -, h_arg_13171, h_arg_8340⟩ :=
    small_pair_valuation_estimate D w δ hap h_loc_7101 x y hx hy hx1 hy1 hb
  obtain ⟨hanti, homogeneous_component_eq_self_1, log_height_add_le_of_finrank_le, -, -⟩ := automorphy_factor_alternating D w δ hap h_loc_7101
  obtain ⟨-, hinv, -⟩ := automorphy_factor_bounds D w δ hap h_loc_7101
  obtain ⟨hsym, -, -, h_loc_12530⟩ := gram_form_size_bounds hL K F D u hu w δ q h2 hap hfr
  have hL' := hL K F D u hu w δ q h2 hap hfr
  rw [div_eq_mul_inv, div_eq_mul_inv]
  set P := 1 + (x + y) with h_loc_20177
  set M := max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) with hM
  have hPi : P⁻¹ ≠ 0 := inv_ne_zero hP0
  have h_ne_zero_809 : x * P⁻¹ ≠ 0 := mul_ne_zero hx hPi
  have h_le_1941 : w (exists_integral_adjoint_separator D x) ≤ M := le_max_of_le_right (le_max_left _ _)
  have h_le_4711 : w (exists_integral_adjoint_separator D y) ≤ M := le_max_of_le_right (le_max_right _ _)
  have h_le_3372 : w (sec_103 D δ x y) ≤ M := le_max_left _ _
  have h_le_6223 : w (exists_integral_adjoint_separator D P⁻¹) ≤ M := by
    rw [log_deriv_inv_10 D P hP0, Valuation.map_neg]
    exact h_le_4539
  have h_le_7342 : w (exists_integral_adjoint_separator D (x * P⁻¹)) ≤ M := by
    rw [log_deriv_mul_4 D x P⁻¹ hx hPi]
    exact Valuation.map_add_le _ h_le_1941 h_le_6223
  have h_le_1188 : w (sec_103 D δ P y) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact h_arg_8340
  have h_le_887 : w (sec_103 D δ P x) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact h_arg_13171
  have h_le_624 : w (sec_103 D δ P⁻¹ y) ≤ M := by
    have e : sec_103 D δ P⁻¹ y = (sec_103 D δ P⁻¹ y + sec_103 D δ P y) - sec_103 D δ P y := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((hinv P y hP0 hy).trans h_le_4711) h_le_1188
  have h_le_6583 : w (sec_103 D δ P⁻¹ x) ≤ M := by
    have e : sec_103 D δ P⁻¹ x = (sec_103 D δ P⁻¹ x + sec_103 D δ P x) - sec_103 D δ P x := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((hinv P x hP0 hx).trans h_le_1941) h_le_887
  have h_le_1986 : w (sec_103 D δ x P⁻¹) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact h_le_6583
  have h_le_8608 : w (sec_103 D δ P⁻¹ P⁻¹) ≤ M := by
    rw [homogeneous_component_eq_self_1, map_zero]
    exact zero_le
  have h_le_5175 : w (sec_103 D δ (x * P⁻¹) y) ≤ M := by
    have e : sec_103 D δ (x * P⁻¹) y = (sec_103 D δ (x * P⁻¹) y - sec_103 D δ x y - sec_103 D δ P⁻¹ y) +
        sec_103 D δ x y + sec_103 D δ P⁻¹ y := by ring
    rw [e]
    exact Valuation.map_add_le _
      (Valuation.map_add_le _ ((log_height_add_le_of_finrank_le x P⁻¹ y hx hPi hy).trans h_le_4711) h_le_3372) h_le_624
  have h_le_8670 : w (sec_103 D δ y (x * P⁻¹)) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact h_le_5175
  have h_le_2090 : w (sec_103 D δ (x * P⁻¹) P⁻¹) ≤ M := by
    have e : sec_103 D δ (x * P⁻¹) P⁻¹ = (sec_103 D δ (x * P⁻¹) P⁻¹ - sec_103 D δ x P⁻¹ - sec_103 D δ P⁻¹ P⁻¹) +
        sec_103 D δ x P⁻¹ + sec_103 D δ P⁻¹ P⁻¹ := by ring
    rw [e]
    exact Valuation.map_add_le _
      (Valuation.map_add_le _ ((log_height_add_le_of_finrank_le x P⁻¹ P⁻¹ hx hPi hPi).trans h_le_6223) h_le_1986) h_le_8608
  have h_le_7230 : w (sec_103 D δ P⁻¹ (x * P⁻¹)) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact h_le_2090
  have log_height_le_of_size_bound : ∀ g h : F, w (sec_103 D δ g h) ≤ M → w (exists_integral_adjoint_separator D g) ≤ M → w (exists_integral_adjoint_separator D h) ≤ M →
      size D w δ g h ≤ M := fun g h a b c => max_le a (max_le b c)
  have hsq : ∀ a b : Γ, a ≤ M → b ≤ M → w 2 * max a b ^ 2 ≤ w 2 * M ^ 2 :=
    fun a b ha hb => mul_le_mul' le_rfl (pow_le_pow_left' (max_le ha hb) 2)
  have evr_100 := ((hL' y (x * P⁻¹) P⁻¹ hy h_ne_zero_809 hPi).1).trans
    (hsq _ _ (log_height_le_of_size_bound _ _ h_le_8670 h_le_4711 h_le_7342) (log_height_le_of_size_bound _ _ h_le_7230 h_le_6223 h_le_7342))
  have blm_100 := ((hL' x y P⁻¹ hx hy hPi).1).trans
    (hsq _ _ (log_height_le_of_size_bound _ _ h_le_3372 h_le_1941 h_le_4711) (log_height_le_of_size_bound _ _ h_le_624 h_le_6223 h_le_4711))
  have def_100 := ((hL' x P⁻¹ P⁻¹ hx hPi hPi).1).trans
    (hsq _ _ (log_height_le_of_size_bound _ _ h_le_1986 h_le_1941 h_le_6223) (log_height_le_of_size_bound _ _ h_le_8608 h_le_6223 h_le_6223))
  have par_102 := (h_loc_12530 P y hP0 hy).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (log_height_le_of_size_bound _ _ h_le_1188 h_le_4539 h_le_4711) 2))
  have auxiliary_height_bound := (h_loc_12530 P x hP0 hx).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (log_height_le_of_size_bound _ _ h_le_887 h_le_4539 h_le_1941) 2))
  have polynomial_matrix_data_1 := ((hL' P⁻¹ P⁻¹ P⁻¹ hPi hPi hPi).2.2.1).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' h_le_6223 2))
  have subgroup_image_eq_orbit : exists_integral_adjoint_separator D P⁻¹ ^ 2 = exists_integral_adjoint_separator D P ^ 2 := by rw [log_deriv_inv_10 D P hP0, neg_sq]
  have key : gram_form_eq_quadratic_of_sum D δ q (y * P⁻¹) (x * P⁻¹) -
      (gram_form_eq_quadratic_of_sum D δ q x y - gram_form_eq_quadratic_of_sum D δ q x P - gram_form_eq_quadratic_of_sum D δ q y P + exists_integral_adjoint_separator D P ^ 2) =
      (gram_form_eq_quadratic_of_sum D δ q (y * P⁻¹) (x * P⁻¹) - gram_form_eq_quadratic_of_sum D δ q y (x * P⁻¹) - gram_form_eq_quadratic_of_sum D δ q P⁻¹ (x * P⁻¹)) +
      (gram_form_eq_quadratic_of_sum D δ q (x * P⁻¹) y - gram_form_eq_quadratic_of_sum D δ q x y - gram_form_eq_quadratic_of_sum D δ q P⁻¹ y) +
      (gram_form_eq_quadratic_of_sum D δ q (x * P⁻¹) P⁻¹ - gram_form_eq_quadratic_of_sum D δ q x P⁻¹ - gram_form_eq_quadratic_of_sum D δ q P⁻¹ P⁻¹) +
      (gram_form_eq_quadratic_of_sum D δ q P⁻¹ y + gram_form_eq_quadratic_of_sum D δ q P y) + (gram_form_eq_quadratic_of_sum D δ q P⁻¹ x + gram_form_eq_quadratic_of_sum D δ q P x) +
      (gram_form_eq_quadratic_of_sum D δ q P⁻¹ P⁻¹ - exists_integral_adjoint_separator D P⁻¹ ^ 2) := by
    linear_combination hsym y (x * P⁻¹) + hsym P⁻¹ (x * P⁻¹) + hsym x P⁻¹ - hsym P y -
      hsym P x + subgroup_image_eq_orbit
  rw [key]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (Valuation.map_add_le _ evr_100 blm_100) def_100) par_102) auxiliary_height_bound) polynomial_matrix_data_1

theorem gram_mul_error {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (h2 : (2 : F) ≠ 0)
    (L1 : ∀ g h g' : F, g ≠ 0 → h ≠ 0 → g' ≠ 0 →
      w (gram_form_eq_quadratic_of_sum D δ q (g * g') h - gram_form_eq_quadratic_of_sum D δ q g h - gram_form_eq_quadratic_of_sum D δ q g' h) ≤
        w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2)
    (exponential_coordinate_list : ∀ g h : F, g ≠ 0 → h ≠ 0 → w h ≤ 1 → w (1 + h) = 1 →
      w ((1 + h) ^ 2 * gram_form_eq_quadratic_of_sum D δ q g (1 + h) - h ^ 2 * gram_form_eq_quadratic_of_sum D δ q g h -
        h * exists_integral_adjoint_separator D g * (exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D g)) ≤
        w 2 * max (w (sec_103 D δ g (1 + h))) (w (exists_integral_adjoint_separator D g)) * w (exists_integral_adjoint_separator D g))
    (h_arg_2748 : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (gram_form_eq_quadratic_of_sum D δ q g h) ≤ size D w δ g h ^ 2)
    (h_arg_3482 : ∀ g h : F, g ≠ 0 → h ≠ 0 →
      w (gram_form_eq_quadratic_of_sum D δ q g⁻¹ h + gram_form_eq_quadratic_of_sum D δ q g h) ≤ w 2 * size D w δ g h ^ 2)
    (number_field_matrix_condition_7 : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (sec_103 D δ g⁻¹ h + sec_103 D δ g h) ≤ w (exists_integral_adjoint_separator D h))
    (g x y : F) (hg : g ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0)
    (hyx : w y ≤ w x) (hb : w (x + y) = w x) :
    w ((x + y) ^ 2 * gram_form_eq_quadratic_of_sum D δ q g (x + y) - x ^ 2 * gram_form_eq_quadratic_of_sum D δ q g x -
      y ^ 2 * gram_form_eq_quadratic_of_sum D δ q g y - x * y * exists_integral_adjoint_separator D g * (exists_integral_adjoint_separator D x + exists_integral_adjoint_separator D y + exists_integral_adjoint_separator D g)) ≤
      w 2 * w x ^ 2 * max (max (w (sec_103 D δ g x)) (w (sec_103 D δ g y)))
        (max (w (exists_integral_adjoint_separator D g)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y)))) ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = max (max (w (sec_103 D δ g x)) (w (sec_103 D δ g y)))
      (max (w (exists_integral_adjoint_separator D g)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y)))) := ⟨_, rfl⟩
  rw [← hS]
  have sjx : w (sec_103 D δ g x) ≤ S := hS ▸ le_max_of_le_left (le_max_left _ _)
  have h_le_7431 : w (sec_103 D δ g y) ≤ S := hS ▸ le_max_of_le_left (le_max_right _ _)
  have h_le_7939 : w (exists_integral_adjoint_separator D g) ≤ S := hS ▸ le_max_of_le_right (le_max_left _ _)
  have h_le_7590 : w (exists_integral_adjoint_separator D x) ≤ S := hS ▸ le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h_le_4548 : w (exists_integral_adjoint_separator D y) ≤ S := hS ▸ le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have anti : ∀ a b : F, sec_103 D δ a b = -sec_103 D δ b a := fun a b => by
    unfold sec_103 symbol
    ring
  have sym : ∀ a b : F, gram_form_eq_quadratic_of_sum D δ q a b = gram_form_eq_quadratic_of_sum D δ q b a := fun a b => by
    unfold gram_form_eq_quadratic_of_sum
    rw [anti a b]
    ring
  have h_loc_72 : ∀ a b : F, w (sec_103 D δ a b) = w (sec_103 D δ b a) := fun a b => by
    rw [anti, Valuation.map_neg]
  obtain ⟨-, -, jacobian_chain_rule, -, h_arg_11231⟩ := automorphy_factor_alternating D w δ hap h2
  obtain ⟨t, ht⟩ : ∃ t, t = y * x⁻¹ := ⟨_, rfl⟩
  have field_condition_of_dehomogenization_1 : y = x * t := by
    rw [ht]
    field_simp
  have exc_101 : t ≠ 0 := by
    rw [ht]
    exact mul_ne_zero hy (inv_ne_zero hx)
  have hx0 : 0 < w x := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hxt : x * (1 + t) = x + y := by
    rw [field_condition_of_dehomogenization_1]
    ring
  have h1t : 1 + t ≠ 0 := by
    intro h
    apply hxy
    rw [← hxt, h, mul_zero]
  have wt : w t ≤ 1 := by
    have h : w x * w t ≤ w x * 1 := by
      rw [← map_mul, ← field_condition_of_dehomogenization_1, mul_one]
      exact hyx
    exact le_of_mul_le_mul_left h hx0
  have h_loc_20969 : w (1 + t) = 1 := by
    have h : w x * w (1 + t) = w x * 1 := by
      rw [← map_mul, hxt, hb, mul_one]
    exact mul_left_cancel₀ (ne_of_gt hx0) h
  have h_loc_19803 : exists_integral_adjoint_separator D t = exists_integral_adjoint_separator D y - exists_integral_adjoint_separator D x := by
    rw [ht, ← div_eq_mul_inv, log_deriv_div_eq_sub_1 D hy hx]
    rfl
  have oinv : exists_integral_adjoint_separator D x⁻¹ = -exists_integral_adjoint_separator D x := by
    rw [← one_div, log_deriv_div_eq_sub_1 D one_ne_zero hx, Derivation.map_one_eq_zero]
    unfold exists_integral_adjoint_separator
    ring
  have h_le_4715 : w (exists_integral_adjoint_separator D t) ≤ S := by
    rw [h_loc_19803]
    exact Valuation.map_sub_le _ h_le_4548 h_le_7590
  have h_le_1282 : w (exists_integral_adjoint_separator D (1 + t)) ≤ S := by
    have e : exists_integral_adjoint_separator D (1 + t) = t * exists_integral_adjoint_separator D t / (1 + t) := by
      unfold exists_integral_adjoint_separator
      rw [map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
    rw [e, map_div₀, h_loc_20969, div_one, map_mul]
    exact (mul_le_mul' wt h_le_4715).trans (one_mul S).le
  have h_le_5466 : w (sec_103 D δ x⁻¹ g) ≤ S := by
    have e : sec_103 D δ x⁻¹ g = (sec_103 D δ x⁻¹ g + sec_103 D δ x g) - sec_103 D δ x g := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((number_field_matrix_condition_7 x g hx hg).trans h_le_7939) (by rw [h_loc_72]; exact sjx)
  have h_le_2757 : w (sec_103 D δ t g) ≤ S := by
    have e : sec_103 D δ t g = (sec_103 D δ (y * x⁻¹) g - sec_103 D δ y g - sec_103 D δ x⁻¹ g) +
        sec_103 D δ y g + sec_103 D δ x⁻¹ g := by
      rw [ht]
      ring
    rw [e]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) h_le_5466
    · exact (jacobian_chain_rule y x⁻¹ g hy (inv_ne_zero hx) hg).trans h_le_7939
    · rw [h_loc_72]
      exact h_le_7431
  have h_le_7680 : w (sec_103 D δ (1 + t) g) ≤ S := by
    have e : (1 + t) * sec_103 D δ (1 + t) g =
        ((1 + t) * sec_103 D δ (1 + t) g - t * sec_103 D δ t g) + t * sec_103 D δ t g := by ring
    have h := congrArg w e
    rw [map_mul, h_loc_20969, one_mul] at h
    rw [h]
    refine Valuation.map_add_le _ ((h_arg_11231 t g exc_101 hg wt).trans h_le_7939) ?_
    rw [map_mul]
    exact (mul_le_mul' wt h_le_2757).trans (one_mul S).le
  have h_le_1825 : size D w δ x g ≤ S := max_le (by rw [h_loc_72]; exact sjx) (max_le h_le_7590 h_le_7939)
  have h_le_512 : size D w δ (1 + t) g ≤ S := max_le h_le_7680 (max_le h_le_1282 h_le_7939)
  have h_le_423 : size D w δ y g ≤ S := max_le (by rw [h_loc_72]; exact h_le_7431) (max_le h_le_4548 h_le_7939)
  have exists_specialization_preserving_predicate : size D w δ x⁻¹ g ≤ S :=
    max_le h_le_5466 (max_le (by rw [oinv, Valuation.map_neg]; exact h_le_7590) h_le_7939)
  have h_le_830 : size D w δ g x ≤ S := max_le sjx (max_le h_le_7939 h_le_7590)
  have number_field_polynomial_4 : w (gram_form_eq_quadratic_of_sum D δ q g (x + y) - gram_form_eq_quadratic_of_sum D δ q g x - gram_form_eq_quadratic_of_sum D δ q g (1 + t)) ≤
      w 2 * S ^ 2 := by
    have h := L1 x g (1 + t) hx hg h1t
    rw [hxt, sym (x + y) g, sym x g, sym (1 + t) g] at h
    refine h.trans ?_
    gcongr
    exact max_le h_le_1825 h_le_512
  have double_block_equiv_1 : w ((1 + t) ^ 2 * gram_form_eq_quadratic_of_sum D δ q g (1 + t) - t ^ 2 * gram_form_eq_quadratic_of_sum D δ q g t -
      t * exists_integral_adjoint_separator D g * (exists_integral_adjoint_separator D y - exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D g)) ≤ w 2 * S ^ 2 := by
    have h := exponential_coordinate_list g t hg exc_101 wt h_loc_20969
    rw [h_loc_19803] at h
    refine h.trans ?_
    rw [sq, ← mul_assoc]
    gcongr
    exact max_le (by rw [h_loc_72]; exact h_le_7680) h_le_7939
  have specialize_rename_eq_aeval : w (gram_form_eq_quadratic_of_sum D δ q g t - gram_form_eq_quadratic_of_sum D δ q g y + gram_form_eq_quadratic_of_sum D δ q g x) ≤ w 2 * S ^ 2 := by
    have e : gram_form_eq_quadratic_of_sum D δ q g t - gram_form_eq_quadratic_of_sum D δ q g y + gram_form_eq_quadratic_of_sum D δ q g x =
        (gram_form_eq_quadratic_of_sum D δ q (y * x⁻¹) g - gram_form_eq_quadratic_of_sum D δ q y g - gram_form_eq_quadratic_of_sum D δ q x⁻¹ g) +
        (gram_form_eq_quadratic_of_sum D δ q x⁻¹ g + gram_form_eq_quadratic_of_sum D δ q x g) := by
      rw [sym (y * x⁻¹) g, sym y g, sym x⁻¹ g, sym x g, ht]
      ring
    rw [e]
    refine Valuation.map_add_le _ ((L1 y g x⁻¹ hy hg (inv_ne_zero hx)).trans ?_)
      ((h_arg_3482 x g hx hg).trans ?_)
    · gcongr
      exact max_le h_le_423 exists_specialization_preserving_predicate
    · gcongr
  have submodule_criterion_eq : w (gram_form_eq_quadratic_of_sum D δ q g x - exists_integral_adjoint_separator D g * exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D g ^ 2) ≤ S ^ 2 := by
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · exact (h_arg_2748 g x hg hx).trans (by gcongr)
    · rw [map_mul, sq]
      exact mul_le_mul' h_le_7939 h_le_7590
    · rw [map_pow]
      gcongr
  have key : (x + y) ^ 2 * gram_form_eq_quadratic_of_sum D δ q g (x + y) - x ^ 2 * gram_form_eq_quadratic_of_sum D δ q g x -
      y ^ 2 * gram_form_eq_quadratic_of_sum D δ q g y - x * y * exists_integral_adjoint_separator D g * (exists_integral_adjoint_separator D x + exists_integral_adjoint_separator D y + exists_integral_adjoint_separator D g) =
      (x + y) ^ 2 * (gram_form_eq_quadratic_of_sum D δ q g (x + y) - gram_form_eq_quadratic_of_sum D δ q g x - gram_form_eq_quadratic_of_sum D δ q g (1 + t)) +
      x ^ 2 * ((1 + t) ^ 2 * gram_form_eq_quadratic_of_sum D δ q g (1 + t) - t ^ 2 * gram_form_eq_quadratic_of_sum D δ q g t -
        t * exists_integral_adjoint_separator D g * (exists_integral_adjoint_separator D y - exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D g)) +
      y ^ 2 * (gram_form_eq_quadratic_of_sum D δ q g t - gram_form_eq_quadratic_of_sum D δ q g y + gram_form_eq_quadratic_of_sum D δ q g x) +
      2 * x * y * (gram_form_eq_quadratic_of_sum D δ q g x - exists_integral_adjoint_separator D g * exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D g ^ 2) := by
    linear_combination (gram_form_eq_quadratic_of_sum D δ q g (1 + t) * (2 * x + x * t + y) -
      gram_form_eq_quadratic_of_sum D δ q g t * (y + x * t) - x * exists_integral_adjoint_separator D g * (exists_integral_adjoint_separator D y - exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D g)) * field_condition_of_dehomogenization_1
  rw [key]
  have ac : ∀ a : Γ, w x ^ 2 * (w 2 * a) = w 2 * w x ^ 2 * a := fun a => by
    rw [mul_left_comm, mul_assoc]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_mul, map_pow, hb, ← ac]
    exact mul_le_mul' le_rfl number_field_polynomial_4
  · rw [map_mul, map_pow, ← ac]
    exact mul_le_mul' le_rfl double_block_equiv_1
  · rw [map_mul, map_pow, ← ac]
    exact mul_le_mul' (pow_le_pow_left' hyx 2) specialize_rename_eq_aeval
  · rw [map_mul, map_mul, map_mul, sq (w x), ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl hyx) submodule_criterion_eq


theorem gram_weighted_difference : EquivariantRadialContraction → Val fun {_ F} _ _ _ D _ w δ q => ∀ g x y : F, g ≠ 0 → x ≠ 0 →
    y ≠ 0 → x + y ≠ 0 → w (x + y) = max (w x) (w y) →
    w ((x + y) ^ 2 * gram_form_eq_quadratic_of_sum D δ q g (x + y) - x ^ 2 * gram_form_eq_quadratic_of_sum D δ q g x - y ^ 2 * gram_form_eq_quadratic_of_sum D δ q g y -
      x * y * exists_integral_adjoint_separator D g * (exists_integral_adjoint_separator D x + exists_integral_adjoint_separator D y + exists_integral_adjoint_separator D g)) ≤
      w 2 * w (x + y) ^ 2 * max (max (w (sec_103 D δ g x)) (w (sec_103 D δ g y)))
        (max (w (exists_integral_adjoint_separator D g)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y)))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h_le_2238 hap hfr g x y hg hx hy hxy hb
  have h2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have L := hL K F D u hu w δ q h_le_2238 hap hfr
  obtain ⟨-, h_arg_2748, -, h_arg_3482⟩ := gram_form_size_bounds hL K F D u hu w δ q h_le_2238 hap hfr
  obtain ⟨-, number_field_matrix_condition_7, -⟩ := automorphy_factor_bounds D w δ hap h2
  have L1 := fun a b c (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) => (L a b c ha hb hc).1
  have exponential_coordinate_list := fun a b (ha : a ≠ 0) (hb : b ≠ 0) => (L a b a ha hb ha).2.2.2
  rcases le_total (w y) (w x) with hyx | hxy'
  · rw [hb, max_eq_left hyx]
    exact gram_mul_error D w δ q hap h2 L1 exponential_coordinate_list h_arg_2748 h_arg_3482 number_field_matrix_condition_7 g x y hg hx hy hxy hyx
      (hb.trans (max_eq_left hyx))
  · have h := gram_mul_error D w δ q hap h2 L1 exponential_coordinate_list h_arg_2748 h_arg_3482 number_field_matrix_condition_7 g y x hg hy hx
      (by rwa [add_comm]) hxy' (by rw [add_comm, hb, max_eq_right hxy'])
    rw [add_comm y x] at h
    rw [hb, max_eq_right hxy', max_comm (w (sec_103 D δ g x)), max_comm (w (exists_integral_adjoint_separator D x))]
    refine le_of_eq_of_le ?_ h
    congr 1
    ring

theorem gram_add_expansion : EquivariantRadialContraction → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y g : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) → (g = x ∨ g = y) →
    w ((1 + (x + y)) ^ 2 * gram_form_eq_quadratic_of_sum D δ q g (1 + (x + y)) - (x ^ 2 * gram_form_eq_quadratic_of_sum D δ q g x +
      y ^ 2 * gram_form_eq_quadratic_of_sum D δ q g y + x * y * exists_integral_adjoint_separator D g * (exists_integral_adjoint_separator D x + exists_integral_adjoint_separator D y + exists_integral_adjoint_separator D g)) -
      (x + y) * exists_integral_adjoint_separator D g * (exists_integral_adjoint_separator D (x + y) - exists_integral_adjoint_separator D g)) ≤
      w 2 * max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y g hx hy hx1 hy1 hb hg
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  obtain ⟨analytic_polynomial_condition_of_special_linear, -, hP1, -, -, -, -, h_arg_13171, h_arg_8340⟩ :=
    small_pair_valuation_estimate D w δ hap h_loc_7101 x y hx hy hx1 hy1 hb
  obtain ⟨hanti, homogeneous_component_eq_self_1, -⟩ := automorphy_factor_alternating D w δ hap h_loc_7101
  set M := max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) with h_arg_5284
  have h_loc_19113 : w (exists_integral_adjoint_separator D x) ≤ M := le_max_of_le_right (le_max_left _ _)
  have h_mem_436 : w (exists_integral_adjoint_separator D y) ≤ M := le_max_of_le_right (le_max_right _ _)
  have h_loc_12511 : w (sec_103 D δ x y) ≤ M := le_max_left _ _
  have hg0 : g ≠ 0 := by rcases hg with rfl | rfl <;> assumption
  have h_le_8841 : w (exists_integral_adjoint_separator D g) ≤ M := by rcases hg with rfl | rfl <;> assumption
  have h_le_5198 : w (sec_103 D δ g (1 + (x + y))) ≤ M := by rcases hg with rfl | rfl <;> assumption
  have hbw : w (x + y) ≤ 1 := hb ▸ max_le hx1.le hy1.le
  have hA := ((hL K F D u hu w δ q h2 hap hfr g (x + y) g hg0 analytic_polynomial_condition_of_special_linear hg0).2.2.2 hbw hP1).trans
    (show w 2 * max (w (sec_103 D δ g (1 + (x + y)))) (w (exists_integral_adjoint_separator D g)) * w (exists_integral_adjoint_separator D g) ≤ w 2 * M ^ 2 by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul' (mul_le_mul' le_rfl (max_le h_le_5198 h_le_8841)) h_le_8841)
  have hS : max (max (w (sec_103 D δ g x)) (w (sec_103 D δ g y)))
      (max (w (exists_integral_adjoint_separator D g)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y)))) ≤ M := by
    refine max_le (max_le ?_ ?_) (max_le h_le_8841 (max_le h_loc_19113 h_mem_436))
    · rcases hg with rfl | rfl
      · rw [homogeneous_component_eq_self_1, map_zero]; exact zero_le
      · rw [hanti, Valuation.map_neg]; exact h_loc_12511
    · rcases hg with rfl | rfl
      · exact h_loc_12511
      · rw [homogeneous_component_eq_self_1, map_zero]; exact zero_le
  have hB := (gram_weighted_difference hL K F D u hu w δ q h2 hap hfr g x y hg0 hx hy analytic_polynomial_condition_of_special_linear hb).trans
    (show w 2 * w (x + y) ^ 2 * max (max (w (sec_103 D δ g x)) (w (sec_103 D δ g y)))
        (max (w (exists_integral_adjoint_separator D g)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y)))) ^ 2 ≤ w 2 * M ^ 2 by
      calc _ ≤ w 2 * 1 * M ^ 2 := by
            gcongr
            exact pow_le_one' hbw 2
        _ = w 2 * M ^ 2 := by rw [mul_one])
  have e : (1 + (x + y)) ^ 2 * gram_form_eq_quadratic_of_sum D δ q g (1 + (x + y)) - (x ^ 2 * gram_form_eq_quadratic_of_sum D δ q g x +
      y ^ 2 * gram_form_eq_quadratic_of_sum D δ q g y + x * y * exists_integral_adjoint_separator D g * (exists_integral_adjoint_separator D x + exists_integral_adjoint_separator D y + exists_integral_adjoint_separator D g)) -
      (x + y) * exists_integral_adjoint_separator D g * (exists_integral_adjoint_separator D (x + y) - exists_integral_adjoint_separator D g) =
      ((1 + (x + y)) ^ 2 * gram_form_eq_quadratic_of_sum D δ q g (1 + (x + y)) - (x + y) ^ 2 * gram_form_eq_quadratic_of_sum D δ q g (x + y) -
        (x + y) * exists_integral_adjoint_separator D g * (exists_integral_adjoint_separator D (x + y) - exists_integral_adjoint_separator D g)) +
      ((x + y) ^ 2 * gram_form_eq_quadratic_of_sum D δ q g (x + y) - x ^ 2 * gram_form_eq_quadratic_of_sum D δ q g x - y ^ 2 * gram_form_eq_quadratic_of_sum D δ q g y -
        x * y * exists_integral_adjoint_separator D g * (exists_integral_adjoint_separator D x + exists_integral_adjoint_separator D y + exists_integral_adjoint_separator D g)) := by ring
  show w _ ≤ w 2 * M ^ 2
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hA hB)

theorem log_deriv_div_eq_sub_of_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) :
    exists_integral_adjoint_separator D (a / c) = exists_integral_adjoint_separator D a - exists_integral_adjoint_separator D c :=
  log_deriv_div_eq_sub_1 D ha hc

theorem log_deriv_neg_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem log_deriv_one_div {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : exists_integral_adjoint_separator D (1 / g) = -exists_integral_adjoint_separator D g := by
  rw [log_deriv_div_eq_sub_of_ne_zero D one_ne_zero hg]
  unfold exists_integral_adjoint_separator
  simp

theorem mul_log_deriv_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : g * exists_integral_adjoint_separator D g = D g := by
  unfold exists_integral_adjoint_separator
  field_simp

theorem weighted_sum_normalization {F : Type} [Field F]
    (x y h_loc_3758 h_mem_2506 h_loc_7324 h_loc_1047 N constraint_indicator_product joint_observable_filtration h_loc_887 h_arg_1175 h_arg_13531 h_arg_8828 h_arg_6988 : F)
    (hP : 1 + (x + y) ≠ 0) (hs : x + y ≠ 0)
    (h_le_4539 : (1 + (x + y)) * h_loc_7324 = x * h_loc_3758 + y * h_mem_2506) (height_one_of_maximal_1 : (x + y) * h_loc_1047 = x * h_loc_3758 + y * h_mem_2506)
    (hyx : h_arg_6988 = N) :
    x * constraint_indicator_product / (-(1 + (x + y))) ^ 2 + h_mem_2506 * (h_loc_3758 - h_mem_2506 + h_loc_7324) / -(1 + (x + y)) -
      (x * joint_observable_filtration + (h_mem_2506 - h_loc_7324) * (h_loc_3758 - h_mem_2506 + -h_loc_7324)) =
    -(2 * (h_mem_2506 * (h_loc_3758 - h_mem_2506) * (1 + y) / (1 + (x + y)) ^ 2))
      - 2 * (x * (N * (x * y + x + y) - h_loc_3758 ^ 2 * (x * y + 1) + h_loc_3758 * h_mem_2506 * (y + 2)
        - h_mem_2506 ^ 2 * (x * y + y + 2)) / (1 + (x + y)) ^ 2)
      + x / (1 + (x + y)) ^ 2 * (constraint_indicator_product - (N + h_loc_3758 ^ 2 + h_mem_2506 ^ 2))
      - x * (joint_observable_filtration - (N - h_arg_13531 - h_arg_8828 + h_loc_7324 ^ 2))
      + x / (1 + (x + y)) ^ 2 * ((1 + (x + y)) ^ 2 * h_arg_13531 - (x ^ 2 * h_loc_887 + y ^ 2 * N
        + x * y * h_loc_3758 * (h_loc_3758 + h_mem_2506 + h_loc_3758)) - (x + y) * h_loc_3758 * (h_loc_1047 - h_loc_3758))
      + x / (1 + (x + y)) ^ 2 * ((1 + (x + y)) ^ 2 * h_arg_8828 - (x ^ 2 * h_arg_6988 + y ^ 2 * h_arg_1175
        + x * y * h_mem_2506 * (h_loc_3758 + h_mem_2506 + h_mem_2506)) - (x + y) * h_mem_2506 * (h_loc_1047 - h_mem_2506))
      + x ^ 3 / (1 + (x + y)) ^ 2 * (h_loc_887 - h_loc_3758 ^ 2)
      + x * y ^ 2 / (1 + (x + y)) ^ 2 * (h_arg_1175 - h_mem_2506 ^ 2) := by
  have e1 : h_loc_7324 = (x * h_loc_3758 + y * h_mem_2506) / (1 + (x + y)) := by
    rw [eq_div_iff hP]; linear_combination h_le_4539
  have e2 : h_loc_1047 = (x * h_loc_3758 + y * h_mem_2506) / (x + y) := by
    rw [eq_div_iff hs]; linear_combination height_one_of_maximal_1
  subst hyx
  rw [e1, e2]
  have hn : -(1 + (x + y)) ≠ 0 := neg_ne_zero.mpr hP
  field_simp
  ring

theorem mul_le_of_scaled_bounds {a s e c m t : Γ} (ha : a ≤ s) (he : e ≤ c * m)
    (ht : c * (s * m) ≤ t) : a * e ≤ t :=
  calc a * e ≤ s * (c * m) := mul_le_mul' ha he
    _ = c * (s * m) := mul_left_comm _ _ _
    _ ≤ t := ht

theorem gram_four_term_error_bound : EquivariantRadialContraction → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y r : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) → 1 + x + y + r = 0 →
    w ((x * gram_form_eq_quadratic_of_sum D δ q (-y) (-x) / r ^ 2 + exists_integral_adjoint_separator D y * (exists_integral_adjoint_separator D (x / y) + exists_integral_adjoint_separator D r) / r) -
      (x * gram_form_eq_quadratic_of_sum D δ q (-y / r) (-x / r) + exists_integral_adjoint_separator D (y / r) * (exists_integral_adjoint_separator D (x / y) + exists_integral_adjoint_separator D (1 / r)))) ≤
      w 2 * max (w (exists_integral_adjoint_separator D y) * w (exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y)) (w x * max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) ^ 2) := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y r hx hy hx1 hy1 hb hr
  obtain ⟨hsym, hN, -, -⟩ := gram_form_size_bounds hL K F D u hu w δ q h2 hap hfr
  have hD := gram_neg_swap_error_bound hL K F D u hu w δ q h2 hap hfr x y hx hy
  have hE := gram_normalized_swap_bound hL K F D u hu w δ q h2 hap hfr x y hx hy hx1 hy1 hb
  have h_ne_zero_1114 := gram_add_expansion hL K F D u hu w δ q h2 hap hfr x y x hx hy hx1 hy1 hb (Or.inl rfl)
  have h_loc_7876 := gram_add_expansion hL K F D u hu w δ q h2 hap hfr x y y hx hy hx1 hy1 hb (Or.inr rfl)
  have h_loc_12064 := (hL K F D u hu w δ q h2 hap hfr x x x hx hx hx).2.2.1
  have h_loc_7458 := (hL K F D u hu w δ q h2 hap hfr y y y hy hy hy).2.2.1
  have hNM : w (gram_form_eq_quadratic_of_sum D δ q x y) ≤ max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) ^ 2 :=
    hN x y hx hy
  set M := max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) with hM
  have hxy1 : w (x + y) < 1 := by rw [hb]; exact max_lt hx1 hy1
  have hP1 : w (1 + (x + y)) = 1 := Valuation.map_one_add_of_lt w hxy1
  have hP0 : 1 + (x + y) ≠ 0 := fun h => by rw [h, map_zero] at hP1; exact zero_ne_one hP1
  have hs0 : x + y ≠ 0 := fun h => by
    rw [h, map_zero] at hb
    exact hx ((Valuation.zero_iff w).1
      (le_antisymm ((le_max_left (w x) (w y)).trans hb.symm.le) zero_le))
  obtain rfl : r = -(1 + (x + y)) := by linear_combination hr
  have h_mem_1963 : -(1 + (x + y)) ≠ 0 := neg_ne_zero.mpr hP0
  rw [neg_div_neg_eq y, neg_div_neg_eq x, log_deriv_div_eq_sub_of_ne_zero D hy h_mem_1963,
    log_deriv_one_div D h_mem_1963, log_deriv_neg_12, log_deriv_div_eq_sub_of_ne_zero D hx hy]
  have h_le_4539 : (1 + (x + y)) * exists_integral_adjoint_separator D (1 + (x + y)) = x * exists_integral_adjoint_separator D x + y * exists_integral_adjoint_separator D y := by
    rw [mul_log_deriv_1 D hP0, mul_log_deriv_1 D hx, mul_log_deriv_1 D hy,
      map_add, map_add, Derivation.map_one_eq_zero, zero_add]
  have height_one_of_maximal_1 : (x + y) * exists_integral_adjoint_separator D (x + y) = x * exists_integral_adjoint_separator D x + y * exists_integral_adjoint_separator D y := by
    rw [mul_log_deriv_1 D hs0, mul_log_deriv_1 D hx, mul_log_deriv_1 D hy,
      map_add]
  rw [weighted_sum_normalization x y (exists_integral_adjoint_separator D x) (exists_integral_adjoint_separator D y) (exists_integral_adjoint_separator D (1 + (x + y))) (exists_integral_adjoint_separator D (x + y))
    (gram_form_eq_quadratic_of_sum D δ q x y) (gram_form_eq_quadratic_of_sum D δ q (-y) (-x))
    (gram_form_eq_quadratic_of_sum D δ q (y / (1 + (x + y))) (x / (1 + (x + y)))) (gram_form_eq_quadratic_of_sum D δ q x x) (gram_form_eq_quadratic_of_sum D δ q y y)
    (gram_form_eq_quadratic_of_sum D δ q x (1 + (x + y))) (gram_form_eq_quadratic_of_sum D δ q y (1 + (x + y))) (gram_form_eq_quadratic_of_sum D δ q y x)
    hP0 hs0 h_le_4539 height_one_of_maximal_1 (hsym y x)]
  have hwx : w x ≤ 1 := hx1.le
  have hwy : w y ≤ 1 := hy1.le
  have exists_norm_reduction : w 2 ≤ 1 := h2.le
  have h_le_1941 : w (exists_integral_adjoint_separator D x) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_le_4711 : w (exists_integral_adjoint_separator D y) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_loc_18133 : w ((1 + (x + y)) ^ 2) = 1 := by rw [Valuation.map_pow, hP1, one_pow]
  have hT : w 2 * (w x * M ^ 2) ≤
      w 2 * max (w (exists_integral_adjoint_separator D y) * w (exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y)) (w x * M ^ 2) :=
    mul_le_mul' le_rfl (le_max_right _ _)
  have h_loc_11266 : w (1 + y) ≤ 1 := w.map_add_le w.map_one.le hwy
  have hsq : ∀ a b : F, w a ≤ M → w b ≤ M → w (a * b) ≤ M ^ 2 := fun a b ha hb' => by
    rw [Valuation.map_mul, sq]; exact mul_le_mul' ha hb'
  have h_le_1978 : ∀ a : F, w a ≤ M → w (a ^ 2) ≤ M ^ 2 := fun a ha => by
    rw [sq]; exact hsq a a ha ha
  have hR : w (gram_form_eq_quadratic_of_sum D δ q x y * (x * y + x + y) - exists_integral_adjoint_separator D x ^ 2 * (x * y + 1) +
      exists_integral_adjoint_separator D x * exists_integral_adjoint_separator D y * (y + 2) - exists_integral_adjoint_separator D y ^ 2 * (x * y + y + 2)) ≤ M ^ 2 := by
    have ist_101 : w (x * y) ≤ 1 := by rw [Valuation.map_mul]; exact mul_le_one' hwx hwy
    refine w.map_sub_le (w.map_add_le (w.map_sub_le ?_ ?_) ?_) ?_
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one hNM (w.map_add_le (w.map_add_le ist_101 hwx) hwy)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (h_le_1978 _ h_le_1941) (w.map_add_le ist_101 w.map_one.le)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (hsq _ _ h_le_1941 h_le_4711) (w.map_add_le hwy exists_norm_reduction)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (h_le_1978 _ h_le_4711) (w.map_add_le (w.map_add_le ist_101 hwy) exists_norm_reduction)
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le
    (w.map_add_le (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_div, h_loc_18133, div_one, Valuation.map_mul,
      Valuation.map_mul]
    exact mul_le_mul' le_rfl ((mul_le_of_le_one_right' h_loc_11266).trans (le_max_left _ _))
  · rw [Valuation.map_mul, Valuation.map_div, h_loc_18133, div_one, Valuation.map_mul]
    exact le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hR)) hT
  · rw [Valuation.map_mul, Valuation.map_div, h_loc_18133, div_one]
    exact mul_le_of_scaled_bounds le_rfl hD hT
  · rw [Valuation.map_mul]
    exact mul_le_of_scaled_bounds le_rfl hE hT
  · rw [Valuation.map_mul, Valuation.map_div, h_loc_18133, div_one]
    exact mul_le_of_scaled_bounds le_rfl h_ne_zero_1114 hT
  · rw [Valuation.map_mul, Valuation.map_div, h_loc_18133, div_one]
    exact mul_le_of_scaled_bounds le_rfl h_loc_7876 hT
  · rw [Valuation.map_mul, Valuation.map_div, h_loc_18133, div_one, Valuation.map_pow, pow_succ]
    exact mul_le_of_scaled_bounds (mul_le_of_le_one_left' (pow_le_one' hwx 2))
      (h_loc_12064.trans (mul_le_mul' le_rfl (pow_le_pow_left' h_le_1941 2))) hT
  · rw [Valuation.map_mul, Valuation.map_div, h_loc_18133, div_one, Valuation.map_mul]
    exact mul_le_of_scaled_bounds (mul_le_of_le_one_right' (by
        rw [Valuation.map_pow]; exact pow_le_one' hwy 2))
      (h_loc_7458.trans (mul_le_mul' le_rfl (pow_le_pow_left' h_le_4711 2))) hT

theorem normalized_pair_small : Val fun D u w _ _ => o153732 D w u < f670928 D w u → ¬ SquareCornerBounds D w u →
    w (u 0) < n746359 w u → w (u 1) < n746359 w u → w (u 2) = n746359 w u → w (u 3) = n746359 w u →
    u 0 / u 3 ≠ 0 ∧ u 1 / u 3 ≠ 0 ∧ w (u 0 / u 3) < 1 ∧ w (u 1 / u 3) < 1 ∧
    w (u 0 / u 3 + u 1 / u 3) = max (w (u 0 / u 3)) (w (u 1 / u 3)) ∧
    1 + u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = 0 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_loc_24669
  have h_loc_8920 : u 3 ≠ 0 := hu.ne 3
  have h_le_4175 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h_loc_8920
  have hd : ∀ a : F, w (a / u 3) = w a / w (u 3) := fun a => map_div₀ w a (u 3)
  have hlt : ∀ a : F, w a < w (u 3) → w (a / u 3) < 1 := fun a ha => by
    rw [hd, div_lt_one₀ (zero_lt_iff.2 h_le_4175)]
    exact ha
  have hmono : Monotone fun t : Γ => t / w (u 3) := fun s t hst => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul_left hst _
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hmax : w (u 0 + u 1) = max (w (u 0)) (w (u 1)) := by
    have hle : w (u 0 + u 1) ≤ max (w (u 0)) (w (u 1)) := Valuation.map_add w _ _
    have h_loc_12444 : w (u 0 + u 1) < w (u 3) := by
      rw [h_loc_24669]
      exact lt_of_le_of_lt hle (max_lt h0 h1)
    have has_independent_restrictions : w (u 1) ≤ w (u 0 + u 1) := by
      by_contra hc
      exact hN ⟨hnn, lt_of_not_ge hc, h_loc_12444⟩
    rcases lt_or_ge (w (u 1)) (w (u 0)) with hc | hc
    · rw [Valuation.map_add_eq_of_lt_left w hc, max_eq_left hc.le]
    · rw [max_eq_right hc]
      exact le_antisymm (hle.trans (max_eq_right hc).le) has_independent_restrictions
  refine ⟨div_ne_zero (hu.ne 0) h_loc_8920, div_ne_zero (hu.ne 1) h_loc_8920, hlt _ (by rw [h_loc_24669]; exact h0),
    hlt _ (by rw [h_loc_24669]; exact h1), ?_, ?_⟩
  · rw [← add_div, hd, hd, hd, hmax]
    exact hmono.map_max
  · field_simp
    linear_combination hsum

theorem fraction_difference_expansion {F : Type} [Field F] (a0 a2 a3 f1 f2 def_101 ist_100 matrix_criterion_of_valuation_reduction parameter_product_le_1 cubic_threshold_le : F)
    (h2 : a2 ≠ 0) (h3 : a3 ≠ 0) :
    (a0 * f1 / a2 ^ 2 + def_101 * (ist_100 + matrix_criterion_of_valuation_reduction) / a2) - (a0 * f2 / a3 ^ 2 + parameter_product_le_1 * (ist_100 + cubic_threshold_le) / a3) =
      ((a0 / a3 * f1 / (a2 / a3) ^ 2 + def_101 * (ist_100 + matrix_criterion_of_valuation_reduction) / (a2 / a3)) -
        (a0 / a3 * f2 + parameter_product_le_1 * (ist_100 + cubic_threshold_le))) / a3 := by
  field_simp

theorem normalized_seventh_power_identity_1 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (h23 : w (u 2) = w (u 3)) (H : F) :
    exists_fixed_tripotent_of_idempotent w u (H / u 3) = (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * w H ^ 7) ^ 7 := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have e : (∏ i, u i) ^ 2 * (H / u 3) ^ 7 / u 0 =
      u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * H ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  have hr : w (u 2 / u 3) = 1 := by
    rw [Valuation.map_div, h23]
    exact div_self ((Valuation.ne_zero_iff w).2 h3)
  unfold exists_fixed_tripotent_of_idempotent
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hr, one_pow, mul_one]

theorem log_deriv_ratio_product_expansion : Val fun D u w δ q => w (u 2) = n746359 w u → w (u 3) = n746359 w u → ∀ W : Γ,
    w ((u 0 / u 3 * gram_form_eq_quadratic_of_sum D δ q (-(u 1 / u 3)) (-(u 0 / u 3)) / (u 2 / u 3) ^ 2 +
        exists_integral_adjoint_separator D (u 1 / u 3) * (exists_integral_adjoint_separator D (u 0 / u 3 / (u 1 / u 3)) + exists_integral_adjoint_separator D (u 2 / u 3)) / (u 2 / u 3)) -
      (u 0 / u 3 * gram_form_eq_quadratic_of_sum D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-(u 0 / u 3) / (u 2 / u 3)) +
        exists_integral_adjoint_separator D (u 1 / u 3 / (u 2 / u 3)) * (exists_integral_adjoint_separator D (u 0 / u 3 / (u 1 / u 3)) + exists_integral_adjoint_separator D (1 / (u 2 / u 3))))) ≤
      w 2 * W →
    exists_fixed_tripotent_of_idempotent w u ((u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2) -
      ((u ∘ Equiv.swap 2 3) 0 * transfer_derivation_bounds D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
        (u ∘ Equiv.swap 2 3) 2 ^ 2 + exists_integral_adjoint_separator D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
        recursive_weight_bound D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤
      w 2 ^ 49 * (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * W ^ 7) ^ 7 := by
  intro K F _ _ _ _ _ D u hu w δ q _ _ _ h_loc_2189 h_arg_2960 W hW
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have a0 : (u ∘ Equiv.swap 2 3) 0 = u 0 := rfl
  have a1 : (u ∘ Equiv.swap 2 3) 1 = u 1 := rfl
  have a2 : (u ∘ Equiv.swap 2 3) 2 = u 3 := rfl
  have a3 : (u ∘ Equiv.swap 2 3) 3 = u 2 := rfl
  have e1 : transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) = gram_form_eq_quadratic_of_sum D δ q (-(u 1 / u 3)) (-(u 0 / u 3)) := by
    show gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (-u 0 / u 3) = _
    rw [neg_div, neg_div]
  have e2 : recursive_weight_bound D u = exists_integral_adjoint_separator D (u 0 / u 3 / (u 1 / u 3)) + exists_integral_adjoint_separator D (u 2 / u 3) := by
    show exists_integral_adjoint_separator D (u 0 / u 1) + exists_integral_adjoint_separator D (u 2 / u 3) = _
    congr 2
    field_simp
  have spe_100 : transfer_derivation_bounds D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) =
      gram_form_eq_quadratic_of_sum D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-(u 0 / u 3) / (u 2 / u 3)) := by
    show gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 2) (-u 0 / u 2) = _
    congr 1 <;> field_simp
  have finite_prime_condition_of_max_valuation_diff : exists_integral_adjoint_separator D (u 1 / u 2) = exists_integral_adjoint_separator D (u 1 / u 3 / (u 2 / u 3)) := by
    congr 1
    field_simp
  have integral_polynomial_hypothesis_of_aux_conditions : recursive_weight_bound D (u ∘ Equiv.swap 2 3) =
      exists_integral_adjoint_separator D (u 0 / u 3 / (u 1 / u 3)) + exists_integral_adjoint_separator D (1 / (u 2 / u 3)) := by
    show exists_integral_adjoint_separator D (u 0 / u 1) + exists_integral_adjoint_separator D (u 3 / u 2) = _
    congr 2 <;> field_simp
  rw [a0, a1, a2, a3, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, fraction_difference_expansion _ _ _ _ _ _ _ _ _ _ h2 h3,
    normalized_seventh_power_identity_1 w u hu.ne (h_loc_2189.trans h_arg_2960.symm)]
  calc (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * w _ ^ 7) ^ 7
      ≤ (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * (w 2 * W) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hW 7)) 7
    _ = w 2 ^ 49 * (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * W ^ 7) ^ 7 := by
        rw [mul_pow (w 2) W 7, mul_left_comm _ (w 2 ^ 7),
          mul_pow (w 2 ^ 7), ← pow_mul]

theorem weighted_pair_power_bound (X Y analytic_index_space h_arg_6955 h_arg_8795 J h_arg_492 f670928 nn s valuation_threshold_1 : Γ) (hX : X ≤ 1) (h_mem_1290 : Y ≤ s)
    (hXs : X ≤ s) (h13 : Y * h_arg_6955 ^ 7 ≤ f670928) (h_loc_5483 : X * analytic_index_space ^ 7 ≤ f670928)
    (hei_103 : X * Y * h_arg_8795 ^ 7 ≤ nn)
    (hjs : X * Y * J ^ 7 ≤ valuation_threshold_1) (blo_104 : h_arg_492 ≤ max J (max analytic_index_space h_arg_6955)) :
    X * Y ^ 2 * max (h_arg_6955 * h_arg_8795) (X * max h_arg_492 (max analytic_index_space h_arg_6955) ^ 2) ^ 7 ≤
      max (f670928 * nn) (max ((s * f670928) ^ 2) (valuation_threshold_1 ^ 2)) := by
  have hM : max h_arg_492 (max analytic_index_space h_arg_6955) ≤ max J (max analytic_index_space h_arg_6955) := max_le blo_104 (le_max_right _ _)
  rcases le_total (h_arg_6955 * h_arg_8795) (X * max h_arg_492 (max analytic_index_space h_arg_6955) ^ 2) with h | h
  · rw [max_eq_right h]
    refine (mul_le_mul' le_rfl
      (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hM 2)) 7)).trans ?_
    rcases max_choice J (max analytic_index_space h_arg_6955) with e | e <;> rw [e]
    · calc X * Y ^ 2 * (X * J ^ 2) ^ 7 = (X * Y * J ^ 7) ^ 2 * X ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ valuation_threshold_1 ^ 2 * 1 := mul_le_mul' (pow_le_pow_left' hjs 2) (pow_le_one' hX 6)
        _ ≤ _ := by rw [mul_one]; exact le_max_of_le_right (le_max_right _ _)
    · have det_eq_weight_two_minor : f670928 ^ 2 * (1 * s ^ 2) ≤ max (f670928 * nn) (max ((s * f670928) ^ 2) (valuation_threshold_1 ^ 2)) := by
        rw [one_mul, mul_pow, mul_comm]; exact le_max_of_le_right (le_max_left _ _)
      rcases max_choice analytic_index_space h_arg_6955 with e' | e' <;> rw [e']
      · calc X * Y ^ 2 * (X * analytic_index_space ^ 2) ^ 7 = (X * analytic_index_space ^ 7) ^ 2 * (X ^ 6 * Y ^ 2) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ f670928 ^ 2 * (1 * s ^ 2) := mul_le_mul' (pow_le_pow_left' h_loc_5483 2)
              (mul_le_mul' (pow_le_one' hX 6) (pow_le_pow_left' h_mem_1290 2))
          _ ≤ _ := det_eq_weight_two_minor
      · calc X * Y ^ 2 * (X * h_arg_6955 ^ 2) ^ 7 = (Y * h_arg_6955 ^ 7) ^ 2 * (X ^ 6 * X ^ 2) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ f670928 ^ 2 * (1 * s ^ 2) := mul_le_mul' (pow_le_pow_left' h13 2)
              (mul_le_mul' (pow_le_one' hX 6) (pow_le_pow_left' hXs 2))
          _ ≤ _ := det_eq_weight_two_minor
  · rw [max_eq_left h]
    calc X * Y ^ 2 * (h_arg_6955 * h_arg_8795) ^ 7 = (Y * h_arg_6955 ^ 7) * (X * Y * h_arg_8795 ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ f670928 * nn := mul_le_mul' h13 hei_103
      _ ≤ _ := le_max_left _ _

theorem small_pair_max_bound : Val fun D u w δ _ => o153732 D w u < f670928 D w u → ¬ SquareCornerBounds D w u →
    w (u 0) < n746359 w u → w (u 1) < n746359 w u → w (u 2) = n746359 w u → w (u 3) = n746359 w u →
    (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 *
      max (w (exists_integral_adjoint_separator D (u 1 / u 3)) * w (exists_integral_adjoint_separator D (u 0 / u 3) - exists_integral_adjoint_separator D (u 1 / u 3)))
        (w (u 0 / u 3) * max (w (sec_103 D δ (u 0 / u 3) (u 1 / u 3))) (max (w (exists_integral_adjoint_separator D (u 0 / u 3))) (w (exists_integral_adjoint_separator D (u 1 / u 3)))) ^ 2) ^ 7) ^ 7 ≤
      strict_valuation_product_bounds D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_loc_24669
  obtain ⟨hx, hy, hx1, hy1, hb, -⟩ :=
    normalized_pair_small K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_loc_24669
  have eva_108 := hu.ne
  have hu0 := eva_108 0
  have hu1 := eva_108 1
  have hu3 := eva_108 3
  have hA : n746359 w u ≠ 0 := by rw [← h_loc_24669]; exact (Valuation.ne_zero_iff w).2 (eva_108 3)
  have h_loc_7101 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).2 two_ne_zero
  have exists_monic_division_degree_bound : ∀ (a : F) (n : ℕ), w a / n746359 w u ^ n = w (a / u 3 ^ n) := fun a n => by
    rw [map_div₀, map_pow, h_loc_24669]
  have h_loc_5370 : pp D w u 1 3 = w (u 1 / u 3) * w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 := by
    unfold w_arith.LevelSeven_1.pp
    rw [exists_monic_division_degree_bound, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have translated_term_eq_add_sub : pp D w u 0 3 = w (u 0 / u 3) * w (exists_integral_adjoint_separator D (u 0 / u 3)) ^ 7 := by
    unfold w_arith.LevelSeven_1.pp
    rw [exists_monic_division_degree_bound, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have sum_range_double_even_odd : exists_integral_adjoint_separator D (u 0 / u 1) = exists_integral_adjoint_separator D (u 0 / u 3) - exists_integral_adjoint_separator D (u 1 / u 3) := by
    rw [log_deriv_div_eq_sub_1 D (eva_108 0) (eva_108 1), log_deriv_div_eq_sub_1 D (eva_108 0) (eva_108 3),
      log_deriv_div_eq_sub_1 D (eva_108 1) (eva_108 3)]
    ring
  have prime_value_eq_inv : pp D w u 0 1 =
      w (u 0 / u 3) * w (u 1 / u 3) * w (exists_integral_adjoint_separator D (u 0 / u 3) - exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 := by
    unfold w_arith.LevelSeven_1.pp
    rw [sum_range_double_even_odd, exists_monic_division_degree_bound, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    field_simp
  have hep : ∀ i j, pp D w u i j ≤ f670928 D w u := fun i j => by
    unfold w_arith.LevelSeven_1.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have h_le_186 : pp D w u 0 1 ≤ o153732 D w u := by
    unfold w_arith.LevelSeven_1.o153732
    exact le_max_left _ _
  have hs : w (u 0 + u 1) / n746359 w u = w (u 0 / u 3 + u 1 / u 3) := by
    rw [← add_div, map_div₀, h_loc_24669]
  have aev_102 : scaled_from_cols_weight_le w u = w (u 0 / u 3 + u 1 / u 3) := by
    unfold w_arith.PolyValuations.scaled_from_cols_weight_le
    rw [h2', h_loc_24669, max_self, min_eq_left (max_lt h0 h1).le, hb, map_div₀, map_div₀, h_loc_24669]
    rcases le_total (w (u 0)) (w (u 1)) with h | h
    · rw [max_eq_right h, max_eq_right (by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl)]
    · rw [max_eq_left h, max_eq_left (by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl)]
  have hs0 : w (u 0 / u 3 + u 1 / u 3) ≠ 0 := by
    refine (Valuation.ne_zero_iff w).2 ?_
    rw [← add_div]
    exact div_ne_zero (hu.off 0 1 (by decide)) (eva_108 3)
  have blo_104 : w (sec_103 D δ (u 0 / u 3) (u 1 / u 3)) ≤ max (w (sec_103 D δ (1 / (u 1 / u 3))
      (u 0 / u 3 / (u 1 / u 3)))) (max (w (exists_integral_adjoint_separator D (u 0 / u 3))) (w (exists_integral_adjoint_separator D (u 1 / u 3)))) := by
    obtain ⟨-, -, h_loc_14464⟩ := automorphy_factor_bounds D w δ hap h_loc_7101
    have h3 := h_loc_14464 _ _ hx hy
    have e : sec_103 D δ (u 0 / u 3) (u 1 / u 3) = (sec_103 D δ (u 0 / u 3) (u 1 / u 3) -
        sec_103 D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))) +
        sec_103 D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le (h3.trans (le_max_right _ _)) (le_max_left _ _))
  have hjs : valuation_threshold_1 D w δ u = w (u 0 / u 3) * w (u 1 / u 3) *
      w (sec_103 D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))) ^ 7 := by
    unfold w_arith.LevelSeven_1.valuation_threshold_1
    rw [if_neg hN, if_neg (ne_of_lt h0)]
    unfold w_arith.LevelSeven_1.jacobian_matrix_identity
    have hac : w_arith.PolyValuations.exi_116 u =
        u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
      funext i
      fin_cases i <;> rfl
    have hnA : n746359 w (w_arith.PolyValuations.exi_116 u) = n746359 w u := by rw [hac, quadruple_norm_perm]
    have height_bound_prod : (∏ i, w_arith.PolyValuations.exi_116 u i) = u 0 * u 1 * u 2 * u 3 := by
      rw [Fin.prod_univ_four]
      show u 2 * u 3 * u 0 * u 1 = _
      ring
    have a1 : w_arith.PolyValuations.exi_116 u 1 = u 3 := rfl
    have a2 : w_arith.PolyValuations.exi_116 u 2 = u 0 := rfl
    have a3 : w_arith.PolyValuations.exi_116 u 3 = u 1 := rfl
    have h_loc_14526 : u 3 / u 1 = 1 / (u 1 / u 3) := by field_simp
    have h_loc_17818 : u 0 / u 1 = u 0 / u 3 / (u 1 / u 3) := by field_simp
    have key : ∀ j : F, u 0 * u 1 * u 2 * u 3 * j ^ 7 / u 3 ^ 4 =
        u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * j ^ 7 := fun j => by field_simp
    have h_loc_20288 : w (u 2 / u 3) = 1 := by rw [map_div₀, h2', h_loc_24669, div_self hA]
    rw [hnA, height_bound_prod, a1, a2, a3, h_loc_14526, h_loc_17818, exists_monic_division_degree_bound, key, map_mul, map_mul, map_mul, map_pow, h_loc_20288,
      mul_one]
  have h_loc_9143 := weighted_pair_power_bound (w (u 0 / u 3)) (w (u 1 / u 3)) (w (exists_integral_adjoint_separator D (u 0 / u 3)))
    (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 0 / u 3) - exists_integral_adjoint_separator D (u 1 / u 3)))
    (w (sec_103 D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))))
    (w (sec_103 D δ (u 0 / u 3) (u 1 / u 3))) (f670928 D w u) (o153732 D w u) (w (u 0 / u 3 + u 1 / u 3))
    (valuation_threshold_1 D w δ u) hx1.le (by rw [hb]; exact le_max_right _ _) (by rw [hb]; exact le_max_left _ _)
    (by rw [← h_loc_5370]; exact hep 1 3) (by rw [← translated_term_eq_add_sub]; exact hep 0 3)
    (by rw [← prime_value_eq_inv]; exact h_le_186) hjs.symm.le blo_104
  refine (pow_le_pow_left' h_loc_9143 7).trans ?_
  unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
  rw [hs, aev_102]
  have e2 : w (u 0 / u 3 + u 1 / u 3) ^ 7 * f670928 D w u ^ 2 / w (u 0 / u 3 + u 1 / u 3) ^ 5 =
      (w (u 0 / u 3 + u 1 / u 3) * f670928 D w u) ^ 2 := by
    rw [show w (u 0 / u 3 + u 1 / u 3) ^ 7 = w (u 0 / u 3 + u 1 / u 3) ^ 5 *
      w (u 0 / u 3 + u 1 / u 3) ^ 2 by rw [← pow_add], mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero 5 hs0), mul_pow]
  rw [e2]
  rcases max_choice (f670928 D w u * o153732 D w u)
      (max ((w (u 0 / u 3 + u 1 / u 3) * f670928 D w u) ^ 2) (valuation_threshold_1 D w δ u ^ 2)) with e | e <;> rw [e]
  · exact le_max_of_le_left (le_max_left _ _)
  · rcases max_choice ((w (u 0 / u 3 + u 1 / u 3) * f670928 D w u) ^ 2) (valuation_threshold_1 D w δ u ^ 2)
      with e' | e' <;> rw [e']
    · exact le_max_of_le_left (le_max_right _ _)
    · rw [← pow_mul]
      exact le_max_of_le_right (le_max_right _ _)

end valuation_sub_le_of_perm

theorem small_pair_transfer_estimate : NaturalScalarFamilyCondition → valuation_extension_hypothesis → Val fun D u w δ q => o153732 D w u < f670928 D w u →
    ¬ SquareCornerBounds D w u → w (u 0) < n746359 w u → w (u 1) < n746359 w u → w (u 2) = n746359 w u →
    w (u 3) = n746359 w u →
    exists_fixed_tripotent_of_idempotent w u ((u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2) -
      ((u ∘ Equiv.swap 2 3) 0 * transfer_derivation_bounds D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
        (u ∘ Equiv.swap 2 3) 2 ^ 2 + exists_integral_adjoint_separator D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
        recursive_weight_bound D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤ w 2 ^ 49 * strict_valuation_product_bounds D w δ u := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_loc_24669
  obtain ⟨hx, hy, hx1, hy1, hb, hr⟩ :=
    valuation_sub_le_of_perm.normalized_pair_small K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_loc_24669
  have hH := valuation_sub_le_of_perm.gram_four_term_error_bound hA.2.1 K F D u hu w δ q h2 hap hfr _ _ _ hx hy hx1 hy1 hb hr
  refine (valuation_sub_le_of_perm.log_deriv_ratio_product_expansion K F D u hu w δ q h2 hap hfr h2' h_loc_24669 _ hH).trans ?_
  exact mul_le_mul' le_rfl
    (valuation_sub_le_of_perm.small_pair_max_bound K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_loc_24669)

theorem valuation_sub_le_of_perm : NaturalScalarFamilyCondition → valuation_extension_hypothesis → Val fun D u w δ q => ∀ i, o153732 D w (mul_eq_map_inv_of_inv_eq i u) < f670928 D w u →
    (∀ j, ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq j u)) → w (u 0) < n746359 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → valuation_constraint D w δ q u E → valuation_constraint D w δ q (u ∘ σ) E' →
      exists_fixed_tripotent_of_idempotent w u (E - E') ≤ w 2 ^ 49 * strict_valuation_product_bounds D w δ (mul_eq_map_inv_of_inv_eq i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ hE hle_121
  have hle := valuation_le_coordinate_bound w u
  rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h_loc_23187, -⟩ | ⟨-, h2', h_loc_24669, rfl⟩⟩
  · exact absurd (by rw [quadruple_transform_zero]; exact hN) (hnn 0)
  · exact absurd h_loc_23187 (ne_of_lt h0)
  have hsum : ∀ k, w (u k) = n746359 w u → w (u 0 + u k) = n746359 w u := fun k hk => by
    rw [Valuation.map_add_eq_of_lt_right w (by rw [hk]; exact h0), hk]
  have t0 : ∀ j : Fin 3, mul_eq_map_inv_of_inv_eq j u 0 = u 0 := fun j => by
    simp only [mul_eq_map_inv_of_inv_eq, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm]
  have t1 : ∀ j : Fin 3, mul_eq_map_inv_of_inv_eq j u 1 = u j.succ := fun j => by simp [mul_eq_map_inv_of_inv_eq]
  have lifted_generator_not_evaluable : w (mul_eq_map_inv_of_inv_eq i u 0 + mul_eq_map_inv_of_inv_eq i u 1) ≠ n746359 w u := fun hj => by
    have wed_100 : Com_101 D (mul_eq_map_inv_of_inv_eq i u) := generic_fiber_relations_perm D u hu _
    have hn : n746359 w (mul_eq_map_inv_of_inv_eq i u) = n746359 w u := quadruple_norm_perm w u _
    have h' := pair_bound_le_global_bound D w (mul_eq_map_inv_of_inv_eq i u) wed_100 (hj.trans hn.symm)
    have he : f670928 D w (mul_eq_map_inv_of_inv_eq i u) = f670928 D w u := valuation_invariant_comp_perm D w u _
    rw [he] at h'
    exact absurd hi (not_lt.2 h')
  have mul_vec_mem_kernel : i = 0 := by
    by_contra eva_108
    apply lifted_generator_not_evaluable
    rw [t0, t1]
    apply hsum
    fin_cases i
    · exact absurd rfl eva_108
    · simpa using h2'
    · simpa using h_loc_24669
  subst mul_vec_mem_kernel
  rw [quadruple_transform_zero] at hi ⊢
  have h1 : w (u 1) < n746359 w u := by
    refine lt_of_le_of_ne (hle 1) fun h1 => lifted_generator_not_evaluable ?_
    rw [t0, t1]
    exact hsum _ h1
  have h_le_634 : ¬ SquareCornerBounds D w u := by simpa [quadruple_transform_zero] using hnn 0
  rcases perm_fixing_zero_cases σ hσ with rfl | rfl | ⟨hs1, h_le_2175⟩
  · rcases hle_121 with ⟨hN', -⟩ | ⟨-, ⟨h_loc_23187, -⟩ | ⟨-, -, -, rfl⟩⟩
    · exact absurd (by simpa using hN') h_le_634
    · exact absurd (by simpa [quadruple_norm_perm] using h_loc_23187) (ne_of_lt h0)
    · simp only [Equiv.Perm.coe_one, Function.comp_id, sub_self, valuation_transform_zero]
      exact zero_le
  · rcases hle_121 with ⟨hN', -⟩ | ⟨-, ⟨h_loc_23187, -⟩ | ⟨-, -, -, rfl⟩⟩
    · exfalso
      apply h_le_634
      refine ⟨hi, ?_, ?_⟩
      · simpa [Equiv.swap_apply_def] using hN'.2.1
      · exact (lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt h0 h1)).trans_eq h_loc_24669.symm
    · exfalso
      have e0 : (u ∘ Equiv.swap (2 : Fin 4) 3) 0 = u 0 := by simp [Equiv.swap_apply_def]
      rw [e0, quadruple_norm_perm] at h_loc_23187
      exact ne_of_lt h0 h_loc_23187
    · exact small_pair_transfer_estimate hA hS K F D u hu w δ q h2 hap hfr hi h_le_634 h0 h1 h2' h_loc_24669
  · have hσ1 : w (u (σ 1)) = n746359 w u := by
      rcases hs1 with h | h <;> rw [h]
      exacts [h2', h_loc_24669]
    exfalso
    rcases hle_121 with ⟨hN', -⟩ | ⟨-, ⟨h_loc_23187, -⟩ | ⟨-, h_le_1353, h_le_2177, -⟩⟩
    · have h' := hN'.2.1
      simp only [Function.comp_apply, hσ] at h'
      rw [hsum _ hσ1, hσ1] at h'
      exact lt_irrefl _ h'
    · simp only [Function.comp_apply, hσ, quadruple_norm_perm] at h_loc_23187
      exact ne_of_lt h0 h_loc_23187
    · rw [quadruple_norm_perm] at h_le_1353 h_le_2177
      simp only [Function.comp_apply] at h_le_1353 h_le_2177
      rcases h_le_2175 with h | h
      · rw [h] at h_le_1353
        exact ne_of_lt h1 h_le_1353
      · rw [h] at h_le_2177
        exact ne_of_lt h1 h_le_2177

end polynomial_valuation_statement

theorem polynomial_valuation_statement : tuple_bound_of_parametric_data_and_extension := by
  refine polynomial_valuation_statement.constraint_difference_of_local_bound ?_
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr E hE
  have hsup : ∀ k, jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k) ≤
      Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k) := fun k =>
    Finset.le_sup (f := fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k)
  have h_le_5395 : jacobian_matrix_identity D w δ u ≤ Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k) := by
    simpa using hsup 0
  have h_le_7404 : SquareCornerBounds D w u → arithmetic_compatibility_of_three_comparisons D w δ u = strict_valuation_product_bounds D w δ u := fun hN =>
    (hS K F D u hu w δ q h2 hap hfr).2.2 hN.1
  refine ⟨?_, ?_⟩
  · by_cases hz : exists_transformed_value_lt_threshold D w u
    · rcases hE with ⟨hN, rfl⟩ | ⟨hnn, ⟨h0, rfl⟩ | ⟨h0, h2', h_loc_24669, rfl⟩⟩
      · rw [h_le_7404 hN, polynomial_valuation_statement.valuation_test_element_expansion K F D u hu δ q]
        exact polynomial_valuation_statement.square_corner_test_estimate hA hS K F D u hu w δ q h2 hap hfr hN
      · obtain ⟨i, hi⟩ := hz
        rw [polynomial_valuation_statement.dyadic_valuation_bound_eq_product_bounds hS D u hu w δ q h2 hap hfr i hi]
        exact polynomial_valuation_statement.strict_product_bound_reindexed hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0
      · obtain ⟨i, hi⟩ := hz
        rw [polynomial_valuation_statement.dyadic_valuation_bound_eq_product_bounds hS D u hu w δ q h2 hap hfr i hi]
        exact polynomial_valuation_statement.product_bound_of_three_max hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 h2' h_loc_24669
    · rw [w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons, dif_neg hz]
      rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h0, rfl⟩ | ⟨-, h2', h_loc_24669, rfl⟩⟩
      · exact absurd (polynomial_valuation_statement.finite_valuation_of_square_corner_bounds D w u hN) hz
      · exact (polynomial_valuation_statement.transfer_bound_of_first_max K F D u hu w δ q h2 hap hfr h0).trans
          (pow_le_pow_left' (max_le_max le_rfl h_le_5395) 14)
      · exact (polynomial_valuation_statement.transfer_bound_of_last_pair_max K F D u hu w δ q h2 hap hfr h2' h_loc_24669).trans
          (pow_le_pow_left' (max_le_max le_rfl (hsup 2)) 14)
  · intro σ E' hσ hle_121
    by_cases hz : exists_transformed_value_lt_threshold D w u
    · by_cases hN : SquareCornerBounds D w u
      · have h_loc_5482 : E = valuation_test_element D δ q u / u 0 := by
          rcases hE with ⟨-, h⟩ | ⟨hnn, -⟩
          · exact h
          · exact absurd (by rw [polynomial_valuation_statement.quadruple_transform_zero]; exact hN) (hnn 0)
        subst h_loc_5482
        obtain ⟨continuous_matrix_eq, differential_eq⟩ := polynomial_valuation_statement.square_corner_perm_cases K F D u hu w δ q h2 hap hfr hN σ hσ
        rcases hle_121 with ⟨hN', rfl⟩ | ⟨hnn', -⟩
        · rcases continuous_matrix_eq hN' with rfl | rfl
          · simp only [Equiv.Perm.coe_one, Function.comp_id, sub_self, polynomial_valuation_statement.valuation_transform_zero]
            exact zero_le
          · rw [h_le_7404 hN]
            have h0 : (u ∘ Equiv.swap (2 : Fin 4) 3) 0 = u 0 := by
              simp [Equiv.swap_apply_of_ne_of_ne]
            rw [h0]
            exact polynomial_valuation_statement.normalized_swap_difference_le hA hS K F D u hu w δ q h2 hap hfr hN
        · obtain ⟨j, hj⟩ := differential_eq
          exact absurd hj (hnn' j)
      · rcases hE with ⟨hN', -⟩ | ⟨hnn, h_loc_1940⟩
        · exact absurd hN' hN
        · obtain ⟨i, hi⟩ := hz
          rw [polynomial_valuation_statement.dyadic_valuation_bound_eq_product_bounds hS D u hu w δ q h2 hap hfr i hi]
          rcases eq_or_lt_of_le (polynomial_valuation_statement.valuation_le_coordinate_bound w u 0) with h0 | h0
          · exact polynomial_valuation_statement.weighted_constraint_difference_bound hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ
              (Or.inr ⟨hnn, h_loc_1940⟩) hle_121
          · exact polynomial_valuation_statement.valuation_sub_le_of_perm hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ
              (Or.inr ⟨hnn, h_loc_1940⟩) hle_121
    · rw [w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons, dif_neg hz]
      rcases eq_or_lt_of_le (polynomial_valuation_statement.valuation_le_coordinate_bound w u 0) with h0 | h0
      · exact polynomial_valuation_statement.constraint_difference_bound hA hS K F D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE hle_121
      · exact polynomial_valuation_statement.valuation_sub_le_of_perm_fix_zero hA hS K F D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE hle_121

end w_arith.LevelSeven_1

import P.FieldValuedPoint_M60787

noncomputable section

namespace w_arith.ExtValProp

open Classical w_arith.PolyValuations w_arith.BaseValGeom IntermediateField

namespace flat_and_local_section_of_dyadic_rescaling

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem eq_lex_coordinates_of_ne_zero {x : Γ} (hx : x ≠ 0) : x = mk (eta_100 x) (-sum_109 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, eta_100, sum_109, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem mem_adjoin_root_of_map {x : Γ} (hx : x ≠ 0) : ∃ r n, x = mk r n := ⟨_, _, eq_lex_coordinates_of_ne_zero hx⟩

theorem lex_real_part_of_pair (r : ℝ) (n : ℤ) : eta_100 (mk r n) = r := by
  simp [eta_100, mk]

theorem mem_level_of_galois_compatibility (r : ℝ) (n : ℤ) : sum_109 (mk r n) = -n := by
  simp [sum_109, mk]

theorem mk_lt_mk_iff_1 {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem one_eq_mk_zero : (1 : Γ) = mk 0 0 := rfl

theorem lto_106 {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ eta_100 x < eta_100 y) : x < y := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.mpr hy
  · by_cases hx : x = 0
    · rw [hx]; exact zero_lt_iff.mpr hy
    obtain ⟨r, n, rfl⟩ := mem_adjoin_root_of_map hx
    obtain ⟨r', n', rfl⟩ := mem_adjoin_root_of_map hy
    simp only [lex_real_part_of_pair] at h
    exact mk_lt_mk_iff_1.mpr (Or.inl h)

theorem negative_of_coordinate_sum_zero {x : Γ} (hx : x ≠ 0) (h0 : sum_109 x = 0) (h : x < 1) : eta_100 x < 0 := by
  obtain ⟨r, n, rfl⟩ := mem_adjoin_root_of_map hx
  simp only [mem_level_of_galois_compatibility] at h0
  have : n = 0 := by omega
  subst this
  rw [one_eq_mk_zero, mk_lt_mk_iff_1] at h
  simp only [lex_real_part_of_pair]
  rcases h with h | ⟨_, h⟩
  · exact h
  · exact absurd h (lt_irrefl _)

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem directional_value_lt_one (S : DirectionalValuationData 2 K F D) {g : F} (hg : S.wei_121 g < 1) (d : S.Dir) : S.w d g < 1 := by
  by_cases h0 : g = 0
  · simp [h0]
  have eva_108 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have hl := negative_of_coordinate_sum_zero eva_108 (S.sum_compl_eq_zero_1 g) hg
  refine lto_106 one_ne_zero (Or.inr ?_)
  rw [S.size d g, one_eq_mk_zero, lex_real_part_of_pair]
  exact hl

omit [Field F] in
theorem coordinate_transform_involutive (a : Fin 4 → F) : exi_116 (exi_116 a) = a := by
  funext i; fin_cases i <;> rfl

omit [Field F] in
theorem max_entry_bound_scale (s : Bool) (a : Fin 4 → F) : max_101 s (exi_116 a) = max_101 (!s) a := by
  cases s <;> simp [max_101, coordinate_transform_involutive]

theorem valuation_size_transform (w : Valuation F Γ) (a : Fin 4 → F) : n746359 w (exi_116 a) = n746359 w a := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 1)
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (exi_116 a i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (exi_116 a i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (exi_116 a i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (exi_116 a i)) (Finset.mem_univ 1)

def ope_100 (i : Fin 4) : Fin 4 := ![2, 3, 0, 1] i

theorem wronskian_swap_pairs (a : Fin 4 → F) (i j : Fin 4) : exi_101 D (exi_116 a) i j = exi_101 D a (ope_100 i) (ope_100 j) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem quadruple_invariant_scale (w : Valuation F Γ) (a : Fin 4 → F) : f670928 D w (exi_116 a) = f670928 D w a := by
  unfold f670928
  rw [valuation_size_transform]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [wronskian_swap_pairs]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2))
      (Finset.mem_univ (ope_100 q.1, ope_100 q.2))
  · refine Finset.sup_le fun q _ => ?_
    have : exi_101 D a q.1 q.2 = exi_101 D (exi_116 a) (ope_100 q.1) (ope_100 q.2) := by
      rw [wronskian_swap_pairs]; obtain ⟨i, j⟩ := q; fin_cases i <;> fin_cases j <;> rfl
    rw [this]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D (exi_116 a) q.1 q.2))
      (Finset.mem_univ (ope_100 q.1, ope_100 q.2))

theorem block_height_swap (w : Valuation F Γ) (a : Fin 4 → F) : scaled_from_cols_weight_le w (exi_116 a) = scaled_from_cols_weight_le w a := by
  show min (max (w (a 2)) (w (a 3))) (max (w (a 0)) (w (a 1))) / n746359 w (exi_116 a) = _
  rw [valuation_size_transform, min_comm]; rfl

theorem local_valuation_scale_invariant (w : Valuation F Γ) (a : Fin 4 → F) : o153732 D w (exi_116 a) = o153732 D w a := by
  show max (w (exi_101 D a 2 3)) (w (exi_101 D a 0 1)) / n746359 w (exi_116 a) ^ 2 = _
  rw [valuation_size_transform, max_comm]; rfl

theorem local_statistic_scale_invariant {a : Fin 4 → F} (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    loc_100 (exi_116 a) = loc_100 a := by
  show a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8
  linear_combination -h

theorem dyadic_transform_invariant (w : Valuation F Γ) {a : Fin 4 → F} (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    o097893 w (exi_116 a) = o097893 w a := by
  unfold o097893; rw [local_statistic_scale_invariant h, valuation_size_transform]

theorem lambda_pair_swap_1 (a : Fin 4 → F) : lam D (exi_116 a) = -lam D a := by
  show (a 1 * D (a 3) - a 3 * D (a 1)) / (a 3 * a 1) =
    -((a 3 * D (a 1) - a 1 * D (a 3)) / (a 1 * a 3))
  rw [mul_comm (a 3) (a 1)]; ring

theorem value_condition_pair_swap {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (h : value_group_condition D w δ a X) : value_group_condition D w δ (exi_116 a) X := by
  obtain ⟨s, h1, h2, h3⟩ := h
  refine ⟨!s, ?_, ?_, ?_⟩ <;> rwa [max_entry_bound_scale, Bool.not_not]

theorem local_section_scale {S : DirectionalValuationData 2 K F D} {a : Fin 4 → F} {L : Γ} (h : analytic_local_section_condition_1 S a L) :
    analytic_local_section_condition_1 S (exi_116 a) L := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun d => ?_, fun e1 e2 => ?_⟩
  · rw [← h1]; simp only [derivation_embedding_entry, quadruple_invariant_scale, block_height_swap]
  · rw [← h2 d]; simp only [derivation_embedding_entry, quadruple_invariant_scale, block_height_swap]
  · obtain ⟨κ, hκ⟩ := h3 e2 e1
    refine ⟨-κ, ?_⟩
    have : lam D (exi_116 a) - algebraMap K F (-κ) = -(lam D a - algebraMap K F κ) := by
      rw [lambda_pair_swap_1, map_neg]; ring
    rw [this, Valuation.map_neg, map_neg, Valuation.map_neg]
    exact hκ

theorem valuation_first_pair_eq {w : Valuation F Γ} {a : Fin 4 → F}
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hb : o097893 w a ≠ scaled_from_cols_weight_le w a ^ 8) :
    w (a 0) = w (a 1) := by
  by_contra eva_108
  have h_loc_9582 : w (a 0 ^ 8) ≠ w (-(a 1 ^ 8)) := by
    rw [Valuation.map_neg, map_pow, map_pow]
    rcases lt_or_gt_of_ne eva_108 with h | h
    · exact (pow_lt_pow_left₀ h zero_le (by norm_num)).ne
    · exact (pow_lt_pow_left₀ h zero_le (by norm_num)).ne'
  have hmax : ∀ x y : Γ, max x y ^ 8 = max (x ^ 8) (y ^ 8) := by
    intro x y
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ zero_le h 8)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ zero_le h 8)]
  have hbe : w (loc_100 a) = max (w (a 0)) (w (a 1)) ^ 8 := by
    show w (a 0 ^ 8 - a 1 ^ 8) = _
    rw [sub_eq_add_neg, Valuation.map_add_of_distinct_val _ h_loc_9582, Valuation.map_neg, map_pow,
      map_pow, hmax]
  have h_loc_18397 : w (loc_100 a) ≤ max (w (a 2)) (w (a 3)) ^ 8 := by
    have : loc_100 a = a 2 ^ 8 - a 3 ^ 8 := by unfold loc_100; linear_combination heq
    rw [this, hmax]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_pow, map_pow]
  have hle : max (w (a 0)) (w (a 1)) ≤ max (w (a 2)) (w (a 3)) := by
    by_contra h
    push Not at h
    exact absurd (hbe ▸ h_loc_18397) (not_le.mpr (pow_lt_pow_left₀ h zero_le (by norm_num)))
  apply hb
  unfold o097893 scaled_from_cols_weight_le
  rw [hbe, min_eq_left hle, div_pow]

theorem exists_isolating_polynomial {w : Valuation F Γ} {δ : F → F} (hap : WeightedFiberEstimate 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simpa using h

theorem left_mul_directional_deriv {w : Valuation F Γ} {δ : F → F} (hap : WeightedFiberEstimate 2 w δ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have h := hap.mul x y
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) := by
    field_simp; ring
  have hxy : w (x * y) ≠ 0 := by simp [hx, hy]
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hxy), map_mul]
  simpa using h

theorem exists_analytic_local_left_inverse {w : Valuation F Γ} {δ : F → F} (hap : WeightedFiberEstimate 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
  have h1 := left_mul_directional_deriv hap (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx, div_one] at h1
  have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - δ x⁻¹ / x⁻¹ - δ x / x) := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le (exists_isolating_polynomial hap) h1)

theorem logarithmic_derivative_square_error {w : Valuation F Γ} {δ : F → F} (hap : WeightedFiberEstimate 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ (x ^ 2) / x ^ 2 - 2 * (δ x / x)) ≤ w 2 := by
  have h := left_mul_directional_deriv hap hx hx
  rw [← sq] at h
  have e : δ (x ^ 2) / x ^ 2 - 2 * (δ x / x) = δ (x ^ 2) / x ^ 2 - δ x / x - δ x / x := by ring
  rwa [e]

theorem valuation_four_eight_le_two {w : Valuation F Γ} (hw : w 2 < 1) : w 4 ≤ w 2 ∧ w 8 ≤ w 2 := by
  have h4 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le
  refine ⟨h4, ?_⟩
  rw [show (8 : F) = 2 * 4 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le |>.trans h4

theorem log_delta_pow_eight_bound {w : Valuation F Γ} {δ : F → F} (hap : WeightedFiberEstimate 2 w δ) (hw : w 2 < 1) {x : F}
    (hx : x ≠ 0) : w (δ (x ^ 8) / x ^ 8 - 8 * (δ x / x)) ≤ w 2 := by
  have A := logarithmic_derivative_square_error hap (pow_ne_zero 4 hx)
  have B := logarithmic_derivative_square_error hap (pow_ne_zero 2 hx)
  have C := logarithmic_derivative_square_error hap hx
  rw [show (x ^ 4) ^ 2 = x ^ 8 by ring] at A
  rw [show (x ^ 2) ^ 2 = x ^ 4 by ring] at B
  have e : δ (x ^ 8) / x ^ 8 - 8 * (δ x / x) = (δ (x ^ 8) / x ^ 8 - 2 * (δ (x ^ 4) / x ^ 4)) +
      2 * (δ (x ^ 4) / x ^ 4 - 2 * (δ (x ^ 2) / x ^ 2)) +
      4 * (δ (x ^ 2) / x ^ 2 - 2 * (δ x / x)) := by ring
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ A ?_) ?_
  · rw [map_mul]; exact (mul_le_of_le_one_left' hw.le).trans B
  · rw [map_mul]; exact (mul_le_of_le_one_left' ((valuation_four_eight_le_two hw).1.trans hw.le)).trans C

theorem log_delta_div_pow_eight_bound {w : Valuation F Γ} {δ : F → F} (hap : WeightedFiberEstimate 2 w δ) (hw : w 2 < 1) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
  have hu : h⁻¹ ≠ 0 := inv_ne_zero hh
  have A := left_mul_directional_deriv hap hg (pow_ne_zero 8 hu)
  have B := log_delta_pow_eight_bound hap hw hu
  have C := exists_analytic_local_left_inverse hap hh
  have e : δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h) =
      (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
      (δ (h⁻¹ ^ 8) / h⁻¹ ^ 8 - 8 * (δ h⁻¹ / h⁻¹)) + 8 * (δ h⁻¹ / h⁻¹ + δ h / h) := by ring
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ A B) ?_
  rw [map_mul]; exact (mul_le_of_le_one_left' ((valuation_four_eight_le_two hw).2.trans hw.le)).trans C

theorem valuation_center_factorization [CharZero F] (δ : F → F) {a : Fin 4 → F}
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (eva_108 : ∀ i, a i ≠ 0) (hb : loc_100 a ≠ 0) :
    valuation_center_1 D δ (exi_116 a) - valuation_center_1 D δ a =
      loc_100 a * lam D a ^ 2 * (δ (loc_100 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) /
        (loc_100 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) - δ (loc_100 a / a 3 ^ 8) / (loc_100 a / a 3 ^ 8) +
        8 * (δ (a 1 / a 3) / (a 1 / a 3))) / (2 * a 1 ^ 4 * a 3 ^ 4) +
      -4 * (δ (a 1 / a 3)⁻¹ / (a 1 / a 3)⁻¹ + δ (a 1 / a 3) / (a 1 / a 3)) * a 0 ^ 7 *
        exi_101 D a 0 1 * exi_101 D a 3 1 / (a 1 ^ 6 * a 3 ^ 5) := by
  have h0 := eva_108 0; have h1 := eva_108 1; have h3 := eva_108 3
  have e1 : a 3 / a 1 = (a 1 / a 3)⁻¹ := (inv_div _ _).symm
  have e2 : loc_100 a / a 1 ^ 8 = loc_100 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8 := by
    field_simp
  have hx : valuation_center_1 D δ (exi_116 a) = loc_100 a * -lam D a *
      symbol D δ (loc_100 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) ((a 1 / a 3)⁻¹) /
        (2 * a 3 ^ 4 * a 1 ^ 4) := by
    rw [← lambda_pair_swap_1, ← e2, ← e1, ← local_statistic_scale_invariant heq]; rfl
  rw [hx]
  unfold valuation_center_1 symbol
  generalize δ (loc_100 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) = u1
  generalize δ ((a 1 / a 3)⁻¹) = mem_subfield_of_algebraic_sequence
  generalize δ (loc_100 a / a 3 ^ 8) = triple_sub_one_mul_eq_zero
  generalize δ (a 1 / a 3) = u4
  have spe_100 : loc_100 a / a 3 ^ 8 * (a 3 / a 1) ^ 8 = loc_100 a / a 1 ^ 8 := by field_simp
  rw [← e1, spe_100]
  have hb' : a 0 ^ 8 - a 1 ^ 8 ≠ 0 := hb
  unfold lam exi_101 loc_100 at *
  simp only [Derivation.leibniz_div, Derivation.leibniz_pow, map_sub, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem first_pair_minor_relation [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (eva_108 : ∀ i, a i ≠ 0) (hbe : loc_100 a ≠ 0) (hp : exi_101 D a 0 1 ≠ 0) (int_109 : value_group_condition D w δ a X)
    (hei_103 : w (a 0) = w (a 1)) (h23 : w (a 2) = w (a 3)) (hle : w (a 0) ≤ w (a 2))
    (hb : o097893 w a ≠ scaled_from_cols_weight_le w a ^ 8) : w (valuation_center_1 D δ (exi_116 a) - valuation_center_1 D δ a) < X := by
  have hwa : ∀ i, w (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (eva_108 i)
  have exists_norm_reduction : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hN : n746359 w a = w (a 2) := by
    unfold n746359
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact hle
      · show w (a 1) ≤ w (a 2); rw [← hei_103]; exact hle
      · exact le_rfl
      · show w (a 3) ≤ w (a 2); rw [← h23]
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 2)
  have aev_102 : scaled_from_cols_weight_le w a = w (a 0 / a 2) := by
    unfold scaled_from_cols_weight_le; rw [← hei_103, ← h23, max_self, max_self, min_eq_left hle, hN, map_div₀]
  have hem : e721402 w a = w (a 0 / a 2) := by unfold e721402; rw [← hei_103, max_self, hN, map_div₀]
  have h_loc_21936 : e721402 w (exi_116 a) = 1 := by
    show max (w (a 2)) (w (a 3)) / n746359 w (exi_116 a) = 1
    rw [valuation_size_transform, hN, ← h23, max_self, div_self (hwa 2)]
  have hnb : o097893 w a = w (loc_100 a / a 2 ^ 8) := by unfold o097893; rw [hN, map_div₀, map_pow]
  have hc0 : w (a 0 / a 2) ≠ 0 := by rw [map_div₀]; exact div_ne_zero (hwa 0) (hwa 2)
  have h_le_6636 : w (loc_100 a / a 2 ^ 8) ≤ w (a 0 / a 2) ^ 8 := by
    simp only [map_div₀, map_pow, div_pow]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    show w (a 0 ^ 8 - a 1 ^ 8) ≤ _
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_pow, map_pow, ← hei_103, max_self]
  have hlt : w (loc_100 a / a 2 ^ 8) < w (a 0 / a 2) ^ 8 :=
    lt_of_le_of_ne h_le_6636 (by rw [← hnb, ← aev_102]; exact hb)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => w (exi_101 D a q.1 q.2))
  have hmax : ∀ i j, w (exi_101 D a i j) ≤ w (exi_101 D a q.1 q.2) := fun i j =>
    hq ▸ Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)) (Finset.mem_univ (i, j))
  have hlo_148 : w (exi_101 D a 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp
  have hqw : w (exi_101 D a q.1 q.2) ≠ 0 := fun h0 => hlo_148 (le_antisymm ((hmax 0 1).trans h0.le) zero_le)
  have tan_101 : exi_101 D a q.1 q.2 ≠ 0 := (Valuation.ne_zero_iff _).mp hqw
  have hep : f670928 D w a = w (exi_101 D a q.1 q.2 / a 2 ^ 2) := by
    unfold f670928; rw [hq, hN, map_div₀, map_pow]
  obtain ⟨s, hR, hz, -⟩ := int_109
  have h_le_8100 : f670928 D w (max_101 s a) = f670928 D w a ∧ o097893 w (max_101 s a) = o097893 w a ∧
      o153732 D w (max_101 s a) = o153732 D w a ∧ e721402 w (max_101 s a) = w (a 0 / a 2) := by
    cases s
    · exact ⟨rfl, rfl, rfl, hem⟩
    · refine ⟨quadruple_invariant_scale _ _, dyadic_transform_invariant _ heq, local_valuation_scale_invariant _ _, ?_⟩
      have hR' : measure_regular_on D w δ (exi_116 a) := hR
      unfold measure_regular_on at hR'
      rw [if_neg (by rw [h_loc_21936]; exact lt_irrefl _), coordinate_transform_involutive] at hR'
      show e721402 w (exi_116 a) = _
      rw [h_loc_21936, ← hem, hR'.1]
  obtain ⟨hs1, det_eq_weight_two_minor, h_le_7763, h_le_1065⟩ := h_le_8100
  unfold distinguished_value_1 at hz
  have hpos : p531163 D w (max_101 s a) ≤ X ^ 2 := hz ▸ le_max_of_le_left (le_max_right _ _)
  have h_le_2510 : (o153732 D w a * f670928 D w a) ^ 2 ≤ X ^ 2 := by
    rw [← hs1, ← h_le_7763]; exact hz ▸ le_max_of_le_left (le_max_left _ _)
  have h4 : w 4 < 1 := (valuation_four_eight_le_two hw).1.trans_lt hw
  obtain ⟨m, hm0, hmw, h_lt_1267⟩ : ∃ m : F, m ≠ 0 ∧
      w m = max (w (loc_100 a / a 2 ^ 8)) (w 4 * w (a 0 / a 2) ^ 8) ∧ w m < w (a 0 / a 2) ^ 8 := by
    rcases le_total (w (loc_100 a / a 2 ^ 8)) (w 4 * w (a 0 / a 2) ^ 8) with h | h
    · refine ⟨4 * (a 0 / a 2) ^ 8, ?_, ?_, ?_⟩
      · exact mul_ne_zero (by norm_num) (pow_ne_zero _ (div_ne_zero (eva_108 0) (eva_108 2)))
      · rw [max_eq_right h, map_mul, map_pow]
      · rw [map_mul, map_pow]
        exact mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.mpr hc0) 8) h4
    · exact ⟨loc_100 a / a 2 ^ 8, div_ne_zero hbe (pow_ne_zero _ (eva_108 2)), (max_eq_left h).symm, hlt⟩
  have h_lt_64 : p531163 D w (max_101 s a) = w ((exi_101 D a q.1 q.2 / a 2 ^ 2) ^ 4 * (loc_100 a / a 2 ^ 8) ^ 2 /
      ((a 0 / a 2) ^ 4 * m)) := by
    unfold p531163; rw [hs1, det_eq_weight_two_minor, h_le_1065, hep, hnb, ← hmw]; simp only [map_mul, map_div₀, map_pow]
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have hg : loc_100 a / a 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (eva_108 3))
  have double_block_equiv_1 := log_delta_div_pow_eight_bound hap hw hg hh
  have number_field_polynomial_4 := exists_analytic_local_left_inverse hap hh
  rw [valuation_center_factorization δ heq eva_108 hbe]
  set E2 := δ (loc_100 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) / (loc_100 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) -
    δ (loc_100 a / a 3 ^ 8) / (loc_100 a / a 3 ^ 8) + 8 * (δ (a 1 / a 3) / (a 1 / a 3)) with h_arg_6403
  set decode_assignment := δ (a 1 / a 3)⁻¹ / (a 1 / a 3)⁻¹ + δ (a 1 / a 3) / (a 1 / a 3) with h_arg_12446
  have f1 : w (exi_101 D a 3 1 / exi_101 D a q.1 q.2) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr hqw)).mpr (hmax 3 1)
  have map_ring_bifiltration_exp_mul_exp : w (a 2 / a 3) = 1 := by rw [map_div₀, h23, div_self (hwa 3)]
  have lie_bracket_matrix_intertwine : w (a 0 / a 1) = 1 := by rw [map_div₀, hei_103, div_self (hwa 1)]
  have bracket_map_of_fixed_vector : w (a 0 / a 2) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr (hwa 2))).mpr hle
  have hne' := eva_108
  have h0 := eva_108 0; have h1 := eva_108 1; have h2 := eva_108 2; have h3 := eva_108 3
  refine Valuation.map_add_lt _ ?_ ?_
  ·
    have key : (loc_100 a * lam D a ^ 2 * E2 / (2 * a 1 ^ 4 * a 3 ^ 4)) ^ 2 =
        (exi_101 D a q.1 q.2 / a 2 ^ 2) ^ 4 * (loc_100 a / a 2 ^ 8) ^ 2 / ((a 0 / a 2) ^ 4 * m) *
        ((exi_101 D a 3 1 / exi_101 D a q.1 q.2) ^ 4 * (E2 / 2) ^ 2 * (a 2 / a 3) ^ 12 * (a 0 / a 1) ^ 12 *
          (m / (a 0 / a 2) ^ 8)) := by
      unfold lam
      field_simp
    have f2 : w (E2 / 2) ≤ 1 := by
      rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr exists_norm_reduction)).mpr double_block_equiv_1
    have bracket_eq_zero_of_fixed : w (m / (a 0 / a 2) ^ 8) < 1 := by
      rw [map_div₀, map_pow]; exact (div_lt_one₀ (pow_pos (zero_lt_iff.mpr hc0) 8)).mpr h_lt_1267
    have hr : w ((exi_101 D a 3 1 / exi_101 D a q.1 q.2) ^ 4 * (E2 / 2) ^ 2 * (a 2 / a 3) ^ 12 *
        (a 0 / a 1) ^ 12 * (m / (a 0 / a 2) ^ 8)) < 1 := by
      simp only [map_mul, map_pow, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, one_pow, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one₀ (pow_le_one₀ zero_le f1) zero_le
        (pow_le_one₀ zero_le f2))) bracket_eq_zero_of_fixed
    have hP : 0 < w ((exi_101 D a q.1 q.2 / a 2 ^ 2) ^ 4 * (loc_100 a / a 2 ^ 8) ^ 2 /
        ((a 0 / a 2) ^ 4 * m)) := by
      refine zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ?_)
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero tan_101 (pow_ne_zero _ h2)))
        (pow_ne_zero _ (div_ne_zero hbe (pow_ne_zero _ h2))))
        (mul_ne_zero (pow_ne_zero _ (div_ne_zero h0 h2)) hm0)
    have hsq : w (loc_100 a * lam D a ^ 2 * E2 / (2 * a 1 ^ 4 * a 3 ^ 4)) ^ 2 < X ^ 2 := by
      rw [← map_pow, key, map_mul]
      exact (mul_lt_of_lt_one_right hP hr).trans_le (h_lt_64 ▸ hpos)
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
  ·
    have key : -4 * decode_assignment * a 0 ^ 7 * exi_101 D a 0 1 * exi_101 D a 3 1 / (a 1 ^ 6 * a 3 ^ 5) =
        exi_101 D a 0 1 / a 2 ^ 2 * (exi_101 D a q.1 q.2 / a 2 ^ 2) *
        ((exi_101 D a 3 1 / exi_101 D a q.1 q.2) * (a 0 / a 1) ^ 6 * (a 2 / a 3) ^ 5 * (a 0 / a 2) *
          (-4 * decode_assignment)) := by
      field_simp
    have g1 : w (-4 * decode_assignment) < 1 := by
      rw [map_mul, Valuation.map_neg]
      exact (mul_le_of_le_one_left' (h4.le)).trans_lt (number_field_polynomial_4.trans_lt hw)
    have hr : w ((exi_101 D a 3 1 / exi_101 D a q.1 q.2) * (a 0 / a 1) ^ 6 * (a 2 / a 3) ^ 5 * (a 0 / a 2) *
        (-4 * decode_assignment)) < 1 := by
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, one_pow, one_pow, mul_one,
        mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one₀ f1 zero_le bracket_map_of_fixed_vector)) g1
    have hp0 : 0 < w (exi_101 D a 0 1 / a 2 ^ 2) * w (exi_101 D a q.1 q.2 / a 2 ^ 2) := by
      refine zero_lt_iff.mpr (mul_ne_zero ?_ ?_) <;> rw [map_div₀, map_pow] <;>
        exact div_ne_zero (by assumption) (pow_ne_zero _ (hwa 2))
    have hnn : w (exi_101 D a 0 1 / a 2 ^ 2) ≤ o153732 D w a := by
      unfold o153732
      rw [hN, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have h_le_6506 : o153732 D w a * f670928 D w a ≤ X :=
      (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h_le_2510
    rw [key, map_mul, map_mul]
    calc w (exi_101 D a 0 1 / a 2 ^ 2) * w (exi_101 D a q.1 q.2 / a 2 ^ 2) * _
        < w (exi_101 D a 0 1 / a 2 ^ 2) * w (exi_101 D a q.1 q.2 / a 2 ^ 2) :=
          mul_lt_of_lt_one_right hp0 hr
      _ ≤ o153732 D w a * f670928 D w a := by rw [hep]; exact mul_le_mul' hnn le_rfl
      _ ≤ X := h_le_6506

theorem valuation_center_bound_of_ne [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hme_100 : Com_101 D a) (int_109 : value_group_condition D w δ a X)
    (hb : o097893 w a ≠ scaled_from_cols_weight_le w a ^ 8) : w (valuation_center_1 D δ (exi_116 a) - valuation_center_1 D δ a) < X := by
  have hei_103 := valuation_first_pair_eq (w := w) hme_100.eq hb
  have h_loc_22128 : (exi_116 a) 0 ^ 8 + (exi_116 a) 3 ^ 8 = (exi_116 a) 1 ^ 8 + (exi_116 a) 2 ^ 8 := by
    show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
    linear_combination -hme_100.eq
  have h23 : w (a 2) = w (a 3) :=
    valuation_first_pair_eq (w := w) (a := exi_116 a) h_loc_22128 (by rw [dyadic_transform_invariant w hme_100.eq, block_height_swap]; exact hb)
  have hbe : loc_100 a ≠ 0 := sub_ne_zero.mpr hme_100.off.1
  rcases le_total (w (a 0)) (w (a 2)) with hle | hle
  · exact first_pair_minor_relation hw hap hme_100.eq hme_100.ne hbe (hme_100.mat_109 0 1 (by decide)) int_109 hei_103 h23 hle hb
  · have := first_pair_minor_relation (a := exi_116 a) hw hap h_loc_22128 (fun i => by fin_cases i <;> exact hme_100.ne _)
      (by rw [local_statistic_scale_invariant hme_100.eq]; exact hbe) (hme_100.mat_109 2 3 (by decide)) (value_condition_pair_swap int_109) h23 hei_103
      hle (by rw [dyadic_transform_invariant w hme_100.eq, block_height_swap]; exact hb)
    rwa [coordinate_transform_involutive, Valuation.map_sub_swap] at this

theorem full_pair_swap [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hme_100 : Com_101 D a)
    (h : Full_1 D w δ a X) : Full_1 D w δ (exi_116 a) X := by
  obtain ⟨int_109, exists_linear_derivation_matrix⟩ := h
  refine ⟨value_condition_pair_swap int_109, ?_⟩
  rw [dyadic_transform_invariant w hme_100.eq, block_height_swap]
  by_cases hb : o097893 w a = scaled_from_cols_weight_le w a ^ 8
  · exact Or.inl hb
  right
  rcases exists_linear_derivation_matrix with h | h
  · exact absurd h hb
  rw [← h]
  refine Valuation.map_eq_of_sub_lt _ ?_
  rw [h]
  exact valuation_center_bound_of_ne hw hap hme_100 int_109 hb

end flat_and_local_section_of_dyadic_rescaling

theorem flat_and_local_section_of_dyadic_rescaling : monomial_parameter_condition := by
  intro K F _ _ _ _ _ D S a z X _ hme_100 L hF hS
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  obtain ⟨hX, finite_criterion_of_specialization, h0, hd⟩ := hF
  exact ⟨⟨hX, finite_criterion_of_specialization, flat_and_local_section_of_dyadic_rescaling.full_pair_swap h2 S.mul_vec_projection hme_100 h0,
    fun d => flat_and_local_section_of_dyadic_rescaling.full_pair_swap (flat_and_local_section_of_dyadic_rescaling.directional_value_lt_one S h2 d) (S.ap d) hme_100 (hd d)⟩,
    flat_and_local_section_of_dyadic_rescaling.local_section_scale hS⟩

end w_arith.ExtValProp

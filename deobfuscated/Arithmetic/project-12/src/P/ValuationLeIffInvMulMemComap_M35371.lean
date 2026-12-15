import P.FieldValuedPoint_M60787

noncomputable section

namespace w_arith.ExtValProp

open Classical w_arith.PolyValuations w_arith.BaseValGeom IntermediateField

namespace fermionic_vacuum_relations

theorem eq_of_power_series_of_neg_coeff_zero {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (eta_100 γ, -sum_109 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [eta_100, sum_109]

theorem eq_limit_of_normalized_gap {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ = eta_100 γ') (ho : sum_109 γ = sum_109 γ') :
    γ = γ' := by
  rw [eq_of_power_series_of_neg_coeff_zero h, eq_of_power_series_of_neg_coeff_zero h', hl, ho]

theorem valuation_le_iff_inv_mul_mem_comap {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ = eta_100 γ') :
    γ ≤ γ' ↔ sum_109 γ' ≤ sum_109 γ := by
  have e : γ ≤ γ' ↔ toLex (eta_100 γ, -sum_109 γ) ≤ toLex (eta_100 γ', -sum_109 γ') := by
    conv_lhs => rw [eq_of_power_series_of_neg_coeff_zero h, eq_of_power_series_of_neg_coeff_zero h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨-, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem directional_orders_zero {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (g : F) (h : ∀ d, 0 ≤ sum_109 (S.w d g)) (d : S.Dir) :
    sum_109 (S.w d g) = 0 := by
  by_contra eva_108
  have hp := finsum_pos h ⟨d, lt_of_le_of_ne (h d) (Ne.symm eva_108)⟩ (S.fin g)
  rw [S.sum g] at hp
  exact lt_irrefl _ hp

theorem weight_algebra_map_1 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.wei_121 (algebraMap K F c) := by
  by_cases hc : c = 0
  · simp [hc]
  have h0 : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr hc
  exact eq_limit_of_normalized_gap (by simpa using h0) (by simpa using h0) (S.size d _) (by rw [S.const d c, S.sum_compl_eq_zero_1])

theorem directional_valuation_two_lt_one_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, weight_algebra_map_1 S d, ← e]
  exact_mod_cast S.small

theorem directional_choice_estimate (h_le_3895 : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (ζ : F)
    (hz : ζ ^ 8 = -1) (hs : Com_101 D a) (d : S.Dir) (q : Fin 3 × Bool) :
    Com_101 D (exi_103 a ζ q) ∧ (measure_regular_on D (S.w d) (S.δ d) (exi_103 a ζ q) →
      valuation_parameter_1 D (S.w d) (S.δ d) a ζ = distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a ζ q) ∧
      zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a ζ = valuation_threshold D (S.w d) (S.δ d) (exi_103 a ζ q) ∧
      ∀ q', measure_regular_on D (S.w d) (S.δ d) (exi_103 a ζ q') → q'.1 = q.1) :=
  h_le_3895 K F D (S.w d) (S.δ d) a ζ (directional_valuation_two_lt_one_1 S d) (S.ap d) hz hs q

theorem height_ne_pow_of_not_full {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} {X : Γ} (int_109 : value_group_condition D w δ b X)
    (hF : ¬ Full_1 D w δ b X) : o097893 w b ≠ scaled_from_cols_weight_le w b ^ 8 ∧ w (valuation_center_1 D δ b) ≠ X :=
  ⟨fun h => hF ⟨int_109, Or.inl h⟩, fun h => hF ⟨int_109, Or.inr h⟩⟩

def derivation_expression_on_quadruple {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  lam D c * (exi_101 D c 1 0 / (c 0 * c 1)) * (c 0 / c 1) ^ 8 * (c 1 / c 3) ^ 4

def four_coordinate_derivation_ratio {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  lam D c * (exi_101 D c 3 2 / (c 2 * c 3)) * (c 2 / c 3) ^ 8 / (c 1 / c 3) ^ 4

theorem differential_square_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (h2 : distinguished_value_1 D w δ c = X ^ 2)
    (hA : (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2) (hnb : o097893 w c < e721402 w c ^ 8)
    (hE : w (valuation_center_1 D δ c) ^ 2 < X ^ 2) : p531163 D w c = X ^ 2 := by
  unfold distinguished_value_1 at h2
  rw [ite_cond_eq_true _ _ (eq_true hnb)] at h2
  have hle : p531163 D w c ≤ X ^ 2 := by
    rw [← h2]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  rcases lt_or_ge (p531163 D w c) (X ^ 2) with hlt | has_independent_restrictions
  · have h := max_lt (max_lt hA hlt) hE
    rw [h2] at h
    exact absurd h (lt_irrefl _)
  · exact le_antisymm hle has_independent_restrictions

theorem sq_lt_sq_of_small_factor {t t2 X : Γ} (h2 : t2 < 1) (hX : X ≠ 0) (ht : t ≤ t2 * X) :
    t ^ 2 < X ^ 2 := by
  have h1 : t2 * X < X := by
    have := mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hX)
    simpa using this
  exact pow_lt_pow_left₀ (lt_of_le_of_lt ht h1) zero_le two_ne_zero

theorem threshold_eq_of_square_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hd : distinguished_value_1 D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2) :
    valuation_threshold D w δ c = o153732 D w c * f670928 D w c := by
  simp only [valuation_threshold, hd, ↓reduceIte]

namespace directional_valuation_bound

theorem sub_one_small_of_octic_small {F : Type} [Field F] (w : Valuation F Γ) (B : F)
    (h2 : w 2 < 1) (hw : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 := by
  have hB : w B ≤ 1 := by
    by_contra h
    push_neg at h
    have h_loc_9582 : w 1 < w (B ^ 8) := by
      rw [Valuation.map_one, Valuation.map_pow]; exact one_lt_pow₀ h (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h_loc_9582, Valuation.map_pow] at hw
    exact absurd hw (not_lt.mpr (one_lt_pow₀ h (by norm_num)).le)
  have hBi : B ∈ w.integer := (Valuation.mem_integer_iff w B).mpr hB
  have t : ∀ (n : ℤ) (k : ℕ), (n : F) * B ^ k ∈ w.integer := fun n k =>
    mul_mem (intCast_mem _ n) (pow_mem hBi k)
  have hP : ((1 : ℤ) : F) * B ^ 0 + ((-4 : ℤ) : F) * B ^ 1 + ((14 : ℤ) : F) * B ^ 2 +
      ((-28 : ℤ) : F) * B ^ 3 + ((35 : ℤ) : F) * B ^ 4 + ((-28 : ℤ) : F) * B ^ 5 +
      ((14 : ℤ) : F) * B ^ 6 + ((-4 : ℤ) : F) * B ^ 7 ∈ w.integer :=
    add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (t _ _) (t _ _)) (t _ _))
      (t _ _)) (t _ _)) (t _ _)) (t _ _)) (t _ _)
  rw [Valuation.mem_integer_iff] at hP
  have key : (B - 1) ^ 8 = (B ^ 8 - 1) + 2 * (((1 : ℤ) : F) * B ^ 0 + ((-4 : ℤ) : F) * B ^ 1 +
      ((14 : ℤ) : F) * B ^ 2 + ((-28 : ℤ) : F) * B ^ 3 + ((35 : ℤ) : F) * B ^ 4 +
      ((-28 : ℤ) : F) * B ^ 5 + ((14 : ℤ) : F) * B ^ 6 + ((-4 : ℤ) : F) * B ^ 7) := by
    push_cast; ring
  have h_loc_9582 : w ((B - 1) ^ 8) < 1 := by
    rw [key]
    refine Valuation.map_add_lt w hw ?_
    rw [Valuation.map_mul]
    calc w 2 * _ ≤ w 2 * 1 := mul_le_mul_right hP _
      _ < 1 := by rw [mul_one]; exact h2
  rw [Valuation.map_pow] at h_loc_9582
  exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp h_loc_9582

theorem octic_symbol_identity {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (B b : F) (hB : B ≠ 0) (hb : b ≠ 0) (h1 : B ^ 8 ≠ 1) :
    (B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
      (B ^ 4 - 1) * (D b / b) =
      (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * (D b / b) := by
  have hβ : B ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]; exact (map_ne_zero _).mpr two_ne_zero
  have hD : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, nsmul_eq_mul,
      smul_eq_mul]
    push_cast; ring
  unfold symbol
  rw [hD]
  field_simp
  ring

theorem dyadic_octic_symbol_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (lattice_period_condition_holds : Bou_100)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (B b : F) (hB : B ≠ 0) (hb : b ≠ 0) (h1 : B ^ 8 ≠ 1)
    (hw : w (B ^ 8 - 1) < 1) :
    w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
      (B ^ 4 - 1) * (D b / b)) ≤
      w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))) := by
  rw [octic_symbol_identity D δ B b hB hb h1, Valuation.map_mul]
  exact (mul_comm _ _).trans_le (mul_le_mul_right
    ((lattice_period_condition_holds K F w δ h2 hap).2 B (sub_one_small_of_octic_small w B h2 hw)) _)

theorem deriv_div_div_self {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

theorem log_delta_div_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ x / x - δ y / y - δ (x / y) / (x / y)) ≤ w 2 := by
  have h := hap.mul (x / y) y
  rw [div_mul_cancel₀ x hy, ← map_mul, div_mul_cancel₀ x hy] at h
  have e : δ x / x - δ y / y - δ (x / y) / (x / y) =
      (δ x - x / y * δ y - y * δ (x / y)) / x := by
    field_simp
  have hwx : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hwx)]
  simpa using h

theorem valuation_four_mul_error {F : Type} [Field F] (w : Valuation F Γ) (s x y e f : F)
    (he : w e ≤ w 2) (hf : w f ≤ w 2) :
    w (4 * s + 4 * (x * e - f * y)) ≤ max (w (4 * s)) (w 8 * max (w x) (w y)) := by
  refine le_trans (Valuation.map_add w _ _) (max_le_max le_rfl ?_)
  have h_loc_9582 : (8 : F) = 4 * 2 := by norm_num
  rw [map_mul, h_loc_9582, map_mul, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · rw [map_mul, mul_comm]
    exact le_trans (mul_le_mul_left he _) (mul_le_mul_right (le_max_left _ _) _)
  · rw [map_mul]
    exact le_trans (mul_le_mul_left hf _) (mul_le_mul_right (le_max_right _ _) _)

theorem first_minor_valuation_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) :
    w (m768693 D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (m768693 D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have h_le_1636 := deriv_div_div_self D (c 2) (c 3) h2 h3
  have pulled_back_operator_condition := deriv_div_div_self D (c 1) (c 3) h1 h3
  have dA := deriv_div_div_self D (c 0) (c 1) h0 h1
  have eB := log_delta_div_error w δ hap (c 2) (c 3) h2 h3
  have antilinear_part_eq := log_delta_div_error w δ hap (c 1) (c 3) h1 h3
  have eA := log_delta_div_error w δ hap (c 0) (c 1) h0 h1
  have hB : c 2 / c 3 ≠ 0 := div_ne_zero h2 h3
  have hb : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have hA : c 0 / c 1 ≠ 0 := div_ne_zero h0 h1
  have int_104 : D (c 2 / c 3) = c 2 / c 3 * (D (c 2) / c 2 - D (c 3) / c 3) := by
    rw [← h_le_1636]; field_simp
  have representation_bound : D (c 1 / c 3) = c 1 / c 3 * (D (c 1) / c 1 - D (c 3) / c 3) := by
    rw [← pulled_back_operator_condition]; field_simp
  have ana_102 : D (c 0 / c 1) = c 0 / c 1 * (D (c 0) / c 0 - D (c 1) / c 1) := by
    rw [← dA]; field_simp
  constructor
  · have e : m768693 D δ c 0 = c 1 * c 2 * c 3 * (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        4 * (D (c 1 / c 3) / (c 1 / c 3) * (δ (c 2) / c 2 - δ (c 3) / c 3 -
          δ (c 2 / c 3) / (c 2 / c 3)) - (δ (c 1) / c 1 - δ (c 3) / c 3 -
          δ (c 1 / c 3) / (c 1 / c 3)) * (D (c 2 / c 3) / (c 2 / c 3)))) := by
      unfold m768693 row_100 symbol
      simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.succAbove, Function.comp]
      simp
      rw [int_104, representation_bound]
      generalize δ (c 2 / c 3) = β
      generalize δ (c 1 / c 3) = γ
      field_simp
      ring
    rw [e, map_mul]
    exact mul_le_mul_right (valuation_four_mul_error w _ _ _ _ _ eB antilinear_part_eq) _
  · have e : m768693 D δ c 2 = -(c 0 * c 1 * c 3 * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3) +
        4 * (D (c 1 / c 3) / (c 1 / c 3) * (δ (c 0) / c 0 - δ (c 1) / c 1 -
          δ (c 0 / c 1) / (c 0 / c 1)) - (δ (c 1) / c 1 - δ (c 3) / c 3 -
          δ (c 1 / c 3) / (c 1 / c 3)) * (D (c 0 / c 1) / (c 0 / c 1))))) := by
      unfold m768693 row_100 symbol
      simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.succAbove, Function.comp]
      simp
      rw [ana_102, representation_bound]
      generalize δ (c 0 / c 1) = β
      generalize δ (c 1 / c 3) = γ
      field_simp
      ring
    rw [e, Valuation.map_neg, map_mul]
    exact mul_le_mul_right (valuation_four_mul_error w _ _ _ _ _ eA antilinear_part_eq) _

theorem scaled_square_le_of_four_bounds {E x a b c d R : Γ} (h : x ≤ max a (max b (max c d)))
    (ha : (E * a) ^ 2 ≤ R) (hb : (E * b) ^ 2 ≤ R) (hc : (E * c) ^ 2 ≤ R)
    (hd : (E * d) ^ 2 ≤ R) : (E * x) ^ 2 ≤ R := by
  have key : ∀ t, x ≤ t → (E * t) ^ 2 ≤ R → (E * x) ^ 2 ≤ R := fun t hx ht =>
    le_trans (pow_le_pow_left₀ zero_le (mul_le_mul_of_nonneg_left hx zero_le) 2) ht
  rcases le_max_iff.mp h with h' | h'
  · exact key _ h' ha
  rcases le_max_iff.mp h' with h' | h'
  · exact key _ h' hb
  rcases le_max_iff.mp h' with h' | h'
  · exact key _ h' hc
  · exact key _ h' hd

theorem log_deriv_ratio_eq_minor {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (eva_108 : ∀ k, c k ≠ 0) (i j : Fin 4) :
    D (c i / c j) / (c i / c j) = exi_101 D c j i / (c i * c j) := by
  rw [Derivation.leibniz_div, exi_101]
  simp only [smul_eq_mul]
  field_simp [eva_108 i, eva_108 j]

theorem minor_bound_of_symbol_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hsym : (∀ B b : F, B ≠ 0 → b ≠ 0 → B ^ 8 ≠ 1 → w (B ^ 8 - 1) < 1 →
      w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
        (B ^ 4 - 1) * (D b / b)) ≤
        w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))))
    (stable_subspace_of_commuting_span : ∀ c : Fin 4 → F, (∀ k, c k ≠ 0) →
      w (m768693 D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (m768693 D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))))
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F) (hs : Com_101 D c)
    (hc : ∀ k, w (c k) = n746359 w c) (hnb : o097893 w c < 1)
    (hla : w (exi_101 D c 1 3) = f670928 D w c * n746359 w c ^ 2) :
    (f670928 D w c * exi_136 D w δ c 0) ^ 2 ≤
      max (max (w (valuation_center_1 D δ c) ^ 2) (p531163 D w c)) ((w 2 * f670928 D w c ^ 2) ^ 2) := by
  have eva_108 := hs.ne
  have lie_103 : n746359 w c ≠ 0 := by rw [← hc 0]; exact (Valuation.ne_zero_iff w).mpr (eva_108 0)
  have h_lt_359 : ∀ n : ℕ, 0 < n746359 w c ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero n lie_103)
  have hem : e721402 w c = 1 := by rw [e721402, hc 0, hc 1, max_self, div_self lie_103]
  have hsup : ∀ i j, w (exi_101 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by
    intro i j
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have h_loc_21249 : ∀ i j, w (D (c i / c j) / (c i / c j)) = w (exi_101 D c j i) / n746359 w c ^ 2 := by
    intro i j
    rw [log_deriv_ratio_eq_minor D c eva_108, map_div₀, map_mul, hc i, hc j, ← sq]
  have h31 : exi_101 D c 3 1 = -exi_101 D c 1 3 := by simp only [exi_101]; ring
  have hdb : w (D (c 1 / c 3) / (c 1 / c 3)) = f670928 D w c := by
    rw [h_loc_21249, h31, Valuation.map_neg, hla, mul_div_cancel_right₀ _ (pow_ne_zero 2 lie_103)]
  have h_loc_15222 : w (D (c 2 / c 3) / (c 2 / c 3)) ≤ f670928 D w c := by
    rw [h_loc_21249, div_le_iff₀ (h_lt_359 2)]; exact hsup 3 2
  have hB1 : w (c 2 / c 3) = 1 := by rw [map_div₀, hc 2, hc 3, div_self lie_103]
  have hb1 : w (c 1 / c 3) = 1 := by rw [map_div₀, hc 1, hc 3, div_self lie_103]
  have hB0 : c 2 / c 3 ≠ 0 := div_ne_zero (eva_108 2) (eva_108 3)
  have analytic_polynomial_condition_of_special_linear : c 1 / c 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have h_loc_4261 : loc_100 c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
    have e := hs.eq
    rw [div_pow, div_sub_one (pow_ne_zero 8 (eva_108 3))]
    unfold loc_100
    congr 1
    linear_combination e
  have h_loc_7519 : loc_100 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have h_loc_12982 : w ((c 2 / c 3) ^ 8 - 1) = o097893 w c := by
    rw [← h_loc_4261, map_div₀, map_pow, hc 3]; rfl
  have h_le_1699 : (c 2 / c 3) ^ 8 ≠ 1 := by
    intro h
    apply h_loc_7519
    have h0 : loc_100 c / c 3 ^ 8 = 0 := by rw [h_loc_4261, h, sub_self]
    exact (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 8 (eva_108 3))
  have hy := hsym _ _ hB0 analytic_polynomial_condition_of_special_linear h_le_1699 (h_loc_12982 ▸ hnb)
  rw [hdb, h_loc_12982] at hy
  obtain ⟨x, hx⟩ : ∃ x, x = ((c 2 / c 3) ^ 8 - 1) / 2 *
      symbol D δ ((c 2 / c 3) ^ 8 - 1) (c 1 / c 3) := ⟨_, rfl⟩
  obtain ⟨y, hy'⟩ : ∃ y, y = 4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (c 2 / c 3) ^ 4 - 1 := ⟨_, rfl⟩
  rw [← hx, ← hy', ← hq] at hy
  have hwy : w y = w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) := by
    rw [hy', show 4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) =
      (c 2 / c 3) ^ 8 * (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) by ring, map_mul, map_pow, hB1,
      one_pow, one_mul]
  have hwz : w (q * (D (c 1 / c 3) / (c 1 / c 3))) = w q * f670928 D w c := by rw [map_mul, hdb]
  have h_loc_15048 : w y ≤ max (w x) (max (w (q * (D (c 1 / c 3) / (c 1 / c 3))))
      (w (x - y - q * (D (c 1 / c 3) / (c 1 / c 3))))) := by
    set z := q * (D (c 1 / c 3) / (c 1 / c 3))
    have e : y = x - (x - y - z) - z := by ring
    have h1 := w.map_sub (x - (x - y - z)) z
    have h2 := w.map_sub x (x - y - z)
    rw [← e] at h1
    exact le_trans h1 (max_le (le_trans h2 (max_le (le_max_left _ _)
      (le_max_of_le_right (le_max_right _ _)))) (le_max_of_le_right (le_max_left _ _)))
  have h_loc_9086 : w (valuation_center_1 D δ c) = f670928 D w c * w x := by
    have e : valuation_center_1 D δ c = lam D c * x * (c 3 ^ 4 / c 1 ^ 4) := by
      rw [valuation_center_1, h_loc_4261, hx, ← h_loc_4261]
      by_cases h_le_6587 : (2 : F) = 0
      · simp [h_le_6587]
      · field_simp [eva_108 1, eva_108 3]
    have hl : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
      rw [lam, log_deriv_ratio_eq_minor D c eva_108]
    rw [e, map_mul, map_mul, hl, hdb, map_div₀, map_pow, map_pow, hc 1, hc 3,
      div_self (pow_ne_zero 4 lie_103), mul_one]
  have h_ne_zero_401 : w 4 = w 2 ^ 2 := by
    rw [sq, ← map_mul]; norm_num
  have h_le_2956 : w 4 ≤ w 2 := by
    rw [h_ne_zero_401, sq]; exact (mul_le_mul_of_nonneg_left h2.le zero_le).trans (mul_one _).le
  have h_le_1696 : w 4 ≤ 1 := h_le_2956.trans h2.le
  have h_loc_14296 : w 8 ≤ w 2 := by
    have e : w 8 = w 2 * w 4 := by rw [← map_mul]; norm_num
    rw [e]; exact (mul_le_mul_of_nonneg_left h_le_1696 zero_le).trans (mul_one _).le
  have h_le_3549 : w ((c 2 / c 3) ^ 2 - 1) ≤ 1 :=
    (w.map_sub _ _).trans (max_le (by rw [map_pow, hB1, one_pow]) w.map_one.le)
  have h_loc_5346 : w (2 * ((c 2 / c 3) ^ 2 - 1)) ≤ w 2 := by
    rw [map_mul]; exact (mul_le_mul_of_nonneg_left h_le_3549 zero_le).trans (mul_one _).le
  have hS : w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) ≤
      max (w x) (max (w q * f670928 D w c) (max (w 2 * f670928 D w c) (o097893 w c * f670928 D w c))) := by
    rw [← hwy]
    refine le_trans h_loc_15048 (max_le (le_max_left _ _) (max_le ?_ ?_))
    · rw [hwz]; exact le_max_of_le_right (le_max_left _ _)
    · refine le_trans hy ?_
      have hm : max (w (2 * ((c 2 / c 3) ^ 2 - 1))) (max (w 4) (o097893 w c)) ≤ max (w 2) (o097893 w c) :=
        max_le (le_max_of_le_left h_loc_5346) (max_le (le_max_of_le_left h_le_2956) (le_max_right _ _))
      rcases le_max_iff.mp hm with h' | h'
      · calc _ ≤ f670928 D w c * w 2 := mul_le_mul_of_nonneg_left h' zero_le
          _ = w 2 * f670928 D w c := mul_comm _ _
          _ ≤ _ := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      · calc _ ≤ f670928 D w c * o097893 w c := mul_le_mul_of_nonneg_left h' zero_le
          _ = o097893 w c * f670928 D w c := mul_comm _ _
          _ ≤ _ := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hmn : exi_136 D w δ c 0 ≤ max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3))) (w 8 * f670928 D w c) := by
    have hm := (stable_subspace_of_commuting_span c eva_108).1
    rw [exi_136, div_le_iff₀ (h_lt_359 3)]
    calc w (m768693 D δ c 0) ≤ _ := hm
      _ = max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
          (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) *
          n746359 w c ^ 3 := by
        rw [map_mul, map_mul, hc 1, hc 2, hc 3, mul_comm]; congr 1; rw [pow_three, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (max_le_max le_rfl
          (mul_le_mul_of_nonneg_left (max_le hdb.le h_loc_15222) zero_le)) zero_le
  have hmn' : exi_136 D w δ c 0 ≤
      max (w x) (max (w q * f670928 D w c) (max (w 2 * f670928 D w c) (o097893 w c * f670928 D w c))) :=
    hmn.trans (max_le hS (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left
      (mul_le_mul_of_nonneg_right h_loc_14296 zero_le)))))
  have hpos : p531163 D w c = f670928 D w c ^ 4 * o097893 w c ^ 2 / max (o097893 w c) (w 4) := by
    rw [p531163, hem]; simp only [one_pow, one_mul, mul_one]
  have h_ne_zero_1225 : o097893 w c ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff w).mpr h_loc_7519) (pow_ne_zero 8 lie_103)
  have h_lt_948 : 0 < max (o097893 w c) (w 4) := lt_of_lt_of_le (zero_lt_iff.mpr h_ne_zero_1225) (le_max_left _ _)
  have h_le_1682 : max (o097893 w c) (w 4) ≤ 1 := max_le hnb.le h_le_1696
  refine scaled_square_le_of_four_bounds hmn' ?_ ?_ ?_ ?_
  · rw [← h_loc_9086]; exact le_max_of_le_left (le_max_left _ _)
  · rcases le_or_gt (w q) (w 2) with rat_norm_inv_two_le_one | rat_norm_inv_two_le_one
    · refine le_trans (pow_le_pow_left₀ zero_le (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right rat_norm_inv_two_le_one zero_le) zero_le) 2) ?_
      refine le_max_of_le_right (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hlo_172 : w (q + 2) = w q := w.map_add_eq_of_lt_left rat_norm_inv_two_le_one
      have hqb : o097893 w c = w q ^ 2 := by
        rw [← h_loc_12982, show (c 2 / c 3) ^ 8 - 1 = q * (q + 2) by rw [hq]; ring, map_mul, hlo_172, sq]
      have h4 : w 4 < o097893 w c := by rw [h_ne_zero_401, hqb]; exact pow_lt_pow_left₀ rat_norm_inv_two_le_one zero_le two_ne_zero
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hpos, max_eq_left h4.le, hqb, eq_div_iff (pow_ne_zero 2 (zero_le.trans_lt rat_norm_inv_two_le_one).ne')]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · refine le_max_of_le_right (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [hpos, le_div_iff₀ h_lt_948]
    calc _ ≤ (f670928 D w c * (o097893 w c * f670928 D w c)) ^ 2 * 1 := mul_le_mul_of_nonneg_left h_le_1682 zero_le
      _ = _ := by simp only [mul_one, pow_succ, pow_zero, one_mul]; ac_rfl

theorem square_error_of_delta_approx {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (h d : F) (hh : w (δ h - d) ≤ w 2 * w h) :
    w (δ (h ^ 2) - 2 * h * d) ≤ w 2 * w h ^ 2 := by
  have e : δ (h ^ 2) - 2 * h * d = (δ (h * h) - h * δ h - h * δ h) + 2 * h * (δ h - d) := by
    rw [pow_two]; ring
  rw [e]
  apply Valuation.map_add_le
  · have hm := hap.mul h h
    push_cast at hm
    rw [pow_two]; exact hm
  · rw [Valuation.map_mul, Valuation.map_mul, pow_two]
    calc w 2 * w h * w (δ h - d) ≤ w 2 * w h * (w 2 * w h) := mul_le_mul_right hh _
      _ = w 2 * (w h * w h) * w 2 := by simp only [mul_comm, mul_left_comm]
      _ ≤ w 2 * (w h * w h) := mul_le_of_le_one_right' h2.le

theorem octic_derivation_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (b : F) :
    w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w 2 * w b ^ 8 := by
  have s1 := square_error_of_delta_approx w δ h2 hap b (δ b) (by simp)
  have s2 := square_error_of_delta_approx w δ h2 hap (b ^ 2) (2 * b * δ b) (by
    rw [Valuation.map_pow]; exact s1)
  have mul_vec_eq_zero_of_det_ne_zero := square_error_of_delta_approx w δ h2 hap (b ^ 4) (2 * b ^ 2 * (2 * b * δ b)) (by
    have e1 : b ^ 4 = (b ^ 2) ^ 2 := by ring
    rw [e1, Valuation.map_pow w (b ^ 2) 2]; exact s2)
  have e2 : (8 : F) * b ^ 7 * δ b = 2 * b ^ 4 * (2 * b ^ 2 * (2 * b * δ b)) := by ring
  have spe_100 : b ^ 8 = (b ^ 4) ^ 2 := by ring
  have finite_prime_condition_of_max_valuation_diff : w b ^ 8 = w (b ^ 4) ^ 2 := by rw [Valuation.map_pow, ← pow_mul]
  rw [finite_prime_condition_of_max_valuation_diff, e2, spe_100]
  exact mul_vec_eq_zero_of_det_ne_zero

theorem symbol_octic_factor_error {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (al b : F) (dependent_of_height_axioms : al ≠ 0) (hb : b ≠ 0) :
    w (symbol D δ (b ^ 8 * al) b - symbol D δ al b) ≤ w 2 * w (D b / b) := by
  have key : symbol D δ (b ^ 8 * al) b - symbol D δ al b =
      (δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b)) / b ^ 8 / al * (D b / b) := by
    simp only [symbol, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    generalize δ (b ^ 8 * al) = d1
    generalize δ al = d2
    generalize δ b = d3
    generalize D b = analytic_complexity_bound
    generalize D al = valuation_bound_of_zero_free_polydisc
    field_simp
    ring
  have hE : w (δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b)) ≤
      w 2 * (w b ^ 8 * w al) := by
    have e : δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b) =
        (δ (b ^ 8 * al) - b ^ 8 * δ al - al * δ (b ^ 8)) + al * (δ (b ^ 8) - 8 * b ^ 7 * δ b) := by
      ring
    rw [e]
    apply Valuation.map_add_le
    · have hm := hap.mul (b ^ 8) al
      push_cast at hm
      rwa [Valuation.map_pow] at hm
    · rw [Valuation.map_mul]
      calc w al * w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w al * (w 2 * w b ^ 8) :=
            mul_le_mul_right (octic_derivation_error_bound w δ h2 hap b) _
        _ = w 2 * (w b ^ 8 * w al) := by simp only [mul_comm, mul_left_comm]
  have h_loc_1308 : w b ^ 8 * w al ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff w).mpr hb))
      ((Valuation.ne_zero_iff w).mpr dependent_of_height_axioms)
  rw [key, Valuation.map_mul, Valuation.map_div, Valuation.map_div, Valuation.map_pow]
  apply mul_le_mul_left
  rw [div_div, div_le_iff₀ (zero_lt_iff.mpr h_loc_1308)]
  exact hE

theorem nested_max_scale_bound {M L S exi_136 Y p2 t2 integral_base_of_positive_level t8 a x residue_subspace_relation coordinate_row_pairing : Γ}
    (hmn : exi_136 ≤ M ^ 2 * max coordinate_row_pairing (t8 * max L residue_subspace_relation)) (h_loc_14464 : residue_subspace_relation ≤ L)
    (hsA : coordinate_row_pairing ≤ max S (L * max t2 (max a x))) (h_loc_9582 : t8 ≤ t2) (hY : Y = M ^ 4 * L * S)
    (hp : integral_base_of_positive_level < a → p2 = (M * (M * L)) ^ 4 * a) (hx : x ≤ t2 ∨ a = x ^ 2) (ha : a ≤ 1)
    (h4 : integral_base_of_positive_level = t2 ^ 2) :
    (M * (M * L) * exi_136) ^ 2 ≤ max (max (Y ^ 2) p2) ((t2 * (M * (M * L)) ^ 2) ^ 2) := by
  have hX : max coordinate_row_pairing (t8 * max L residue_subspace_relation) ≤ max S (L * max t2 (max a x)) := by
    refine max_le hsA (le_trans ?_ (le_max_right _ _))
    rw [max_eq_left h_loc_14464, mul_comm]
    exact mul_le_mul_right (le_trans h_loc_9582 (le_max_left _ _)) _
  have h1 : M * (M * L) * exi_136 ≤ max Y ((M * (M * L)) ^ 2 * max t2 (max a x)) := by
    calc M * (M * L) * exi_136 ≤ M * (M * L) * (M ^ 2 * max S (L * max t2 (max a x))) :=
          mul_le_mul_right (le_trans hmn (mul_le_mul_right hX _)) _
      _ = max Y ((M * (M * L)) ^ 2 * max t2 (max a x)) := by
        rw [mul_max, mul_max, hY]
        congr 1
        all_goals
          (simp only [pow_succ, pow_zero, one_mul]
           try simp only [mul_comm, mul_left_comm, mul_assoc])
  have h2' : (M * (M * L) * exi_136) ^ 2 ≤
      max (Y ^ 2) (((M * (M * L)) ^ 2 * max t2 (max a x)) ^ 2) := by
    rcases le_total Y ((M * (M * L)) ^ 2 * max t2 (max a x)) with h | h
    · rw [max_eq_right h] at h1
      exact le_trans (pow_le_pow_left₀ zero_le h1 2) (le_max_right _ _)
    · rw [max_eq_left h] at h1
      exact le_trans (pow_le_pow_left₀ zero_le h1 2) (le_max_left _ _)
  have idempotent_1 : a ^ 2 ≤ a := by rw [pow_two]; exact mul_le_of_le_one_right' ha
  have hc : max t2 (max a x) ^ 2 ≤ t2 ^ 2 ∨ (integral_base_of_positive_level < a ∧ max t2 (max a x) ^ 2 ≤ a) := by
    rcases le_or_gt a integral_base_of_positive_level with hat | hat
    · left
      rcases max_choice t2 (max a x) with e | e <;> rw [e]
      rcases max_choice a x with e' | e' <;> rw [e']
      · exact le_trans idempotent_1 (h4 ▸ hat)
      · rcases hx with hx | hx
        · exact pow_le_pow_left₀ zero_le hx 2
        · rw [← hx]; exact h4 ▸ hat
    · right
      refine ⟨hat, ?_⟩
      rcases max_choice t2 (max a x) with e | e <;> rw [e]
      · exact (h4 ▸ hat).le
      rcases max_choice a x with e' | e' <;> rw [e']
      · exact idempotent_1
      · rcases hx with hx | hx
        · exact le_trans (pow_le_pow_left₀ zero_le hx 2) (h4 ▸ hat).le
        · exact hx.symm.le
  have e2 : ((M * (M * L)) ^ 2 * max t2 (max a x)) ^ 2 =
      (M * (M * L)) ^ 4 * max t2 (max a x) ^ 2 := by
    rw [mul_pow, ← pow_mul]
  refine le_trans h2' (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) ?_)
  rw [e2]
  rcases hc with h | ⟨hlt, h⟩
  · refine le_trans ?_ (le_max_right _ _)
    have spe_100 : (t2 * (M * (M * L)) ^ 2) ^ 2 = (M * (M * L)) ^ 4 * t2 ^ 2 := by
      rw [mul_pow, mul_comm, ← pow_mul]
    rw [spe_100]
    exact mul_le_mul_right h _
  · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
    rw [hp hlt]
    exact mul_le_mul_right h _

theorem simplify_octic_scale_quotient {M L a integral_base_of_positive_level : Γ} (hM : M ≠ 0) (ha : a ≠ 0) (h : integral_base_of_positive_level ≤ a) :
    (M * L) ^ 4 * (M ^ 8 * a) ^ 2 / (M ^ 4 * max (M ^ 8 * a) (integral_base_of_positive_level * M ^ 8)) =
      (M * (M * L)) ^ 4 * a := by
  have h_le_8669 : max (M ^ 8 * a) (integral_base_of_positive_level * M ^ 8) = M ^ 8 * a :=
    max_eq_left (by rw [mul_comm]; exact mul_le_mul_right h _)
  have hn : M ^ 8 * a ≠ 0 := mul_ne_zero (pow_ne_zero 8 hM) ha
  rw [h_le_8669, div_eq_iff (mul_ne_zero (pow_ne_zero 4 hM) hn)]
  have differential_control_of_integrality : M ^ 8 = M ^ 4 * M ^ 4 := by rw [← pow_add]
  rw [pow_two, differential_control_of_integrality, mul_pow M (M * L)]
  generalize M ^ 4 = P
  generalize (M * L) ^ 4 = X
  simp only [mul_comm, mul_left_comm]

theorem fiber_bound_of_symbol_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hsym : (∀ B b : F, B ≠ 0 → b ≠ 0 → B ^ 8 ≠ 1 → w (B ^ 8 - 1) < 1 →
      w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
        (B ^ 4 - 1) * (D b / b)) ≤
        w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))))
    (stable_subspace_of_commuting_span : ∀ c : Fin 4 → F, (∀ k, c k ≠ 0) →
      w (m768693 D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (m768693 D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))))
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F) (hs : Com_101 D c)
    (h_le_3672 : w (c 0) = w (c 1)) (nor_101 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c)
    (hnb : o097893 w c < e721402 w c ^ 8) (hpn : exists_factorial_unit_bound D w c ≤ e721402 w c * f670928 D w c)
    (hla : w (exi_101 D c 1 3) = f670928 D w c * n746359 w c ^ 2) :
    (e721402 w c * f670928 D w c * exi_136 D w δ c 2) ^ 2 ≤
      max (max (w (valuation_center_1 D δ c) ^ 2) (p531163 D w c)) ((w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2) := by
  have eva_108 := hs.ne
  have hw : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (eva_108 k)
  have lie_103 : n746359 w c ≠ 0 := by rw [← hc3]; exact hw 3
  have hMN : w (c 1) = e721402 w c * n746359 w c := by
    unfold e721402; rw [h_le_3672, max_self, div_mul_cancel₀ _ lie_103]
  have first_period_eq : e721402 w c ≠ 0 := by intro h; apply hw 1; rw [hMN, h, zero_mul]
  have dimension_eq_1 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have exists_norm_reduction : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr dimension_eq_1
  have h_ne_zero_861 : c 0 / c 1 ≠ 0 := div_ne_zero (eva_108 0) (eva_108 1)
  have analytic_polynomial_condition_of_special_linear : c 1 / c 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have h_loc_20418 : (c 0 / c 1) ^ 8 ≠ 1 := by
    rw [div_pow, ne_eq, div_eq_one_iff_eq (pow_ne_zero _ (eva_108 1))]; exact hs.off.1
  have hα0 : (c 0 / c 1) ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr h_loc_20418
  have hbe : loc_100 c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have := eva_108 1
    unfold loc_100; field_simp; try ring
  have hβ : loc_100 c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have := eva_108 1; have := eva_108 3
    unfold loc_100; field_simp; try ring
  have homogeneous_pred : D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
    have := eva_108 1; have := eva_108 3
    unfold lam exi_101; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; try ring
  have h_le_1116 : D (c 0 / c 1) / (c 0 / c 1) = exi_101 D c 1 0 / (c 0 * c 1) := by
    have := eva_108 0; have := eva_108 1
    unfold exi_101; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; try ring
  have h_loc_9086 : valuation_center_1 D δ c = (c 1 / c 3) ^ 4 * (D (c 1 / c 3) / (c 1 / c 3)) *
      (((c 0 / c 1) ^ 8 - 1) / 2 *
        symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)) := by
    unfold valuation_center_1
    rw [hβ, homogeneous_pred]
    generalize symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) = s
    generalize lam D c = l
    have := eva_108 0; have := eva_108 1; have := eva_108 3
    unfold loc_100; field_simp; try ring
  have h_loc_10206 : w (exi_101 D c 3 1) = w (exi_101 D c 1 3) := by
    rw [show exi_101 D c 3 1 = -exi_101 D c 1 3 by unfold exi_101; ring, Valuation.map_neg]
  have h_loc_11664 : w (exi_101 D c 1 0) = w (exi_101 D c 0 1) := by
    rw [show exi_101 D c 1 0 = -exi_101 D c 0 1 by unfold exi_101; ring, Valuation.map_neg]
  have hwb : w (c 1 / c 3) = e721402 w c := by
    rw [Valuation.map_div, hMN, hc3, mul_div_cancel_right₀ _ lie_103]
  have h_loc_24577 : o097893 w c = e721402 w c ^ 8 * w ((c 0 / c 1) ^ 8 - 1) := by
    unfold o097893
    rw [hbe, Valuation.map_mul, Valuation.map_pow, hMN, mul_pow, div_eq_iff (pow_ne_zero 8 lie_103)]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have harnack_imaginary_part : w ((c 0 / c 1) ^ 8 - 1) < 1 := by
    rw [h_loc_24577] at hnb
    by_contra hc
    exact absurd hnb (not_lt.mpr (le_mul_of_one_le_right' (not_lt.mp hc)))
  have h_mem_1944 : f670928 D w c = e721402 w c * w (D (c 1 / c 3) / (c 1 / c 3)) := by
    rw [homogeneous_pred]; unfold lam
    rw [Valuation.map_div, Valuation.map_mul, h_loc_10206, hla, hMN, hc3, ← mul_div_assoc, eq_comm,
      div_eq_iff (mul_ne_zero (mul_ne_zero first_period_eq lie_103) lie_103), pow_two]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have h_loc_14464 : w (D (c 0 / c 1) / (c 0 / c 1)) ≤ w (D (c 1 / c 3) / (c 1 / c 3)) := by
    rw [h_le_1116, Valuation.map_div, Valuation.map_mul, h_loc_11664,
      div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero (hw 0) (hw 1)))]
    unfold exists_factorial_unit_bound at hpn
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 lie_103)), h_mem_1944] at hpn
    refine le_trans hpn (le_of_eq ?_)
    rw [h_le_3672, hMN, pow_two]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hmn : exi_136 D w δ c 2 ≤ e721402 w c ^ 2 * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
      (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))) := by
    unfold exi_136
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 lie_103))]
    refine le_trans (stable_subspace_of_commuting_span c eva_108).2 (le_of_eq ?_)
    rw [Valuation.map_mul, Valuation.map_mul, h_le_3672, hMN, hc3]
    simp only [pow_succ, pow_zero, one_mul]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have h_loc_2200 : w (c 0 / c 1) = 1 := by rw [Valuation.map_div, h_le_3672, div_self (hw 1)]
  have h_loc_992 : w ((c 0 / c 1) ^ 8) = 1 := by rw [Valuation.map_pow, h_loc_2200, one_pow]
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, pow_two]
  have h42 : w 4 ≤ w 2 := by rw [h4, pow_two]; exact mul_le_of_le_one_left' h2.le
  have h_loc_9582 : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, Valuation.map_mul]
    exact mul_le_of_le_one_right' (le_trans h42 h2.le)
  have h_loc_10225 : w (2 * ((c 0 / c 1) ^ 2 - 1)) ≤ w 2 := by
    rw [Valuation.map_mul]
    refine mul_le_of_le_one_right' (Valuation.map_sub_le w ?_ ?_)
    · rw [Valuation.map_pow, h_loc_2200, one_pow]
    · rw [Valuation.map_one]
  have hx : w ((c 0 / c 1) ^ 4 - 1) ≤ w 2 ∨
      w ((c 0 / c 1) ^ 8 - 1) = w ((c 0 / c 1) ^ 4 - 1) ^ 2 := by
    rcases le_or_gt (w ((c 0 / c 1) ^ 4 - 1)) (w 2) with h | h
    · exact Or.inl h
    · right
      have e : (c 0 / c 1) ^ 8 - 1 = ((c 0 / c 1) ^ 4 - 1) * (((c 0 / c 1) ^ 4 - 1) + 2) := by ring
      rw [e, Valuation.map_mul, Valuation.map_add_eq_of_lt_left w h, pow_two]
  have hsA := hsym (c 0 / c 1) (c 1 / c 3) h_ne_zero_861 analytic_polynomial_condition_of_special_linear h_loc_20418 harnack_imaginary_part
  have qua_113 := symbol_octic_factor_error D w δ h2 hap ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3) hα0 analytic_polynomial_condition_of_special_linear
  have hlo_102 : 4 * symbol D δ (c 0 / c 1) (c 1 / c 3) * (c 0 / c 1) ^ 8 =
      ((c 0 / c 1) ^ 8 - 1) / 2 * symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)
      - ((c 0 / c 1) ^ 8 - 1) / 2 *
        (symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)
          - symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3))
      - ((c 0 / c 1) ^ 4 - 1) * (D (c 1 / c 3) / (c 1 / c 3))
      - (((c 0 / c 1) ^ 8 - 1) / 2 * symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3)
        - 4 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3)
        - ((c 0 / c 1) ^ 4 - 1) * (D (c 1 / c 3) / (c 1 / c 3))) := by ring
  set A := c 0 / c 1 with hA
  set b := c 1 / c 3 with hb
  set L := w (D b / b) with hL
  set a := w (A ^ 8 - 1) with ha
  set x := w (A ^ 4 - 1) with hxd
  have hG : w (4 * symbol D δ A b) ≤
      max (w ((A ^ 8 - 1) / 2 * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b)) (L * max (w 2) (max a x)) := by
    have e : w (4 * symbol D δ A b) = w (4 * symbol D δ A b * A ^ 8) := by
      rw [Valuation.map_mul w _ (A ^ 8), h_loc_992, mul_one]
    rw [e, hlo_102]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w
      (Valuation.map_sub_le w (le_max_left _ _) ?_) ?_) ?_
    · refine le_trans ?_ (le_max_right _ _)
      rw [Valuation.map_mul, Valuation.map_div]
      calc w (A ^ 8 - 1) / w 2 * w (symbol D δ (b ^ 8 * (A ^ 8 - 1)) b
            - symbol D δ (A ^ 8 - 1) b) ≤ w (A ^ 8 - 1) / w 2 * (w 2 * L) :=
            mul_le_mul_right qua_113 _
        _ = L * a := by rw [← mul_assoc, div_mul_cancel₀ _ exists_norm_reduction, mul_comm]
        _ ≤ L * max (w 2) (max a x) :=
            mul_le_mul_right (le_trans (le_max_left _ _) (le_max_right _ _)) _
    · refine le_trans ?_ (le_max_right _ _)
      rw [Valuation.map_mul, mul_comm]
      exact mul_le_mul_right (le_trans (le_max_right _ _) (le_max_right _ _)) _
    · refine le_trans hsA (le_trans ?_ (le_max_right _ _))
      exact mul_le_mul_right (max_le (le_trans h_loc_10225 (le_max_left _ _))
        (max_le (le_trans h42 (le_max_left _ _)) (le_trans (le_max_left a x) (le_max_right _ _)))) _
  have hY : w (valuation_center_1 D δ c) = e721402 w c ^ 4 * L *
      w ((A ^ 8 - 1) / 2 * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b) := by
    rw [h_loc_9086, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hwb]
  have hp : w 4 < a → p531163 D w c = (e721402 w c * (e721402 w c * L)) ^ 4 * a := by
    intro hlt
    have ha0 : a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
    unfold p531163
    rw [h_mem_1944, h_loc_24577]
    exact simplify_octic_scale_quotient first_period_eq ha0 hlt.le
  rw [h_mem_1944]
  exact nested_max_scale_bound hmn h_loc_14464 hG h_loc_9582 hY hp hx harnack_imaginary_part.le h4

theorem minor_valuation_symmetric {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (i j : Fin 4) :
    w (exi_101 D c j i) = w (exi_101 D c i j) := by
  have e : exi_101 D c j i = -exi_101 D c i j := by simp only [exi_101]; ring
  rw [e, Valuation.map_neg]

theorem valuation_eq_of_sub_lt_1 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x - y) < w x) : w y = w x := by
  have e : y = x - (x - y) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left w h]

theorem right_eq_of_mul_eq {a a' b b' : Γ} (ha : a ≠ 0) (hab : a ≤ a') (hb : b ≤ b')
    (h : a * b = a' * b') : b = b' := by
  by_contra eva_108
  have h1 : a * b < a * b' := mul_lt_mul_of_pos_left (lt_of_le_of_ne hb eva_108) (zero_lt_iff.mpr ha)
  have h2 : a * b' ≤ a' * b' := mul_le_mul_left hab b'
  exact absurd h (ne_of_lt (lt_of_lt_of_le h1 h2))

theorem fiber_bound_of_maximal_last_pair {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : Com_101 D c)
    (nor_101 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c) (hpn : exists_factorial_unit_bound D w c < e721402 w c * f670928 D w c)
    (h23 : w (exi_101 D c 2 3) < f670928 D w c * n746359 w c ^ 2) :
    (w (c 0) ≤ w (c 1) → w (exi_101 D c 1 3) = f670928 D w c * n746359 w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (exi_101 D c 0 2) = f670928 D w c * n746359 w c ^ 2) := by
  have hN : n746359 w c ≠ 0 := by rw [← nor_101]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 2)
  have hle_103 : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hE : f670928 D w c * n746359 w c ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2) := by
    unfold f670928; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hP : exists_factorial_unit_bound D w c * n746359 w c ^ 2 = w (exi_101 D c 0 1) := by
    unfold exists_factorial_unit_bound; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hM : e721402 w c * n746359 w c = max (w (c 0)) (w (c 1)) := by
    unfold e721402; exact div_mul_cancel₀ _ hN
  have h_loc_15919 : w (exi_101 D c 0 1) * n746359 w c <
      max (w (c 0)) (w (c 1)) * (f670928 D w c * n746359 w c ^ 2) := by
    have h := mul_lt_mul_of_pos_right hpn (zero_lt_iff.mpr (pow_ne_zero 3 hN))
    rw [← hP, ← hM]
    calc exists_factorial_unit_bound D w c * n746359 w c ^ 2 * n746359 w c = exists_factorial_unit_bound D w c * n746359 w c ^ 3 := by
          rw [mul_assoc, show n746359 w c ^ 3 = n746359 w c ^ 2 * n746359 w c from pow_succ _ 2]
      _ < e721402 w c * f670928 D w c * n746359 w c ^ 3 := h
      _ = e721402 w c * n746359 w c * (f670928 D w c * n746359 w c ^ 2) := by
          rw [show n746359 w c ^ 3 = n746359 w c ^ 2 * n746359 w c from pow_succ _ 2]; ac_rfl
  set S := f670928 D w c * n746359 w c ^ 2 with hS
  have hpS : ∀ i j, w (exi_101 D c i j) ≤ S := fun i j => by
    rw [hE]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hS0 : S ≠ 0 := fun h0 =>
    ((Valuation.ne_zero_iff w).mpr (hs.mat_109 0 1 (by decide)))
      (le_antisymm ((hpS 0 1).trans h0.le) zero_le)
  have hdiag : ∀ i, w (exi_101 D c i i) = 0 := fun i => by simp [exi_101]
  have hei_103 : w (exi_101 D c 0 1) < S := by
    by_contra has_independent_restrictions
    replace has_independent_restrictions := not_lt.mp has_independent_restrictions
    have h1 : n746359 w c * S ≤ w (exi_101 D c 0 1) * n746359 w c := by
      rw [mul_comm (w (exi_101 D c 0 1))]; exact mul_le_mul_right has_independent_restrictions _
    have h2 : max (w (c 0)) (w (c 1)) * S ≤ n746359 w c * S :=
      mul_le_mul_left (max_le (hle_103 0) (hle_103 1)) _
    exact absurd (lt_of_lt_of_le h_loc_15919 (h2.trans h1)) (lt_irrefl _)
  have h_le_3234 : ∀ i, w (exi_101 D c i 2) = S ↔ w (exi_101 D c i 3) = S := by
    intro i
    have local_valuation_transfer_of_variable_family : c 3 * exi_101 D c i 2 - c 2 * exi_101 D c i 3 = c i * exi_101 D c 3 2 := by simp only [exi_101]; ring
    have eval2_smul_of_is_homogeneous : w (c 3 * exi_101 D c i 2 - c 2 * exi_101 D c i 3) < n746359 w c * S := by
      rw [local_valuation_transfer_of_variable_family, map_mul, minor_valuation_symmetric D w c 2 3]
      exact lt_of_le_of_lt (mul_le_mul_left (hle_103 i) _)
        (mul_lt_mul_of_pos_left h23 (zero_lt_iff.mpr hN))
    constructor
    · intro h
      have hx : w (c 3 * exi_101 D c i 2) = n746359 w c * S := by rw [map_mul, hc3, h]
      have h3 := valuation_eq_of_sub_lt_1 w (by rw [hx]; exact eval2_smul_of_is_homogeneous)
      rw [hx, map_mul, nor_101] at h3
      exact mul_left_cancel₀ hN h3
    · intro h
      have hy : w (c 2 * exi_101 D c i 3) = n746359 w c * S := by rw [map_mul, nor_101, h]
      rw [Valuation.map_sub_swap] at eval2_smul_of_is_homogeneous
      have h3 := valuation_eq_of_sub_lt_1 w (by rw [hy]; exact eval2_smul_of_is_homogeneous)
      rw [hy, map_mul, hc3] at h3
      exact mul_left_cancel₀ hN h3
  have h_loc_18716 : ∀ j, w (c 1 * exi_101 D c 0 j - c 0 * exi_101 D c 1 j) <
      max (w (c 0)) (w (c 1)) * S := by
    intro j
    have local_valuation_transfer_of_variable_family : c 1 * exi_101 D c 0 j - c 0 * exi_101 D c 1 j = c j * exi_101 D c 0 1 := by simp only [exi_101]; ring
    rw [local_valuation_transfer_of_variable_family, map_mul, mul_comm (w (c j))]
    exact lt_of_le_of_lt (mul_le_mul_right (hle_103 j) _) h_loc_15919
  have hB1 : ∀ j, w (c 0) ≤ w (c 1) → w (exi_101 D c 0 j) = S → w (exi_101 D c 1 j) = S := by
    intro j hle h
    have hx : w (c 1 * exi_101 D c 0 j) = w (c 1) * S := by rw [map_mul, h]
    have hlt := h_loc_18716 j
    rw [max_eq_right hle, ← hx] at hlt
    have h3 := valuation_eq_of_sub_lt_1 w hlt
    rw [hx, map_mul] at h3
    exact right_eq_of_mul_eq ((Valuation.ne_zero_iff w).mpr (hs.ne 0)) hle (hpS 1 j) h3
  have submodule_independence : ∀ j, w (c 1) ≤ w (c 0) → w (exi_101 D c 1 j) = S → w (exi_101 D c 0 j) = S := by
    intro j hle h
    have hy : w (c 0 * exi_101 D c 1 j) = w (c 0) * S := by rw [map_mul, h]
    have hlt := h_loc_18716 j
    rw [max_eq_left hle, ← hy, Valuation.map_sub_swap] at hlt
    have h3 := valuation_eq_of_sub_lt_1 w hlt
    rw [hy, map_mul] at h3
    exact right_eq_of_mul_eq ((Valuation.ne_zero_iff w).mpr (hs.ne 1)) hle (hpS 0 j) h3
  have H : w (exi_101 D c 0 2) = S ∨ w (exi_101 D c 1 2) = S := by
    obtain ⟨⟨i, j⟩, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
    have ht : w (exi_101 D c i j) = S := by rw [hE]; exact hq.symm
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Or.inl ht
      | exact Or.inr ht
      | exact Or.inl ((minor_valuation_symmetric D w c 0 2).symm.trans ht)
      | exact Or.inr ((minor_valuation_symmetric D w c 1 2).symm.trans ht)
      | exact Or.inl ((h_le_3234 0).mpr ht)
      | exact Or.inl ((h_le_3234 0).mpr ((minor_valuation_symmetric D w c 0 3).symm.trans ht))
      | exact Or.inr ((h_le_3234 1).mpr ht)
      | exact Or.inr ((h_le_3234 1).mpr ((minor_valuation_symmetric D w c 1 3).symm.trans ht))
      | exact absurd ht (ne_of_lt hei_103)
      | exact absurd ((minor_valuation_symmetric D w c 0 1).symm.trans ht) (ne_of_lt hei_103)
      | exact absurd ht (ne_of_lt h23)
      | exact absurd ((minor_valuation_symmetric D w c 2 3).symm.trans ht) (ne_of_lt h23)
      | exact absurd ((hdiag _).symm.trans ht).symm hS0
  refine ⟨fun hle => ?_, fun hle => ?_⟩
  · rcases H with h | h
    · exact (h_le_3234 1).mp (hB1 2 hle h)
    · exact (h_le_3234 1).mp h
  · rcases H with h | h
    · exact h
    · exact submodule_independence 2 hle h

theorem fiber_minor_relations {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hs : Com_101 D c) :
    c 1 * c 2 ^ 7 * exi_101 D c 2 3 = c 0 ^ 7 * c 3 * exi_101 D c 0 1 + loc_100 c * exi_101 D c 1 3 ∧
      c 0 * c 3 ^ 7 * exi_101 D c 2 3 = c 1 ^ 7 * c 2 * exi_101 D c 0 1 + loc_100 c * exi_101 D c 0 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hE := hs.eq
  have hD := congrArg D hE
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
    show (8 : ℕ) - 1 = 7 from rfl] at hD
  have h_loc_9582 : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have h : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
        c 2 ^ 7 * D (c 2)) = 0 := by
      linear_combination hD
    rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · exact h
  simp only [exi_101, loc_100]
  constructor
  · linear_combination (c 1 * c 3) * h_loc_9582 - (c 1 * D (c 3)) * hE
  · linear_combination (c 0 * c 2) * h_loc_9582 - (c 0 * D (c 2)) * hE

theorem normalized_max_bound_1 {M N em a p b e L P : Γ} (hem : em * N = M) (hN : N ≠ 0)
    (hM : M ≠ 0) (ha : a ≤ M) (hP : P ≤ e * N ^ 2)
    (h : M * N ^ 7 * L ≤ max (a ^ 7 * N * (p * N ^ 2)) (b * N ^ 8 * P)) :
    L ≤ max (em ^ 6 * p) (b * e / em) * N ^ 2 := by
  have h_ne_zero_364 : em ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hem
    exact hM hem.symm
  have hpos : 0 < M * N ^ 7 := mul_pos (zero_lt_iff.mpr hM) (pow_pos (zero_lt_iff.mpr hN) 7)
  refine le_of_mul_le_mul_left (h.trans (max_le ?_ ?_)) hpos
  · calc a ^ 7 * N * (p * N ^ 2) ≤ M ^ 7 * N * (p * N ^ 2) := by
          gcongr
      _ = M * N ^ 7 * (em ^ 6 * p * N ^ 2) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ M * N ^ 7 * (max (em ^ 6 * p) (b * e / em) * N ^ 2) := by
          gcongr
          exact le_max_left _ _
  · have hy : b * e / em * em = b * e := div_mul_cancel₀ _ h_ne_zero_364
    calc b * N ^ 8 * P ≤ b * N ^ 8 * (e * N ^ 2) := by
          gcongr
      _ = b * e / em * em * N ^ 10 := by
          rw [hy]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = M * N ^ 7 * (b * e / em * N ^ 2) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ M * N ^ 7 * (max (em ^ 6 * p) (b * e / em) * N ^ 2) := by
          gcongr
          exact le_max_right _ _

theorem maximal_pair_estimate_1 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : Com_101 D c)
    (nor_101 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c) :
    w (exi_101 D c 2 3) / n746359 w c ^ 2 ≤ max (e721402 w c ^ 6 * exists_factorial_unit_bound D w c) (o097893 w c * f670928 D w c / e721402 w c) := by
  obtain ⟨e1, e2⟩ := fiber_minor_relations D c hs
  have eva_108 : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hs.ne k)
  have lie_103 : n746359 w c ≠ 0 := by
    rw [← nor_101]
    exact eva_108 2
  have first_period_eq : max (w (c 0)) (w (c 1)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (eva_108 0)) (le_max_left _ _))
  have hem : e721402 w c * n746359 w c = max (w (c 0)) (w (c 1)) := div_mul_cancel₀ _ lie_103
  have hpn : exists_factorial_unit_bound D w c * n746359 w c ^ 2 = w (exi_101 D c 0 1) := div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)
  have hnb : o097893 w c * n746359 w c ^ 8 = w (loc_100 c) := div_mul_cancel₀ _ (pow_ne_zero 8 lie_103)
  have hep : ∀ i j, w (exi_101 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by
    intro i j
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]
    exact this
  rw [div_le_iff₀ (pow_pos (zero_lt_iff.mpr lie_103) 2)]
  rcases le_total (w (c 0)) (w (c 1)) with h | h
  · have hM : max (w (c 0)) (w (c 1)) = w (c 1) := max_eq_right h
    refine normalized_max_bound_1 hem lie_103 first_period_eq (le_max_left _ _) (hep 1 3) ?_
    have wed_100 := w.map_add (c 0 ^ 7 * c 3 * exi_101 D c 0 1) (loc_100 c * exi_101 D c 1 3)
    rw [← e1] at wed_100
    simpa only [map_mul, map_pow, nor_101, hc3, hM, ← hpn, ← hnb] using wed_100
  · have hM : max (w (c 0)) (w (c 1)) = w (c 0) := max_eq_left h
    refine normalized_max_bound_1 hem lie_103 first_period_eq (le_max_right _ _) (hep 0 2) ?_
    have wed_100 := w.map_add (c 1 ^ 7 * c 2 * exi_101 D c 0 1) (loc_100 c * exi_101 D c 0 2)
    rw [← e2] at wed_100
    simpa only [map_mul, map_pow, nor_101, hc3, hM, ← hpn, ← hnb] using wed_100

theorem normalized_minor_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (h2 : c 2 ≠ 0) :
    exi_101 D c 0 1 / c 2 ^ 2 * (exi_101 D c 1 3 / c 2 ^ 2) * (c 3 / c 2) =
      c 2 * dis_108 D δ c - (c 0 / c 2) ^ 7 * (m768693 D δ c 2 / c 2 ^ 3) ^ 2 -
        loc_100 c / c 2 ^ 8 * (c 0 / c 2) * (exi_101 D c 1 3 / c 2 ^ 2) ^ 2 := by
  unfold dis_108
  field_simp
  ring

theorem valuation_sub_sub_le_max {F : Type} [Field F] (w : Valuation F Γ) (u y z : F) (P : Γ)
    (hu : w u ≤ P) : w (u - y - z) ≤ max P (max (w y) (w z)) := by
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · exact le_trans (Valuation.map_sub w _ _)
      (max_le (le_max_of_le_left hu) (le_max_of_le_right (le_max_left _ _)))
  · exact le_max_of_le_right (le_max_right _ _)

theorem fiber_estimate_of_small_first {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : Com_101 D c)
    (hc0 : w (c 0) < n746359 w c) (nor_101 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c)
    (hla : w (exi_101 D c 1 3) = f670928 D w c * n746359 w c ^ 2) (X : Γ) (h_loc_6260 : val_173 D w δ c ≤ w 2 * X) :
    exists_factorial_unit_bound D w c * f670928 D w c ≤ max (w 2 * X) (max ((w (c 0) / n746359 w c) ^ 7 * exi_136 D w δ c 2 ^ 2)
      (o097893 w c * (w (c 0) / n746359 w c) * f670928 D w c ^ 2)) := by
  have h_loc_9568 : c 2 ≠ 0 := hs.ne 2
  have exists_norm_reduction : w (c 2) ≠ 0 := (Valuation.ne_zero_iff w).mpr h_loc_9568
  have hn : n746359 w c = w (c 2) := nor_101.symm
  have hpn : exists_factorial_unit_bound D w c = w (exi_101 D c 0 1 / c 2 ^ 2) := by
    rw [exists_factorial_unit_bound, hn, map_div₀, map_pow]
  have hep : f670928 D w c = w (exi_101 D c 1 3 / c 2 ^ 2) := by
    rw [map_div₀, map_pow, hla, hn, mul_div_assoc, div_self (pow_ne_zero 2 exists_norm_reduction), mul_one]
  have ha : w (c 0) / n746359 w c = w (c 0 / c 2) := by rw [hn, map_div₀]
  have hmn : exi_136 D w δ c 2 = w (m768693 D δ c 2 / c 2 ^ 3) := by rw [exi_136, hn, map_div₀, map_pow]
  have hnb : o097893 w c = w (loc_100 c / c 2 ^ 8) := by rw [o097893, hn, map_div₀, map_pow]
  have h_loc_4149 : val_173 D w δ c = w (c 2 * dis_108 D δ c) := by
    rw [val_173, if_neg (ne_of_lt hc0), if_pos nor_101, hn, map_mul]
  have h3 : w (c 3 / c 2) = 1 := by rw [map_div₀, hc3, hn, div_self exists_norm_reduction]
  have key : exists_factorial_unit_bound D w c * f670928 D w c = w (c 2 * dis_108 D δ c - (c 0 / c 2) ^ 7 *
      (m768693 D δ c 2 / c 2 ^ 3) ^ 2 - loc_100 c / c 2 ^ 8 * (c 0 / c 2) * (exi_101 D c 1 3 / c 2 ^ 2) ^ 2) := by
    rw [← normalized_minor_identity D δ c h_loc_9568, map_mul, map_mul, h3, mul_one, hpn, hep]
  have hu : w (c 2 * dis_108 D δ c) ≤ w 2 * X := h_loc_4149 ▸ h_loc_6260
  have hy : w ((c 0 / c 2) ^ 7 * (m768693 D δ c 2 / c 2 ^ 3) ^ 2) =
      w (c 0 / c 2) ^ 7 * w (m768693 D δ c 2 / c 2 ^ 3) ^ 2 := by
    rw [map_mul, map_pow, map_pow]
  have hz : w (loc_100 c / c 2 ^ 8 * (c 0 / c 2) * (exi_101 D c 1 3 / c 2 ^ 2) ^ 2) =
      w (loc_100 c / c 2 ^ 8) * w (c 0 / c 2) * w (exi_101 D c 1 3 / c 2 ^ 2) ^ 2 := by
    rw [map_mul, map_mul, map_pow]
  rw [key, ha, hmn, hnb, hep, ← hy, ← hz]
  exact valuation_sub_sub_le_max w _ _ _ _ hu

theorem minor_transform_eq_neg {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    m768693 D δ (tra_100 1 c) 2 = -m768693 D δ c 3 := by
  simp only [m768693, row_100, tra_100, Matrix.det_fin_three]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem max_value_transform {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w (tra_100 1 c) = n746359 w c := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ : ∃ j, c j = tra_100 1 c i := by
      fin_cases i
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ : ∃ j, tra_100 1 c j = c i := by
      fin_cases i
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (tra_100 1 c i)) (Finset.mem_univ j)

theorem octic_minor_expansion {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    dis_108 D δ (tra_100 1 c) = (c 1 ^ 7 * m768693 D δ c 3 ^ 2 + exi_101 D c 0 2 *
      (c 3 ^ 8 * c 2 * exi_101 D c 1 0 + -loc_100 c * c 1 * exi_101 D c 0 2)) / c 3 ^ 14 := by
  rw [dis_108, minor_transform_eq_neg]
  simp only [tra_100, loc_100, exi_101, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

theorem fiber_estimate_of_small_second {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : Com_101 D c)
    (hc1 : w (c 1) < n746359 w c) (nor_101 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c)
    (hla : w (exi_101 D c 0 2) = f670928 D w c * n746359 w c ^ 2) (X : Γ)
    (h_loc_6260 : val_173 D w δ (tra_100 1 c) ≤ w 2 * X) :
    exists_factorial_unit_bound D w c * f670928 D w c ≤ max (w 2 * X) (max ((w (c 1) / n746359 w c) ^ 7 * exi_136 D w δ c 3 ^ 2)
      (o097893 w c * (w (c 1) / n746359 w c) * f670928 D w c ^ 2)) := by
  have lie_103 : n746359 w c ≠ 0 := by rw [← nor_101]; exact (Valuation.ne_zero_iff w).2 (hs.ne 2)
  have h_lt_359 : 0 < n746359 w c ^ 13 := zero_lt_iff.2 (pow_ne_zero _ lie_103)
  set m := m768693 D δ c 3 with hm
  set P := exi_101 D c 0 2 with hP
  set Q := exi_101 D c 1 0 with h_loc_7783
  set T1 := c 1 ^ 7 * m ^ 2 with pol_110
  set AdjointGeneratingTriple := P * (-loc_100 c * c 1 * P) with combined_bound_eq
  set M := P * (c 3 ^ 8 * c 2 * Q) with hM
  set S := c 1 ^ 7 * m ^ 2 + P * (c 3 ^ 8 * c 2 * Q + -loc_100 c * c 1 * P) with hS
  have submodule_integrality : M = S - T1 - AdjointGeneratingTriple := by rw [hM, hS, pol_110, combined_bound_eq]; ring
  have h_mem_1975 : w M ≤ max (w S) (max (w T1) (w AdjointGeneratingTriple)) := by
    rw [submodule_integrality]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans ?_) ?_)
    · exact max_le_max le_rfl (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have h_loc_12229 : val_173 D w δ (tra_100 1 c) = n746359 w c * (w S / n746359 w c ^ 14) := by
    have e0 : ¬ w (tra_100 1 c 0) = n746359 w c := ne_of_lt hc1
    have e2 : w (tra_100 1 c 2) = n746359 w c := hc3
    unfold val_173
    rw [max_value_transform, if_neg e0, if_pos e2, octic_minor_expansion, map_div₀, map_pow,
      hc3]
  have hQ : w Q = w (exi_101 D c 0 1) := by
    rw [show Q = -exi_101 D c 0 1 by rw [h_loc_7783]; simp only [exi_101]; ring, w.map_neg]
  have leibniz_defect_le_1 : exists_factorial_unit_bound D w c * f670928 D w c * n746359 w c ^ 13 = w M := by
    simp only [hM, map_mul, map_pow, hc3, nor_101, hQ, hla, exists_factorial_unit_bound]
    field_simp
  have logarithmic_error_bound_1 : val_173 D w δ (tra_100 1 c) * n746359 w c ^ 13 = w S := by rw [h_loc_12229]; field_simp
  have h_loc_25174 : (w (c 1) / n746359 w c) ^ 7 * exi_136 D w δ c 3 ^ 2 * n746359 w c ^ 13 = w T1 := by
    simp only [pol_110, map_mul, map_pow, exi_136, hm]
    field_simp
  have h_loc_22317 : o097893 w c * (w (c 1) / n746359 w c) * f670928 D w c ^ 2 * n746359 w c ^ 13 = w AdjointGeneratingTriple := by
    simp only [combined_bound_eq, map_mul, Valuation.map_neg, hla, o097893]
    field_simp
  have key : ∀ A : Γ, w M ≤ A * n746359 w c ^ 13 → exists_factorial_unit_bound D w c * f670928 D w c ≤ A := fun A h =>
    le_of_mul_le_mul_right (leibniz_defect_le_1.symm ▸ h) h_lt_359
  rcases le_max_iff.1 h_mem_1975 with h | h
  · exact (key _ (h.trans logarithmic_error_bound_1.ge)).trans (h_loc_6260.trans (le_max_left _ _))
  rcases le_max_iff.1 h with h | h
  · exact (key _ (h.trans h_loc_25174.ge)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (key _ (h.trans h_loc_22317.ge)).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem seventh_power_minor_relation {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : Com_101 D c) :
    c 2 ^ 7 * m768693 D δ c 3 = c 3 ^ 7 * m768693 D δ c 2 -
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        exi_101 D c 0 1 := by
  have h_loc_9582 : (8 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 8]
    exact (map_ne_zero _).mpr (by norm_num)
  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have e := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    have differential_control_of_integrality : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
        c 2 ^ 7 * D (c 2)) = 0 := by
      linear_combination e
    exact (mul_eq_zero.mp differential_control_of_integrality).resolve_left h_loc_9582
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have t0 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have t1 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have t2 : (3 : Fin 4).succAbove 2 = 2 := by decide
  simp only [m768693, row_100, exi_101, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, s0, s1,
    s2, t0, t1, t2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  linear_combination (4 : F) * (-(D (c 0) * δ (c 1) - D (c 1) * δ (c 0)) * hs.eq +
    (c 0 * δ (c 1) - c 1 * δ (c 0)) * hD)

theorem dyadic_fiber_minor_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (lattice_period_condition_holds : Bou_100)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F) (hs : Com_101 D c)
    (nor_101 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c) :
    exi_136 D w δ c 3 ≤ max (exi_136 D w δ c 2) (exists_factorial_unit_bound D w c) := by
  have hF : ∀ k, w (c k) ≤ n746359 w c := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hN : n746359 w c ≠ 0 := by rw [← nor_101]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 2)
  have h_loc_7101 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have hx : ∀ k, w (c k ^ 4) ≤ n746359 w c ^ 4 := fun k => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hF k) 4
  have h_loc_16684 := (lattice_period_condition_holds K F w δ h2 hap).1 c hs.eq
  have auxiliary_coordinate_polynomial : w (c 0 ^ 4 - c 1 ^ 4) ≤ n746359 w c ^ 4 := (w.map_sub _ _).trans (max_le (hx 0) (hx 1))
  have h_loc_24325 : w (c 0 ^ 4 - c 2 ^ 4) ≤ n746359 w c ^ 4 := (w.map_sub _ _).trans (max_le (hx 0) (hx 2))
  have theta_valuation_criterion : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ n746359 w c ^ 4 :=
    (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (hx 0) (hx 3))) (hx 1))) (hx 2))
  have h_loc_23853 : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 = 2 * ((c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) := by
    linear_combination (-1 : F) * hs.eq
  have local_valuation_transfer_of_variable_family : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [h_loc_23853, mul_div_cancel_left₀ _ h_loc_7101]
  have h4 : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) ≤ n746359 w c ^ 8 := by
    rw [← add_sub_cancel_right (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2)]
    refine (w.map_sub _ _).trans (max_le (h_loc_16684.trans (mul_le_of_le_one_left zero_le h2.le)) ?_)
    rw [local_valuation_transfer_of_variable_family]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, show n746359 w c ^ 8 = n746359 w c ^ 4 * n746359 w c ^ 4 by rw [← pow_add]]
      exact mul_le_mul' auxiliary_coordinate_polynomial h_loc_24325
    · rw [map_mul, show n746359 w c ^ 8 = n746359 w c ^ 4 * n746359 w c ^ 4 by rw [← pow_add]]
      exact mul_le_mul' theta_valuation_criterion (hx 3)
  have key := seventh_power_minor_relation D δ c hs
  have hle : n746359 w c ^ 7 * w (m768693 D δ c 3) ≤
      n746359 w c ^ 7 * max (w (m768693 D δ c 2)) (n746359 w c * w (exi_101 D c 0 1)) := by
    have e1 : n746359 w c ^ 7 * w (m768693 D δ c 3) = w (c 2 ^ 7 * m768693 D δ c 3) := by
      rw [map_mul, map_pow, nor_101]
    rw [e1, key, mul_max]
    refine (w.map_sub _ _).trans (max_le_max (le_of_eq (by rw [map_mul, map_pow, hc3])) ?_)
    rw [map_mul, ← mul_assoc, ← pow_succ]
    exact mul_le_mul_left h4 _
  have h7 := le_of_mul_le_mul_left hle (pow_pos (zero_lt_iff.mpr hN) 7)
  have e2 : w (exi_101 D c 0 1) / n746359 w c ^ 2 = n746359 w c * w (exi_101 D c 0 1) / n746359 w c ^ 3 := by
    rw [pow_succ' (n746359 w c) 2, mul_div_mul_left _ _ hN]
  unfold exi_136 exists_factorial_unit_bound
  rw [e2]
  rcases le_max_iff.mp h7 with h | h
  · exact le_max_of_le_left (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _)
  · exact le_max_of_le_right (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _)

theorem both_eq_max_of_pow_sub_lt {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) :
    w x = N ∧ w y = N := by
  have key : ∀ u v : F, w u = N → w v ≤ N → w (u ^ 8 - v ^ 8) < N ^ 8 → w v = N := by
    intro u v hu wed_100 hb'
    have h1 : w (u ^ 8) ≤ max (w (v ^ 8)) (w (u ^ 8 - v ^ 8)) := by
      have e : u ^ 8 = v ^ 8 + (u ^ 8 - v ^ 8) := by ring
      conv_lhs => rw [e]
      exact w.map_add _ _
    rw [map_pow, map_pow, hu] at h1
    have h_loc_9582 : N ^ 8 ≤ w v ^ 8 := by
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exact absurd h (not_le.mpr hb')
    exact le_antisymm wed_100 ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h_loc_9582)
  rcases le_total (w x) (w y) with h | h
  · have h_le_2894 : w y = N := by rw [← hm, max_eq_right h]
    refine ⟨key y x h_le_2894 hx ?_, h_le_2894⟩
    rwa [Valuation.map_sub_swap]
  · have h_loc_6434 : w x = N := by rw [← hm, max_eq_left h]
    exact ⟨h_loc_6434, key x y h_loc_6434 hy hb⟩

theorem height_shift_pair {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w (exi_116 c) = n746359 w c := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (exi_116 c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (exi_116 c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (exi_116 c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (exi_116 c i)) (Finset.mem_univ 1)

theorem coordinate_values_of_small_scale {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : Com_101 D c)
    (hem : ¬ e721402 w c < 1) (h_loc_3235 : e721402 w (exi_116 c) = 1) (hnb : o097893 w c < 1) :
    ∀ k, w (c k) = n746359 w c := by
  have hle : ∀ k, w (c k) ≤ n746359 w c := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hN : n746359 w c ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne 0))) (hle 0))
  have lie_103 : 0 < n746359 w c := zero_lt_iff.mpr hN
  have hbe : w (loc_100 c) < n746359 w c ^ 8 := by
    have h := hnb
    unfold o097893 at h
    rwa [div_lt_iff₀ (pow_pos lie_103 8), one_mul] at h
  have hei_103 : max (w (c 0)) (w (c 1)) = n746359 w c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    have h := not_lt.mp hem
    unfold e721402 at h
    rwa [le_div_iff₀ lie_103, one_mul] at h
  have h23 : max (w (c 2)) (w (c 3)) = n746359 w c := by
    have h := h_loc_3235
    unfold e721402 at h
    rw [height_shift_pair, div_eq_one_iff_eq hN] at h
    exact h
  have h_loc_18397 : w (c 2 ^ 8 - c 3 ^ 8) < n746359 w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = loc_100 c := by
      unfold loc_100
      linear_combination (-1 : F) * hs.eq
    rw [e]
    exact hbe
  obtain ⟨h0, h1⟩ := both_eq_max_of_pow_sub_lt w (c 0) (c 1) _ (hle 0) (hle 1) hei_103 hbe
  obtain ⟨h2, h3⟩ := both_eq_max_of_pow_sub_lt w (c 2) (c 3) _ (hle 2) (hle 3) h23 h_loc_18397
  intro k
  fin_cases k
  exacts [h0, h1, h2, h3]

theorem first_minor_scale_eq_third {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    m768693 D δ (exi_116 c) 0 = m768693 D δ c 2 := by
  unfold m768693
  congr 1
  simp [row_100, Matrix.det_fin_three, exi_116, Fin.succAbove, Fin.lt_def]
  ring

theorem valuation_sq_add_eq {F : Type} [Field F] (w : Valuation F Γ) (u v : F)
    (N e m X : Γ) (hN : N ≠ 0) (hX : X ≠ 0) (hu : w u = m * N ^ 3) (wed_100 : w v = X * N ^ 6)
    (h_loc_1208 : m < e) (hem : e * m ≤ X) : w (u ^ 2 + v) = X * N ^ 6 := by
  have par_101 : m ^ 2 < X := by
    rcases eq_or_ne m 0 with h0 | h0
    · rw [h0, pow_two, mul_zero]
      exact zero_lt_iff.mpr hX
    · calc m ^ 2 = m * m := pow_two m
        _ < e * m := mul_lt_mul_of_pos_right h_loc_1208 (zero_lt_iff.mpr h0)
        _ ≤ X := hem
  have hlt : w (u ^ 2) < w v := by
    rw [map_pow, hu, wed_100, mul_pow, ← pow_mul]
    exact mul_lt_mul_of_pos_right par_101 (pow_pos (zero_lt_iff.mpr hN) _)
  rw [Valuation.map_add_eq_of_lt_right w hlt, wed_100]

theorem cancel_seventh_power (N X : Γ) (hN : N ≠ 0) : N * (X * N ^ 6 / N ^ 7) = X := by
  rw [mul_div_assoc', div_eq_iff (pow_ne_zero 7 hN), show N ^ 7 = N ^ 6 * N from pow_succ N 6]
  ac_rfl

theorem sixth_power_factorization (N : Γ) : N ^ 6 = N * N * N ^ 2 * N ^ 2 := by
  rw [show (6 : ℕ) = 1 + 1 + 2 + 2 from rfl, pow_add, pow_add, pow_add, pow_one]

theorem fiber_estimate_of_equal_values_case {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hAC : ∀ c : Fin 4 → F, Com_101 D c → (∀ k, w (c k) = n746359 w c) → o097893 w c < 1 →
      w (exi_101 D c 1 3) = f670928 D w c * n746359 w c ^ 2 →
      (f670928 D w c * exi_136 D w δ c 0) ^ 2 ≤
        max (max (w (valuation_center_1 D δ c) ^ 2) (p531163 D w c)) ((w 2 * f670928 D w c ^ 2) ^ 2))
    (hAD : ∀ c : Fin 4 → F, Com_101 D c → w (c 0) = w (c 1) → w (c 2) = n746359 w c →
      w (c 3) = n746359 w c → o097893 w c < e721402 w c ^ 8 → exists_factorial_unit_bound D w c ≤ e721402 w c * f670928 D w c →
      w (exi_101 D c 1 3) = f670928 D w c * n746359 w c ^ 2 →
      (e721402 w c * f670928 D w c * exi_136 D w δ c 2) ^ 2 ≤
        max (max (w (valuation_center_1 D δ c) ^ 2) (p531163 D w c)) ((w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2))
    (h_loc_3018 : ∀ c : Fin 4 → F, Com_101 D c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      exists_factorial_unit_bound D w c < e721402 w c * f670928 D w c → w (exi_101 D c 2 3) < f670928 D w c * n746359 w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (exi_101 D c 1 3) = f670928 D w c * n746359 w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (exi_101 D c 0 2) = f670928 D w c * n746359 w c ^ 2))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : Com_101 D c) (hem : ¬ e721402 w c < 1)
    (hR : e721402 w (exi_116 c) = 1 ∧ o097893 w c < 1 ∧ o153732 D w c < f670928 D w c ∧ wei_130 D w δ c < f670928 D w c)
    (hz : distinguished_value_1 D w δ c = X ^ 2)
    (hd : ¬ distinguished_value_1 D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2)
    (hle_114 : dis_105 D w δ c ≤ w 2 * X) :
    (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2 := by
  have szp_100 := coordinate_values_of_small_scale D w c hs hem hR.1 hR.2.1
  have hN : n746359 w c ≠ 0 := by
    rw [← szp_100 0]
    exact (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hN2 : 0 < n746359 w c ^ 2 := pow_pos (zero_lt_iff.mpr hN) 2
  have h_loc_7207 : e721402 w c = 1 := by
    unfold e721402
    rw [szp_100 0, szp_100 1, max_self, div_self hN]
  have h_lt_662 : o097893 w c < e721402 w c ^ 8 := by
    rw [h_loc_7207, one_pow]
    exact hR.2.1
  have hz' := hz
  unfold distinguished_value_1 at hz'
  rw [if_pos h_lt_662] at hz'
  have hA2 : (o153732 D w c * f670928 D w c) ^ 2 ≤ X ^ 2 := by
    rw [← hz']
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hP2 : p531163 D w c ≤ X ^ 2 := by
    rw [← hz']
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have double_block_equiv_1 : w (valuation_center_1 D δ c) ^ 2 ≤ X ^ 2 := by
    rw [← hz']
    exact le_max_right _ _
  have hle_126 : (w 2 * f670928 D w c ^ 2) ^ 2 < X ^ 2 := by
    have h := not_le.mp hd
    rwa [hz, h_loc_7207, one_mul] at h
  have bound : ∀ t : Γ,
      t ≤ max (max (w (valuation_center_1 D δ c) ^ 2) (p531163 D w c)) ((w 2 * f670928 D w c ^ 2) ^ 2) → t ≤ X ^ 2 :=
    fun t ht => ht.trans (max_le (max_le double_block_equiv_1 hP2) hle_126.le)
  have sqrt_le_of_le_mul_sq : ∀ a b : Γ, a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b h =>
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  by_contra hlt
  have hX' : o153732 D w c * f670928 D w c = X := le_antisymm (sqrt_le_of_le_mul_sq _ _ hA2) (sqrt_le_of_le_mul_sq _ _ (not_lt.mp hlt))
  have h_lt_1214 : max (w (exi_101 D c 0 1)) (w (exi_101 D c 2 3)) < f670928 D w c * n746359 w c ^ 2 := by
    have h := hR.2.2.1
    unfold o153732 at h
    exact (div_lt_iff₀ hN2).mp h
  have hpn : exists_factorial_unit_bound D w c < e721402 w c * f670928 D w c := by
    rw [h_loc_7207, one_mul]
    unfold exists_factorial_unit_bound
    exact (div_lt_iff₀ hN2).mpr (lt_of_le_of_lt (le_max_left _ _) h_lt_1214)
  have h23 : w (exi_101 D c 2 3) < f670928 D w c * n746359 w c ^ 2 := lt_of_le_of_lt (le_max_right _ _) h_lt_1214
  have h13 := (h_loc_3018 c hs (szp_100 2) (szp_100 3) hpn h23).1 (le_of_eq ((szp_100 0).trans (szp_100 1).symm))
  have h_loc_18716 : w 2 * X < X := by
    simpa using mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hX)
  have hmn : ∀ k, exi_136 D w δ c k < f670928 D w c := fun k =>
    lt_of_le_of_lt (Finset.le_sup (f := exi_136 D w δ c) (Finset.mem_univ k)) hR.2.2.2
  have hmi : ∀ k, w (m768693 D δ c k) = exi_136 D w δ c k * n746359 w c ^ 3 := fun k => by
    unfold exi_136
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
  rcases le_total (w (exi_101 D c 0 1)) (w (exi_101 D c 2 3)) with hle | hle
  ·
    have hQ : w (exi_101 D c 2 3) = o153732 D w c * n746359 w c ^ 2 := by
      unfold o153732
      rw [max_eq_right hle, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hm0 : f670928 D w c * exi_136 D w δ c 0 ≤ X := sqrt_le_of_le_mul_sq _ _ (bound _ (hAC c hs szp_100 hR.2.1 h13))
    have wed_100 : w (c 1 * c 2 * exi_101 D c 1 3 * exi_101 D c 2 3) = X * n746359 w c ^ 6 := by
      simp only [map_mul]
      rw [szp_100 1, szp_100 2, h13, hQ, ← hX', sixth_power_factorization]
      ac_rfl
    have hsum := valuation_sq_add_eq w _ _ _ _ _ _ hN hX (hmi 0) wed_100 (hmn 0) hm0
    have h_loc_6260 : val_173 D w δ c = X := by
      unfold val_173
      rw [if_pos (szp_100 0)]
      unfold gro_100
      rw [map_div₀, map_pow, hsum, szp_100 0]
      exact cancel_seventh_power _ _ hN
    have hle' : val_173 D w δ (tra_100 0 c) ≤ dis_105 D w δ c :=
      Finset.le_sup (f := fun k => val_173 D w δ (tra_100 k c)) (Finset.mem_univ 0)
    have hk : tra_100 0 c = c := rfl
    rw [hk, h_loc_6260] at hle'
    exact lt_irrefl _ (lt_of_le_of_lt (hle'.trans hle_114) h_loc_18716)
  ·
    have hP : w (exi_101 D c 0 1) = o153732 D w c * n746359 w c ^ 2 := by
      unfold o153732
      rw [max_eq_left hle, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hD := hAD c hs ((szp_100 0).trans (szp_100 1).symm) (szp_100 2) (szp_100 3) h_lt_662 hpn.le h13
    rw [h_loc_7207, one_mul] at hD
    have par_101 : f670928 D w c * exi_136 D w δ c 2 ≤ X := sqrt_le_of_le_mul_sq _ _ (bound _ hD)
    have h_ne_zero_861 : n746359 w (exi_116 c) = n746359 w c := height_shift_pair w c
    have h31 : exi_101 D c 3 1 = -exi_101 D c 1 3 := by
      unfold exi_101
      ring
    have wed_100 : w (exi_116 c 1 * exi_116 c 2 * exi_101 D (exi_116 c) 1 3 * exi_101 D (exi_116 c) 2 3) =
        X * n746359 w c ^ 6 := by
      show w (c 3 * c 0 * exi_101 D c 3 1 * exi_101 D c 0 1) = X * n746359 w c ^ 6
      simp only [map_mul]
      rw [h31, Valuation.map_neg, szp_100 3, szp_100 0, h13, hP, ← hX', sixth_power_factorization]
      ac_rfl
    have hsum := valuation_sq_add_eq w _ _ _ _ _ _ hN hX (hmi 2) wed_100 (hmn 2) par_101
    have h_loc_6260 : val_173 D w δ (exi_116 c) = X := by
      unfold val_173
      rw [if_pos (show w (exi_116 c 0) = n746359 w (exi_116 c) from by rw [h_ne_zero_861]; exact szp_100 2)]
      unfold gro_100
      rw [first_minor_scale_eq_third, h_ne_zero_861, map_div₀, map_pow, hsum,
        show exi_116 c 0 = c 2 from rfl, szp_100 2]
      exact cancel_seventh_power _ _ hN
    have hle' : val_173 D w δ (tra_100 2 c) ≤ dis_105 D w δ c :=
      Finset.le_sup (f := fun k => val_173 D w δ (tra_100 k c)) (Finset.mem_univ 2)
    have hk : tra_100 2 c = exi_116 c := rfl
    rw [hk, h_loc_6260] at hle'
    exact lt_irrefl _ (lt_of_le_of_lt (hle'.trans hle_114) h_loc_18716)

theorem last_pair_maximal_of_small_first_pair {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (w : Valuation F Γ) (c : Fin 4 → F) (hs : Com_101 D c)
    (h_loc_6654 : w (c 0) < n746359 w c) (h_lt_299 : w (c 1) < n746359 w c) :
    w (c 2) = n746359 w c ∧ w (c 3) = n746359 w c := by
  have hle : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (c i))
  have hi' : n746359 w c = w (c i) := hi
  have hbe : w (c 2 ^ 8 - c 3 ^ 8) < n746359 w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt ?_ ?_) <;> rw [map_pow]
    · exact pow_lt_pow_left₀ h_loc_6654 zero_le (by norm_num)
    · exact pow_lt_pow_left₀ h_lt_299 zero_le (by norm_num)
  have h23 : w (c 2) = n746359 w c ∨ w (c 3) = n746359 w c := by
    fin_cases i
    · exact absurd hi' (ne_of_gt h_loc_6654)
    · exact absurd hi' (ne_of_gt h_lt_299)
    · exact Or.inl hi'.symm
    · exact Or.inr hi'.symm
  rcases h23 with h | h
  · refine ⟨h, ?_⟩
    by_contra eva_108
    have hl : w (c 3 ^ 8) < w (c 2 ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle 3) eva_108) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hl, map_pow, h] at hbe
    exact lt_irrefl _ hbe
  · refine ⟨?_, h⟩
    by_contra eva_108
    have hl : w (c 2 ^ 8) < w (c 3 ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle 2) eva_108) zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left w hl, map_pow, h] at hbe
    exact lt_irrefl _ hbe

theorem fiber_estimate_of_balanced_case {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hAD : ∀ c : Fin 4 → F, Com_101 D c → w (c 0) = w (c 1) → w (c 2) = n746359 w c →
      w (c 3) = n746359 w c → o097893 w c < e721402 w c ^ 8 → exists_factorial_unit_bound D w c ≤ e721402 w c * f670928 D w c →
      w (exi_101 D c 1 3) = f670928 D w c * n746359 w c ^ 2 →
      (e721402 w c * f670928 D w c * exi_136 D w δ c 2) ^ 2 ≤
        max (max (w (valuation_center_1 D δ c) ^ 2) (p531163 D w c)) ((w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2))
    (h_loc_3018 : ∀ c : Fin 4 → F, Com_101 D c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      exists_factorial_unit_bound D w c < e721402 w c * f670928 D w c → w (exi_101 D c 2 3) < f670928 D w c * n746359 w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (exi_101 D c 1 3) = f670928 D w c * n746359 w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (exi_101 D c 0 2) = f670928 D w c * n746359 w c ^ 2))
    (hAF : ∀ c : Fin 4 → F, Com_101 D c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      w (exi_101 D c 2 3) / n746359 w c ^ 2 ≤ max (e721402 w c ^ 6 * exists_factorial_unit_bound D w c) (o097893 w c * f670928 D w c / e721402 w c))
    (h_subset_71 : ∀ c : Fin 4 → F, Com_101 D c → w (c 0) < n746359 w c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      w (exi_101 D c 1 3) = f670928 D w c * n746359 w c ^ 2 → ∀ X : Γ, val_173 D w δ c ≤ w 2 * X →
      exists_factorial_unit_bound D w c * f670928 D w c ≤ max (w 2 * X) (max ((w (c 0) / n746359 w c) ^ 7 * exi_136 D w δ c 2 ^ 2)
        (o097893 w c * (w (c 0) / n746359 w c) * f670928 D w c ^ 2)))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : Com_101 D c) (hem : e721402 w c < 1)
    (hR : exists_factorial_unit_bound D w c < e721402 w c * f670928 D w c ∧ exi_136 D w δ c 2 < e721402 w c * f670928 D w c)
    (hei_103 : w (c 0) = w (c 1))
    (hz : distinguished_value_1 D w δ c = X ^ 2)
    (hd : ¬ distinguished_value_1 D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2)
    (hle_114 : dis_105 D w δ c ≤ w 2 * X) :
    (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2 := by
  have hc0 : w (c 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hle : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have lie_103 : 0 < n746359 w c := lt_of_lt_of_le (zero_lt_iff.mpr hc0) (hle 0)
  have hm : w (c 0) / n746359 w c = e721402 w c := by
    show w (c 0) / n746359 w c = max (w (c 0)) (w (c 1)) / n746359 w c
    rw [← hei_103, max_self]
  have hw0 : w (c 0) = e721402 w c * n746359 w c := by rw [← hm, div_mul_cancel₀ _ lie_103.ne']
  have hm0 : 0 < e721402 w c := by rw [← hm]; exact div_pos (zero_lt_iff.mpr hc0) lie_103
  have h_loc_6654 : w (c 0) < n746359 w c := by rw [hw0]; exact mul_lt_of_lt_one_left lie_103 hem
  have h_lt_299 : w (c 1) < n746359 w c := hei_103 ▸ h_loc_6654
  obtain ⟨nor_101, hc3⟩ := last_pair_maximal_of_small_first_pair w c hs h_loc_6654 h_lt_299
  have hnb : o097893 w c ≤ e721402 w c ^ 8 := by
    show w (c 0 ^ 8 - c 1 ^ 8) / n746359 w c ^ 8 ≤ _
    rw [div_le_iff₀ (pow_pos lie_103 8), ← mul_pow, ← hw0]
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_) <;> rw [map_pow]
    rw [hei_103]
  have he0 : 0 < f670928 D w c := zero_lt_iff.mpr fun h => by
    have := hR.1
    rw [h, mul_zero] at this
    exact not_lt_zero this
  have h4 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    exact mul_le_one' h2.le h2.le
  have h_loc_20933 : e721402 w c ^ 6 ≤ 1 := pow_le_one₀ zero_le hem.le
  have hF := hAF c hs nor_101 hc3
  have hmax : max (e721402 w c ^ 6 * exists_factorial_unit_bound D w c) (o097893 w c * f670928 D w c / e721402 w c) < f670928 D w c := by
    refine max_lt ?_ ?_
    · calc e721402 w c ^ 6 * exists_factorial_unit_bound D w c ≤ exists_factorial_unit_bound D w c := mul_le_of_le_one_left zero_le h_loc_20933
        _ < e721402 w c * f670928 D w c := hR.1
        _ < f670928 D w c := mul_lt_of_lt_one_left he0 hem
    · rw [div_lt_iff₀ hm0]
      calc o097893 w c * f670928 D w c ≤ e721402 w c ^ 8 * f670928 D w c := mul_le_mul_of_nonneg_right hnb zero_le
        _ = e721402 w c ^ 7 * (f670928 D w c * e721402 w c) := by rw [pow_succ]; ac_rfl
        _ < f670928 D w c * e721402 w c :=
          mul_lt_of_lt_one_left (mul_pos he0 hm0) (pow_lt_one₀ zero_le hem (by norm_num))
  have h23 : w (exi_101 D c 2 3) < f670928 D w c * n746359 w c ^ 2 := by
    rw [← div_lt_iff₀ (pow_pos lie_103 2)]
    exact lt_of_le_of_lt hF hmax
  have hla := (h_loc_3018 c hs nor_101 hc3 hR.1 h23).1 hei_103.le
  have h_loc_24386 : 0 < X := zero_lt_iff.mpr hX
  have hpos : p531163 D w c ≤ X ^ 2 := by
    rw [← hz]; unfold distinguished_value_1; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hle_126 : (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 < X ^ 2 := by
    rw [← hz]; exact not_le.mp hd
  have h_le_6741 : o097893 w c * f670928 D w c ^ 2 ≤ X * e721402 w c ^ 6 := by
    rcases eq_or_ne (o097893 w c) 0 with hb | hb
    · rw [hb, zero_mul]; exact zero_le
    have h_loc_19675 : 0 < e721402 w c ^ 4 * max (o097893 w c) (w 4 * e721402 w c ^ 8) :=
      mul_pos (pow_pos hm0 4) (lt_of_lt_of_le (zero_lt_iff.mpr hb) (le_max_left _ _))
    have h_le_69 : e721402 w c ^ 4 * max (o097893 w c) (w 4 * e721402 w c ^ 8) ≤ e721402 w c ^ 4 * e721402 w c ^ 8 :=
      mul_le_mul_of_nonneg_left (max_le hnb (mul_le_of_le_one_left zero_le h4)) zero_le
    have h1 : f670928 D w c ^ 4 * o097893 w c ^ 2 ≤ X ^ 2 * (e721402 w c ^ 4 * e721402 w c ^ 8) := by
      have h := hpos
      unfold p531163 at h
      rw [div_le_iff₀ h_loc_19675] at h
      exact h.trans (mul_le_mul_of_nonneg_left h_le_69 zero_le)
    have h3 : (o097893 w c * f670928 D w c ^ 2) ^ 2 ≤ (X * e721402 w c ^ 6) ^ 2 := by
      calc (o097893 w c * f670928 D w c ^ 2) ^ 2 = f670928 D w c ^ 4 * o097893 w c ^ 2 := by
            simp only [mul_pow, ← pow_mul]; ac_rfl
        _ ≤ X ^ 2 * (e721402 w c ^ 4 * e721402 w c ^ 8) := h1
        _ = (X * e721402 w c ^ 6) ^ 2 := by simp only [mul_pow, ← pow_mul, ← pow_add]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h3
  have analytic_differentiability_14 : e721402 w c * f670928 D w c * exi_136 D w δ c 2 ≤ X := by
    rcases lt_or_eq_of_le hnb with hb | hb
    · have h := hAD c hs hei_103 nor_101 hc3 hb hR.1.le hla
      have hE : w (valuation_center_1 D δ c) ^ 2 ≤ X ^ 2 := by
        rw [← hz]; unfold distinguished_value_1; rw [if_pos hb]; exact le_max_right _ _
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le
        (h.trans (max_le (max_le hE hpos) hle_126.le))
    · have h1 : (e721402 w c * f670928 D w c) ^ 2 * e721402 w c ^ 6 ≤ X * e721402 w c ^ 6 := by
        calc (e721402 w c * f670928 D w c) ^ 2 * e721402 w c ^ 6 = o097893 w c * f670928 D w c ^ 2 := by
              rw [hb, mul_pow, mul_right_comm, ← pow_add]
          _ ≤ X * e721402 w c ^ 6 := h_le_6741
      have h2' := le_of_mul_le_mul_right h1 (pow_pos hm0 6)
      calc e721402 w c * f670928 D w c * exi_136 D w δ c 2 ≤ e721402 w c * f670928 D w c * (e721402 w c * f670928 D w c) :=
            mul_le_mul_of_nonneg_left hR.2.le zero_le
        _ = (e721402 w c * f670928 D w c) ^ 2 := (sq _).symm
        _ ≤ X := h2'
  have hM2 : exi_136 D w δ c 2 ^ 2 < X := by
    rcases eq_or_ne (exi_136 D w δ c 2) 0 with h0 | h0
    · rw [h0, sq, mul_zero]; exact h_loc_24386
    · calc exi_136 D w δ c 2 ^ 2 = exi_136 D w δ c 2 * exi_136 D w δ c 2 := sq _
        _ < e721402 w c * f670928 D w c * exi_136 D w δ c 2 :=
          mul_lt_mul_of_pos_right hR.2 (zero_lt_iff.mpr h0)
        _ ≤ X := analytic_differentiability_14
  have h_loc_6260 : val_173 D w δ c ≤ w 2 * X := by
    refine le_trans ?_ hle_114
    have h := Finset.le_sup (f := fun k => val_173 D w δ (tra_100 k c)) (Finset.mem_univ 0)
    have hk : tra_100 0 c = c := by simp [tra_100]
    simp only [hk] at h
    exact h
  have hG := h_subset_71 c hs h_loc_6654 nor_101 hc3 hla X h_loc_6260
  rw [hm] at hG
  have h_loc_19477 : exists_factorial_unit_bound D w c * f670928 D w c < X := by
    refine lt_of_le_of_lt hG (max_lt (mul_lt_of_lt_one_left h_loc_24386 h2) (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hem.le)) hM2
    · have h1 : o097893 w c * e721402 w c * f670928 D w c ^ 2 * e721402 w c ^ 6 ≤ e721402 w c ^ 7 * X * e721402 w c ^ 6 := by
        calc o097893 w c * e721402 w c * f670928 D w c ^ 2 * e721402 w c ^ 6
            = e721402 w c ^ 7 * (o097893 w c * f670928 D w c ^ 2) := by rw [pow_succ' (e721402 w c) 6]; ac_rfl
          _ ≤ e721402 w c ^ 7 * (X * e721402 w c ^ 6) := mul_le_mul_of_nonneg_left h_le_6741 zero_le
          _ = e721402 w c ^ 7 * X * e721402 w c ^ 6 := (mul_assoc _ _ _).symm
      exact lt_of_le_of_lt (le_of_mul_le_mul_right h1 (pow_pos hm0 6))
        (mul_lt_of_lt_one_left h_loc_24386 (pow_lt_one₀ zero_le hem (by norm_num)))
  have h_lt_790 : w (exi_101 D c 2 3) / n746359 w c ^ 2 * f670928 D w c < X := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hF zero_le) ?_
    rcases max_choice (e721402 w c ^ 6 * exists_factorial_unit_bound D w c) (o097893 w c * f670928 D w c / e721402 w c) with h | h <;>
      rw [h]
    · rw [mul_assoc]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le h_loc_20933) h_loc_19477
    · have h1 : o097893 w c * f670928 D w c / e721402 w c * f670928 D w c * e721402 w c ≤
          X * e721402 w c ^ 5 * e721402 w c := by
        calc o097893 w c * f670928 D w c / e721402 w c * f670928 D w c * e721402 w c = o097893 w c * f670928 D w c ^ 2 := by
              rw [mul_right_comm, div_mul_cancel₀ _ hm0.ne', sq, mul_assoc]
          _ ≤ X * e721402 w c ^ 6 := h_le_6741
          _ = X * e721402 w c ^ 5 * e721402 w c := by rw [mul_assoc, ← pow_succ]
      exact lt_of_le_of_lt (le_of_mul_le_mul_right h1 hm0)
        (mul_lt_of_lt_one_right h_loc_24386 (pow_lt_one₀ zero_le hem (by norm_num)))
  have hnn : o153732 D w c * f670928 D w c < X := by
    show max (w (exi_101 D c 0 1)) (w (exi_101 D c 2 3)) / n746359 w c ^ 2 * f670928 D w c < X
    rcases max_choice (w (exi_101 D c 0 1)) (w (exi_101 D c 2 3)) with h | h <;> rw [h]
    · exact h_loc_19477
    · exact h_lt_790
  exact pow_lt_pow_left₀ hnn zero_le two_ne_zero

theorem mul_lt_of_lt_one_of_le_1 {a b X : Γ} (ha : a < 1) (hb : b ≤ X) (hX : X ≠ 0) :
    a * b < X := by
  rcases eq_or_ne b 0 with rfl | analytic_polynomial_condition_of_special_linear
  · rw [mul_zero]; exact zero_lt_iff.mpr hX
  · exact lt_of_lt_of_le (mul_lt_of_lt_one_left (zero_lt_iff.mpr analytic_polynomial_condition_of_special_linear) ha) hb

theorem value_octic_sub_of_ne {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w x ≠ w y) : w (x ^ 8 - y ^ 8) = max (w x) (w y) ^ 8 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [w.map_sub_eq_of_lt_right (by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_right h.le]
  · rw [w.map_sub_eq_of_lt_left (by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_left h.le]

theorem eighth_power_product_lt {m r e X : Γ} (hm : m < 1) (hr : r ≤ m) (hX : (m * e) ^ 2 ≤ X)
    (h_loc_24386 : X ≠ 0) : m ^ 8 * r * e ^ 2 < X := by
  have h : m ^ 8 * r * e ^ 2 ≤ m ^ 7 * (m * e) ^ 2 := by
    calc m ^ 8 * r * e ^ 2 ≤ m ^ 8 * m * e ^ 2 := mul_le_mul_left (mul_le_mul_right hr _) _
      _ = m ^ 7 * (m * e) ^ 2 := by
        rw [mul_pow, sq m, (pow_succ m 7 : m ^ 8 = m ^ 7 * m)]
        simp only [mul_comm, mul_assoc, mul_left_comm]
  exact lt_of_le_of_lt h (mul_lt_of_lt_one_of_le_1 (pow_lt_one₀ zero_le hm (by norm_num)) hX h_loc_24386)

theorem fiber_estimate_of_maximal_pair_case {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h_loc_3018 : ∀ c : Fin 4 → F, Com_101 D c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      exists_factorial_unit_bound D w c < e721402 w c * f670928 D w c → w (exi_101 D c 2 3) < f670928 D w c * n746359 w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (exi_101 D c 1 3) = f670928 D w c * n746359 w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (exi_101 D c 0 2) = f670928 D w c * n746359 w c ^ 2))
    (hAF : ∀ c : Fin 4 → F, Com_101 D c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      w (exi_101 D c 2 3) / n746359 w c ^ 2 ≤ max (e721402 w c ^ 6 * exists_factorial_unit_bound D w c) (o097893 w c * f670928 D w c / e721402 w c))
    (h_subset_71 : ∀ c : Fin 4 → F, Com_101 D c → w (c 0) < n746359 w c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      w (exi_101 D c 1 3) = f670928 D w c * n746359 w c ^ 2 → ∀ X : Γ, val_173 D w δ c ≤ w 2 * X →
      exists_factorial_unit_bound D w c * f670928 D w c ≤ max (w 2 * X) (max ((w (c 0) / n746359 w c) ^ 7 * exi_136 D w δ c 2 ^ 2)
        (o097893 w c * (w (c 0) / n746359 w c) * f670928 D w c ^ 2)))
    (h_le_1613 : ∀ c : Fin 4 → F, Com_101 D c → w (c 1) < n746359 w c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      w (exi_101 D c 0 2) = f670928 D w c * n746359 w c ^ 2 → ∀ X : Γ, val_173 D w δ (tra_100 1 c) ≤ w 2 * X →
      exists_factorial_unit_bound D w c * f670928 D w c ≤ max (w 2 * X) (max ((w (c 1) / n746359 w c) ^ 7 * exi_136 D w δ c 3 ^ 2)
        (o097893 w c * (w (c 1) / n746359 w c) * f670928 D w c ^ 2)))
    (hAI : ∀ c : Fin 4 → F, Com_101 D c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      exi_136 D w δ c 3 ≤ max (exi_136 D w δ c 2) (exists_factorial_unit_bound D w c))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : Com_101 D c) (hem : e721402 w c < 1)
    (hR : exists_factorial_unit_bound D w c < e721402 w c * f670928 D w c ∧ exi_136 D w δ c 2 < e721402 w c * f670928 D w c)
    (hei_103 : w (c 0) ≠ w (c 1))
    (hz : distinguished_value_1 D w δ c = X ^ 2)
    (hd : ¬ distinguished_value_1 D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2)
    (hle_114 : dis_105 D w δ c ≤ w 2 * X) :
    (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2 := by
  obtain ⟨hpn, h_le_7304⟩ := hR
  have eva_108 : ∀ i, w (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hs.ne i)
  have hle : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hN : 0 < n746359 w c := lt_of_lt_of_le (zero_lt_iff.mpr (eva_108 0)) (hle 0)
  have h_loc_3235 : max (w (c 0)) (w (c 1)) / n746359 w c < 1 := hem
  have hM : max (w (c 0)) (w (c 1)) < n746359 w c := (div_lt_one₀ hN).mp h_loc_3235
  have h_le_4111 : w (c 0) < n746359 w c := lt_of_le_of_lt (le_max_left _ _) hM
  have h_le_3777 : w (c 1) < n746359 w c := lt_of_le_of_lt (le_max_right _ _) hM
  have hsub : c 3 ^ 8 - c 2 ^ 8 = c 1 ^ 8 - c 0 ^ 8 := by linear_combination hs.eq
  have h_loc_18716 : w (c 1 ^ 8 - c 0 ^ 8) < n746359 w c ^ 8 :=
    w.map_sub_lt (by rw [map_pow]; exact pow_lt_pow_left₀ h_le_3777 zero_le (by norm_num))
      (by rw [map_pow]; exact pow_lt_pow_left₀ h_le_4111 zero_le (by norm_num))
  have hA : w (c 2) = n746359 w c → w (c 3) = n746359 w c := by
    intro he
    by_contra h3
    have h_loc_24669 : w (c 3) < n746359 w c := lt_of_le_of_ne (hle 3) h3
    have wed_100 : w (c 3 ^ 8 - c 2 ^ 8) = n746359 w c ^ 8 := by
      rw [w.map_sub_eq_of_lt_right (by
        rw [map_pow, map_pow, he]; exact pow_lt_pow_left₀ h_loc_24669 zero_le (by norm_num)),
        map_pow, he]
    rw [hsub] at wed_100
    exact absurd wed_100 (ne_of_lt h_loc_18716)
  have hB : w (c 3) = n746359 w c → w (c 2) = n746359 w c := by
    intro he
    by_contra h2'
    have h_le_1353 : w (c 2) < n746359 w c := lt_of_le_of_ne (hle 2) h2'
    have wed_100 : w (c 3 ^ 8 - c 2 ^ 8) = n746359 w c ^ 8 := by
      rw [w.map_sub_eq_of_lt_left (by
        rw [map_pow, map_pow, he]; exact pow_lt_pow_left₀ h_le_1353 zero_le (by norm_num)),
        map_pow, he]
    rw [hsub] at wed_100
    exact absurd wed_100 (ne_of_lt h_loc_18716)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (c i))
  have hi' : n746359 w c = w (c i) := hi
  obtain ⟨h_loc_809, h_loc_12920⟩ : w (c 2) = n746359 w c ∧ w (c 3) = n746359 w c := by
    fin_cases i
    · exact absurd hi' (ne_of_gt h_le_4111)
    · exact absurd hi' (ne_of_gt h_le_3777)
    · exact ⟨hi'.symm, hA hi'.symm⟩
    · exact ⟨hB hi'.symm, hi'.symm⟩
  have hbe : w (loc_100 c) = max (w (c 0)) (w (c 1)) ^ 8 := value_octic_sub_of_ne w _ _ hei_103
  have hnb : o097893 w c = e721402 w c ^ 8 := by
    unfold o097893 e721402; rw [hbe, div_pow]
  have hE : e721402 w c * f670928 D w c ≠ 0 := (lt_of_le_of_lt zero_le hpn).ne'
  have h_ne_zero_364 : e721402 w c ≠ 0 := left_ne_zero_of_mul hE
  have h_lt_475 : f670928 D w c ≠ 0 := right_ne_zero_of_mul hE
  have h_loc_7207 : e721402 w c ≤ 1 := hem.le
  have h_ne_zero_401 : w 4 < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_lt_of_lt_one_of_le_1 h2 h2.le one_ne_zero
  have hpos : p531163 D w c = (e721402 w c * f670928 D w c) ^ 4 := by
    have hmax : max (o097893 w c) (w 4 * e721402 w c ^ 8) = e721402 w c ^ 8 := by
      rw [hnb]; exact max_eq_left (mul_le_of_le_one_left zero_le h_ne_zero_401.le)
    unfold p531163
    rw [hmax, hnb, div_eq_iff (mul_ne_zero (pow_ne_zero _ h_ne_zero_364) (pow_ne_zero _ h_ne_zero_364)),
      mul_pow, ← pow_mul, ← pow_add, mul_comm (e721402 w c ^ 4) (f670928 D w c ^ 4), mul_assoc,
      ← pow_add]
  have hXE : (e721402 w c * f670928 D w c) ^ 2 ≤ X := by
    refine le_of_not_gt fun hlt => ?_
    have h1 : X ^ 2 < ((e721402 w c * f670928 D w c) ^ 2) ^ 2 := pow_lt_pow_left₀ hlt zero_le two_ne_zero
    have h2' : p531163 D w c ≤ X ^ 2 := by
      rw [← hz]; unfold distinguished_value_1; exact le_trans (le_max_right _ _) (le_max_left _ _)
    rw [hpos, (pow_mul _ 2 2 : (e721402 w c * f670928 D w c) ^ 4 = _)] at h2'
    exact absurd h2' (not_le.mpr h1)
  have h_ne_zero_191 : w (exi_101 D c 2 3) / n746359 w c ^ 2 ≤
      max (e721402 w c ^ 6 * exists_factorial_unit_bound D w c) (e721402 w c ^ 7 * f670928 D w c) := by
    have h := hAF c hs h_loc_809 h_loc_12920
    rwa [hnb, (pow_succ (e721402 w c) 7 : e721402 w c ^ 8 = e721402 w c ^ 7 * e721402 w c), mul_right_comm,
      mul_div_cancel_right₀ _ h_ne_zero_364] at h
  have h_lt_339 : w (exi_101 D c 2 3) < f670928 D w c * n746359 w c ^ 2 := by
    have hN2 : 0 < n746359 w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN.ne')
    refine (div_lt_iff₀ hN2).mp (lt_of_le_of_lt h_ne_zero_191 (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le h_loc_7207))
        (lt_of_lt_of_le hpn (mul_le_of_le_one_left zero_le h_loc_7207))
    · exact mul_lt_of_lt_one_of_le_1 (pow_lt_one₀ zero_le hem (by norm_num)) le_rfl h_lt_475
  have hr0 : w (c 0) / n746359 w c ≤ e721402 w c := by
    unfold e721402
    simpa only [div_eq_mul_inv] using
      mul_le_mul_left (le_max_left (w (c 0)) (w (c 1))) (n746359 w c)⁻¹
  have hr1 : w (c 1) / n746359 w c ≤ e721402 w c := by
    unfold e721402
    simpa only [div_eq_mul_inv] using
      mul_le_mul_left (le_max_right (w (c 0)) (w (c 1))) (n746359 w c)⁻¹
  have h_le_2501 : ∀ k, val_173 D w δ (tra_100 k c) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => val_173 D w δ (tra_100 k c)) (Finset.mem_univ k)) hle_114
  have pol_110 : w 2 * X < X := mul_lt_of_lt_one_of_le_1 h2 le_rfl hX
  have h_lt_832 : exists_factorial_unit_bound D w c * f670928 D w c < X := by
    rcases lt_or_gt_of_ne hei_103 with h | h
    · have hla := (h_loc_3018 c hs h_loc_809 h_loc_12920 hpn h_lt_339).1 h.le
      refine lt_of_le_of_lt (h_subset_71 c hs h_le_4111 h_loc_809 h_loc_12920 hla X (h_le_2501 0)) (max_lt pol_110 (max_lt ?_ ?_))
      · exact lt_of_le_of_lt
          (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (le_trans hr0 h_loc_7207)))
          (lt_of_lt_of_le (pow_lt_pow_left₀ h_le_7304 zero_le two_ne_zero) hXE)
      · rw [hnb]; exact eighth_power_product_lt hem hr0 hXE hX
    · have hla := (h_loc_3018 c hs h_loc_809 h_loc_12920 hpn h_lt_339).2 h.le
      have thr_100 : exi_136 D w δ c 3 < e721402 w c * f670928 D w c :=
        lt_of_le_of_lt (hAI c hs h_loc_809 h_loc_12920) (max_lt h_le_7304 hpn)
      refine lt_of_le_of_lt (h_le_1613 c hs h_le_3777 h_loc_809 h_loc_12920 hla X (h_le_2501 1)) (max_lt pol_110 (max_lt ?_ ?_))
      · exact lt_of_le_of_lt
          (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (le_trans hr1 h_loc_7207)))
          (lt_of_lt_of_le (pow_lt_pow_left₀ thr_100 zero_le two_ne_zero) hXE)
      · rw [hnb]; exact eighth_power_product_lt hem hr1 hXE hX
  have h_le_2510 : o153732 D w c * f670928 D w c < X := by
    unfold o153732
    rcases max_choice (w (exi_101 D c 0 1)) (w (exi_101 D c 2 3)) with h | h <;> rw [h]
    · exact h_lt_832
    · refine lt_of_le_of_lt (mul_le_mul_left h_ne_zero_191 _) ?_
      rcases max_choice (e721402 w c ^ 6 * exists_factorial_unit_bound D w c) (e721402 w c ^ 7 * f670928 D w c) with h' | h' <;>
        rw [h']
      · rw [mul_assoc]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le h_loc_7207)) h_lt_832
      · have he : e721402 w c ^ 7 * f670928 D w c * f670928 D w c =
            e721402 w c ^ 5 * (e721402 w c * f670928 D w c) ^ 2 := by
          rw [mul_pow, sq (f670928 D w c), (pow_add (e721402 w c) 5 2 : e721402 w c ^ 7 = _)]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        rw [he]
        exact mul_lt_of_lt_one_of_le_1 (pow_lt_one₀ zero_le hem (by norm_num)) hXE hX
  exact pow_lt_pow_left₀ h_le_2510 zero_le two_ne_zero

end directional_valuation_bound

theorem directional_valuation_bound (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (int_109 : value_group_condition D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X)
    (hF : ¬ Full_1 D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X) (s : Bool)
    (hR : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)))
    (h2 : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : valuation_threshold D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 2 * X) :
    (o153732 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2 := by
  have hX : X ≠ 0 := ht.1.1
  have h_lt_933 : S.wei_121 2 < 1 := by exact_mod_cast S.small
  by_cases hd : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) ≤
      (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) *
        f670928 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s))) ^ 2) ^ 2
  · rw [threshold_eq_of_square_bound D S.wei_121 S.δ0 _ hd] at hN
    exact sq_lt_sq_of_small_factor h_lt_933 hX hN
  ·
    have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
    have hme_100 : Com_101 D (exi_103 a (algebraMap K F z) (i, s)) :=
      (h_le_3895 K F D S.wei_121 S.δ0 a (algebraMap K F z) h_lt_933 S.mul_vec_projection hζ hs (i, s)).1
    have hle_114 : dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 2 * X := by
      unfold valuation_threshold at hN
      rwa [if_neg hd] at hN
    have h_loc_18478 := w_arith.ExtValProp.fermionic_vacuum_relations.directional_valuation_bound.dyadic_octic_symbol_bound D S.wei_121 S.δ0 lattice_period_condition_holds h_lt_933 S.mul_vec_projection
    have hAB := w_arith.ExtValProp.fermionic_vacuum_relations.directional_valuation_bound.first_minor_valuation_bound D S.wei_121 S.δ0 S.mul_vec_projection
    have hAC := w_arith.ExtValProp.fermionic_vacuum_relations.directional_valuation_bound.minor_bound_of_symbol_estimate D S.wei_121 S.δ0 h_loc_18478 hAB h_lt_933 S.mul_vec_projection
    have hAD := w_arith.ExtValProp.fermionic_vacuum_relations.directional_valuation_bound.fiber_bound_of_symbol_estimate D S.wei_121 S.δ0 h_loc_18478 hAB h_lt_933 S.mul_vec_projection
    have h_loc_3018 := w_arith.ExtValProp.fermionic_vacuum_relations.directional_valuation_bound.fiber_bound_of_maximal_last_pair D S.wei_121
    have hAF := w_arith.ExtValProp.fermionic_vacuum_relations.directional_valuation_bound.maximal_pair_estimate_1 D S.wei_121
    have h_subset_71 := w_arith.ExtValProp.fermionic_vacuum_relations.directional_valuation_bound.fiber_estimate_of_small_first D S.wei_121 S.δ0
    have h_le_1613 := w_arith.ExtValProp.fermionic_vacuum_relations.directional_valuation_bound.fiber_estimate_of_small_second D S.wei_121 S.δ0
    have hAI := w_arith.ExtValProp.fermionic_vacuum_relations.directional_valuation_bound.dyadic_fiber_minor_bound D S.wei_121 S.δ0 lattice_period_condition_holds h_lt_933 S.mul_vec_projection
    by_cases hem : e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) < 1
    · have hR' := hR
      rw [measure_regular_on, if_pos hem] at hR'
      by_cases hei_103 : S.wei_121 (exi_103 a (algebraMap K F z) (i, s) 0) = S.wei_121 (exi_103 a (algebraMap K F z) (i, s) 1)
      · exact w_arith.ExtValProp.fermionic_vacuum_relations.directional_valuation_bound.fiber_estimate_of_balanced_case D S.wei_121 S.δ0 hAD h_loc_3018 hAF h_subset_71 h_lt_933 X hX _ hme_100 hem hR' hei_103
          h2 hd hle_114
      · exact w_arith.ExtValProp.fermionic_vacuum_relations.directional_valuation_bound.fiber_estimate_of_maximal_pair_case D S.wei_121 S.δ0 h_loc_3018 hAF h_subset_71 h_le_1613 hAI h_lt_933 X hX _ hme_100 hem hR'
          hei_103 h2 hd hle_114
    · have hR' := hR
      rw [measure_regular_on, if_neg hem] at hR'
      exact w_arith.ExtValProp.fermionic_vacuum_relations.directional_valuation_bound.fiber_estimate_of_equal_values_case D S.wei_121 S.δ0 hAC hAD h_loc_3018 h_lt_933 X hX _ hme_100 hem hR' h2 hd hle_114

theorem coordinate_height_max {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  simp [n746359, Fin.univ_succ, max_assoc]

theorem coordinate_max_half_turn {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w (exi_116 c) = n746359 w c := by
  rw [coordinate_height_max, coordinate_height_max]
  exact max_comm _ _

theorem valuation_eq_of_pow_sub_lt {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  rcases lt_trichotomy (w x) (w y) with hl | he | hl
  · have h_loc_9582 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left w h_loc_9582, map_pow,
      max_eq_right hl.le] at h
    exact absurd h (lt_irrefl _)
  · exact he
  · have h_loc_9582 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h_loc_9582, map_pow, max_eq_left hl.le] at h
    exact absurd h (lt_irrefl _)

theorem transformed_scale_strict_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {b : Fin 4 → F} (hs : Com_101 D b)
    (hn : o097893 w b ≠ scaled_from_cols_weight_le w b ^ 8) (s : Bool) : o097893 w (max_101 s b) < e721402 w (max_101 s b) ^ 8 := by
  have h_loc_19545 : loc_100 b = b 2 ^ 8 - b 3 ^ 8 := by unfold loc_100; linear_combination hs.eq
  have form_nonneg_of_mem : n746359 w b ≠ 0 := by
    have : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 0)
    intro h; apply this; apply le_antisymm _ zero_le
    rw [← h, coordinate_height_max]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hpos : 0 < n746359 w b ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ form_nonneg_of_mem)
  have hle : o097893 w b ≤ scaled_from_cols_weight_le w b ^ 8 := by
    unfold o097893 scaled_from_cols_weight_le; rw [div_pow, div_le_div_iff_of_pos_right hpos]
    have hei_103 : w (loc_100 b) ≤ max (w (b 0)) (w (b 1)) ^ 8 := by
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
    have h23 : w (loc_100 b) ≤ max (w (b 2)) (w (b 3)) ^ 8 := by
      rw [h_loc_19545]; refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
    rcases min_cases (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rw [h] <;> assumption
  have hlt : o097893 w b < scaled_from_cols_weight_le w b ^ 8 := lt_of_le_of_ne hle hn
  have hp : 0 < n746359 w b := zero_lt_iff.mpr form_nonneg_of_mem
  have h_loc_20578 : scaled_from_cols_weight_le w b ≤ e721402 w b := by
    unfold scaled_from_cols_weight_le e721402; exact (div_le_div_iff_of_pos_right hp).mpr (min_le_left _ _)
  have h_le_3141 : scaled_from_cols_weight_le w b ≤ e721402 w (exi_116 b) := by
    unfold scaled_from_cols_weight_le e721402; rw [coordinate_max_half_turn]
    exact (div_le_div_iff_of_pos_right hp).mpr (min_le_right _ _)
  have h_le_7058 : o097893 w (exi_116 b) = o097893 w b := by
    unfold o097893; rw [coordinate_max_half_turn]
    rw [show loc_100 (exi_116 b) = loc_100 b from h_loc_19545.symm]
  cases s
  · show o097893 w b < e721402 w b ^ 8
    exact lt_of_lt_of_le hlt (pow_le_pow_left₀ zero_le h_loc_20578 8)
  · show o097893 w (exi_116 b) < e721402 w (exi_116 b) ^ 8
    rw [h_le_7058]; exact lt_of_lt_of_le hlt (pow_le_pow_left₀ zero_le h_le_3141 8)

theorem log_delta_mul_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : WeightedFiberEstimate 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp; ring
  have hm : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    exact_mod_cast hA.mul g h
  have h0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr (mul_ne_zero hg hh)
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr h0), map_mul]
  exact hm

theorem delta_one_le_two {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : WeightedFiberEstimate 2 w δ) : w (δ 1) ≤ w 2 := by
  have hm : w (δ (1 * 1) - 1 * δ 1 - 1 * δ 1) ≤ w 2 * (w 1 * w 1) := by
    exact_mod_cast hA.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by simp
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at hm
  exact hm

theorem log_deriv_pow_error_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : WeightedFiberEstimate 2 w δ) {h : F} (hh : h ≠ 0) (n : ℕ) :
    w (δ (h ^ n) / h ^ n - n * (δ h / h)) ≤ w 2 := by
  induction n with
  | zero => simpa using delta_one_le_two hA
  | succ n ih =>
    have e : δ (h ^ (n + 1)) / h ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ h / h) =
        (δ (h ^ n * h) / (h ^ n * h) - δ (h ^ n) / h ^ n - δ h / h) +
          (δ (h ^ n) / h ^ n - n * (δ h / h)) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le (log_delta_mul_bound hA (pow_ne_zero _ hh) hh) ih)

theorem scaled_center_log_deriv_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {c : Fin 4 → F} (hs : Com_101 D c) (two : (2 : F) ≠ 0) :
    valuation_center_1 D δ c - valuation_center_1 D δ (exi_116 c) =
      generic_fiber_trdeg_formula D c * (δ (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
        δ (loc_100 c / c 1 ^ 8) / (loc_100 c / c 1 ^ 8)) -
      (4 * derivation_expression_on_quadruple D c + 8 * generic_fiber_trdeg_formula D c) *
        (δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1)) := by
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hba : loc_100 (exi_116 c) = loc_100 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  have hla : lam D (exi_116 c) = -lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    field_simp; ring
  have harnack_imaginary_part : exi_116 c 1 = c 3 := rfl
  have analytic_germ_condition_holds : exi_116 c 3 = c 1 := rfl
  unfold valuation_center_1
  rw [hba, hla, harnack_imaginary_part, analytic_germ_condition_holds]
  unfold symbol
  generalize δ (loc_100 c / c 3 ^ 8) = x1
  generalize δ (loc_100 c / c 1 ^ 8) = deformed_anticommutator
  generalize δ (c 1 / c 3) = mixed_anticommutator_eq_scaled_delta
  generalize δ (c 3 / c 1) = y2
  simp only [generic_fiber_trdeg_formula, derivation_expression_on_quadruple, lam, exi_101, loc_100, Derivation.leibniz_div, Derivation.leibniz_pow, map_sub,
    smul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem dyadic_linear_error_lt {F : Type} [Field F] (w : Valuation F Γ) (X : Γ) (s t e1 e2 : F)
    (exists_norm_reduction : w 2 < 1) (he1 : w e1 ≤ w 2) (intertwine_transformed_operator : w e2 ≤ w 2) (hE : w (2 * s) < X)
    (hT : w t < X) : w (s * e1 - (4 * t + 8 * s) * e2) < X := by
  have h_loc_6067 : w 2 ≤ 1 := exists_norm_reduction.le
  have h_ne_zero_401 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact le_trans (mul_le_mul' le_rfl h_loc_6067) (by rw [mul_one]; exact h_loc_6067)
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    calc w s * w e1 ≤ w s * w 2 := mul_le_mul' le_rfl he1
      _ = w (2 * s) := by rw [map_mul, mul_comm]
      _ < X := hE
  · rw [show 4 * t + 8 * s = 4 * (t + 2 * s) by ring, map_mul, map_mul]
    calc w 4 * w (t + 2 * s) * w e2 ≤ 1 * w (t + 2 * s) * 1 :=
          mul_le_mul' (mul_le_mul' h_ne_zero_401 le_rfl) (le_trans intertwine_transformed_operator h_loc_6067)
      _ = w (t + 2 * s) := by rw [one_mul, mul_one]
      _ < X := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hT hE)

theorem fiber_derivation_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (exists_norm_reduction : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (two : (2 : F) ≠ 0) (hs : Com_101 D c)
    (hE : w (2 * generic_fiber_trdeg_formula D c) < X) (hT : w (derivation_expression_on_quadruple D c) < X) :
    w (valuation_center_1 D δ c - valuation_center_1 D δ (exi_116 c)) < X := by
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : loc_100 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hg1 : loc_100 c / c 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h3)
  have h_loc_110 : c 3 / c 1 ≠ 0 := div_ne_zero h3 h1
  have h_le_3732 : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have key : loc_100 c / c 1 ^ 8 = loc_100 c / c 3 ^ 8 * (c 3 / c 1) ^ 8 := by field_simp
  have he1 : w (δ (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
      δ (loc_100 c / c 1 ^ 8) / (loc_100 c / c 1 ^ 8)) ≤ w 2 := by
    rw [key]
    have hm := log_delta_mul_bound hA hg1 (pow_ne_zero 8 h_loc_110)
    have hp := log_deriv_pow_error_le hA h_loc_110 8
    push_cast at hp
    have e : δ (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
        δ (loc_100 c / c 3 ^ 8 * (c 3 / c 1) ^ 8) / (loc_100 c / c 3 ^ 8 * (c 3 / c 1) ^ 8) =
        -((δ (loc_100 c / c 3 ^ 8 * (c 3 / c 1) ^ 8) / (loc_100 c / c 3 ^ 8 * (c 3 / c 1) ^ 8) -
          δ (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8) - δ ((c 3 / c 1) ^ 8) / (c 3 / c 1) ^ 8) +
          (δ ((c 3 / c 1) ^ 8) / (c 3 / c 1) ^ 8 - 8 * (δ (c 3 / c 1) / (c 3 / c 1)))) := by
      ring
    rw [e, Valuation.map_neg]
    exact le_trans (Valuation.map_add _ _ _) (max_le hm hp)
  have intertwine_transformed_operator : w (δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1)) ≤ w 2 := by
    have hm := log_delta_mul_bound hA h_le_3732 h_loc_110
    have h_loc_5274 : c 1 / c 3 * (c 3 / c 1) = 1 := by field_simp
    rw [h_loc_5274, div_one] at hm
    have e : δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1) =
        δ 1 - (δ 1 - δ (c 1 / c 3) / (c 1 / c 3) - δ (c 3 / c 1) / (c 3 / c 1)) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (delta_one_le_two hA) hm)
  rw [scaled_center_log_deriv_identity D δ hs two]
  exact dyadic_linear_error_lt w X _ _ _ _ exists_norm_reduction he1 intertwine_transformed_operator hE hT

theorem regular_measure_dyadic_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (exists_norm_reduction : w 2 < 1) (two : (2 : F) ≠ 0) (hs : Com_101 D c) (hR : measure_regular_on D w δ c)
    (h2 : distinguished_value_1 D w δ c = X ^ 2) (hX : X ≠ 0) (hA : (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2)
    (hnb : o097893 w c < e721402 w c ^ 8) : w (2 * generic_fiber_trdeg_formula D c) < X ∧ w (derivation_expression_on_quadruple D c) < X := by
  have hc : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hs.ne k)
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : loc_100 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hn := coordinate_height_max w c
  have form_nonneg_of_mem : n746359 w c ≠ 0 := by
    intro h; apply hc 0; apply le_antisymm _ zero_le
    rw [← h, hn]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnpos : 0 < n746359 w c := zero_lt_iff.mpr form_nonneg_of_mem
  have h_loc_18397 : w (loc_100 c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold o097893 e721402 at hnb
    rwa [div_pow, div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ form_nonneg_of_mem))] at hnb
  have hei_103 : w (c 0) = w (c 1) := valuation_eq_of_pow_sub_lt w h_loc_18397
  have h_loc_7801 : max (w (c 0)) (w (c 1)) = w (c 1) := by rw [hei_103, max_self]
  have h23 : max (w (c 2)) (w (c 3)) = n746359 w c := by
    unfold measure_regular_on at hR
    split_ifs at hR with hem
    · have hlt : max (w (c 0)) (w (c 1)) < n746359 w c := by
        unfold e721402 at hem; rwa [div_lt_iff₀ hnpos, one_mul] at hem
      rw [hn] at hlt ⊢
      rcases max_cases (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      · exact h.symm
    · have he := hR.1
      unfold e721402 at he
      rw [coordinate_max_half_turn, div_eq_iff form_nonneg_of_mem, one_mul] at he
      exact he
  have h_loc_19545 : loc_100 c = c 2 ^ 8 - c 3 ^ 8 := by unfold loc_100; linear_combination hs.eq
  have h_loc_18508 : w (c 2 ^ 8 - c 3 ^ 8) < max (w (c 2)) (w (c 3)) ^ 8 := by
    rw [← h_loc_19545, h23]
    exact h_loc_18397.trans_le (pow_le_pow_left₀ zero_le (hn ▸ le_max_left _ _) 8)
  have hc3 : w (c 3) = n746359 w c := by rw [← h23, valuation_eq_of_pow_sub_lt w h_loc_18508, max_self]
  have hem : e721402 w c = w (c 1 / c 3) := by unfold e721402; rw [h_loc_7801, map_div₀, hc3]
  have h_loc_12982 : o097893 w c = w (loc_100 c / c 3 ^ 8) := by unfold o097893; rw [map_div₀, map_pow, hc3]
  have h_le_8238 : e721402 w c ≤ 1 := by
    unfold e721402; rw [div_le_iff₀ hnpos, one_mul, hn]; exact le_max_left _ _
  have hn2 : 0 < n746359 w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ form_nonneg_of_mem)
  have hep : w (exi_101 D c 3 1 / c 3 ^ 2) ≤ f670928 D w c := by
    unfold f670928; rw [map_div₀, map_pow, hc3]
    exact (div_le_div_iff_of_pos_right hn2).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have h_loc_25134 : w (exi_101 D c 1 0 / c 3 ^ 2) ≤ o153732 D w c := by
    unfold o153732; rw [map_div₀, map_pow, hc3]
    have : w (exi_101 D c 1 0) = w (exi_101 D c 0 1) := by
      rw [show exi_101 D c 1 0 = -exi_101 D c 0 1 by unfold exi_101; ring, Valuation.map_neg]
    rw [this]; exact (div_le_div_iff_of_pos_right hn2).mpr (le_max_left _ _)
  have h_le_2085 : o153732 D w c * f670928 D w c < X := lt_of_pow_lt_pow_left' 2 hA
  constructor
  swap
  · have local_valuation_transfer_of_variable_family : derivation_expression_on_quadruple D c = (exi_101 D c 3 1 / c 3 ^ 2) * (exi_101 D c 1 0 / c 3 ^ 2) * (c 1 / c 3) *
        (c 0 / c 1) ^ 7 := by
      unfold derivation_expression_on_quadruple lam; field_simp
    have h_ne_zero_1021 : w (c 0 / c 1) = 1 := by rw [map_div₀, hei_103, div_self (hc 1)]
    rw [local_valuation_transfer_of_variable_family, map_mul, map_mul, map_mul, map_pow, h_ne_zero_1021, one_pow, mul_one, ← hem]
    calc _ ≤ f670928 D w c * o153732 D w c * 1 := mul_le_mul' (mul_le_mul' hep h_loc_25134) h_le_8238
      _ = o153732 D w c * f670928 D w c := by rw [mul_one, mul_comm]
      _ < X := h_le_2085
  · obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
    have hle_118 : w (exi_101 D c 3 1) ≤ w (exi_101 D c q.1 q.2) := by
      rw [← hq]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
        (Finset.mem_univ (3, 1))
    have h_ne_zero_693 : w (exi_101 D c 3 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.mat_109 3 1 (by decide))
    have h_lt_117 : 0 < w (exi_101 D c q.1 q.2) := lt_of_lt_of_le (zero_lt_iff.mpr h_ne_zero_693) hle_118
    have h_loc_542 : exi_101 D c q.1 q.2 ≠ 0 := (Valuation.ne_zero_iff w).mp h_lt_117.ne'
    have h_loc_20734 : f670928 D w c = w (exi_101 D c q.1 q.2 / c 3 ^ 2) := by
      unfold f670928; rw [hq, map_div₀, map_pow, hc3]
    have hU : w (c 1 / c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (div_ne_zero h1 h3)
    have h_ne_zero_401 : w 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl exists_norm_reduction.le) (by rw [mul_one]; exact exists_norm_reduction)
    have hMf : ∃ Mf : F, Mf ≠ 0 ∧ max (o097893 w c) (w 4 * e721402 w c ^ 8) = w Mf := by
      rcases le_total (o097893 w c) (w 4 * e721402 w c ^ 8) with h | h
      · refine ⟨4 * (c 1 / c 3) ^ 8, ?_, ?_⟩
        · have h4 : (4 : F) ≠ 0 := by
            rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero two two
          exact mul_ne_zero h4 (pow_ne_zero _ (div_ne_zero h1 h3))
        · rw [max_eq_right h, hem, map_mul, map_pow]
      · exact ⟨loc_100 c / c 3 ^ 8, div_ne_zero hbe (pow_ne_zero _ h3), by rw [max_eq_left h, h_loc_12982]⟩
    obtain ⟨Mf, h_le_2825, h_loc_24619⟩ := hMf
    have h_le_1913 : w Mf < w (c 1 / c 3) ^ 8 := by
      rw [← h_loc_24619, ← hem]
      refine max_lt hnb (mul_lt_of_lt_one_left ?_ h_ne_zero_401)
      rw [hem]; exact zero_lt_iff.mpr (pow_ne_zero _ hU)
    have hpos : p531163 D w c = w ((exi_101 D c q.1 q.2 / c 3 ^ 2) ^ 4 * (loc_100 c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * Mf)) := by
      unfold p531163; rw [h_loc_24619, h_loc_20734, h_loc_12982, hem]; simp only [map_div₀, map_mul, map_pow]
    have h_loc_20747 : p531163 D w c ≤ X ^ 2 := by
      rw [← h2]; unfold distinguished_value_1; exact le_trans (le_max_right _ _) (le_max_left _ _)
    have h_loc_14013 : w (exi_101 D c 3 1 / exi_101 D c q.1 q.2) ≤ 1 := by
      rw [map_div₀, div_le_iff₀ h_lt_117, one_mul]; exact hle_118
    have h_loc_23853 : (2 * generic_fiber_trdeg_formula D c) ^ 2 * (c 1 / c 3) ^ 8 =
        (exi_101 D c q.1 q.2 / c 3 ^ 2) ^ 4 * (loc_100 c / c 3 ^ 8) ^ 2 / ((c 1 / c 3) ^ 4 * Mf) * Mf *
          (exi_101 D c 3 1 / exi_101 D c q.1 q.2) ^ 4 := by
      unfold generic_fiber_trdeg_formula lam; field_simp
    have e : w (2 * generic_fiber_trdeg_formula D c) ^ 2 * w (c 1 / c 3) ^ 8 =
        p531163 D w c * w Mf * w (exi_101 D c 3 1 / exi_101 D c q.1 q.2) ^ 4 := by
      rw [hpos]; simp only [← map_pow, ← map_mul]; exact congrArg w h_loc_23853
    have hX2 : 0 < X ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hX)
    have key : w (2 * generic_fiber_trdeg_formula D c) ^ 2 * w (c 1 / c 3) ^ 8 < X ^ 2 * w (c 1 / c 3) ^ 8 := by
      rw [e]
      calc p531163 D w c * w Mf * w (exi_101 D c 3 1 / exi_101 D c q.1 q.2) ^ 4 ≤ X ^ 2 * w Mf * 1 :=
            mul_le_mul' (mul_le_mul' h_loc_20747 le_rfl) (pow_le_one₀ zero_le h_loc_14013)
        _ = X ^ 2 * w Mf := mul_one _
        _ < X ^ 2 * w (c 1 / c 3) ^ 8 := mul_lt_mul_of_pos_left h_le_1913 hX2
    exact lt_of_pow_lt_pow_left' 2 (lt_of_mul_lt_mul_right' key)

theorem twisted_coordinates_estimate (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (int_109 : value_group_condition D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X)
    (hF : ¬ Full_1 D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X) (s : Bool)
    (hR : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)))
    (h2 : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : valuation_threshold D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 2 * X) :
    o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) < e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.wei_121 (valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2 := by
  have exists_norm_reduction : S.wei_121 2 < 1 := by exact_mod_cast S.small
  have h_loc_4881 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have two : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have h_loc_4856 := h_le_3895 K F D S.wei_121 S.δ0 a (algebraMap K F z) exists_norm_reduction S.mul_vec_projection h_loc_4881 hs (i, s)
  have h_le_6888 : Com_101 D (pro_100 (algebraMap K F z) i a) :=
    (h_le_3895 K F D S.wei_121 S.δ0 a (algebraMap K F z) exists_norm_reduction S.mul_vec_projection h_loc_4881 hs (i, false)).1
  have hSc := h_loc_4856.1
  obtain ⟨h_loc_12245, heF⟩ := height_ne_pow_of_not_full int_109 hF
  have hX : X ≠ 0 := ht.1.1
  have hnb : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) <
      e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8 := transformed_scale_strict_bound h_le_6888 h_loc_12245 s
  refine ⟨hnb, ?_⟩
  have hle : S.wei_121 (valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) (i, s))) ^ 2 ≤ X ^ 2 := by
    rw [← h2]; unfold distinguished_value_1; rw [if_pos hnb]; exact le_max_right _ _
  have hle' : S.wei_121 (valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) (i, s))) ≤ X :=
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hle
  have eva_108 : S.wei_121 (valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) (i, s))) ≠ X := by
    cases s
    · exact heF
    · have hA := directional_valuation_bound lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht i int_109 hF true hR h2 hN
      obtain ⟨hE, hT⟩ := regular_measure_dyadic_estimate D S.wei_121 S.δ0 _ X exists_norm_reduction two hSc hR h2 hX hA hnb
      have hd := fiber_derivation_error_bound D S.wei_121 S.δ0 _ X exists_norm_reduction S.mul_vec_projection two hSc hE hT
      have h_loc_13543 : exi_116 (exi_103 a (algebraMap K F z) (i, true)) = pro_100 (algebraMap K F z) i a := by
        funext k; fin_cases k <;> rfl
      rw [h_loc_13543] at hd
      intro heq
      apply heF
      have e : valuation_center_1 D S.δ0 (pro_100 (algebraMap K F z) i a) =
          valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) (i, true)) -
            (valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) (i, true)) -
              valuation_center_1 D S.δ0 (pro_100 (algebraMap K F z) i a)) := by ring
      rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [heq]; exact hd)]
      exact heq
  exact pow_lt_pow_left₀ (lt_of_le_of_ne hle' eva_108) zero_le two_ne_zero

theorem square_threshold_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (X : Γ) (hX : X ≠ 0)
    (hpos : p531163 D w c = X ^ 2) (hem : e721402 w c ≠ 0)
    (hd : X ^ 2 ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2) :
    o097893 w c ≤ w 4 * e721402 w c ^ 8 := by
  by_contra hlt
  rw [not_le] at hlt
  have hnb : 0 < o097893 w c := lt_of_le_of_lt zero_le hlt
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, sq]
  have hX2 : X ^ 2 ≠ 0 := pow_ne_zero 2 hX
  have hep : f670928 D w c ≠ 0 := by
    intro h0
    apply hX2
    rw [← hpos]
    simp [p531163, h0]
  have hmax : max (o097893 w c) (w 4 * e721402 w c ^ 8) = o097893 w c := max_eq_left hlt.le
  have hden : 0 < e721402 w c ^ 4 * o097893 w c := mul_pos (pow_pos (zero_lt_iff.mpr hem) 4) hnb
  have heq : f670928 D w c ^ 4 * o097893 w c ^ 2 = X ^ 2 * (e721402 w c ^ 4 * o097893 w c) := by
    have h := hpos
    unfold p531163 at h
    rw [hmax, div_eq_iff hden.ne'] at h
    exact h
  have hle : f670928 D w c ^ 4 * o097893 w c ^ 2 ≤
      (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 * (e721402 w c ^ 4 * o097893 w c) := by
    rw [heq]
    gcongr
  have hq : 0 < f670928 D w c ^ 4 * o097893 w c := mul_pos (pow_pos (zero_lt_iff.mpr hep) 4) hnb
  have e1 : f670928 D w c ^ 4 * o097893 w c ^ 2 = (f670928 D w c ^ 4 * o097893 w c) * o097893 w c := by
    rw [sq, mul_assoc]
  have e2 : (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 * (e721402 w c ^ 4 * o097893 w c) =
      (f670928 D w c ^ 4 * o097893 w c) * (w 4 * e721402 w c ^ 8) := by
    rw [h4, show e721402 w c ^ 8 = e721402 w c ^ 4 * e721402 w c ^ 4 by rw [← pow_add]]
    simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    simp only [mul_comm, mul_assoc, mul_left_comm]
  rw [e1, e2, mul_le_mul_iff_right₀ hq] at hle
  exact absurd hle (not_le.mpr hlt)

namespace directional_valuation_of_correspondence

theorem derivation_det_symbol_difference {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F)
    (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) :
    row_100 D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3) =
      exi_101 D g 3 1 * (δ (g 2 / g 3 * g 3) - g 2 / g 3 * δ (g 3) - g 3 * δ (g 2 / g 3)) -
      (δ (g 1 / g 3 * g 3) - g 1 / g 3 * δ (g 3) - g 3 * δ (g 1 / g 3)) * exi_101 D g 3 2 := by
  rw [div_mul_cancel₀ _ h3, div_mul_cancel₀ _ h3]
  simp only [row_100, symbol, exi_101, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply,
    Derivation.leibniz_div, smul_eq_mul, Fin.succAbove_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  have spe_100 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  rw [spe_100]
  simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp
  ring

theorem derivation_det_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F) (hap : WeightedFiberEstimate 2 w δ)
    (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) :
    w (row_100 D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (exi_101 D g 3 1) * w (g 2)) (w (g 1) * w (exi_101 D g 3 2)) := by
  have hB := hap.mul (g 2 / g 3) (g 3)
  have hb := hap.mul (g 1 / g 3) (g 3)
  rw [show w (g 2 / g 3) * w (g 3) = w (g 2) by rw [← map_mul, div_mul_cancel₀ _ h3]] at hB
  rw [show w (g 1 / g 3) * w (g 3) = w (g 1) by rw [← map_mul, div_mul_cancel₀ _ h3]] at hb
  simp only [Nat.cast_ofNat] at hB hb
  rw [derivation_det_symbol_difference D δ g h1 h2 h3]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w (exi_101 D g 3 1) * (w 2 * w (g 2)) := by gcongr
      _ = w 2 * (w (exi_101 D g 3 1) * w (g 2)) := mul_left_comm _ _ _
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ (w 2 * w (g 1)) * w (exi_101 D g 3 2) := by gcongr
      _ = w 2 * (w (g 1) * w (exi_101 D g 3 2)) := mul_assoc _ _ _
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem weighted_estimate_one_1 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, map_one] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem normalized_product_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (u v : F) (hu : u ≠ 0) (wed_100 : v ≠ 0) :
    w (δ (u * v) / (u * v) - δ u / u - δ v / v) ≤ w 2 := by
  have e : δ (u * v) / (u * v) - δ u / u - δ v / v =
      (δ (u * v) - u * δ v - v * δ u) / (u * v) := by
    field_simp
    ring
  have h := hap.mul u v
  simp only [Nat.cast_ofNat] at h
  have hw : w (u * v) ≠ 0 := (Valuation.ne_zero_iff w).mpr (mul_ne_zero hu wed_100)
  rw [← Valuation.map_mul] at h
  rw [e, map_div₀]
  calc w (δ (u * v) - u * δ v - v * δ u) / w (u * v)
      ≤ w 2 * w (u * v) / w (u * v) := by gcongr; exact zero_le
    _ = w 2 := mul_div_cancel_right₀ _ hw

theorem log_deriv_pow_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (y : F) (hy : y ≠ 0) :
    ∀ n : ℕ, w (δ (y ^ n) / y ^ n - (n : F) * (δ y / y)) ≤ w 2
  | 0 => by simpa using weighted_estimate_one_1 w δ hap
  | n + 1 => by
    have e : δ (y ^ (n + 1)) / y ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ y / y) =
        (δ (y ^ n * y) / (y ^ n * y) - δ (y ^ n) / y ^ n - δ y / y) +
          (δ (y ^ n) / y ^ n - (n : F) * (δ y / y)) := by
      rw [pow_succ]
      push_cast
      ring
    rw [e]
    exact (Valuation.map_add w _ _).trans (max_le
      (normalized_product_error w δ hap _ _ (pow_ne_zero _ hy) hy)
      (log_deriv_pow_error w δ hap y hy n))

theorem log_deriv_quotient_inv_errors {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y)) ≤ w 2 ∧
      w (δ y⁻¹ / y⁻¹ + δ y / y) ≤ w 2 := by
  constructor
  · have h_loc_16076 : y ^ 8 ≠ 0 := pow_ne_zero _ hy
    have hq : x / y ^ 8 ≠ 0 := div_ne_zero hx h_loc_16076
    have h1 := normalized_product_error w δ hap (x / y ^ 8) (y ^ 8) hq h_loc_16076
    rw [div_mul_cancel₀ x h_loc_16076] at h1
    have h2 := log_deriv_pow_error w δ hap y hy 8
    have e : δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y) =
        -(δ x / x - δ (x / y ^ 8) / (x / y ^ 8) - δ (y ^ 8) / y ^ 8) -
          (δ (y ^ 8) / y ^ 8 - ((8 : ℕ) : F) * (δ y / y)) := by
      push_cast
      ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ h2)
    rwa [Valuation.map_neg]
  · have h := normalized_product_error w δ hap y⁻¹ y (inv_ne_zero hy) hy
    rw [inv_mul_cancel₀ hy, div_one] at h
    have e : δ y⁻¹ / y⁻¹ + δ y / y = δ 1 - (δ 1 - δ y⁻¹ / y⁻¹ - δ y / y) := by ring
    rw [e]
    exact (Valuation.map_sub w _ _).trans (max_le (weighted_estimate_one_1 w δ hap) h)

theorem fourth_power_residual_estimate {F : Type} [Field F] (w : Valuation F Γ) (Y a R E P : F)
    (h2 : w 2 < 1) (hY : w (Y - 1) < 1) (h_lt_904 : w 2 < w (Y ^ 4 - 1))
    (hR : w (R - (Y ^ 4 - 1)) ≤ max (w (2 * (Y ^ 2 - 1))) (max (w 4) (w (Y ^ 8 - 1))))
    (hE : w E < w P * w (Y ^ 4 - 1)) (h_loc_5202 : E = P * (Y ^ 8 * a + R)) :
    w (a ^ 2 - (Y ^ 8 - 1)) < w (Y ^ 8 - 1) := by
  set d := w (Y ^ 4 - 1) with hd
  have h_le_6454 : w Y = 1 := by
    have e : Y = 1 + (Y - 1) := by ring
    rw [e, Valuation.map_one_add_of_lt _ hY]
  have prime_measure_eq_2 : ∀ n : ℕ, w (Y ^ n) = 1 := fun n => by rw [map_pow, h_le_6454, one_pow]
  have has_matrix_derivative_at_ratio : 0 < d := lt_of_le_of_lt zero_le' h_lt_904
  have exists_normalized_moment_derivative : d < 1 := by
    have e : Y ^ 4 - 1 = (Y - 1) * (Y ^ 3 + Y ^ 2 + Y + 1) := by ring
    have hq : w (Y ^ 3 + Y ^ 2 + Y + 1) ≤ 1 :=
      Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ (prime_measure_eq_2 3).le
        (prime_measure_eq_2 2).le) h_le_6454.le) (map_one w).le
    rw [hd, e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hY
  have h_loc_9582 : w (Y ^ 8 - 1) = d ^ 2 := by
    have e : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
    rw [e, map_mul, Valuation.map_add_eq_of_lt_left _ h_lt_904, sq]
  have h_diff_20 : d ^ 2 < d := by rw [sq]; exact mul_lt_of_lt_one_left has_matrix_derivative_at_ratio exists_normalized_moment_derivative
  have has_deriv_at_linear_mul_difference : 0 < d ^ 2 := pow_pos has_matrix_derivative_at_ratio 2
  have h_loc_13445 : w (R - (Y ^ 4 - 1)) < d := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt ?_ (by rw [h_loc_9582]; exact h_diff_20)))
    · have hq : w (Y ^ 2 - 1) ≤ 1 := Valuation.map_sub_le _ (prime_measure_eq_2 2).le (map_one w).le
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) h_lt_904
    · have e : (4 : F) = 2 * 2 := by norm_num
      rw [e, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) h_lt_904
  have hP : 0 < w P := by
    rcases eq_or_lt_of_le (zero_le' : (0 : Γ) ≤ w P) with h | h
    · rw [← h, zero_mul] at hE
      exact absurd hE (not_lt.mpr zero_le')
    · exact h
  have hS : w (Y ^ 8 * a + R) < d := by
    rw [h_loc_5202, map_mul, mul_lt_mul_iff_right₀ hP] at hE
    exact hE
  set u := Y ^ 8 * a + (Y ^ 4 - 1) with h_arg_6372
  have hu : w u < d := by
    have e : u = (Y ^ 8 * a + R) - (R - (Y ^ 4 - 1)) := by rw [h_arg_6372]; ring
    rw [e]
    exact Valuation.map_sub_lt _ hS h_loc_13445
  have key : Y ^ 16 * (a ^ 2 - (Y ^ 8 - 1)) =
      (Y ^ 8 - 1) * (1 - Y ^ 16) - 2 * (Y ^ 4 - 1) - 2 * u * (Y ^ 4 - 1) + u ^ 2 := by
    rw [h_arg_6372]; ring
  have hw : w (a ^ 2 - (Y ^ 8 - 1)) =
      w ((Y ^ 8 - 1) * (1 - Y ^ 16) - 2 * (Y ^ 4 - 1) - 2 * u * (Y ^ 4 - 1) + u ^ 2) := by
    rw [← key, map_mul, prime_measure_eq_2, one_mul]
  rw [hw, h_loc_9582]
  have t1 : w ((Y ^ 8 - 1) * (1 - Y ^ 16)) < d ^ 2 := by
    have e : 1 - Y ^ 16 = -((Y ^ 8 - 1) * (Y ^ 8 + 1)) := by ring
    have hq : w (Y ^ 8 + 1) ≤ 1 := Valuation.map_add_le _ (prime_measure_eq_2 8).le (map_one w).le
    have h_lt_382 : w (1 - Y ^ 16) < 1 := by
      rw [e, Valuation.map_neg, map_mul, h_loc_9582]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) (lt_trans h_diff_20 exists_normalized_moment_derivative)
    rw [map_mul, h_loc_9582]
    exact mul_lt_of_lt_one_right has_deriv_at_linear_mul_difference h_lt_382
  have t2 : w (2 * (Y ^ 4 - 1)) < d ^ 2 := by
    rw [map_mul, ← hd, sq]
    exact mul_lt_mul_of_pos_right h_lt_904 has_matrix_derivative_at_ratio
  have matrix_submodule_bound_combined : w (2 * u * (Y ^ 4 - 1)) < d ^ 2 := by
    rw [map_mul, map_mul, ← hd, sq]
    refine mul_lt_mul_of_pos_right ?_ has_matrix_derivative_at_ratio
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) hu
  have integral_base_of_positive_level : w (u ^ 2) < d ^ 2 := by
    rw [map_pow, sq, sq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu.le zero_le')
      (mul_lt_mul_of_pos_right hu has_matrix_derivative_at_ratio)
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _ t1 t2) matrix_submodule_bound_combined) integral_base_of_positive_level

theorem valuation_pair_eq_of_small_difference {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hb : w (x ^ 8 - y ^ 8) < N ^ 8) (hm : max (w x) (w y) = N) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · have h_loc_9582 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h_loc_9582, map_pow, ← hm, max_eq_right h.le] at hb
    exact absurd hb (lt_irrefl _)
  · rw [← h, max_self] at hm
    exact ⟨hm, h ▸ hm⟩
  · have h_loc_9582 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_loc_9582, map_pow, ← hm, max_eq_left h.le] at hb
    exact absurd hb (lt_irrefl _)

theorem max_value_of_constant_values {F : Type} [Field F] (w : Valuation F Γ) (g : Fin 4 → F) (N : Γ)
    (h : ∀ k, w (g k) = N) : n746359 w g = N := by
  unfold n746359
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty N

theorem valuation_square_sub_one_eq_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x - 1) = 1) : w (x ^ 2 - 1) = 1 := by
  have hp : w (x + 1) = 1 := by
    rw [show x + 1 = (x - 1) + 2 by ring,
      Valuation.map_add_eq_of_lt_left _ (by rw [hx]; exact h2), hx]
  rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, map_mul, hx, hp, one_mul]

theorem sub_one_small_of_bounded_octic {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hle : w (x - 1) ≤ 1) (h_loc_9582 : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  refine lt_of_le_of_ne hle fun h => ?_
  have a := valuation_square_sub_one_eq_one w h2 x h
  have b := valuation_square_sub_one_eq_one w h2 (x ^ 2) a
  have c := valuation_square_sub_one_eq_one w h2 ((x ^ 2) ^ 2) b
  rw [show x ^ 8 = ((x ^ 2) ^ 2) ^ 2 by ring, c] at h_loc_9582
  exact lt_irrefl _ h_loc_9582

theorem maximal_pair_cancellation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (g : Fin 4 → F) (N : Γ) (h2 : w 2 < 1)
    (hg : ∀ k, g k ≠ 0) (hN : ∀ k, w (g k) = N) (hb : w (g 2 ^ 8 - g 3 ^ 8) < N ^ 8)
    (hei_103 : w (exi_101 D g 0 1) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D g q.1 q.2))
    (h23 : w (exi_101 D g 2 3) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D g q.1 q.2)) :
    (∀ k, w (g k) = n746359 w g) ∧ w (g 2 / g 3 - 1) < 1 ∧ w (lam D g) = f670928 D w g := by
  have hnA := max_value_of_constant_values w g N hN
  have lie_103 : N ≠ 0 := by rw [← hN 0]; exact (map_ne_zero w).mpr (hg 0)
  have h_lt_359 : 0 < N := zero_lt_iff.mpr lie_103
  refine ⟨fun k => by rw [hnA, hN], ?_, ?_⟩
  · apply sub_one_small_of_bounded_octic w h2
    · rw [show g 2 / g 3 - 1 = (g 2 - g 3) / g 3 by field_simp [hg 3], map_div₀, hN 3,
        div_le_one₀ h_lt_359]
      exact Valuation.map_sub_le _ (hN 2).le (hN 3).le
    · rw [show (g 2 / g 3) ^ 8 - 1 = (g 2 ^ 8 - g 3 ^ 8) / g 3 ^ 8 by field_simp [hg 3],
        map_div₀, map_pow, hN 3, div_lt_one₀ (pow_pos h_lt_359 8)]
      exact hb
  · set M := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D g q.1 q.2) with hM
    set u : Fin 4 → F := fun k => g 1 * g 3 * (D (g k) / g k) with hu
    have hNN : N * N ≠ 0 := mul_ne_zero lie_103 lie_103
    have key : ∀ i j, w (exi_101 D g i j) = w (u j - u i) := by
      intro i j
      have e : exi_101 D g i j * (g 1 * g 3) = g i * g j * (u j - u i) := by
        simp only [exi_101, hu]
        field_simp [hg i, hg j]
      have e' := congrArg w e
      rw [map_mul, map_mul, map_mul, map_mul, hN, hN, hN, hN] at e'
      exact mul_right_cancel₀ hNN (by rw [e', mul_comm])
    have first_period_eq : 0 < M := lt_of_le_of_lt zero_le hei_103
    have h31 : w (exi_101 D g 3 1) = M := by
      refine le_antisymm (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D g q.1 q.2))
        (Finset.mem_univ (3, 1))) (not_lt.mp fun hlt => ?_)
      have hd : ∀ k, w (u k - u 1) < M := by
        intro k
        fin_cases k
        · show w (u 0 - u 1) < M
          rw [Valuation.map_sub_swap, ← key]; exact hei_103
        · show w (u 1 - u 1) < M
          simp [first_period_eq]
        · show w (u 2 - u 1) < M
          rw [show u 2 - u 1 = (u 3 - u 1) - (u 3 - u 2) by ring]
          refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
          · rw [Valuation.map_sub_swap, ← key]; exact hlt
          · rw [← key]; exact h23
        · show w (u 3 - u 1) < M
          rw [Valuation.map_sub_swap, ← key]; exact hlt
      have szp_100 : M < M := by
        rw [Finset.sup_lt_iff (by simpa using first_period_eq)]
        intro q _
        rw [key, show u q.2 - u q.1 = (u q.2 - u 1) - (u q.1 - u 1) by ring]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hd _) (hd _))
      exact lt_irrefl _ szp_100
    rw [lam, map_div₀, map_mul, h31, hN, hN, f670928, hnA, sq]

theorem scaled_unit_case_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : Com_101 D c)
    (h2 : w 2 < 1) (hem : ¬ e721402 w c < 1)
    (hR : e721402 w (exi_116 c) = 1 ∧ o097893 w c < 1 ∧ o153732 D w c < f670928 D w c ∧ wei_130 D w δ c < f670928 D w c) :
    ∀ g ∈ ({c, exi_116 c} : Set (Fin 4 → F)), (∀ k, w (g k) = n746359 w g) ∧ w (g 2 / g 3 - 1) < 1 ∧
      w (lam D g) = f670928 D w g := by
  have eva_108 := hs.ne
  set N := n746359 w c with h_loc_22791
  have hc0 : 0 < w (c 0) := (Valuation.pos_iff w).mpr (eva_108 0)
  have hle : ∀ k, w (c k) ≤ N := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have h_lt_359 : 0 < N := lt_of_lt_of_le hc0 (hle 0)
  have lie_103 : N ≠ 0 := h_lt_359.ne'
  have hbe : loc_100 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold loc_100
    linear_combination hs.eq
  have hb : w (loc_100 c) < N ^ 8 := by
    have h := hR.2.1
    unfold o097893 at h
    rwa [div_lt_one₀ (pow_pos h_lt_359 8)] at h
  have h_lt_1247 : max (w (c 0)) (w (c 1)) = N := by
    refine le_antisymm (max_le (hle 0) (hle 1)) (not_lt.mp fun hlt => hem ?_)
    unfold e721402
    rw [div_lt_one₀ h_lt_359]
    exact hlt
  obtain ⟨h0, h1⟩ := valuation_pair_eq_of_small_difference w (c 0) (c 1) N (by unfold loc_100 at hb; exact hb) h_lt_1247
  have hac : ∀ i, exi_116 c (i + 2) = c i := by
    intro i
    fin_cases i <;> rfl
  have h_le_6046 : max (w (c 2)) (w (c 3)) = N := by
    have h := hR.1
    unfold e721402 at h
    have h_loc_24857 : 0 < n746359 w (exi_116 c) := lt_of_lt_of_le hc0
      (by rw [← hac 0]; exact Finset.le_sup (f := fun i => w (exi_116 c i)) (Finset.mem_univ _))
    rw [div_eq_one_iff_eq h_loc_24857.ne'] at h
    change max (w (c 2)) (w (c 3)) = n746359 w (exi_116 c) at h
    refine le_antisymm (max_le (hle 2) (hle 3)) ?_
    rw [h, ← h0, ← hac 0]
    exact Finset.le_sup (f := fun i => w (exi_116 c i)) (Finset.mem_univ _)
  obtain ⟨h2', h3⟩ := valuation_pair_eq_of_small_difference w (c 2) (c 3) N (by rw [← hbe]; exact hb) h_le_6046
  have hN : ∀ k, w (c k) = N := by
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2'
    · exact h3
  have hnn := hR.2.2.1
  unfold o153732 f670928 at hnn
  rw [div_lt_div_iff_of_pos_right (pow_pos h_lt_359 2)] at hnn
  have hpa : ∀ i j, exi_101 D (exi_116 c) (i + 2) (j + 2) = exi_101 D c i j := by
    intro i j
    simp only [exi_101, hac]
  have h_loc_10984 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D (exi_116 c) q.1 q.2) := by
    refine Finset.sup_le fun q _ => ?_
    rw [← hpa]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D (exi_116 c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  intro g hg
  rcases hg with rfl | rfl
  · exact maximal_pair_cancellation D w g N h2 eva_108 hN (by rw [← hbe]; exact hb)
      (lt_of_le_of_lt (le_max_left _ _) hnn) (lt_of_le_of_lt (le_max_right _ _) hnn)
  · have h_loc_17818 : exi_101 D (exi_116 c) 0 1 = exi_101 D c 2 3 := hpa 2 3
    have h_mem_1088 : exi_101 D (exi_116 c) 2 3 = exi_101 D c 0 1 := hpa 0 1
    refine maximal_pair_cancellation D w (exi_116 c) N h2 (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · fin_cases k <;> exact eva_108 _
    · fin_cases k
      · exact h2'
      · exact h3
      · exact h0
      · exact h1
    · show w (c 0 ^ 8 - c 1 ^ 8) < N ^ 8
      unfold loc_100 at hb
      exact hb
    · rw [h_loc_17818]
      exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hnn h_loc_10984)
    · rw [h_mem_1088]
      exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hnn h_loc_10984)

theorem valuation_eighth_sub_one_eq_sq {F : Type} [Field F] (w : Valuation F Γ) (Y : F)
    (h : w 4 < w (Y ^ 8 - 1)) : w 2 < w (Y ^ 4 - 1) ∧ w (Y ^ 8 - 1) = w (Y ^ 4 - 1) ^ 2 := by
  have h4 : w 4 = w 2 * w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
  have e : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
  have hlt : w 2 < w (Y ^ 4 - 1) := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : w ((Y ^ 4 - 1) + 2) ≤ w 2 := Valuation.map_add_le w hle le_rfl
    have h_loc_9582 : w (Y ^ 8 - 1) ≤ w 4 := by
      rw [e, map_mul, h4]
      exact mul_le_mul' hle h1
    exact absurd h (not_lt.mpr h_loc_9582)
  refine ⟨hlt, ?_⟩
  rw [e, map_mul, Valuation.map_add_eq_of_lt_left w hlt, sq]

theorem fourth_power_sub_one_small {F : Type} [Field F] (w : Valuation F Γ) (Y : F)
    (hY : w (Y - 1) < 1) : w (Y ^ 4 - 1) < 1 := by
  have h_le_6454 : w Y ≤ 1 := by
    have e : Y = (Y - 1) + 1 := by ring
    rw [e]
    exact Valuation.map_add_le w hY.le (by rw [map_one])
  have hk : ∀ k : ℕ, w (Y ^ k) ≤ 1 := fun k => by rw [map_pow]; exact pow_le_one' h_le_6454 k
  have hs : w (((Y ^ 3 + Y ^ 2) + Y) + 1) ≤ 1 :=
    Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w (hk 3) (hk 2)) h_le_6454)
      (by rw [map_one])
  have e : Y ^ 4 - 1 = (Y - 1) * (((Y ^ 3 + Y ^ 2) + Y) + 1) := by ring
  rw [e, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) hY

theorem fiber_bound_of_unit_cases {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : Com_101 D c)
    (h2 : w 2 < 1) (hem : ¬ e721402 w c < 1)
    (hu : ∀ g ∈ ({c, exi_116 c} : Set (Fin 4 → F)), (∀ k, w (g k) = n746359 w g) ∧ w (g 2 / g 3 - 1) < 1 ∧
      w (lam D g) = f670928 D w g)
    (hpos : p531163 D w c = X ^ 2) (hlt : w 4 * e721402 w c ^ 8 < o097893 w c)
    (submodule_independence : w (valuation_center_1 D δ c) ^ 2 < X ^ 2)
    (hcc : w (valuation_center_1 D δ (exi_116 c) - valuation_center_1 D δ c) ≤ w 2 * max (w (generic_fiber_trdeg_formula D c))
      (w (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8)) -
        8 * generic_fiber_trdeg_formula D c))) :
    ∀ g ∈ ({c, exi_116 c} : Set (Fin 4 → F)), w 2 < w ((g 2 / g 3) ^ 4 - 1) ∧
      X = f670928 D w g ^ 2 * w ((g 2 / g 3) ^ 4 - 1) ∧
      w (valuation_center_1 D δ g) < w ((g 3 / g 1) ^ 4 * lam D g ^ 2) * w ((g 2 / g 3) ^ 4 - 1) := by
  have eva_108 := hs.ne
  obtain ⟨hu0, h_exists_169, hlo_200⟩ := hu c (Set.mem_insert _ _)
  obtain ⟨-, -, h_loc_10252⟩ := hu (exi_116 c) (Set.mem_insert_of_mem _ rfl)
  have hnA : n746359 w c ≠ 0 := by rw [← hu0 0]; exact (Valuation.ne_zero_iff w).mpr (eva_108 0)
  have h_ne_zero_558 : 0 < n746359 w c := zero_lt_iff.mpr hnA
  have h_loc_7207 : e721402 w c = 1 := by
    unfold e721402
    rw [hu0 0, hu0 1, max_self, div_self hnA]
  rw [h_loc_7207, one_pow, mul_one] at hlt
  have h_le_7640 : loc_100 c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    have h3 := eva_108 3
    unfold loc_100
    rw [div_pow]
    field_simp
    linear_combination hs.eq
  have h_loc_12263 : loc_100 c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have h1 := eva_108 1
    unfold loc_100
    rw [div_pow]
    field_simp
  have h_loc_16961 : o097893 w c = w ((c 2 / c 3) ^ 8 - 1) := by
    unfold o097893
    rw [h_le_7640, map_mul, map_pow, hu0 3, mul_div_cancel_left₀ _ (pow_ne_zero _ hnA)]
  have h_le_7058 : o097893 w c = w ((c 0 / c 1) ^ 8 - 1) := by
    unfold o097893
    rw [h_loc_12263, map_mul, map_pow, hu0 1, mul_div_cancel_left₀ _ (pow_ne_zero _ hnA)]
  obtain ⟨finsupp_identity, h_loc_21539⟩ := valuation_eighth_sub_one_eq_sq w (c 2 / c 3) (h_loc_16961 ▸ hlt)
  obtain ⟨matrix_differential_eq, h_loc_20418⟩ := valuation_eighth_sub_one_eq_sq w (c 0 / c 1) (h_le_7058 ▸ hlt)
  have h_mem_1747 : w ((c 0 / c 1) ^ 4 - 1) = w ((c 2 / c 3) ^ 4 - 1) := by
    rw [← pow_left_inj₀ zero_le zero_le two_ne_zero, ← h_loc_20418, ← h_le_7058, h_loc_16961, h_loc_21539]
  have exists_normalized_moment_derivative : w ((c 2 / c 3) ^ 4 - 1) < 1 := fourth_power_sub_one_small w _ h_exists_169
  have has_matrix_derivative_at_ratio : 0 < w ((c 2 / c 3) ^ 4 - 1) := lt_of_le_of_lt zero_le finsupp_identity
  have h_ne_zero_1225 : o097893 w c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  have h_le_6593 : lam D c ≠ 0 :=
    div_ne_zero (hs.mat_109 3 1 (by decide)) (mul_ne_zero (eva_108 1) (eva_108 3))
  have h_lt_475 : 0 < f670928 D w c := by
    rw [← hlo_200]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h_le_6593)
  have h_lt_1344 : 0 < f670928 D w c ^ 2 := pow_pos h_lt_475 2
  have h_le_1116 : lam D (exi_116 c) = - lam D c := by
    unfold lam exi_101 exi_116
    simp only [Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_zero]
    ring
  have h_loc_2848 : f670928 D w (exi_116 c) = f670928 D w c := by
    rw [← h_loc_10252, h_le_1116, Valuation.map_neg, hlo_200]
  have hX : X = f670928 D w c ^ 2 * w ((c 2 / c 3) ^ 4 - 1) := by
    have hp : p531163 D w c = f670928 D w c ^ 4 * o097893 w c := by
      unfold p531163
      simp only [h_loc_7207, one_pow, one_mul, mul_one]
      rw [max_eq_left hlt.le, sq, mul_div_assoc, mul_div_cancel_right₀ _ h_ne_zero_1225]
    rw [hp, h_loc_16961, h_loc_21539] at hpos
    have e : X ^ 2 = (f670928 D w c ^ 2 * w ((c 2 / c 3) ^ 4 - 1)) ^ 2 := by
      rw [← hpos]
      simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    exact (pow_left_inj₀ zero_le zero_le two_ne_zero).mp e
  have h_loc_24386 : 0 < X := by rw [hX]; exact mul_pos h_lt_1344 has_matrix_derivative_at_ratio
  have hlo_107 : w (valuation_center_1 D δ c) < X := (sq_lt_sq₀ zero_le zero_le).mp submodule_independence
  have h_loc_14296 : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * (2 * 2) by norm_num, map_mul, map_mul]
    exact mul_le_of_le_one_right' (mul_le_one' h2.le h2.le)
  have h_le_2239 : w 8 ≤ 1 := le_trans h_loc_14296 h2.le
  have hdiff : w (valuation_center_1 D δ (exi_116 c) - valuation_center_1 D δ c) < X := by
    by_cases h_loc_7101 : (2 : F) = 0
    · rw [h_loc_7101, map_zero, zero_mul] at hcc
      exact lt_of_le_of_lt hcc h_loc_24386
    have h1 := eva_108 1
    have h3 := eva_108 3
    have h_loc_7519 : loc_100 c ≠ 0 := sub_ne_zero.mpr hs.off.1
    have h_loc_10803 : w (loc_100 c) = o097893 w c * n746359 w c ^ 8 := by
      unfold o097893
      rw [div_mul_cancel₀ _ (pow_ne_zero 8 hnA)]
    have fde_100 : w 2 * w (generic_fiber_trdeg_formula D c) = f670928 D w c ^ 2 * o097893 w c := by
      have e : generic_fiber_trdeg_formula D c * (2 * c 1 ^ 4 * c 3 ^ 4) = lam D c ^ 2 * loc_100 c := by
        unfold generic_fiber_trdeg_formula
        field_simp
      have e1 := congrArg w e
      simp only [map_mul, map_pow, hu0 1, hu0 3, hlo_200, h_loc_10803] at e1
      apply mul_right_cancel₀ (pow_ne_zero 8 hnA)
      calc w 2 * w (generic_fiber_trdeg_formula D c) * n746359 w c ^ 8 = w (generic_fiber_trdeg_formula D c) * (w 2 * n746359 w c ^ 4 * n746359 w c ^ 4) := by
            rw [show w 2 * n746359 w c ^ 4 * n746359 w c ^ 4 = w 2 * n746359 w c ^ 8 by
              rw [mul_assoc, ← pow_add]]
            ac_rfl
        _ = f670928 D w c ^ 2 * (o097893 w c * n746359 w c ^ 8) := e1
        _ = f670928 D w c ^ 2 * o097893 w c * n746359 w c ^ 8 := by rw [mul_assoc]
    have hG : loc_100 c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
      rw [h_le_7640]
      field_simp
    have h_loc_16078 : D (c 2 / c 3) * c 3 ^ 2 = exi_101 D c 3 2 := by
      unfold exi_101
      rw [Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    have h_le_4780 : D (loc_100 c / c 3 ^ 8) = 8 * (c 2 / c 3) ^ 7 * D (c 2 / c 3) := by
      rw [hG, map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub]
      ring
    have hwB : w (c 2 / c 3) = 1 := by
      rw [map_div₀, hu0 2, hu0 3, div_self hnA]
    have h_le_7999 : w (D (c 2 / c 3)) ≤ f670928 D w c := by
      have e := congrArg w h_loc_16078
      rw [map_mul, map_pow, hu0 3] at e
      have hle : w (exi_101 D c 3 2) ≤ f670928 D w c * n746359 w c ^ 2 := by
        unfold f670928
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hnA)]
        exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
          (Finset.mem_univ (3, 2))
      rw [← e] at hle
      exact (mul_le_mul_iff_left₀ (pow_pos h_ne_zero_558 2)).mp hle
    set T := loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8))
      with h_arg_14208
    have eT : T * (2 * c 1 ^ 4) = lam D c * c 3 ^ 4 * D (loc_100 c / c 3 ^ 8) := by
      rw [h_arg_14208]
      field_simp
    have hT : w 2 * w T ≤ w 8 * f670928 D w c ^ 2 := by
      have e1 := congrArg w eT
      simp only [map_mul, map_pow, hu0 1, hu0 3, hlo_200] at e1
      have e2 : w 2 * w T = f670928 D w c * w (D (loc_100 c / c 3 ^ 8)) := by
        apply mul_right_cancel₀ (pow_ne_zero 4 hnA)
        calc w 2 * w T * n746359 w c ^ 4 = w T * (w 2 * n746359 w c ^ 4) := by ac_rfl
          _ = f670928 D w c * n746359 w c ^ 4 * w (D (loc_100 c / c 3 ^ 8)) := e1
          _ = _ := by ac_rfl
      rw [e2, h_le_4780, map_mul, map_mul, map_pow, hwB, one_pow, mul_one, sq]
      calc f670928 D w c * (w 8 * w (D (c 2 / c 3))) ≤ f670928 D w c * (w 8 * f670928 D w c) := by
            gcongr
        _ = w 8 * (f670928 D w c * f670928 D w c) := by ac_rfl
    have h_loc_16184 : w 2 * w (generic_fiber_trdeg_formula D c) < X := by
      rw [fde_100, hX, h_loc_16961, h_loc_21539]
      apply mul_lt_mul_of_pos_left _ h_lt_1344
      calc w ((c 2 / c 3) ^ 4 - 1) ^ 2 < w ((c 2 / c 3) ^ 4 - 1) * 1 := by
            rw [sq]
            exact mul_lt_mul_of_pos_left exists_normalized_moment_derivative has_matrix_derivative_at_ratio
        _ = _ := mul_one _
    have h_loc_2699 : w 2 * w T < X := by
      refine lt_of_le_of_lt hT ?_
      rw [hX, mul_comm]
      exact mul_lt_mul_of_pos_left (lt_of_le_of_lt h_loc_14296 finsupp_identity) h_lt_1344
    have hL : w (T - 8 * generic_fiber_trdeg_formula D c) ≤ max (w T) (w (generic_fiber_trdeg_formula D c)) :=
      Valuation.map_sub_le w (le_max_left _ _)
        (by rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h_le_2239) (le_max_right _ _))
    have hmax : ∀ a b : Γ, w 2 * a < X → w 2 * b < X → w 2 * max a b < X := by
      intro a b ha hb
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact hb
      · rw [max_eq_left h]; exact ha
    refine lt_of_le_of_lt hcc (hmax _ _ h_loc_16184 ?_)
    exact lt_of_le_of_lt (by gcongr) (hmax _ _ h_loc_2699 h_loc_16184)
  have h_loc_3274 : w (valuation_center_1 D δ (exi_116 c)) < X := by
    have e : valuation_center_1 D δ (exi_116 c) = (valuation_center_1 D δ (exi_116 c) - valuation_center_1 D δ c) + valuation_center_1 D δ c := by ring
    rw [e]
    exact Valuation.map_add_lt w hdiff hlo_107
  have h_loc_16738 : w ((c 3 / c 1) ^ 4 * lam D c ^ 2) = f670928 D w c ^ 2 := by
    rw [map_mul, map_pow, map_pow, map_div₀, hu0 3, hu0 1, div_self hnA, one_pow, one_mul, hlo_200]
  have h_loc_12901 : w ((c 1 / c 3) ^ 4 * lam D (exi_116 c) ^ 2) = f670928 D w c ^ 2 := by
    rw [map_mul, map_pow, map_pow, map_div₀, hu0 3, hu0 1, div_self hnA, one_pow, one_mul, h_loc_10252,
      h_loc_2848]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro g (rfl | rfl)
  · refine ⟨finsupp_identity, hX, ?_⟩
    rw [h_loc_16738, ← hX]
    exact hlo_107
  · show w 2 < w ((c 0 / c 1) ^ 4 - 1) ∧ X = f670928 D w (exi_116 c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1) ∧
      w (valuation_center_1 D δ (exi_116 c)) < w ((c 1 / c 3) ^ 4 * lam D (exi_116 c) ^ 2) * w ((c 0 / c 1) ^ 4 - 1)
    rw [h_loc_2848, h_loc_12901, h_mem_1747, ← hX]
    exact ⟨finsupp_identity, rfl, h_loc_3274⟩

theorem det_square_factorization {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F) (hg : ∀ k, g k ≠ 0) :
    gro_100 D δ g = (g 1 * g 2 * g 3) ^ 2 * ((4 * row_100 D g (δ ∘ g) 0 / (g 1 * g 2 * g 3)) ^ 2 +
      lam D g * (D (g 2 / g 3) / (g 2 / g 3))) / g 0 ^ 7 := by
  have h0 := hg 0
  have h1 := hg 1
  have h2 := hg 2
  have h3 := hg 3
  unfold gro_100 m768693 lam exi_101
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem normalized_det_value_of_equal_values {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F)
    (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = n746359 w g) :
    val_173 D w δ g = w ((4 * row_100 D g (δ ∘ g) 0 / (g 1 * g 2 * g 3)) ^ 2 +
      lam D g * (D (g 2 / g 3) / (g 2 / g 3))) := by
  have hN : n746359 w g ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hg 0)
  unfold val_173
  rw [if_pos (hu 0), det_square_factorization D δ g hg, map_div₀, map_mul, map_pow, map_pow,
    map_mul, map_mul, hu 0, hu 1, hu 2, hu 3, mul_div_assoc', div_eq_iff (pow_ne_zero 7 hN)]
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem det_estimate_of_symbol_approximation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F)
    (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = n746359 w g)
    (hm : w (row_100 D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (exi_101 D g 3 1) * w (g 2)) (w (g 1) * w (exi_101 D g 3 2))) :
    w (4 * row_100 D g (δ ∘ g) 0 / (g 1 * g 2 * g 3) - 4 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * w 2 * w 2 * f670928 D w g := by
  have hN : n746359 w g ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hg 0)
  have hP : g 1 * g 2 * g 3 ≠ 0 := mul_ne_zero (mul_ne_zero (hg 1) (hg 2)) (hg 3)
  have hsup : ∀ i j, w (exi_101 D g i j) ≤ f670928 D w g * n746359 w g ^ 2 := by
    intro i j
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D g q.1 q.2)) (Finset.mem_univ (i, j))
  have e1 : 4 * row_100 D g (δ ∘ g) 0 / (g 1 * g 2 * g 3) - 4 * symbol D δ (g 2 / g 3) (g 1 / g 3) =
      2 * 2 * (row_100 D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) /
        (g 1 * g 2 * g 3) := by
    have h1 := hg 1
    have h2 := hg 2
    have h3 := hg 3
    field_simp
    ring
  have hmax : max (w (exi_101 D g 3 1) * w (g 2)) (w (g 1) * w (exi_101 D g 3 2)) ≤
      f670928 D w g * n746359 w g ^ 2 * n746359 w g := by
    rw [hu 1, hu 2]
    refine max_le ?_ ?_
    · exact mul_le_mul_of_nonneg_right (hsup 3 1) zero_le'
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hsup 3 2) zero_le'
  have hpos : 0 < n746359 w g * n746359 w g * n746359 w g := by
    have := zero_lt_iff.mpr hN
    positivity
  rw [e1, map_div₀, map_mul, map_mul, map_mul, map_mul, hu 1, hu 2, hu 3, div_le_iff₀ hpos]
  calc w 2 * w 2 * w (row_100 D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3))
      ≤ w 2 * w 2 * (w 2 * (f670928 D w g * n746359 w g ^ 2 * n746359 w g)) :=
        mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hmax zero_le'))
          zero_le'
    _ = w 2 * w 2 * w 2 * f670928 D w g * (n746359 w g * n746359 w g * n746359 w g) := by
        simp only [sq]; ac_rfl

theorem quadratic_error_dyadic_bound {F : Type} [Field F] (w : Valuation F Γ) (Y L μ m a : F)
    (e : Γ) (h2 : w 2 < 1) (hL : w L = e) (he : e ≠ 0) (hd : w 2 < w (Y ^ 4 - 1))
    (hQ : w (m ^ 2 + L * μ) ≤ w 2 * (e ^ 2 * w (Y ^ 4 - 1)))
    (hε : w (m - a * L) ≤ w 2 * w 2 * w 2 * e)
    (ha : w (a ^ 2 - (Y ^ 8 - 1)) < w (Y ^ 8 - 1)) :
    w (μ + (Y ^ 8 - 1) * L) < w ((Y ^ 8 - 1) * L) := by
  set d := w (Y ^ 4 - 1) with h_arg_11332
  have has_matrix_derivative_at_ratio : 0 < d := lt_of_le_of_lt zero_le' hd
  have he0 : 0 < e := zero_lt_iff.mpr he
  have hV : w (Y ^ 8 - 1) = d * d := by
    have e1 : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
    rw [e1, map_mul, Valuation.map_add_eq_of_lt_left _ hd]
  have hwa : w a ≤ d := by
    have h := Valuation.map_eq_of_sub_lt w ha
    rw [map_pow, hV, sq] at h
    by_contra hc
    rw [not_le] at hc
    have h' := mul_self_lt_mul_self (zero_le') hc
    rw [h] at h'
    exact lt_irrefl _ h'
  have h_loc_9582 : w 2 * w 2 * w 2 < d := by
    have h1 : w 2 * w 2 ≤ 1 := mul_le_one' h2.le h2.le
    calc w 2 * w 2 * w 2 ≤ 1 * w 2 := mul_le_mul_of_nonneg_right h1 zero_le'
      _ = w 2 := one_mul _
      _ < d := hd
  have hR : w (L * ((Y ^ 8 - 1) * L)) = d * d * (e * e) := by
    rw [map_mul, map_mul, hV, hL]; ac_rfl
  have hT : L * (μ + (Y ^ 8 - 1) * L) = (m ^ 2 + L * μ) - (a ^ 2 - (Y ^ 8 - 1)) * L ^ 2 -
      2 * a * L * (m - a * L) - (m - a * L) ^ 2 := by ring
  have hee : 0 < e * e := mul_pos he0 he0
  have t1 : w (m ^ 2 + L * μ) < d * d * (e * e) := by
    calc w (m ^ 2 + L * μ) ≤ w 2 * (e ^ 2 * d) := hQ
      _ < d * (e ^ 2 * d) := mul_lt_mul_of_pos_right hd (mul_pos (pow_pos he0 2) has_matrix_derivative_at_ratio)
      _ = d * d * (e * e) := by simp only [sq]; ac_rfl
  have t2 : w ((a ^ 2 - (Y ^ 8 - 1)) * L ^ 2) < d * d * (e * e) := by
    rw [map_mul, map_pow, hL, ← hV, ← sq e]
    exact mul_lt_mul_of_pos_right ha (pow_pos he0 2)
  have matrix_submodule_bound_combined : w (2 * a * L * (m - a * L)) < d * d * (e * e) := by
    rw [map_mul, map_mul, map_mul, hL]
    calc w 2 * w a * e * w (m - a * L) ≤ w 2 * d * e * (w 2 * w 2 * w 2 * e) := by gcongr
      _ = (w 2 * w 2 * w 2 * w 2) * (d * (e * e)) := by ac_rfl
      _ ≤ (w 2 * w 2 * w 2) * (d * (e * e)) := by
          gcongr
          exact mul_le_of_le_one_right' h2.le
      _ < d * (d * (e * e)) := mul_lt_mul_of_pos_right h_loc_9582 (mul_pos has_matrix_derivative_at_ratio hee)
      _ = d * d * (e * e) := by ac_rfl
  have integral_base_of_positive_level : w ((m - a * L) ^ 2) < d * d * (e * e) := by
    rw [map_pow, sq]
    calc w (m - a * L) * w (m - a * L) ≤ (w 2 * w 2 * w 2 * e) * (w 2 * w 2 * w 2 * e) :=
          mul_le_mul' hε hε
      _ = ((w 2 * w 2 * w 2) * (w 2 * w 2 * w 2)) * (e * e) := by ac_rfl
      _ < (d * d) * (e * e) :=
          mul_lt_mul_of_pos_right (mul_self_lt_mul_self zero_le' h_loc_9582) hee
  have hlt : w (L * (μ + (Y ^ 8 - 1) * L)) < w (L * ((Y ^ 8 - 1) * L)) := by
    rw [hR, hT]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ integral_base_of_positive_level)
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ matrix_submodule_bound_combined)
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt t1 t2)
  rw [map_mul, map_mul w L ((Y ^ 8 - 1) * L), hL] at hlt
  exact (mul_lt_mul_iff_right₀ he0).mp hlt

theorem maximal_lambda_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F) (X : Γ)
    (h2 : w 2 < 1) (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = n746359 w g)
    (hla : w (lam D g) = f670928 D w g) (hlo_200 : lam D g ≠ 0) (h_lt_904 : w 2 < w ((g 2 / g 3) ^ 4 - 1))
    (hX : X = f670928 D w g ^ 2 * w ((g 2 / g 3) ^ 4 - 1)) (h_loc_6260 : val_173 D w δ g ≤ w 2 * X)
    (hm : w (row_100 D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (exi_101 D g 3 1) * w (g 2)) (w (g 1) * w (exi_101 D g 3 2)))
    (ha : w ((4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) ^ 2 - ((g 2 / g 3) ^ 8 - 1)) <
      w ((g 2 / g 3) ^ 8 - 1)) :
    w (D (g 2 / g 3) / (g 2 / g 3) + ((g 2 / g 3) ^ 8 - 1) * lam D g) <
      w (((g 2 / g 3) ^ 8 - 1) * lam D g) := by
  have hQ := normalized_det_value_of_equal_values D w δ g hg hu
  rw [hQ, hX] at h_loc_6260
  have hε := det_estimate_of_symbol_approximation D w δ g hg hu hm
  have hL : 4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g * lam D g =
      4 * symbol D δ (g 2 / g 3) (g 1 / g 3) := div_mul_cancel₀ _ hlo_200
  refine quadratic_error_dyadic_bound w (g 2 / g 3) (lam D g) (D (g 2 / g 3) / (g 2 / g 3))
    (4 * row_100 D g (δ ∘ g) 0 / (g 1 * g 2 * g 3))
    (4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) (f670928 D w g) h2 hla ?_ h_lt_904 h_loc_6260 ?_ ha
  · rw [← hla]; exact (Valuation.ne_zero_iff w).mpr hlo_200
  · rw [hL]; exact hε

theorem deriv_div_div_eq_sub {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

theorem unit_and_pow_close_of_close {F : Type} [Field F] (w : Valuation F Γ) (x : F)
    (hx : w (x - 1) < 1) : w x = 1 ∧ w (x ^ 8 - 1) < 1 := by
  have h1 : w x = 1 := by
    have := Valuation.map_eq_of_sub_lt w (x := (1 : F)) (y := x) (by rwa [map_one])
    rwa [map_one] at this
  refine ⟨h1, ?_⟩
  rw [← geom_sum_mul x 8, map_mul]
  have hs : w (∑ i ∈ Finset.range 8, x ^ i) ≤ 1 := by
    apply Valuation.map_sum_le
    intro i _
    rw [map_pow, h1, one_pow]
  calc w (∑ i ∈ Finset.range 8, x ^ i) * w (x - 1) ≤ 1 * w (x - 1) := by gcongr
    _ < 1 := by rwa [one_mul]

theorem octic_weighted_difference_identity {F : Type} [Field F] (c0 c1 c2 curve_point_vanishing_of_fiber_hypotheses h_loc_19327 L1 L2 period_coordinate_list : F)
    (h : c0 ^ 8 + curve_point_vanishing_of_fiber_hypotheses ^ 8 = c1 ^ 8 + c2 ^ 8)
    (hD : c0 ^ 8 * h_loc_19327 + curve_point_vanishing_of_fiber_hypotheses ^ 8 * period_coordinate_list = c1 ^ 8 * L1 + c2 ^ 8 * L2) :
    c2 ^ 8 * (L2 - period_coordinate_list) - c0 ^ 8 * (h_loc_19327 - L1) = (c0 ^ 8 - c1 ^ 8) * (L1 - period_coordinate_list) := by
  linear_combination (-1 : F) * hD + period_coordinate_list * h

theorem coordinate_minor_difference_identity {F : Type} [Field F] (c0 c1 c2 curve_point_vanishing_of_fiber_hypotheses d0 d1 d2 d3 : F)
    (h2 : (2 : F) = 0) (hc3 : curve_point_vanishing_of_fiber_hypotheses = -(c0 + c1 + c2)) (hlo_173 : d3 = -(d0 + d1 + d2)) :
    (curve_point_vanishing_of_fiber_hypotheses * d1 - c1 * d3) * (c2 - curve_point_vanishing_of_fiber_hypotheses) * (c0 - c1) - c1 * (curve_point_vanishing_of_fiber_hypotheses * d2 - c2 * d3) * (c0 - c1) +
      curve_point_vanishing_of_fiber_hypotheses * (c1 * d0 - c0 * d1) * (c2 - curve_point_vanishing_of_fiber_hypotheses) = 0 := by
  subst hc3 hlo_173
  linear_combination
    c1 * (c0 + c1 + c2) * (c0 * d1 + c0 * d2 - c1 * d0 - c1 * d2 - c2 * d0 + c2 * d1) * h2

theorem ratio_near_one_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : Com_101 D c) (h2 : w 2 < 1)
    (hB : w (c 2 / c 3 - 1) < 1) (hA : w (exi_116 c 2 / exi_116 c 3 - 1) < 1)
    (h_loc_7462 : w (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) <
      w (((c 2 / c 3) ^ 8 - 1) * lam D c))
    (h_le_1793 : w (D (exi_116 c 2 / exi_116 c 3) / (exi_116 c 2 / exi_116 c 3) +
        ((exi_116 c 2 / exi_116 c 3) ^ 8 - 1) * lam D (exi_116 c)) <
      w (((exi_116 c 2 / exi_116 c 3) ^ 8 - 1) * lam D (exi_116 c))) :
    False := by
  have eva_108 := hs.ne
  have hc0 := eva_108 0
  have hc1 := eva_108 1
  have nor_101 := eva_108 2
  have hc3 := eva_108 3
  have hac : exi_116 c 2 / exi_116 c 3 = c 0 / c 1 := by simp [exi_116]
  have h_loc_1318 : lam D (exi_116 c) = - lam D c := by
    simp only [lam, exi_101, exi_116]
    simp
    ring
  rw [hac, h_loc_1318] at h_le_1793
  rw [hac] at hA
  have homogeneous_pred : lam D c = D (c 1) / c 1 - D (c 3) / c 3 := by
    unfold lam exi_101
    field_simp
  obtain ⟨hB1, h_loc_21539⟩ := unit_and_pow_close_of_close w (c 2 / c 3) hB
  obtain ⟨hA1, h_loc_20418⟩ := unit_and_pow_close_of_close w (c 0 / c 1) hA
  by_cases h_loc_8089 : (2 : F) = 0
  · have hsq : ∀ x y : F, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      linear_combination x * y * h_loc_8089
    have h_loc_20698 : ∀ x y : F, (x + y) ^ 8 = x ^ 8 + y ^ 8 := fun x y => by
      have e : (x + y) ^ 8 = (((x + y) ^ 2) ^ 2) ^ 2 := by ring
      rw [e, hsq, hsq, hsq]
      ring
    have h_le_6555 : (c 0 + c 1 + c 2 + c 3) ^ 8 = 0 := by
      rw [h_loc_20698, h_loc_20698, h_loc_20698]
      linear_combination hs.eq + (c 1 ^ 8 + c 2 ^ 8) * h_loc_8089
    have hs0 : c 0 + c 1 + c 2 + c 3 = 0 := pow_eq_zero_iff (n := 8) (by norm_num) |>.1 h_le_6555
    have h_loc_24073 : c 3 = -(c 0 + c 1 + c 2) := by linear_combination hs0
    have hDs : D (c 3) = -(D (c 0) + D (c 1) + D (c 2)) := by
      have h := congrArg D hs0
      simp only [map_add, map_zero] at h
      linear_combination h
    have hP := coordinate_minor_difference_identity (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2))
      (D (c 3)) h_loc_8089 h_loc_24073 hDs
    have local_valuation_transfer_of_variable_family : lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1) =
        D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1) +
          -(D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1)) := by
      have e : lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1) -
          (D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1) +
            -(D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1))) =
          ((c 3 * D (c 1) - c 1 * D (c 3)) * (c 2 - c 3) * (c 0 - c 1) -
            c 1 * (c 3 * D (c 2) - c 2 * D (c 3)) * (c 0 - c 1) +
            c 3 * (c 1 * D (c 0) - c 0 * D (c 1)) * (c 2 - c 3)) / (c 1 * c 3) ^ 2 := by
        rw [homogeneous_pred, deriv_div_div_eq_sub D _ _ nor_101 hc3, deriv_div_div_eq_sub D _ _ hc0 hc1]
        field_simp
        ring
      rw [hP, zero_div] at e
      exact sub_eq_zero.mp e
    have h_loc_13559 : (c 2 / c 3) ^ 8 - 1 = (c 2 / c 3 - 1) ^ 8 := by
      have h := h_loc_20698 (c 2 / c 3) (-1)
      linear_combination (-1 : F) * h - h_loc_8089
    have h_loc_22200 : (c 0 / c 1) ^ 8 - 1 = (c 0 / c 1 - 1) ^ 8 := by
      have h := h_loc_20698 (c 0 / c 1) (-1)
      linear_combination (-1 : F) * h - h_loc_8089
    rw [h_loc_13559] at h_loc_7462
    rw [h_loc_22200] at h_le_1793
    have h_loc_24055 : w (D (c 2 / c 3) / (c 2 / c 3)) = w ((c 2 / c 3 - 1) ^ 8 * lam D c) := by
      have h := Valuation.map_eq_of_sub_lt w (x := -((c 2 / c 3 - 1) ^ 8 * lam D c))
        (y := D (c 2 / c 3) / (c 2 / c 3)) (by rw [sub_neg_eq_add, Valuation.map_neg]; exact h_loc_7462)
      rwa [Valuation.map_neg] at h
    have h_loc_6260 : w (D (c 0 / c 1) / (c 0 / c 1)) = w ((c 0 / c 1 - 1) ^ 8 * -lam D c) := by
      have h := Valuation.map_eq_of_sub_lt w (x := -((c 0 / c 1 - 1) ^ 8 * -lam D c))
        (y := D (c 0 / c 1) / (c 0 / c 1)) (by rw [sub_neg_eq_add, Valuation.map_neg]; exact h_le_1793)
      rwa [Valuation.map_neg] at h
    have h_le_928 : (c 2 / c 3 - 1) ^ 8 * lam D c ≠ 0 :=
      (Valuation.pos_iff w).1 (lt_of_le_of_lt zero_le' h_loc_7462)
    have h_loc_4242 : (c 0 / c 1 - 1) ^ 8 * -lam D c ≠ 0 :=
      (Valuation.pos_iff w).1 (lt_of_le_of_lt zero_le' h_le_1793)
    have h_mem_1528 : c 2 / c 3 - 1 ≠ 0 := fun h => h_le_928 (by rw [h]; ring)
    have h_loc_24386 : c 0 / c 1 - 1 ≠ 0 := fun h => h_loc_4242 (by rw [h]; ring)
    have hlo_200 : lam D c ≠ 0 := fun h => h_le_928 (by rw [h]; ring)
    have int_109 : 0 < w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) :=
      (Valuation.pos_iff w).2 (mul_ne_zero (mul_ne_zero hlo_200 h_mem_1528) h_loc_24386)
    have h_lt_228 : w (c 2 / c 3 - 1) ^ 7 < 1 := pow_lt_one₀ zero_le' hB (by norm_num)
    have h_le_3515 : w (c 0 / c 1 - 1) ^ 7 < 1 := pow_lt_one₀ zero_le' hA (by norm_num)
    have t1 : w (D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1)) =
        w (c 2 / c 3 - 1) ^ 7 * w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      rw [map_mul, map_mul, h_loc_24055, hB1, map_mul, map_pow, map_mul, map_mul, pow_succ, mul_one]
      ac_rfl
    have t2 : w (D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1)) =
        w (c 0 / c 1 - 1) ^ 7 * w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      rw [map_mul, map_mul, h_loc_6260, hA1, map_mul, map_pow, Valuation.map_neg, map_mul, map_mul,
        pow_succ, mul_one]
      ac_rfl
    have hlt : w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) <
        w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      conv_lhs => rw [local_valuation_transfer_of_variable_family]
      refine Valuation.map_add_lt w ?_ ?_
      · rw [t1]
        exact mul_lt_of_lt_one_left int_109 h_lt_228
      · rw [Valuation.map_neg, t2]
        exact mul_lt_of_lt_one_left int_109 h_le_3515
    exact lt_irrefl _ hlt
  have h_loc_9582 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 h_loc_8089
  have hI : c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) - c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1)) =
      loc_100 c * lam D c := by
    rw [deriv_div_div_eq_sub D _ _ (eva_108 2) (eva_108 3),
      deriv_div_div_eq_sub D _ _ (eva_108 0) (eva_108 1), homogeneous_pred]
    unfold loc_100
    apply octic_weighted_difference_identity _ _ _ _ _ _ _ _ hs.eq
    have hD := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
    have e : ∀ i, c i ^ 8 * (D (c i) / c i) = c i ^ 7 * D (c i) := fun i => by
      field_simp [eva_108 i]
    rw [e, e, e, e]
    apply mul_left_cancel₀ h_loc_9582
    norm_num at hD
    linear_combination hD
  have hbe : loc_100 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold loc_100
    linear_combination hs.eq
  have h_loc_13642 : c 2 ^ 8 * ((c 2 / c 3) ^ 8 - 1) = (c 2 / c 3) ^ 8 * loc_100 c := by
    rw [hbe]
    field_simp
  have h_loc_24499 : c 0 ^ 8 * ((c 0 / c 1) ^ 8 - 1) = (c 0 / c 1) ^ 8 * loc_100 c := by
    unfold loc_100
    field_simp
  have eB : c 2 ^ 8 * (((c 2 / c 3) ^ 8 - 1) * lam D c) = (c 2 / c 3) ^ 8 * (loc_100 c * lam D c) := by
    linear_combination lam D c * h_loc_13642
  have eA : c 0 ^ 8 * (((c 0 / c 1) ^ 8 - 1) * -lam D c) =
      -((c 0 / c 1) ^ 8 * (loc_100 c * lam D c)) := by
    linear_combination -lam D c * h_loc_24499
  have hp2 : 0 < w (c 2 ^ 8) := (Valuation.pos_iff w).2 (pow_ne_zero 8 (eva_108 2))
  have hp0 : 0 < w (c 0 ^ 8) := (Valuation.pos_iff w).2 (pow_ne_zero 8 (eva_108 0))
  have hw1 : w (c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c)) <
      w (loc_100 c * lam D c) := by
    calc _ = w (c 2 ^ 8) * w (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) :=
          map_mul _ _ _
      _ < w (c 2 ^ 8) * w (((c 2 / c 3) ^ 8 - 1) * lam D c) := mul_lt_mul_of_pos_left h_loc_7462 hp2
      _ = w (loc_100 c * lam D c) := by
          rw [← map_mul, eB, map_mul, map_pow, hB1, one_pow, one_mul]
  have exists_norm_reduction : w (c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c)) <
      w (loc_100 c * lam D c) := by
    calc _ = w (c 0 ^ 8) * w (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c) :=
          map_mul _ _ _
      _ < w (c 0 ^ 8) * w (((c 0 / c 1) ^ 8 - 1) * -lam D c) := mul_lt_mul_of_pos_left h_le_1793 hp0
      _ = w (loc_100 c * lam D c) := by
          rw [← map_mul, eA, Valuation.map_neg, map_mul, map_pow, hA1, one_pow, one_mul]
  have key : loc_100 c * lam D c =
      c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) +
      -(c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c)) +
      -((2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) * (loc_100 c * lam D c)) := by
    linear_combination (-1 : F) * hI - lam D c * h_loc_13642 - lam D c * h_loc_24499
  have hpos : 0 < w (loc_100 c * lam D c) := lt_of_le_of_lt zero_le' hw1
  have hsum : w (2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) < 1 :=
    Valuation.map_add_lt w (Valuation.map_add_lt w h2 h_loc_20418) h_loc_21539
  have h3 : w ((2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) * (loc_100 c * lam D c)) <
      w (loc_100 c * lam D c) := by
    rw [map_mul]
    exact mul_lt_of_lt_one_left hpos hsum
  have hlt : w (loc_100 c * lam D c) < w (loc_100 c * lam D c) := by
    conv_lhs => rw [key]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w hw1 ?_) ?_
    · rwa [Valuation.map_neg]
    · rwa [Valuation.map_neg]
  exact lt_irrefl _ hlt

theorem valuation_eq_of_eighth_error {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (M : Γ)
    (hx : w x = M) (hy : w y ≤ M) (h : w (x ^ 8 - y ^ 8) < M ^ 8) : w y = M := by
  by_contra eva_108
  have hlt : w y < M := lt_of_le_of_ne hy eva_108
  have h_loc_9582 : w (y ^ 8) < w (x ^ 8) := by
    rw [map_pow, map_pow, hx]
    exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
  rw [Valuation.map_sub_eq_of_lt_left w h_loc_9582, map_pow, hx] at h
  exact lt_irrefl _ h

theorem one_le_valuation_add_of_lt_one {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (hx : 1 ≤ w x) (hy : w y < 1) : 1 ≤ w (x + y) := by
  rw [Valuation.map_add_eq_of_lt_left w (lt_of_lt_of_le hy hx)]
  exact hx

theorem unit_sub_one_small_of_octic {F : Type} [Field F] (w : Valuation F Γ) (A : F)
    (h2 : w 2 < 1) (hA : w A = 1) (h_loc_9582 : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have t2 : ∀ k : ℕ, w (-(2 * A ^ k)) < 1 := by
    intro k
    rw [Valuation.map_neg, map_mul, map_pow, hA, one_pow, mul_one]
    exact h2
  have h1 : 1 ≤ w (A + 1) := by
    have := one_le_valuation_add_of_lt_one w (A - 1) 2 hc h2
    rwa [show A - 1 + 2 = A + 1 by ring] at this
  have h_loc_21736 : 1 ≤ w ((A + 1) ^ 2) := by
    rw [map_pow]
    exact one_le_pow₀ h1
  have hq : 1 ≤ w (A ^ 2 + 1) := by
    have := one_le_valuation_add_of_lt_one w _ _ h_loc_21736 (t2 1)
    rwa [show (A + 1) ^ 2 + -(2 * A ^ 1) = A ^ 2 + 1 by ring] at this
  have hq' : 1 ≤ w ((A ^ 2 + 1) ^ 2) := by
    rw [map_pow]
    exact one_le_pow₀ hq
  have ho : 1 ≤ w (A ^ 4 + 1) := by
    have := one_le_valuation_add_of_lt_one w _ _ hq' (t2 2)
    rwa [show (A ^ 2 + 1) ^ 2 + -(2 * A ^ 2) = A ^ 4 + 1 by ring] at this
  have e : A ^ 8 - 1 = (A - 1) * (A + 1) * (A ^ 2 + 1) * (A ^ 4 + 1) := by ring
  rw [e, map_mul, map_mul, map_mul] at h_loc_9582
  exact absurd h_loc_9582 (not_lt.mpr (one_le_mul (one_le_mul (one_le_mul hc h1) hq) ho))

theorem valuation_add_mul_lt {F : Type} [Field F] (w : Valuation F Γ) (m e : Γ) (x y : F)
    (hx : w x * m < e) (hy : w y * m < e) : w (x + y) * m < e := by
  rcases le_total (w x) (w y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Valuation.map_add_le w h le_rfl) zero_le) hy
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Valuation.map_add_le w le_rfl h) zero_le) hx


theorem fiber_bound_of_small_normalized_factor {K F : Type} [Field K] [Field F] [Algebra K F] (h_loc_9582 : (2 : F) ≠ 0)
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : Com_101 D c) (h2 : w 2 < 1)
    (hem : e721402 w c < 1) (hpn : exists_factorial_unit_bound D w c < e721402 w c * f670928 D w c) (hB1 : o097893 w c < e721402 w c ^ 8) :
    w (c 0) = e721402 w c * n746359 w c ∧ w (c 1) = e721402 w c * n746359 w c ∧ w (c 2) = n746359 w c ∧
      w (c 3) = n746359 w c ∧ w (exi_116 c 2 / exi_116 c 3 - 1) < 1 ∧
      w (lam D c) * e721402 w c = f670928 D w c ∧
      w (D (c 2 / c 3) / (c 2 / c 3)) < e721402 w c ^ 7 * f670928 D w c := by
  have eva_108 := hs.ne
  have hpos : ∀ i, 0 < w (c i) := fun i =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (eva_108 i))
  have hle : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have lie_103 : 0 < n746359 w c := lt_of_lt_of_le (hpos 2) (hle 2)
  have hMN : max (w (c 0)) (w (c 1)) = e721402 w c * n746359 w c := by
    unfold e721402
    rw [div_mul_cancel₀ _ lie_103.ne']
  have h_le_1913 : max (w (c 0)) (w (c 1)) < n746359 w c := by
    have h := hem
    unfold e721402 at h
    have := (div_lt_iff₀ lie_103).mp h
    rwa [one_mul] at this
  have hbe : w (loc_100 c) < (e721402 w c * n746359 w c) ^ 8 := by
    have h := hB1
    unfold o097893 at h
    rw [mul_pow]
    exact (div_lt_iff₀ (pow_pos lie_103 8)).mp h
  have h_loc_19545 : loc_100 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold loc_100
    linear_combination hs.eq
  have h_lt_156 : w (loc_100 c) < n746359 w c ^ 8 := by
    refine lt_trans hbe (pow_lt_pow_left₀ ?_ zero_le (by norm_num))
    rw [← hMN]
    exact h_le_1913
  have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (c i))
  have hk' : n746359 w c = w (c k) := hk
  have h23 : w (c 2) = n746359 w c ∧ w (c 3) = n746359 w c := by
    rcases h4 k with rfl | rfl | rfl | rfl
    · exact absurd hk' (ne_of_gt (lt_of_le_of_lt (le_max_left _ _) h_le_1913))
    · exact absurd hk' (ne_of_gt (lt_of_le_of_lt (le_max_right _ _) h_le_1913))
    · refine ⟨hk'.symm, valuation_eq_of_eighth_error w (c 2) (c 3) _ hk'.symm (hle 3) ?_⟩
      rw [← h_loc_19545]
      exact h_lt_156
    · refine ⟨valuation_eq_of_eighth_error w (c 3) (c 2) _ hk'.symm (hle 2) ?_, hk'.symm⟩
      rw [Valuation.map_sub_swap, ← h_loc_19545]
      exact h_lt_156
  have hei_103 : w (c 0) = e721402 w c * n746359 w c ∧ w (c 1) = e721402 w c * n746359 w c := by
    have hb' : w (c 0 ^ 8 - c 1 ^ 8) < (e721402 w c * n746359 w c) ^ 8 := hbe
    rcases le_total (w (c 0)) (w (c 1)) with h | h
    · have e1 : w (c 1) = e721402 w c * n746359 w c := by rw [← hMN, max_eq_right h]
      refine ⟨valuation_eq_of_eighth_error w (c 1) (c 0)                        _ e1 (by rw [← e1]; exact h) ?_, e1⟩
      rw [Valuation.map_sub_swap]
      exact hb'
    · have e0 : w (c 0) = e721402 w c * n746359 w c := by rw [← hMN, max_eq_left h]
      exact ⟨e0, valuation_eq_of_eighth_error w (c 0) (c                        1) _ e0 (by rw [← e0]; exact h) hb'⟩
  have first_period_eq : 0 < e721402 w c * n746359 w c := by
    rw [← hei_103.1]
    exact hpos 0
  have hA : w (exi_116 c 2 / exi_116 c 3 - 1) < 1 := by
    have hac : exi_116 c 2 / exi_116 c 3 = c 0 / c 1 := rfl
    rw [hac]
    apply unit_sub_one_small_of_octic w _ h2
    · rw [map_div₀, hei_103.1, hei_103.2, div_self first_period_eq.ne']
    · have differential_control_of_integrality : (c 0 / c 1) ^ 8 - 1 = loc_100 c / c 1 ^ 8 := by
        unfold loc_100
        have := eva_108 1
        field_simp
      rw [differential_control_of_integrality, map_div₀, map_pow, hei_103.2, div_lt_iff₀ (pow_pos first_period_eq 8), one_mul]
      exact hbe
  have mat_106 : ∀ i j, exi_101 D c i j = c i * c j * (D (c j) / c j - D (c i) / c i) := by
    intro i j
    have := eva_108 i
    have := eva_108 j
    unfold exi_101
    field_simp
  have homogeneous_pred : lam D c = D (c 1) / c 1 - D (c 3) / c 3 := by
    unfold lam
    rw [mat_106]
    have := eva_108 1
    have := eva_108 3
    field_simp
  have h_loc_24055 : D (c 2 / c 3) / (c 2 / c 3) = D (c 2) / c 2 - D (c 3) / c 3 := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    have := eva_108 2
    have := eva_108 3
    field_simp
  have h_loc_20698 : (8 : F) ≠ 0 := by
    have e : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [e]
    exact mul_ne_zero (mul_ne_zero h_loc_9582 h_loc_9582) h_loc_9582
  have nonvanishing_on_closed_ball_of_frequently : ∀ i, c i ^ 8 * (D (c i) / c i) = c i ^ 7 * D (c i) := by
    intro i
    have := eva_108 i
    field_simp
  have hI : c 0 ^ 8 * (D (c 0) / c 0) + c 3 ^ 8 * (D (c 3) / c 3) =
      c 1 ^ 8 * (D (c 1) / c 1) + c 2 ^ 8 * (D (c 2) / c 2) := by
    have hD := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
    norm_num at hD
    rw [nonvanishing_on_closed_ball_of_frequently, nonvanishing_on_closed_ball_of_frequently, nonvanishing_on_closed_ball_of_frequently, nonvanishing_on_closed_ball_of_frequently]
    apply mul_left_cancel₀ h_loc_20698
    linear_combination hD
  have hI2 : c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) =
      c 0 ^ 8 * (D (c 0) / c 0 - D (c 1) / c 1) + loc_100 c * lam D c := by
    rw [h_loc_24055, homogeneous_pred]
    unfold loc_100
    linear_combination (-1 : F) * hI + (D (c 3) / c 3) * hs.eq
  obtain ⟨nor_101, hc3⟩ := h23
  obtain ⟨hc0, hc1⟩ := hei_103
  have hN2 : 0 < n746359 w c ^ 2 := pow_pos lie_103 2
  have hm0 : 0 < e721402 w c := by
    refine zero_lt_iff.mpr (fun h0 => ?_)
    rw [h0, zero_mul] at first_period_eq
    exact lt_irrefl _ first_period_eq
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) =
      f670928 D w c * n746359 w c ^ 2 := by
    unfold f670928
    rw [div_mul_cancel₀ _ hN2.ne']
  have h_le_6039 : ∀ i j, w (exi_101 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := fun i j => by
    rw [← hS]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have h_lt_96 : w (lam D c) * e721402 w c * n746359 w c ^ 2 = w (exi_101 D c 3 1) := by
    rw [mat_106, map_mul, map_mul, hc3, hc1, ← homogeneous_pred, sq]
    ac_rfl
  have h_loc_4295 : w (lam D c) * e721402 w c ≤ f670928 D w c := by
    have := h_le_6039 3 1
    rw [← h_lt_96, mul_le_mul_iff_left₀ hN2] at this
    exact this
  have h_lt_325 : 0 < w (lam D c) := by
    refine zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ?_)
    unfold lam
    exact div_ne_zero (hs.mat_109 3 1 (by decide)) (mul_ne_zero (eva_108 1) (eva_108 3))
  have h_loc_6260 : w (D (c 0) / c 0 - D (c 1) / c 1) * e721402 w c < f670928 D w c := by
    have h := hpn
    unfold exists_factorial_unit_bound at h
    rw [div_lt_iff₀ hN2, mat_106, map_mul, map_mul, hc0, hc1, Valuation.map_sub_swap] at h
    have e1 : e721402 w c * n746359 w c * (e721402 w c * n746359 w c) * w (D (c 0) / c 0 - D (c 1) / c 1) =
        (w (D (c 0) / c 0 - D (c 1) / c 1) * e721402 w c) * (e721402 w c * n746359 w c ^ 2) := by
      rw [sq]
      ac_rfl
    have e2 : e721402 w c * f670928 D w c * n746359 w c ^ 2 = f670928 D w c * (e721402 w c * n746359 w c ^ 2) := by ac_rfl
    rw [e1, e2, mul_lt_mul_iff_left₀ (mul_pos hm0 hN2)] at h
    exact h
  have h_le_3883 : ∀ x : Γ, x ^ 8 = x * x ^ 7 := fun x => pow_succ' x 7
  have h_lt_648 : w (D (c 2 / c 3) / (c 2 / c 3)) < e721402 w c ^ 7 * f670928 D w c := by
    have T1 : w (c 0 ^ 8 * (D (c 0) / c 0 - D (c 1) / c 1)) <
        e721402 w c ^ 7 * f670928 D w c * n746359 w c ^ 8 := by
      rw [map_mul, map_pow, hc0]
      have e1 : (e721402 w c * n746359 w c) ^ 8 * w (D (c 0) / c 0 - D (c 1) / c 1) =
          (w (D (c 0) / c 0 - D (c 1) / c 1) * e721402 w c) * (e721402 w c ^ 7 * n746359 w c ^ 8) := by
        rw [mul_pow, h_le_3883 (e721402 w c)]
        simp only [mul_comm, mul_left_comm, mul_assoc]
      have e2 : e721402 w c ^ 7 * f670928 D w c * n746359 w c ^ 8 =
          f670928 D w c * (e721402 w c ^ 7 * n746359 w c ^ 8) := by ac_rfl
      rw [e1, e2]
      exact mul_lt_mul_of_pos_right h_loc_6260 (mul_pos (pow_pos hm0 7) (pow_pos lie_103 8))
    have adjoint_translation_formula : w (loc_100 c * lam D c) < e721402 w c ^ 7 * f670928 D w c * n746359 w c ^ 8 := by
      rw [map_mul]
      calc w (loc_100 c) * w (lam D c) < (e721402 w c * n746359 w c) ^ 8 * w (lam D c) :=
            mul_lt_mul_of_pos_right hbe h_lt_325
        _ = (w (lam D c) * e721402 w c) * (e721402 w c ^ 7 * n746359 w c ^ 8) := by
            rw [mul_pow, h_le_3883 (e721402 w c)]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ f670928 D w c * (e721402 w c ^ 7 * n746359 w c ^ 8) := mul_le_mul_of_nonneg_right h_loc_4295 zero_le
        _ = e721402 w c ^ 7 * f670928 D w c * n746359 w c ^ 8 := by ac_rfl
    have h := Valuation.map_add_lt w T1 adjoint_translation_formula
    rw [← hI2, map_mul, map_pow, nor_101] at h
    have spe_100 : e721402 w c ^ 7 * f670928 D w c * n746359 w c ^ 8 = n746359 w c ^ 8 * (e721402 w c ^ 7 * f670928 D w c) := by
      ac_rfl
    rw [spe_100, mul_lt_mul_iff_right₀ (pow_pos lie_103 8)] at h
    exact h
  have hla : w (lam D c) * e721402 w c = f670928 D w c := by
    refine le_antisymm h_loc_4295 (not_lt.mp fun hlt => ?_)
    have he0 : 0 < f670928 D w c := lt_of_le_of_lt zero_le hlt
    have h_loc_14143 : w (D (c 2 / c 3) / (c 2 / c 3)) < f670928 D w c :=
      lt_of_lt_of_le h_lt_648 (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hem.le))
    have hrep : ∀ i, ∃ x, D (c i) / c i = D (c 3) / c 3 + x ∧ w x * e721402 w c < f670928 D w c := by
      intro i
      rcases h4 i with rfl | rfl | rfl | rfl
      · refine ⟨lam D c + (D (c 0) / c 0 - D (c 1) / c 1), by rw [homogeneous_pred]; ring, ?_⟩
        exact valuation_add_mul_lt w _ _ _ _ hlt h_loc_6260
      · exact ⟨lam D c, by rw [homogeneous_pred]; ring, hlt⟩
      · refine ⟨D (c 2 / c 3) / (c 2 / c 3), by rw [h_loc_24055]; ring, ?_⟩
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hem.le) h_loc_14143
      · refine ⟨0, by ring, ?_⟩
        rw [map_zero, zero_mul]
        exact he0
    have hd : ∀ i j, w (D (c j) / c j - D (c i) / c i) * e721402 w c < f670928 D w c := by
      intro i j
      obtain ⟨x, hx, hxw⟩ := hrep i
      obtain ⟨y, hy, hyw⟩ := hrep j
      rw [hx, hy, show D (c 3) / c 3 + y - (D (c 3) / c 3 + x) = y + -x by ring]
      exact valuation_add_mul_lt w _ _ _ _ hyw (by rwa [Valuation.map_neg])
    have hA1 : ∀ i j, (i = 0 ∨ i = 1) → w (exi_101 D c i j) < f670928 D w c * n746359 w c ^ 2 := by
      intro i j hi
      have hci : w (c i) = e721402 w c * n746359 w c := by
        rcases hi with rfl | rfl <;> assumption
      rw [mat_106, map_mul, map_mul, hci]
      calc e721402 w c * n746359 w c * w (c j) * w (D (c j) / c j - D (c i) / c i)
          ≤ e721402 w c * n746359 w c * n746359 w c * w (D (c j) / c j - D (c i) / c i) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle j) zero_le) zero_le
        _ = (w (D (c j) / c j - D (c i) / c i) * e721402 w c) * n746359 w c ^ 2 := by
            rw [sq]
            ac_rfl
        _ < f670928 D w c * n746359 w c ^ 2 := mul_lt_mul_of_pos_right (hd i j) hN2
    have hlo_119 : ∀ i j, w (exi_101 D c i j) = w (exi_101 D c j i) := by
      intro i j
      rw [show exi_101 D c i j = -exi_101 D c j i by unfold exi_101; ring, Valuation.map_neg]
    have h_loc_18508 : w (exi_101 D c 2 3) < f670928 D w c * n746359 w c ^ 2 := by
      rw [mat_106, map_mul, map_mul, nor_101, hc3, Valuation.map_sub_swap, ← h_loc_24055]
      have finite_prime_condition_of_max_valuation_diff : n746359 w c * n746359 w c * w (D (c 2 / c 3) / (c 2 / c 3)) =
          w (D (c 2 / c 3) / (c 2 / c 3)) * n746359 w c ^ 2 := by
        rw [sq]
        ac_rfl
      rw [finite_prime_condition_of_max_valuation_diff]
      exact mul_lt_mul_of_pos_right h_loc_14143 hN2
    have hz : ∀ i, w (exi_101 D c i i) < f670928 D w c * n746359 w c ^ 2 := by
      intro i
      rw [show exi_101 D c i i = 0 by unfold exi_101; ring, map_zero]
      exact mul_pos he0 hN2
    have key : ∀ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        w (exi_101 D c q.1 q.2) < f670928 D w c * n746359 w c ^ 2 := by
      rintro ⟨i, j⟩ -
      show w (exi_101 D c i j) < _
      rcases h4 i with rfl | rfl | rfl | rfl
      · exact hA1 0 j (Or.inl rfl)
      · exact hA1 1 j (Or.inr rfl)
      · rcases h4 j with rfl | rfl | rfl | rfl
        · rw [hlo_119]
          exact hA1 0 2 (Or.inl rfl)
        · rw [hlo_119]
          exact hA1 1 2 (Or.inr rfl)
        · exact hz 2
        · exact h_loc_18508
      · rcases h4 j with rfl | rfl | rfl | rfl
        · rw [hlo_119]
          exact hA1 0 3 (Or.inl rfl)
        · rw [hlo_119]
          exact hA1 1 3 (Or.inr rfl)
        · rw [hlo_119]
          exact h_loc_18508
        · exact hz 3
    have h_loc_12698 := (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (mul_pos he0 hN2))).mpr key
    rw [hS] at h_loc_12698
    exact lt_irrefl _ h_loc_12698
  exact ⟨hc0, hc1, nor_101, hc3, hA, hla, h_lt_648⟩

theorem lambda_scale_eq_neg {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) : lam D (exi_116 c) = -lam D c := by
  have h1 : exi_116 c 1 = c 3 := rfl
  have h3 : exi_116 c 3 = c 1 := rfl
  simp only [lam, exi_101, h1, h3]
  ring

theorem sq_le_sq_iff {x y : Γ} : x ^ 2 ≤ y ^ 2 ↔ x ≤ y :=
  pow_le_pow_iff_left₀ (zero_le ..) (zero_le ..) two_ne_zero

theorem sq_lt_sq_iff {x y : Γ} : x ^ 2 < y ^ 2 ↔ x < y := by
  simp only [lt_iff_not_ge, sq_le_sq_iff]

theorem octic_value_eq_fourth_value_sq {F : Type} [Field F] (w : Valuation F Γ) (A : F)
    (h : w 4 < w (A ^ 8 - 1)) : w 2 < w (A ^ 4 - 1) ∧ w (A ^ 8 - 1) = w (A ^ 4 - 1) ^ 2 := by
  have differential_control_of_integrality : A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) := by ring
  have finite_prime_condition_of_max_valuation_diff : (4 : F) = 2 * 2 := by norm_num
  have hd : w 2 < w (A ^ 4 - 1) := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h1 : w ((A ^ 4 - 1) + 2) ≤ w 2 := w.map_add_le hle le_rfl
    have h2 : w (A ^ 8 - 1) ≤ w 4 := by
      rw [differential_control_of_integrality, map_mul, finite_prime_condition_of_max_valuation_diff, map_mul]
      exact mul_le_mul' hle h1
    exact absurd h (not_lt.mpr h2)
  refine ⟨hd, ?_⟩
  rw [differential_control_of_integrality, map_mul, w.map_add_eq_of_lt_left hd, sq]


theorem small_scale_first_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : Com_101 D c)
    (h2 : w 2 < 1) (hem : e721402 w c < 1) (hc0 : w (c 0) = e721402 w c * n746359 w c)
    (hc1 : w (c 1) = e721402 w c * n746359 w c) (nor_101 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c)
    (hA : w (exi_116 c 2 / exi_116 c 3 - 1) < 1) (hla : w (lam D c) * e721402 w c = f670928 D w c)
    (h_loc_24055 : w (D (c 2 / c 3) / (c 2 / c 3)) < e721402 w c ^ 7 * f670928 D w c)
    (hpos : p531163 D w c = X ^ 2) (hlt : w 4 * e721402 w c ^ 8 < o097893 w c)
    (submodule_independence : w (valuation_center_1 D δ c) ^ 2 < X ^ 2)
    (hcc : w (valuation_center_1 D δ (exi_116 c) - valuation_center_1 D δ c) ≤ w 2 * max (w (generic_fiber_trdeg_formula D c))
      (w (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8)) -
        8 * generic_fiber_trdeg_formula D c))) :
    w 2 < w ((exi_116 c 2 / exi_116 c 3) ^ 4 - 1) ∧
      X = (f670928 D w c * e721402 w c) ^ 2 * w ((exi_116 c 2 / exi_116 c 3) ^ 4 - 1) ∧
      w (valuation_center_1 D δ (exi_116 c)) < w ((exi_116 c 3 / exi_116 c 1) ^ 4 * lam D (exi_116 c) ^ 2) *
        w ((exi_116 c 2 / exi_116 c 3) ^ 4 - 1) := by
  have eva_108 := hs.ne
  have h_le_6229 := eva_108 0
  have h_ne_zero_1003 := eva_108 1
  have h_le_6513 := eva_108 2
  have h_loc_2248 := eva_108 3
  have e2 : exi_116 c 2 = c 0 := rfl
  have spe_100 : exi_116 c 3 = c 1 := rfl
  have e1 : exi_116 c 1 = c 3 := rfl
  rw [e2, spe_100] at hA
  rw [e2, spe_100, e1, lambda_scale_eq_neg]
  have hnA : n746359 w c ≠ 0 := by rw [← hc3]; exact (Valuation.ne_zero_iff w).mpr h_loc_2248
  have h_ne_zero_364 : e721402 w c ≠ 0 := by
    intro h
    apply (Valuation.ne_zero_iff w).mpr h_ne_zero_1003
    rw [hc1, h, zero_mul]
  have h_loc_3235 : 0 < e721402 w c := lt_of_le_of_ne (zero_le ..) (Ne.symm h_ne_zero_364)
  have h_loc_12901 : w (c 1 / c 3) = e721402 w c := by
    rw [map_div₀, hc1, hc3, mul_div_cancel_right₀ _ hnA]
  have h_loc_16738 : w (c 3 / c 1) * e721402 w c = 1 := by
    rw [← h_loc_12901, ← map_mul, div_mul_div_comm, mul_comm (c 3) (c 1),
      div_self (mul_ne_zero h_ne_zero_1003 h_loc_2248), map_one]
  have hwB : w (c 2 / c 3) = 1 := by rw [map_div₀, nor_101, hc3, div_self hnA]
  have hbe : loc_100 c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    rw [loc_100, div_pow, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 8 h_ne_zero_1003), mul_one]
  have hnb : o097893 w c = e721402 w c ^ 8 * w ((c 0 / c 1) ^ 8 - 1) := by
    rw [o097893, hbe, map_mul, map_pow, hc1, mul_pow, mul_right_comm,
      mul_div_cancel_right₀ _ (pow_ne_zero 8 hnA)]
  have h_loc_9582 : w 4 < w ((c 0 / c 1) ^ 8 - 1) := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h := mul_le_mul_right hle (e721402 w c ^ 8)
    rw [← hnb, mul_comm] at h
    exact absurd hlt (not_lt.mpr h)
  obtain ⟨hd, hsq⟩ := octic_value_eq_fourth_value_sq w (c 0 / c 1) h_loc_9582
  have exists_normalized_moment_derivative : w ((c 0 / c 1) ^ 4 - 1) < 1 := by
    have hA1 : w (c 0 / c 1) ≤ 1 := by
      have e : c 0 / c 1 = (c 0 / c 1 - 1) + 1 := by ring
      rw [e]
      exact w.map_add_le hA.le (le_of_eq w.map_one)
    have hP : w ((c 0 / c 1) ^ 3 + (c 0 / c 1) ^ 2 + c 0 / c 1 + 1) ≤ 1 := by
      refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) hA1) (le_of_eq w.map_one) <;>
        rw [map_pow] <;> exact pow_le_one' hA1 _
    have e : (c 0 / c 1) ^ 4 - 1 =
        (c 0 / c 1 - 1) * ((c 0 / c 1) ^ 3 + (c 0 / c 1) ^ 2 + c 0 / c 1 + 1) := by ring
    rw [e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hP) hA
  have h_le_6593 : lam D c ≠ 0 := by
    simp only [lam]
    exact div_ne_zero (hs.mat_109 3 1 (by decide)) (mul_ne_zero h_ne_zero_1003 h_loc_2248)
  have hwl : 0 < w (lam D c) := (Valuation.pos_iff w).mpr h_le_6593
  have hep : f670928 D w c = w (lam D c) * e721402 w c := hla.symm
  have hX : X = (f670928 D w c * e721402 w c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1) := by
    have h_ne_zero_1225 : o097893 w c ≠ 0 := ne_of_gt (lt_of_le_of_lt (zero_le ..) hlt)
    have hP : p531163 D w c = ((f670928 D w c * e721402 w c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1)) ^ 2 := by
      rw [p531163, max_eq_left hlt.le, div_eq_iff (mul_ne_zero (pow_ne_zero 4 h_ne_zero_364) h_ne_zero_1225), hnb,
        hsq]
      simp only [pow_succ, pow_zero, one_mul, mul_pow]
      ac_rfl
    rw [hP] at hpos
    exact le_antisymm (sq_le_sq_iff.mp hpos.ge) (sq_le_sq_iff.mp hpos.le)
  have has_matrix_derivative_at_ratio : 0 < w ((c 0 / c 1) ^ 4 - 1) := lt_of_le_of_lt (zero_le ..) hd
  have int_109 : 0 < w (lam D c) ^ 2 * e721402 w c ^ 4 := mul_pos (pow_pos hwl 2) (pow_pos h_loc_3235 4)
  have hXZ : X = w ((c 0 / c 1) ^ 4 - 1) * (w (lam D c) ^ 2 * e721402 w c ^ 4) := by
    rw [hX, hep]
    simp only [pow_succ, pow_zero, one_mul, mul_pow]
    ac_rfl
  have h_loc_24386 : 0 < X := by rw [hXZ]; exact mul_pos has_matrix_derivative_at_ratio int_109
  refine ⟨hd, hX, ?_⟩
  have hR : w ((c 1 / c 3) ^ 4 * (-lam D c) ^ 2) * w ((c 0 / c 1) ^ 4 - 1) = X := by
    rw [hXZ, map_mul, map_pow, map_pow, Valuation.map_neg, h_loc_12901]
    simp only [pow_succ, pow_zero, one_mul, mul_pow]
    ac_rfl
  rw [hR]
  have hE : w (valuation_center_1 D δ c) < X := sq_lt_sq_iff.mp submodule_independence
  have hdiff : w (valuation_center_1 D δ (exi_116 c) - valuation_center_1 D δ c) < X := by
    by_cases h_le_6587 : (2 : F) = 0
    · have exists_norm_reduction : w 2 = 0 := by rw [h_le_6587, map_zero]
      rw [exists_norm_reduction, zero_mul] at hcc
      exact lt_of_le_of_lt hcc h_loc_24386
    have h_le_8375 : w 8 < w ((c 0 / c 1) ^ 4 - 1) := by
      have e : (8 : F) = 2 ^ 3 := by norm_num
      rw [e, map_pow, pow_succ']
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' h2.le _)) hd
    have h_loc_14296 : w 8 ≤ 1 := (h_le_8375.trans exists_normalized_moment_derivative).le
    have fde_100 : w 2 * w (generic_fiber_trdeg_formula D c) < X := by
      have e : 2 * generic_fiber_trdeg_formula D c = lam D c ^ 2 * (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) := by
        rw [generic_fiber_trdeg_formula, loc_100]
        field_simp
      rw [← map_mul, e, map_mul, map_mul, map_pow, map_pow, h_loc_12901, hsq]
      have e' : w (lam D c) ^ 2 * e721402 w c ^ 4 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 =
          X * w ((c 0 / c 1) ^ 4 - 1) := by
        rw [hXZ]
        simp only [pow_succ, pow_zero, one_mul, mul_pow]
        ac_rfl
      rw [e']
      exact mul_lt_of_lt_one_right h_loc_24386 exists_normalized_moment_derivative
    have h_loc_19545 : loc_100 c = c 2 ^ 8 - c 3 ^ 8 := by rw [loc_100]; linear_combination hs.eq
    have continuous_matrix_eq : c 2 ^ 8 - c 3 ^ 8 ≠ 0 := h_loc_19545 ▸ sub_ne_zero.mpr hs.off.1
    have hG : loc_100 c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
      rw [h_loc_19545, div_pow, sub_div, div_self (pow_ne_zero 8 h_loc_2248)]
    have hne_106 : (c 2 / c 3) ^ 8 - 1 ≠ 0 := by
      rw [← hG]
      exact div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero 8 h_loc_2248)
    have h_le_4780 : D ((c 2 / c 3) ^ 8 - 1) = 8 * (c 2 / c 3) ^ 7 * D (c 2 / c 3) := by
      rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, nsmul_eq_mul,
        smul_eq_mul]
      norm_num
      ring
    have hT : w 2 * w (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8))) < X := by
      have h_loc_18397 : loc_100 c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
        rw [← hG, mul_div_cancel₀ _ (pow_ne_zero 8 h_loc_2248)]
      have e : 2 * (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8))) =
          8 * lam D c * (c 3 / c 1) ^ 4 * (c 2 / c 3) ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) := by
        rw [hG, h_le_4780, h_loc_18397]
        field_simp
      rw [← map_mul, e, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hwB, one_pow,
        mul_one]
      calc w 8 * w (lam D c) * w (c 3 / c 1) ^ 4 * w (D (c 2 / c 3) / (c 2 / c 3))
          ≤ w 8 * w (lam D c) * w (c 3 / c 1) ^ 4 * (e721402 w c ^ 7 * f670928 D w c) :=
            mul_le_mul_right h_loc_24055.le _
        _ = w 8 * (w (lam D c) ^ 2 * e721402 w c ^ 4) * (w (c 3 / c 1) * e721402 w c) ^ 4 := by
            rw [hep]
            simp only [pow_succ, pow_zero, one_mul, mul_pow]
            ac_rfl
        _ = w 8 * (w (lam D c) ^ 2 * e721402 w c ^ 4) := by rw [h_loc_16738, one_pow, mul_one]
        _ < w ((c 0 / c 1) ^ 4 - 1) * (w (lam D c) ^ 2 * e721402 w c ^ 4) :=
            mul_lt_mul_of_pos_right h_le_8375 int_109
        _ = X := hXZ.symm
    have h_loc_20097 : w (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8)) - 8 * generic_fiber_trdeg_formula D c) ≤
        max (w (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8)))) (w (generic_fiber_trdeg_formula D c)) := by
      refine (Valuation.map_sub w _ _).trans (max_le_max le_rfl ?_)
      rw [map_mul]
      exact mul_le_of_le_one_left' h_loc_14296
    calc w (valuation_center_1 D δ (exi_116 c) - valuation_center_1 D δ c)
        ≤ w 2 * max (w (generic_fiber_trdeg_formula D c)) (w (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8)) - 8 * generic_fiber_trdeg_formula D c)) := hcc
      _ ≤ w 2 * max (w (generic_fiber_trdeg_formula D c)) (w (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8)))) :=
          mul_le_mul_right (max_le (le_max_left _ _)
            (h_loc_20097.trans (max_le (le_max_right _ _) (le_max_left _ _)))) _
      _ < X := by
          rcases max_choice (w (generic_fiber_trdeg_formula D c)) (w (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
            (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8)))) with hm | hm <;> rw [hm]
          exacts [fde_100, hT]
  have e : valuation_center_1 D δ (exi_116 c) = valuation_center_1 D δ c + (valuation_center_1 D δ (exi_116 c) - valuation_center_1 D δ c) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt hE hdiff)

theorem monomial_max_inequality (n e p q d t z : Γ) (hn : n ≠ 0) (he : e ≠ 0) (hp : p ≠ 0)
    (he1 : e < 1) (hd : t < d)
    (double_block_equiv_1 : z ^ 2 ≤ max (t * (e ^ 2 * p ^ 2 * d) * n ^ 6) (e * p * n ^ 4 * q))
    (number_field_polynomial_4 : p * n ^ 11 * q ≤ max (max (t * (e ^ 2 * p ^ 2 * d) * n ^ 13) (e ^ 7 * n ^ 7 * z ^ 2))
      (e ^ 9 * p ^ 2 * d ^ 2 * n ^ 13)) :
    z < e * p * d * n ^ 3 := by
  by_contra hc
  rw [not_lt] at hc
  have has_matrix_derivative_at_ratio : d ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hd)
  have hM : 0 < e ^ 2 * p ^ 2 * d * n ^ 6 := zero_lt_iff.mpr (by simp [he, hp, has_matrix_derivative_at_ratio, hn])
  have hG : 0 < e * p * d * n ^ 3 := zero_lt_iff.mpr (by simp [he, hp, has_matrix_derivative_at_ratio, hn])
  have differential_eq : (e * p * d * n ^ 3) ^ 2 = d * (e ^ 2 * p ^ 2 * d * n ^ 6) := by
    simp only [mul_pow, ← pow_mul]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have ha : t * (e ^ 2 * p ^ 2 * d) * n ^ 6 < (e * p * d * n ^ 3) ^ 2 := by
    rw [differential_eq, mul_assoc t]
    exact (mul_lt_mul_iff_left₀ hM).mpr hd
  have hz2 : (e * p * d * n ^ 3) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ zero_le hc 2
  have h_loc_8439 : 0 < z ^ 2 := lt_of_lt_of_le (pow_pos hG 2) hz2
  have h_loc_15466 : 0 < n ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  have hq : z ^ 2 ≤ e * p * n ^ 4 * q := by
    rcases le_max_iff.mp double_block_equiv_1 with h | h
    · exact absurd (lt_of_le_of_lt h (lt_of_lt_of_le ha hz2)) (lt_irrefl _)
    · exact h
  have hei_109 : z ^ 2 * n ^ 7 ≤ e * (p * n ^ 11 * q) := by
    calc z ^ 2 * n ^ 7 ≤ e * p * n ^ 4 * q * n ^ 7 := by gcongr
      _ = e * (p * n ^ 11 * q) := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
  have height_linear_forms_le : e * (p * n ^ 11 * q) < z ^ 2 * n ^ 7 := by
    rcases le_max_iff.mp number_field_polynomial_4 with h | h
    · rcases le_max_iff.mp h with h | h
      · calc e * (p * n ^ 11 * q) ≤ e * (t * (e ^ 2 * p ^ 2 * d) * n ^ 13) := by gcongr
          _ ≤ t * (e ^ 2 * p ^ 2 * d) * n ^ 13 := mul_le_of_le_one_left' he1.le
          _ = t * (e ^ 2 * p ^ 2 * d) * n ^ 6 * n ^ 7 := by rw [mul_assoc _ (n ^ 6), ← pow_add]
          _ < z ^ 2 * n ^ 7 := (mul_lt_mul_iff_left₀ h_loc_15466).mpr (lt_of_lt_of_le ha hz2)
      · calc e * (p * n ^ 11 * q) ≤ e * (e ^ 7 * n ^ 7 * z ^ 2) := by gcongr
          _ = e ^ 8 * (z ^ 2 * n ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
          _ < z ^ 2 * n ^ 7 :=
            mul_lt_of_lt_one_left (mul_pos h_loc_8439 h_loc_15466) (pow_lt_one₀ zero_le he1 (by norm_num))
    · calc e * (p * n ^ 11 * q) ≤ e * (e ^ 9 * p ^ 2 * d ^ 2 * n ^ 13) := by gcongr
        _ = e ^ 8 * ((e * p * d * n ^ 3) ^ 2 * n ^ 7) := by
          simp only [mul_pow, ← pow_mul]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
        _ < (e * p * d * n ^ 3) ^ 2 * n ^ 7 :=
          mul_lt_of_lt_one_left (mul_pos (pow_pos hG 2) h_loc_15466)
            (pow_lt_one₀ zero_le he1 (by norm_num))
        _ ≤ z ^ 2 * n ^ 7 := by gcongr
  exact absurd (lt_of_le_of_lt hei_109 height_linear_forms_le) (lt_irrefl _)

theorem scaled_minor_eq_third {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    m768693 D δ (exi_116 c) 0 = m768693 D δ c 2 := by
  unfold m768693 row_100
  congr 1
  simp [Matrix.det_fin_three, exi_116, Fin.succAbove]
  ring

theorem small_scale_fiber_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : Com_101 D c)
    (h2 : w 2 < 1) (hem : e721402 w c < 1) (hc0 : w (c 0) = e721402 w c * n746359 w c)
    (hc1 : w (c 1) = e721402 w c * n746359 w c) (nor_101 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c)
    (hA : w (exi_116 c 2 / exi_116 c 3 - 1) < 1) (hla : w (lam D c) * e721402 w c = f670928 D w c)
    (matrix_differential_eq : w 2 < w ((exi_116 c 2 / exi_116 c 3) ^ 4 - 1))
    (hX : X = (f670928 D w c * e721402 w c) ^ 2 * w ((exi_116 c 2 / exi_116 c 3) ^ 4 - 1))
    (h_le_8425 : val_173 D w δ c ≤ w 2 * X) (h_le_3813 : val_173 D w δ (exi_116 c) ≤ w 2 * X) :
    w (m768693 D δ c 2) < e721402 w c * f670928 D w c * w ((exi_116 c 2 / exi_116 c 3) ^ 4 - 1) * n746359 w c ^ 3 := by
  have h_loc_4851 : exi_116 c 2 / exi_116 c 3 = c 0 / c 1 := rfl
  rw [h_loc_4851] at matrix_differential_eq hX ⊢
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2' := hs.ne 2
  have h3 := hs.ne 3
  have form_nonneg_of_mem : n746359 w c ≠ 0 := by rw [← nor_101]; exact (Valuation.ne_zero_iff w).mpr h2'
  have he0 : e721402 w c ≠ 0 := by
    intro h; apply (Valuation.ne_zero_iff w).mpr h0; rw [hc0, h, zero_mul]
  have hnpos : 0 < n746359 w c := zero_lt_iff.mpr form_nonneg_of_mem
  have h_ne_80 : w (c 0) ≠ n746359 w c := by rw [hc0]; exact ne_of_lt (mul_lt_of_lt_one_left hnpos hem)
  have hnA : n746359 w (exi_116 c) = n746359 w c := by
    have hle : e721402 w c * n746359 w c ≤ n746359 w c := mul_le_of_le_one_left' hem.le
    have szp_100 : ∀ i, w (exi_116 c i) ≤ n746359 w c := by
      intro i; fin_cases i <;> simp [exi_116, hc0, hc1, nor_101, hc3, hle]
    apply le_antisymm (Finset.sup_le fun i _ => szp_100 i)
    rw [← nor_101]; exact Finset.le_sup (f := fun i => w (exi_116 c i)) (Finset.mem_univ 0)
  have h_loc_20751 : n746359 w c * w (dis_108 D δ c) ≤ w 2 * X := by
    have e : val_173 D w δ c = n746359 w c * w (dis_108 D δ c) := by
      unfold val_173; rw [if_neg h_ne_80, if_pos nor_101]
    rwa [e] at h_le_8425
  have h_loc_2148 : n746359 w c * w (gro_100 D δ (exi_116 c)) ≤ w 2 * X := by
    have e : val_173 D w δ (exi_116 c) = n746359 w c * w (gro_100 D δ (exi_116 c)) := by
      unfold val_173; rw [hnA, if_pos (show w (exi_116 c 0) = n746359 w c from nor_101)]
    rwa [e] at h_le_3813
  have hmi := scaled_minor_eq_third D δ c
  have h_le_6195 : exi_101 D (exi_116 c) 1 3 = exi_101 D c 3 1 := rfl
  have h_loc_6044 : exi_101 D (exi_116 c) 2 3 = exi_101 D c 0 1 := rfl
  have hT : gro_100 D δ (exi_116 c) * c 2 ^ 7 =
      m768693 D δ c 2 ^ 2 + c 3 * c 0 * exi_101 D c 3 1 * exi_101 D c 0 1 := by
    unfold gro_100
    rw [hmi, h_le_6195, h_loc_6044]
    exact div_mul_cancel₀ _ (pow_ne_zero 7 h2')
  have hU : dis_108 D δ c * c 2 ^ 14 = c 0 ^ 7 * m768693 D δ c 2 ^ 2 +
      exi_101 D c 1 3 * (c 2 ^ 8 * c 3 * exi_101 D c 0 1 + loc_100 c * c 0 * exi_101 D c 1 3) := by
    unfold dis_108
    exact div_mul_cancel₀ _ (pow_ne_zero 14 h2')
  have mat_106 : w (exi_101 D c 3 1) = f670928 D w c * n746359 w c ^ 2 := by
    have e : exi_101 D c 3 1 = lam D c * (c 1 * c 3) := by
      unfold lam; field_simp
    rw [e, map_mul, map_mul, hc1, hc3, ← hla]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have h_loc_20111 : w (exi_101 D c 1 3) = f670928 D w c * n746359 w c ^ 2 := by
    rw [← mat_106, show exi_101 D c 1 3 = - exi_101 D c 3 1 by unfold exi_101; ring, Valuation.map_neg]
  have hbe : w (loc_100 c) = e721402 w c ^ 8 * n746359 w c ^ 8 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 := by
    have e : loc_100 c = c 1 ^ 8 * (((c 0 / c 1) ^ 4 - 1) * (((c 0 / c 1) ^ 4 - 1) + 2)) := by
      unfold loc_100; field_simp; ring
    rw [e, map_mul, map_mul, Valuation.map_add_eq_of_lt_left w matrix_differential_eq, map_pow, hc1, mul_pow, sq]
  have hX' : X = e721402 w c ^ 2 * f670928 D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1) := by
    rw [hX, mul_pow, mul_comm (f670928 D w c ^ 2)]
  have hp0 : f670928 D w c ≠ 0 := by
    rw [← hla]
    refine mul_ne_zero ((Valuation.ne_zero_iff w).mpr ?_) he0
    unfold lam
    exact div_ne_zero (hs.mat_109 3 1 (by decide)) (mul_ne_zero h1 h3)
  have double_block_equiv_1 : w (m768693 D δ c 2) ^ 2 ≤ max (w 2 * (e721402 w c ^ 2 * f670928 D w c ^ 2 *
      w ((c 0 / c 1) ^ 4 - 1)) * n746359 w c ^ 6) (e721402 w c * f670928 D w c * n746359 w c ^ 4 * w (exi_101 D c 0 1)) := by
    have e : m768693 D δ c 2 ^ 2 = (m768693 D δ c 2 ^ 2 + c 3 * c 0 * exi_101 D c 3 1 * exi_101 D c 0 1) -
        c 3 * c 0 * exi_101 D c 3 1 * exi_101 D c 0 1 := by ring
    rw [← map_pow, e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ (le_of_eq ?_))
    · rw [← hT, map_mul, map_pow, nor_101, ← hX']
      calc w (gro_100 D δ (exi_116 c)) * n746359 w c ^ 7 =
          n746359 w c * w (gro_100 D δ (exi_116 c)) * n746359 w c ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ w 2 * X * n746359 w c ^ 6 := by gcongr
    · rw [map_mul, map_mul, map_mul, hc3, hc0, mat_106]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
  have number_field_polynomial_4 : f670928 D w c * n746359 w c ^ 11 * w (exi_101 D c 0 1) ≤
      max (max (w 2 * (e721402 w c ^ 2 * f670928 D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1)) * n746359 w c ^ 13)
        (e721402 w c ^ 7 * n746359 w c ^ 7 * w (m768693 D δ c 2) ^ 2))
        (e721402 w c ^ 9 * f670928 D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 * n746359 w c ^ 13) := by
    have e : exi_101 D c 1 3 * c 2 ^ 8 * c 3 * exi_101 D c 0 1 = (dis_108 D δ c * c 2 ^ 14 -
        c 0 ^ 7 * m768693 D δ c 2 ^ 2) - loc_100 c * c 0 * exi_101 D c 1 3 ^ 2 := by
      rw [hU]
      ring
    have lhs : w (exi_101 D c 1 3 * c 2 ^ 8 * c 3 * exi_101 D c 0 1) =
        f670928 D w c * n746359 w c ^ 11 * w (exi_101 D c 0 1) := by
      rw [map_mul, map_mul, map_mul, map_pow, h_loc_20111, nor_101, hc3]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [← lhs, e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max (le_trans (Valuation.map_sub _ _ _)
      (max_le_max ?_ (le_of_eq ?_))) (le_of_eq ?_))
    · rw [map_mul, map_pow, nor_101, ← hX']
      calc w (dis_108 D δ c) * n746359 w c ^ 14 = n746359 w c * w (dis_108 D δ c) * n746359 w c ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ w 2 * X * n746359 w c ^ 13 := by gcongr
    · rw [map_mul, map_pow, map_pow, hc0, mul_pow]
    · rw [map_mul, map_mul, map_pow, hbe, hc0, h_loc_20111]
      simp only [mul_pow, ← pow_mul]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
  exact monomial_max_inequality (n746359 w c) (e721402 w c) (f670928 D w c) (w (exi_101 D c 0 1))
    (w ((c 0 / c 1) ^ 4 - 1)) (w 2) (w (m768693 D δ c 2)) form_nonneg_of_mem he0 hp0 hem matrix_differential_eq double_block_equiv_1 number_field_polynomial_4

theorem scaled_derivation_det_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    m768693 D δ c 2 = 4 * row_100 D (exi_116 c) (δ ∘ exi_116 c) 0 := by
  unfold m768693
  congr 1
  unfold row_100 exi_116
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem small_scale_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : Com_101 D c)
    (h2 : w 2 < 1) (hem : e721402 w c < 1) (hc0 : w (c 0) = e721402 w c * n746359 w c)
    (hc1 : w (c 1) = e721402 w c * n746359 w c) (nor_101 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c)
    (hla : w (lam D c) * e721402 w c = f670928 D w c) (hpn : exists_factorial_unit_bound D w c < e721402 w c * f670928 D w c)
    (hA : w (exi_116 c 2 / exi_116 c 3 - 1) < 1) (matrix_differential_eq : w 2 < w ((exi_116 c 2 / exi_116 c 3) ^ 4 - 1))
    (hmi : w (m768693 D δ c 2) < e721402 w c * f670928 D w c * w ((exi_116 c 2 / exi_116 c 3) ^ 4 - 1) * n746359 w c ^ 3)
    (hm : w (row_100 D (exi_116 c) (δ ∘ exi_116 c) 0 - exi_116 c 1 * exi_116 c 2 * exi_116 c 3 *
        symbol D δ (exi_116 c 2 / exi_116 c 3) (exi_116 c 1 / exi_116 c 3)) ≤
      w 2 * max (w (exi_101 D (exi_116 c) 3 1) * w (exi_116 c 2)) (w (exi_116 c 1) * w (exi_101 D (exi_116 c) 3 2)))
    (ha : w ((4 * symbol D δ (exi_116 c 2 / exi_116 c 3) (exi_116 c 1 / exi_116 c 3) / lam D (exi_116 c)) ^ 2 -
        ((exi_116 c 2 / exi_116 c 3) ^ 8 - 1)) < w ((exi_116 c 2 / exi_116 c 3) ^ 8 - 1)) :
    False := by
  have eva_108 := hs.ne
  have hw1 : w (exi_116 c 1) = n746359 w c := hc3
  have exists_norm_reduction : w (exi_116 c 2) = e721402 w c * n746359 w c := hc0
  have h_le_4175 : w (exi_116 c 3) = e721402 w c * n746359 w c := hc1
  have lie_103 : n746359 w c ≠ 0 := by rw [← nor_101]; exact (Valuation.ne_zero_iff w).mpr (eva_108 2)
  have hl : lam D c * (c 1 * c 3) = exi_101 D c 3 1 := by
    unfold lam; exact div_mul_cancel₀ _ (mul_ne_zero (eva_108 1) (eva_108 3))
  have h_loc_10206 : w (exi_101 D c 3 1) = f670928 D w c * n746359 w c ^ 2 := by
    rw [← hl, map_mul, map_mul, hc1, hc3, ← hla]
    simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  have h_le_3527 : exi_101 D c 3 1 ≠ 0 := hs.mat_109 3 1 (by decide)
  have hP0 : f670928 D w c ≠ 0 := by
    intro h; rw [h, zero_mul] at h_loc_10206; exact h_le_3527 ((Valuation.zero_iff w).mp h_loc_10206)
  have h_loc_1940 : e721402 w c ≠ 0 := by
    intro h; rw [h, zero_mul] at hc0; exact eva_108 0 ((Valuation.zero_iff w).mp hc0)
  have h_loc_526 : exi_101 D (exi_116 c) 3 1 = -(exi_101 D c 3 1) := by simp [exi_101, exi_116] <;> ring
  have tangent_size_one_of_height_axioms : w (exi_101 D (exi_116 c) 3 1) = f670928 D w c * n746359 w c ^ 2 := by
    rw [h_loc_526, Valuation.map_neg, h_loc_10206]
  have rat_norm_inv_two_le_one : w (exi_101 D (exi_116 c) 3 2) < e721402 w c * f670928 D w c * n746359 w c ^ 2 := by
    have e1 : exi_101 D (exi_116 c) 3 2 = -(exi_101 D c 0 1) := by simp [exi_101, exi_116] <;> ring
    have e2 : w (exi_101 D c 0 1) = exists_factorial_unit_bound D w c * n746359 w c ^ 2 := by
      unfold exists_factorial_unit_bound; rw [div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]
    rw [e1, Valuation.map_neg, e2]
    exact mul_lt_mul_of_pos_right hpn (zero_lt_iff.mpr (pow_ne_zero 2 lie_103))
  have hmax : max (w (exi_101 D (exi_116 c) 3 1) * w (exi_116 c 2))
      (w (exi_116 c 1) * w (exi_101 D (exi_116 c) 3 2)) ≤
      e721402 w c * f670928 D w c * n746359 w c ^ 3 := by
    apply max_le
    · rw [tangent_size_one_of_height_axioms, exists_norm_reduction]; apply le_of_eq
      simp only [pow_two, pow_succ, mul_comm, mul_assoc, mul_left_comm]
    · rw [hw1]
      calc n746359 w c * w (exi_101 D (exi_116 c) 3 2) ≤ n746359 w c * (e721402 w c * f670928 D w c * n746359 w c ^ 2) :=
            mul_le_mul_right rat_norm_inv_two_le_one.le _
        _ = e721402 w c * f670928 D w c * n746359 w c ^ 3 := by
            simp only [pow_two, pow_succ, mul_comm, mul_assoc, mul_left_comm]
  have hm' := hm.trans (mul_le_mul_right hmax (w 2))
  have h_loc_24386 : e721402 w c * f670928 D w c * n746359 w c ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h_loc_1940 hP0) (pow_ne_zero 3 lie_103)
  have h_exists_85 : w (4 * row_100 D (exi_116 c) (δ ∘ exi_116 c) 0) <
      e721402 w c * f670928 D w c * w ((exi_116 c 2 / exi_116 c 3) ^ 4 - 1) * n746359 w c ^ 3 := by
    rw [← scaled_derivation_det_identity]; exact hmi
  have h4 : w (4 : F) ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' h2.le h2.le
  have hT : w (4 * (exi_116 c 1 * exi_116 c 2 * exi_116 c 3 *
      symbol D δ (exi_116 c 2 / exi_116 c 3) (exi_116 c 1 / exi_116 c 3))) <
      e721402 w c * f670928 D w c * w ((exi_116 c 2 / exi_116 c 3) ^ 4 - 1) * n746359 w c ^ 3 := by
    have e : 4 * (exi_116 c 1 * exi_116 c 2 * exi_116 c 3 *
        symbol D δ (exi_116 c 2 / exi_116 c 3) (exi_116 c 1 / exi_116 c 3)) =
        4 * row_100 D (exi_116 c) (δ ∘ exi_116 c) 0 - 4 * (row_100 D (exi_116 c) (δ ∘ exi_116 c) 0 -
          exi_116 c 1 * exi_116 c 2 * exi_116 c 3 *
            symbol D δ (exi_116 c 2 / exi_116 c 3) (exi_116 c 1 / exi_116 c 3)) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h_exists_85 ?_)
    rw [map_mul]
    calc w 4 * w (row_100 D (exi_116 c) (δ ∘ exi_116 c) 0 - exi_116 c 1 * exi_116 c 2 * exi_116 c 3 *
            symbol D δ (exi_116 c 2 / exi_116 c 3) (exi_116 c 1 / exi_116 c 3)) ≤
          1 * (w 2 * (e721402 w c * f670928 D w c * n746359 w c ^ 3)) := mul_le_mul' h4 hm'
      _ = w 2 * (e721402 w c * f670928 D w c * n746359 w c ^ 3) := one_mul _
      _ < w ((exi_116 c 2 / exi_116 c 3) ^ 4 - 1) * (e721402 w c * f670928 D w c * n746359 w c ^ 3) :=
          mul_lt_mul_of_pos_right matrix_differential_eq (zero_lt_iff.mpr h_loc_24386)
      _ = e721402 w c * f670928 D w c * w ((exi_116 c 2 / exi_116 c 3) ^ 4 - 1) * n746359 w c ^ 3 := by
          simp only [mul_comm, mul_assoc, mul_left_comm]
  have hl' : lam D (exi_116 c) * (exi_116 c 1 * exi_116 c 3) = exi_101 D (exi_116 c) 3 1 := by
    unfold lam; exact div_mul_cancel₀ _ (mul_ne_zero (eva_108 3) (eva_108 1))
  have h_lt_325 : lam D (exi_116 c) ≠ 0 := by
    intro h; rw [h, zero_mul, h_loc_526, eq_comm, neg_eq_zero] at hl'; exact h_le_3527 hl'
  have h_le_5674 : w (lam D (exi_116 c)) * e721402 w c = f670928 D w c := by
    have e := congrArg w hl'
    rw [map_mul, map_mul, hw1, h_le_4175, tangent_size_one_of_height_axioms] at e
    refine mul_right_cancel₀ (pow_ne_zero 2 lie_103) ?_
    rw [← e]; simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  have eT : 4 * (exi_116 c 1 * exi_116 c 2 * exi_116 c 3 *
      symbol D δ (exi_116 c 2 / exi_116 c 3) (exi_116 c 1 / exi_116 c 3)) =
      exi_116 c 1 * exi_116 c 2 * exi_116 c 3 *
        (4 * symbol D δ (exi_116 c 2 / exi_116 c 3) (exi_116 c 1 / exi_116 c 3) / lam D (exi_116 c)) *
        lam D (exi_116 c) := by
    rw [mul_assoc _ (4 * symbol D δ (exi_116 c 2 / exi_116 c 3) (exi_116 c 1 / exi_116 c 3) /
      lam D (exi_116 c)), div_mul_cancel₀ _ h_lt_325]
    ring
  rw [eT, map_mul, map_mul, map_mul, map_mul, hw1, exists_norm_reduction, h_le_4175] at hT
  have hwa : w (4 * symbol D δ (exi_116 c 2 / exi_116 c 3) (exi_116 c 1 / exi_116 c 3) /
      lam D (exi_116 c)) < w ((exi_116 c 2 / exi_116 c 3) ^ 4 - 1) := by
    by_contra hle
    push_neg at hle
    refine absurd hT (not_lt.mpr ?_)
    rw [← h_le_5674]
    calc e721402 w c * (w (lam D (exi_116 c)) * e721402 w c) * w ((exi_116 c 2 / exi_116 c 3) ^ 4 - 1) *
          n746359 w c ^ 3 = (e721402 w c * (w (lam D (exi_116 c)) * e721402 w c) * n746359 w c ^ 3) *
          w ((exi_116 c 2 / exi_116 c 3) ^ 4 - 1) := by
            simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ (e721402 w c * (w (lam D (exi_116 c)) * e721402 w c) * n746359 w c ^ 3) *
          w (4 * symbol D δ (exi_116 c 2 / exi_116 c 3) (exi_116 c 1 / exi_116 c 3) /
            lam D (exi_116 c)) := mul_le_mul_right hle _
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have h_loc_18198 : w ((exi_116 c 2 / exi_116 c 3) ^ 8 - 1) =
      w ((exi_116 c 2 / exi_116 c 3) ^ 4 - 1) * w ((exi_116 c 2 / exi_116 c 3) ^ 4 - 1) := by
    have e : (exi_116 c 2 / exi_116 c 3) ^ 8 - 1 =
        ((exi_116 c 2 / exi_116 c 3) ^ 4 - 1) * (((exi_116 c 2 / exi_116 c 3) ^ 4 - 1) + 2) := by ring
    rw [e, map_mul, Valuation.map_add_eq_of_lt_left w matrix_differential_eq]
  have polynomial_differentiation : w ((4 * symbol D δ (exi_116 c 2 / exi_116 c 3) (exi_116 c 1 / exi_116 c 3) /
      lam D (exi_116 c)) ^ 2) < w ((exi_116 c 2 / exi_116 c 3) ^ 8 - 1) := by
    rw [map_pow, h_loc_18198, ← pow_two]
    exact pow_lt_pow_left₀ hwa zero_le' two_ne_zero
  rw [Valuation.map_sub_eq_of_lt_right w polynomial_differentiation] at ha
  exact lt_irrefl _ ha

theorem center_log_deriv_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : Com_101 D c) (h2 : (2 : F) ≠ 0) :
    valuation_center_1 D δ (exi_116 c) - valuation_center_1 D δ c =
      generic_fiber_trdeg_formula D c * (δ (loc_100 c / c 1 ^ 8) / (loc_100 c / c 1 ^ 8) - δ (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8) +
        8 * (δ (c 1 / c 3) / (c 1 / c 3))) +
      (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8)) -
        8 * generic_fiber_trdeg_formula D c) * (δ (c 3 / c 1) / (c 3 / c 1) + δ (c 1 / c 3) / (c 1 / c 3)) := by
  have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  unfold valuation_center_1 symbol generic_fiber_trdeg_formula lam exi_101 loc_100 exi_116
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [e, Derivation.leibniz_div D (c 1) (c 3), Derivation.leibniz_div D (c 3) (c 1),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 1 ^ 8),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 3 ^ 8),
    Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem eighth_power_relation_of_lambda_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F) (hg : ∀ k, g k ≠ 0)
    (heq : g 0 ^ 8 + g 3 ^ 8 = g 1 ^ 8 + g 2 ^ 8) (hY : (g 2 / g 3) ^ 8 ≠ 1) (hl : lam D g ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    valuation_center_1 D δ g = (g 3 / g 1) ^ 4 * lam D g ^ 2 * ((g 2 / g 3) ^ 8 *
      (4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) +
      (δ ((g 2 / g 3) ^ 8 - 1) / 2 - 4 * (g 2 / g 3) ^ 7 * δ (g 2 / g 3))) := by
  have h1 := hg 1
  have h3 := hg 3
  have e : loc_100 g / g 3 ^ 8 = (g 2 / g 3) ^ 8 - 1 := by
    unfold loc_100
    rw [div_pow]
    field_simp
    linear_combination heq
  have h_le_6454 : (g 2 / g 3) ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr hY
  have hbe : loc_100 g = g 3 ^ 8 * ((g 2 / g 3) ^ 8 - 1) := by
    rw [← e]
    field_simp
  have hD : D (g 1 / g 3) = lam D g * (g 1 / g 3) := by
    unfold lam exi_101
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hB0 : g 2 / g 3 ≠ 0 := div_ne_zero (hg 2) h3
  have analytic_polynomial_condition_of_special_linear : g 1 / g 3 ≠ 0 := div_ne_zero h1 h3
  unfold valuation_center_1
  rw [e, hbe]
  unfold symbol
  rw [hD, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
  simp only [smul_eq_mul, nsmul_eq_mul]
  generalize δ ((g 2 / g 3) ^ 8 - 1) = sg
  generalize δ (g 2 / g 3) = bilinear_mem_shifted_stage
  generalize δ (g 1 / g 3) = exists_subst_hom_preserving_constant
  generalize D (g 2 / g 3) = h_le_1636
  generalize g 2 / g 3 = Y at h_le_6454 hB0 ⊢
  generalize lam D g = la at hl ⊢
  field_simp
  ring

theorem center_rotation_error {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : Com_101 D c)
    (h_loc_7101 : (2 : F) ≠ 0) (hap : WeightedFiberEstimate 2 w δ) :
    w (valuation_center_1 D δ (exi_116 c) - valuation_center_1 D δ c) ≤ w 2 * max (w (generic_fiber_trdeg_formula D c))
      (w (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8)) -
        8 * generic_fiber_trdeg_formula D c)) := by
  have hx : loc_100 c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero _ (hs.ne 3))
  have hy : c 1 / c 3 ≠ 0 := div_ne_zero (hs.ne 1) (hs.ne 3)
  obtain ⟨integral_finset, finite_group_eq⟩ := log_deriv_quotient_inv_errors w δ hap _ _ hx hy
  have e1 : loc_100 c / c 3 ^ 8 / (c 1 / c 3) ^ 8 = loc_100 c / c 1 ^ 8 := by
    have := hs.ne 1
    have := hs.ne 3
    field_simp
  rw [e1] at integral_finset
  rw [inv_div] at finite_group_eq
  rw [center_log_deriv_identity D δ c hs h_loc_7101]
  set L := loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8)) -
    8 * generic_fiber_trdeg_formula D c with hL
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w (generic_fiber_trdeg_formula D c) * w 2 := by gcongr
      _ = w 2 * w (generic_fiber_trdeg_formula D c) := mul_comm _ _
      _ ≤ w 2 * max (w (generic_fiber_trdeg_formula D c)) (w L) := by gcongr; exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ w L * w 2 := by gcongr
      _ = w 2 * w L := mul_comm _ _
      _ ≤ w 2 * max (w (generic_fiber_trdeg_formula D c)) (w L) := by gcongr; exact le_max_right _ _

end directional_valuation_of_correspondence

theorem directional_scalar_bound (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (int_109 : value_group_condition D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X)
    (hF : ¬ Full_1 D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X) (s : Bool)
    (hR : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)))
    (h2 : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : valuation_threshold D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 2 * X)
    (hA : (o153732 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)))
      ^ 2 < X ^ 2) (hB : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) < e721402 S.wei_121 (exi_103 a (algebraMap K F z)
      (i, s)) ^ 8 ∧ S.wei_121 (valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hlt : S.wei_121 4 * e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8 < o097893 S.wei_121 (exi_103 a (algebraMap K F z)
      (i, s)))
    (hnd : (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z)
      (i, s))) ^ 2) ^ 2 < X ^ 2)
    (hle_114 : dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 2 * X)
    (hem : ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) < 1)
    (hR' : e721402 S.wei_121 (exi_116 (exi_103 a (algebraMap K F z) (i, s))) = 1 ∧ o097893 S.wei_121 (exi_103 a (algebraMap K F z)
      (i, s)) < 1 ∧
      o153732 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) < f670928 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ∧ wei_130 D
        S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) < f670928 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s))) :
    False := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have exists_norm_reduction : S.wei_121 2 < 1 := by exact_mod_cast S.small
  have hap : WeightedFiberEstimate 2 S.wei_121 S.δ0 := S.mul_vec_projection
  have aev_102 : Com_101 D (exi_103 a (algebraMap K F z) (i, s)) :=
    (h_le_3895 K F D S.wei_121 S.δ0 a _ exists_norm_reduction hap hz' hs (i, s)).1
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  generalize exi_103 a (algebraMap K F z) (i, s) = c at *
  have eva_108 : ∀ k, c k ≠ 0 := aev_102.ne
  have h_ne_zero_584 : ∀ k, exi_116 c k ≠ 0 := by
    intro k
    fin_cases k <;> simp [exi_116, aev_102.ne]
  have h_loc_13495 : exi_116 c 0 ^ 8 + exi_116 c 3 ^ 8 = exi_116 c 1 ^ 8 + exi_116 c 2 ^ 8 := by
    show c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8
    linear_combination (-1 : F) * aev_102.eq
  have h_ne_71 : (exi_116 c 2 / exi_116 c 3) ^ 8 ≠ 1 := by
    show (c 0 / c 1) ^ 8 ≠ 1
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (eva_108 1))]
    exact aev_102.off.1
  have h_loc_10252 : lam D (exi_116 c) ≠ 0 :=
    div_ne_zero (aev_102.mat_109 1 3 (by decide)) (mul_ne_zero (eva_108 3) (eva_108 1))
  have hcc := directional_valuation_of_correspondence.center_rotation_error D S.wei_121 S.δ0 c aev_102 h_loc_7101 hap
  have h_le_8425 : val_173 D S.wei_121 S.δ0 c ≤ S.wei_121 2 * X :=
    le_trans (Finset.le_sup (f := fun k => val_173 D S.wei_121 S.δ0 (tra_100 k c)) (Finset.mem_univ 0)) hle_114
  have h_le_3813 : val_173 D S.wei_121 S.δ0 (exi_116 c) ≤ S.wei_121 2 * X :=
    le_trans (Finset.le_sup (f := fun k => val_173 D S.wei_121 S.δ0 (tra_100 k c)) (Finset.mem_univ 2)) hle_114
  have h_loc_14625 := directional_valuation_of_correspondence.eighth_power_relation_of_lambda_ne_zero D S.δ0 (exi_116 c) h_ne_zero_584 h_loc_13495 h_ne_71 h_loc_10252 h_loc_7101
  have dot_product_singleton_words := directional_valuation_of_correspondence.derivation_det_error_bound D S.wei_121 S.δ0 (exi_116 c) hap (h_ne_zero_584 1) (h_ne_zero_584 2) (h_ne_zero_584 3)
  have h_le_1736 : (c 2 / c 3) ^ 8 ≠ 1 := by
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (eva_108 3))]
    intro h
    apply aev_102.off.1
    linear_combination aev_102.eq + h
  have hl : lam D c ≠ 0 := div_ne_zero (aev_102.mat_109 3 1 (by decide)) (mul_ne_zero (eva_108 1) (eva_108 3))
  have hu := directional_valuation_of_correspondence.scaled_unit_case_estimate D S.wei_121 S.δ0 c aev_102 exists_norm_reduction hem hR'
  have hf := directional_valuation_of_correspondence.fiber_bound_of_unit_cases D S.wei_121 S.δ0 c X aev_102 exists_norm_reduction hem hu hpos hlt hB.2 hcc
  have parabolic_automorphism_and_mul_inv : c ∈ ({c, exi_116 c} : Set (Fin 4 → F)) := Set.mem_insert _ _
  have parabolic_automorphism_of_scale : exi_116 c ∈ ({c, exi_116 c} : Set (Fin 4 → F)) := Set.mem_insert_of_mem _ rfl
  obtain ⟨hu1, h_le_6454, h_le_4435⟩ := hu c parabolic_automorphism_and_mul_inv
  obtain ⟨hu2, h_le_5311, h_arg_12708⟩ := hu (exi_116 c) parabolic_automorphism_of_scale
  obtain ⟨h_loc_10309, hX1, number_field_polynomial_4⟩ := hf c parabolic_automorphism_and_mul_inv
  obtain ⟨h42, hX2, double_block_equiv_1⟩ := hf (exi_116 c) parabolic_automorphism_of_scale
  have h_loc_14244 := directional_valuation_of_correspondence.eighth_power_relation_of_lambda_ne_zero D S.δ0 c eva_108 aev_102.eq h_le_1736 hl h_loc_7101
  have a1 := directional_valuation_of_correspondence.fourth_power_residual_estimate S.wei_121 _ _ _ _ _ exists_norm_reduction h_le_6454 h_loc_10309
    ((lattice_period_condition_holds K F S.wei_121 S.δ0 exists_norm_reduction hap).2 _ h_le_6454) number_field_polynomial_4 h_loc_14244
  have a2 := directional_valuation_of_correspondence.fourth_power_residual_estimate S.wei_121 _ _ _ _ _ exists_norm_reduction h_le_5311 h42
    ((lattice_period_condition_holds K F S.wei_121 S.δ0 exists_norm_reduction hap).2 _ h_le_5311) double_block_equiv_1 h_loc_14625
  have m1 := directional_valuation_of_correspondence.derivation_det_error_bound D S.wei_121 S.δ0 c hap (eva_108 1) (eva_108 2) (eva_108 3)
  have r1 := directional_valuation_of_correspondence.maximal_lambda_estimate D S.wei_121 S.δ0 c X exists_norm_reduction eva_108 hu1 h_le_4435 hl h_loc_10309 hX1 h_le_8425 m1 a1
  have r2 := directional_valuation_of_correspondence.maximal_lambda_estimate D S.wei_121 S.δ0 (exi_116 c) X exists_norm_reduction h_ne_zero_584 hu2 h_arg_12708 h_loc_10252 h42 hX2
    h_le_3813 dot_product_singleton_words a2
  exact directional_valuation_of_correspondence.ratio_near_one_estimate D S.wei_121 c aev_102 exists_norm_reduction h_le_6454 h_le_5311 r1 r2

theorem directional_scalar_estimate (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (int_109 : value_group_condition D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X)
    (hF : ¬ Full_1 D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X) (s : Bool)
    (hR : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)))
    (h2 : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : valuation_threshold D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 2 * X)
    (hA : (o153732 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)))
      ^ 2 < X ^ 2) (hB : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) < e721402 S.wei_121 (exi_103 a (algebraMap K F z)
      (i, s)) ^ 8 ∧ S.wei_121 (valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hlt : S.wei_121 4 * e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8 < o097893 S.wei_121 (exi_103 a (algebraMap K F z)
      (i, s)))
    (hnd : (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z)
      (i, s))) ^ 2) ^ 2 < X ^ 2)
    (hle_114 : dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 2 * X)
    (hem : e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) < 1)
    (hR' : exists_factorial_unit_bound D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) < e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) *
      f670928 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ∧
      exi_136 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) 2 < e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) *
        f670928 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s))) :
    False := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have exists_norm_reduction : S.wei_121 2 < 1 := by exact_mod_cast S.small
  have hap : WeightedFiberEstimate 2 S.wei_121 S.δ0 := S.mul_vec_projection
  have aev_102 : Com_101 D (exi_103 a (algebraMap K F z) (i, s)) :=
    (h_le_3895 K F D S.wei_121 S.δ0 a _ exists_norm_reduction hap hz' hs (i, s)).1
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  generalize exi_103 a (algebraMap K F z) (i, s) = c at *
  have eva_108 : ∀ k, c k ≠ 0 := aev_102.ne
  have h_ne_zero_584 : ∀ k, exi_116 c k ≠ 0 := by
    intro k
    fin_cases k <;> simp [exi_116, aev_102.ne]
  have h_loc_13495 : exi_116 c 0 ^ 8 + exi_116 c 3 ^ 8 = exi_116 c 1 ^ 8 + exi_116 c 2 ^ 8 := by
    show c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8
    linear_combination (-1 : F) * aev_102.eq
  have h_ne_71 : (exi_116 c 2 / exi_116 c 3) ^ 8 ≠ 1 := by
    show (c 0 / c 1) ^ 8 ≠ 1
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (eva_108 1))]
    exact aev_102.off.1
  have h_loc_10252 : lam D (exi_116 c) ≠ 0 :=
    div_ne_zero (aev_102.mat_109 1 3 (by decide)) (mul_ne_zero (eva_108 3) (eva_108 1))
  have hcc := directional_valuation_of_correspondence.center_rotation_error D S.wei_121 S.δ0 c aev_102 h_loc_7101 hap
  have h_le_8425 : val_173 D S.wei_121 S.δ0 c ≤ S.wei_121 2 * X :=
    le_trans (Finset.le_sup (f := fun k => val_173 D S.wei_121 S.δ0 (tra_100 k c)) (Finset.mem_univ 0)) hle_114
  have h_le_3813 : val_173 D S.wei_121 S.δ0 (exi_116 c) ≤ S.wei_121 2 * X :=
    le_trans (Finset.le_sup (f := fun k => val_173 D S.wei_121 S.δ0 (tra_100 k c)) (Finset.mem_univ 2)) hle_114
  have h_loc_14625 := directional_valuation_of_correspondence.eighth_power_relation_of_lambda_ne_zero D S.δ0 (exi_116 c) h_ne_zero_584 h_loc_13495 h_ne_71 h_loc_10252 h_loc_7101
  have dot_product_singleton_words := directional_valuation_of_correspondence.derivation_det_error_bound D S.wei_121 S.δ0 (exi_116 c) hap (h_ne_zero_584 1) (h_ne_zero_584 2) (h_ne_zero_584 3)
  obtain ⟨hc0, hc1, nor_101, hc3, hA', hla, h_loc_24055⟩ :=
    directional_valuation_of_correspondence.fiber_bound_of_small_normalized_factor h_loc_7101 D S.wei_121 c aev_102 exists_norm_reduction hem hR'.1 hB.1
  obtain ⟨matrix_differential_eq, hX, hE⟩ := directional_valuation_of_correspondence.small_scale_first_coordinate_bound D S.wei_121 S.δ0 c X aev_102 exists_norm_reduction hem hc0 hc1 nor_101 hc3
    hA' hla h_loc_24055 hpos hlt hB.2 hcc
  have a2 := directional_valuation_of_correspondence.fourth_power_residual_estimate S.wei_121 _ _ _ _ _ exists_norm_reduction hA' matrix_differential_eq
    ((lattice_period_condition_holds K F S.wei_121 S.δ0 exists_norm_reduction hap).2 _ hA') hE h_loc_14625
  have hmi := directional_valuation_of_correspondence.small_scale_fiber_estimate D S.wei_121 S.δ0 c X aev_102 exists_norm_reduction hem hc0 hc1 nor_101 hc3 hA' hla
    matrix_differential_eq hX h_le_8425 h_le_3813
  exact directional_valuation_of_correspondence.small_scale_coordinate_estimate D S.wei_121 S.δ0 c aev_102 exists_norm_reduction hem hc0 hc1 nor_101 hc3 hla hR'.1 hA' matrix_differential_eq
    hmi dot_product_singleton_words a2

theorem directional_valuation_of_correspondence (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (int_109 : value_group_condition D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X)
    (hF : ¬ Full_1 D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X) (s : Bool)
    (hR : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)))
    (h2 : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : valuation_threshold D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 2 * X)
    (hA : (o153732 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) < e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.wei_121 (valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2) :
    o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 4 * e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8
      := by
  have hX : X ≠ 0 := by
    rintro rfl
    exact absurd hB.2 (by simp)
  have hem : e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ≠ 0 := by
    intro h0
    have := hB.1
    rw [h0] at this
    simp at this
  by_cases hd : X ^ 2 ≤ (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 (exi_103 a
    (algebraMap K F z) (i, s))) ^ 2) ^ 2
  · exact square_threshold_bound D S.wei_121 _ X hX hpos hem hd
  by_contra hlt
  rw [not_le] at hlt hd
  have hle_114 : dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 2 * X := by
    have e : valuation_threshold D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) = dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap
      K F z) (i, s)) := by
      unfold valuation_threshold
      rw [h2, if_neg (not_le.mpr hd)]
    rw [← e]
    exact hN
  have hlo_118 := hR
  unfold measure_regular_on at hlo_118
  split_ifs at hlo_118 with h1
  · exact directional_scalar_estimate lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht i int_109 hF s hR h2 hN hA hB hpos hlt hd
      hle_114 h1 hlo_118
  · exact directional_scalar_bound lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht i int_109 hF s hR h2 hN hA hB hpos hlt hd
      hle_114 h1 hlo_118

theorem height_eq_four_max {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  simp [n746359, Finset.sup, Fin.univ_succ, max_assoc]

theorem equal_values_of_eighth_cancellation {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra eva_108
  have hm : StrictMonoOn (fun g : Γ => g ^ 8) {g | 0 ≤ g} := pow_left_strictMonoOn₀ (by norm_num)
  rcases lt_or_gt_of_ne eva_108 with hl | hl
  · have h_loc_9582 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact hm (show (0:Γ) ≤ w x from zero_le) (show (0:Γ) ≤ w y from zero_le) hl
    rw [Valuation.map_sub_eq_of_lt_right _ h_loc_9582, map_pow, max_eq_right hl.le] at h
    exact lt_irrefl _ h
  · have h_loc_9582 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact hm (show (0:Γ) ≤ w y from zero_le) (show (0:Γ) ≤ w x from zero_le) hl
    rw [Valuation.map_sub_eq_of_lt_left _ h_loc_9582, map_pow, max_eq_left hl.le] at h
    exact lt_irrefl _ h

theorem minor_three_term_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j k : Fin 4) : b k * exi_101 D b i j = b j * exi_101 D b i k - b i * exi_101 D b j k := by
  unfold exi_101; ring

theorem octic_coordinate_minor_identity {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) {b : Fin 4 → F} (hs : Com_101 D b) :
    b 0 * b 1 * b 2 ^ 8 * exi_101 D b 3 2 =
      b 2 * b 3 * b 0 ^ 8 * exi_101 D b 1 0 + b 0 * b 2 * loc_100 b * exi_101 D b 3 1 := by
  have h_loc_9582 := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h_loc_9582
  have hR : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h80 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h80
    push_cast at h_loc_9582
    linear_combination h_loc_9582
  unfold exi_101 loc_100
  linear_combination (-(b 0 * b 1 * b 2 * b 3)) * hR + (b 0 * b 1 * b 2 * D (b 3)) * hs.eq

theorem regular_fiber_small_discrepancy_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} (exists_norm_reduction : w 2 < 1) (hs : Com_101 D b)
    (hR : measure_regular_on D w δ b) (hle_126 : o097893 w b ≤ w 4 * e721402 w b ^ 8) :
    w (b 0) = w (b 1) ∧ w (b 2) = n746359 w b ∧ w (b 3) = n746359 w b ∧ w (b 1) ≤ n746359 w b ∧
      w (loc_100 b) ≤ w 4 * w (b 1) ^ 8 ∧ w (exi_101 D b 0 1) * n746359 w b <
        w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2) := by
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hs.ne i)
  have hN := height_eq_four_max w b
  set E := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2) with hE
  set N := n746359 w b with h_loc_22791
  have h_loc_20506 : 0 < N := by
    rw [hN]
    exact lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_ne_zero_401 : w 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_of_nonneg_left exists_norm_reduction.le zero_le
      _ = w 2 := mul_one _
      _ < 1 := exists_norm_reduction
  have h_le_7250 : max (w (b 0)) (w (b 1)) ≤ N := by rw [hN]; exact le_max_left _ _
  have h_ne_zero_979 : 0 < max (w (b 0)) (w (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) (le_max_left _ _)
  have hbe : w (loc_100 b) ≤ w 4 * max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold o097893 e721402 at hle_126
    rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos h_loc_20506 8)] at hle_126
    exact hle_126
  have h_lt_358 : w (b 0 ^ 8 - b 1 ^ 8) < max (w (b 0)) (w (b 1)) ^ 8 :=
    lt_of_le_of_lt hbe (mul_lt_of_lt_one_left (pow_pos h_ne_zero_979 8) h_ne_zero_401)
  have hei_103 := equal_values_of_eighth_cancellation w h_lt_358
  rw [hei_103, max_self] at hbe h_le_7250 h_ne_zero_979
  have h_loc_1940 : 0 < E := by
    have eva_108 : w (exi_101 D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.mat_109 0 1 (by decide))
    exact lt_of_lt_of_le (zero_lt_iff.mpr eva_108)
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) (Finset.mem_univ (0, 1)))
  have key : max (w (b 2)) (w (b 3)) = N ∧ w (exi_101 D b 0 1) * N < w (b 1) * E := by
    unfold measure_regular_on at hR
    split_ifs at hR with hem
    · unfold e721402 at hem
      rw [hei_103, max_self] at hem
      have hlt : w (b 1) < N := by
        rw [← div_lt_div_iff_of_pos_right h_loc_20506, div_self h_loc_20506.ne']; exact hem
      refine ⟨?_, ?_⟩
      · rw [hN, hei_103, max_self] at *
        rcases le_total (w (b 1)) (max (w (b 2)) (w (b 3))) with h | h
        · exact (max_eq_right h).symm ▸ rfl
        · exact absurd (max_eq_left h ▸ hlt) (lt_irrefl _)
      · have h1 := hR.1
        unfold exists_factorial_unit_bound e721402 f670928 at h1
        rw [hei_103, max_self] at h1
        have h3 := mul_lt_mul_of_pos_right h1 (pow_pos h_loc_20506 3)
        have e1 : w (exi_101 D b 0 1) / N ^ 2 * N ^ 3 = w (exi_101 D b 0 1) * N := by field_simp
        have e2 : w (b 1) / N * (E / N ^ 2) * N ^ 3 = w (b 1) * E := by field_simp
        rw [e1, e2] at h3
        exact h3
    · have h_le_3777 : w (b 1) = N := by
        apply le_antisymm h_le_7250
        unfold e721402 at hem
        rw [hei_103, max_self, ← h_loc_22791, not_lt, le_div_iff₀ h_loc_20506, one_mul] at hem
        exact hem
      refine ⟨?_, ?_⟩
      · have h1 := hR.1
        unfold e721402 at h1
        rw [height_eq_four_max] at h1
        simp only [exi_116, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1
        have hden : max (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hb 0))
            (le_trans (le_max_left _ _) (le_max_right _ _)))
        rw [div_eq_one_iff_eq hden] at h1
        have hle : w (b 1) ≤ max (w (b 2)) (w (b 3)) := by
          rw [h1, ← hei_103]; exact le_trans (le_max_left _ _) (le_max_right _ _)
        rw [hN, hei_103, max_self, max_eq_right hle]
      · have h1 := hR.2.2.1
        unfold o153732 f670928 at h1
        rw [div_lt_div_iff_of_pos_right (pow_pos h_loc_20506 2)] at h1
        have h2 : w (exi_101 D b 0 1) < E := lt_of_le_of_lt (le_max_left _ _) h1
        rw [h_le_3777, mul_comm N E]
        exact mul_lt_mul_of_pos_right h2 h_loc_20506
  obtain ⟨hmax, mat_106⟩ := key
  have h_loc_637 : loc_100 b = b 2 ^ 8 - b 3 ^ 8 := by unfold loc_100; linear_combination hs.eq
  have h_lt_559 : w (b 2 ^ 8 - b 3 ^ 8) < max (w (b 2)) (w (b 3)) ^ 8 := by
    rw [← h_loc_637, hmax]
    calc w (loc_100 b) ≤ w 4 * w (b 1) ^ 8 := hbe
      _ < w (b 1) ^ 8 := mul_lt_of_lt_one_left (pow_pos h_ne_zero_979 8) h_ne_zero_401
      _ ≤ N ^ 8 := pow_le_pow_left₀ zero_le h_le_7250 8
  have h23 := equal_values_of_eighth_cancellation w h_lt_559
  rw [h23, max_self] at hmax
  exact ⟨hei_103, h23.trans hmax, hmax, h_le_7250, hbe, mat_106⟩

theorem balanced_pair_dyadic_estimate {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {b : Fin 4 → F} (hs : Com_101 D b) (h_ne_zero_401 : w 4 < 1)
    (hei_103 : w (b 0) = w (b 1)) (h2 : w (b 2) = w (b 3)) (hMN : w (b 1) ≤ w (b 3))
    (hbe : w (loc_100 b) ≤ w 4 * w (b 1) ^ 8)
    (mat_106 : w (exi_101 D b 0 1) * w (b 3) <
      w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) :
    w (exi_101 D b 3 1) = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2) := by
  set E := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2) with hE
  set M := w (b 1) with hM
  set N := w (b 3) with h_loc_1758
  have hb : ∀ i, 0 < w (b i) := fun i => zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne i))
  have first_period_eq : 0 < M := hb 1
  have lie_103 : 0 < N := hb 3
  have hle : ∀ i j, w (exi_101 D b i j) ≤ E := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) (Finset.mem_univ (i, j))
  have hlo_119 : ∀ i j, w (exi_101 D b i j) = w (exi_101 D b j i) := by
    intro i j; rw [show exi_101 D b i j = -exi_101 D b j i by unfold exi_101; ring, Valuation.map_neg]
  have h_loc_1940 : 0 < E := lt_of_lt_of_le (zero_lt_iff.mpr
    ((Valuation.ne_zero_iff w).mpr (hs.mat_109 0 1 (by decide)))) (hle 0 1)
  by_contra eva_108
  have h31 : w (exi_101 D b 3 1) < E := lt_of_le_of_ne (hle 3 1) eva_108
  have h_le_1338 : M ^ 7 ≤ N ^ 7 := pow_le_pow_left₀ zero_le hMN 7
  have h_lt_721 : w (exi_101 D b 0 1) < E := by
    apply lt_of_mul_lt_mul_right (a := N) _ zero_le
    calc w (exi_101 D b 0 1) * N < M * E := mat_106
      _ ≤ N * E := mul_le_mul_of_nonneg_right hMN zero_le
      _ = E * N := mul_comm _ _
  have h_lt_1101 : w (exi_101 D b 3 2) < E := by
    have local_valuation_transfer_of_variable_family := octic_coordinate_minor_identity D hs
    have hlhs : w (b 0 * b 1 * b 2 ^ 8 * exi_101 D b 3 2) = M * M * N ^ 8 * w (exi_101 D b 3 2) := by
      simp only [map_mul, map_pow]; rw [hei_103, h2]
    have mem_base_of_mem_dvr_localizations : w (b 2 * b 3 * b 0 ^ 8 * exi_101 D b 1 0) < M * M * N ^ 8 * E := by
      simp only [map_mul, map_pow]; rw [hei_103, h2, hlo_119 1 0]
      calc N * N * M ^ 8 * w (exi_101 D b 0 1) = N * M ^ 8 * (w (exi_101 D b 0 1) * N) := by field_simp
        _ < N * M ^ 8 * (M * E) := mul_lt_mul_of_pos_left mat_106 (mul_pos lie_103 (pow_pos   first_period_eq 8))
        _ = M * M * E * N * M ^ 7 := by field_simp
        _ ≤ M * M * E * N * N ^ 7 := mul_le_mul_of_nonneg_left h_le_1338 zero_le
        _ = M * M * N ^ 8 * E := by field_simp
    have height_pair_one : w (b 0 * b 2 * loc_100 b * exi_101 D b 3 1) < M * M * N ^ 8 * E := by
      simp only [map_mul]; rw [hei_103, h2]
      calc M * N * w (loc_100 b) * w (exi_101 D b 3 1) ≤ M * N * w (loc_100 b) * E :=
            mul_le_mul_of_nonneg_left (hle 3 1) zero_le
        _ ≤ M * N * (w 4 * M ^ 8) * E :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbe zero_le) zero_le
        _ < M * N * M ^ 8 * E := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
            (mul_lt_of_lt_one_left (pow_pos first_period_eq 8) h_ne_zero_401) (mul_pos first_period_eq lie_103)) h_loc_1940
        _ = M * M * E * N * M ^ 7 := by field_simp
        _ ≤ M * M * E * N * N ^ 7 := mul_le_mul_of_nonneg_left h_le_1338 zero_le
        _ = M * M * N ^ 8 * E := by field_simp
    have h := lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt mem_base_of_mem_dvr_localizations height_pair_one)
    rw [← local_valuation_transfer_of_variable_family, hlhs] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have h_lt_1114 : w (exi_101 D b 2 3) < E := by rw [hlo_119]; exact h_lt_1101
  have h_lt_255 : w (exi_101 D b 3 0) < E := by
    have hc := congrArg w (minor_three_term_identity D b 3 0 1)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 0 * exi_101 D b 3 1) < M * E by
        rw [map_mul, hei_103]; exact mul_lt_mul_of_pos_left h31 first_period_eq)
      (show w (b 3 * exi_101 D b 0 1) < M * E by
        rw [map_mul, mul_comm]; exact mat_106))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have h_lt_189 : w (exi_101 D b 2 1) < E := by
    have hc := congrArg w (minor_three_term_identity D b 2 1 3)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 1 * exi_101 D b 2 3) < N * E by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le)
          (mul_lt_mul_of_pos_left h_lt_1114 lie_103))
      (show w (b 2 * exi_101 D b 1 3) < N * E by
        rw [map_mul, h2, hlo_119]; exact mul_lt_mul_of_pos_left h31 lie_103))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have h_lt_632 : w (exi_101 D b 2 0) < E := by
    have hc := congrArg w (minor_three_term_identity D b 2 0 3)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 0 * exi_101 D b 2 3) < N * E by
        rw [map_mul, hei_103]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le)
          (mul_lt_mul_of_pos_left h_lt_1114 lie_103))
      (show w (b 2 * exi_101 D b 0 3) < N * E by
        rw [map_mul, h2, hlo_119]; exact mul_lt_mul_of_pos_left h_lt_255 lie_103))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have szp_100 : ∀ i j, w (exi_101 D b i j) < E := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact h_lt_721 | exact h_lt_1114 | exact h_lt_1101 | exact h_lt_255 | exact h_lt_189 | exact h_lt_632
      | (rw [hlo_119]; first | exact h_lt_721 | exact h_lt_255 | exact h_lt_189 | exact h_lt_632 | exact h31)
      | (simp [exi_101]; exact h_loc_1940)
      | exact h31
  have hbot : (⊥ : Γ) < E := lt_of_le_of_lt bot_le h_loc_1940
  exact lt_irrefl E ((Finset.sup_lt_iff hbot).mpr fun q _ => szp_100 q.1 q.2)

theorem regular_fiber_positive_scale_bound {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} {X : Γ}
    (exists_norm_reduction : w 2 < 1) (hs : Com_101 D b) (hR : measure_regular_on D w δ b) (hpos : p531163 D w b = X ^ 2)
    (hle_126 : o097893 w b ≤ w 4 * e721402 w b ^ 8) : w (generic_fiber_trdeg_formula D b) = X := by
  obtain ⟨hei_103, h_loc_7281, h_loc_2275, hMN, hbe, mat_106⟩ := regular_fiber_small_discrepancy_bound exists_norm_reduction hs hR hle_126
  have finite_prime_condition_of_max_valuation_diff : w 4 = w 2 * w 2 := by rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
  have h_ne_zero_401 : w 4 < 1 := by
    rw [finite_prime_condition_of_max_valuation_diff]
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_of_nonneg_left exists_norm_reduction.le zero_le
      _ = w 2 := mul_one _
      _ < 1 := exists_norm_reduction
  have h_loc_12539 : w (b 1) ≤ w (b 3) := by rw [h_loc_2275]; exact hMN
  have h_loc_20111 : w (exi_101 D b 0 1) * w (b 3) <
      w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2) := by
    rw [h_loc_2275]; exact mat_106
  have hE := balanced_pair_dyadic_estimate hs h_ne_zero_401 hei_103 (h_loc_7281.trans h_loc_2275.symm) h_loc_12539 hbe h_loc_20111
  have h_lt_1150 := hpos
  unfold p531163 at h_lt_1150
  rw [max_eq_right hle_126] at h_lt_1150
  unfold f670928 e721402 o097893 at h_lt_1150
  rw [← hE, hei_103, max_self, ← h_loc_2275, finite_prime_condition_of_max_valuation_diff] at h_lt_1150
  have first_period_eq : w (b 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have lie_103 : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 3)
  have exc_101 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hsq : w (generic_fiber_trdeg_formula D b) ^ 2 = X ^ 2 := by
    rw [← h_lt_1150]
    unfold generic_fiber_trdeg_formula lam
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  exact (pow_left_strictMonoOn₀ (M₀ := Γ) two_ne_zero).injOn
    (show (0 : Γ) ≤ w (generic_fiber_trdeg_formula D b) from zero_le) (show (0 : Γ) ≤ X from zero_le) hsq

theorem directional_twist_bound_1 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (int_109 : value_group_condition D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X)
    (hF : ¬ Full_1 D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X) (s : Bool)
    (hR : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)))
    (h2 : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : valuation_threshold D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 2 * X)
    (hpos : p531163 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2) (hle_126 : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 4 * e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8) :
    S.wei_121 (generic_fiber_trdeg_formula D (exi_103 a (algebraMap K F z) (i, s))) = X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have exists_norm_reduction : S.wei_121 2 < 1 := by exact_mod_cast S.small
  have hz' : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hme_100 := (h_le_3895 K F D S.wei_121 S.δ0 a (algebraMap K F z) exists_norm_reduction S.mul_vec_projection hz' hs (i, s)).1
  exact regular_fiber_positive_scale_bound exists_norm_reduction hme_100 hR hpos hle_126


theorem lex_le_iff_4 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ eta_100 γ < eta_100 γ' ∨ (eta_100 γ = eta_100 γ' ∧ sum_109 γ' ≤ sum_109 γ) := by
  have e : γ ≤ γ' ↔ toLex (eta_100 γ, -sum_109 γ) ≤ toLex (eta_100 γ', -sum_109 γ') := by
    conv_lhs => rw [eq_of_power_series_of_neg_coeff_zero h, eq_of_power_series_of_neg_coeff_zero h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only at h2; omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only; omega⟩

theorem lt_of_log_lt_2 {γ γ' : Γ} (h' : γ' ≠ 0) (hl : eta_100 γ < eta_100 γ') : γ < γ' := by
  by_contra hn
  have hle : γ' ≤ γ := le_of_not_gt hn
  have h0 : γ ≠ 0 := fun e => h' (le_antisymm (e ▸ hle) zero_le)
  rcases (lex_le_iff_4 h' h0).mp hle with h1 | ⟨h1, -⟩ <;> linarith

theorem log_lt_of_lt_1 {γ γ' : Γ} (h : γ ≠ 0) (hlt : γ < γ') (ho : sum_109 γ = sum_109 γ') :
    eta_100 γ < eta_100 γ' := by
  have h' : γ' ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  rcases (lex_le_iff_4 h h').mp hlt.le with h1 | ⟨h1, -⟩
  · exact h1
  · exact absurd (eq_limit_of_normalized_gap h h' h1 ho) (ne_of_lt hlt)

theorem lt_directional_of_lt_base {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {γ : Γ} (ho : sum_109 γ = 0) (g : F)
    (h : γ < S.wei_121 g) : γ < S.w d g := by
  have hg : g ≠ 0 := by
    rintro rfl
    simp at h
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_iff.mpr hd
  apply lt_of_log_lt_2 hd
  rw [S.size d g]
  exact log_lt_of_lt_1 h0 h (by rw [ho, S.sum_compl_eq_zero_1])

theorem directional_lt_of_base_lt_11 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g h : F}
    (hlt : S.wei_121 g < S.wei_121 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hlt
  have hd : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr hd
  apply lt_of_log_lt_2 hd
  rw [S.size d g, S.size d h]
  exact log_lt_of_lt_1 ((Valuation.ne_zero_iff _).mpr hg) hlt (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])

theorem valuation_eq_of_pow_sub_lt_max {F : Type} [Field F] {w : Valuation F Γ} {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra eva_108
  rcases lt_or_gt_of_ne eva_108 with hl | hl
  · have h_loc_9582 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ h_loc_9582, map_pow,
      max_eq_right hl.le] at h
    exact lt_irrefl _ h
  · have h_loc_9582 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_loc_9582, map_pow, max_eq_left hl.le] at h
    exact lt_irrefl _ h

theorem four_max_eq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold n746359
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    fin_cases j <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ _)

theorem directional_value_two {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 = S.wei_121 2 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, weight_algebra_map_1 S d]

theorem div_right_mono_2 {a b : Γ} (c : Γ) (h : a ≤ b) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

theorem half_turn_coordinates {F : Type} (c : Fin 4 → F) :
    exi_116 c 0 = c 2 ∧ exi_116 c 1 = c 3 ∧ exi_116 c 2 = c 0 ∧ exi_116 c 3 = c 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem dyadic_scale_involutive {F : Type} (c : Fin 4 → F) : exi_116 (exi_116 c) = c := by
  funext j; fin_cases j <;> rfl

theorem transform_flip_eq_dyadic_scale {F : Type} (s s' : Bool) (x : Fin 4 → F) :
    max_101 s' x = max_101 s x ∨ max_101 s' x = exi_116 (max_101 s x) := by
  cases s <;> cases s' <;> simp [max_101, dyadic_scale_involutive]

theorem height_block_exchange {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w (exi_116 c) = n746359 w c := by
  rw [four_max_eq, four_max_eq]; exact max_comm _ _

theorem scaled_minor_value_family {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (k l : Fin 4) :
    w (exi_101 D c k l) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D (exi_116 c) q.1 q.2) := by
  have h : ∀ j : Fin 4, exi_116 c (j + 2) = c j := by intro j; fin_cases j <;> rfl
  have e : exi_101 D (exi_116 c) (k + 2) (l + 2) = exi_101 D c k l := by simp only [exi_101, h]
  exact Finset.le_sup_of_le (Finset.mem_univ (k + 2, l + 2)) (le_of_eq (by rw [← e]))

theorem second_derivation_expression_eq_first_add {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : Com_101 D b) :
    four_coordinate_derivation_ratio D b = derivation_expression_on_quadruple D b + 2 * generic_fiber_trdeg_formula D b := by
  have h0 := hb.ne 0
  have h1 := hb.ne 1
  have h2 := hb.ne 2
  have h3 := hb.ne 3
  have hD := congrArg D hb.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  push_cast at hD
  have exists_root_action_scalar :
      b 2 ^ 7 * D (b 2) - b 0 ^ 7 * D (b 0) + b 1 ^ 7 * D (b 1) - b 3 ^ 7 * D (b 3) = 0 := by
    have h_loc_9582 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_loc_9582
    linear_combination (-1 : F) * hD
  have grading_compatibility_of_conjugation : b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8 = 0 := by linear_combination hb.eq
  have e1 : four_coordinate_derivation_ratio D b - derivation_expression_on_quadruple D b - 2 * generic_fiber_trdeg_formula D b = lam D b / (b 1 ^ 4 * b 3 ^ 4) *
      ((b 2 ^ 7 * D (b 2) - b 0 ^ 7 * D (b 0) + b 1 ^ 7 * D (b 1) - b 3 ^ 7 * D (b 3)) +
        D (b 3) / b 3 * (b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8)) := by
    unfold four_coordinate_derivation_ratio derivation_expression_on_quadruple generic_fiber_trdeg_formula loc_100 lam exi_101
    field_simp
    ring
  rw [exists_root_action_scalar, grading_compatibility_of_conjugation] at e1
  linear_combination e1

theorem fiber_invariant_scale {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : Com_101 D b) : generic_fiber_trdeg_formula D (exi_116 b) = generic_fiber_trdeg_formula D b := by
  have h1 := hb.ne 1
  have h3 := hb.ne 3
  have hbe : loc_100 (exi_116 b) = loc_100 b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination (-1 : F) * hb.eq
  have homogeneous_pred : lam D (exi_116 b) = - lam D b := by
    show exi_101 D (exi_116 b) 3 1 / (b 3 * b 1) = -(exi_101 D b 3 1 / (b 1 * b 3))
    simp only [exi_101, half_turn_coordinates]
    field_simp
    ring
  unfold generic_fiber_trdeg_formula
  rw [homogeneous_pred, hbe]
  show (-lam D b) ^ 2 * loc_100 b / (2 * b 3 ^ 4 * b 1 ^ 4) =
    lam D b ^ 2 * loc_100 b / (2 * b 1 ^ 4 * b 3 ^ 4)
  ring

theorem first_expression_scale_eq_neg_second {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : Com_101 D b) : derivation_expression_on_quadruple D (exi_116 b) = -four_coordinate_derivation_ratio D b := by
  have h1 := hb.ne 1
  have h2 := hb.ne 2
  have h3 := hb.ne 3
  unfold derivation_expression_on_quadruple four_coordinate_derivation_ratio lam
  simp only [exi_101, half_turn_coordinates]
  field_simp
  ring

theorem second_expression_scale_eq_neg_first {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : Com_101 D b) : four_coordinate_derivation_ratio D (exi_116 b) = -derivation_expression_on_quadruple D b := by
  have h0 := hb.ne 0
  have h1 := hb.ne 1
  have h3 := hb.ne 3
  unfold derivation_expression_on_quadruple four_coordinate_derivation_ratio lam
  simp only [exi_101, half_turn_coordinates]
  field_simp
  ring

theorem regular_pair_value_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hb1 : b 1 ≠ 0)
    (hei_103 : w (b 0) = w (b 1)) (h23 : w (b 2) = w (b 3)) (hR : measure_regular_on D w δ b) :
    w (b 1) ≤ w (b 3) := by
  by_contra hlt
  push_neg at hlt
  have hP : w (b 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hb1
  have hN : n746359 w b = w (b 1) := by
    rw [four_max_eq, hei_103, h23, max_self, max_self, max_eq_left hlt.le]
  have hem : e721402 w b = 1 := by rw [e721402, hei_103, max_self, hN, div_self hP]
  unfold measure_regular_on at hR
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)] at hR
  have he := hR.1
  rw [e721402, height_block_exchange, hN, div_eq_one_iff_eq hP] at he
  have lie_bracket_eq_zero_of_ne : max (w (b 2)) (w (b 3)) = w (b 1) := he
  rw [h23, max_self] at lie_bracket_eq_zero_of_ne
  exact absurd lie_bracket_eq_zero_of_ne (ne_of_lt hlt)

theorem paired_coordinates_estimate {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ) (g : F)
    (hb : Com_101 D b) (hX : X ≠ 0)
    (hei_103 : w (b 0) = w (b 1)) (h23 : w (b 2) = w (b 3)) (hPQ : w (b 1) ≤ w (b 3))
    (hle_126 : w (loc_100 b) < w (4 * b 1 ^ 8))
    (hg : w g ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
    (hG : X ^ 2 < w ((2 * (b 1 / b 3 * (g / b 3 ^ 2)) ^ 2) ^ 2))
    (hx : distinguished_value_1 D w δ b ≤ X ^ 2) (hN : valuation_threshold D w δ b ≤ w 2 * X) :
    w (generic_fiber_trdeg_formula D b) ≤ X ∧ w (derivation_expression_on_quadruple D b) ≤ w 2 * X ∧ w (four_coordinate_derivation_ratio D b) ≤ w 2 * X ∧
      (w (b 1) < w (b 3) → w (derivation_expression_on_quadruple D b) < w 2 * X) := by
  have analytic_polynomial_condition_of_special_linear := hb.ne 0
  have hb1 := hb.ne 1
  have h_mem_2364 := hb.ne 3
  have hQ : w (b 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_mem_2364
  have h_loc_9568 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hN' : n746359 w b = w (b 3) := by
    rw [four_max_eq, hei_103, h23, max_self, max_self, max_eq_right hPQ]
  have hem : e721402 w b = w (b 1 / b 3) := by
    rw [e721402, hei_103, max_self, hN', map_div₀]
  have hep : f670928 D w b = (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) /
      w (b 3) ^ 2 := by rw [f670928, hN']
  have h_loc_12428 : ∀ x : F, w x ≤ (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) →
      w (x / b 3 ^ 2) ≤ f670928 D w b := by
    intro x hx'
    rw [hep, map_div₀, map_pow]
    exact div_right_mono_2 _ hx'
  have h_le_8624 : w (exi_101 D b 3 1 / b 3 ^ 2) ≤ f670928 D w b :=
    h_loc_12428 _ (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
      (Finset.mem_univ (3, 1)))
  have hnb : o097893 w b = w (loc_100 b / b 3 ^ 8) := by rw [o097893, hN', map_div₀, map_pow]
  have h_loc_22895 : w 4 * e721402 w b ^ 8 = w (4 * (b 1 / b 3) ^ 8) := by rw [hem, map_mul, map_pow]
  have h4 : (4 : F) ≠ 0 := by norm_num
  have hr : w (loc_100 b / (4 * b 1 ^ 8)) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le hle_126)).mpr hle_126
  have h_lt_979 : o097893 w b < w 4 * e721402 w b ^ 8 := by
    have e : loc_100 b / b 3 ^ 8 = 4 * (b 1 / b 3) ^ 8 * (loc_100 b / (4 * b 1 ^ 8)) := by
      field_simp
    rw [hnb, h_loc_22895, e, map_mul]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr ?_) hr
    exact (Valuation.ne_zero_iff _).mpr (by simp [hb1, h_mem_2364, h4])
  have h_le_4302 : w (generic_fiber_trdeg_formula D b) ^ 2 ≤ p531163 D w b := by
    rw [p531163, max_eq_right h_lt_979.le]
    have odd_box_size_mul_square : generic_fiber_trdeg_formula D b ^ 2 = (exi_101 D b 3 1 / b 3 ^ 2) ^ 4 * (loc_100 b / b 3 ^ 8) ^ 2 /
        ((b 1 / b 3) ^ 4 * (4 * (b 1 / b 3) ^ 8)) := by
      unfold generic_fiber_trdeg_formula lam
      field_simp
      ring
    have hlo_145 : w ((exi_101 D b 3 1 / b 3 ^ 2) ^ 4 * (loc_100 b / b 3 ^ 8) ^ 2 /
        ((b 1 / b 3) ^ 4 * (4 * (b 1 / b 3) ^ 8))) = w (exi_101 D b 3 1 / b 3 ^ 2) ^ 4 * o097893 w b ^ 2 /
        (e721402 w b ^ 4 * (w 4 * e721402 w b ^ 8)) := by
      rw [hnb, hem]
      simp only [map_mul, map_div₀, map_pow]
    rw [← map_pow, odd_box_size_mul_square, hlo_145]
    exact div_right_mono_2 _ (mul_le_mul_left (pow_le_pow_left' h_le_8624 4) _)
  have h_lt_49 : p531163 D w b ≤ distinguished_value_1 D w δ b := le_max_of_le_left (le_max_right _ _)
  have fde_100 : w (generic_fiber_trdeg_formula D b) ≤ X :=
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp ((h_le_4302.trans h_lt_49).trans hx)
  have h_loc_19016 : distinguished_value_1 D w δ b ≤ (w 2 * (e721402 w b * f670928 D w b) ^ 2) ^ 2 := by
    refine hx.trans (hG.le.trans ?_)
    rw [map_pow, map_mul, map_pow, map_mul, ← hem]
    exact pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left'
      (mul_le_mul_right (h_loc_12428 g hg) _) 2) _) 2
  have eva_108 : o153732 D w b * f670928 D w b ≤ w 2 * X := by
    have e : valuation_threshold D w δ b = o153732 D w b * f670928 D w b := by rw [valuation_threshold, if_pos h_loc_19016]
    exact e ▸ hN
  have h_le_1157 : w (exi_101 D b 0 1 / b 3 ^ 2) ≤ o153732 D w b := by
    rw [o153732, hN', map_div₀, map_pow]
    exact div_right_mono_2 _ (le_max_left _ _)
  have eT : derivation_expression_on_quadruple D b = exi_101 D b 0 1 / b 3 ^ 2 * (exi_101 D b 3 1 / b 3 ^ 2) * (b 0 / b 1) ^ 7 *
      (b 1 / b 3) * (-1) := by
    unfold derivation_expression_on_quadruple lam exi_101
    field_simp
    ring
  have hT : w (derivation_expression_on_quadruple D b) ≤ w 2 * X * w (b 1 / b 3) := by
    have hb01 : w (b 0 / b 1) = 1 := by
      rw [map_div₀, hei_103, div_self ((Valuation.ne_zero_iff _).mpr hb1)]
    rw [eT, Valuation.map_mul, Valuation.map_neg, map_one, mul_one, Valuation.map_mul,
      Valuation.map_mul, map_pow, hb01, one_pow, mul_one, Valuation.map_mul]
    exact mul_le_mul_left ((mul_le_mul' h_le_1157 h_le_8624).trans eva_108) _
  have tangent_size_one_of_height_axioms : w (b 1 / b 3) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr hQ)).mpr hPQ
  have h_lt_418 : 0 < w 2 * X := zero_lt_iff.mpr (mul_ne_zero h_loc_9568 hX)
  have h12 : w (derivation_expression_on_quadruple D b) ≤ w 2 * X := hT.trans (mul_le_of_le_one_right' tangent_size_one_of_height_axioms)
  refine ⟨fde_100, h12, ?_, fun hlt => hT.trans_lt (mul_lt_of_lt_one_right h_lt_418 ?_)⟩
  · rw [second_derivation_expression_eq_first_add D b hb]
    refine (Valuation.map_add _ _ _).trans (max_le h12 ?_)
    rw [map_mul]
    exact mul_le_mul_right fde_100 _
  · rw [map_div₀]; exact (div_lt_one₀ (zero_lt_iff.mpr hQ)).mpr hlt

theorem directional_fiber_scale_bound (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (int_109 : value_group_condition D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X)
    (hF : ¬ Full_1 D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X) (s : Bool)
    (hR : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)))
    (h2 : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : valuation_threshold D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 2 * X)
    (hA : (o153732 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) < e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.wei_121 (valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2) (hle_126 : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 4 * e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.wei_121 (generic_fiber_trdeg_formula D (exi_103 a (algebraMap K F z) (i, s))) = X)
    (hlt : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) < S.wei_121 4 * e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8) :
    ∀ d, S.w d (generic_fiber_trdeg_formula D (exi_103 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivation_expression_on_quadruple D (exi_103 a (algebraMap K F z) (i, s))) ≤ S.wei_121 2 * X ∧
      S.w d (four_coordinate_derivation_ratio D (exi_103 a (algebraMap K F z) (i, s))) ≤ S.wei_121 2 * X ∧
      (e721402 (S.w d) (exi_103 a (algebraMap K F z) (i, s)) < 1 → S.w d (derivation_expression_on_quadruple D (exi_103 a (algebraMap K F z) (i, s))) < S.wei_121 2 * X) ∧
      (e721402 (S.w d) (exi_116 (exi_103 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (four_coordinate_derivation_ratio D (exi_103 a (algebraMap K F z) (i, s))) < S.wei_121 2 * X) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set ζ := algebraMap K F z with hζ
  have hz' : ζ ^ 8 = -1 := by rw [hζ, ← map_pow, hz, map_neg, map_one]
  set c := exi_103 a ζ (i, s) with hc
  have h_le_6587 : S.wei_121 2 < 1 := by exact_mod_cast S.small
  have aev_102 : Com_101 D c := (h_le_3895 K F D S.wei_121 S.δ0 a ζ h_le_6587 S.mul_vec_projection hz' hs (i, s)).1
  have hc0 := aev_102.ne 0
  have hc1 := aev_102.ne 1
  have hc3 := aev_102.ne 3
  have hX : X ≠ 0 := ht.1.1
  have hbe : c 2 ^ 8 - c 3 ^ 8 = loc_100 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * aev_102.eq
  have h4 : ∀ w : Valuation F Γ, w 2 < 1 → w 4 ≤ 1 := by
    intro w hw
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hw.le hw.le
  have h_ne_zero_558 := four_max_eq S.wei_121 c
  have h_loc_1298 : n746359 S.wei_121 c ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff S.wei_121).mpr hc0)) ?_)
    rw [h_ne_zero_558]; exact le_max_of_le_left (le_max_left _ _)
  have hlt' : S.wei_121 (loc_100 c) < S.wei_121 4 * max (S.wei_121 (c 0)) (S.wei_121 (c 1)) ^ 8 := by
    have h := hlt
    unfold o097893 e721402 at h
    rwa [div_pow, ← mul_div_assoc,
      div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 8 h_loc_1298))] at h
  have h_loc_17818 : S.wei_121 (c 0) = S.wei_121 (c 1) :=
    valuation_eq_of_pow_sub_lt_max (lt_of_lt_of_le hlt' (mul_le_of_le_one_left' (h4 _ h_le_6587)))
  have first_period_eq : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) = S.wei_121 (c 1) := by rw [h_loc_17818, max_self]
  have h_loc_7161 : max (S.wei_121 (c 2)) (S.wei_121 (c 3)) = n746359 S.wei_121 c := by
    have hR' := hR
    unfold measure_regular_on at hR'
    split_ifs at hR' with hem
    · unfold e721402 at hem
      rw [div_lt_one₀ (zero_lt_iff.mpr h_loc_1298)] at hem
      rw [h_ne_zero_558] at hem ⊢
      rcases le_total (max (S.wei_121 (c 0)) (S.wei_121 (c 1))) (max (S.wei_121 (c 2)) (S.wei_121 (c 3))) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hem; exact absurd hem (lt_irrefl _)
    · have he := hR'.1
      rw [e721402, height_block_exchange, div_eq_one_iff_eq h_loc_1298] at he
      exact he
  have h_mem_1088 : S.wei_121 (c 2) = S.wei_121 (c 3) := by
    apply valuation_eq_of_pow_sub_lt_max
    rw [hbe, h_loc_7161]
    refine lt_of_lt_of_le hlt' ((mul_le_of_le_one_left' (h4 _ h_le_6587)).trans
      (pow_le_pow_left' ?_ 8))
    rw [h_ne_zero_558]; exact le_max_left _ _
  have lie_103 : n746359 S.wei_121 c = S.wei_121 (c 3) := by rw [← h_loc_7161, h_mem_1088, max_self]
  have h13 : S.wei_121 (c 1) ≤ S.wei_121 (c 3) := by
    rw [← lie_103, h_ne_zero_558]; exact le_max_of_le_left (le_max_right _ _)
  have exists_normalized_moment_derivative : S.wei_121 (loc_100 c) < S.wei_121 (4 * c 1 ^ 8) := by rw [map_mul, map_pow, ← first_period_eq]; exact hlt'
  have hlo_173 : S.wei_121 (loc_100 c) < S.wei_121 (4 * c 3 ^ 8) := lt_of_lt_of_le exists_normalized_moment_derivative (by
    rw [map_mul, map_pow, map_mul, map_pow]; exact mul_le_mul_right (pow_le_pow_left' h13 8) _)
  obtain ⟨q0, -, tan_101⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => S.wei_121 (exi_101 D c q.1 q.2))
  have hg0 : S.wei_121 (exi_101 D c q0.1 q0.2) ≠ 0 := by
    rw [← tan_101]
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff S.wei_121).mpr
      (aev_102.mat_109 0 1 (by decide)))) ?_)
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2))
      (Finset.mem_univ (0, 1))
  have hgne : exi_101 D c q0.1 q0.2 ≠ 0 := (Valuation.ne_zero_iff _).mp hg0
  have h_loc_4101 : X ^ 2 < S.wei_121 ((2 * (c 1 / c 3 * (exi_101 D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2) := by
    have h_ne_zero_364 : e721402 S.wei_121 c = S.wei_121 (c 1 / c 3) := by rw [e721402, first_period_eq, lie_103, map_div₀]
    have h_lt_475 : f670928 D S.wei_121 c = S.wei_121 (exi_101 D c q0.1 q0.2 / c 3 ^ 2) := by
      rw [f670928, tan_101, lie_103, map_div₀, map_pow]
    have h_ne_zero_1225 : o097893 S.wei_121 c = S.wei_121 (loc_100 c / c 3 ^ 8) := by rw [o097893, lie_103, map_div₀, map_pow]
    rw [← hpos, p531163, max_eq_right hlt.le, h_ne_zero_364, h_lt_475, h_ne_zero_1225]
    have e : (exi_101 D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * (loc_100 c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (4 * (c 1 / c 3) ^ 8)) =
        (2 * (c 1 / c 3 * (exi_101 D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2 * (loc_100 c / (4 * c 1 ^ 8)) ^ 2 := by
      field_simp
      ring
    have e' : S.wei_121 (exi_101 D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * S.wei_121 (loc_100 c / c 3 ^ 8) ^ 2 /
        (S.wei_121 (c 1 / c 3) ^ 4 * (S.wei_121 4 * S.wei_121 (c 1 / c 3) ^ 8)) =
        S.wei_121 ((exi_101 D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * (loc_100 c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (4 * (c 1 / c 3) ^ 8))) := by
      simp only [map_mul, map_div₀, map_pow]
    rw [e', e, map_mul]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
      (by simp [hc1, hc3, hgne]))) ?_
    rw [map_pow]
    refine pow_lt_one₀ zero_le ?_ two_ne_zero
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le exists_normalized_moment_derivative)).mpr exists_normalized_moment_derivative
  have h_le_2621 : X ^ 2 < S.wei_121 ((2 * (c 3 / c 1 * (exi_101 D c q0.1 q0.2 / c 1 ^ 2)) ^ 2) ^ 2) := by
    refine lt_of_lt_of_le h_loc_4101 ?_
    have e : (2 * (c 3 / c 1 * (exi_101 D c q0.1 q0.2 / c 1 ^ 2)) ^ 2) ^ 2 =
        (2 * (c 1 / c 3 * (exi_101 D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2 * (c 3 / c 1) ^ 16 := by
      field_simp
    rw [e, map_mul]
    refine le_mul_of_one_le_right' ?_
    rw [map_pow]
    refine one_le_pow₀ ?_
    rw [map_div₀]
    exact (one_le_div₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc1))).mpr h13
  have h_loc_23015 : sum_109 (X ^ 2) = 0 := by rw [← hS0, ← map_pow]; exact S.sum_compl_eq_zero_1 _
  intro d
  have exists_norm_reduction := directional_value_two S d
  have h_loc_17252 : S.w d 2 < 1 := exists_norm_reduction ▸ h_le_6587
  have h_loc_21462 := directional_lt_of_base_lt_11 S d exists_normalized_moment_derivative
  have h_loc_8346 := directional_lt_of_base_lt_11 S d hlo_173
  have eq_zero_or_one_2 : S.w d (c 0) = S.w d (c 1) := by
    apply valuation_eq_of_pow_sub_lt_max
    refine lt_of_lt_of_le h_loc_21462 ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (h4 _ h_loc_17252)).trans (pow_le_pow_left' (le_max_right _ _) 8)
  have h_loc_22253 : S.w d (c 2) = S.w d (c 3) := by
    apply valuation_eq_of_pow_sub_lt_max
    rw [hbe]
    refine lt_of_lt_of_le h_loc_8346 ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (h4 _ h_loc_17252)).trans (pow_le_pow_left' (le_max_right _ _) 8)
  have h_loc_9285 : n746359 (S.w d) c = max (S.w d (c 1)) (S.w d (c 3)) := by
    rw [four_max_eq, eq_zero_or_one_2, h_loc_22253, max_self, max_self]
  obtain ⟨s', hR'⟩ := ((h_loc_21030 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
  have hch := directional_choice_estimate h_le_3895 S a ζ hz' hs d (i, s')
  have h_ne_zero_706 := hch.1
  obtain ⟨hx', hN', -⟩ := hch.2 hR'
  have hxd : distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a ζ (i, s')) ≤ X ^ 2 := hx' ▸ ht.1.2.2.2 d
  have h_loc_1758 : valuation_threshold D (S.w d) (S.δ d) (exi_103 a ζ (i, s')) ≤ S.w d 2 * X := hN' ▸ ht.2.2.2 d
  have hP : S.w d (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc1
  have hQ : S.w d (c 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc3
  rcases transform_flip_eq_dyadic_scale s s' (pro_100 ζ i a) with hs' | hs'
  ·
    have hcc : exi_103 a ζ (i, s') = c := hs'
    rw [hcc] at hR' hxd h_loc_1758
    have hPQ := regular_pair_value_bound D (S.w d) (S.δ d) c hc1 eq_zero_or_one_2 h_loc_22253 hR'
    obtain ⟨h1, h2, h3, h_loc_2751⟩ := paired_coordinates_estimate D (S.w d) (S.δ d) c X (exi_101 D c q0.1 q0.2) aev_102
      hX eq_zero_or_one_2 h_loc_22253 hPQ h_loc_21462 (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (exi_101 D c q.1 q.2))
        (Finset.mem_univ q0)) (lt_directional_of_lt_base S d h_loc_23015 _ h_loc_4101) hxd h_loc_1758
    rw [exists_norm_reduction] at h2 h3 h_loc_2751
    refine ⟨h1, h2, h3, fun hem => h_loc_2751 ?_, fun hem => ?_⟩
    · by_contra hn
      have hle : S.w d (c 3) ≤ S.w d (c 1) := le_of_not_gt hn
      rw [e721402, eq_zero_or_one_2, max_self, h_loc_9285, max_eq_left hle, div_self hP] at hem
      exact lt_irrefl _ hem
    · rw [e721402, height_block_exchange, h_loc_9285, max_eq_right hPQ] at hem
      have h_loc_3235 : max (S.w d (c 2)) (S.w d (c 3)) / S.w d (c 3) < 1 := hem
      rw [h_loc_22253, max_self, div_self hQ] at h_loc_3235
      exact absurd h_loc_3235 (lt_irrefl _)
  ·
    have hcc : exi_103 a ζ (i, s') = exi_116 c := hs'
    rw [hcc] at hR' hxd h_loc_1758 h_ne_zero_706
    have hPQ := regular_pair_value_bound D (S.w d) (S.δ d) (exi_116 c) hc3 h_loc_22253 eq_zero_or_one_2 hR'
    have hPQ' : S.w d (c 3) ≤ S.w d (c 1) := hPQ
    have hbx : loc_100 (exi_116 c) = loc_100 c := by rw [← hbe]; rfl
    obtain ⟨h1, h2, h3, h_loc_2751⟩ := paired_coordinates_estimate D (S.w d) (S.δ d) (exi_116 c) X
      (exi_101 D c q0.1 q0.2) h_ne_zero_706 hX h_loc_22253 eq_zero_or_one_2 hPQ (by rw [hbx]; exact h_loc_8346)
      (scaled_minor_value_family D (S.w d) c q0.1 q0.2)
      (lt_directional_of_lt_base S d h_loc_23015 _ h_le_2621) hxd h_loc_1758
    rw [exists_norm_reduction, first_expression_scale_eq_neg_second D c aev_102, Valuation.map_neg] at h2 h_loc_2751
    rw [exists_norm_reduction, second_expression_scale_eq_neg_first D c aev_102, Valuation.map_neg] at h3
    rw [fiber_invariant_scale D c aev_102] at h1
    refine ⟨h1, h3, h2, fun hem => ?_, fun hem => h_loc_2751 ?_⟩
    · rw [e721402, eq_zero_or_one_2, max_self, h_loc_9285, max_eq_left hPQ', div_self hP] at hem
      exact absurd hem (lt_irrefl _)
    · by_contra hn
      have hle : S.w d (c 1) ≤ S.w d (c 3) := le_of_not_gt hn
      rw [e721402, height_block_exchange, h_loc_9285, max_eq_right hle] at hem
      have h_loc_3235 : max (S.w d (c 2)) (S.w d (c 3)) / S.w d (c 3) < 1 := hem
      rw [h_loc_22253, max_self, div_self hQ] at h_loc_3235
      exact lt_irrefl _ h_loc_3235

theorem pow_eight_mul_div {F : Type} [Field F] {x y : F} (hx : x ≠ 0) :
    x ^ 8 * (y / x) = x ^ 7 * y := by
  field_simp

theorem minor_div_mul_eq_log_deriv_sub {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (i j : Fin 4) (hi : c i ≠ 0) (hj : c j ≠ 0) :
    exi_101 D c i j / (c i * c j) = D (c j) / c j - D (c i) / c i := by
  unfold exi_101
  field_simp

theorem normalized_octic_minor_relation {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F)
    (c : Fin 4 → F) (eva_108 : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 8 * (exi_101 D c 3 2 / (c 3 * c 2)) - c 0 ^ 8 * (exi_101 D c 1 0 / (c 1 * c 0)) =
      exi_101 D c 3 1 / (c 3 * c 1) * (c 0 ^ 8 - c 1 ^ 8) := by
  have h_loc_9582 := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h_loc_9582
  have hD : c 0 ^ 8 * (D (c 0) / c 0) + c 3 ^ 8 * (D (c 3) / c 3) =
      c 1 ^ 8 * (D (c 1) / c 1) + c 2 ^ 8 * (D (c 2) / c 2) := by
    rw [pow_eight_mul_div (eva_108 0), pow_eight_mul_div (eva_108 1), pow_eight_mul_div (eva_108 2),
      pow_eight_mul_div (eva_108 3)]
    have h_loc_20698 : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1)
        - c 2 ^ 7 * D (c 2)) = 0 := by
      norm_num at h_loc_9582
      linear_combination h_loc_9582
    rcases mul_eq_zero.mp h_loc_20698 with h | h
    · exact absurd h (by norm_num)
    · linear_combination h
  rw [minor_div_mul_eq_log_deriv_sub D c 3 2 (eva_108 3) (eva_108 2), minor_div_mul_eq_log_deriv_sub D c 1 0 (eva_108 1) (eva_108 0),
    minor_div_mul_eq_log_deriv_sub D c 3 1 (eva_108 3) (eva_108 1)]
  linear_combination (-1 : F) * hD + (D (c 3) / c 3) * heq

theorem derivation_difference_eq_twice {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (eva_108 : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    four_coordinate_derivation_ratio D c - derivation_expression_on_quadruple D c = 2 * generic_fiber_trdeg_formula D c := by
  have hk := normalized_octic_minor_relation D c eva_108 heq
  have h0 := eva_108 0
  have h1 := eva_108 1
  have h2 := eva_108 2
  have h3 := eva_108 3
  calc four_coordinate_derivation_ratio D c - derivation_expression_on_quadruple D c = lam D c / (c 1 ^ 4 * c 3 ^ 4) *
        (c 2 ^ 8 * (exi_101 D c 3 2 / (c 3 * c 2)) - c 0 ^ 8 * (exi_101 D c 1 0 / (c 1 * c 0))) := by
        unfold four_coordinate_derivation_ratio derivation_expression_on_quadruple
        field_simp
    _ = lam D c / (c 1 ^ 4 * c 3 ^ 4) * (exi_101 D c 3 1 / (c 3 * c 1) * (c 0 ^ 8 - c 1 ^ 8)) := by
        rw [hk]
    _ = 2 * generic_fiber_trdeg_formula D c := by
        unfold generic_fiber_trdeg_formula loc_100 lam
        field_simp

theorem directional_balance_estimate {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F) (X : Γ)
    (eva_108 : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h12 : S.w d (derivation_expression_on_quadruple D c) ≤ S.wei_121 2 * X) (neg_three_quarters_lt_im : S.w d (four_coordinate_derivation_ratio D c) ≤ S.wei_121 2 * X) :
    S.w d (generic_fiber_trdeg_formula D c) ≤ X := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have exists_norm_reduction : S.w d 2 = S.wei_121 2 := by
    by_cases h2 : (2 : F) = 0
    · exact absurd h2 two_ne_zero
    have hK : (2 : K) ≠ 0 := by
      intro h
      apply h2
      rw [e, h, map_zero]
    have h0 : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr hK
    rw [e]
    exact eq_limit_of_normalized_gap (by simpa using h0) (by simpa using h0) (S.size d _) (by rw [S.const d 2, S.sum_compl_eq_zero_1])
  have hz : S.w d 2 ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact two_ne_zero
  have hm : S.w d 2 * S.w d (generic_fiber_trdeg_formula D c) ≤ S.w d 2 * X := by
    rw [← map_mul, ← derivation_difference_eq_twice D c eva_108 heq, exists_norm_reduction]
    exact le_trans (Valuation.map_sub _ _ _) (max_le neg_three_quarters_lt_im h12)
  calc S.w d (generic_fiber_trdeg_formula D c) = (S.w d 2)⁻¹ * (S.w d 2 * S.w d (generic_fiber_trdeg_formula D c)) := by
        rw [inv_mul_cancel_left₀ hz]
    _ ≤ (S.w d 2)⁻¹ * (S.w d 2 * X) := by gcongr
    _ = X := inv_mul_cancel_left₀ hz _

theorem first_expression_scale_of_nonzero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (eva_108 : ∀ i, c i ≠ 0) :
    derivation_expression_on_quadruple D (exi_116 c) = - four_coordinate_derivation_ratio D c := by
  have h0 := eva_108 0
  have h1 := eva_108 1
  have h2 := eva_108 2
  have h3 := eva_108 3
  simp only [derivation_expression_on_quadruple, four_coordinate_derivation_ratio, lam, exi_101, exi_116, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem derivation_expression_rotate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (eva_108 : ∀ i, c i ≠ 0) :
    four_coordinate_derivation_ratio D (exi_116 c) = - derivation_expression_on_quadruple D c := by
  have h0 := eva_108 0
  have h1 := eva_108 1
  have h2 := eva_108 2
  have h3 := eva_108 3
  simp only [derivation_expression_on_quadruple, four_coordinate_derivation_ratio, lam, exi_101, exi_116, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem fiber_invariant_scale_of_octic {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (eva_108 : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    generic_fiber_trdeg_formula D (exi_116 c) = generic_fiber_trdeg_formula D c := by
  have h0 := eva_108 0
  have h1 := eva_108 1
  have h2 := eva_108 2
  have h3 := eva_108 3
  have hb : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -heq
  simp only [generic_fiber_trdeg_formula, loc_100, lam, exi_101, exi_116, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [hb]
  field_simp
  ring

def value_group_endomorphism_3 : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem value_group_endomorphism_monotone_1 : Monotone value_group_endomorphism_3 := by
  apply WithZero.map'_mono
  intro x y h
  rw [AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.toMultiplicative_apply_apply,
    Multiplicative.ofAdd_le]
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  show toLex (_, (0 : ℤ)) ≤ toLex (_, (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_refl _⟩

theorem base_value_eq_log_pair {γ : Γ} (h : γ ≠ 0) :
    value_group_endomorphism_3 γ =
      ((Multiplicative.ofAdd (toLex (eta_100 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [eq_of_power_series_of_neg_coeff_zero h]
  unfold value_group_endomorphism_3
  rw [WithZero.map'_coe, AddMonoidHom.toMultiplicative_apply_apply]
  rfl

theorem projection_eq_self_of_order_zero_1 {γ : Γ} (h : sum_109 γ = 0) : value_group_endomorphism_3 γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [base_value_eq_log_pair h0]
  conv_rhs => rw [eq_of_power_series_of_neg_coeff_zero h0, h, neg_zero]

theorem projected_weight_eq_base_weight {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g : F) :
    value_group_endomorphism_3 (S.w d g) = S.wei_121 g := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rw [base_value_eq_log_pair h1, S.size d g]
  conv_rhs => rw [eq_of_power_series_of_neg_coeff_zero h0, S.sum_compl_eq_zero_1 g, neg_zero]

theorem project_directional_height {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    value_group_endomorphism_3 (n746359 (S.w d) b) = n746359 S.wei_121 b := by
  unfold n746359
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ value_group_endomorphism_monotone_1 (map_zero _)]
  simp only [Function.comp_def, projected_weight_eq_base_weight]

theorem project_directional_min {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    value_group_endomorphism_3 (e721402 (S.w d) b) = e721402 S.wei_121 b := by
  unfold e721402
  rw [map_div₀, value_group_endomorphism_monotone_1.map_max, projected_weight_eq_base_weight, projected_weight_eq_base_weight,
    project_directional_height]

theorem directional_lt_of_base_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g : F) {Y : Γ} (hY : sum_109 Y = 0)
    (h : S.wei_121 g < Y) : S.w d g < Y := by
  by_contra hc
  have h1 := value_group_endomorphism_monotone_1 (not_lt.mp hc)
  rw [projection_eq_self_of_order_zero_1 hY, projected_weight_eq_base_weight] at h1
  exact absurd h (not_lt.mpr h1)

theorem directional_two_eq_base_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 = S.wei_121 2 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, weight_algebra_map_1 S d]

theorem directional_weighted_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) : WeightedFiberEstimate 2 S.wei_121 (S.δ d) := by
  have hp := fun x => projected_weight_eq_base_weight S d x
  obtain ⟨log_height_add_le_of_finrank_le, hmul, hpr⟩ := S.ap d
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := value_group_endomorphism_monotone_1 (log_height_add_le_of_finrank_le g h)
    rwa [map_mul, value_group_endomorphism_monotone_1.map_max, hp, hp, hp, hp] at this
  · have := value_group_endomorphism_monotone_1 (hmul g h)
    rwa [map_mul, map_mul, hp, hp, hp, hp] at this
  · have := value_group_endomorphism_monotone_1 hpr
    rwa [map_mul, hp, hp] at this

theorem swap_blocks_apply_twice {F : Type} (b : Fin 4 → F) : exi_116 (exi_116 b) = b := by
  funext j
  fin_cases j <;> rfl

theorem twist_swap_pairs {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    exi_103 a ζ (i, !s) = exi_116 (exi_103 a ζ (i, s)) := by
  cases s <;> simp [exi_103, max_101, swap_blocks_apply_twice]

theorem quadruple_value_pair_swap {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w (exi_116 b) = n746359 w b := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)
  · refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact Finset.le_sup (f := fun i => w (exi_116 b i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (exi_116 b i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (exi_116 b i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (exi_116 b i)) (Finset.mem_univ 1)

theorem base_scale_eq_one_of_direction {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (b : Fin 4 → F)
    (h : e721402 (S.w d) b = 1) : e721402 S.wei_121 b = 1 := by
  rw [← project_directional_min S d, h, map_one]

theorem scaled_first_det_eq_third {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    row_100 D (exi_116 c) (δ ∘ exi_116 c) 0 = row_100 D c (δ ∘ c) 2 := by
  unfold row_100
  simp [Matrix.det_fin_three, exi_116, Fin.succAbove]
  ring

def derivation_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) : F :=
  2 * (c 1 / c 3) ^ 4 * lam D c ^ 2

def quartic_invariant {F : Type} [Field F] (c : Fin 4 → F) : F := ((c 0 / c 1) ^ 4 - 1) / 2

def four_point_differential {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : F :=
  2 * symbol D δ (c 0 / c 1) (c 1 / c 3) / lam D c

def tuple_differential_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : F :=
  c 2 * gro_100 D δ (exi_116 c) / 2 - derivation_invariant D c * four_point_differential D δ c ^ 2 - derivation_expression_on_quadruple D c / 2

def directional_valuation_bound_1 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (X : Γ) : Prop :=
  Com_101 D c ∧ X ≠ 0 ∧ sum_109 X = 0 ∧ measure_regular_on D S.wei_121 S.δ0 c ∧ S.wei_121 (c 0) = S.wei_121 (c 1) ∧
    S.wei_121 (c 2) = n746359 S.wei_121 c ∧ S.wei_121 (c 3) = n746359 S.wei_121 c ∧ o097893 S.wei_121 c = S.wei_121 4 * e721402 S.wei_121 c ^ 8 ∧
    X = S.wei_121 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2 ∧ S.wei_121 (generic_fiber_trdeg_formula D c) = X ∧
    o153732 D S.wei_121 c * f670928 D S.wei_121 c ≤ S.wei_121 2 * X ∧ S.wei_121 (valuation_center_1 D S.δ0 c) < X

namespace directional_valuation_comparison_1

theorem last_pair_maximal_of_small_difference {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hmax : max (w (c 2)) (w (c 3)) = n746359 w c) (hlt : w (c 2 ^ 8 - c 3 ^ 8) < n746359 w c ^ 8) :
    w (c 2) = n746359 w c ∧ w (c 3) = n746359 w c := by
  have h2 : w (c 2) ≤ n746359 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
  have h3 : w (c 3) ≤ n746359 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
  rcases lt_or_eq_of_le h2 with exists_square_decomposition_of_quartic | e2
  · exfalso
    have spe_100 : w (c 3) = n746359 w c := by
      rcases max_choice (w (c 2)) (w (c 3)) with h | h <;> rw [h] at hmax
      · exact absurd hmax (ne_of_lt exists_square_decomposition_of_quartic)
      · exact hmax
    have hl : w (c 2 ^ 8) < w (c 3 ^ 8) := by
      rw [map_pow, map_pow, spe_100]
      exact pow_lt_pow_left₀ exists_square_decomposition_of_quartic zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w hl, map_pow, spe_100] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨e2, ?_⟩
    rcases lt_or_eq_of_le h3 with exi_119 | spe_100
    · exfalso
      have hl : w (c 3 ^ 8) < w (c 2 ^ 8) := by
        rw [map_pow, map_pow, e2]
        exact pow_lt_pow_left₀ exi_119 zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left w hl, map_pow, e2] at hlt
      exact lt_irrefl _ hlt
    · exact spe_100


theorem regular_measure_coordinate_values {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : Com_101 D c)
    (hR : measure_regular_on D w δ c) :
    w (c 2) = n746359 w c ∧ w (c 3) = n746359 w c ∧ e721402 w (exi_116 c) = 1 ∧ e721402 w c ≤ 1 := by
  have hb : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -hs.eq
  have h0 : w (c 0) ≤ n746359 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)
  have h1 : w (c 1) ≤ n746359 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
  have h2 : w (c 2) ≤ n746359 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
  have h3 : w (c 3) ≤ n746359 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
  have hN : 0 < n746359 w c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne 0))) h0
  have hlo_102 : max (w (c 2)) (w (c 3)) = n746359 w c ∧ w (c 2 ^ 8 - c 3 ^ 8) < n746359 w c ^ 8 := by
    unfold measure_regular_on at hR
    split_ifs at hR with hem
    · unfold e721402 at hem
      rw [div_lt_one₀ hN] at hem
      have analytic_at_of_local_condition : w (c 0) < n746359 w c := lt_of_le_of_lt (le_max_left _ _) hem
      have l1 : w (c 1) < n746359 w c := lt_of_le_of_lt (le_max_right _ _) hem
      refine ⟨?_, ?_⟩
      · rcases le_or_gt (n746359 w c) (max (w (c 2)) (w (c 3))) with h | h
        · exact le_antisymm (max_le h2 h3) h
        · exfalso
          have hs' : n746359 w c < n746359 w c := by
            refine (Finset.sup_lt_iff hN).mpr fun j _ => ?_
            fin_cases j
            · exact analytic_at_of_local_condition
            · exact l1
            · exact lt_of_le_of_lt (le_max_left _ _) h
            · exact lt_of_le_of_lt (le_max_right _ _) h
          exact lt_irrefl _ hs'
      · rw [hb]
        apply Valuation.map_sub_lt
        · rw [map_pow]
          exact pow_lt_pow_left₀ analytic_at_of_local_condition zero_le (by norm_num)
        · rw [map_pow]
          exact pow_lt_pow_left₀ l1 zero_le (by norm_num)
    · obtain ⟨hA, hnb, -, -⟩ := hR
      unfold e721402 at hA
      rw [quadruple_value_pair_swap, div_eq_one_iff_eq hN.ne'] at hA
      refine ⟨hA, ?_⟩
      unfold o097893 loc_100 at hnb
      rw [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero 8 hN.ne'))] at hnb
      rw [hb]
      exact hnb
  obtain ⟨e2, spe_100⟩ := last_pair_maximal_of_small_difference w c hlo_102.1 hlo_102.2
  refine ⟨e2, spe_100, ?_, ?_⟩
  · unfold e721402
    rw [quadruple_value_pair_swap]
    show max (w (c 2)) (w (c 3)) / n746359 w c = 1
    rw [hlo_102.1, div_self hN.ne']
  · unfold e721402
    rw [div_le_one₀ hN]
    exact max_le h0 h1

theorem dyadic_scale_apply {F : Type} (c : Fin 4 → F) (i : Fin 4) :
    exi_116 c i = c (i + 2) := by
  fin_cases i <;> rfl

theorem minor_rotate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i j : Fin 4) :
    exi_101 D (exi_116 c) i j = exi_101 D c (i + 2) (j + 2) := by
  simp only [exi_101, dyadic_scale_apply]

theorem fin_four_add_two_twice (i : Fin 4) : i + 2 + 2 = i := by
  rw [add_assoc, show (2 : Fin 4) + 2 = 0 from rfl, add_zero]

theorem minor_norm_scale {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) :
    f670928 D w (exi_116 c) = f670928 D w c := by
  unfold f670928
  rw [quadruple_value_pair_swap]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [minor_rotate]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · refine Finset.sup_le fun q _ => ?_
    have hq : exi_101 D c q.1 q.2 = exi_101 D (exi_116 c) (q.1 + 2) (q.2 + 2) := by
      rw [minor_rotate, fin_four_add_two_twice, fin_four_add_two_twice]
    rw [hq]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D (exi_116 c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem derivation_threshold_scale {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) :
    o153732 D w (exi_116 c) = o153732 D w c := by
  unfold o153732
  rw [quadruple_value_pair_swap]
  show max (w (exi_101 D c 2 3)) (w (exi_101 D c 0 1)) / _ = _
  rw [max_comm]

theorem octic_discrepancy_scale {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : Com_101 D c) :
    o097893 w (exi_116 c) = o097893 w c := by
  unfold o097893
  rw [quadruple_value_pair_swap]
  have hb : loc_100 (exi_116 c) = loc_100 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  rw [hb]

theorem derivation_det_scale {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (k : Fin 4) :
    row_100 D (exi_116 c) (δ ∘ exi_116 c) k = row_100 D c (δ ∘ c) (k + 2) := by
  fin_cases k <;>
  · unfold row_100
    simp [Matrix.det_fin_three, exi_116, Fin.succAbove]
    ring

theorem balancing_term_rotate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (k : Fin 4) :
    exi_136 D w δ (exi_116 c) k = exi_136 D w δ c (k + 2) := by
  unfold exi_136 m768693
  rw [derivation_det_scale, quadruple_value_pair_swap]

theorem reciprocal_evaluation_scale {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    wei_130 D w δ (exi_116 c) = wei_130 D w δ c := by
  unfold wei_130
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    rw [balancing_term_rotate]
    exact Finset.le_sup (f := exi_136 D w δ c) (Finset.mem_univ _)
  · refine Finset.sup_le fun k _ => ?_
    rw [← fin_four_add_two_twice k, ← balancing_term_rotate]
    exact Finset.le_sup (f := exi_136 D w δ (exi_116 c)) (Finset.mem_univ _)

theorem regular_half_turn_of_min_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : Com_101 D c)
    (hR : measure_regular_on D w δ c) (h1 : e721402 w c = 1) :
    measure_regular_on D w δ (exi_116 c) ∧ f670928 D w (exi_116 c) = f670928 D w c := by
  have hep := minor_norm_scale D w c
  have hn1 : ¬ e721402 w c < 1 := by rw [h1]; exact lt_irrefl 1
  unfold measure_regular_on at hR
  rw [if_neg hn1] at hR
  obtain ⟨ha, hb, hnn, hj⟩ := hR
  refine ⟨?_, hep⟩
  unfold measure_regular_on
  rw [if_neg (by rw [ha]; exact lt_irrefl 1), swap_blocks_apply_twice, hep,
    octic_discrepancy_scale D w c hs, derivation_threshold_scale, reciprocal_evaluation_scale]
  exact ⟨h1, hb, hnn, hj⟩

theorem regular_fiber_threshold_estimate {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : Com_101 D c) (h2 : w 2 < 1) (hX : X ≠ 0) (hR : measure_regular_on D w δ c)
    (int_109 : distinguished_value_1 D w δ c ≤ X ^ 2) (hN : valuation_threshold D w δ c ≤ w 2 * X)
    (hle_126 : distinguished_value_1 D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2) :
    w (derivation_expression_on_quadruple D c) ≤ w 2 * X ∧ w (four_coordinate_derivation_ratio D c) ≤ w 2 * X ∧
      (e721402 w c < 1 → w (derivation_expression_on_quadruple D c) < w 2 * X) := by
  obtain ⟨nor_101, hc3, -, h_le_3549⟩ := regular_measure_coordinate_values D w δ c hs hR
  have eva_108 := hs.ne
  have hw : ∀ i, w (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (eva_108 i)
  have h_ne_zero_861 : n746359 w c ≠ 0 := by rw [← hc3]; exact hw 3
  have exists_norm_reduction : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h_ne_zero_401 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hem : e721402 w c ≠ 0 := by
    unfold e721402
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 0)) (le_max_left _ _))) h_ne_zero_861
  have hP : ∀ i j, w (exi_101 D c i j) / n746359 w c ^ 2 ≤ f670928 D w c := fun i j => by
    unfold f670928
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul'
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) (Finset.mem_univ (i, j)))
      le_rfl
  have hep : f670928 D w c ≠ 0 := by
    have hei_103 : w (exi_101 D c 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.mat_109 0 1 (by decide))
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (div_ne_zero hei_103 (pow_ne_zero _ h_ne_zero_861))) (hP 0 1))
  have hpd : p531163 D w c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hle_126
  have hnb : o097893 w c ≤ w 4 * e721402 w c ^ 8 := by
    by_contra h
    rw [not_le] at h
    have h_ne_zero_1225 : o097893 w c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
    unfold p531163 at hpd
    rw [max_eq_left h.le] at hpd
    rw [h_ne_zero_401] at h
    have e1 : f670928 D w c ^ 4 * o097893 w c ^ 2 / (e721402 w c ^ 4 * o097893 w c) =
        f670928 D w c ^ 4 * o097893 w c / e721402 w c ^ 4 := by
      field_simp
    have e2 : (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 * e721402 w c ^ 4 =
        f670928 D w c ^ 4 * (w 2 ^ 2 * e721402 w c ^ 8) := by
      field_simp
    rw [e1, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hem)), e2] at hpd
    have := mul_lt_mul_of_pos_left h (zero_lt_iff.mpr (pow_ne_zero 4 hep))
    exact absurd (lt_of_le_of_lt hpd this) (lt_irrefl _)
  have h_lt_193 : o097893 w c < e721402 w c ^ 8 := by
    refine lt_of_le_of_lt hnb (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hem)) ?_)
    rw [h_ne_zero_401]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have hei_103 : w (c 0) = w (c 1) := by
    by_contra h
    have hb : w (loc_100 c) = max (w (c 0)) (w (c 1)) ^ 8 := by
      unfold loc_100
      rcases lt_or_gt_of_ne h with h' | h'
      · rw [max_eq_right h'.le, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h' zero_le (by norm_num)
      · rw [max_eq_left h'.le, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h' zero_le (by norm_num)
    have : o097893 w c = e721402 w c ^ 8 := by
      unfold o097893 e721402
      rw [hb, div_pow]
    exact absurd this (ne_of_lt h_lt_193)
  have hc1 : w (c 1) = e721402 w c * n746359 w c := by
    unfold e721402
    rw [hei_103, max_self, div_mul_cancel₀ _ h_ne_zero_861]
  have hc0 : w (c 0) = e721402 w c * n746359 w c := hei_103.trans hc1
  have h_le_7404 : o153732 D w c * f670928 D w c ≤ w 2 * X := by
    have e : valuation_threshold D w δ c = o153732 D w c * f670928 D w c := by
      unfold valuation_threshold
      simp only [hle_126, ite_true]
    rw [← e]
    exact hN
  have h_ne_zero_325 : w (exi_101 D c 1 0) / n746359 w c ^ 2 ≤ o153732 D w c := by
    have e : exi_101 D c 1 0 = -(exi_101 D c 0 1) := by
      unfold exi_101
      ring
    unfold o153732
    rw [e, Valuation.map_neg, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (le_max_left _ _) le_rfl
  have h12 : w (derivation_expression_on_quadruple D c) ≤ w 2 * X * e721402 w c := by
    have e : w (derivation_expression_on_quadruple D c) =
        w (exi_101 D c 3 1) / n746359 w c ^ 2 * (w (exi_101 D c 1 0) / n746359 w c ^ 2) * e721402 w c := by
      simp only [derivation_expression_on_quadruple, lam, map_mul, map_div₀, map_pow]
      rw [hc0, hc1, hc3]
      field_simp
    rw [e]
    refine mul_le_mul' (le_trans ?_ h_le_7404) le_rfl
    rw [mul_comm (o153732 D w c)]
    exact mul_le_mul' (hP 3 1) h_ne_zero_325
  have hpos : 0 < w 2 * X := zero_lt_iff.mpr (mul_ne_zero exists_norm_reduction hX)
  have h_loc_17291 : w (derivation_expression_on_quadruple D c) ≤ w 2 * X :=
    le_trans h12 (mul_le_of_le_one_right zero_le h_le_3549)
  have fde_100 : w (generic_fiber_trdeg_formula D c) ≤ X := by
    have hbe : w (loc_100 c) = o097893 w c * n746359 w c ^ 8 := by
      unfold o097893
      rw [div_mul_cancel₀ _ (pow_ne_zero _ h_ne_zero_861)]
    have e : w (generic_fiber_trdeg_formula D c) =
        (w (exi_101 D c 3 1) / n746359 w c ^ 2) ^ 2 * (o097893 w c / (w 2 * e721402 w c ^ 6)) := by
      simp only [generic_fiber_trdeg_formula, lam, map_mul, map_div₀, map_pow]
      rw [hbe, hc1, hc3]
      field_simp
    have hq : w (generic_fiber_trdeg_formula D c) ≤ f670928 D w c ^ 2 * (o097893 w c / (w 2 * e721402 w c ^ 6)) := by
      rw [e]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le (hP 3 1) 2) le_rfl
    have real_matrix_estimate_1 : p531163 D w c = (f670928 D w c ^ 2 * (o097893 w c / (w 2 * e721402 w c ^ 6))) ^ 2 := by
      unfold p531163
      rw [max_eq_right hnb, h_ne_zero_401]
      field_simp
    have hz : p531163 D w c ≤ X ^ 2 :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) int_109
    rw [real_matrix_estimate_1] at hz
    exact le_trans hq ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hz)
  refine ⟨h_loc_17291, ?_, fun hlt => lt_of_le_of_lt h12 (mul_lt_of_lt_one_right hpos hlt)⟩
  have hsub := derivation_difference_eq_twice D c eva_108 hs.eq
  have e : four_coordinate_derivation_ratio D c = 2 * generic_fiber_trdeg_formula D c + derivation_expression_on_quadruple D c := sub_eq_iff_eq_add.mp hsub
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ h_loc_17291)
  rw [map_mul]
  exact mul_le_mul' le_rfl fde_100

theorem quartic_invariant_minor_factorization {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    derivation_invariant D c * quartic_invariant c =
      (c 1 / c 3 * (exi_101 D c 3 1 / c 3 ^ 2)) ^ 2 * ((c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4) := by
  unfold derivation_invariant quartic_invariant lam
  field_simp

theorem normalized_octic_difference_factorization {F : Type} [Field F] (c : Fin 4 → F) (h1 : c 1 ≠ 0)
    (h3 : c 3 ≠ 0) :
    loc_100 c / c 3 ^ 8 =
      (c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4 * ((c 0 ^ 4 + c 1 ^ 4) / c 1 ^ 4) * (c 1 / c 3) ^ 8 := by
  unfold loc_100
  field_simp
  ring

theorem regular_height_gap {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : Com_101 D c) (h2 : w 2 < 1) (hR : measure_regular_on D w δ c) (hb : o097893 w c < e721402 w c ^ 8)
    (int_109 : distinguished_value_1 D w δ c ≤ X ^ 2)
    (hnd : (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 < distinguished_value_1 D w δ c) :
    w (derivation_invariant D c * quartic_invariant c) ≤ X := by
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have h_loc_7101 : (2 : F) ≠ 0 := two_ne_zero
  obtain ⟨-, hc3, -, -⟩ := regular_measure_coordinate_values D w δ c hs hR
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr h3
  have hb' : o097893 w c = w (loc_100 c) / w (c 3) ^ 8 := by unfold o097893; rw [← hc3]
  have h_loc_3235 : e721402 w c = max (w (c 0)) (w (c 1)) / w (c 3) := by unfold e721402; rw [← hc3]
  have hei_103 : w (c 0) = w (c 1) := by
    by_contra eva_108
    refine lt_irrefl (o097893 w c) (lt_of_lt_of_le hb (le_of_eq ?_))
    rw [hb', h_loc_3235, div_pow]
    congr 1
    unfold loc_100
    rcases lt_or_gt_of_ne eva_108 with h | h
    · have hlt : w (c 0 ^ 8) < w (c 1 ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right w hlt, map_pow]
    · have hlt : w (c 1 ^ 8) < w (c 0 ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_left h.le, Valuation.map_sub_eq_of_lt_left w hlt, map_pow]
  have hem : e721402 w c = w (c 1 / c 3) := by rw [h_loc_3235, hei_103, max_self, map_div₀]
  obtain ⟨Y, hY⟩ : ∃ Y : F, Y = (c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4 := ⟨_, rfl⟩
  obtain ⟨Z, h_diff_52⟩ : ∃ Z : F, Z = (c 0 ^ 4 + c 1 ^ 4) / c 1 ^ 4 := ⟨_, rfl⟩
  have hnb : o097893 w c = w Y * w Z * e721402 w c ^ 8 := by
    have e := congrArg w (normalized_octic_difference_factorization c h1 h3)
    rw [← hY, ← h_diff_52] at e
    rw [hb', hem]
    simpa only [map_mul, map_div₀, map_pow] using e
  have hE : w (exi_101 D c 3 1 / c 3 ^ 2) ≤ f670928 D w c := by
    unfold f670928
    rw [map_div₀, map_pow, hc3]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 2 (hc3 ▸ hN)))).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hL : w (derivation_invariant D c * quartic_invariant c) =
      (e721402 w c * w (exi_101 D c 3 1 / c 3 ^ 2)) ^ 2 * w Y := by
    rw [quartic_invariant_minor_factorization D c h1 h3 h_loc_7101, ← hY, hem]
    simp only [map_mul, map_pow]
  rw [← pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero]
  refine le_trans ?_ int_109
  rcases le_or_gt (w Y) (w 2) with hy | hy
  ·
    have hle : w (derivation_invariant D c * quartic_invariant c) ≤
        w 2 * (e721402 w c * f670928 D w c) ^ 2 := by
      rw [hL, mul_comm (w 2)]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl hE) 2) hy
    exact (lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 2) hnd).le
  ·
    have hz : w Z = w Y := by
      have e : Z = Y + 2 := by rw [h_diff_52, hY]; field_simp; ring
      rw [e, Valuation.map_add_eq_of_lt_left w hy]
    have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow w 2 2]; norm_num
    have hmax : max (o097893 w c) (w 4 * e721402 w c ^ 8) = o097893 w c := by
      apply max_eq_left
      rw [hnb, hz, h4, ← sq]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hy.le 2) le_rfl
    have h_mem_1528 : Y ≠ 0 := (Valuation.ne_zero_iff w).mp (ne_of_gt (lt_of_le_of_lt zero_le hy))
    have he0 : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
    have h_loc_17247 : o097893 w c = w (Y * Y * (c 1 / c 3) ^ 8) := by
      rw [hnb, hz, hem]; simp only [map_mul, map_pow]
    have hpos : p531163 D w c = f670928 D w c ^ 4 * (w Y * w Y * e721402 w c ^ 4) := by
      unfold p531163
      rw [hmax, mul_div_assoc, h_loc_17247, hem]
      congr 1
      simp only [← map_pow, ← map_mul, ← map_div₀]
      congr 1
      field_simp
    have hsq : w (derivation_invariant D c * quartic_invariant c) ^ 2 =
        w (exi_101 D c 3 1 / c 3 ^ 2) ^ 4 * (w Y * w Y * e721402 w c ^ 4) := by
      rw [hL, hem]
      simp only [← map_pow, ← map_mul]
      congr 1
      ring
    unfold distinguished_value_1
    refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [hpos, hsq]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le hE 4) le_rfl

theorem third_det_symbol_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F)
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    row_100 D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3) =
      -((δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * exi_101 D c 3 1) +
        c 3 / c 1 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) *
          exi_101 D c 1 0 := by
  unfold row_100 symbol exi_101
  simp only [Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, Derivation.leibniz_div,
    smul_eq_mul]
  simp [Fin.succAbove]
  field_simp
  ring

theorem derivation_det_error {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hap : WeightedFiberEstimate 2 w δ)
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    w (row_100 D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w 2 * max (w (c 0) * w (exi_101 D c 3 1)) (w (c 3) * w (exi_101 D c 1 0)) := by
  have e2 : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  have hA := hap.mul (c 0 / c 1) (c 1)
  have hB := hap.mul (c 1 / c 3) (c 3)
  rw [e2, ← map_mul, div_mul_cancel₀ _ h1] at hA
  rw [e2, ← map_mul, div_mul_cancel₀ _ h3] at hB
  rw [third_det_symbol_identity D δ c h0 h1 h3]
  have hw1 : w (c 1) ≠ 0 := by simpa using h1
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · refine le_trans ?_ (mul_le_mul_right (le_max_left _ _) _)
    rw [Valuation.map_neg, map_mul, ← mul_assoc]
    exact mul_le_mul_left hA _
  · refine le_trans ?_ (mul_le_mul_right (le_max_right _ _) _)
    rw [map_mul, map_mul, map_div₀]
    calc w (c 3) / w (c 1) * w (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) *
          w (exi_101 D c 1 0) ≤ w (c 3) / w (c 1) * (w 2 * w (c 1)) * w (exi_101 D c 1 0) := by
          gcongr
      _ = w 2 * (w (c 3) * w (exi_101 D c 1 0)) := by
          rw [div_eq_mul_inv]
          calc w (c 3) * (w (c 1))⁻¹ * (w 2 * w (c 1)) * w (exi_101 D c 1 0)
              = w 2 * (w (c 3) * w (exi_101 D c 1 0)) * ((w (c 1))⁻¹ * w (c 1)) := by
                simp only [mul_comm, mul_left_comm, mul_assoc]
            _ = _ := by rw [inv_mul_cancel₀ hw1, mul_one]

theorem fourth_power_product_rearrangement {M : Type} [CommMonoid M] (e t m : M) :
    e ^ 4 * (t * t * m ^ 8) ^ 2 = (t * (m * e) ^ 2) ^ 2 * (m ^ 4 * (t * t * m ^ 8)) := by
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem directional_threshold_estimate (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (int_109 : value_group_condition D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X)
    (hF : ¬ Full_1 D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X) (s : Bool)
    (hR : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)))
    (h2 : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : valuation_threshold D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 2 * X)
    (hA : (o153732 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) < e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.wei_121 (valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2) (hle_126 : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 4 * e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.wei_121 (generic_fiber_trdeg_formula D (exi_103 a (algebraMap K F z) (i, s))) = X)
    (heq : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) = S.wei_121 4 * e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8) :
    directional_valuation_bound_1 S (exi_103 a (algebraMap K F z) (i, s)) X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have exists_norm_reduction : S.wei_121 2 < 1 := by
    have e : (2 : F) = ((2 : ℕ) : F) := by norm_num
    rw [e]; exact S.small
  obtain ⟨⟨h_loc_24386, finite_criterion_of_specialization, -⟩, -⟩ := ht
  set c := exi_103 a (algebraMap K F z) (i, s) with hc
  have aev_102 : Com_101 D c := (h_le_3895 K F D S.wei_121 S.δ0 a (algebraMap K F z) exists_norm_reduction S.mul_vec_projection hz' hs (i, s)).1
  obtain ⟨nor_101, hc3, -, -⟩ := regular_measure_coordinate_values D S.wei_121 S.δ0 c aev_102 hR
  have hp0 : 0 < S.wei_121 (c 0) :=
    lt_of_le_of_ne zero_le' (Ne.symm ((Valuation.ne_zero_iff _).mpr (aev_102.ne 0)))
  have hnA : n746359 S.wei_121 c ≠ 0 := by
    refine (lt_of_lt_of_le hp0 ?_).ne'
    exact Finset.le_sup (f := fun j => S.wei_121 (c j)) (Finset.mem_univ 0)
  have hem : e721402 S.wei_121 c ≠ 0 := by
    unfold e721402
    exact div_ne_zero (lt_of_lt_of_le hp0 (le_max_left _ _)).ne' hnA
  have h4 : S.wei_121 4 = S.wei_121 2 * S.wei_121 2 := by rw [← map_mul]; norm_num
  have h_loc_9568 : S.wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h_ne_zero_1225 : o097893 S.wei_121 c ≠ 0 := by
    rw [heq, h4]; exact mul_ne_zero (mul_ne_zero h_loc_9568 h_loc_9568) (pow_ne_zero _ hem)
  have hei_103 : S.wei_121 (c 0) = S.wei_121 (c 1) := by
    by_contra eva_108
    have differential_control_of_integrality : o097893 S.wei_121 c = e721402 S.wei_121 c ^ 8 := by
      unfold o097893 e721402 loc_100
      rw [div_pow]
      congr 1
      rcases lt_or_gt_of_ne eva_108 with h | h
      · rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      · rw [max_eq_left h.le, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    exact absurd hB.1 (by rw [differential_control_of_integrality]; exact lt_irrefl _)
  have hX : X = S.wei_121 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2 := by
    have hp := hpos
    unfold p531163 at hp
    rw [← heq, max_self, div_eq_iff (mul_ne_zero (pow_ne_zero _ hem) h_ne_zero_1225), heq, h4,
      fourth_power_product_rearrangement] at hp
    have h_diff : e721402 S.wei_121 c ^ 4 * (S.wei_121 2 * S.wei_121 2 * e721402 S.wei_121 c ^ 8) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hem) (mul_ne_zero (mul_ne_zero h_loc_9568 h_loc_9568) (pow_ne_zero _ hem))
    exact ((pow_left_inj₀ zero_le' zero_le' two_ne_zero).mp (mul_right_cancel₀ h_diff hp)).symm
  have hN' : o153732 D S.wei_121 c * f670928 D S.wei_121 c ≤ S.wei_121 2 * X := by
    unfold valuation_threshold at hN
    rwa [if_pos (le_of_eq (by rw [h2, hX]))] at hN
  exact ⟨aev_102, h_loc_24386, finite_criterion_of_specialization, hR, hei_103, nor_101, hc3, heq, hX, hS0, hN',
    lt_of_pow_lt_pow_left₀ 2 zero_le' hB.2⟩

theorem valuation_nat_cast_le_one_6 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (le_of_eq (map_one w)))

theorem delta_one_bound_1 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : WeightedFiberEstimate 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [mul_one, one_mul, map_one] at h
  have e : δ 1 - δ 1 - δ 1 = - δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem logarithmic_product_defect_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : WeightedFiberEstimate 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have h := hap.mul x y
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) * (x * y)⁻¹ := by
    field_simp
    ring
  have hxy : w (x * y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hx hy)
  rw [e, map_mul, map_inv₀]
  calc w (δ (x * y) - x * δ y - y * δ x) * (w (x * y))⁻¹
      ≤ w 2 * (w x * w y) * (w (x * y))⁻¹ := mul_le_mul_left h _
    _ = w 2 := by rw [← map_mul, mul_assoc, mul_inv_cancel₀ hxy, mul_one]

theorem log_deriv_inv_error_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : WeightedFiberEstimate 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
  have h := logarithmic_product_defect_bound hap hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, div_one] at h
  have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - δ x / x - δ x⁻¹ / x⁻¹) := by ring
  rw [e]
  exact le_trans (Valuation.map_sub _ _ _) (max_le (delta_one_bound_1 hap) h)

theorem log_deriv_nat_pow_error_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : WeightedFiberEstimate 2 w δ) {x : F} (hx : x ≠ 0) (n : ℕ) :
    w (δ (x ^ n) / x ^ n - n * (δ x / x)) ≤ w 2 := by
  induction n with
  | zero => simpa using delta_one_bound_1 hap
  | succ n ih =>
    have h := logarithmic_product_defect_bound hap (pow_ne_zero n hx) hx
    have e : δ (x ^ (n + 1)) / x ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ n * x) / (x ^ n * x) - δ (x ^ n) / x ^ n - δ x / x) +
          (δ (x ^ n) / x ^ n - n * (δ x / x)) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le h ih)

theorem symbol_eq_cross_difference {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * (D h / h) - δ h / h * (D g / g) := by
  unfold symbol
  field_simp

theorem log_deriv_inv_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {h : F} (hh : h ≠ 0) : D h⁻¹ / h⁻¹ = -(D h / h) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem log_deriv_mul_eighth_power {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    D (g * k ^ 8) / (g * k ^ 8) = D g / g + 8 * (D k / k) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul]
  field_simp
  push_cast
  ring

theorem symbol_inv_octic_error_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hap : WeightedFiberEstimate 2 w δ) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (symbol D δ (g * h⁻¹ ^ 8) h⁻¹ + symbol D δ g h) ≤
      w 2 * max (w (D h / h)) (w (D (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8))) := by
  have hk : h⁻¹ ≠ 0 := inv_ne_zero hh
  have h_loc_4624 : h⁻¹ ^ 8 ≠ 0 := pow_ne_zero 8 hk
  have hg' : g * h⁻¹ ^ 8 ≠ 0 := mul_ne_zero hg h_loc_4624
  have double_block_equiv_1 := log_deriv_inv_error_le hap hh
  have number_field_polynomial_4 : w (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
    have e : δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h) =
        (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
          (δ (h⁻¹ ^ 8) / h⁻¹ ^ 8 - ((8 : ℕ) : F) * (δ h⁻¹ / h⁻¹)) +
          ((8 : ℕ) : F) * (δ h⁻¹ / h⁻¹ + δ h / h) := by
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
      (max_le (logarithmic_product_defect_bound hap hg h_loc_4624) (log_deriv_nat_pow_error_le hap hk 8))) ?_)
    rw [map_mul]
    calc w ((8 : ℕ) : F) * w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ 1 * w 2 :=
          mul_le_mul' (valuation_nat_cast_le_one_6 w 8) double_block_equiv_1
      _ = w 2 := one_mul _
  have key : symbol D δ (g * h⁻¹ ^ 8) h⁻¹ + symbol D δ g h =
      -((δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) * (D h / h) +
        (δ h⁻¹ / h⁻¹ + δ h / h) * (D (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8))) := by
    rw [symbol_eq_cross_difference D δ hg' hk, symbol_eq_cross_difference D δ hg hh,
      log_deriv_mul_eighth_power D hg hk, log_deriv_inv_7 D hh]
    ring
  rw [key, Valuation.map_neg]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
  · exact le_trans (mul_le_mul_left number_field_polynomial_4 _) (mul_le_mul_right (le_max_left _ _) _)
  · exact le_trans (mul_le_mul_left double_block_equiv_1 _) (mul_le_mul_right (le_max_right _ _) _)

theorem valuation_center_scale_sub {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (eva_108 : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    valuation_center_1 D δ (exi_116 c) - valuation_center_1 D δ c = -(loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) *
      (symbol D δ (loc_100 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) (c 1 / c 3)⁻¹ +
        symbol D δ (loc_100 c / c 3 ^ 8) (c 1 / c 3)) := by
  have h1 := eva_108 1
  have h3 := eva_108 3
  have integral_polynomial_hypothesis_of_aux_conditions : exi_116 c 1 = c 3 := rfl
  have eval_zero_combination_eq_sq : exi_116 c 3 = c 1 := rfl
  have spe_100 : loc_100 (exi_116 c) = loc_100 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * heq
  have e1 : loc_100 (exi_116 c) / exi_116 c 3 ^ 8 = loc_100 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8 := by
    rw [spe_100, eval_zero_combination_eq_sq]
    field_simp
  have e2 : exi_116 c 1 / exi_116 c 3 = (c 1 / c 3)⁻¹ := by
    rw [integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq, inv_div]
  have finite_prime_condition_of_max_valuation_diff : lam D (exi_116 c) = - lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    field_simp
    ring
  unfold valuation_center_1
  rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq]
  field_simp
  ring

theorem log_deriv_ratio_eq_lambda {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (eva_108 : ∀ i, c i ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  have h1 := eva_108 1
  have h3 := eva_108 3
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  unfold lam exi_101
  field_simp

theorem normalized_statistic_log_deriv_transform {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (eva_108 : ∀ i, c i ≠ 0) (hb : c 0 ^ 8 ≠ c 1 ^ 8) :
    D (loc_100 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) / (loc_100 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) =
      8 * c 0 ^ 7 * exi_101 D c 1 0 / (c 1 * loc_100 c) := by
  have h0 := eva_108 0
  have h1 := eva_108 1
  have h3 := eva_108 3
  have hb' : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hb
  have eg : loc_100 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8 = (c 0 ^ 8 - c 1 ^ 8) / c 1 ^ 8 := by
    unfold loc_100
    field_simp
  rw [eg, Derivation.leibniz_div, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  unfold exi_101 loc_100
  field_simp
  push_cast
  ring

theorem octic_coordinate_valuation_estimate {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (h2 : w 2 < 1)
    (c : Fin 4 → F) (X N : Γ) (eva_108 : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hb : c 0 ^ 8 ≠ c 1 ^ 8) (hc : ∀ i, w (c i) = N) (hnA : n746359 w c = N)
    (hbe : w (loc_100 c) = w 4 * N ^ 8) (h_loc_24386 : X ≠ 0) (hX : X = w 2 * f670928 D w c ^ 2)
    (fde_100 : w (generic_fiber_trdeg_formula D c) = X) (hnn : o153732 D w c * f670928 D w c ≤ w 2 * X)
    (h_loc_9086 : w (valuation_center_1 D δ c) < X) :
    w (valuation_center_1 D δ (exi_116 c)) < X := by
  have h1 := eva_108 1
  have h3 := eva_108 3
  have exc_101 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have lie_103 : N ≠ 0 := by rw [← hc 0]; exact (Valuation.ne_zero_iff _).mpr (eva_108 0)
  have h_ne_zero_401 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have h_loc_14296 : w 8 = w 2 * w 2 * w 2 := by rw [← map_mul, ← map_mul]; norm_num
  have homogeneous_pred : w (lam D c) ^ 2 * w 2 = X := by
    have e : generic_fiber_trdeg_formula D c = lam D c ^ 2 * (loc_100 c / (2 * c 1 ^ 4 * c 3 ^ 4)) := by
      unfold generic_fiber_trdeg_formula
      ring
    rw [← fde_100, e, map_mul, map_pow, map_div₀, map_mul, map_mul, map_pow, map_pow, hc 1, hc 3,
      hbe, h_ne_zero_401]
    congr 1
    field_simp
  have hep : w (lam D c) = f670928 D w c := by
    have e : w (lam D c) ^ 2 * w 2 = f670928 D w c ^ 2 * w 2 := by rw [homogeneous_pred, hX, mul_comm]
    exact pow_left_injective two_ne_zero (mul_right_cancel₀ exc_101 e)
  have h_lt_475 : f670928 D w c ≠ 0 := by
    intro h
    apply h_loc_24386
    rw [hX, h]
    simp
  have hQ : w (8 * c 0 ^ 7 * exi_101 D c 1 0 / (c 1 * loc_100 c)) = w 2 * (w (exi_101 D c 1 0) / N ^ 2) := by
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, h_loc_14296, hc 0, hc 1, hbe, h_ne_zero_401]
    field_simp
  have mat_106 : w (exi_101 D c 1 0) ≤ max (w (exi_101 D c 0 1)) (w (exi_101 D c 2 3)) := by
    have e : exi_101 D c 1 0 = - exi_101 D c 0 1 := by
      unfold exi_101
      ring
    rw [e, Valuation.map_neg]
    exact le_max_left _ _
  have h_le_1886 : w (exi_101 D c 1 0) / N ^ 2 ≤ o153732 D w c := by
    unfold o153732
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left mat_106 _
  have h_loc_25134 : o153732 D w c ≤ w 2 * w 2 * f670928 D w c := by
    refine le_of_mul_le_mul_right ?_ (zero_lt_iff.mpr h_lt_475)
    calc o153732 D w c * f670928 D w c ≤ w 2 * X := hnn
      _ = w 2 * w 2 * f670928 D w c * f670928 D w c := by rw [hX]; simp only [sq, mul_assoc]
  have mem_base_of_mem_dvr_localizations : w 2 ≤ 1 := le_of_lt h2
  have h_mem_608 : w (8 * c 0 ^ 7 * exi_101 D c 1 0 / (c 1 * loc_100 c)) ≤ w (lam D c) := by
    rw [hQ, hep]
    calc w 2 * (w (exi_101 D c 1 0) / N ^ 2) ≤ w 2 * (w 2 * w 2 * f670928 D w c) :=
          mul_le_mul_right (le_trans h_le_1886 h_loc_25134) _
      _ ≤ 1 * (1 * 1 * f670928 D w c) :=
          mul_le_mul' mem_base_of_mem_dvr_localizations (mul_le_mul_left (mul_le_mul' mem_base_of_mem_dvr_localizations mem_base_of_mem_dvr_localizations) _)
      _ = f670928 D w c := by simp
  have hg : loc_100 c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hb) (pow_ne_zero 8 h3)
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have hlo_119 := symbol_inv_octic_error_le D hap hg hh
  rw [log_deriv_ratio_eq_lambda D c eva_108, normalized_statistic_log_deriv_transform D c eva_108 hb, max_eq_left h_mem_608] at hlo_119
  have h_loc_5513 : generic_fiber_trdeg_formula D c = loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * lam D c := by
    unfold generic_fiber_trdeg_formula
    ring
  have hdiff : w (valuation_center_1 D δ (exi_116 c) - valuation_center_1 D δ c) ≤ w 2 * X := by
    rw [valuation_center_scale_sub D δ c eva_108 heq, map_mul, Valuation.map_neg]
    calc w (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) *
          w (symbol D δ (loc_100 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) (c 1 / c 3)⁻¹ +
            symbol D δ (loc_100 c / c 3 ^ 8) (c 1 / c 3))
        ≤ w (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) * (w 2 * w (lam D c)) :=
          mul_le_mul_right hlo_119 _
      _ = w 2 * w (generic_fiber_trdeg_formula D c) := by rw [h_loc_5513, map_mul, mul_left_comm]
      _ = w 2 * X := by rw [fde_100]
  have hlt : w 2 * X < X := by
    calc w 2 * X < 1 * X := mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr h_loc_24386)
      _ = X := one_mul X
  have e : valuation_center_1 D δ (exi_116 c) = (valuation_center_1 D δ (exi_116 c) - valuation_center_1 D δ c) + valuation_center_1 D δ c := by ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt hdiff hlt) h_loc_9086)

theorem directional_estimate_of_unit_scale (lattice_period_condition_holds : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : directional_valuation_bound_1 S c X) (h1 : e721402 S.wei_121 c = 1)
    (hs' : Com_101 D (exi_116 c)) :
    directional_valuation_bound_1 S (exi_116 c) X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, finite_criterion_of_specialization, hR, hei_103, h2n, h_loc_12458, hnb, hXe, fde_100, hnn, h_loc_9086⟩ := hC
  obtain ⟨-, -, h_loc_7203, -⟩ := regular_measure_coordinate_values D S.wei_121 S.δ0 c hs hR
  obtain ⟨h_loc_13567, hep⟩ := regular_half_turn_of_min_one D S.wei_121 S.δ0 c hs hR h1
  have eva_108 := hs.ne
  have h_mem_1609 := quadruple_value_pair_swap S.wei_121 c
  have lie_103 : n746359 S.wei_121 c ≠ 0 := by rw [← h2n]; exact (Valuation.ne_zero_iff _).mpr (eva_108 2)
  have hmax : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) = n746359 S.wei_121 c := by
    have e := h1
    unfold e721402 at e
    exact (div_eq_one_iff_eq lie_103).mp e
  have hc0 : S.wei_121 (c 0) = n746359 S.wei_121 c := by rw [← hmax, ← hei_103, max_self]
  have hc1 : S.wei_121 (c 1) = n746359 S.wei_121 c := by rw [← hei_103, hc0]
  have spe_100 : loc_100 (exi_116 c) = loc_100 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  have h_loc_6166 : o097893 S.wei_121 (exi_116 c) = o097893 S.wei_121 c := by unfold o097893; rw [spe_100, h_mem_1609]
  have h_loc_3600 : o153732 D S.wei_121 (exi_116 c) = o153732 D S.wei_121 c := by
    show max (S.wei_121 (exi_101 D c 2 3)) (S.wei_121 (exi_101 D c 0 1)) / n746359 S.wei_121 (exi_116 c) ^ 2 = _
    rw [max_comm, h_mem_1609]
    rfl
  have hbe : S.wei_121 (loc_100 c) = S.wei_121 4 * n746359 S.wei_121 c ^ 8 := by
    have e := hnb
    rw [h1, one_pow, mul_one] at e
    unfold o097893 at e
    exact (div_eq_iff (pow_ne_zero 8 lie_103)).mp e
  have hci : ∀ i, S.wei_121 (c i) = n746359 S.wei_121 c := by
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact h2n
    · exact h_loc_12458
  refine ⟨hs', hX, finite_criterion_of_specialization, h_loc_13567, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show S.wei_121 (c 2) = S.wei_121 (c 3)
    rw [h2n, h_loc_12458]
  · show S.wei_121 (c 0) = _
    rw [h_mem_1609, hc0]
  · show S.wei_121 (c 1) = _
    rw [h_mem_1609, hc1]
  · rw [h_loc_6166, hnb, h_loc_7203, h1]
  · rw [hXe, h_loc_7203, h1, hep]
  · rw [fiber_invariant_scale_of_octic D c eva_108 hs.eq, fde_100]
  · rw [h_loc_3600, hep]
    exact hnn
  · refine octic_coordinate_valuation_estimate D S.wei_121 S.δ0 S.mul_vec_projection S.small c X (n746359 S.wei_121 c) eva_108 hs.eq hs.off.1
      hci rfl hbe hX ?_ fde_100 hnn h_loc_9086
    rw [hXe, h1, one_mul]

theorem derivation_pow_succ_error_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : WeightedFiberEstimate 2 w δ) (g : F) (n : ℕ) :
    w (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g) ≤ w 2 * w g ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul (g ^ (n + 1)) g
    simp only [Nat.cast_ofNat] at hm
    have e : δ (g ^ (n + 1 + 1)) - (((n + 1 : ℕ) : F) + 1) * g ^ (n + 1) * δ g =
        (δ (g ^ (n + 1) * g) - g ^ (n + 1) * δ g - g * δ (g ^ (n + 1))) +
          g * (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, pow_succ (w g) (n + 1)]
    · rw [map_mul]
      calc w g * w (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g)
          ≤ w g * (w 2 * w g ^ (n + 1)) := mul_le_mul' le_rfl ih
        _ = w 2 * w g ^ (n + 1 + 1) := by rw [pow_succ (w g) (n + 1)]; ac_rfl

theorem valuation_div_lt_one_of_valuation_lt {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w x < w y) : w (x / y) < 1 := by
  rw [map_div₀]
  exact (div_lt_one₀ ((Valuation.pos_iff w).mpr hy)).mpr h

theorem dyadic_symbol_estimate (lattice_period_condition_holds : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (A b : F) (hA : A ≠ 0) (hb : b ≠ 0) (h_loc_20842 : D b ≠ 0)
    (hA1 : w (A - 1) < 1) (hA2 : w (A ^ 2 - 1) < 1) (hE : w (A ^ 8 - 1) = w 4) :
    w ((A ^ 8 - 1) * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
      (A ^ 8 * (2 * symbol D δ A b / (D b / b)) + (A ^ 4 - 1) / 2)) < 1 := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_le_6587 : (2 : F) ≠ 0 := two_ne_zero
  have hlo_139 : (4 : F) ≠ 0 := by norm_num
  have h_lt_287 : 0 < w 2 := (Valuation.pos_iff w).mpr h_le_6587
  have h_ne_zero_401 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have h_lt_683 : 0 < w 4 := (Valuation.pos_iff w).mpr hlo_139
  have h_loc_1940 : A ^ 8 - 1 ≠ 0 := by
    intro h
    rw [h, map_zero] at hE
    exact absurd hE.symm (ne_of_gt h_lt_683)
  have hP0 : b ^ 8 ≠ 0 := pow_ne_zero _ hb
  set E := A ^ 8 - 1 with h_loc_18443
  set P := b ^ 8 with h_loc_20177
  have hDE : D E = 8 * A ^ 7 * D A := by
    rw [h_loc_18443, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have h_loc_19178 : D P = 8 * b ^ 7 * D b := by
    rw [h_loc_20177, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have h_loc_12701 : D (P * E) = P * (8 * A ^ 7 * D A) + E * (8 * b ^ 7 * D b) := by
    rw [Derivation.leibniz, hDE, h_loc_19178, smul_eq_mul, smul_eq_mul]
  have key : E * symbol D δ (P * E) b / (4 * (D b / b)) -
      (A ^ 8 * (2 * symbol D δ A b / (D b / b)) + (A ^ 4 - 1) / 2) =
      (δ E / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) / 2 +
        (δ (P * E) - P * δ E - E * δ P) / (4 * P) +
        E * (δ P - (((7 : ℕ) : F) + 1) * b ^ 7 * δ b) / (4 * P) := by
    unfold symbol
    rw [h_loc_12701]
    rw [h_loc_20177]
    field_simp
    push_cast
    ring
  rw [key]
  have hr := (lattice_period_condition_holds K F w δ h2 hap).2 A hA1
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
  · apply valuation_div_lt_one_of_valuation_lt w h_le_6587
    refine lt_of_le_of_lt hr (max_lt ?_ (max_lt ?_ ?_))
    · rw [map_mul]; exact mul_lt_of_lt_one_right h_lt_287 hA2
    · rw [h_ne_zero_401]; exact mul_lt_of_lt_one_right h_lt_287 h2
    · rw [hE, h_ne_zero_401]; exact mul_lt_of_lt_one_right h_lt_287 h2
  · apply valuation_div_lt_one_of_valuation_lt w (mul_ne_zero hlo_139 hP0)
    have hm := hap.mul P E
    simp only [Nat.cast_ofNat] at hm
    refine lt_of_le_of_lt hm ?_
    rw [map_mul, hE]
    have hpos : 0 < w P * w 4 := mul_pos ((Valuation.pos_iff w).mpr hP0) h_lt_683
    calc w 2 * (w P * w 4) < w P * w 4 := mul_lt_of_lt_one_left hpos h2
      _ = w 4 * w P := mul_comm _ _
  · apply valuation_div_lt_one_of_valuation_lt w (mul_ne_zero hlo_139 hP0)
    have hp : w (δ P - (((7 : ℕ) : F) + 1) * b ^ 7 * δ b) ≤ w 2 * w b ^ 8 :=
      derivation_pow_succ_error_le hap b 7
    rw [map_mul, map_mul, hE]
    refine mul_lt_mul_of_pos_left (lt_of_le_of_lt hp ?_) h_lt_683
    have hpos : 0 < w P := (Valuation.pos_iff w).mpr hP0
    rw [h_loc_20177, map_pow] at hpos ⊢
    exact mul_lt_of_lt_one_left hpos h2

theorem symbol_error_of_derivation_change {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (A b : F) (hA : A ≠ 0) (hb : b ≠ 0)
    (h_loc_20842 : D b ≠ 0) (hμ : w (D A / A) ≤ w 4 * w (D b / b)) :
    w (2 * symbol D δ' A b / (D b / b) - 2 * symbol D δ A b / (D b / b)) < 1 := by
  have hlo_200 : D b / b ≠ 0 := div_ne_zero h_loc_20842 hb
  have mul_map_div_of_fixed : 0 < w (D b / b) := (Valuation.pos_iff w).mpr hlo_200
  have h_ne_zero_401 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' (le_of_lt h2) (le_of_lt h2)
  have e : 2 * symbol D δ' A b / (D b / b) - 2 * symbol D δ A b / (D b / b) =
      2 * ((δ' A - δ A - φ * D A) / A) -
        2 * ((D A / A) / (D b / b)) * ((δ' b - δ b - φ * D b) / b) := by
    unfold symbol
    field_simp
    ring
  rw [e]
  have hq : ∀ g, g ≠ 0 → w ((δ' g - δ g - φ * D g) / g) ≤ w 2 := fun g hg => by
    rw [map_div₀]
    exact (div_le_iff₀ ((Valuation.pos_iff w).mpr hg)).mpr (hc g)
  refine Valuation.map_sub_lt _ ?_ ?_
  · rw [map_mul]
    exact mul_lt_one' h2 (lt_of_le_of_lt (hq A hA) h2)
  · rw [map_mul, map_mul]
    have hy : w ((D A / A) / (D b / b)) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one₀ mul_map_div_of_fixed).mpr (le_trans hμ (mul_le_of_le_one_left (zero_le') h_ne_zero_401))
    refine mul_lt_one' ?_ (lt_of_le_of_lt (hq b hb) h2)
    exact lt_of_le_of_lt (mul_le_of_le_one_right (zero_le') hy) h2

theorem base_derivation_invariant_bound (lattice_period_condition_holds : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : directional_valuation_bound_1 S c X) (d : S.Dir) :
    S.wei_121 (derivation_invariant D c * (four_point_differential D (S.δ d) c + quartic_invariant c)) < X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, -, -, hei_103, -, h_le_4774, hnb, -, fde_100, hnn, h_loc_9086⟩ := hC
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have h_le_6587 : (2 : F) ≠ 0 := two_ne_zero
  have hlo_139 : (4 : F) ≠ 0 := by norm_num
  have exists_norm_reduction : S.wei_121 2 < 1 := by exact_mod_cast S.small
  have h_lt_287 : 0 < S.wei_121 2 := (Valuation.pos_iff _).mpr h_le_6587
  have h_ne_zero_401 : S.wei_121 4 = S.wei_121 2 * S.wei_121 2 := by rw [← map_mul]; norm_num
  have h_lt_683 : 0 < S.wei_121 4 := (Valuation.pos_iff _).mpr hlo_139
  have h_lt_136 : S.wei_121 4 < 1 := by rw [h_ne_zero_401]; exact mul_lt_one' exists_norm_reduction exists_norm_reduction
  have h_le_8709 : 0 < X := zero_lt_iff.mpr hX
  have h_le_1616 : WeightedFiberEstimate 2 S.wei_121 S.δ0 := S.mul_vec_projection
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := fun g => by
    have h := hφ g
    simp only [Nat.cast_ofNat] at h
    exact h
  have hnA : n746359 S.wei_121 c = S.wei_121 (c 3) := h_le_4774.symm
  have h_le_2043 : 0 < S.wei_121 (c 1) := (Valuation.pos_iff _).mpr h1
  have h_lt_129 : 0 < S.wei_121 (c 3) := (Valuation.pos_iff _).mpr h3
  have h_le_644 : S.wei_121 (c 1) ≤ S.wei_121 (c 3) := by
    rw [← hnA]
    exact Finset.le_sup (f := fun i => S.wei_121 (c i)) (Finset.mem_univ 1)
  set A := c 0 / c 1 with h_arg_14139
  set b := c 1 / c 3 with h_arg_12842
  have h_ne_zero_861 : A ≠ 0 := div_ne_zero h0 h1
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := div_ne_zero h1 h3
  have h_lt_62 : S.wei_121 A = 1 := by rw [h_arg_14139, map_div₀, hei_103, div_self (ne_of_gt h_le_2043)]
  have hwb : S.wei_121 b ≤ 1 := by
    rw [h_arg_12842, map_div₀]
    exact (div_le_one₀ h_lt_129).mpr h_le_644
  have h_le_6229 : c 0 = A * c 1 := by rw [h_arg_14139]; field_simp
  have h_ne_zero_1003 : c 1 = b * c 3 := by rw [h_arg_12842]; field_simp
  have h_le_3234 : derivation_invariant D c = 2 * b ^ 4 * lam D c ^ 2 := rfl
  have hat : ∀ δ, four_point_differential D δ c = 2 * symbol D δ A b / lam D c := fun δ => rfl
  have harnack_imaginary_part : quartic_invariant c = (A ^ 4 - 1) / 2 := rfl
  have hbe : loc_100 c / c 3 ^ 8 = b ^ 8 * (A ^ 8 - 1) := by
    unfold loc_100
    rw [h_arg_14139, h_arg_12842]
    field_simp
  have h_loc_5387 : valuation_center_1 D S.δ0 c =
      loc_100 c * lam D c * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (2 * c 1 ^ 4 * c 3 ^ 4) := by
    unfold valuation_center_1
    rw [hbe]
  clear_value A b
  have h_loc_10206 : exi_101 D c 3 1 = c 3 ^ 2 * D b := by
    unfold exi_101
    rw [h_ne_zero_1003, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have h_loc_11664 : exi_101 D c 1 0 = c 1 ^ 2 * D A := by
    unfold exi_101
    rw [h_le_6229, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have h_ne_112 : D b ≠ 0 := by
    intro h
    apply hs.mat_109 3 1 (by decide)
    rw [h_loc_10206, h, mul_zero]
  have h_ne_zero_508 : D A ≠ 0 := by
    intro h
    apply hs.mat_109 1 0 (by decide)
    rw [h_loc_11664, h, mul_zero]
  have homogeneous_pred : lam D c = D b / b := by
    unfold lam
    rw [h_loc_10206, h_ne_zero_1003]
    field_simp
  rw [homogeneous_pred] at h_le_3234 hat h_loc_5387
  have hE : S.wei_121 (A ^ 8 - 1) = S.wei_121 4 := by
    have h := hnb
    unfold o097893 e721402 at h
    rw [hei_103, max_self, hnA] at h
    have h' : S.wei_121 (b ^ 8 * (A ^ 8 - 1)) = S.wei_121 4 * S.wei_121 (b ^ 8) := by
      rw [← hbe, map_div₀, map_pow, h, h_arg_12842, map_pow, map_div₀]
    rw [map_mul, mul_comm (S.wei_121 4)] at h'
    exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 8 analytic_polynomial_condition_of_special_linear)) h'
  have h_le_4465 : ∀ x : F, S.wei_121 x ≤ 1 → S.wei_121 (x - 1) ≤ 1 := fun x hx =>
    le_trans (Valuation.map_sub _ _ _) (max_le hx (le_of_eq (map_one _)))
  have h_loc_6181 : ∀ x : F, S.wei_121 2 < S.wei_121 x → S.wei_121 (x + 2) = S.wei_121 x := fun x hx =>
    Valuation.map_add_eq_of_lt_left _ hx
  have hA1 : S.wei_121 (A - 1) < 1 := by
    by_contra eva_108
    have e1 : S.wei_121 (A - 1) = 1 := le_antisymm (h_le_4465 A (le_of_eq h_lt_62)) (not_lt.mp eva_108)
    have g : ∀ y : F, S.wei_121 y = 1 → S.wei_121 (y + 2) = 1 := fun y hy => by
      rw [h_loc_6181 y (by rw [hy]; exact exists_norm_reduction), hy]
    have e2 : S.wei_121 (A ^ 2 - 1) = 1 := by
      rw [show A ^ 2 - 1 = (A - 1) * ((A - 1) + 2) by ring, map_mul, e1, g _ e1, one_mul]
    have finite_prime_condition_of_max_valuation_diff : S.wei_121 (A ^ 4 - 1) = 1 := by
      rw [show A ^ 4 - 1 = (A ^ 2 - 1) * ((A ^ 2 - 1) + 2) by ring, map_mul, e2, g _ e2, one_mul]
    have differential_control_of_integrality : S.wei_121 (A ^ 8 - 1) = 1 := by
      rw [show A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) by ring, map_mul, finite_prime_condition_of_max_valuation_diff, g _ finite_prime_condition_of_max_valuation_diff, one_mul]
    rw [hE] at differential_control_of_integrality
    exact absurd differential_control_of_integrality (ne_of_lt h_lt_136)
  have hA2 : S.wei_121 (A ^ 2 - 1) < 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * ((A - 1) + 2) by ring, map_mul]
    exact mul_lt_one' hA1 (Valuation.map_add_lt _ hA1 exists_norm_reduction)
  have matrix_differential_eq : S.wei_121 (A ^ 4 - 1) ≤ S.wei_121 2 := by
    by_contra eva_108
    have hgt := not_le.mp eva_108
    have e : S.wei_121 (A ^ 8 - 1) = S.wei_121 (A ^ 4 - 1) * S.wei_121 (A ^ 4 - 1) := by
      rw [show A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) by ring, map_mul, h_loc_6181 _ hgt]
    rw [hE, h_ne_zero_401] at e
    have hlt : S.wei_121 2 * S.wei_121 2 < S.wei_121 (A ^ 4 - 1) * S.wei_121 (A ^ 4 - 1) :=
      mul_lt_mul'' hgt hgt zero_le' zero_le'
    exact absurd e (ne_of_lt hlt)
  have h_le_2432 : S.wei_121 (quartic_invariant c) ≤ 1 := by
    rw [harnack_imaginary_part, map_div₀]
    exact (div_le_one₀ h_lt_287).mpr matrix_differential_eq
  have hμ : S.wei_121 (D A / A) ≤ S.wei_121 4 * S.wei_121 (D b / b) := by
    have hn1 : S.wei_121 (exi_101 D c 0 1) / n746359 S.wei_121 c ^ 2 ≤ o153732 D S.wei_121 c := by
      unfold o153732
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have he1 : S.wei_121 (exi_101 D c 3 1) / n746359 S.wei_121 c ^ 2 ≤ f670928 D S.wei_121 c := by
      unfold f670928
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2))
        (Finset.mem_univ ((3 : Fin 4), (1 : Fin 4)))) le_rfl
    have height_bound_prod := le_trans (mul_le_mul' hn1 he1) hnn
    rw [hnA, ← fde_100] at height_bound_prod
    have hP : S.wei_121 (exi_101 D c 0 1 / c 3 ^ 2 * (exi_101 D c 3 1 / c 3 ^ 2)) ≤ S.wei_121 (2 * generic_fiber_trdeg_formula D c) := by
      rw [map_mul, map_mul, map_div₀, map_div₀, map_pow]
      exact height_bound_prod
    have h_lt_370 : exi_101 D c 0 1 = - (c 1 ^ 2 * D A) := by
      rw [← h_loc_11664]
      unfold exi_101
      ring
    have local_valuation_transfer_of_variable_family : 2 * generic_fiber_trdeg_formula D c = -(exi_101 D c 0 1 / c 3 ^ 2 * (exi_101 D c 3 1 / c 3 ^ 2)) *
        (D b / b * (A ^ 8 - 1) * b / (A * (D A / A))) := by
      rw [h_lt_370, h_loc_10206]
      unfold generic_fiber_trdeg_formula loc_100
      rw [homogeneous_pred, h_le_6229, h_ne_zero_1003]
      field_simp
    have hP0 : 0 < S.wei_121 (exi_101 D c 0 1 / c 3 ^ 2 * (exi_101 D c 3 1 / c 3 ^ 2)) := by
      rw [Valuation.pos_iff, h_lt_370, h_loc_10206]
      have n1 : c 1 ^ 2 * D A ≠ 0 := mul_ne_zero (pow_ne_zero _ h1) h_ne_zero_508
      have power_growth_estimate_of_le_pow : c 3 ^ 2 * D b ≠ 0 := mul_ne_zero (pow_ne_zero _ h3) h_ne_112
      exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr n1) (pow_ne_zero _ h3))
        (div_ne_zero power_growth_estimate_of_le_pow (pow_ne_zero _ h3))
    generalize hQ : exi_101 D c 0 1 / c 3 ^ 2 * (exi_101 D c 3 1 / c 3 ^ 2) = Q at hP local_valuation_transfer_of_variable_family hP0
    generalize int_109 : D b / b * (A ^ 8 - 1) * b / (A * (D A / A)) = Z at local_valuation_transfer_of_variable_family
    rw [local_valuation_transfer_of_variable_family, map_mul, Valuation.map_neg] at hP
    have h_le_51 : 1 ≤ S.wei_121 Z := by
      rw [← mul_le_mul_iff_right₀ hP0, mul_one]
      exact hP
    rw [← int_109, map_div₀, map_mul, map_mul, map_mul, h_lt_62, one_mul, hE] at h_le_51
    have hμp : 0 < S.wei_121 (D A / A) := (Valuation.pos_iff _).mpr (div_ne_zero h_ne_zero_508 h_ne_zero_861)
    rw [le_div_iff₀ hμp, one_mul] at h_le_51
    calc S.wei_121 (D A / A) ≤ S.wei_121 (D b / b) * S.wei_121 4 * S.wei_121 b := h_le_51
      _ ≤ S.wei_121 (D b / b) * S.wei_121 4 := mul_le_of_le_one_right zero_le' hwb
      _ = S.wei_121 4 * S.wei_121 (D b / b) := mul_comm _ _
  have h_loc_13612 : S.wei_121 (derivation_invariant D c) = X := by
    have e : derivation_invariant D c * (A ^ 8 - 1) = 4 * generic_fiber_trdeg_formula D c := by
      rw [h_le_3234]
      unfold generic_fiber_trdeg_formula loc_100
      rw [homogeneous_pred, h_le_6229, h_ne_zero_1003]
      field_simp
      ring
    have e' := congrArg S.wei_121 e
    rw [map_mul, map_mul, hE, fde_100, mul_comm] at e'
    exact mul_left_cancel₀ (ne_of_gt h_lt_683) e'
  have hm := dyadic_symbol_estimate lattice_period_condition_holds D S.wei_121 S.δ0 exists_norm_reduction h_le_1616 A b h_ne_zero_861 analytic_polynomial_condition_of_special_linear h_ne_112 hA1 hA2 hE
  have hY : S.wei_121 ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b))) < 1 := by
    have e : valuation_center_1 D S.δ0 c = derivation_invariant D c *
        ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b))) := by
      rw [h_loc_5387, h_le_3234]
      generalize symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b = s
      unfold loc_100
      rw [h_le_6229, h_ne_zero_1003]
      field_simp
      ring
    have h := h_loc_9086
    rw [e, map_mul, h_loc_13612] at h
    exact (mul_lt_mul_iff_right₀ h_le_8709).mp (by rw [mul_one]; exact h)
  rw [← hat S.δ0] at hm
  rw [← harnack_imaginary_part] at hm
  have h_diff : S.wei_121 (A ^ 8 * four_point_differential D S.δ0 c + quartic_invariant c) < 1 := by
    have e : A ^ 8 * four_point_differential D S.δ0 c + quartic_invariant c =
        (A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
          ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
            (A ^ 8 * four_point_differential D S.δ0 c + quartic_invariant c)) := by ring
    rw [e]
    exact Valuation.map_sub_lt _ hY hm
  have h_ne_zero_780 : S.wei_121 (four_point_differential D S.δ0 c) ≤ 1 := by
    have e : A ^ 8 * four_point_differential D S.δ0 c =
        (A ^ 8 * four_point_differential D S.δ0 c + quartic_invariant c) - quartic_invariant c := by ring
    have h := le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt h_diff) h_le_2432)
    rw [← e, map_mul, map_pow, h_lt_62, one_pow, one_mul] at h
    exact h
  have hs0 : S.wei_121 (four_point_differential D S.δ0 c + quartic_invariant c) < 1 := by
    have e : four_point_differential D S.δ0 c + quartic_invariant c =
        (A ^ 8 * four_point_differential D S.δ0 c + quartic_invariant c) -
          (A ^ 8 - 1) * four_point_differential D S.δ0 c := by ring
    rw [e]
    refine Valuation.map_sub_lt _ h_diff ?_
    rw [map_mul, hE]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le' h_ne_zero_780) h_lt_136
  have hdir := symbol_error_of_derivation_change D S.wei_121 S.δ0 (S.δ d) φ exists_norm_reduction hc A b h_ne_zero_861 analytic_polynomial_condition_of_special_linear h_ne_112 hμ
  rw [← hat S.δ0, ← hat (S.δ d)] at hdir
  have module_condition_of_valuation_and_aut : S.wei_121 (four_point_differential D (S.δ d) c + quartic_invariant c) < 1 := by
    have e : four_point_differential D (S.δ d) c + quartic_invariant c =
        (four_point_differential D S.δ0 c + quartic_invariant c) +
          (four_point_differential D (S.δ d) c - four_point_differential D S.δ0 c) := by ring
    rw [e]
    exact Valuation.map_add_lt _ hs0 hdir
  rw [map_mul, h_loc_13612]
  exact mul_lt_of_lt_one_right h_le_8709 module_condition_of_valuation_and_aut

theorem near_one_of_square_near_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (hx : w x ≤ 1) (h : w (x ^ 2 - 1) < 1) : w (x - 1) < 1 := by
  have h1 : w (x - 1) ≤ 1 := Valuation.map_sub_le w hx (by rw [Valuation.map_one])
  have e : (x - 1) ^ 2 = (x ^ 2 - 1) - 2 * (x - 1) := by ring
  have hs : w ((x - 1) ^ 2) < 1 := by
    rw [e]
    refine Valuation.map_sub_lt w h ?_
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  by_contra hc
  push_neg at hc
  rw [Valuation.map_pow, sq] at hs
  exact absurd hs (not_lt.mpr (one_le_mul hc hc))

theorem close_of_eighth_power_close {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (hx : w x ≤ 1) (h : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  have hp : ∀ n : ℕ, w (x ^ n) ≤ 1 := fun n => by
    rw [Valuation.map_pow]; exact pow_le_one' hx n
  have h4 : w (x ^ 4 - 1) < 1 :=
    near_one_of_square_near_one w h2 (hp 4) (by rw [← pow_mul]; exact h)
  have h2' : w (x ^ 2 - 1) < 1 :=
    near_one_of_square_near_one w h2 (hp 2) (by rw [← pow_mul]; exact h4)
  exact near_one_of_square_near_one w h2 hx h2'

theorem valuation_eq_one_of_close_3 {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (h : w (x - 1) < 1) : w x = 1 := by
  have e : x = 1 - (1 - x) := by ring
  have h' : w (1 - x) < w 1 := by rw [Valuation.map_sub_swap, Valuation.map_one]; exact h
  rw [e, Valuation.map_sub_eq_of_lt_left w h', Valuation.map_one]

theorem near_one_mul {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : w (x - 1) < 1) (hy : w (y - 1) < 1) : w (x * y - 1) < 1 := by
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt w ?_ hx
  rw [Valuation.map_mul, valuation_eq_one_of_close_3 w hx, one_mul]
  exact hy

theorem near_one_inv {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (hx : w (x - 1) < 1) : w (x⁻¹ - 1) < 1 := by
  have h1 := valuation_eq_one_of_close_3 w hx
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at h1
    exact zero_ne_one h1
  have e : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
  rw [e, Valuation.map_mul, Valuation.map_neg, Valuation.map_inv, h1, inv_one, mul_one]
  exact hx

theorem pow_sub_one_lt_one_1 {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (hx : w (x - 1) < 1) (n : ℕ) : w (x ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact near_one_mul w ih hx

theorem lt_of_le_mul_small {X y z : Γ} (hX : X ≠ 0) (hz : z ≤ X * y) (hy : y < 1) : z < X :=
  lt_of_le_of_lt hz (mul_lt_of_lt_one_right (zero_lt_iff.mpr hX) hy)

theorem base_value_directional_bound (lattice_period_condition_holds : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : directional_valuation_bound_1 S c X) (d : S.Dir) :
    S.wei_121 (tuple_differential_expression D (S.δ d) c) < X := by
  have hH := base_derivation_invariant_bound lattice_period_condition_holds D S c X hC d
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, -, -, hei_103, h_loc_10225, h_le_4774, hnb, hXe, fde_100, hnn, -⟩ := hC
  have hap : WeightedFiberEstimate 2 S.wei_121 (S.δ d) := directional_weighted_estimate S d
  have hE := derivation_det_error D S.wei_121 (S.δ d) c hap (hs.ne 0) (hs.ne 1) (hs.ne 3)
  have ht : S.wei_121 2 < 1 := by exact_mod_cast S.small
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  have h_loc_10206 : exi_101 D c 3 1 ≠ 0 := hs.mat_109 3 1 (by decide)
  have hl : lam D c ≠ 0 := div_ne_zero h_loc_10206 (mul_ne_zero h1 h3)
  have key : tuple_differential_expression D (S.δ d) c =
      derivation_invariant D c * four_point_differential D (S.δ d) c ^ 2 *
          ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) +
        8 * (row_100 D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 / c 2 ^ 6 -
        4 * (row_100 D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
          (2 * c 0 * exi_101 D c 3 1 * four_point_differential D (S.δ d) c) / c 2 ^ 6 -
        derivation_expression_on_quadruple D c / 2 * (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) := by
    have hm : m768693 D (S.δ d) (exi_116 c) 0 = 4 * row_100 D c (S.δ d ∘ c) 2 := by
      unfold m768693
      rw [scaled_first_det_eq_third]
    have h_le_7086 : exi_101 D (exi_116 c) 1 3 = exi_101 D c 3 1 := rfl
    have h_le_1145 : exi_101 D (exi_116 c) 2 3 = exi_101 D c 0 1 := rfl
    have h_le_6935 : exi_101 D c 1 0 = - exi_101 D c 0 1 := by unfold exi_101; ring
    have a0 : exi_116 c 0 = c 2 := rfl
    have a1 : exi_116 c 1 = c 3 := rfl
    have a2 : exi_116 c 2 = c 0 := rfl
    unfold tuple_differential_expression gro_100
    rw [hm, h_le_7086, h_le_1145, a0, a1, a2]
    simp only [derivation_invariant, four_point_differential, derivation_expression_on_quadruple, lam, h_le_6935]
    generalize row_100 D c (S.δ d ∘ c) 2 = exi_136
    generalize symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) = auxiliary_polynomial_substitution_1
    generalize exi_101 D c 0 1 = Q
    generalize exi_101 D c 3 1 = P at h_loc_10206 ⊢
    field_simp
    ring
  have lie_103 : n746359 S.wei_121 c ≠ 0 := by rw [← h_le_4774]; exact (Valuation.ne_zero_iff _).mpr h3
  have hN : 0 < n746359 S.wei_121 c := zero_lt_iff.mpr lie_103
  have ha0 : S.wei_121 (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h1
  have hem : e721402 S.wei_121 c * n746359 S.wei_121 c = S.wei_121 (c 1) := by
    unfold e721402
    rw [hei_103, max_self, div_mul_cancel₀ _ lie_103]
  have hep : ∀ i j, S.wei_121 (exi_101 D c i j) ≤ f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2 := by
    intro i j
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hnn' : S.wei_121 (exi_101 D c 1 0) ≤ o153732 D S.wei_121 c * n746359 S.wei_121 c ^ 2 := by
    have h_le_6935 : exi_101 D c 1 0 = - exi_101 D c 0 1 := by unfold exi_101; ring
    rw [h_le_6935, Valuation.map_neg]
    unfold o153732
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]
    exact le_max_left _ _
  have h4 : S.wei_121 4 = S.wei_121 2 ^ 2 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, Valuation.map_pow]
  have h_loc_9582 : S.wei_121 8 = S.wei_121 2 ^ 3 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, Valuation.map_pow]
  have h_loc_11540 : S.wei_121 4 < 1 := by
    rw [h4, sq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ht.le) ht
  have h_ne_zero_996 : S.wei_121 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have hbe : S.wei_121 (loc_100 c) = S.wei_121 4 * S.wei_121 (c 1) ^ 8 := by
    have h := hnb
    unfold o097893 at h
    rw [div_eq_iff (pow_ne_zero 8 lie_103)] at h
    rw [h, ← hem, mul_pow, mul_assoc]
  have h_le_3777 : S.wei_121 (c 1) ≤ n746359 S.wei_121 c :=
    Finset.le_sup (f := fun i => S.wei_121 (c i)) (Finset.mem_univ 1)
  have he1 : e721402 S.wei_121 c ≤ 1 := by
    unfold e721402
    rw [hei_103, max_self, div_le_one₀ hN]
    exact h_le_3777
  have hp0 : f670928 D S.wei_121 c ≠ 0 := by
    intro h
    apply hX
    rw [hXe, h]
    simp
  have h_le_2864 : o153732 D S.wei_121 c ≤ e721402 S.wei_121 c * f670928 D S.wei_121 c := by
    have h := mul_le_mul' hnn (le_refl (f670928 D S.wei_121 c)⁻¹)
    rw [mul_inv_cancel_right₀ hp0, hXe] at h
    refine le_trans h ?_
    have e : S.wei_121 2 * (S.wei_121 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2) * (f670928 D S.wei_121 c)⁻¹ =
        (S.wei_121 2 * S.wei_121 2 * e721402 S.wei_121 c) * (e721402 S.wei_121 c * f670928 D S.wei_121 c) *
          (f670928 D S.wei_121 c * (f670928 D S.wei_121 c)⁻¹) := by
      rw [sq]; ac_rfl
    rw [e, mul_inv_cancel₀ hp0, mul_one]
    exact mul_le_of_le_one_left' (mul_le_one' (mul_le_one' ht.le ht.le) he1)
  have h_loc_17208 : generic_fiber_trdeg_formula D c = derivation_invariant D c *
      (quartic_invariant c ^ 2 + quartic_invariant c) := by
    unfold generic_fiber_trdeg_formula derivation_invariant quartic_invariant loc_100
    field_simp
    ring
  have haI : quartic_invariant c ^ 2 + quartic_invariant c = loc_100 c / (4 * c 1 ^ 8) := by
    unfold quartic_invariant loc_100
    field_simp
    ring
  have harnack_imaginary_part : S.wei_121 (quartic_invariant c ^ 2 + quartic_invariant c) = 1 := by
    rw [haI, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, hbe]
    exact div_self (mul_ne_zero h_ne_zero_996 (pow_ne_zero 8 ha0))
  have h_le_3234 : S.wei_121 (derivation_invariant D c) = X := by
    rw [← fde_100, h_loc_17208, Valuation.map_mul, harnack_imaginary_part, mul_one]
  have h_le_5984 : S.wei_121 (quartic_invariant c) ≤ 1 := by
    by_contra hc
    push_neg at hc
    have e : quartic_invariant c ^ 2 + quartic_invariant c =
        quartic_invariant c * (quartic_invariant c + 1) := by ring
    have log_height_add_le_of_finrank_le : S.wei_121 (quartic_invariant c + 1) = S.wei_121 (quartic_invariant c) :=
      Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact hc)
    rw [e, Valuation.map_mul, log_height_add_le_of_finrank_le] at harnack_imaginary_part
    exact absurd harnack_imaginary_part (ne_of_gt (lt_of_lt_of_le hc (le_mul_of_one_le_right' hc.le)))
  have hat_apply_scaled : S.wei_121 (four_point_differential D (S.δ d) c + quartic_invariant c) < 1 := by
    rw [Valuation.map_mul, h_le_3234] at hH
    by_contra hc
    push_neg at hc
    exact absurd hH (not_lt.mpr (le_mul_of_one_le_right' hc))
  have hat : S.wei_121 (four_point_differential D (S.δ d) c) ≤ 1 := by
    have e : four_point_differential D (S.δ d) c =
        (four_point_differential D (S.δ d) c + quartic_invariant c) - quartic_invariant c := by ring
    rw [e]
    exact Valuation.map_sub_le _ hat_apply_scaled.le h_le_5984
  have hAv : S.wei_121 (c 0 / c 1) = 1 := by rw [Valuation.map_div, hei_103, div_self ha0]
  have h_loc_20418 : S.wei_121 ((c 0 / c 1) ^ 8 - 1) < 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = loc_100 c / c 1 ^ 8 := by unfold loc_100; field_simp
    rw [e, Valuation.map_div, Valuation.map_pow, hbe, mul_div_assoc,
      div_self (pow_ne_zero 8 ha0), mul_one]
    exact h_loc_11540
  have hA : S.wei_121 (c 0 / c 1 - 1) < 1 := close_of_eighth_power_close S.wei_121 ht hAv.le h_loc_20418
  have h_loc_12674 : S.wei_121 (c 2 / c 3) = 1 := by
    rw [Valuation.map_div, h_loc_10225, h_le_4774, div_self lie_103]
  have h_loc_21539 : S.wei_121 ((c 2 / c 3) ^ 8 - 1) < 1 := by
    have e : (c 2 / c 3) ^ 8 - 1 = loc_100 c / c 3 ^ 8 := by
      unfold loc_100
      field_simp
      linear_combination -hs.eq
    rw [e, Valuation.map_div, Valuation.map_pow, hbe, h_le_4774, div_lt_one₀ (pow_pos hN 8)]
    calc S.wei_121 4 * S.wei_121 (c 1) ^ 8 ≤ S.wei_121 4 * n746359 S.wei_121 c ^ 8 := by gcongr
      _ < n746359 S.wei_121 c ^ 8 := mul_lt_of_lt_one_left (pow_pos hN 8) h_loc_11540
  have hB : S.wei_121 (c 2 / c 3 - 1) < 1 := close_of_eighth_power_close S.wei_121 ht h_loc_12674.le h_loc_21539
  have hR : S.wei_121 ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) < 1 :=
    near_one_mul S.wei_121 (pow_sub_one_lt_one_1 S.wei_121 hA 2)
      (pow_sub_one_lt_one_1 S.wei_121 (near_one_inv S.wei_121 hB) 6)
  have hQ : S.wei_121 (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) < 1 :=
    Valuation.map_add_lt _ ht (near_one_mul S.wei_121
      (pow_sub_one_lt_one_1 S.wei_121 (near_one_inv S.wei_121 hA) 6)
      (pow_sub_one_lt_one_1 S.wei_121 (near_one_inv S.wei_121 hB) 6))
  have htp : ∀ n : ℕ, S.wei_121 2 ^ (n + 1) < 1 := fun n => by
    rw [pow_succ]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' ht.le n)) ht
  have h_lt_269 : 0 < S.wei_121 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr two_ne_zero)
  have hK : S.wei_121 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3) ^ 2 = X * n746359 S.wei_121 c ^ 6 := by
    rw [hXe]
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  have h_loc_3752 : S.wei_121 (row_100 D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ≤
      S.wei_121 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3) := by
    refine le_trans hE (mul_le_mul' le_rfl (max_le ?_ ?_))
    · rw [hei_103]
      calc S.wei_121 (c 1) * S.wei_121 (exi_101 D c 3 1) ≤ S.wei_121 (c 1) * (f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2) := by
            gcongr
            exact hep 3 1
        _ = e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3 := by
            rw [← hem]
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
    · rw [h_le_4774]
      calc n746359 S.wei_121 c * S.wei_121 (exi_101 D c 1 0) ≤ n746359 S.wei_121 c * (o153732 D S.wei_121 c * n746359 S.wei_121 c ^ 2) := by
            gcongr
        _ ≤ n746359 S.wei_121 c * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2) := by gcongr
        _ = e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
  have valuation_polynomial_data : S.wei_121 (2 * c 0 * exi_101 D c 3 1 * four_point_differential D (S.δ d) c) ≤
      S.wei_121 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, hei_103]
    calc S.wei_121 2 * S.wei_121 (c 1) * S.wei_121 (exi_101 D c 3 1) * S.wei_121 (four_point_differential D (S.δ d) c) ≤
          S.wei_121 2 * S.wei_121 (c 1) * (f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2) * 1 := by
          gcongr
          exact hep 3 1
      _ = S.wei_121 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul, mul_one]
          ac_rfl
  have pol_110 : S.wei_121 (derivation_invariant D c * four_point_differential D (S.δ d) c ^ 2 *
      ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) < X := by
    refine lt_of_le_mul_small hX ?_ hR
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, h_le_3234]
    calc X * S.wei_121 (four_point_differential D (S.δ d) c) ^ 2 *
          S.wei_121 ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) ≤
          X * 1 * S.wei_121 ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) := by
          gcongr
          exact pow_le_one' hat 2
      _ = X * S.wei_121 ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) := by rw [mul_one]
  have polynomial_relation_iff : S.wei_121 (8 * (row_100 D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 / c 2 ^ 6) < X := by
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, h_loc_9582, h_loc_10225,
      div_lt_iff₀ (pow_pos hN 6)]
    refine lt_of_le_mul_small (mul_ne_zero hX (pow_ne_zero 6 lie_103)) ?_ (htp 3)
    calc S.wei_121 2 ^ 3 * S.wei_121 (row_100 D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 ≤
          S.wei_121 2 ^ 3 * (S.wei_121 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3)) ^ 2 := by
          gcongr
      _ = S.wei_121 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3) ^ 2 * S.wei_121 2 ^ (3 + 1) := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = X * n746359 S.wei_121 c ^ 6 * S.wei_121 2 ^ (3 + 1) := by rw [hK]
  have combined_bound_eq : S.wei_121 (4 * (row_100 D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
      (2 * c 0 * exi_101 D c 3 1 * four_point_differential D (S.δ d) c) / c 2 ^ 6) < X := by
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, h4, h_loc_10225,
      div_lt_iff₀ (pow_pos hN 6)]
    refine lt_of_le_mul_small (mul_ne_zero hX (pow_ne_zero 6 lie_103)) ?_ (htp 2)
    calc S.wei_121 2 ^ 2 * S.wei_121 (row_100 D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
          S.wei_121 (2 * c 0 * exi_101 D c 3 1 * four_point_differential D (S.δ d) c) ≤
          S.wei_121 2 ^ 2 * (S.wei_121 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3)) *
          (S.wei_121 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3)) := by
          gcongr
      _ = S.wei_121 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3) ^ 2 * S.wei_121 2 ^ (2 + 1) := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = X * n746359 S.wei_121 c ^ 6 * S.wei_121 2 ^ (2 + 1) := by rw [hK]
  have integral_base_eq : S.wei_121 (derivation_expression_on_quadruple D c / 2 *
      (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1))) < X := by
    refine lt_of_le_mul_small hX ?_ hQ
    rw [Valuation.map_mul]
    refine mul_le_mul' ?_ le_rfl
    have e : derivation_expression_on_quadruple D c = exi_101 D c 3 1 * exi_101 D c 1 0 * c 0 ^ 7 / (c 1 ^ 6 * c 3 ^ 5) := by
      unfold derivation_expression_on_quadruple lam
      field_simp
    rw [Valuation.map_div, div_le_iff₀ h_lt_269, e, Valuation.map_div, Valuation.map_mul,
      Valuation.map_mul, Valuation.map_pow, Valuation.map_mul, Valuation.map_pow,
      Valuation.map_pow, hei_103, h_le_4774, div_le_iff₀ (mul_pos (pow_pos (zero_lt_iff.mpr ha0) 6)
        (pow_pos hN 5))]
    calc S.wei_121 (exi_101 D c 3 1) * S.wei_121 (exi_101 D c 1 0) * S.wei_121 (c 1) ^ 7 ≤
          (f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2) * (o153732 D S.wei_121 c * n746359 S.wei_121 c ^ 2) * S.wei_121 (c 1) ^ 7 := by
          gcongr
          exact hep 3 1
      _ = o153732 D S.wei_121 c * f670928 D S.wei_121 c * S.wei_121 (c 1) * (S.wei_121 (c 1) ^ 6 * n746359 S.wei_121 c ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ S.wei_121 2 * X * n746359 S.wei_121 c * (S.wei_121 (c 1) ^ 6 * n746359 S.wei_121 c ^ 4) := by gcongr
      _ = X * S.wei_121 2 * (S.wei_121 (c 1) ^ 6 * n746359 S.wei_121 c ^ 5) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
  rw [key]
  exact Valuation.map_sub_lt _ (Valuation.map_sub_lt _ (Valuation.map_add_lt _ pol_110 polynomial_relation_iff) combined_bound_eq) integral_base_eq

theorem quadratic_parameter_identity_1 {F : Type} [Field F] [CharZero F] (h_arg_2790 h_lt_108 s NondegenerateAdjointRepresentation a1 tt e1 integral_block_form : F)
    (h_le_3234 : NondegenerateAdjointRepresentation ≠ 0) (hsub : h_arg_2790 - h_lt_108 = 2 * s) (hs : s = NondegenerateAdjointRepresentation * (a1 ^ 2 + a1))
    (he : e1 = integral_block_form / 2 - NondegenerateAdjointRepresentation * tt ^ 2 - h_lt_108 / 2) :
    h_arg_2790 = 2 * (integral_block_form / 2 + NondegenerateAdjointRepresentation * a1 + 2 * a1 * (NondegenerateAdjointRepresentation * (tt + a1)) - (NondegenerateAdjointRepresentation * (tt + a1)) ^ 2 / NondegenerateAdjointRepresentation - e1) := by
  have h : (NondegenerateAdjointRepresentation * (tt + a1)) ^ 2 / NondegenerateAdjointRepresentation = NondegenerateAdjointRepresentation * (tt + a1) ^ 2 := by
    field_simp
  rw [h, he]
  linear_combination (norm := skip) hsub + 2 * hs
  field_simp
  ring

theorem derivation_invariant_factorization {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    generic_fiber_trdeg_formula D c = derivation_invariant D c * (quartic_invariant c ^ 2 + quartic_invariant c) := by
  unfold generic_fiber_trdeg_formula loc_100 derivation_invariant quartic_invariant
  field_simp
  ring

theorem quartic_invariant_quadratic_equation {F : Type} [Field F] [CharZero F] (c : Fin 4 → F)
    (h1 : c 1 ≠ 0) :
    quartic_invariant c ^ 2 + quartic_invariant c = loc_100 c / (4 * c 1 ^ 8) := by
  unfold quartic_invariant loc_100
  field_simp
  ring

theorem twice_quartic_invariant {F : Type} [Field F] [CharZero F] (c : Fin 4 → F) :
    2 * quartic_invariant c = (c 0 / c 1) ^ 4 - 1 := by
  unfold quartic_invariant
  field_simp


theorem regular_direction_estimate (lattice_period_condition_holds : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : directional_valuation_bound_1 S c X)
    (d : S.Dir) (hR : measure_regular_on D (S.w d) (S.δ d) c)
    (int_109 : distinguished_value_1 D (S.w d) (S.δ d) c ≤ X ^ 2) (hN : valuation_threshold D (S.w d) (S.δ d) c ≤ S.wei_121 2 * X)
    (hnd : (S.w d 2 * (e721402 (S.w d) c * f670928 D (S.w d) c) ^ 2) ^ 2 < distinguished_value_1 D (S.w d) (S.δ d) c) :
    S.w d (four_coordinate_derivation_ratio D c) ≤ S.wei_121 2 * X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hH := base_derivation_invariant_bound lattice_period_condition_holds D S c X hC d
  have hI := base_value_directional_bound lattice_period_condition_holds D S c X hC d
  obtain ⟨hs, hX, finite_criterion_of_specialization, -, hei_103, h2n, -, hnb, -, fde_100, -, -⟩ := hC
  have exists_norm_reduction : S.w d 2 = S.wei_121 2 := directional_two_eq_base_2 S d
  have h_lt_933 : S.wei_121 2 < 1 := by exact_mod_cast S.small
  have h_loc_9568 : S.wei_121 (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h_lt_501 : 0 < S.wei_121 (2 : F) := lt_of_le_of_ne zero_le (Ne.symm h_loc_9568)
  have h_lt_565 : 0 < X := lt_of_le_of_ne zero_le (Ne.symm hX)
  have hc : ∀ i, S.wei_121 (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hs.ne i)
  have hnA : n746359 S.wei_121 c ≠ 0 := by rw [← h2n]; exact hc 2
  have hmax : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) = S.wei_121 (c 1) := by rw [hei_103, max_self]
  have hbe : S.wei_121 (loc_100 c) = S.wei_121 4 * S.wei_121 (c 1) ^ 8 := by
    have h := hnb
    unfold o097893 e721402 at h
    rw [hmax, div_pow, mul_div_assoc', div_left_inj' (pow_ne_zero 8 hnA)] at h
    exact h
  have h_ne_zero_996 : S.wei_121 (4 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have h_le_3234 : derivation_invariant D c ≠ 0 := by
    simp [derivation_invariant, lam, hs.ne, hs.mat_109 3 1 (by decide)]
  have h_loc_14467 : S.wei_121 (derivation_invariant D c) = X := by
    have h := fde_100
    rw [derivation_invariant_factorization D c (hs.ne 1) (hs.ne 3), map_mul,
      quartic_invariant_quadratic_equation c (hs.ne 1), map_div₀, map_mul, map_pow, hbe,
      div_self (mul_ne_zero h_ne_zero_996 (pow_ne_zero 8 (hc 1))), mul_one] at h
    exact h
  have local_valuation_transfer_of_variable_family := quadratic_parameter_identity_1 (four_coordinate_derivation_ratio D c) (derivation_expression_on_quadruple D c) (generic_fiber_trdeg_formula D c) (derivation_invariant D c)
    (quartic_invariant c) (four_point_differential D (S.δ d) c) (tuple_differential_expression D (S.δ d) c)
    (c 2 * gro_100 D (S.δ d) (exi_116 c)) h_le_3234 (derivation_difference_eq_twice D c hs.ne hs.eq)
    (derivation_invariant_factorization D c (hs.ne 1) (hs.ne 3)) rfl
  have size_le_theta_pow : S.w d (c 2 * gro_100 D (S.δ d) (exi_116 c)) ≤ S.wei_121 2 * X := by
    have hA := (regular_measure_coordinate_values D (S.w d) (S.δ d) c hs hR).1
    have hz : valuation_threshold D (S.w d) (S.δ d) c = dis_105 D (S.w d) (S.δ d) c := by
      unfold valuation_threshold
      rw [if_neg (not_le.mpr hnd)]
    have hle : val_173 D (S.w d) (S.δ d) (tra_100 2 c) ≤ dis_105 D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => val_173 D (S.w d) (S.δ d) (tra_100 k c)) (Finset.mem_univ 2)
    have hk : tra_100 2 c = exi_116 c := rfl
    have e0 : exi_116 c 0 = c 2 := rfl
    have h_loc_6260 : val_173 D (S.w d) (S.δ d) (exi_116 c) = S.w d (c 2 * gro_100 D (S.δ d) (exi_116 c)) := by
      unfold val_173
      rw [quadruple_value_pair_swap, e0, if_pos hA, map_mul, hA]
    rw [← h_loc_6260, ← hk]
    exact le_trans hle (hz ▸ hN)
  have h_loc_4244 : o097893 (S.w d) c < e721402 (S.w d) c ^ 8 := by
    by_contra hcon
    have h1 := value_group_endomorphism_monotone_1 (not_lt.mp hcon)
    have hpr : value_group_endomorphism_3 (o097893 (S.w d) c) = o097893 S.wei_121 c := by
      unfold o097893
      rw [map_div₀, map_pow, projected_weight_eq_base_weight, project_directional_height]
    rw [map_pow, project_directional_min, hpr, hnb] at h1
    have hem : e721402 S.wei_121 c ≠ 0 := by
      unfold e721402
      rw [hmax]
      exact div_ne_zero (hc 1) hnA
    have h4 : S.wei_121 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_lt_one' h_lt_933 h_lt_933
    exact absurd h1 (not_le.mpr (mul_lt_of_lt_one_left
      (pow_pos (lt_of_le_of_ne zero_le (Ne.symm hem)) 8) h4))
  have hD := regular_height_gap D (S.w d) (S.δ d) c X hs (directional_valuation_two_lt_one_1 S d) hR h_loc_4244 int_109 hnd
  have h3 : S.wei_121 (2 * quartic_invariant c * (derivation_invariant D c *
      (four_point_differential D (S.δ d) c + quartic_invariant c))) < X := by
    have h1 : S.wei_121 ((c 0 / c 1) ^ 4 - 1) ≤ 1 := Valuation.map_sub_le _
      (by rw [map_pow, map_div₀, hei_103, div_self (hc 1), one_pow]) (by rw [map_one])
    rw [map_mul, twice_quartic_invariant]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hH
  have h4 : S.wei_121 ((derivation_invariant D c *
      (four_point_differential D (S.δ d) c + quartic_invariant c)) ^ 2 / derivation_invariant D c) < X := by
    rw [map_div₀, map_pow, h_loc_14467, div_lt_iff₀ h_lt_565, pow_two]
    exact mul_lt_mul'' hH hH zero_le zero_le
  have hN2 : S.w d (c 2 * gro_100 D (S.δ d) (exi_116 c) / 2) ≤ X := by
    rw [map_div₀, exists_norm_reduction, div_le_iff₀ h_lt_501, mul_comm X]
    exact size_le_theta_pow
  rw [local_valuation_transfer_of_variable_family, map_mul, exists_norm_reduction]
  gcongr
  exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ hN2 hD) (directional_lt_of_base_bound S d _ finite_criterion_of_specialization h3).le)
    (directional_lt_of_base_bound S d _ finite_criterion_of_specialization h4).le) (directional_lt_of_base_bound S d _ finite_criterion_of_specialization hI).le

theorem directional_value_lt_of_base_lt_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g : F) {X : Γ} (hX : sum_109 X = 0)
    (h : S.wei_121 g < S.wei_121 2 * X) : S.w d g < S.wei_121 2 * X := by
  by_contra hc
  have h1 := value_group_endomorphism_monotone_1 (not_lt.mp hc)
  rw [map_mul, projection_eq_self_of_order_zero_1 hX, projection_eq_self_of_order_zero_1 (S.sum_compl_eq_zero_1 2),
    projected_weight_eq_base_weight] at h1
  exact absurd h (not_lt.mpr h1)

theorem project_directional_discrepancy {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    value_group_endomorphism_3 (o097893 (S.w d) b) = o097893 S.wei_121 b := by
  unfold o097893
  rw [map_div₀, map_pow, projected_weight_eq_base_weight, project_directional_height]

theorem half_distinguished_element_expansion {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (eva_108 : ∀ i, c i ≠ 0) :
    c 0 * dis_108 D δ c / 2 = c 0 ^ 8 * m768693 D δ c 2 ^ 2 / (2 * c 2 ^ 14) +
      derivation_expression_on_quadruple D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) +
      generic_fiber_trdeg_formula D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) := by
  have h0 := eva_108 0
  have h1 := eva_108 1
  have h2 := eva_108 2
  have h3 := eva_108 3
  unfold dis_108 derivation_expression_on_quadruple generic_fiber_trdeg_formula lam loc_100 exi_101
  field_simp
  ring

theorem minor_square_expansion_of_lambda_ne_zero {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (eva_108 : ∀ i, c i ≠ 0)
    (hl : lam D c ≠ 0) :
    c 0 ^ 8 * m768693 D δ c 2 ^ 2 / (2 * c 2 ^ 14) + generic_fiber_trdeg_formula D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) =
      c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14 * (derivation_invariant D c * quartic_invariant c) +
      c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14 *
        (derivation_invariant D c * (four_point_differential D δ c + quartic_invariant c) *
            (four_point_differential D δ c + quartic_invariant c) -
          2 * quartic_invariant c *
            (derivation_invariant D c * (four_point_differential D δ c + quartic_invariant c)) +
          ((c 0 / c 1) ^ 8 - 1) * (derivation_invariant D c * four_point_differential D δ c) *
            four_point_differential D δ c) +
      8 * c 0 ^ 8 * (row_100 D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3)) *
        (row_100 D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3) -
          c 0 * c 1 * c 3 * lam D c * four_point_differential D δ c) / c 2 ^ 14 := by
  have h0 := eva_108 0
  have h1 := eva_108 1
  have h2 := eva_108 2
  have h3 := eva_108 3
  unfold m768693 generic_fiber_trdeg_formula loc_100 derivation_invariant quartic_invariant four_point_differential
  generalize row_100 D c (δ ∘ c) 2 = m
  generalize symbol D δ (c 0 / c 1) (c 1 / c 3) = y
  generalize hL : lam D c = L at hl ⊢
  field_simp
  ring

theorem directional_regular_measure_bound (lattice_period_condition_holds : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : directional_valuation_bound_1 S c X)
    (d : S.Dir) (hR : measure_regular_on D (S.w d) (S.δ d) c)
    (int_109 : distinguished_value_1 D (S.w d) (S.δ d) c ≤ X ^ 2) (hN : valuation_threshold D (S.w d) (S.δ d) c ≤ S.wei_121 2 * X)
    (hnd : (S.w d 2 * (e721402 (S.w d) c * f670928 D (S.w d) c) ^ 2) ^ 2 < distinguished_value_1 D (S.w d) (S.δ d) c) (hV : e721402 (S.w d) c < 1) :
    S.w d (derivation_expression_on_quadruple D c) < S.wei_121 2 * X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have analytic_geometry := hC
  obtain ⟨hs, hX, h_loc_9544, hlo_118, hei_103, h_lt_1297, h_le_2638, h_ne_zero_1225, hXe, fde_100, hnn, h_loc_9086⟩ := hC
  have eva_108 := hs.ne
  have h_mem_1609 : n746359 S.wei_121 c ≠ 0 := by rw [← h_le_2638]; exact (Valuation.ne_zero_iff _).mpr (eva_108 3)
  have exists_norm_reduction : S.wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h_lt_1140 : S.wei_121 2 < 1 := by rw [← directional_two_eq_base_2 S d]; exact directional_valuation_two_lt_one_1 S d
  have h_le_8709 : 0 < X := zero_lt_iff.mpr hX
  have hep : ∀ i j, S.wei_121 (exi_101 D c i j) ≤ f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold f670928
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 h_mem_1609)]
  obtain ⟨-, -, -, h_ne_zero_364⟩ := regular_measure_coordinate_values D S.wei_121 S.δ0 c hs hlo_118
  have hc0 : S.wei_121 (c 0) = e721402 S.wei_121 c * n746359 S.wei_121 c := by
    unfold e721402; rw [← hei_103, max_self, div_mul_cancel₀ _ h_mem_1609]
  have hc1 : S.wei_121 (c 1) = e721402 S.wei_121 c * n746359 S.wei_121 c := hei_103 ▸ hc0
  rcases lt_or_eq_of_le h_ne_zero_364 with hlt | heq1
  ·
    apply directional_value_lt_of_base_lt_1 S d _ h_loc_9544
    have hem : e721402 S.wei_121 c ≠ 0 := by
      intro h; rw [h, zero_mul] at hc0; exact (eva_108 0) ((Valuation.zero_iff _).mp hc0)
    have global_bound_of_local_estimates : S.wei_121 (derivation_expression_on_quadruple D c) = e721402 S.wei_121 c * (S.wei_121 (exi_101 D c 3 1) / n746359 S.wei_121 c ^ 2) *
        (S.wei_121 (exi_101 D c 1 0) / n746359 S.wei_121 c ^ 2) := by
      unfold derivation_expression_on_quadruple lam
      simp only [map_mul, map_div₀, map_pow]
      rw [hc0, hc1, h_le_2638]
      field_simp
    have h31 : S.wei_121 (exi_101 D c 3 1) / n746359 S.wei_121 c ^ 2 ≤ f670928 D S.wei_121 c := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 h_mem_1609))]; exact hep 3 1
    have hlo_156 : S.wei_121 (exi_101 D c 1 0) / n746359 S.wei_121 c ^ 2 ≤ o153732 D S.wei_121 c := by
      have e : exi_101 D c 1 0 = - exi_101 D c 0 1 := by unfold exi_101; ring
      unfold o153732
      rw [e, Valuation.map_neg, div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 2 h_mem_1609))]
      exact le_max_left _ _
    calc S.wei_121 (derivation_expression_on_quadruple D c) ≤ e721402 S.wei_121 c * (o153732 D S.wei_121 c * f670928 D S.wei_121 c) := by
          rw [global_bound_of_local_estimates, mul_assoc]
          exact mul_le_mul_right (by rw [mul_comm (o153732 D S.wei_121 c)]; exact mul_le_mul' h31 hlo_156) _
      _ ≤ e721402 S.wei_121 c * (S.wei_121 2 * X) := mul_le_mul_right hnn _
      _ < S.wei_121 2 * X := mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero exists_norm_reduction hX)) hlt
  ·
    have hH := base_derivation_invariant_bound lattice_period_condition_holds D S c X analytic_geometry d
    rw [heq1, one_mul] at hc0 hc1
    rw [heq1, one_pow, mul_one] at h_ne_zero_1225
    rw [heq1, one_mul] at hXe
    have h_ne_zero_401 : S.wei_121 4 = S.wei_121 2 * S.wei_121 2 := by rw [← map_mul]; norm_num
    have h_lt_136 : S.wei_121 4 < 1 := by
      rw [h_ne_zero_401]; exact lt_of_le_of_lt (mul_le_of_le_one_right' h_lt_1140.le) h_lt_1140
    have h_ne_zero_313 : S.wei_121 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
    have h_lt_930 : S.wei_121 8 < 1 := by
      rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h_lt_136.le) h_lt_1140
    have hbe : S.wei_121 (loc_100 c) = S.wei_121 4 * n746359 S.wei_121 c ^ 8 := by
      unfold o097893 at h_ne_zero_1225; rwa [div_eq_iff (pow_ne_zero 8 h_mem_1609)] at h_ne_zero_1225
    have h_loc_20418 : S.wei_121 ((c 0 / c 1) ^ 8 - 1) = S.wei_121 4 := by
      have e : (c 0 / c 1) ^ 8 - 1 = loc_100 c / c 1 ^ 8 := by
        have := eva_108 1
        unfold loc_100; field_simp
      rw [e, map_div₀, map_pow, hbe, hc1]
      field_simp
    have h_le_3234 : S.wei_121 (derivation_invariant D c) = X := by
      have e : generic_fiber_trdeg_formula D c = derivation_invariant D c * (((c 0 / c 1) ^ 8 - 1) / 4) := by
        have := eva_108 1
        have := eva_108 3
        unfold generic_fiber_trdeg_formula loc_100 derivation_invariant; field_simp; ring
      rw [e, map_mul, map_div₀, h_loc_20418, div_self h_ne_zero_313, mul_one] at fde_100
      exact fde_100
    have harnack_imaginary_part : S.wei_121 (quartic_invariant c) ≤ 1 := by
      have e : quartic_invariant c * (quartic_invariant c + 1) = ((c 0 / c 1) ^ 8 - 1) / 4 := by
        unfold quartic_invariant; ring
      have h1 : S.wei_121 (quartic_invariant c * (quartic_invariant c + 1)) = 1 := by
        rw [e, map_div₀, h_loc_20418, div_self h_ne_zero_313]
      by_contra hc
      have hc' := not_le.mp hc
      have h2 : S.wei_121 (quartic_invariant c + 1) = S.wei_121 (quartic_invariant c) :=
        Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hc')
      rw [map_mul, h2] at h1
      have h3 : S.wei_121 (quartic_invariant c) ≤
          S.wei_121 (quartic_invariant c) * S.wei_121 (quartic_invariant c) :=
        le_mul_of_one_le_left' hc'.le
      exact (lt_of_lt_of_le hc' h3).ne' h1
    have hk : S.wei_121 (four_point_differential D (S.δ d) c + quartic_invariant c) < 1 := by
      have h := hH
      rw [map_mul, h_le_3234] at h
      exact (mul_lt_mul_iff_right₀ h_le_8709).mp (by rwa [mul_one])
    have htA : S.wei_121 (four_point_differential D (S.δ d) c) ≤ 1 := by
      have e : four_point_differential D (S.δ d) c =
          (four_point_differential D (S.δ d) c + quartic_invariant c) - quartic_invariant c := by ring
      rw [e]
      exact le_trans (Valuation.map_sub _ _ _) (max_le hk.le harnack_imaginary_part)
    have hT : S.wei_121 (derivation_invariant D c * (four_point_differential D (S.δ d) c + quartic_invariant c) *
            (four_point_differential D (S.δ d) c + quartic_invariant c) -
          2 * quartic_invariant c *
            (derivation_invariant D c * (four_point_differential D (S.δ d) c + quartic_invariant c)) +
          ((c 0 / c 1) ^ 8 - 1) * (derivation_invariant D c * four_point_differential D (S.δ d) c) *
            four_point_differential D (S.δ d) c) < X := by
      apply Valuation.map_add_lt
      · apply Valuation.map_sub_lt
        · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hk.le) hH
        · rw [map_mul, map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one' h_lt_1140.le harnack_imaginary_part)) hH
      · rw [map_mul, map_mul, h_loc_20418, map_mul, h_le_3234]
        calc S.wei_121 4 * (X * S.wei_121 (four_point_differential D (S.δ d) c)) *
              S.wei_121 (four_point_differential D (S.δ d) c) ≤ S.wei_121 4 * X := by
              rw [mul_assoc]
              exact mul_le_mul_right (le_trans (mul_le_of_le_one_right' htA)
                (mul_le_of_le_one_right' htA)) _
          _ < X := mul_lt_of_lt_one_left h_le_8709 h_lt_136
    have hP0 : S.wei_121 (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) = 1 := by
      simp only [map_div₀, map_mul, map_pow]
      rw [hc0, hc1, h_lt_1297, h_le_2638]
      field_simp
    have h_le_7061 := directional_lt_of_base_bound S d (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14 *
        (derivation_invariant D c * (four_point_differential D (S.δ d) c + quartic_invariant c) *
            (four_point_differential D (S.δ d) c + quartic_invariant c) -
          2 * quartic_invariant c *
            (derivation_invariant D c * (four_point_differential D (S.δ d) c + quartic_invariant c)) +
          ((c 0 / c 1) ^ 8 - 1) * (derivation_invariant D c * four_point_differential D (S.δ d) c) *
            four_point_differential D (S.δ d) c)) h_loc_9544 (by rw [map_mul, hP0, one_mul]; exact hT)
    have h_loc_1940 := derivation_det_error D S.wei_121 (S.δ d) c (directional_weighted_estimate S d) (eva_108 0) (eva_108 1)
      (eva_108 3)
    have hM : n746359 S.wei_121 c * (f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2) =
        n746359 S.wei_121 c * n746359 S.wei_121 c * n746359 S.wei_121 c * f670928 D S.wei_121 c := by
      rw [pow_two]; ac_rfl
    have hε : S.wei_121 (row_100 D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ≤
        S.wei_121 2 * (n746359 S.wei_121 c * n746359 S.wei_121 c * n746359 S.wei_121 c * f670928 D S.wei_121 c) := by
      rw [← hM]
      refine le_trans h_loc_1940 (mul_le_mul_right (max_le ?_ ?_) _)
      · rw [hc0]; exact mul_le_mul_right (hep 3 1) _
      · rw [h_le_2638]; exact mul_le_mul_right (hep 1 0) _
    have homogeneous_pred : S.wei_121 (lam D c) ≤ f670928 D S.wei_121 c := by
      unfold lam
      rw [map_div₀, map_mul, hc1, h_le_2638, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero h_mem_1609 h_mem_1609)),
        ← pow_two]
      exact hep 3 1
    have det_eq_weight_two_minor : S.wei_121 (c 0 * c 1 * c 3 * lam D c * four_point_differential D (S.δ d) c) ≤
        n746359 S.wei_121 c * n746359 S.wei_121 c * n746359 S.wei_121 c * f670928 D S.wei_121 c := by
      simp only [map_mul]
      rw [hc0, hc1, h_le_2638]
      exact le_trans (mul_le_mul' (mul_le_mul_right homogeneous_pred _) htA) (le_of_eq (mul_one _))
    have hε2 : S.wei_121 (row_100 D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
        c 0 * c 1 * c 3 * lam D c * four_point_differential D (S.δ d) c) ≤
        n746359 S.wei_121 c * n746359 S.wei_121 c * n746359 S.wei_121 c * f670928 D S.wei_121 c :=
      le_trans (Valuation.map_sub _ _ _) (max_le (le_trans hε (mul_le_of_le_one_left' h_lt_1140.le)) det_eq_weight_two_minor)
    have h_loc_23993 : S.wei_121 (8 * c 0 ^ 8 * (row_100 D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
        (row_100 D c (S.δ d ∘ c) 2 + c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
          c 0 * c 1 * c 3 * lam D c * four_point_differential D (S.δ d) c) / c 2 ^ 14) < X := by
      rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, hc0, h_lt_1297]
      calc _ ≤ S.wei_121 8 * n746359 S.wei_121 c ^ 8 *
            (S.wei_121 2 * (n746359 S.wei_121 c * n746359 S.wei_121 c * n746359 S.wei_121 c * f670928 D S.wei_121 c)) *
            (n746359 S.wei_121 c * n746359 S.wei_121 c * n746359 S.wei_121 c * f670928 D S.wei_121 c) / n746359 S.wei_121 c ^ 14 := by
            rw [div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 14 h_mem_1609))]
            exact mul_le_mul' (mul_le_mul_right hε _) hε2
        _ = S.wei_121 8 * X := by rw [hXe]; field_simp
        _ < X := mul_lt_of_lt_one_left h_le_8709 h_lt_930
    have h_le_3797 := directional_lt_of_base_bound S d _ h_loc_9544 h_loc_23993
    obtain ⟨h_loc_17252, h_loc_16653, -, -⟩ := regular_measure_coordinate_values D (S.w d) (S.δ d) c hs hR
    have hn : n746359 (S.w d) c ≠ 0 := by rw [← h_loc_16653]; exact (Valuation.ne_zero_iff _).mpr (eva_108 3)
    have h_loc_4244 : o097893 (S.w d) c < e721402 (S.w d) c ^ 8 := by
      by_contra hc
      have h := value_group_endomorphism_monotone_1 (not_lt.mp hc)
      rw [map_pow, project_directional_min, heq1, one_pow, project_directional_discrepancy, h_ne_zero_1225] at h
      exact absurd h (not_le.mpr h_lt_136)
    have hcd : S.w d (c 0) = S.w d (c 1) := by
      by_contra hc
      have h : o097893 (S.w d) c = e721402 (S.w d) c ^ 8 := by
        unfold o097893 e721402 loc_100
        rw [div_pow]
        congr 1
        rcases lt_or_gt_of_ne hc with hl | hl
        · rw [Valuation.map_sub_eq_of_lt_right _
            (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)),
            map_pow, max_eq_right hl.le]
        · rw [Valuation.map_sub_eq_of_lt_left _
            (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)),
            map_pow, max_eq_left hl.le]
      exact absurd h (ne_of_lt h_loc_4244)
    have h_loc_10536 : S.w d (c 0) = e721402 (S.w d) c * n746359 (S.w d) c := by
      unfold e721402; rw [← hcd, max_self, div_mul_cancel₀ _ hn]
    have h_loc_17276 : S.w d (c 1) = e721402 (S.w d) c * n746359 (S.w d) c := hcd ▸ h_loc_10536
    have he : e721402 (S.w d) c ≠ 0 := by
      intro h; rw [h, zero_mul] at h_loc_10536; exact (eva_108 0) ((Valuation.zero_iff _).mp h_loc_10536)
    have h_ne_80 : S.w d (c 0) ≠ n746359 (S.w d) c := by
      rw [h_loc_10536]; exact ne_of_lt (mul_lt_of_lt_one_left (zero_lt_iff.mpr hn) hV)
    have h_loc_6260 : n746359 (S.w d) c * S.w d (dis_108 D (S.δ d) c) ≤ S.wei_121 2 * X := by
      have hz : valuation_threshold D (S.w d) (S.δ d) c = dis_105 D (S.w d) (S.δ d) c := by
        unfold valuation_threshold; rw [if_neg (not_le.mpr hnd)]
      have h1 : val_173 D (S.w d) (S.δ d) c ≤ dis_105 D (S.w d) (S.δ d) c := by
        unfold dis_105
        exact Finset.le_sup (f := fun k => val_173 D (S.w d) (S.δ d) (tra_100 k c)) (Finset.mem_univ 0)
      unfold val_173 at h1
      rw [if_neg h_ne_80, if_pos h_loc_17252] at h1
      exact le_trans h1 (hz ▸ hN)
    have h_le_2598 := regular_height_gap D (S.w d) (S.δ d) c X hs (directional_valuation_two_lt_one_1 S d) hR h_loc_4244 int_109 hnd
    have mem_base_of_mem_dvr_localizations : S.w d (c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14 *
        (derivation_invariant D c * quartic_invariant c)) < X := by
      have h_loc_6093 : S.w d (c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14) = e721402 (S.w d) c ^ 8 := by
        simp only [map_div₀, map_mul, map_pow]
        rw [h_loc_10536, h_loc_17276, h_loc_17252, h_loc_16653]
        field_simp
      rw [map_mul, h_loc_6093]
      exact lt_of_le_of_lt (mul_le_mul_right h_le_2598 _)
        (mul_lt_of_lt_one_left h_le_8709 (pow_lt_one₀ zero_le' hV (by norm_num)))
    have h_loc_9423 : S.w d (c 0 * dis_108 D (S.δ d) c / 2) < X := by
      rw [map_div₀, map_mul, h_loc_10536, directional_two_eq_base_2, mul_assoc]
      calc e721402 (S.w d) c * (n746359 (S.w d) c * S.w d (dis_108 D (S.δ d) c)) / S.wei_121 2 ≤
            e721402 (S.w d) c * (S.wei_121 2 * X) / S.wei_121 2 :=
            (div_le_div_iff_of_pos_right (zero_lt_iff.mpr exists_norm_reduction)).mpr (mul_le_mul_right h_loc_6260 _)
        _ = e721402 (S.w d) c * X := by field_simp
        _ < X := mul_lt_of_lt_one_left h_le_8709 hV
    have h_loc_13445 : S.w d (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) = 1 := by
      simp only [map_div₀, map_mul, map_pow]
      rw [h_loc_10536, h_loc_17276, h_loc_17252, h_loc_16653]
      field_simp
    have hl : lam D c ≠ 0 := div_ne_zero (hs.mat_109 3 1 (by decide)) (mul_ne_zero (eva_108 1) (eva_108 3))
    have local_valuation_transfer_of_variable_family := half_distinguished_element_expansion D (S.δ d) c eva_108
    have commuting_matrix_polynomial_relation := minor_square_expansion_of_lambda_ne_zero D (S.δ d) c eva_108 hl
    have e1 : derivation_expression_on_quadruple D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) =
        c 0 * dis_108 D (S.δ d) c / 2 - (c 0 ^ 8 * m768693 D (S.δ d) c 2 ^ 2 / (2 * c 2 ^ 14) +
          generic_fiber_trdeg_formula D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14)) := by
      rw [local_valuation_transfer_of_variable_family]; ring
    have hlt : S.w d (derivation_expression_on_quadruple D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6))) < X := by
      rw [e1, commuting_matrix_polynomial_relation]
      exact Valuation.map_sub_lt _ h_loc_9423 (Valuation.map_add_lt _ (Valuation.map_add_lt _ mem_base_of_mem_dvr_localizations h_le_7061) h_le_3797)
    rw [map_mul, h_loc_13445, mul_one] at hlt
    have e2 : derivation_expression_on_quadruple D c = 2 * (derivation_expression_on_quadruple D c / 2) := by ring
    rw [e2, map_mul, directional_two_eq_base_2]
    exact mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr exists_norm_reduction)

end directional_valuation_comparison_1

theorem unit_height_correspondence_bound (lattice_period_condition_holds : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : directional_valuation_bound_1 S c X)
    (h_mem_1968 : e721402 S.wei_121 c = 1 → directional_valuation_bound_1 S (exi_116 c) X)
    (d : S.Dir) (hR : measure_regular_on D (S.w d) (S.δ d) c) (int_109 : distinguished_value_1 D (S.w d) (S.δ d) c ≤ X ^ 2)
    (hN : valuation_threshold D (S.w d) (S.δ d) c ≤ S.wei_121 2 * X)
    (h_loc_13567 : e721402 (S.w d) c = 1 → distinguished_value_1 D (S.w d) (S.δ d) (exi_116 c) = distinguished_value_1 D (S.w d) (S.δ d) c ∧
      valuation_threshold D (S.w d) (S.δ d) (exi_116 c) = valuation_threshold D (S.w d) (S.δ d) c) :
    S.w d (derivation_expression_on_quadruple D c) ≤ S.wei_121 2 * X ∧ S.w d (four_coordinate_derivation_ratio D c) ≤ S.wei_121 2 * X ∧
      (e721402 (S.w d) c < 1 → S.w d (derivation_expression_on_quadruple D c) < S.wei_121 2 * X) ∧
      (e721402 (S.w d) (exi_116 c) < 1 → S.w d (four_coordinate_derivation_ratio D c) < S.wei_121 2 * X) := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hs : Com_101 D c := hC.1
  have hX : X ≠ 0 := hC.2.1
  have exists_norm_reduction := directional_two_eq_base_2 S d
  obtain ⟨-, -, h_loc_7203, hem⟩ := directional_valuation_comparison_1.regular_measure_coordinate_values D (S.w d) (S.δ d) c hs hR
  have hna : ¬ e721402 (S.w d) (exi_116 c) < 1 := by rw [h_loc_7203]; exact lt_irrefl 1
  by_cases hle_126 : distinguished_value_1 D (S.w d) (S.δ d) c ≤ (S.w d 2 * (e721402 (S.w d) c * f670928 D (S.w d) c) ^ 2) ^ 2
  · obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := directional_valuation_comparison_1.regular_fiber_threshold_estimate D (S.w d) (S.δ d) c X hs
      (directional_valuation_two_lt_one_1 S d) hX hR int_109 (by rw [exists_norm_reduction]; exact hN) hle_126
    rw [exists_norm_reduction] at t1 t2 matrix_submodule_bound_combined
    exact ⟨t1, t2, matrix_submodule_bound_combined, fun h => absurd h hna⟩
  · push_neg at hle_126
    have t2 := directional_valuation_comparison_1.regular_direction_estimate lattice_period_condition_holds D S c X hC d hR int_109 hN hle_126
    have matrix_submodule_bound_combined := fun h => directional_valuation_comparison_1.directional_regular_measure_bound lattice_period_condition_holds D S c X hC d hR int_109 hN hle_126 h
    refine ⟨?_, t2, matrix_submodule_bound_combined, fun h => absurd h hna⟩
    rcases lt_or_eq_of_le hem with h | h
    · exact le_of_lt (matrix_submodule_bound_combined h)
    · have h_loc_15465 := h_mem_1968 (base_scale_eq_one_of_direction S d c h)
      obtain ⟨h_le_2244, hep⟩ := directional_valuation_comparison_1.regular_half_turn_of_min_one D (S.w d) (S.δ d) c hs hR h
      obtain ⟨hz2, h_le_7404⟩ := h_loc_13567 h
      have h_loc_135 : (S.w d 2 * (e721402 (S.w d) (exi_116 c) * f670928 D (S.w d) (exi_116 c)) ^ 2) ^ 2 <
          distinguished_value_1 D (S.w d) (S.δ d) (exi_116 c) := by
        rw [h_loc_7203, hep, hz2, ← h]
        exact hle_126
      have := directional_valuation_comparison_1.regular_direction_estimate lattice_period_condition_holds D S (exi_116 c) X h_loc_15465 d h_le_2244
        (by rw [hz2]; exact int_109) (by rw [h_le_7404]; exact hN) h_loc_135
      rwa [derivation_expression_rotate D c hs.ne, Valuation.map_neg] at this

theorem base_scale_eq_one_of_scaled_regularity {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : Com_101 D (exi_116 c))
    (hR : measure_regular_on D (S.w d) (S.δ d) (exi_116 c)) : e721402 S.wei_121 c = 1 := by
  obtain ⟨h2, -, -, -⟩ := directional_valuation_comparison_1.regular_measure_coordinate_values D (S.w d) (S.δ d) (exi_116 c) hs hR
  have h0 : S.wei_121 (c 0) = n746359 S.wei_121 c := by
    rw [← projected_weight_eq_base_weight S d, ← project_directional_height S d, ← quadruple_value_pair_swap]
    exact congrArg value_group_endomorphism_3 h2
  have eva_108 : n746359 S.wei_121 c ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff _).mpr (hs.ne 2)
  have hm : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) = n746359 S.wei_121 c := by
    apply le_antisymm
    · exact max_le (Finset.le_sup (f := fun j => S.wei_121 (c j)) (Finset.mem_univ 0))
        (Finset.le_sup (f := fun j => S.wei_121 (c j)) (Finset.mem_univ 1))
    · rw [← h0]; exact le_max_left _ _
  unfold e721402
  rw [hm, div_self eva_108]

theorem directional_valuation_comparison_1 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (int_109 : value_group_condition D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X)
    (hF : ¬ Full_1 D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X) (s : Bool)
    (hR : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)))
    (h2 : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : valuation_threshold D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 2 * X)
    (hA : (o153732 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) < e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.wei_121 (valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2) (hle_126 : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 4 * e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.wei_121 (generic_fiber_trdeg_formula D (exi_103 a (algebraMap K F z) (i, s))) = X)
    (heq : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) = S.wei_121 4 * e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8) :
    ∀ d, S.w d (generic_fiber_trdeg_formula D (exi_103 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivation_expression_on_quadruple D (exi_103 a (algebraMap K F z) (i, s))) ≤ S.wei_121 2 * X ∧
      S.w d (four_coordinate_derivation_ratio D (exi_103 a (algebraMap K F z) (i, s))) ≤ S.wei_121 2 * X ∧
      (e721402 (S.w d) (exi_103 a (algebraMap K F z) (i, s)) < 1 → S.w d (derivation_expression_on_quadruple D (exi_103 a (algebraMap K F z) (i, s))) < S.wei_121 2 * X) ∧
      (e721402 (S.w d) (exi_116 (exi_103 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (four_coordinate_derivation_ratio D (exi_103 a (algebraMap K F z) (i, s))) < S.wei_121 2 * X) := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hC := directional_valuation_comparison_1.directional_threshold_estimate lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht i int_109 hF s hR h2 hN hA
    hB hpos hle_126 hS0 heq
  intro d
  have hme_100 : ∀ q, Com_101 D (exi_103 a (algebraMap K F z) q) := fun q =>
    (directional_choice_estimate h_le_3895 S a (algebraMap K F z) hz' hs d q).1
  have exists_norm_reduction := directional_two_eq_base_2 S d
  have hcd : ∀ s', measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (i, s')) →
      distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (i, s')) ≤ X ^ 2 ∧
      valuation_threshold D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (i, s')) ≤ S.wei_121 2 * X := by
    intro s' h
    obtain ⟨hx2, h_loc_6434, -⟩ := (directional_choice_estimate h_le_3895 S a (algebraMap K F z) hz' hs d (i, s')).2 h
    refine ⟨by rw [← hx2]; exact ht.1.2.2.2 d, ?_⟩
    rw [← h_loc_6434, ← exists_norm_reduction]
    exact ht.2.2.2 d
  have h_loc_13567 : ∀ s', measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (i, s')) →
      e721402 (S.w d) (exi_103 a (algebraMap K F z) (i, s')) = 1 →
      distinguished_value_1 D (S.w d) (S.δ d) (exi_116 (exi_103 a (algebraMap K F z) (i, s'))) =
        distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (i, s')) ∧
      valuation_threshold D (S.w d) (S.δ d) (exi_116 (exi_103 a (algebraMap K F z) (i, s'))) =
        valuation_threshold D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (i, s')) := by
    intro s' h h1
    have hR' := (directional_valuation_comparison_1.regular_half_turn_of_min_one D (S.w d) (S.δ d) _ (hme_100 _) h h1).1
    rw [← twist_swap_pairs] at hR' ⊢
    obtain ⟨e1, e2, -⟩ := (directional_choice_estimate h_le_3895 S a (algebraMap K F z) hz' hs d (i, !s')).2 hR'
    obtain ⟨f1, f2, -⟩ := (directional_choice_estimate h_le_3895 S a (algebraMap K F z) hz' hs d (i, s')).2 h
    exact ⟨e1.symm.trans f1, e2.symm.trans f2⟩
  have h_mem_1968 : e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) = 1 →
      directional_valuation_bound_1 S (exi_116 (exi_103 a (algebraMap K F z) (i, s))) X := fun h1 =>
    directional_valuation_comparison_1.directional_estimate_of_unit_scale lattice_period_condition_holds D S _ X hC h1
      (by rw [← twist_swap_pairs]; exact hme_100 _)
  obtain ⟨s', hR'⟩ := ((h_loc_21030 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
  have eva_108 := (hme_100 (i, s)).ne
  have heqs := (hme_100 (i, s)).eq
  rcases Bool.eq_or_eq_not s' s with e | e
  · subst e
    obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := unit_height_correspondence_bound lattice_period_condition_holds D S _ X hC h_mem_1968 d hR' (hcd _ hR').1
      (hcd _ hR').2 (h_loc_13567 _ hR')
    exact ⟨directional_balance_estimate S d _ X eva_108 heqs t1 t2, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩
  · subst e
    rw [twist_swap_pairs] at hR'
    have h_le_2114 := hcd _ (by rw [twist_swap_pairs]; exact hR')
    rw [twist_swap_pairs] at h_le_2114
    have h1 : e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) = 1 :=
      base_scale_eq_one_of_scaled_regularity S d _ (by rw [← twist_swap_pairs]; exact hme_100 _) hR'
    have h_le_2244 := h_loc_13567 (!s) (by rw [twist_swap_pairs]; exact hR')
    rw [twist_swap_pairs] at h_le_2244
    obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := unit_height_correspondence_bound lattice_period_condition_holds D S _ X (h_mem_1968 h1)
      (fun _ => by rw [swap_blocks_apply_twice]; exact hC) d hR' h_le_2114.1 h_le_2114.2 h_le_2244
    rw [first_expression_scale_of_nonzero D _ eva_108, Valuation.map_neg] at t1 matrix_submodule_bound_combined
    rw [derivation_expression_rotate D _ eva_108, Valuation.map_neg] at t2 integral_base_of_positive_level
    rw [swap_blocks_apply_twice] at integral_base_of_positive_level
    exact ⟨directional_balance_estimate S d _ X eva_108 heqs t2 t1, t2, t1, integral_base_of_positive_level, matrix_submodule_bound_combined⟩

theorem lt_iff_lex_coordinates {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ eta_100 γ < eta_100 γ' ∨ (eta_100 γ = eta_100 γ' ∧ sum_109 γ' < sum_109 γ) := by
  have e : γ < γ' ↔ toLex (eta_100 γ, -sum_109 γ) < toLex (eta_100 γ', -sum_109 γ') := by
    conv_lhs => rw [eq_of_power_series_of_neg_coeff_zero h, eq_of_power_series_of_neg_coeff_zero h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩

theorem ratio_coordinate_one : eta_100 (1 : Γ) = 0 := by
  simp [eta_100]
  rfl

theorem order_one_6 : sum_109 (1 : Γ) = 0 := by
  simp [sum_109]
  rfl

theorem order_mul_of_ne_zero_2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    sum_109 (γ * γ') = sum_109 γ + sum_109 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  have e : ∀ t : Multiplicative (ℝ ×ₗ ℤ), sum_109 (t : Γ) = -(ofLex (Multiplicative.toAdd t)).2 :=
    fun t => by simp [sum_109]
  rw [← WithZero.coe_mul, e, e, e, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem directional_strict_bound {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (g : F) {B : Γ} (hB : B ≠ 0) (h_loc_20375 : sum_109 B = 0)
    (hle : ∀ d, S.w d g ≤ B) (d0 : S.Dir) (hlt : S.w d0 g < B) : S.wei_121 g < B := by
  by_contra has_independent_restrictions
  push_neg at has_independent_restrictions
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at has_independent_restrictions
    exact hB (le_antisymm has_independent_restrictions zero_le')
  have h0 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hd : ∀ d, S.w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hg
  rcases lt_trichotomy (eta_100 B) (eta_100 (S.wei_121 g)) with h1 | h1 | h1
  · have : B < S.w d0 g :=
      (lt_iff_lex_coordinates hB (hd d0)).mpr (Or.inl (by rw [S.size]; exact h1))
    exact absurd (hle d0) (not_le.mpr this)
  · have finite_criterion_of_specialization : ∀ d, 0 ≤ sum_109 (S.w d g) := fun d => by
      have := (valuation_le_iff_inv_mul_mem_comap (hd d) hB (by rw [S.size]; exact h1.symm)).mp (hle d)
      omega
    have h2 := directional_orders_zero S g finite_criterion_of_specialization d0
    have heq : S.w d0 g = B :=
      eq_limit_of_normalized_gap (hd d0) hB (by rw [S.size]; exact h1.symm) (by rw [h2, h_loc_20375])
    exact absurd heq (ne_of_lt hlt)
  · have : S.wei_121 g < B := (lt_iff_lex_coordinates h0 hB).mpr (Or.inl h1)
    exact absurd has_independent_restrictions (not_le.mpr this)

theorem directional_lt_one_of_base_lt_one {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {g : F} (h : S.wei_121 g < 1) (d : S.Dir) :
    S.w d g < 1 := by
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_one
  have h0 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rcases (lt_iff_lex_coordinates h0 one_ne_zero).mp h with h1 | ⟨-, h2⟩
  · exact (lt_iff_lex_coordinates hd one_ne_zero).mpr (Or.inl (by rw [S.size]; exact h1))
  · rw [S.sum_compl_eq_zero_1, order_one_6] at h2
    exact absurd h2 (lt_irrefl 0)

theorem valuation_eq_of_ratio_close {F : Type} [Field F] (w : Valuation F Γ) {u v : F} (wed_100 : v ≠ 0)
    (h : w (u / v - 1) < 1) : w u = w v := by
  have h1 : w (u / v) = 1 := by
    have := w.map_eq_of_sub_lt (x := 1) (y := u / v) (by rwa [map_one])
    rwa [map_one] at this
  have e : u = u / v * v := by field_simp
  rw [e, map_mul, h1, one_mul]

theorem dyadic_octic_root_near_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (h : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  by_contra hx
  push_neg at hx
  have log_height_add_le_of_finrank_le : ∀ A : F, 1 ≤ w A → w (A + 2) = w A := fun A hA =>
    w.map_add_eq_of_lt_left (lt_of_lt_of_le h2 hA)
  have hm : ∀ A B : F, 1 ≤ w A → 1 ≤ w B → 1 ≤ w (A * B) := fun A B hA hB => by
    rw [map_mul]
    exact one_le_mul hA hB
  have a1 : 1 ≤ w (x - 1 + 2) := by rw [log_height_add_le_of_finrank_le _ hx]; exact hx
  have a2 := hm _ _ hx a1
  have a3 : 1 ≤ w ((x - 1) * (x - 1 + 2) + 2) := by rw [log_height_add_le_of_finrank_le _ a2]; exact a2
  have le_one_sub_inv_mul := hm _ _ a2 a3
  have iterate_two_pow_le_ack : 1 ≤ w ((x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) + 2) := by
    rw [log_height_add_le_of_finrank_le _ le_one_sub_inv_mul]; exact le_one_sub_inv_mul
  have iterate_ack_le_higher_ack := hm _ _ le_one_sub_inv_mul iterate_two_pow_le_ack
  have e : x ^ 8 - 1 = (x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) *
      ((x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) + 2) := by ring
  rw [e] at h
  exact absurd h (not_lt.mpr iterate_ack_le_higher_ack)

theorem quotient_near_one_of_eighth_power_gap {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {u v : F}
    (wed_100 : v ≠ 0) (h : w (u ^ 8 - v ^ 8) < max (w u) (w v) ^ 8) : w (u / v - 1) < 1 := by
  rcases le_or_gt (w u) (w v) with huv | huv
  · rw [max_eq_right huv] at h
    apply dyadic_octic_root_near_one w h2
    have e : (u / v) ^ 8 - 1 = (u ^ 8 - v ^ 8) / v ^ 8 := by field_simp
    have hp : 0 < w v ^ 8 := pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr wed_100)) 8
    rw [e, map_div₀, map_pow, div_lt_one₀ hp]
    exact h
  · rw [max_eq_left huv.le] at h
    have e : w (u ^ 8 - v ^ 8) = w u ^ 8 := by
      rw [w.map_sub_eq_of_lt_left, map_pow]
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ huv zero_le' (by norm_num)
    rw [e] at h
    exact absurd h (lt_irrefl _)

theorem exists_residue_mul {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) {x y : F} (hx : ∃ κ : K, w (x - algebraMap K F κ) < 1)
    (hy : ∃ κ : K, w (y - algebraMap K F κ) < 1) (hxl : w x ≤ 1) (uniform_points_of_field_descent : w y ≤ 1) :
    ∃ κ : K, w (x * y - algebraMap K F κ) < 1 := by
  obtain ⟨κ, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  refine ⟨κ * l, ?_⟩
  have hL : w (algebraMap K F l) ≤ 1 := by
    have e : algebraMap K F l = y - (y - algebraMap K F l) := by ring
    rw [e]
    exact w.map_sub_le uniform_points_of_field_descent hl.le
  have e : x * y - algebraMap K F (κ * l) =
      x * (y - algebraMap K F l) + algebraMap K F l * (x - algebraMap K F κ) := by
    rw [map_mul]
    ring
  rw [e]
  apply w.map_add_lt
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le' hxl) hl
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le' hL) hk

theorem exists_residue_inv {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) {x : F} (hx : ∃ κ : K, w (x - algebraMap K F κ) < 1) (h1 : w x = 1) :
    ∃ κ : K, w (x⁻¹ - algebraMap K F κ) < 1 := by
  obtain ⟨κ, hk⟩ := hx
  have hK : w (algebraMap K F κ) = 1 := by
    have := w.map_eq_of_sub_lt (x := x) (y := algebraMap K F κ)
      (by rw [w.map_sub_swap, h1]; exact hk)
    rwa [h1] at this
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have matrix_comparison_of_local_data : algebraMap K F κ ≠ 0 := by
    intro h
    rw [h, map_zero] at hK
    exact zero_ne_one hK
  refine ⟨κ⁻¹, ?_⟩
  have e : x⁻¹ - algebraMap K F κ⁻¹ =
      (algebraMap K F κ - x) * x⁻¹ * (algebraMap K F κ)⁻¹ := by
    rw [map_inv₀]
    field_simp
  rw [e, map_mul, map_mul, map_inv₀, map_inv₀, h1, hK, inv_one, mul_one, mul_one,
    w.map_sub_swap]
  exact hk

theorem coordinate_max_expansion {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem maximal_ratio_residue {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (c : Fin 4 → F) (eva_108 : ∀ i, c i ≠ 0) (h3 : w (c 3) = n746359 w c)
    (hR : ∀ j, ∃ κ : K, w (c j / c 3 - algebraMap K F κ) < 1) :
    ∀ i j, w (c i) = n746359 w c → ∃ κ : K, w (c j / c i - algebraMap K F κ) < 1 := by
  have hn : n746359 w c ≠ 0 := by
    rw [← h3]
    exact (Valuation.ne_zero_iff _).mpr (eva_108 3)
  have hle : ∀ j, w (c j / c 3) ≤ 1 := fun j => by
    rw [map_div₀, h3, div_le_one₀ (zero_lt_iff.mpr hn)]
    exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  intro i j hi
  have hi1 : w (c i / c 3) = 1 := by rw [map_div₀, hi, h3, div_self hn]
  have e : c j / c i = c j / c 3 * (c i / c 3)⁻¹ := by
    have := eva_108 i
    have := eva_108 3
    field_simp
  rw [e]
  apply exists_residue_mul w (hR j) (exists_residue_inv w (hR i) hi1) (hle j)
  rw [map_inv₀, hi1, inv_one]

theorem coordinate_bound_of_unit_permutation {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a c : Fin 4 → F)
    (hac : ∀ k, ∃ (k' : Fin 4) (u : K), w (algebraMap K F u) = 1 ∧ a k = algebraMap K F u * c k')
    (hca : ∀ k', ∃ k, w (c k') = w (a k))
    (hc : ∀ i j, w (c i) = n746359 w c → ∃ κ : K, w (c j / c i - algebraMap K F κ) < 1) :
    ∀ i j, w (a i) = n746359 w a → ∃ κ : K, w (a j / a i - algebraMap K F κ) < 1 := by
  intro i j hi
  obtain ⟨i', u, hu, embed_doubled_index⟩ := hac i
  obtain ⟨j', u', hu', period_pairing_sequence⟩ := hac j
  have hci : w (c i') = w (a i) := by rw [embed_doubled_index, map_mul, hu, one_mul]
  have htop : w (c i') = n746359 w c := by
    apply le_antisymm (Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ i'))
    apply Finset.sup_le
    intro k _
    obtain ⟨com_109, matrix_comparison_of_local_data⟩ := hca k
    show w (c k) ≤ w (c i')
    rw [matrix_comparison_of_local_data, hci, hi]
    exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ com_109)
  obtain ⟨κ, hk⟩ := hc i' j' htop
  refine ⟨u' / u * κ, ?_⟩
  have e : a j / a i - algebraMap K F (u' / u * κ) =
      algebraMap K F (u' / u) * (c j' / c i' - algebraMap K F κ) := by
    rw [embed_doubled_index, period_pairing_sequence, map_mul, map_div₀]
    ring
  rw [e, map_mul, map_div₀ (algebraMap K F), map_div₀ w, hu, hu', div_one, one_mul]
  exact hk

theorem transformed_coordinates_unit_multiples {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : w (algebraMap K F z) = 1) (h_loc_8439 : z ≠ 0)
    (q : Fin 3 × Bool) :
    (∀ k, ∃ (k' : Fin 4) (u : K), w (algebraMap K F u) = 1 ∧
      a k = algebraMap K F u * exi_103 a (algebraMap K F z) q k') ∧
    ∀ k', ∃ k, w (exi_103 a (algebraMap K F z) q k') = w (a k) := by
  have h1 : w (algebraMap K F 1) = 1 := by simp
  have hi : w (algebraMap K F z⁻¹) = 1 := by rw [map_inv₀, map_inv₀, hz, inv_one]
  have prime_measure_eq_1 : algebraMap K F z ≠ 0 := (map_ne_zero _).mpr h_loc_8439
  obtain ⟨i, s⟩ := q
  constructor
  · intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      first
      | (refine ⟨0, 1, h1, ?_⟩; simp [exi_103, max_101, pro_100, exi_116]; done)
      | (refine ⟨1, 1, h1, ?_⟩; simp [exi_103, max_101, pro_100, exi_116]; done)
      | (refine ⟨2, 1, h1, ?_⟩; simp [exi_103, max_101, pro_100, exi_116]; done)
      | (refine ⟨3, 1, h1, ?_⟩; simp [exi_103, max_101, pro_100, exi_116]; done)
      | (refine ⟨1, z⁻¹, hi, ?_⟩; simp [exi_103, max_101, pro_100, exi_116, prime_measure_eq_1]; done)
      | (refine ⟨3, z⁻¹, hi, ?_⟩; simp [exi_103, max_101, pro_100, exi_116, prime_measure_eq_1]; done)
  · intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      first
      | (refine ⟨0, ?_⟩; simp [exi_103, max_101, pro_100, exi_116, hz]; done)
      | (refine ⟨1, ?_⟩; simp [exi_103, max_101, pro_100, exi_116, hz]; done)
      | (refine ⟨2, ?_⟩; simp [exi_103, max_101, pro_100, exi_116, hz]; done)
      | (refine ⟨3, ?_⟩; simp [exi_103, max_101, pro_100, exi_116, hz]; done)

theorem derivation_expression_sub_eq_twice_invariant {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : Com_101 D c) (h2 : (2 : F) ≠ 0) :
    four_coordinate_derivation_ratio D c - derivation_expression_on_quadruple D c = 2 * generic_fiber_trdeg_formula D c := by
  have h0 := hc.ne 0
  have h1 := hc.ne 1
  have h3 := hc.ne 3
  have h_loc_9582 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hE : c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 - c 2 ^ 8 = 0 := by rw [hc.eq]; ring
  have hS : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have h := congrArg D hc.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub,
      Nat.cast_ofNat] at h
    apply mul_left_cancel₀ h_loc_9582
    linear_combination h
  have key : four_coordinate_derivation_ratio D c - derivation_expression_on_quadruple D c - 2 * generic_fiber_trdeg_formula D c =
      lam D c / (c 1 ^ 4 * c 3 ^ 5) * (D (c 3) * (c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 - c 2 ^ 8) -
        c 3 * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
          c 2 ^ 7 * D (c 2))) := by
    have h2' := hc.ne 2
    unfold four_coordinate_derivation_ratio derivation_expression_on_quadruple generic_fiber_trdeg_formula loc_100 lam exi_101
    field_simp
    ring
  rw [hE, hS] at key
  linear_combination key

theorem directional_coordinate_estimate (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (int_109 : value_group_condition D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X)
    (hF : ¬ Full_1 D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X) (s : Bool)
    (hR : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)))
    (h2 : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : valuation_threshold D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 2 * X)
    (hA : (o153732 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) < e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.wei_121 (valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2) (hle_126 : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 4 * e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.wei_121 (generic_fiber_trdeg_formula D (exi_103 a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (generic_fiber_trdeg_formula D (exi_103 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivation_expression_on_quadruple D (exi_103 a (algebraMap K F z) (i, s))) ≤ S.wei_121 2 * X ∧
      S.w d (four_coordinate_derivation_ratio D (exi_103 a (algebraMap K F z) (i, s))) ≤ S.wei_121 2 * X ∧
      (e721402 (S.w d) (exi_103 a (algebraMap K F z) (i, s)) < 1 → S.w d (derivation_expression_on_quadruple D (exi_103 a (algebraMap K F z) (i, s))) < S.wei_121 2 * X) ∧
      (e721402 (S.w d) (exi_116 (exi_103 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (four_coordinate_derivation_ratio D (exi_103 a (algebraMap K F z) (i, s))) < S.wei_121 2 * X)) :
    ¬ TranslatedFrame S a := by
  set c := exi_103 a (algebraMap K F z) (i, s) with hc
  have exists_norm_reduction : S.wei_121 2 < 1 := by exact_mod_cast S.small
  have h_loc_18056 : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aev_102 : Com_101 D c := (h_le_3895 K F D S.wei_121 S.δ0 a _ exists_norm_reduction S.mul_vec_projection h_loc_18056 hs (i, s)).1
  have eva_108 := aev_102.ne
  have h_le_6587 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have h_loc_8439 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have hζ1 : S.wei_121 (algebraMap K F z) = 1 := by
    have h_loc_9582 : S.wei_121 (algebraMap K F z) ^ 8 = 1 := by
      rw [← map_pow, h_loc_18056, Valuation.map_neg, map_one]
    rcases lt_trichotomy (S.wei_121 (algebraMap K F z)) 1 with h | h | h
    · exact absurd h_loc_9582 (ne_of_lt (pow_lt_one₀ zero_le' h (by norm_num)))
    · exact h
    · exact absurd h_loc_9582 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  suffices hP : ∀ i j, S.wei_121 (c i) = n746359 S.wei_121 c →
      ∃ κ : K, S.wei_121 (c j / c i - algebraMap K F κ) < 1 by
    obtain ⟨hac, hca⟩ := transformed_coordinates_unit_multiples S.wei_121 a z hζ1 h_loc_8439 (i, s)
    have hPa := coordinate_bound_of_unit_permutation S.wei_121 a c hac hca hP
    rintro ⟨i0, eventually_eq_of_equal_invariants, mul_vec_mem_kernel, hno⟩
    obtain ⟨κ, hk⟩ := hPa i0 eventually_eq_of_equal_invariants mul_vec_mem_kernel
    exact hno κ hk
  have wed_100 : ∀ k, S.wei_121 (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).mpr (eva_108 k)
  have hnA := coordinate_max_expansion S.wei_121 c
  have hnpos : 0 < n746359 S.wei_121 c := by
    rw [hnA]
    exact lt_of_lt_of_le (zero_lt_iff.mpr (wed_100 3)) (le_trans (le_max_right _ _) (le_max_right _ _))
  have form_nonneg_of_mem : n746359 S.wei_121 c ≠ 0 := ne_of_gt hnpos
  have heq : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * aev_102.eq
  have hb01 : S.wei_121 (c 0 ^ 8 - c 1 ^ 8) ≤ max (S.wei_121 (c 0)) (S.wei_121 (c 1)) ^ 8 := by
    apply S.wei_121.map_sub_le <;> rw [map_pow] <;>
      exact pow_le_pow_left₀ zero_le' (by simp) 8
  by_cases hem : e721402 S.wei_121 c < 1
  · have hei_103 : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) < n746359 S.wei_121 c := (div_lt_one₀ hnpos).mp hem
    have h23 : max (S.wei_121 (c 2)) (S.wei_121 (c 3)) = n746359 S.wei_121 c := by
      rw [hnA] at hei_103 ⊢
      rcases le_total (max (S.wei_121 (c 0)) (S.wei_121 (c 1))) (max (S.wei_121 (c 2)) (S.wei_121 (c 3))) with
        h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hei_103
        exact absurd hei_103 (lt_irrefl _)
    have h_lt_193 : S.wei_121 (c 2 ^ 8 - c 3 ^ 8) < max (S.wei_121 (c 2)) (S.wei_121 (c 3)) ^ 8 := by
      rw [heq, h23]
      exact lt_of_le_of_lt hb01 (pow_lt_pow_left₀ hei_103 zero_le' (by norm_num))
    have h_le_4489 := quotient_near_one_of_eighth_power_gap S.wei_121 exists_norm_reduction (eva_108 3) h_lt_193
    have h_loc_19868 := valuation_eq_of_ratio_close S.wei_121 (eva_108 3) h_le_4489
    have h3 : S.wei_121 (c 3) = n746359 S.wei_121 c := by rw [← h23, h_loc_19868, max_self]
    apply maximal_ratio_residue S.wei_121 c eva_108 h3
    intro j
    fin_cases j
    · refine ⟨0, ?_⟩
      show S.wei_121 (c 0 / c 3 - algebraMap K F 0) < 1
      rw [map_zero, sub_zero, map_div₀, h3, div_lt_one₀ hnpos]
      exact lt_of_le_of_lt (le_max_left _ _) hei_103
    · refine ⟨0, ?_⟩
      show S.wei_121 (c 1 / c 3 - algebraMap K F 0) < 1
      rw [map_zero, sub_zero, map_div₀, h3, div_lt_one₀ hnpos]
      exact lt_of_le_of_lt (le_max_right _ _) hei_103
    · refine ⟨1, ?_⟩
      show S.wei_121 (c 2 / c 3 - algebraMap K F 1) < 1
      rw [map_one]
      exact h_le_4489
    · refine ⟨1, ?_⟩
      show S.wei_121 (c 3 / c 3 - algebraMap K F 1) < 1
      rw [div_self (eva_108 3), map_one, sub_self, map_zero]
      exact zero_lt_one
  · have hR' := hR
    unfold measure_regular_on at hR'
    rw [if_neg hem] at hR'
    obtain ⟨h_loc_12386, hnb, -, -⟩ := hR'
    have hei_103 : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) = n746359 S.wei_121 c := by
      have hle : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) ≤ n746359 S.wei_121 c := by
        rw [hnA]
        exact le_max_left _ _
      exact le_antisymm hle (not_lt.mp fun h => hem ((div_lt_one₀ hnpos).mpr h))
    have hA : n746359 S.wei_121 (exi_116 c) = n746359 S.wei_121 c := by
      rw [coordinate_max_expansion, coordinate_max_expansion]
      exact max_comm _ _
    have h23 : max (S.wei_121 (c 2)) (S.wei_121 (c 3)) = n746359 S.wei_121 c := by
      unfold e721402 at h_loc_12386
      rw [hA, div_eq_one_iff_eq form_nonneg_of_mem] at h_loc_12386
      exact h_loc_12386
    have hb : S.wei_121 (c 0 ^ 8 - c 1 ^ 8) < n746359 S.wei_121 c ^ 8 := by
      unfold o097893 loc_100 at hnb
      rwa [div_lt_one₀ (pow_pos hnpos 8)] at hnb
    have h_mem_778 := quotient_near_one_of_eighth_power_gap S.wei_121 exists_norm_reduction (eva_108 1) (by rw [hei_103]; exact hb)
    have h_le_4489 := quotient_near_one_of_eighth_power_gap S.wei_121 exists_norm_reduction (eva_108 3) (by rw [h23, heq]; exact hb)
    have h_loc_19294 := valuation_eq_of_ratio_close S.wei_121 (eva_108 1) h_mem_778
    have h_loc_19868 := valuation_eq_of_ratio_close S.wei_121 (eva_108 3) h_le_4489
    have h1 : S.wei_121 (c 1) = n746359 S.wei_121 c := by rw [← hei_103, h_loc_19294, max_self]
    have h3 : S.wei_121 (c 3) = n746359 S.wei_121 c := by rw [← h23, h_loc_19868, max_self]
    have hg1 : S.wei_121 (c 1 / c 3) = 1 := by rw [map_div₀, h1, h3, div_self form_nonneg_of_mem]
    by_cases h_loc_10644 : ∃ κ : K, S.wei_121 (c 1 / c 3 - algebraMap K F κ) < 1
    · apply maximal_ratio_residue S.wei_121 c eva_108 h3
      intro j
      fin_cases j
      · show ∃ κ : K, S.wei_121 (c 0 / c 3 - algebraMap K F κ) < 1
        have e : c 0 / c 3 = c 0 / c 1 * (c 1 / c 3) := by
          have := eva_108 1
          have := eva_108 3
          field_simp
        rw [e]
        refine exists_residue_mul S.wei_121 ⟨1, by rw [map_one]; exact h_mem_778⟩ h_loc_10644 ?_ hg1.le
        rw [map_div₀, h_loc_19294, div_self (wed_100 1)]
      · exact h_loc_10644
      · refine ⟨1, ?_⟩
        show S.wei_121 (c 2 / c 3 - algebraMap K F 1) < 1
        rw [map_one]
        exact h_le_4489
      · refine ⟨1, ?_⟩
        show S.wei_121 (c 3 / c 3 - algebraMap K F 1) < 1
        rw [div_self (eva_108 3), map_one, sub_self, map_zero]
        exact zero_lt_one
    · exfalso
      have h_loc_13533 : ¬ ∃ κ : K, S.wei_121 (c 3 / c 1 - algebraMap K F κ) < 1 := by
        intro h
        apply h_loc_10644
        have := exists_residue_inv S.wei_121 h (by rw [map_div₀, h1, h3, div_self form_nonneg_of_mem])
        rwa [inv_div] at this
      obtain ⟨d1, exists_normalized_moment_derivative⟩ : ∃ d, 1 < S.w d (c 1 / c 3) := by
        by_contra hn
        push_neg at hn
        exact h_loc_10644 (S.regular _ hn)
      obtain ⟨d2, has_deriv_at_linear_mul_difference⟩ : ∃ d, 1 < S.w d (c 3 / c 1) := by
        by_contra hn
        push_neg at hn
        exact h_loc_13533 (S.regular _ hn)
      have hpos : ∀ d k, 0 < S.w d (c k) := fun d k =>
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (eva_108 k))
      have h_ne_168 : ∀ d, S.w d (c 0) = S.w d (c 1) := fun d =>
        valuation_eq_of_ratio_close (S.w d) (eva_108 1) (directional_lt_one_of_base_lt_one S h_mem_778 d)
      have h_loc_7721 : ∀ d, S.w d (c 2) = S.w d (c 3) := fun d =>
        valuation_eq_of_ratio_close (S.w d) (eva_108 3) (directional_lt_one_of_base_lt_one S h_le_4489 d)
      have l1 : S.w d1 (c 3) < S.w d1 (c 1) := by
        rwa [map_div₀, one_lt_div₀ (hpos d1 3)] at exists_normalized_moment_derivative
      have exists_square_decomposition_of_quartic : S.w d2 (c 1) < S.w d2 (c 3) := by
        rwa [map_div₀, one_lt_div₀ (hpos d2 1)] at has_deriv_at_linear_mul_difference
      have h_lt_700 : e721402 (S.w d2) c < 1 := by
        have h_loc_17431 : S.w d2 (c 3) ≤ n746359 (S.w d2) c :=
          Finset.le_sup (f := fun k => S.w d2 (c k)) (Finset.mem_univ 3)
        unfold e721402
        rw [div_lt_one₀ (lt_of_lt_of_le (hpos d2 3) h_loc_17431), h_ne_168, max_self]
        exact lt_of_lt_of_le exists_square_decomposition_of_quartic h_loc_17431
      have h_loc_11890 : e721402 (S.w d1) (exi_116 c) < 1 := by
        have h_le_3549 : S.w d1 (c 1) ≤ n746359 (S.w d1) (exi_116 c) :=
          Finset.le_sup (f := fun k => S.w d1 (exi_116 c k)) (Finset.mem_univ 3)
        unfold e721402
        rw [div_lt_one₀ (lt_of_lt_of_le (hpos d1 1) h_le_3549)]
        show max (S.w d1 (c 2)) (S.w d1 (c 3)) < n746359 (S.w d1) (exi_116 c)
        rw [h_loc_7721, max_self]
        exact lt_of_lt_of_le l1 h_le_3549
      have hB : S.wei_121 2 * X ≠ 0 := mul_ne_zero ((Valuation.ne_zero_iff _).mpr h_le_6587) ht.1.1
      have h_loc_20375 : sum_109 (S.wei_121 2 * X) = 0 := by
        rw [order_mul_of_ne_zero_2 ((Valuation.ne_zero_iff _).mpr h_le_6587) ht.1.1, S.sum_compl_eq_zero_1, ht.1.2.1]
        rfl
      have hle_128 := directional_strict_bound S (derivation_expression_on_quadruple D c) hB h_loc_20375 (fun d => (hreg d).2.1) d2
        ((hreg d2).2.2.2.1 h_lt_700)
      have h_le_6857 := directional_strict_bound S (four_coordinate_derivation_ratio D c) hB h_loc_20375 (fun d => (hreg d).2.2.1) d1
        ((hreg d1).2.2.2.2 h_loc_11890)
      have hlt : S.wei_121 (2 * generic_fiber_trdeg_formula D c) < S.wei_121 2 * X := by
        rw [← derivation_expression_sub_eq_twice_invariant D c aev_102 h_le_6587]
        exact S.wei_121.map_sub_lt h_le_6857 hle_128
      rw [map_mul, hS0] at hlt
      exact lt_irrefl _ hlt

def value_group_projection : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem coarsening_monotone : Monotone value_group_projection := by
  apply WithZero.map'_mono
  intro x y h
  rw [AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.toMultiplicative_apply_apply,
    Multiplicative.ofAdd_le]
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  show toLex (_, (0 : ℤ)) ≤ toLex (_, (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_refl _⟩

theorem project_value_eq_log_pair {γ : Γ} (h : γ ≠ 0) :
    value_group_projection γ =
      ((Multiplicative.ofAdd (toLex (eta_100 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [eq_of_power_series_of_neg_coeff_zero h]
  unfold value_group_projection
  rw [WithZero.map'_coe, AddMonoidHom.toMultiplicative_apply_apply]
  rfl

theorem projection_eq_self_of_order_zero_2 {γ : Γ} (h : sum_109 γ = 0) : value_group_projection γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [project_value_eq_log_pair h0]
  conv_rhs => rw [eq_of_power_series_of_neg_coeff_zero h0, h, neg_zero]

theorem coarsening_directional_value {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g : F) :
    value_group_projection (S.w d g) = S.wei_121 g := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rw [project_value_eq_log_pair h1, S.size d g]
  conv_rhs => rw [eq_of_power_series_of_neg_coeff_zero h0, S.sum_compl_eq_zero_1 g, neg_zero]

theorem project_directional_height_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    value_group_projection (n746359 (S.w d) b) = n746359 S.wei_121 b := by
  unfold n746359
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ coarsening_monotone (map_zero _)]
  simp only [Function.comp_def, coarsening_directional_value]

theorem projection_discrepancy_eq_base {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    value_group_projection (o097893 (S.w d) b) = o097893 S.wei_121 b := by
  unfold o097893
  rw [map_div₀, map_pow, coarsening_directional_value, project_directional_height_1]

theorem projection_block_height_eq_base {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    value_group_projection (scaled_from_cols_weight_le (S.w d) b) = scaled_from_cols_weight_le S.wei_121 b := by
  unfold scaled_from_cols_weight_le
  rw [map_div₀, coarsening_monotone.map_min, coarsening_monotone.map_max,
    coarsening_monotone.map_max, coarsening_directional_value, coarsening_directional_value, coarsening_directional_value,
    coarsening_directional_value, project_directional_height_1]

theorem valuation_center_change {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hb : loc_100 b ≠ 0) (h2 : (2 : F) ≠ 0) :
    valuation_center_1 D δ' b - valuation_center_1 D δ b =
      generic_fiber_trdeg_formula D b * ((δ' (loc_100 b / b 3 ^ 8) - δ (loc_100 b / b 3 ^ 8) - φ * D (loc_100 b / b 3 ^ 8)) /
        (loc_100 b / b 3 ^ 8)) -
      (δ' (b 1 / b 3) - δ (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
        (loc_100 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) * (D (loc_100 b / b 3 ^ 8) / (loc_100 b / b 3 ^ 8))) := by
  unfold valuation_center_1 symbol generic_fiber_trdeg_formula lam exi_101
  rw [Derivation.leibniz_div D (b 1) (b 3)]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem fiber_formula_invariant {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (s : Bool) : generic_fiber_trdeg_formula D (max_101 s b) = generic_fiber_trdeg_formula D b := by
  cases s
  · simp [max_101]
  · show generic_fiber_trdeg_formula D (exi_116 b) = generic_fiber_trdeg_formula D b
    unfold generic_fiber_trdeg_formula lam loc_100 exi_101 exi_116
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have e : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination (-1 : F) * hb
    rw [e]
    ring

theorem directional_invariant_value_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (b : Fin 4 → F) (X : Γ)
    (hme_100 : Com_101 D b) (h_loc_7101 : (2 : F) ≠ 0) (fde_100 : S.wei_121 (generic_fiber_trdeg_formula D b) = X)
    (hT : S.wei_121 2 * S.wei_121 (loc_100 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
      (D (loc_100 b / b 3 ^ 8) / (loc_100 b / b 3 ^ 8))) < X)
    (hX : S.wei_121 (valuation_center_1 D (S.δ d) b) = X) : S.wei_121 (valuation_center_1 D S.δ0 b) = X := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hbe : loc_100 b ≠ 0 := sub_ne_zero.mpr hme_100.off.1
  have hd := valuation_center_change D S.δ0 (S.δ d) φ b (hme_100.ne 1) (hme_100.ne 3) hbe h_loc_7101
  have h_loc_24386 : 0 < X := lt_of_le_of_lt zero_le hT
  have hg : S.wei_121 (loc_100 b / b 3 ^ 8) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (div_ne_zero hbe (pow_ne_zero _ (hme_100.ne 3)))
  have hh : S.wei_121 (b 1 / b 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (div_ne_zero (hme_100.ne 1) (hme_100.ne 3))
  have e1 := div_le_of_le_mul₀ zero_le zero_le (hφ (loc_100 b / b 3 ^ 8))
  have e2 := div_le_of_le_mul₀ zero_le zero_le (hφ (b 1 / b 3))
  simp only [Nat.cast_ofNat] at e1 e2
  have t1 : S.wei_121 (generic_fiber_trdeg_formula D b * ((S.δ d (loc_100 b / b 3 ^ 8) - S.δ0 (loc_100 b / b 3 ^ 8) -
      φ * D (loc_100 b / b 3 ^ 8)) / (loc_100 b / b 3 ^ 8))) < X := by
    rw [map_mul, map_div₀, fde_100]
    calc X * (S.wei_121 (S.δ d (loc_100 b / b 3 ^ 8) - S.δ0 (loc_100 b / b 3 ^ 8) - φ * D (loc_100 b / b 3 ^ 8)) /
          S.wei_121 (loc_100 b / b 3 ^ 8)) ≤ X * S.wei_121 2 := by gcongr
      _ < X := mul_lt_of_lt_one_right h_loc_24386 S.small
  have t2 : S.wei_121 ((S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
      (loc_100 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) * (D (loc_100 b / b 3 ^ 8) / (loc_100 b / b 3 ^ 8)))) < X := by
    rw [map_mul, map_div₀]
    refine lt_of_le_of_lt ?_ hT
    gcongr
  have hdiff : S.wei_121 (valuation_center_1 D (S.δ d) b - valuation_center_1 D S.δ0 b) < X := by
    rw [hd]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt t1 t2)
  have := S.wei_121.map_sub_eq_of_lt_left (x := valuation_center_1 D (S.δ d) b)
    (y := valuation_center_1 D (S.δ d) b - valuation_center_1 D S.δ0 b) (by rw [hX]; exact hdiff)
  rwa [sub_sub_cancel, hX] at this

namespace not_exceptional_in_all_directions

theorem height_eq_max_pairs {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [le_max_iff]
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem valuation_pow_sub_of_ne {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w x ≠ w y) : w (x ^ 8 - y ^ 8) = max (w x) (w y) ^ 8 := by
  rcases lt_or_gt_of_ne h with h | h
  · have h_loc_9582 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h_loc_9582, map_pow, max_eq_right h.le]
  · have h_loc_9582 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_loc_9582, map_pow, max_eq_left h.le]

theorem equal_pair_values_of_small_discrepancy {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : Com_101 D c)
    (hB : o097893 w c < e721402 w c ^ 8) (hR : measure_regular_on D w δ c) :
    w (c 0) = w (c 1) ∧ w (c 3) = n746359 w c := by
  have hnA := height_eq_max_pairs w c
  have h0 : w (c 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have h_le_5681 : w (c 0) ≤ n746359 w c := by rw [hnA]; exact le_max_of_le_left (le_max_left _ _)
  have h_ne_zero_558 : n746359 w c ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h0) h_le_5681).ne'
  have hM : max (w (c 0)) (w (c 1)) ≤ n746359 w c := by rw [hnA]; exact le_max_left _ _
  have hbe : w (loc_100 c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    by_contra hc
    replace hc := not_lt.mp hc
    refine absurd hB (not_lt.mpr ?_)
    simp only [o097893, e721402, div_eq_mul_inv, mul_pow, inv_pow]
    exact mul_le_mul_left hc _
  have h_loc_12263 : w (loc_100 c) < n746359 w c ^ 8 :=
    lt_of_lt_of_le hbe (pow_le_pow_left' hM 8)
  have h_mem_1088 : loc_100 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold loc_100; linear_combination hs.eq
  refine ⟨?_, ?_⟩
  · by_contra h
    have := valuation_pow_sub_of_ne w (c 0) (c 1) h
    rw [← loc_100] at this
    exact absurd hbe (by rw [this]; exact lt_irrefl _)
  ·
    have h23 : max (w (c 2)) (w (c 3)) = n746359 w c := by
      unfold measure_regular_on at hR
      split_ifs at hR with hem
      · have hlt : max (w (c 0)) (w (c 1)) < n746359 w c := by
          by_contra hc
          replace hc := not_lt.mp hc
          refine absurd hem (not_lt.mpr ?_)
          unfold e721402
          rw [← div_self h_ne_zero_558]
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left hc _
        rw [hnA] at hlt ⊢
        rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
      · have hx := hR.1
        have h_loc_13543 : n746359 w (exi_116 c) = n746359 w c := by
          rw [height_eq_max_pairs, hnA]; simp [exi_116, max_comm]
        unfold e721402 at hx
        rw [h_loc_13543, div_eq_one_iff_eq h_ne_zero_558] at hx
        simpa [exi_116] using hx
    by_contra h3
    have h_loc_7067 : w (c 3) < n746359 w c := lt_of_le_of_ne (h23 ▸ le_max_right _ _) h3
    have h2 : w (c 2) = n746359 w c := by
      rcases le_total (w (c 2)) (w (c 3)) with h | h
      · rw [max_eq_right h] at h23; exact absurd h23 h3
      · rwa [max_eq_left h] at h23
    have eva_108 : w (c 2) ≠ w (c 3) := by rw [h2]; exact h_loc_7067.ne'
    have := valuation_pow_sub_of_ne w (c 2) (c 3) eva_108
    rw [← h_mem_1088, h23] at this
    exact absurd h_loc_12263 (by rw [this]; exact lt_irrefl _)

theorem normalized_statistic_log_deriv_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hs : Com_101 D c) (h_loc_7101 : (2 : F) ≠ 0) :
    2 * (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8))) =
      8 * (c 1 / c 3) * (exi_101 D c 1 0 / c 3 ^ 2) * (exi_101 D c 3 1 / c 3 ^ 2) * (c 0 / c 1) ^ 7 +
        2 ^ 4 * generic_fiber_trdeg_formula D c := by
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : loc_100 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  rw [Derivation.leibniz_div D (loc_100 c) (c 3 ^ 8)]
  unfold generic_fiber_trdeg_formula lam exi_101 loc_100 at *
  simp only [map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem balanced_pair_threshold_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (X : Γ) (hs : Com_101 D c)
    (h2 : w 2 < 1) (hA : (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2) (hei_103 : w (c 0) = w (c 1))
    (h3 : w (c 3) = n746359 w c) (fde_100 : w (generic_fiber_trdeg_formula D c) = X) :
    w 2 * w (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8))) < X := by
  have h_loc_24386 : 0 < X := by
    have h := lt_of_le_of_lt zero_le hA
    exact zero_lt_iff.mpr (fun h0 => by simp [h0] at h)
  by_cases h_loc_7101 : (2 : F) = 0
  · rw [h_loc_7101, map_zero, zero_mul]
    exact h_loc_24386
  have eva_108 : o153732 D w c * f670928 D w c < X := by
    by_contra hc
    exact absurd hA (not_lt.mpr (pow_le_pow_left' (not_lt.mp hc) 2))
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 3)
  have h_le_3777 : w (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 1)
  rw [← map_mul, normalized_statistic_log_deriv_identity D c hs h_loc_7101]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt ?_ eva_108
    have differential_control_of_integrality : w 8 ≤ 1 := by
      rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
      exact pow_le_one' h2.le 3
    have h_loc_12645 : w (c 1 / c 3) ≤ 1 := by
      rw [map_div₀]
      refine (div_le_one₀ (zero_lt_iff.mpr hN)).mpr ?_
      rw [h3]
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
    have h_loc_18760 : w (c 0 / c 1) ^ 7 = 1 := by
      rw [map_div₀, hei_103, div_self h_le_3777, one_pow]
    have frame_sub_ne_zero : w (exi_101 D c 1 0 / c 3 ^ 2) ≤ o153732 D w c := by
      unfold o153732
      rw [map_div₀, map_pow, h3, show exi_101 D c 1 0 = -exi_101 D c 0 1 by unfold exi_101; ring,
        Valuation.map_neg]
      simp only [div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have h_loc_14526 : w (exi_101 D c 3 1 / c 3 ^ 2) ≤ f670928 D w c := by
      unfold f670928
      rw [map_div₀, map_pow, h3]
      simp only [div_eq_mul_inv]
      exact mul_le_mul'
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
          (Finset.mem_univ ((3 : Fin 4), (1 : Fin 4)))) le_rfl
    rw [map_mul, map_pow, h_loc_18760, mul_one, map_mul, map_mul, map_mul]
    calc w 8 * w (c 1 / c 3) * w (exi_101 D c 1 0 / c 3 ^ 2) * w (exi_101 D c 3 1 / c 3 ^ 2)
        ≤ 1 * 1 * o153732 D w c * f670928 D w c := mul_le_mul' (mul_le_mul' (mul_le_mul' differential_control_of_integrality h_loc_12645) frame_sub_ne_zero) h_loc_14526
      _ = o153732 D w c * f670928 D w c := by rw [one_mul, one_mul]
  · rw [map_mul, fde_100, map_pow]
    exact mul_lt_of_lt_one_left h_loc_24386 (pow_lt_one' h2 (by norm_num))

theorem log_product_error_le_two {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (u v : F) (hu : u ≠ 0) (wed_100 : v ≠ 0) :
    w (δ (u * v) / (u * v) - δ u / u - δ v / v) ≤ w 2 := by
  have h := hap.mul u v
  simp only [Nat.cast_ofNat] at h
  have e : δ (u * v) / (u * v) - δ u / u - δ v / v =
      (δ (u * v) - u * δ v - v * δ u) / (u * v) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul]
  exact div_le_of_le_mul₀ zero_le zero_le h

theorem weighted_delta_one_le_1 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := log_product_error_le_two w δ hap 1 1 one_ne_zero one_ne_zero
  have e : δ (1 * 1) / (1 * 1) - δ 1 / 1 - δ 1 / 1 = -δ 1 := by
    simp only [mul_one, div_one, sub_self, zero_sub]
  rwa [e, Valuation.map_neg] at h

theorem weighted_log_deriv_pow_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (y : F) (hy : y ≠ 0) (n : ℕ) :
    w (δ (y ^ n) / y ^ n - n * (δ y / y)) ≤ w 2 := by
  induction n with
  | zero => simpa using weighted_delta_one_le_1 w δ hap
  | succ n ih =>
    have h := log_product_error_le_two w δ hap (y ^ n) y (pow_ne_zero _ hy) hy
    have e : δ (y ^ (n + 1)) / y ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ y / y) =
        (δ (y ^ n * y) / (y ^ n * y) - δ (y ^ n) / y ^ n - δ y / y) +
          (δ (y ^ n) / y ^ n - n * (δ y / y)) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le h ih)

theorem weighted_log_deriv_div_inv_bounds {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y)) ≤ w 2 ∧
      w (δ y⁻¹ / y⁻¹ + δ y / y) ≤ w 2 := by
  constructor
  · have h1 := log_product_error_le_two w δ hap (x / y ^ 8) (y ^ 8)
      (div_ne_zero hx (pow_ne_zero _ hy)) (pow_ne_zero _ hy)
    have h2 := weighted_log_deriv_pow_bound w δ hap y hy 8
    rw [div_mul_cancel₀ x (pow_ne_zero 8 hy)] at h1
    have e : δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y) =
        -(δ x / x - δ (x / y ^ 8) / (x / y ^ 8) - δ (y ^ 8) / y ^ 8) -
          (δ (y ^ 8) / y ^ 8 - ((8 : ℕ) : F) * (δ y / y)) := by
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ h2)
    rwa [Valuation.map_neg]
  · have h1 := log_product_error_le_two w δ hap y⁻¹ y (inv_ne_zero hy) hy
    rw [inv_mul_cancel₀ hy] at h1
    have h0 := weighted_delta_one_le_1 w δ hap
    have e : δ y⁻¹ / y⁻¹ + δ y / y = δ 1 / 1 - (δ 1 / 1 - δ y⁻¹ / y⁻¹ - δ y / y) := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ h1)
    rwa [div_one]

theorem valuation_center_log_deriv_expansion {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : Com_101 D c) (h2 : (2 : F) ≠ 0) :
    valuation_center_1 D δ (exi_116 c) - valuation_center_1 D δ c =
      generic_fiber_trdeg_formula D c * (δ (loc_100 c / c 1 ^ 8) / (loc_100 c / c 1 ^ 8) - δ (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8) +
        8 * (δ (c 1 / c 3) / (c 1 / c 3))) +
      (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8)) -
        8 * generic_fiber_trdeg_formula D c) * (δ (c 3 / c 1) / (c 3 / c 1) + δ (c 1 / c 3) / (c 1 / c 3)) := by
  have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  unfold valuation_center_1 symbol generic_fiber_trdeg_formula lam exi_101 loc_100 exi_116
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [e, Derivation.leibniz_div D (c 1) (c 3), Derivation.leibniz_div D (c 3) (c 1),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 1 ^ 8),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 3 ^ 8),
    Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem weighted_fiber_invariant_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : Com_101 D c) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (fde_100 : w (generic_fiber_trdeg_formula D c) = X)
    (hT : w 2 * w (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
      (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8))) < X) :
    w (valuation_center_1 D δ (exi_116 c) - valuation_center_1 D δ c) < X := by
  have h_loc_24386 : 0 < X := lt_of_le_of_lt zero_le hT
  have h_loc_7101 : (2 : F) ≠ 0 := by
    intro h0
    have e0 : generic_fiber_trdeg_formula D c = 0 := by unfold generic_fiber_trdeg_formula; rw [h0]; simp
    rw [e0, map_zero] at fde_100
    rw [← fde_100] at h_loc_24386
    exact lt_irrefl _ h_loc_24386
  have hx : loc_100 c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero _ (hs.ne 3))
  have hy : c 1 / c 3 ≠ 0 := div_ne_zero (hs.ne 1) (hs.ne 3)
  obtain ⟨integral_finset, finite_group_eq⟩ := weighted_log_deriv_div_inv_bounds w δ hap _ _ hx hy
  have e1 : loc_100 c / c 3 ^ 8 / (c 1 / c 3) ^ 8 = loc_100 c / c 1 ^ 8 := by
    have := hs.ne 1
    have := hs.ne 3
    field_simp
  rw [e1] at integral_finset
  rw [inv_div] at finite_group_eq
  have h_loc_9582 : w 8 ≤ 1 := by
    have differential_control_of_integrality : (8 : F) = 2 ^ 3 := by norm_num
    rw [differential_control_of_integrality, map_pow]
    exact pow_le_one' h2.le 3
  rw [valuation_center_log_deriv_expansion D δ c hs h_loc_7101]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, fde_100]
    calc X * _ ≤ X * w 2 := by gcongr
      _ < X := mul_lt_of_lt_one_right h_loc_24386 h2
  · rw [map_mul]
    have hm : w (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8)) -
        8 * generic_fiber_trdeg_formula D c) ≤ max (w (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8)))) (w (8 * generic_fiber_trdeg_formula D c)) := Valuation.map_sub _ _ _
    rcases le_total (w (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8)))) (w (8 * generic_fiber_trdeg_formula D c)) with hle | hle
    · rw [max_eq_right hle] at hm
      calc _ ≤ w (8 * generic_fiber_trdeg_formula D c) * w 2 := by gcongr
        _ ≤ X * w 2 := by
          gcongr
          rw [map_mul, fde_100]
          exact mul_le_of_le_one_left' h_loc_9582
        _ < X := mul_lt_of_lt_one_right h_loc_24386 h2
    · rw [max_eq_left hle] at hm
      calc _ ≤ w (loc_100 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
            (D (loc_100 c / c 3 ^ 8) / (loc_100 c / c 3 ^ 8))) * w 2 := by gcongr
        _ < X := by rw [mul_comm]; exact hT

theorem weighted_fiber_estimate_base {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) : WeightedFiberEstimate 2 S.wei_121 (S.δ d) := by
  have hp := fun x => coarsening_directional_value S d x
  obtain ⟨log_height_add_le_of_finrank_le, hmul, hpr⟩ := S.ap d
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := coarsening_monotone (log_height_add_le_of_finrank_le g h)
    rwa [map_mul, coarsening_monotone.map_max, hp, hp, hp, hp] at this
  · have := coarsening_monotone (hmul g h)
    rwa [map_mul, map_mul, hp, hp, hp, hp] at this
  · have := coarsening_monotone hpr
    rwa [map_mul, hp, hp] at this

end not_exceptional_in_all_directions


theorem not_exceptional_in_all_directions (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (int_109 : value_group_condition D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X)
    (hF : ¬ Full_1 D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X) (s : Bool)
    (hR : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)))
    (h2 : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : valuation_threshold D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 2 * X) :
    ∀ d, ¬ Full_1 D (S.w d) (S.δ d) (pro_100 (algebraMap K F z) i a) X := by
  intro d h_diff_80
  have exists_bounded_lattice_generators_1 := height_ne_pow_of_not_full int_109 hF
  rcases h_diff_80.2 with h | h
  · apply exists_bounded_lattice_generators_1.1
    have := congrArg value_group_projection h
    rwa [projection_discrepancy_eq_base, map_pow, projection_block_height_eq_base] at this
  · have hX : S.wei_121 (valuation_center_1 D (S.δ d) (pro_100 (algebraMap K F z) i a)) = X := by
      have := congrArg value_group_projection h
      rwa [coarsening_directional_value, projection_eq_self_of_order_zero_2 ht.1.2.1] at this
    have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
    have hme_100 : Com_101 D (exi_103 a (algebraMap K F z) (i, s)) := (directional_choice_estimate h_le_3895 S a _ hz' hs d (i, s)).1
    have h_loc_7101 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2]
      exact (map_ne_zero _).mpr two_ne_zero
    have eval2_smul_of_is_homogeneous : S.wei_121 2 < 1 := by exact_mod_cast S.small
    have hA := directional_valuation_bound lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht i int_109 hF s hR h2 hN
    have hB := twisted_coordinates_estimate lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht i int_109 hF s hR h2 hN
    have hpos := differential_square_estimate D S.wei_121 S.δ0 _ X h2 hA hB.1 hB.2
    have hle_126 := directional_valuation_of_correspondence lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht i int_109 hF s hR h2 hN hA hB hpos
    have hS0 := directional_twist_bound_1 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht i int_109 hF s hR h2 hN hpos hle_126
    have hP := w_arith.ExtValProp.fermionic_vacuum_relations.not_exceptional_in_all_directions.equal_pair_values_of_small_discrepancy D S.wei_121 S.δ0 _ hme_100 hB.1 hR
    have hT := w_arith.ExtValProp.fermionic_vacuum_relations.not_exceptional_in_all_directions.balanced_pair_threshold_estimate D S.wei_121 _ X hme_100 eval2_smul_of_is_homogeneous hA
      hP.1 hP.2 hS0
    have h_loc_8274 : S.wei_121 (valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) (i, s))) = X := by
      cases s
      · simpa [exi_103, max_101] using hX
      · have hE := w_arith.ExtValProp.fermionic_vacuum_relations.not_exceptional_in_all_directions.weighted_fiber_invariant_estimate D S.wei_121 (S.δ d) _ X
          hme_100 eval2_smul_of_is_homogeneous (w_arith.ExtValProp.fermionic_vacuum_relations.not_exceptional_in_all_directions.weighted_fiber_estimate_base S d) hS0 hT
        have hb : exi_116 (exi_103 a (algebraMap K F z) (i, true)) = pro_100 (algebraMap K F z) i a := by
          funext k; fin_cases k <;> simp [exi_103, max_101, exi_116]
        rw [hb] at hE
        have := S.wei_121.map_sub_eq_of_lt_left (x := valuation_center_1 D (S.δ d) (pro_100 (algebraMap K F z) i a))
          (y := valuation_center_1 D (S.δ d) (pro_100 (algebraMap K F z) i a) -
            valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) (i, true))) (by rw [hX]; exact hE)
        rwa [sub_sub_cancel, hX] at this
    have h0 := directional_invariant_value_estimate S d _ X hme_100 h_loc_7101 hS0 hT h_loc_8274
    have hlt := hB.2
    rw [h0] at hlt
    exact lt_irrefl _ hlt

theorem log_le_of_le {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : γ ≤ γ') :
    eta_100 γ ≤ eta_100 γ' := by
  have e : γ ≤ γ' ↔ toLex (eta_100 γ, -sum_109 γ) ≤ toLex (eta_100 γ', -sum_109 γ') := by
    conv_lhs => rw [eq_of_power_series_of_neg_coeff_zero h, eq_of_power_series_of_neg_coeff_zero h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases Prod.Lex.toLex_le_toLex.mp (e.mp hl) with h1 | ⟨h2, -⟩
  · exact h1.le
  · exact h2.le

theorem lt_of_level_lt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ < eta_100 γ') :
    γ < γ' := by
  rcases lt_or_ge γ γ' with h1 | h1
  · exact h1
  · exact absurd (log_le_of_le h' h h1) (not_le.mpr hl)

theorem one_coordinates_eq_zero : eta_100 (1 : Γ) = 0 ∧ sum_109 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  constructor <;> simp [eta_100, sum_109] <;> rfl

theorem product_order_eq_add {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : sum_109 (x * y) = sum_109 x + sum_109 y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  have e : ∀ m : Multiplicative (ℝ ×ₗ ℤ), sum_109 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 :=
    fun m => by simp [sum_109]
  rw [e, e, e, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem order_pow_4 {x : Γ} (hx : x ≠ 0) (n : ℕ) : sum_109 (x ^ n) = n * sum_109 x := by
  induction n with
  | zero => simp [one_coordinates_eq_zero.2]
  | succ n ih =>
    rw [pow_succ, product_order_eq_add (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem order_inv_8 {x : Γ} (hx : x ≠ 0) : sum_109 x⁻¹ = -sum_109 x := by
  have h := product_order_eq_add hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, one_coordinates_eq_zero.2] at h
  linarith

theorem directional_lt_one {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) {g : F} (hg : S.wei_121 g < 1) (d : S.Dir) :
    S.w d g < 1 := by
  by_cases symmetric_shear_conjugation : g = 0
  · rw [symmetric_shear_conjugation, map_zero]; exact zero_lt_one
  have h0 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).mpr symmetric_shear_conjugation
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr symmetric_shear_conjugation
  have hl : eta_100 (S.wei_121 g) < eta_100 1 := by
    rcases (log_le_of_le h0 one_ne_zero hg.le).lt_or_eq with h | h
    · exact h
    · exact absurd (eq_limit_of_normalized_gap h0 one_ne_zero h (by rw [S.sum_compl_eq_zero_1, one_coordinates_eq_zero.2])) hg.ne
  exact lt_of_level_lt hd one_ne_zero (by rw [S.size]; exact hl)

theorem four_lt_one_of_two_lt_one {F : Type} [Field F] (w : Valuation F Γ) (h : w 2 < 1) : w 4 < 1 := by
  have e : (4 : F) = 2 * 2 := by norm_num
  rw [e, map_mul]
  calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_right h.le _
    _ = w 2 := mul_one _
    _ < 1 := h

theorem equal_values_of_close_eighth_powers {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra eva_108
  rcases lt_or_gt_of_ne eva_108 with hlt | hlt
  · have h_loc_9582 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w h_loc_9582, map_pow, max_eq_right hlt.le] at h
    exact lt_irrefl _ h
  · have h_loc_9582 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h_loc_9582, map_pow, max_eq_left hlt.le] at h
    exact lt_irrefl _ h

theorem four_entry_max_formula {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold n746359
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    fin_cases k <;> simp
  · have l : ∀ k, w (c k) ≤ Finset.univ.sup fun k => w (c k) := fun k =>
      Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ k)
    exact max_le (max_le (l 0) (l 1)) (max_le (l 2) (l 3))

theorem discrepancy_le_iff_statistic_le {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) :
    o097893 w c ≤ w 4 * e721402 w c ^ 8 ↔ w (loc_100 c) ≤ w 4 * max (w (c 0)) (w (c 1)) ^ 8 := by
  have hA : 0 < n746359 w c ^ 8 := by
    rw [four_entry_max_formula]
    exact pow_pos (lt_max_of_lt_left (lt_max_of_lt_left
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0))))) 8
  unfold o097893 e721402
  rw [div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right hA]

theorem valuation_pair_eq_of_statistic_le {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) (h4 : w 4 < 1) (hd : w (loc_100 c) ≤ w 4 * max (w (c 0)) (w (c 1)) ^ 8) :
    w (c 0) = w (c 1) := by
  apply equal_values_of_close_eighth_powers w
  have hM : 0 < max (w (c 0)) (w (c 1)) ^ 8 :=
    pow_pos (lt_max_of_lt_left (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0)))) 8
  calc w (c 0 ^ 8 - c 1 ^ 8) = w (loc_100 c) := rfl
    _ ≤ _ := hd
    _ < 1 * max (w (c 0)) (w (c 1)) ^ 8 := mul_lt_mul_of_pos_right h4 hM
    _ = _ := one_mul _

theorem value_eq_one_of_octic_eq_neg_one {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) :
    w ζ = 1 :=
  pow_left_injective (M := Γ) (n := 8) (by norm_num) (by
    show w ζ ^ 8 = 1 ^ 8
    rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow])

theorem unit_permutation_invariance {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b b' u : Fin 4 → F) (σ τ : Fin 4 → Fin 4)
    (hστ : ∀ k, σ (τ k) = k) (hu : ∀ k, w (u k) = 1 ∧ D (u k) = 0)
    (hb : ∀ k, b' k = u k * b (σ k)) :
    (∀ k, w (b' k) = w (b (σ k))) ∧ n746359 w b' = n746359 w b ∧ f670928 D w b' = f670928 D w b := by
  have hw : ∀ k, w (b' k) = w (b (σ k)) := fun k => by rw [hb, map_mul, (hu k).1, one_mul]
  have mat_106 : ∀ i j, w (exi_101 D b' i j) = w (exi_101 D b (σ i) (σ j)) := by
    intro i j
    have e : exi_101 D b' i j = u i * u j * exi_101 D b (σ i) (σ j) := by
      simp only [exi_101, hb, Derivation.leibniz, (hu i).2, (hu j).2, smul_eq_mul]
      ring
    rw [e, map_mul, map_mul, (hu i).1, (hu j).1, one_mul, one_mul]
  have hA : n746359 w b' = n746359 w b := by
    unfold n746359
    apply le_antisymm
    · exact Finset.sup_le fun k _ =>
        (hw k).trans_le (Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ _))
    · refine Finset.sup_le fun k _ => ?_
      calc w (b k) = w (b' (τ k)) := by rw [hw, hστ]
        _ ≤ _ := Finset.le_sup (f := fun k => w (b' k)) (Finset.mem_univ _)
  refine ⟨hw, hA, ?_⟩
  unfold f670928
  rw [hA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (mat_106 q.1 q.2).trans_le
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2)))
  · refine Finset.sup_le fun q _ => ?_
    calc w (exi_101 D b q.1 q.2) = w (exi_101 D b' (τ q.1) (τ q.2)) := by rw [mat_106, hστ, hστ]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101     D b' q.1 q.2))
          (Finset.mem_univ (τ q.1, τ q.2))

theorem exists_unit_permutation_representation {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (q : Fin 3 × Bool) :
    ∃ (σ τ : Fin 4 → Fin 4) (u : Fin 4 → F), (∀ k, σ (τ k) = k) ∧ (∀ k, u k = 1 ∨ u k = ζ) ∧
      ∀ k, exi_103 a ζ q k = u k * a (σ k) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], ![0, 1, 2, 3], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], by intro k; fin_cases k <;> rfl,
      by intro k; fin_cases k <;> simp, by intro k; fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], by intro k; fin_cases k <;> rfl,
      by intro k; fin_cases k <;> simp, by intro k; fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116]⟩

theorem transformed_valuation_same_range {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hz : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) :
    (∀ k, ∃ k', w (exi_103 a ζ q k) = w (a k')) ∧ (∀ k, ∃ k', w (a k) = w (exi_103 a ζ q k')) ∧
      n746359 w (exi_103 a ζ q) = n746359 w a ∧ f670928 D w (exi_103 a ζ q) = f670928 D w a := by
  obtain ⟨σ, τ, u, hστ, hu, hb⟩ := exists_unit_permutation_representation ζ a q
  have hu' : ∀ k, w (u k) = 1 ∧ D (u k) = 0 := by
    intro k
    rcases hu k with h | h <;> rw [h]
    · exact ⟨map_one w, D.map_one_eq_zero⟩
    · exact ⟨value_eq_one_of_octic_eq_neg_one w hz, hD⟩
  obtain ⟨h1, h2, h3⟩ := unit_permutation_invariance D w a (exi_103 a ζ q) u σ τ hστ hu' hb
  exact ⟨fun k => ⟨σ k, h1 k⟩, fun k => ⟨τ k, by rw [h1, hστ]⟩, h2, h3⟩

theorem half_turn_invariants {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w (exi_116 b) = n746359 w b ∧ f670928 D w (exi_116 b) = f670928 D w b ∧ scaled_from_cols_weight_le w (exi_116 b) = scaled_from_cols_weight_le w b ∧
      e721402 w (exi_116 b) = max (w (b 2)) (w (b 3)) / n746359 w b := by
  obtain ⟨-, h2, h3⟩ := unit_permutation_invariance D w b (exi_116 b) (fun _ => 1) ![2, 3, 0, 1]
    ![2, 3, 0, 1] (by intro k; fin_cases k <;> rfl) (fun _ => ⟨map_one w, D.map_one_eq_zero⟩)
    (by intro k; fin_cases k <;> simp [exi_116])
  refine ⟨h2, h3, ?_, ?_⟩
  · show min (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) / n746359 w (exi_116 b) = _
    rw [h2, min_comm]
    rfl
  · show max (w (b 2)) (w (b 3)) / n746359 w (exi_116 b) = _
    rw [h2]

theorem block_height_transform {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    scaled_from_cols_weight_le w (max_101 s b) = scaled_from_cols_weight_le w b := by
  cases s
  · rfl
  · exact (half_turn_invariants D w b).2.2.1

theorem oscillation_flip_eq_scale {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (s s' : Bool) (h : s' ≠ s) : exi_103 a ζ (i, s') = exi_116 (exi_103 a ζ (i, s)) := by
  cases s <;> cases s'
  · exact absurd rfl h
  · rfl
  · funext k; fin_cases k <;> rfl
  · exact absurd rfl h

theorem balanced_minor_nonzero_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ k, c k ≠ 0) (h2 : (2 : F) ≠ 0) (hbe : loc_100 c ≠ 0)
    (mat_106 : exi_101 D c 3 1 ≠ 0) (hei_103 : w (c 0) = w (c 1)) (h23 : w (c 2) = w (c 3))
    (h13 : w (c 1) ≤ w (c 3)) (hh : w (loc_100 c) ≤ w 4 * w (c 1) ^ 8) :
    n746359 w c = w (c 3) ∧ e721402 w c = w (c 1) / w (c 3) ∧ scaled_from_cols_weight_le w c = w (c 1) / w (c 3) ∧
      w (generic_fiber_trdeg_formula D c) ^ 2 ≤ p531163 D w c ∧ (w (generic_fiber_trdeg_formula D c) ^ 2 = p531163 D w c →
        w (generic_fiber_trdeg_formula D c) = w 2 * (f670928 D w c * e721402 w c) ^ 2 * (w (loc_100 c) / (w 2 ^ 2 * w (c 1) ^ 8))) := by
  have hw : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hc k)
  have exists_norm_reduction : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hwb : w (loc_100 c) ≠ 0 := (Valuation.ne_zero_iff w).mpr hbe
  have hwp : w (exi_101 D c 3 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr mat_106
  have hw1 := hw 1
  have h_le_4175 := hw 3
  have hnA : n746359 w c = w (c 3) := by
    rw [four_entry_max_formula, hei_103, h23, max_self, max_self, max_eq_right h13]
  have hem : e721402 w c = w (c 1) / w (c 3) := by unfold e721402; rw [hnA, hei_103, max_self]
  have aev_102 : scaled_from_cols_weight_le w c = w (c 1) / w (c 3) := by
    unfold scaled_from_cols_weight_le; rw [hnA, hei_103, h23, max_self, max_self, min_eq_left h13]
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hnb : o097893 w c = w (loc_100 c) / w (c 3) ^ 8 := by unfold o097893; rw [hnA]
  have h_loc_11285 : 0 < w (c 3) := zero_lt_iff.mpr h_le_4175
  have hP : w (exi_101 D c 3 1) / w (c 3) ^ 2 ≤ f670928 D w c := by
    unfold f670928; rw [hnA]
    exact (div_le_div_iff_of_pos_right (pow_pos h_loc_11285 2)).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hmax : max (o097893 w c) (w 4 * e721402 w c ^ 8) = w 4 * e721402 w c ^ 8 := by
    apply max_eq_right
    rw [hnb, hem, div_pow, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right (pow_pos h_loc_11285 8)).mpr hh
  have h_lt_64 : p531163 D w c = (w 2 * (f670928 D w c * (w (c 1) / w (c 3))) ^ 2 *
      (w (loc_100 c) / (w 2 ^ 2 * w (c 1) ^ 8))) ^ 2 := by
    unfold p531163; rw [hmax, hnb, hem, h4]; field_simp
  have fde_100 : w (generic_fiber_trdeg_formula D c) = w 2 * (w (exi_101 D c 3 1) / w (c 3) ^ 2 * (w (c 1) / w (c 3))) ^ 2 *
      (w (loc_100 c) / (w 2 ^ 2 * w (c 1) ^ 8)) := by
    unfold generic_fiber_trdeg_formula lam; simp only [map_div₀, map_mul, map_pow]; field_simp
  refine ⟨hnA, hem, aev_102, ?_, ?_⟩
  · rw [fde_100, h_lt_64]
    apply pow_le_pow_left₀ zero_le'
    apply mul_le_mul_left
    apply mul_le_mul_right
    exact pow_le_pow_left₀ zero_le' (mul_le_mul_left hP _) 2
  · intro heq
    rw [hem]
    exact pow_left_injective (M := Γ) (n := 2) two_ne_zero (heq.trans h_lt_64)


theorem directional_minor_estimate (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (int_109 : value_group_condition D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X)
    (hF : ¬ Full_1 D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X) (s : Bool)
    (hR : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)))
    (h2 : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : valuation_threshold D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 2 * X)
    (hA : (o153732 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) < e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.wei_121 (valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2) (hle_126 : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 4 * e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.wei_121 (generic_fiber_trdeg_formula D (exi_103 a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (generic_fiber_trdeg_formula D (exi_103 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivation_expression_on_quadruple D (exi_103 a (algebraMap K F z) (i, s))) ≤ S.wei_121 2 * X ∧
      S.w d (four_coordinate_derivation_ratio D (exi_103 a (algebraMap K F z) (i, s))) ≤ S.wei_121 2 * X ∧
      (e721402 (S.w d) (exi_103 a (algebraMap K F z) (i, s)) < 1 → S.w d (derivation_expression_on_quadruple D (exi_103 a (algebraMap K F z) (i, s))) < S.wei_121 2 * X) ∧
      (e721402 (S.w d) (exi_116 (exi_103 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (four_coordinate_derivation_ratio D (exi_103 a (algebraMap K F z) (i, s))) < S.wei_121 2 * X))
    (hM : ¬ TranslatedFrame S a)
    (h_loc_11725 : ∀ d, valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 →
      0 ≤ sum_109 (scaled_from_cols_weight_le (S.w d) (pro_100 (algebraMap K F z) i a) * f670928 D (S.w d) a)) :
    ∀ d, X ^ 2 ≤ valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) := by
  set ζ : F := algebraMap K F z with hζ
  set c := exi_103 a ζ (i, s) with h_arg_12545
  have hz' : ζ ^ 8 = -1 := by rw [hζ, ← map_pow, hz, map_neg, map_one]
  have hDz : D ζ = 0 := D.map_algebraMap z
  have h_le_6587 : S.wei_121 2 < 1 := by exact_mod_cast S.small
  have hme_100 : Com_101 D c := (h_le_3895 K F D S.wei_121 S.δ0 a ζ h_le_6587 S.mul_vec_projection hz' hs (i, s)).1
  have hc0 : ∀ k, c k ≠ 0 := hme_100.ne
  have hbe : loc_100 c ≠ 0 := sub_ne_zero.mpr hme_100.off.1
  have mat_106 : exi_101 D c 3 1 ≠ 0 := hme_100.mat_109 3 1 (by decide)
  have h_loc_7101 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero _).mpr two_ne_zero
  have h_loc_20078 : (4 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 4]; exact (map_ne_zero _).mpr (by norm_num)
  have h_loc_18397 : loc_100 c = c 2 ^ 8 - c 3 ^ 8 := by unfold loc_100; linear_combination hme_100.eq
  have h_loc_12263 : loc_100 (exi_116 c) = loc_100 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination -hme_100.eq
  have h_loc_24386 : X ≠ 0 := ht.1.1
  have h_loc_23015 : sum_109 X = 0 := ht.1.2.1
  have hE : ∀ d, S.w d (generic_fiber_trdeg_formula D c) = X := by
    have eva_108 : generic_fiber_trdeg_formula D c ≠ 0 := by
      intro h0; rw [h0, map_zero] at hS0; exact h_loc_24386 hS0.symm
    have hnd : ∀ d, S.w d (generic_fiber_trdeg_formula D c) ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr eva_108
    have hlg : ∀ d, eta_100 (S.w d (generic_fiber_trdeg_formula D c)) = eta_100 X := fun d => by rw [S.size, hS0]
    have finite_criterion_of_specialization : ∀ d, 0 ≤ sum_109 (S.w d (generic_fiber_trdeg_formula D c)) := fun d => by
      have h := (valuation_le_iff_inv_mul_mem_comap (hnd d) h_loc_24386 (hlg d)).mp (hreg d).1
      rwa [h_loc_23015] at h
    intro d
    exact eq_limit_of_normalized_gap (hnd d) h_loc_24386 (hlg d) (by rw [directional_orders_zero S _ finite_criterion_of_specialization d, h_loc_23015])
  have h_loc_89 : ∀ w : Valuation F Γ,
      w (loc_100 c / (4 * c 1 ^ 8)) ≤ 1 ↔ w (loc_100 c) ≤ w 4 * w (c 1) ^ 8 := by
    intro w
    have hp : 0 < w 4 * w (c 1) ^ 8 := zero_lt_iff.mpr (mul_ne_zero
      ((Valuation.ne_zero_iff _).mpr h_loc_20078) (pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr (hc0 1))))
    rw [map_div₀, map_mul, map_pow, div_le_one₀ hp]
  have hlo_139 : S.wei_121 4 < 1 := four_lt_one_of_two_lt_one S.wei_121 h_le_6587
  have has_matrix_derivative_at_ratio : S.wei_121 (loc_100 c) ≤ S.wei_121 4 * max (S.wei_121 (c 0)) (S.wei_121 (c 1)) ^ 8 :=
    (discrepancy_le_iff_statistic_le S.wei_121 c hc0).mp hle_126
  have h_loc_3875 : S.wei_121 (c 0) = S.wei_121 (c 1) := valuation_pair_eq_of_statistic_le S.wei_121 c hc0 hlo_139 has_matrix_derivative_at_ratio
  have h_le_5240 : S.wei_121 (loc_100 c / (4 * c 1 ^ 8)) ≤ 1 := by
    rw [h_loc_89]; rw [h_loc_3875, max_self] at has_matrix_derivative_at_ratio; exact has_matrix_derivative_at_ratio
  have h_le_4618 := four_entry_max_formula S.wei_121 c
  have first_period_eq : 0 < max (S.wei_121 (c 0)) (S.wei_121 (c 1)) :=
    lt_max_of_lt_left (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 0)))
  have h_lt_738 : S.wei_121 (loc_100 c) < max (S.wei_121 (c 0)) (S.wei_121 (c 1)) ^ 8 := by
    refine has_matrix_derivative_at_ratio.trans_lt ?_
    calc S.wei_121 4 * max (S.wei_121 (c 0)) (S.wei_121 (c 1)) ^ 8
        < 1 * max (S.wei_121 (c 0)) (S.wei_121 (c 1)) ^ 8 := mul_lt_mul_of_pos_right hlo_139 (pow_pos first_period_eq 8)
      _ = _ := one_mul _
  have dimension_eq : ∀ d, S.w d (c 2) = S.w d (c 3) ∧ S.w d (c 1) ≤ S.w d (c 3) ∧
      S.w d (c 0) ≤ S.w d (c 3) := by
    by_cases hA : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) < n746359 S.wei_121 c
    · rw [h_le_4618] at hA
      have hlt : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) < max (S.wei_121 (c 2)) (S.wei_121 (c 3)) := by
        rcases lt_max_iff.mp hA with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      have h_mem_1088 : S.wei_121 (c 2) = S.wei_121 (c 3) := equal_values_of_close_eighth_powers S.wei_121 (c 2) (c 3) (by
        rw [← h_loc_18397]; exact h_lt_738.trans (pow_lt_pow_left₀ hlt zero_le' (by norm_num)))
      rw [h_mem_1088, max_self] at hlt
      have h_loc_11285 : 0 < S.wei_121 (c 3) := lt_of_le_of_lt zero_le' hlt
      have tendsto_inv_pow_at_top_zero : S.wei_121 (c 0 / c 3) < 1 := by
        rw [map_div₀, div_lt_one₀ h_loc_11285]; exact (le_max_left _ _).trans_lt hlt
      have r1 : S.wei_121 (c 1 / c 3) < 1 := by
        rw [map_div₀, div_lt_one₀ h_loc_11285]; exact (le_max_right _ _).trans_lt hlt
      intro d
      have h_loc_16653 : 0 < S.w d (c 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 3))
      have d0 := directional_lt_one S tendsto_inv_pow_at_top_zero d
      have d1 := directional_lt_one S r1 d
      rw [map_div₀, div_lt_one₀ h_loc_16653] at d0 d1
      have hb : S.w d (c 2 ^ 8 - c 3 ^ 8) < max (S.w d (c 2)) (S.w d (c 3)) ^ 8 := by
        rw [← h_loc_18397]
        calc S.w d (loc_100 c) ≤ max (S.w d (c 0 ^ 8)) (S.w d (c 1 ^ 8)) := Valuation.map_sub _ _ _
          _ < S.w d (c 3) ^ 8 := by
            rw [map_pow, map_pow]
            exact max_lt (pow_lt_pow_left₀ d0 zero_le' (by norm_num))
              (pow_lt_pow_left₀ d1 zero_le' (by norm_num))
          _ ≤ _ := pow_le_pow_left₀ zero_le' (le_max_right _ _) 8
      exact ⟨equal_values_of_close_eighth_powers (S.w d) _ _ hb, d1.le, d0.le⟩
    · have h_loc_4851 : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) = n746359 S.wei_121 c :=
        le_antisymm (by rw [h_le_4618]; exact le_max_left _ _) (not_lt.mp hA)
      have h_ne_zero_558 : 0 < n746359 S.wei_121 c := h_loc_4851 ▸ first_period_eq
      have h_loc_7207 : ¬ e721402 S.wei_121 c < 1 := by unfold e721402; rw [div_lt_one₀ h_ne_zero_558]; exact hA
      have h_loc_13567 := hR
      unfold measure_regular_on at h_loc_13567
      rw [if_neg h_loc_7207] at h_loc_13567
      have hac := h_loc_13567.1
      rw [(half_turn_invariants D S.wei_121 c).2.2.2, div_eq_one_iff_eq h_ne_zero_558.ne'] at hac
      have h_mem_1088 : S.wei_121 (c 2) = S.wei_121 (c 3) := equal_values_of_close_eighth_powers S.wei_121 (c 2) (c 3) (by
        rw [← h_loc_18397, hac, ← h_loc_4851]; exact h_lt_738)
      have h_loc_22195 : ∀ k, S.wei_121 (c k) = n746359 S.wei_121 c := by
        intro k
        rw [h_loc_3875, max_self] at h_loc_4851
        rw [h_mem_1088, max_self] at hac
        fin_cases k
        · exact h_loc_3875.trans h_loc_4851
        · exact h_loc_4851
        · exact h_mem_1088.trans hac
        · exact hac
      obtain ⟨-, polynomial_span_condition_holds, h_lt_65, -⟩ := transformed_valuation_same_range D S.wei_121 a hz' hDz (i, s)
      rw [← h_arg_12545] at polynomial_span_condition_holds h_lt_65
      have ha : ∀ k, S.wei_121 (a k) = n746359 S.wei_121 a := by
        intro k; obtain ⟨k', hk'⟩ := polynomial_span_condition_holds k; rw [hk', h_loc_22195, h_lt_65]
      have h_loc_6271 := hM
      unfold TranslatedFrame at h_loc_6271
      push_neg at h_loc_6271
      intro d
      have hj : ∀ j, S.w d (a j) = S.w d (a 0) := by
        intro j
        obtain ⟨k, hk⟩ := h_loc_6271 0 j (ha 0)
        have ha0 : S.wei_121 (a 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 0)
        have hq : S.wei_121 (a j / a 0) = 1 := by
          rw [map_div₀, ha j, ← ha 0]; exact div_self ha0
        have val_151 : S.wei_121 (algebraMap K F k) = 1 := by
          rw [← hq]
          exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, hq]; exact hk)
        have entry_bound_and_exists_pullback : S.w d (algebraMap K F k) = 1 := by rw [weight_algebra_map_1 S d k, val_151]
        have hd := directional_lt_one S hk d
        have e : S.w d (a j / a 0) = 1 := by
          rw [← entry_bound_and_exists_pullback]; exact Valuation.map_eq_of_sub_lt _ (by rw [entry_bound_and_exists_pullback]; exact hd)
        rwa [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hs.ne 0))] at e
      obtain ⟨hw1, -, -, -⟩ := transformed_valuation_same_range D (S.w d) a hz' hDz (i, s)
      rw [← h_arg_12545] at hw1
      have hcd : ∀ k, S.w d (c k) = S.w d (a 0) := by
        intro k; obtain ⟨k', hk'⟩ := hw1 k; rw [hk', hj]
      exact ⟨(hcd 2).trans (hcd 3).symm, ((hcd 1).trans (hcd 3).symm).le,
        ((hcd 0).trans (hcd 3).symm).le⟩
  have h_loc_3471 : ∀ d, S.w d (loc_100 c / (4 * c 1 ^ 8)) ≤ 1 →
      X ^ 2 ≤ p531163 D (S.w d) c ∧ p531163 D (S.w d) c ≤ valuation_parameter_1 D (S.w d) (S.δ d) a ζ ∧
      (X ^ 2 = p531163 D (S.w d) c → X = S.w d 2 * (f670928 D (S.w d) c * e721402 (S.w d) c) ^ 2 *
        (S.w d (loc_100 c) / (S.w d 2 ^ 2 * S.w d (c 1) ^ 8))) ∧
      scaled_from_cols_weight_le (S.w d) c = e721402 (S.w d) c := by
    intro d hle
    obtain ⟨h_loc_22253, f1, pair_eq_code_of_equality⟩ := dimension_eq d
    have hb := (h_loc_89 (S.w d)).mp hle
    have h_loc_2831 := four_lt_one_of_two_lt_one (S.w d) (directional_valuation_two_lt_one_1 S d)
    have eq_zero_or_one_2 : S.w d (c 0) = S.w d (c 1) := valuation_pair_eq_of_statistic_le (S.w d) c hc0 h_loc_2831
      (hb.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le' (le_max_right _ _) 8) _))
    obtain ⟨hnA, hem, aev_102, h_loc_10168, heq2⟩ :=
      balanced_minor_nonzero_estimate D (S.w d) c hc0 h_loc_7101 hbe mat_106 eq_zero_or_one_2 h_loc_22253 f1 hb
    rw [hE d] at h_loc_10168 heq2
    refine ⟨h_loc_10168, ?_, heq2, by rw [aev_102, hem]⟩
    obtain ⟨s', hR'⟩ : ∃ s', measure_regular_on D (S.w d) (S.δ d) (exi_103 a ζ (i, s')) :=
      ((h_loc_21030 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
    have hx := ((directional_choice_estimate h_le_3895 S a ζ hz' hs d (i, s')).2 hR').1
    have hz2 : p531163 D (S.w d) (exi_103 a ζ (i, s')) ≤ valuation_parameter_1 D (S.w d) (S.δ d) a ζ := by
      rw [hx]; unfold distinguished_value_1; exact le_max_of_le_left (le_max_right _ _)
    by_cases hss : s' = s
    · rw [hss] at hz2; exact hz2
    · rw [oscillation_flip_eq_scale a ζ i s s' hss, ← h_arg_12545] at hR' hz2
      obtain ⟨hA', h_le_3187, -, h_loc_3235⟩ := half_turn_invariants D (S.w d) c
      have h_loc_7207 : e721402 (S.w d) (exi_116 c) = 1 := by
        rw [h_loc_3235, hnA, h_loc_22253, max_self, div_self ((Valuation.ne_zero_iff _).mpr (hc0 3))]
      unfold measure_regular_on at hR'
      rw [if_neg (by rw [h_loc_7207]; exact lt_irrefl 1)] at hR'
      have hcc : exi_116 (exi_116 c) = c := by funext k; fin_cases k <;> rfl
      have h_loc_22670 : e721402 (S.w d) c = 1 := by rw [← hcc]; exact hR'.1
      have hp : p531163 D (S.w d) (exi_116 c) = p531163 D (S.w d) c := by
        unfold p531163 o097893; rw [h_le_3187, hA', h_loc_12263, h_loc_7207, h_loc_22670]
      rw [hp] at hz2; exact hz2
  have eva_108 : loc_100 c / (4 * c 1 ^ 8) ≠ 0 :=
    div_ne_zero hbe (mul_ne_zero h_loc_20078 (pow_ne_zero _ (hc0 1)))
  have szp_100 : ∀ d, S.w d (loc_100 c / (4 * c 1 ^ 8)) ≤ 1 := by
    rcases h_le_5240.lt_or_eq with hlt | heq
    · exact fun d => (directional_lt_one S hlt d).le
    · have hnd : ∀ d, S.w d (loc_100 c / (4 * c 1 ^ 8)) ≠ 0 :=
        fun d => (Valuation.ne_zero_iff _).mpr eva_108
      have h_loc_18405 : S.wei_121 (loc_100 c / (4 * c 1 ^ 8)) ≠ 0 := (Valuation.ne_zero_iff _).mpr eva_108
      have finite_criterion_of_specialization : ∀ d, sum_109 (S.w d (loc_100 c / (4 * c 1 ^ 8))) ≤ 0 := by
        intro d
        by_contra hpos
        push_neg at hpos
        have hle : S.w d (loc_100 c / (4 * c 1 ^ 8)) ≤ 1 := by
          rw [← heq]
          exact (valuation_le_iff_inv_mul_mem_comap (hnd d) h_loc_18405 (S.size d _)).mpr (by rw [S.sum_compl_eq_zero_1]; exact hpos.le)
        obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := h_loc_3471 d hle
        have hx : valuation_parameter_1 D (S.w d) (S.δ d) a ζ = X ^ 2 := le_antisymm (ht.1.2.2.2 d) (p1.trans p2)
        have hY := projection_eq_of_bracket_eq_zero (le_antisymm p1 (p2.trans hx.le))
        have hT := h_loc_11725 d hx
        obtain ⟨-, -, -, h_loc_4543⟩ := transformed_valuation_same_range D (S.w d) a hz' hDz (i, s)
        rw [← h_arg_12545] at h_loc_4543
        have h_loc_17253 : scaled_from_cols_weight_le (S.w d) (pro_100 ζ i a) = scaled_from_cols_weight_le (S.w d) c :=
          (block_height_transform D (S.w d) (pro_100 ζ i a) s).symm
        rw [h_loc_17253, ← h_loc_4543, transpose_mul_form_eq_form_mul, mul_comm] at hT
        have h_loc_24953 : S.w d 4 = S.w d 2 ^ 2 := by rw [← map_pow]; norm_num
        have h_loc_7383 : S.w d (loc_100 c / (4 * c 1 ^ 8)) =
            S.w d (loc_100 c) / (S.w d 2 ^ 2 * S.w d (c 1) ^ 8) := by
          rw [map_div₀, map_mul, map_pow, h_loc_24953]
        rw [← h_loc_7383] at hY
        have hX' := h_loc_24386
        rw [hY] at hX'
        have hA1 := left_ne_zero_of_mul hX'
        have hW := right_ne_zero_of_mul hX'
        have exists_norm_reduction := left_ne_zero_of_mul hA1
        have h_loc_25109 := right_ne_zero_of_mul hA1
        have h_le_7173 : f670928 D (S.w d) c * e721402 (S.w d) c ≠ 0 := fun h0 => h_loc_25109 (by rw [h0]; simp)
        have e := congrArg sum_109 hY
        rw [product_order_eq_add hA1 hW, product_order_eq_add exists_norm_reduction h_loc_25109,
          order_pow_4 h_le_7173] at e
        have ist_100 : sum_109 (S.w d 2) = 0 := by
          have h := S.const d 2
          rwa [map_ofNat] at h
        push_cast at e
        linarith
      have h_loc_8439 : ∀ d, sum_109 (S.w d (loc_100 c / (4 * c 1 ^ 8))) = 0 := by
        have hinv := directional_orders_zero S (loc_100 c / (4 * c 1 ^ 8))⁻¹ (fun d => by
          rw [map_inv₀, order_inv_8 (hnd d)]; linarith [finite_criterion_of_specialization d])
        intro d
        have h := hinv d
        rw [map_inv₀, order_inv_8 (hnd d)] at h
        linarith
      intro d
      exact (eq_limit_of_normalized_gap (hnd d) h_loc_18405 (S.size d _) (by rw [h_loc_8439 d, S.sum_compl_eq_zero_1])).trans_le h_le_5240
  intro d
  obtain ⟨p1, p2, -⟩ := h_loc_3471 d (szp_100 d)
  exact p1.trans p2

def lex_level_projection : ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    show toLex ((ofLex x).1 + (ofLex y).1, (0 : ℤ)) =
      toLex ((ofLex x).1, 0) + toLex ((ofLex y).1, 0)
    rfl

def value_group_end : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative lex_level_projection)

theorem real_projection_coe (x : Multiplicative (ℝ ×ₗ ℤ)) :
    value_group_end (x : Γ) = ((Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem value_group_projection_monotone : Monotone value_group_end := by
  intro x y h
  rcases eq_or_ne x 0 with hx | hx
  · rw [hx, map_zero]; exact zero_le
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [real_projection_coe, real_projection_coe, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [WithZero.coe_le_coe] at h
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  rw [Prod.Lex.toLex_le_toLex]
  rcases h1.lt_or_eq with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_rfl⟩

theorem log_project (γ : Γ) : eta_100 (value_group_end γ) = eta_100 γ := by
  rcases eq_or_ne γ 0 with h | h
  · rw [h, map_zero]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [real_projection_coe]
  simp [eta_100]

theorem projection_eq_of_level_eq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ = eta_100 γ') :
    value_group_end γ = value_group_end γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  rw [real_projection_coe, real_projection_coe, hl]

theorem value_lt_of_log_lt_1 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ < eta_100 γ') :
    γ < γ' := by
  rw [eq_of_power_series_of_neg_coeff_zero h, eq_of_power_series_of_neg_coeff_zero h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem coordinates_of_one : eta_100 (1 : Γ) = 0 ∧ sum_109 (1 : Γ) = 0 := by
  constructor <;> simp [eta_100, sum_109] <;> rfl

theorem height_map_3 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    n746359 (v.map value_group_end value_group_projection_monotone) b = value_group_end (n746359 v b) := by
  unfold n746359
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ value_group_projection_monotone (map_zero _)]
  rfl

theorem scaled_height_map {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    scaled_from_cols_weight_le (v.map value_group_end value_group_projection_monotone) b = value_group_end (scaled_from_cols_weight_le v b) := by
  unfold scaled_from_cols_weight_le
  rw [map_div₀, value_group_projection_monotone.map_min, value_group_projection_monotone.map_max,
    value_group_projection_monotone.map_max, height_map_3]
  rfl

theorem derivative_height_map {K F : Type} [Field F] [Field K] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (b : Fin 4 → F) :
    f670928 D (v.map value_group_end value_group_projection_monotone) b = value_group_end (f670928 D v b) := by
  unfold f670928
  rw [map_div₀, map_pow, height_map_3,
    Finset.apply_sup_eq_sup_comp_of_linearOrder _ value_group_projection_monotone (map_zero _)]
  rfl

theorem directional_valuation_map_eq_base_map {p : ℕ} {K F : Type} [Field F] [Field K] [Algebra K F]
    {D : Derivation K F F}
    (S : DirectionalValuationData p K F D) (d : S.Dir) :
    (S.w d).map value_group_end value_group_projection_monotone =
      S.wei_121.map value_group_end value_group_projection_monotone := by
  refine Valuation.ext fun x => ?_
  rw [Valuation.map_apply, Valuation.map_apply]
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  exact projection_eq_of_level_eq ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hx)
    (S.size d x)

theorem directional_lt_one_of_base_lt_one_1 {p : ℕ} {K F : Type} [Field F] [Field K] [Algebra K F]
    {D : Derivation K F F}
    (S : DirectionalValuationData p K F D) (d : S.Dir) (x : F) (h : S.wei_121 x < 1) : S.w d x < 1 := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  have h0 : S.wei_121 x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hd : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hl : eta_100 (S.wei_121 x) < 0 := by
    by_contra hc
    replace hc := not_lt.mp hc
    rcases hc.lt_or_eq with hc | hc
    · have := value_lt_of_log_lt_1 one_ne_zero h0 (coordinates_of_one.1 ▸ hc)
      exact absurd h (not_lt.mpr this.le)
    · have := (valuation_le_iff_inv_mul_mem_comap one_ne_zero h0 (coordinates_of_one.1.trans hc)).mpr
        (by rw [S.sum_compl_eq_zero_1, coordinates_of_one.2])
      exact absurd h (not_lt.mpr this)
  exact value_lt_of_log_lt_1 hd one_ne_zero
    (by rw [S.size, coordinates_of_one.1]; exact hl)

theorem valuation_octic_root_neg_one {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1) :
    v ζ = 1 := by
  have h_loc_9582 : v ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v ζ) 1 with h | h | h
  · exact absurd h_loc_9582 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h_loc_9582 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem tuple_max_eq_pairwise_max {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    n746359 v b = max (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) := by
  unfold n746359
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
  simp [Finset.sup_insert, max_assoc]

theorem max_value_projective_transform {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1)
    (i : Fin 3)
    (a : Fin 4 → F) : n746359 v (pro_100 ζ i a) = n746359 v a := by
  have hu := valuation_octic_root_neg_one v ζ hz
  rw [tuple_max_eq_pairwise_max, tuple_max_eq_pairwise_max]
  fin_cases i <;> simp [pro_100, hu] <;> simp only [max_comm, max_left_comm]

theorem block_height_eq_normalized_product {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    scaled_from_cols_weight_le v b = max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3)) / n746359 v b ^ 2 := by
  unfold scaled_from_cols_weight_le
  rw [tuple_max_eq_pairwise_max]
  set x := max (v (b 0)) (v (b 1))
  set y := max (v (b 2)) (v (b 3))
  rcases eq_or_ne (max x y) 0 with h0 | h0
  · have hx : x = 0 := le_antisymm (h0 ▸ le_max_left x y) zero_le
    have hy : y = 0 := le_antisymm (h0 ▸ le_max_right x y) zero_le
    simp [hx, hy]
  rw [← min_mul_max x y, sq, ← div_div, mul_div_assoc, div_self h0, mul_one]

theorem directional_block_height_estimate (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (int_109 : value_group_condition D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X)
    (hF : ¬ Full_1 D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X) (s : Bool)
    (hR : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)))
    (h2 : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : valuation_threshold D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 2 * X)
    (hA : (o153732 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) < e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.wei_121 (valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2) (hle_126 : o097893 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ≤ S.wei_121 4 * e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.wei_121 (generic_fiber_trdeg_formula D (exi_103 a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (generic_fiber_trdeg_formula D (exi_103 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivation_expression_on_quadruple D (exi_103 a (algebraMap K F z) (i, s))) ≤ S.wei_121 2 * X ∧
      S.w d (four_coordinate_derivation_ratio D (exi_103 a (algebraMap K F z) (i, s))) ≤ S.wei_121 2 * X ∧
      (e721402 (S.w d) (exi_103 a (algebraMap K F z) (i, s)) < 1 → S.w d (derivation_expression_on_quadruple D (exi_103 a (algebraMap K F z) (i, s))) < S.wei_121 2 * X) ∧
      (e721402 (S.w d) (exi_116 (exi_103 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (four_coordinate_derivation_ratio D (exi_103 a (algebraMap K F z) (i, s))) < S.wei_121 2 * X))
    (hM : ¬ TranslatedFrame S a)
    (h_loc_11725 : ∀ d, valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 →
      0 ≤ sum_109 (scaled_from_cols_weight_le (S.w d) (pro_100 (algebraMap K F z) i a) * f670928 D (S.w d) a))
    (hx : ∀ d, valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2) :
    ∀ d, sum_109 (scaled_from_cols_weight_le (S.w d) (pro_100 (algebraMap K F z) i a) * f670928 D (S.w d) a) = 0 := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  set b := pro_100 (algebraMap K F z) i a with h_arg_12842
  have qua_113 : Com_101 D b := by
    have := (h_le_3895 K F D S.wei_121 S.δ0 a (algebraMap K F z) S.small S.mul_vec_projection hz' hs (i, false)).1
    simpa [exi_103, max_101] using this
  have hnA : ∀ v : Valuation F Γ, n746359 v b = n746359 v a := fun v =>
    max_value_projective_transform v _ hz' i a
  obtain ⟨i0, -, mul_vec_mem_kernel⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.wei_121 (a k))
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
  obtain ⟨j, hj0, hj⟩ : ∃ j, S.wei_121 (b j) = max (S.wei_121 (b 0)) (S.wei_121 (b 1)) ∧
      ∀ v : Valuation F Γ, v (b j) ≤ max (v (b 0)) (v (b 1)) := by
    rcases le_total (S.wei_121 (b 0)) (S.wei_121 (b 1)) with h | h
    · exact ⟨1, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨0, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  obtain ⟨k, matrix_comparison_of_local_data, hk⟩ : ∃ k, S.wei_121 (b k) = max (S.wei_121 (b 2)) (S.wei_121 (b 3)) ∧
      ∀ v : Valuation F Γ, v (b k) ≤ max (v (b 2)) (v (b 3)) := by
    rcases le_total (S.wei_121 (b 2)) (S.wei_121 (b 3)) with h | h
    · exact ⟨3, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨2, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  have h_loc_14898 : ∀ d, n746359 (S.w d) a = S.w d (a i0) := by
    intro d
    refine le_antisymm (Finset.sup_le fun l _ => ?_) (Finset.le_sup (f := fun k => S.w d (a k))
      (Finset.mem_univ i0))
    have eva_108 : a i0 ≠ 0 := hs.ne i0
    obtain ⟨κ, hκ⟩ : ∃ κ : K, S.wei_121 (a l / a i0 - algebraMap K F κ) < 1 := by
      by_contra hc
      exact hM ⟨i0, l, mul_vec_mem_kernel.symm, fun c h => hc ⟨c, h⟩⟩
    have hy0 : S.wei_121 (a l / a i0) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr eva_108)),
        ← mul_vec_mem_kernel]
      exact Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ l)
    have h_loc_8506 : S.wei_121 (algebraMap K F κ) ≤ 1 := by
      have e : algebraMap K F κ = a l / a i0 - (a l / a i0 - algebraMap K F κ) := by ring
      rw [e]
      exact le_trans (Valuation.map_sub _ _ _) (max_le hy0 hκ.le)
    have h_loc_14963 : S.w d (a l / a i0) ≤ 1 := by
      have e : a l / a i0 = (a l / a i0 - algebraMap K F κ) + algebraMap K F κ := by ring
      rw [e]
      exact le_trans (Valuation.map_add _ _ _)
        (max_le (directional_lt_one_of_base_lt_one_1 S d _ hκ).le (by rw [weight_algebra_map_1 S d κ]; exact h_loc_8506))
    have e : a l = a l / a i0 * a i0 := (div_mul_cancel₀ _ eva_108).symm
    show S.w d (a l) ≤ S.w d (a i0)
    rw [e, map_mul]
    exact mul_le_of_le_one_left' h_loc_14963
  have form_nonneg_of_mem : n746359 S.wei_121 a = S.wei_121 (a i0) := mul_vec_mem_kernel
  have h_ne_zero_95 : exi_101 D a q.1 q.2 ≠ 0 := by
    have h1 : S.wei_121 (exi_101 D a 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.mat_109 0 1 (by decide))
    have h2 : S.wei_121 (exi_101 D a 0 1) ≤ S.wei_121 (exi_101 D a q.1 q.2) := by
      rw [← hq]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
        (Finset.mem_univ ((0, 1) : Fin 4 × Fin 4))
    intro h
    rw [h, map_zero] at h2
    exact h1 (le_antisymm h2 zero_le)
  set g := b j * b k * exi_101 D a q.1 q.2 / a i0 ^ 4 with h_arg_11927
  have hgne : g ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (qua_113.ne j) (qua_113.ne k)) h_ne_zero_95) (pow_ne_zero _ (hs.ne i0))
  have hP : ∀ v : Valuation F Γ, n746359 v a = v (a i0) →
      scaled_from_cols_weight_le v b * f670928 D v a = max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3)) *
        (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (exi_101 D a q.1 q.2)) / v (a i0) ^ 4 := by
    intro v wed_100
    rw [block_height_eq_normalized_product, f670928, hnA, wed_100, div_mul_div_comm, ← pow_add]
  have hg : ∀ v : Valuation F Γ,
      v g = v (b j) * v (b k) * v (exi_101 D a q.1 q.2) / v (a i0) ^ 4 := by
    intro v
    simp only [h_arg_11927, map_div₀, map_mul, map_pow]
  have hg0 : S.wei_121 g = scaled_from_cols_weight_le S.wei_121 b * f670928 D S.wei_121 a := by
    rw [hP S.wei_121 form_nonneg_of_mem, hg, hj0, matrix_comparison_of_local_data, hq]
  have hgd : ∀ d, S.w d g ≤ scaled_from_cols_weight_le (S.w d) b * f670928 D (S.w d) a := by
    intro d
    rw [hP (S.w d) (h_loc_14898 d), hg]
    apply div_le_div_of_nonneg_right _ zero_le
    exact mul_le_mul' (mul_le_mul' (hj _) (hk _))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (exi_101 D a q.1 q.2)) (Finset.mem_univ q))
  have hlg : ∀ d, eta_100 (scaled_from_cols_weight_le (S.w d) b * f670928 D (S.w d) a) = eta_100 (S.w d g) := by
    intro d
    have hfl : value_group_end (scaled_from_cols_weight_le (S.w d) b * f670928 D (S.w d) a) =
        value_group_end (scaled_from_cols_weight_le S.wei_121 b * f670928 D S.wei_121 a) := by
      rw [map_mul, map_mul, ← scaled_height_map, ← scaled_height_map, ← derivative_height_map,
        ← derivative_height_map, directional_valuation_map_eq_base_map]
    calc eta_100 (scaled_from_cols_weight_le (S.w d) b * f670928 D (S.w d) a)
        = eta_100 (value_group_end (scaled_from_cols_weight_le (S.w d) b * f670928 D (S.w d) a)) := (log_project _).symm
      _ = eta_100 (value_group_end (scaled_from_cols_weight_le S.wei_121 b * f670928 D S.wei_121 a)) := by rw [hfl]
      _ = eta_100 (S.wei_121 g) := by rw [log_project, hg0]
      _ = eta_100 (S.w d g) := (S.size d g).symm
  have finite_criterion_of_specialization : ∀ d, sum_109 (scaled_from_cols_weight_le (S.w d) b * f670928 D (S.w d) a) ≤ sum_109 (S.w d g) := by
    intro d
    have h_loc_7995 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hgne
    have h_loc_13041 : scaled_from_cols_weight_le (S.w d) b * f670928 D (S.w d) a ≠ 0 := fun h =>
      h_loc_7995 (le_antisymm (h ▸ hgd d) zero_le)
    exact (valuation_le_iff_inv_mul_mem_comap h_loc_7995 h_loc_13041 (hlg d).symm).mp (hgd d)
  have hnn : ∀ d, 0 ≤ sum_109 (S.w d g) := fun d => le_trans (h_loc_11725 d (hx d)) (finite_criterion_of_specialization d)
  intro d
  exact le_antisymm (directional_orders_zero S g hnn d ▸ finite_criterion_of_specialization d) (h_loc_11725 d (hx d))

end fermionic_vacuum_relations

theorem fermionic_vacuum_relations : FermionicVacuumRelations box_directional_vanishing_condition := by
  intro lattice_period_condition_holds h_le_3895 h_loc_21030 K F _ _ _ _ _ D S a z X hz hs ht i int_109 hF
  obtain ⟨s, hR, h2, hN⟩ := id int_109
  have hA := fermionic_vacuum_relations.directional_valuation_bound lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht i int_109 hF s hR h2 hN
  have hB := fermionic_vacuum_relations.twisted_coordinates_estimate lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht i int_109 hF s hR h2 hN
  have hpos := fermionic_vacuum_relations.differential_square_estimate D S.wei_121 S.δ0 _ X h2 hA hB.1 hB.2
  have hle_126 := fermionic_vacuum_relations.directional_valuation_of_correspondence lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht i int_109 hF s hR h2 hN hA hB hpos
  have hS0 := fermionic_vacuum_relations.directional_twist_bound_1 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht i int_109 hF s hR h2 hN hpos hle_126
  have hreg := (lt_or_eq_of_le hle_126).elim
    (fun hlt => fermionic_vacuum_relations.directional_fiber_scale_bound lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht i int_109 hF s hR h2 hN hA hB hpos hle_126 hS0 hlt)
    (fun heq => fermionic_vacuum_relations.directional_valuation_comparison_1 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht i int_109 hF s hR h2 hN hA hB hpos hle_126 hS0 heq)
  have hM := fermionic_vacuum_relations.directional_coordinate_estimate lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht i int_109 hF s hR h2 hN hA hB hpos hle_126 hS0 hreg
  refine ⟨hM, fermionic_vacuum_relations.not_exceptional_in_all_directions lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht i int_109 hF s hR h2 hN, fun h_loc_11725 => ?_⟩
  have hx : ∀ d, valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 := fun d =>
    le_antisymm (ht.1.2.2.2 d)
      (fermionic_vacuum_relations.directional_minor_estimate lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht i int_109 hF s hR h2 hN hA hB hpos hle_126 hS0 hreg hM h_loc_11725 d)
  exact fun d => ⟨hx d,
    fermionic_vacuum_relations.directional_block_height_estimate lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht i int_109 hF s hR h2 hN hA hB hpos hle_126 hS0 hreg hM h_loc_11725 hx d⟩

end w_arith.ExtValProp

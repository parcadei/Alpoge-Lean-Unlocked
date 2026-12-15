module
public import P.AuxiliaryRelationPolynomial_M00268
public import P.MulHeightAlgebraMapEqPowFinrank_M50812

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField Height Module Polynomial

private lemma log_height_one_pair_1 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]

private lemma log_height_algebra_map_eq_finrank_mul {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (z : K) :
    logHeight₁ (algebraMap K F z) = finrank K F * logHeight₁ z := by
  have weierstrass_root_parameters : (fun i => algebraMap K F (![z, 1] i)) = ![algebraMap K F z, 1] := by
    funext i
    fin_cases i <;> simp
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, mulHeight₁_eq_mulHeight,
    mulHeight₁_eq_mulHeight, ← weierstrass_root_parameters, w_arith.Roth_1.Subspace_1.mul_height_algebra_map_eq_pow_finrank_1, Real.log_pow]

private lemma log_abs_norm_le_log_height {K : Type} [Field K] [NumberField K] {x : K}
    (hx : x ≠ 0) : Real.log |(Algebra.norm ℚ x : ℝ)| ≤ logHeight₁ x := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, NumberField.logHeight₁_eq,
    Real.log_prod (fun w _ => pow_ne_zero _ ((_root_.map_ne_zero _).mpr hx))]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v x) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun w _ => ?_) hfin
  rw [Real.log_pow, Real.posLog_apply]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)

private lemma log_height_rat_int {m : ℤ} (hm : m ≠ 0) :
    logHeight₁ (m : ℚ) = Real.log |(m : ℝ)| := by
  rw [Rat.logHeight₁_eq_log_max]
  have h1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
  simp only [Rat.num_intCast, Rat.den_intCast, max_eq_left h1]
  rw [Nat.cast_natAbs, Int.cast_abs]

private lemma log_height_norm_le {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight₁ (Algebra.norm ℚ x) ≤ (2 * finrank ℚ K + 1) * logHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [logHeight₁_zero]
  obtain ⟨n, hn, hnle, hint⟩ := exists_nat_le_mulHeight₁ x
  have : NeZero n := ⟨hn⟩
  set N := finrank ℚ K
  set q := Algebra.norm ℚ x with h_arg_1052
  have hq : q ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  let h_loc_2860 : 𝓞 K := ⟨(n : K) * x, hint⟩
  set m := Algebra.norm ℤ h_loc_2860
  have hm : (m : ℚ) = (n : ℚ) ^ N * q := by
    have h1 : ((Algebra.norm ℤ h_loc_2860 : ℤ) : ℚ) = Algebra.norm ℚ ((n : K) * x) :=
      Algebra.coe_norm_int h_loc_2860
    rw [h1, map_mul, show (n : K) = algebraMap ℚ K (n : ℚ) by simp, Algebra.norm_algebraMap]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hm
    exact hq ((mul_eq_zero.mp hm.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hn)))
  have hsplit : q = ((n : ℚ) ^ N)⁻¹ * (m : ℚ) := by
    rw [hm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hn)), one_mul]
  have h_loc_23855 : |(m : ℝ)| = (n : ℝ) ^ N * |(q : ℝ)| := by
    have : (m : ℝ) = (n : ℝ) ^ N * (q : ℝ) := by exact_mod_cast hm
    rw [this, abs_mul, abs_of_pos (pow_pos hnpos _)]
  have h_monic_15 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have h_le_4430 : Real.log |(m : ℝ)| = N * Real.log n + Real.log |(q : ℝ)| := by
    rw [h_loc_23855, Real.log_mul (pow_ne_zero _ hnpos.ne') (abs_ne_zero.mpr h_monic_15), Real.log_pow]
  have h_le_4945 : Real.log n ≤ logHeight₁ x :=
    Real.log_le_log hnpos hnle
  have hq' : Real.log |(q : ℝ)| ≤ logHeight₁ x := log_abs_norm_le_log_height hx
  have h0 : 0 ≤ logHeight₁ x := zero_le_logHeight₁ x
  calc logHeight₁ q ≤ logHeight₁ (((n : ℚ) ^ N)⁻¹) + logHeight₁ (m : ℚ) := by
        rw [hsplit]; exact logHeight₁_mul_le _ _
    _ = N * Real.log n + (N * Real.log n + Real.log |(q : ℝ)|) := by
        rw [logHeight₁_inv, logHeight₁_pow, Rat.logHeight₁_natCast, log_height_rat_int hm0, h_le_4430]
    _ ≤ (2 * N + 1) * logHeight₁ x := by
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left h_le_4945 hN]

private def relative_field_degree_height_bound (d : ℕ) (C : ℝ) : ℝ :=
  (d + 1) * (d * (C + Real.log (d + 1)) + d) + d * Real.log (d + 1)

private lemma generator_log_norm_bound {K : Type} [Field K] [NumberField K] {d : ℕ}
    (hd : finrank ℚ K ≤ d) {C : ℝ} (hC : 0 ≤ C) (θ : K)
    (hcoeff : ∀ k, logHeight₁ ((minpoly ℚ θ).coeff k) ≤ C * (logHeight₁ θ + 1)) :
    logHeight₁ (aeval θ (derivative (minpoly ℚ θ))) ≤
      relative_field_degree_height_bound d C * (logHeight₁ θ + 1) := by
  set p := minpoly ℚ θ
  set h := logHeight₁ θ
  have h0 : 0 ≤ h := zero_le_logHeight₁ θ
  have exists_weighted_homogeneous_monic_relation : p.natDegree ≤ d := (minpoly.natDegree_le θ).trans hd
  have h_le_2070 : p.derivative.natDegree ≤ d := (natDegree_derivative_le p).trans (by omega)
  set s := Finset.range (p.derivative.natDegree + 1)
  have hs : s.card ≤ d + 1 := by simp only [s, Finset.card_range]; omega
  have hs1 : 1 ≤ s.card := by simp [s]
  have h_loc_12726 : 0 ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
  have h_loc_23497 : Real.log s.card ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast hs1) (by exact_mod_cast hs)
  have hdR : (finrank ℚ K : ℝ) ≤ d := by exact_mod_cast hd
  have h_loc_5629 : ∀ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) ≤
      (d * (C + Real.log (d + 1)) + d) * (h + 1) := by
    intro k hk
    have hk' : k ≤ d := by simp only [s, Finset.mem_range] at hk; omega
    have h_loc_23798 : (k : ℝ) ≤ d := by exact_mod_cast hk'
    have hc : logHeight₁ (p.derivative.coeff k) ≤ C * (h + 1) + Real.log (d + 1) := by
      rw [coeff_derivative]
      have log_height_nat_cast_le_finrank_mul : logHeight₁ ((k : ℚ) + 1) = Real.log ((k : ℝ) + 1) := by
        have := Rat.logHeight₁_natCast (k + 1)
        push_cast at this
        exact this
      calc logHeight₁ (p.coeff (k + 1) * ((k : ℚ) + 1))
          ≤ logHeight₁ (p.coeff (k + 1)) + logHeight₁ ((k : ℚ) + 1) := logHeight₁_mul_le _ _
        _ ≤ C * (h + 1) + Real.log (d + 1) := by
          rw [log_height_nat_cast_le_finrank_mul]
          gcongr
          exact hcoeff _
    have hc0 : 0 ≤ logHeight₁ (p.derivative.coeff k) := zero_le_logHeight₁ _
    rw [Algebra.smul_def]
    calc logHeight₁ (algebraMap ℚ K (p.derivative.coeff k) * θ ^ k)
        ≤ logHeight₁ (algebraMap ℚ K (p.derivative.coeff k)) + logHeight₁ (θ ^ k) :=
          logHeight₁_mul_le _ _
      _ = finrank ℚ K * logHeight₁ (p.derivative.coeff k) + k * h := by
          rw [log_height_algebra_map_eq_finrank_mul, logHeight₁_pow]
      _ ≤ d * (C * (h + 1) + Real.log (d + 1)) + d * h := by
          gcongr
      _ ≤ (d * (C + Real.log (d + 1)) + d) * (h + 1) := by
          have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := d.cast_nonneg
          nlinarith [mul_nonneg has_matrix_derivative_at_ratio h_loc_12726, mul_nonneg (mul_nonneg has_matrix_derivative_at_ratio h_loc_12726) h0]
  have hsum : ∑ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) ≤
      s.card * ((d * (C + Real.log (d + 1)) + d) * (h + 1)) := by
    have := Finset.sum_le_card_nsmul s _ _ h_loc_5629
    simpa [nsmul_eq_mul] using this
  have hB0 : 0 ≤ (d * (C + Real.log (d + 1)) + d) * (h + 1) := by positivity
  calc logHeight₁ (aeval θ p.derivative)
      = logHeight₁ (∑ k ∈ s, p.derivative.coeff k • θ ^ k) := by rw [aeval_eq_sum_range]
    _ ≤ totalWeight K * Real.log s.card + ∑ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) :=
        logHeight₁_sum_le _ _
    _ ≤ d * Real.log (d + 1) + (d + 1) * ((d * (C + Real.log (d + 1)) + d) * (h + 1)) := by
        rw [totalWeight_eq_finrank]
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hB0)
    _ ≤ relative_field_degree_height_bound d C * (h + 1) := by
        unfold relative_field_degree_height_bound
        have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := d.cast_nonneg
        nlinarith [mul_nonneg (mul_nonneg has_matrix_derivative_at_ratio h_loc_12726) h0]

private lemma log_height_le_of_normalized_le {F : Type} [Field F] [NumberField F] {x : F} {Q : ℝ}
    (hx : logHeight ![(1 : F), x] / finrank ℚ F ≤ Q) : logHeight₁ x ≤ finrank ℚ F * Q := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [log_height_one_pair_1, div_le_iff₀ hF] at hx
  linarith

private lemma finrank_tower_bounds (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] :
    finrank ℚ L ≤ finrank ℚ L' ∧ finrank L L' ≤ finrank ℚ L' := by
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have h_lt_727 : 0 < finrank ℚ L := Module.finrank_pos
  have h_loc_24420 : 0 < finrank L L' := Module.finrank_pos
  rw [← Module.finrank_mul_finrank ℚ L L']
  exact ⟨Nat.le_mul_of_pos_right _ h_loc_24420, Nat.le_mul_of_pos_left _ h_lt_727⟩

private lemma log_height_extension_le {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {d : ℕ} (hd : finrank ℚ L' ≤ d) {Q : ℝ} (hQ : 0 ≤ Q) {x : L}
    (hx : logHeight ![(1 : L), x] / finrank ℚ L ≤ Q) :
    (finrank L L' : ℝ) * logHeight₁ x ≤ d * Q := by
  have h_loc_15443 : (finrank ℚ L : ℝ) * finrank L L' = finrank ℚ L' := by
    exact_mod_cast Module.finrank_mul_finrank ℚ L L'
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  calc (finrank L L' : ℝ) * logHeight₁ x ≤ finrank L L' * (finrank ℚ L * Q) := by
        gcongr; exact log_height_le_of_normalized_le hx
    _ = finrank ℚ L' * Q := by rw [← h_loc_15443]; ring
    _ ≤ d * Q := by gcongr

private lemma coefficient_specialization_bound {𝒞 : Cone} {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {g a d : ℕ} {C Q : ℝ} (hd : finrank ℚ L' ≤ d)
    (hQ : 0 ≤ Q) (E : WeightedCoefficientTable 𝒞 L L') {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hE : E.parameter_pair_specialization_condition g t y)
    (h_loc_3150 : logHeight ![(1 : L), E.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ Q)
    (hG : logHeight ![(1 : L'), E.G] / finrank ℚ L' ≤ Q)
    (hcoeff : ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ E.exists_rational_intertwiner_of_weight_vanishing).coeff k] ≤
      C * (logHeight ![(1 : L), E.exists_rational_intertwiner_of_weight_vanishing] + 1)) :
    E.weighted_coefficient_entry g a ≠ 0 ∧ logHeight₁ (E.weighted_coefficient_entry g a) ≤
      g * a * ((2 * d + 1) *
        (relative_field_degree_height_bound d (max C 0) * d * (Q + 1) + d * Q)) := by
  set B := relative_field_degree_height_bound d (max C 0)
  obtain ⟨h_le_6417, hrd⟩ := finrank_tower_bounds L L'
  have hB0 : 0 ≤ B := by
    have := le_max_right C 0
    have h_loc_12726 : 0 ≤ Real.log ((d : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    simp only [B, relative_field_degree_height_bound]
    positivity
  have h_loc_5654 : ∀ k, logHeight₁ ((minpoly ℚ E.exists_rational_intertwiner_of_weight_vanishing).coeff k) ≤
      max C 0 * (logHeight₁ E.exists_rational_intertwiner_of_weight_vanishing + 1) := by
    intro k
    have h1 := hcoeff k
    rw [log_height_one_pair_1, log_height_one_pair_1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith [zero_le_logHeight₁ E.exists_rational_intertwiner_of_weight_vanishing]))
  have hc := generator_log_norm_bound (h_le_6417.trans hd) (le_max_right _ _) E.exists_rational_intertwiner_of_weight_vanishing h_loc_5654
  set c := aeval E.exists_rational_intertwiner_of_weight_vanishing (derivative (minpoly ℚ E.exists_rational_intertwiner_of_weight_vanishing)) with h_arg_12545
  have hc0 : c ≠ 0 := (Algebra.IsSeparable.isSeparable ℚ E.exists_rational_intertwiner_of_weight_vanishing).aeval_derivative_ne_zero
    (minpoly.aeval ℚ E.exists_rational_intertwiner_of_weight_vanishing)
  have h_ne_zero_42 : algebraMap L L' c * E.G ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr hc0) hE.2.2.2.1
  refine ⟨pow_ne_zero _ (Algebra.norm_ne_zero_iff.mpr h_ne_zero_42), ?_⟩
  unfold WeightedCoefficientTable.weighted_coefficient_entry
  rw [← h_arg_12545, logHeight₁_pow]
  have hnorm := log_height_norm_le (algebraMap L L' c * E.G)
  have hmul := logHeight₁_mul_le (algebraMap L L' c) E.G
  rw [log_height_algebra_map_eq_finrank_mul] at hmul
  have h_loc_15443 : (finrank ℚ L : ℝ) * finrank L L' = finrank ℚ L' := by
    exact_mod_cast Module.finrank_mul_finrank ℚ L L'
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  have h_loc_1344 : (finrank L L' : ℝ) ≤ d := by exact_mod_cast hrd.trans hd
  have h_loc_6734 := log_height_le_of_normalized_le h_loc_3150
  have hrc : (finrank L L' : ℝ) * logHeight₁ c ≤ B * d * (Q + 1) := by
    calc (finrank L L' : ℝ) * logHeight₁ c
        ≤ finrank L L' * (B * (finrank ℚ L * Q + 1)) := by
          gcongr
          exact hc.trans (by gcongr)
      _ = B * (finrank ℚ L' * Q + finrank L L') := by rw [← h_loc_15443]; ring
      _ ≤ B * (d * Q + d) := by gcongr
      _ = B * d * (Q + 1) := by ring
  have h_loc_19712 : logHeight₁ E.G ≤ d * Q := (log_height_le_of_normalized_le hG).trans (by gcongr)
  have hinner : logHeight₁ (algebraMap L L' c * E.G) ≤ B * d * (Q + 1) + d * Q := by linarith
  have h_le_6664 : logHeight₁ (Algebra.norm ℚ (algebraMap L L' c * E.G)) ≤
      (2 * d + 1) * (B * d * (Q + 1) + d * Q) :=
    hnorm.trans (mul_le_mul (by linarith) hinner (zero_le_logHeight₁ _) (by positivity))
  push_cast
  exact mul_le_mul_of_nonneg_left h_le_6664 (by positivity)

private lemma norm_of_height_le {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {d : ℕ} (hd : finrank ℚ L' ≤ d) {Q : ℝ} (hQ : 0 ≤ Q) {x : L}
    (hx0 : x ≠ 0) (hx : logHeight ![(1 : L), x] / finrank ℚ L ≤ Q) :
    Algebra.norm ℚ (algebraMap L L' x) ≠ 0 ∧
      logHeight₁ (Algebra.norm ℚ (algebraMap L L' x)) ≤ (2 * d + 1) * (d * Q) := by
  refine ⟨Algebra.norm_ne_zero_iff.mpr ((_root_.map_ne_zero _).mpr hx0), ?_⟩
  have h1 := log_height_norm_le (algebraMap L L' x)
  rw [log_height_algebra_map_eq_finrank_mul] at h1
  have h3 := log_height_extension_le hd hQ hx
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  exact h1.trans (mul_le_mul (by linarith) h3 (by positivity) (by positivity))

private lemma int_parts_le {w : ℤ} {a e g k : ℕ} (hw : w = a * ((e : ℤ) - g * k) + 1) :
    (((-w).toNat : ℕ) : ℝ) ≤ a * (e + g * k) + 1 ∧ ((w.toNat : ℕ) : ℝ) ≤ a * (e + g * k) + 1 := by
  have h1 : (0 : ℤ) ≤ a * (g * k) := by positivity
  have h2 : (0 : ℤ) ≤ a * e := by positivity
  have hu : (((-w).toNat : ℕ) : ℤ) ≤ a * (e + g * k) + 1 := by
    rw [Int.toNat_eq_max]
    exact max_le (by rw [hw]; nlinarith) (by positivity)
  have wed_100 : ((w.toNat : ℕ) : ℤ) ≤ a * (e + g * k) + 1 := by
    rw [Int.toNat_eq_max]
    exact max_le (by rw [hw]; nlinarith) (by positivity)
  exact ⟨by exact_mod_cast hu, by exact_mod_cast wed_100⟩

private lemma height_parameter_estimate_3 {a a' g e k d B Q T ArithmeticCompatibility u v : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hg : 0 ≤ g) (he : 0 ≤ e) (hk : 0 ≤ k) (hQ : 0 ≤ Q)
    (adj_101 : 0 ≤ T) (hT : T ≤ (2 * d + 1) * (B * d + d) * (Q + 1)) (h_arg_11913 : 0 ≤ ArithmeticCompatibility)
    (h_ne_zero_1086 : ArithmeticCompatibility ≤ (2 * d + 1) * d * (Q + 1)) (hu : u ≤ a * (e + g * k) + 1)
    (wed_100 : v ≤ a * (e + g * k) + 1) :
    (a' * Q + g * a * T + u * ArithmeticCompatibility) + (a' * Q + g * a * T + v * ArithmeticCompatibility) ≤
      (2 + 2 * g * ((2 * d + 1) * (B * d + d)) + 2 * ((e + g * k + 1) * ((2 * d + 1) * d))) *
        ((a + a' + 1) * (Q + 1)) := by
  set S := a + a' + 1 with hS
  have hS0 : 0 ≤ S := by positivity
  have mem_base_of_mem_dvr_localizations : a' * Q ≤ S * (Q + 1) :=
    mul_le_mul (by linarith) (by linarith) hQ hS0
  have height_pair_one : g * a * T ≤ g * ((2 * d + 1) * (B * d + d)) * (S * (Q + 1)) := by
    calc g * a * T ≤ g * S * ((2 * d + 1) * (B * d + d) * (Q + 1)) := by
          gcongr; linarith
      _ = _ := by ring
  have hW : a * (e + g * k) + 1 ≤ (e + g * k + 1) * S := by
    rw [hS]; nlinarith [mul_nonneg ha' (add_nonneg he (mul_nonneg hg hk))]
  have hu' : u ≤ (e + g * k + 1) * S := hu.trans hW
  have hv' : v ≤ (e + g * k + 1) * S := wed_100.trans hW
  have hu0 : u * ArithmeticCompatibility ≤ (e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1)) :=
    mul_le_mul hu' h_ne_zero_1086 h_arg_11913 (by positivity)
  have height_cons_one_le_sum : v * ArithmeticCompatibility ≤ (e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1)) :=
    mul_le_mul hv' h_ne_zero_1086 h_arg_11913 (by positivity)
  have : (2 + 2 * g * ((2 * d + 1) * (B * d + d)) + 2 * ((e + g * k + 1) * ((2 * d + 1) * d))) *
      (S * (Q + 1)) = 2 * (S * (Q + 1)) + 2 * (g * ((2 * d + 1) * (B * d + d)) * (S * (Q + 1))) +
      2 * ((e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1))) := by ring
  rw [this]
  linarith


private lemma minpoly_coeff_log_height_bound {𝒞 : Cone} {g e d : ℕ} {K C₀ ConvexCoordinateChart : ℝ} {a₀ : 𝒞.θ} {α : 𝒞.A}
    (h_loc_18780 : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ θ : L,
      IntermediateField.adjoin ℚ {θ} = ⊤ →
      ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ ConvexCoordinateChart * (logHeight ![(1 : L), θ] + 1))
    (a a' : ℕ) {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} {D bounded_power_series_subring : WeightedCoefficientTable 𝒞 L L'} {n scale_cutoff_1 : ℤ}
    (hlo_168 : 𝒞.cone_height_condition d K a₀ α t y) (hV : D.parameter_pair_specialization_condition g t y) (h_le_3214 : bounded_power_series_subring.parameter_pair_specialization_condition g t y)
    (h_loc_3150 : logHeight ![(1 : L), D.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ C₀ * (number_field_family_height t + 1))
    (h_arg_810 : logHeight ![(1 : L), bounded_power_series_subring.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ C₀ * (number_field_family_height t + 1))
    (hG : logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1))
    (h_le_6322 : logHeight ![(1 : L'), bounded_power_series_subring.G] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1))
    (homogeneous_pred : logHeight ![(1 : L), bounded_power_series_subring.s / D.s] / finrank ℚ L ≤ C₀ * (number_field_family_height t + 1))
    (hn : 0 < n) (hnS : 0 < scale_cutoff_1) (h_le_4945 : Real.log n ≤ C₀ * (number_field_family_height t + 1))
    (h_arg_12806 : Real.log scale_cutoff_1 ≤ C₀ * (number_field_family_height t + 1)) :
    weighted_coefficient_pairing D bounded_power_series_subring n scale_cutoff_1 g e a a' ≠ 0 ∧
      logHeight₁ (weighted_coefficient_pairing D bounded_power_series_subring n scale_cutoff_1 g e a a') ≤
        (2 + 2 * g * ((2 * d + 1) * (relative_field_degree_height_bound d (max ConvexCoordinateChart 0) * d + d)) +
          2 * ((e + g * 𝒞.k₁ + 1) * ((2 * d + 1) * d))) * (max C₀ 0 + 1) * (a + a' + 1) *
          (number_field_family_height t + 1) := by
  have hd : finrank ℚ L' ≤ d := hlo_168.1
  have h_le_6417 : finrank ℚ L ≤ d := (finrank_tower_bounds L L').1.trans hd
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := d.cast_nonneg
  have blo_104 : 0 ≤ number_field_family_height t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have h_loc_22065 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_ne_zero_368 : 0 ≤ C₀ * (number_field_family_height t + 1) := le_trans (div_nonneg (logHeight_nonneg _) h_loc_22065.le) h_loc_3150
  obtain ⟨hP0, h_loc_15897⟩ := coefficient_specialization_bound (a := a) hd h_ne_zero_368 D hV h_loc_3150 hG
    (h_loc_18780 L h_le_6417 D.exists_rational_intertwiner_of_weight_vanishing hV.2.1)
  obtain ⟨h_arg_8629, h_arg_1966⟩ := coefficient_specialization_bound (a := a) hd h_ne_zero_368 bounded_power_series_subring h_le_3214 h_arg_810 h_le_6322
    (h_loc_18780 L h_le_6417 bounded_power_series_subring.exists_rational_intertwiner_of_weight_vanishing h_le_3214.2.1)
  obtain ⟨h_le_3902, hΛ⟩ := norm_of_height_le (L' := L') hd h_ne_zero_368
    (div_ne_zero h_le_3214.2.2.1 hV.2.2.1) homogeneous_pred
  obtain ⟨hu, wed_100⟩ := int_parts_le (w := degree_index_weight (𝒞 := 𝒞) g e a) (k := 𝒞.k₁) rfl
  have h_loc_25213 : logHeight₁ (n : ℚ) ≤ C₀ * (number_field_family_height t + 1) := by
    rw [log_height_rat_int hn.ne', abs_of_pos (by exact_mod_cast hn)]; exact h_le_4945
  have h_loc_4781 : logHeight₁ (scale_cutoff_1 : ℚ) ≤ C₀ * (number_field_family_height t + 1) := by
    rw [log_height_rat_int hnS.ne', abs_of_pos (by exact_mod_cast hnS)]; exact h_arg_12806
  generalize hB : relative_field_degree_height_bound d (max ConvexCoordinateChart 0) = B at h_loc_15897 h_arg_1966 ⊢
  have hB0 : 0 ≤ B := by
    rw [← hB]
    have := le_max_right ConvexCoordinateChart 0
    have h_loc_12726 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
    unfold relative_field_degree_height_bound
    positivity
  generalize hQ : C₀ * (number_field_family_height t + 1) = Q at h_ne_zero_368 h_loc_15897 h_arg_1966 hΛ h_loc_25213 h_loc_4781
  generalize h_arg_3050 : Algebra.norm ℚ (algebraMap L L' (bounded_power_series_subring.s / D.s)) = Λ at h_le_3902 hΛ
  have h_loc_21112 : weighted_coefficient_pairing D bounded_power_series_subring n scale_cutoff_1 g e a a' =
      (n : ℚ) ^ a' * D.weighted_coefficient_entry g a * Λ ^ (-(degree_index_weight (𝒞 := 𝒞) g e a)).toNat /
        ((scale_cutoff_1 : ℚ) ^ a' * bounded_power_series_subring.weighted_coefficient_entry g a * Λ ^ (degree_index_weight (𝒞 := 𝒞) g e a).toNat) := by
    rw [← h_arg_3050]; rfl
  generalize D.weighted_coefficient_entry g a = P at hP0 h_loc_15897 h_loc_21112
  generalize bounded_power_series_subring.weighted_coefficient_entry g a = ClosedProjectiveEmbedding at h_arg_8629 h_arg_1966 h_loc_21112
  generalize (-(degree_index_weight (𝒞 := 𝒞) g e a)).toNat = u at hu h_loc_21112
  generalize (degree_index_weight (𝒞 := 𝒞) g e a).toNat = v at wed_100 h_loc_21112
  rw [h_loc_21112]
  have form_nonneg_of_mem : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_loc_12213 : (scale_cutoff_1 : ℚ) ≠ 0 := by exact_mod_cast hnS.ne'
  refine ⟨div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ form_nonneg_of_mem) hP0) (pow_ne_zero _ h_le_3902))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_loc_12213) h_arg_8629) (pow_ne_zero _ h_le_3902)), ?_⟩
  set T : ℝ := (2 * d + 1) * (B * d * (Q + 1) + d * Q) with hT
  set ArithmeticCompatibility : ℝ := (2 * d + 1) * (d * Q) with h_ne_zero_1086
  have shear_error_le_max : ∀ (m : ℤ) (R : ℚ) (j : ℕ), logHeight₁ (m : ℚ) ≤ Q → logHeight₁ R ≤ g * a * T →
      logHeight₁ ((m : ℚ) ^ a' * R * Λ ^ j) ≤ a' * Q + g * a * T + j * ArithmeticCompatibility := by
    intro m R j hm hR
    calc logHeight₁ ((m : ℚ) ^ a' * R * Λ ^ j)
        ≤ logHeight₁ ((m : ℚ) ^ a' * R) + logHeight₁ (Λ ^ j) := logHeight₁_mul_le _ _
      _ ≤ logHeight₁ ((m : ℚ) ^ a') + logHeight₁ R + logHeight₁ (Λ ^ j) := by
          gcongr; exact logHeight₁_mul_le _ _
      _ = a' * logHeight₁ (m : ℚ) + logHeight₁ R + j * logHeight₁ Λ := by
          rw [logHeight₁_pow, logHeight₁_pow]
      _ ≤ a' * Q + g * a * T + j * ArithmeticCompatibility := by gcongr
  have hnum := shear_error_le_max n P u h_loc_25213 h_loc_15897
  have hden := shear_error_le_max scale_cutoff_1 ClosedProjectiveEmbedding v h_loc_4781 h_arg_1966
  have adj_101 : 0 ≤ T := by positivity
  have hle_123 : T ≤ (2 * d + 1) * (B * d + d) * (Q + 1) := by
    have h1 : (d : ℝ) * Q ≤ d * (Q + 1) := mul_le_mul_of_nonneg_left (by linarith) has_matrix_derivative_at_ratio
    have : B * d * (Q + 1) + d * Q ≤ (B * d + d) * (Q + 1) := by
      calc B * d * (Q + 1) + d * Q ≤ B * d * (Q + 1) + d * (Q + 1) := by linarith only [h1]
        _ = _ := by ring
    calc T ≤ (2 * d + 1) * ((B * d + d) * (Q + 1)) := by rw [hT]; gcongr
      _ = _ := by ring
  have h_le_836 : ArithmeticCompatibility ≤ (2 * d + 1) * d * (Q + 1) := by
    calc ArithmeticCompatibility ≤ (2 * d + 1) * (d * (Q + 1)) := by rw [h_ne_zero_1086]; gcongr; linarith
      _ = _ := by ring
  have h_loc_9726 := height_parameter_estimate_3 (a := a) (a' := a') (g := g) (e := e) (k := 𝒞.k₁) (d := d)
    (u := u) (v := v) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_ne_zero_368 adj_101 hle_123 (by positivity) h_le_836 hu wed_100
  have h_loc_3705 : Q + 1 ≤ (max C₀ 0 + 1) * (number_field_family_height t + 1) := by
    have : C₀ * (number_field_family_height t + 1) ≤ max C₀ 0 * (number_field_family_height t + 1) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have hM1 : 1 ≤ number_field_family_height t + 1 := by linarith
    rw [← hQ]
    linarith only [this, hM1]
  have h_loc_8506 : 0 ≤ 2 + 2 * (g : ℝ) * ((2 * d + 1) * (B * d + d)) +
      2 * ((e + g * 𝒞.k₁ + 1) * ((2 * d + 1) * d)) := by positivity
  rw [div_eq_mul_inv]
  calc _ ≤ logHeight₁ ((n : ℚ) ^ a' * P * Λ ^ u) +
        logHeight₁ (((scale_cutoff_1 : ℚ) ^ a' * ClosedProjectiveEmbedding * Λ ^ v)⁻¹) := logHeight₁_mul_le _ _
    _ = logHeight₁ ((n : ℚ) ^ a' * P * Λ ^ u) + logHeight₁ ((scale_cutoff_1 : ℚ) ^ a' * ClosedProjectiveEmbedding * Λ ^ v) := by
        rw [logHeight₁_inv]
    _ ≤ (a' * Q + g * a * T + u * ArithmeticCompatibility) + (a' * Q + g * a * T + v * ArithmeticCompatibility) := add_le_add hnum hden
    _ ≤ _ := h_loc_9726
    _ ≤ _ := by
        have h2 : ((a : ℝ) + a' + 1) * (Q + 1) ≤
            (a + a' + 1) * ((max C₀ 0 + 1) * (number_field_family_height t + 1)) :=
          mul_le_mul_of_nonneg_left h_loc_3705 (by positivity)
        calc _ ≤ _ * ((a + a' + 1) * ((max C₀ 0 + 1) * (number_field_family_height t + 1))) :=
              mul_le_mul_of_nonneg_left h2 h_loc_8506
          _ = _ := by ring

private def pair_index_1 (x : ℕ × ℕ) : ℕ :=
  (2 + 2 * x.1 * ((2 * x.1 + 1) *
    (((x.1 + 1) * (x.1 * (x.2 + x.1) + x.1) + x.1 * x.1) * x.1 + x.1)) +
    2 * ((x.1 + x.1 * x.1 + 1) * ((2 * x.1 + 1) * x.1))) * (x.1 + 1)

private lemma primitive_recursive_field_bound : Primrec pair_index_1 := by
  unfold pair_index_1
  repeat' first
    | exact Primrec.fst
    | exact Primrec.snd
    | exact Primrec.const _
    | refine Primrec.nat_add.comp ?_ ?_
    | refine Primrec.nat_mul.comp ?_ ?_

private lemma log_nat_add_one_le (d : ℕ) : Real.log ((d : ℝ) + 1) ≤ d := by
  have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < d + 1)
  linarith

private lemma field_degree_growth_estimate {g e d k C₀ N c : ℕ} (hg : g ≤ N) (he : e ≤ N)
    (hd : d ≤ N) (hk : k ≤ N) (hC₀ : C₀ ≤ N) :
    (2 + 2 * (g : ℝ) * ((2 * d + 1) * (relative_field_degree_height_bound d (max (c : ℝ) 0) * d + d)) +
        2 * ((e + g * k + 1) * ((2 * d + 1) * d))) * (max (C₀ : ℝ) 0 + 1) ≤
      (pair_index_1 (N, c) : ℝ) := by
  have h_loc_23712 : (g : ℝ) ≤ N := by exact_mod_cast hg
  have heR : (e : ℝ) ≤ N := by exact_mod_cast he
  have hdR : (d : ℝ) ≤ N := by exact_mod_cast hd
  have h_loc_23798 : (k : ℝ) ≤ N := by exact_mod_cast hk
  have h_loc_9349 : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  have hle_124 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [d.cast_nonneg (α := ℝ)])
  have exh_100 : Real.log ((d : ℝ) + 1) ≤ N := (log_nat_add_one_le d).trans hdR
  have hB : relative_field_degree_height_bound d (max (c : ℝ) 0) ≤
      ((N : ℝ) + 1) * (N * (c + N) + N) + N * N := by
    rw [max_eq_left (Nat.cast_nonneg c)]
    unfold relative_field_degree_height_bound
    gcongr
  have hB0 : 0 ≤ relative_field_degree_height_bound d (max (c : ℝ) 0) := by
    rw [max_eq_left (Nat.cast_nonneg c)]
    unfold relative_field_degree_height_bound
    positivity
  rw [max_eq_left (Nat.cast_nonneg C₀)]
  unfold pair_index_1
  push_cast
  gcongr

theorem relative_field_bound : eventual_positivity_condition := by
  rintro ⟨F, hFc, hF⟩
  refine ⟨fun N => pair_index_1 (N, F N),
    primitive_recursive_field_bound.to_comp.comp (Computable.id.pair hFc), ?_⟩
  intro 𝒞 N g e d K C₀ a₀ α hsize hg he hd hK hC₀ a a' L L' _ _ _ _ _ t y D bounded_power_series_subring n scale_cutoff_1 hlo_168 hV h_le_3214
    h_loc_3150 h_arg_810 hG h_le_6322 homogeneous_pred hn hnS h_le_4945 h_arg_12806
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -⟩ := hsize
  have h_loc_18780 : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ θ : L,
      IntermediateField.adjoin ℚ {θ} = ⊤ → ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤
        (F N : ℝ) * (logHeight ![(1 : L), θ] + 1) := by
    intro L _ _ h_le_6417 θ hθ
    exact (hF N d hd L h_le_6417 θ hθ).1
  obtain ⟨h0, hle⟩ := minpoly_coeff_log_height_bound (e := e) h_loc_18780 a a' hlo_168 hV h_le_3214 h_loc_3150 h_arg_810 hG h_le_6322 homogeneous_pred hn hnS
    h_le_4945 h_arg_12806
  refine ⟨h0, hle.trans ?_⟩
  have blo_104 : 0 ≤ number_field_family_height t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hκ := field_degree_growth_estimate (c := F N) hg he hd hk hC₀
  have ha : (0 : ℝ) ≤ a + a' + 1 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ ha) (by linarith)

end w_arith.AbelianHeights_1

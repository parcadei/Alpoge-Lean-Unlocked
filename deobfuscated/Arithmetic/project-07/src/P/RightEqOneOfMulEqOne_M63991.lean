module
public import P.DedekindPrimeOfValuationCondition_M41192

@[expose] public section

noncomputable section

namespace w_arith.number_field_dedekind_domain_condition

open AbcStatement_1 w_arith.uniform_boundedness_of_preperiodic_points IsDedekindDomain NumberField Real Module Height

namespace dedekind_prime_of_valuation_condition

def quadruple_invariant {K : Type} [CommRing K] (t : Fin 4 → K) : K :=
  (t 0 - t 1) * (t 2 - t 3) * ((t 0 - t 2) * (t 3 - t 1)) * ((t 0 - t 3) * (t 1 - t 2))

theorem invariant_sq_eq_scaled_discriminant (hQ : dedekind_valuation_condition_4) {K : Type} [CommRing K] {a b x y : K} {t : Fin 4 → K}
    (hc : y ^ 2 = x ^ 3 + a * x + b) (ht : four_coordinate_relation_1 a x y t) :
    quadruple_invariant t ^ 2 = -4096 * (4 * a ^ 3 + 27 * b ^ 2) := by
  obtain ⟨hw, -, -, hsq⟩ := hQ K a b x y t hc ht _ _ rfl rfl
  rw [← hsq, hw, quadruple_invariant]
  ring

theorem leading_term_eq_neg_sum_of_root_1 {K : Type} [CommRing K] {a x y : K} {t : Fin 4 → K} (ht : four_coordinate_relation_1 a x y t)
    (i : Fin 4) : t i ^ 4 = 6 * x * t i ^ 2 + 8 * y * t i + (4 * a + 3 * x ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := ht
  match i with
  | 0 => linear_combination t 0 ^ 3 * h1 - t 0 ^ 2 * h2 + t 0 * h3 - h4
  | 1 => linear_combination t 1 ^ 3 * h1 - t 1 ^ 2 * h2 + t 1 * h3 - h4
  | 2 => linear_combination t 2 ^ 3 * h1 - t 2 ^ 2 * h2 + t 2 * h3 - h4
  | 3 => linear_combination t 3 ^ 3 * h1 - t 3 ^ 2 * h2 + t 3 * h3 - h4

theorem four_coordinates_integral {F : Type} [Field F] {a x y : ℤ} {t : Fin 4 → F} (ht : four_coordinate_relation_1 (a : F) x y t) (i : Fin 4) :
    IsIntegral ℤ (t i) := by
  refine ⟨(Polynomial.X : Polynomial ℤ) ^ 4 - (Polynomial.C (6 * x : ℤ) * Polynomial.X ^ 2 +
    Polynomial.C (8 * y : ℤ) * Polynomial.X + Polynomial.C (4 * a + 3 * x ^ 2 : ℤ)),
    Polynomial.monic_X_pow_sub ?_, ?_⟩
  · exact lt_of_le_of_lt (by compute_degree) (by decide)
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_X, algebraMap_int_eq, Int.coe_castRingHom]
    push_cast
    linear_combination leading_term_eq_neg_sum_of_root_1 ht i

variable {F : Type} [Field F] [NumberField F]

theorem valuation_le_one_of_is_integral_of_bounded (v : HeightOneSpectrum (𝓞 F)) {z : F} (hz : IsIntegral ℤ z) :
    v.valuation F z ≤ 1 :=
  v.valuation_le_one (K := F) (⟨z, hz⟩ : 𝓞 F)

theorem log_height_nat_cast_le_finrank_mul_log (m : ℕ) : logHeight₁ (m : F) ≤ finrank ℚ F * log m := by
  have h := logHeight₁_sum_le (K := F) (Finset.range m) (fun _ => (1 : F))
  simpa [totalWeight_eq_finrank] using h

theorem log_height_int_le_of_abs_le (n : ℤ) {R : ℝ} (hR : 1 ≤ R) (hn : |(n : ℝ)| ≤ R) :
    logHeight₁ (n : F) ≤ finrank ℚ F * log R := by
  have log_height_nat_cast_le_finrank_mul : logHeight₁ (n : F) ≤ finrank ℚ F * log n.natAbs := by
    rcases Int.natAbs_eq n with h | h
    · rw [h]
      simpa using log_height_nat_cast_le_finrank_mul_log (F := F) n.natAbs
    · rw [h]
      simpa using log_height_nat_cast_le_finrank_mul_log (F := F) n.natAbs
  have exh_100 : log n.natAbs ≤ log R := by
    rcases Nat.eq_zero_or_pos n.natAbs with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg hR
    · refine Real.log_le_log (by exact_mod_cast h0) ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact hn
  exact log_height_nat_cast_le_finrank_mul.trans (mul_le_mul_of_nonneg_left exh_100 (Nat.cast_nonneg _))

theorem log_height_monic_root_le {t c₂ c₁ c₀ : F} (h : t ^ 4 = c₂ * t ^ 2 + c₁ * t + c₀) :
    logHeight₁ t ≤ 2 * finrank ℚ F * log 2 + logHeight₁ c₂ + logHeight₁ c₁ + logHeight₁ c₀ := by
  have h4 : logHeight₁ (t ^ 4) = 4 * logHeight₁ t := by
    rw [logHeight₁_pow]
    norm_num
  have h2 : logHeight₁ (t ^ 2) = 2 * logHeight₁ t := by
    rw [logHeight₁_pow]
    norm_num
  have e1 := logHeight₁_add_le (c₂ * t ^ 2 + c₁ * t) c₀
  have e2 := logHeight₁_add_le (c₂ * t ^ 2) (c₁ * t)
  have spe_100 := logHeight₁_mul_le c₂ (t ^ 2)
  have finite_prime_condition_of_max_valuation_diff := logHeight₁_mul_le c₁ t
  rw [totalWeight_eq_finrank] at e1 e2
  rw [h] at h4
  linarith

theorem weierstrass_coeff_abs_le {a b x y : ℤ} (hc : y ^ 2 = x ^ 3 + a * x + b) {M : ℝ} (h2 : 2 ≤ M)
    (hx : |(x : ℝ)| ≤ M) (ha : |(a : ℝ)| ≤ M) (hb : |(b : ℝ)| ≤ M) :
    |((6 * x : ℤ) : ℝ)| ≤ M ^ 8 ∧ |((8 * y : ℤ) : ℝ)| ≤ M ^ 8 ∧
      |((4 * a + 3 * x ^ 2 : ℤ) : ℝ)| ≤ M ^ 8 := by
  have first_period_eq : 0 ≤ M := by linarith
  have hsq : 1 ≤ M ^ 2 := by nlinarith
  have hM1 : M ≤ M ^ 3 := by nlinarith
  have hM2 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have h32 : 32 * M ^ 3 ≤ M ^ 8 := by
    have : (2 : ℝ) ^ 5 ≤ M ^ 5 := pow_le_pow_left₀ (by norm_num) h2 5
    nlinarith [pow_nonneg first_period_eq 3]
  have h_loc_17408 : |y| ≤ y ^ 2 := by
    rcases eq_or_ne y 0 with h | h
    · simp [h]
    · have h1 : 1 ≤ |y| := Int.one_le_abs h
      nlinarith [sq_abs y]
  have hy : |(y : ℝ)| ≤ (y : ℝ) ^ 2 := by exact_mod_cast h_loc_17408
  have hcR : (y : ℝ) ^ 2 = (x : ℝ) ^ 3 + a * x + b := by exact_mod_cast hc
  have hx3 : |(x : ℝ) ^ 3| ≤ M ^ 3 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 3
  have hax : |(a : ℝ) * x| ≤ M ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul ha hx (abs_nonneg _) first_period_eq
  have hx2 : (x : ℝ) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hsum : |(x : ℝ) ^ 3 + a * x + b| ≤ M ^ 3 + M ^ 2 + M :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hx3 hax)) hb)
  have h_mem_436 : |(y : ℝ)| ≤ 3 * M ^ 3 := by
    rw [hcR] at hy
    linarith [le_abs_self ((x : ℝ) ^ 3 + a * x + b)]
  refine ⟨?_, ?_, ?_⟩
  · push_cast
    rw [abs_mul]
    norm_num
    linarith
  · push_cast
    rw [abs_mul]
    norm_num
    linarith
  · push_cast
    have := abs_add_le (4 * (a : ℝ)) (3 * (x : ℝ) ^ 2)
    rw [abs_mul, abs_mul] at this
    norm_num at this
    linarith

theorem four_coordinate_log_height_le {a b x y : ℤ} (hc : y ^ 2 = x ^ 3 + a * x + b) {t : Fin 4 → F}
    (ht : four_coordinate_relation_1 (a : F) x y t) (i : Fin 4) :
    logHeight₁ (t i) ≤
      26 * finrank ℚ F * log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|)) := by
  set M := max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|)
  have h2 : 2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hx : |(x : ℝ)| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have ha : |(a : ℝ)| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb : |(b : ℝ)| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨c₂, c₁, c₀⟩ := weierstrass_coeff_abs_le hc h2 hx ha hb
  have hM : 1 ≤ M ^ 8 := one_le_pow₀ (by linarith)
  have scaled_root_bound : t i ^ 4 = ((6 * x : ℤ) : F) * t i ^ 2 + ((8 * y : ℤ) : F) * t i +
      ((4 * a + 3 * x ^ 2 : ℤ) : F) := by
    push_cast
    linear_combination leading_term_eq_neg_sum_of_root_1 ht i
  have e := log_height_monic_root_le scaled_root_bound
  have e₂ := log_height_int_le_of_abs_le (F := F) _ hM c₂
  have e₁ := log_height_int_le_of_abs_le (F := F) _ hM c₁
  have e₀ := log_height_int_le_of_abs_le (F := F) _ hM c₀
  rw [Real.log_pow] at e₂ e₁ e₀
  have exh_100 : log 2 ≤ log M := Real.log_le_log (by norm_num) h2
  have hd := mul_le_mul_of_nonneg_left exh_100 (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))
  push_cast at e e₂ e₁ e₀
  linarith

theorem pair_coord_log_height_le {t : Fin 4 → F} {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ i, logHeight₁ (t i) ≤ B) (i : Fin 5) (k : Fin 2) :
    logHeight₁ (five_point_configuration t i k) ≤ B := by
  fin_cases i <;> fin_cases k <;> simp [five_point_configuration, hB, ht]

theorem comparison_log_height_le {p q : Fin 2 → F} {B : ℝ} (hp : ∀ k, logHeight₁ (p k) ≤ B)
    (hq : ∀ k, logHeight₁ (q k) ≤ B) : logHeight₁ (derivation_expansion_comparison p q) ≤ finrank ℚ F * log 2 + 4 * B := by
  have e := logHeight₁_sub_le (p 0 * q 1) (p 1 * q 0)
  rw [totalWeight_eq_finrank] at e
  unfold derivation_expansion_comparison
  linarith [logHeight₁_mul_le (p 0) (q 1), logHeight₁_mul_le (p 1) (q 0), hp 0, hp 1, hq 0, hq 1]

theorem cross_ratio_log_height_le {k : ℕ} (z : Fin k → Fin 2 → F) {E : ℝ}
    (hE : ∀ i j, logHeight₁ (derivation_expansion_comparison (z i) (z j)) ≤ E) (q : Fin 4 ↪ Fin k) :
    logHeight₁ (four_point_invariant z q) ≤ 4 * E := by
  unfold four_point_invariant four_point_expression
  rw [div_eq_mul_inv]
  have e := logHeight₁_mul_le (derivation_expansion_comparison (z (q 0)) (z (q 3)) * derivation_expansion_comparison (z (q 1)) (z (q 2)))
    (derivation_expansion_comparison (z (q 0)) (z (q 1)) * derivation_expansion_comparison (z (q 3)) (z (q 2)))⁻¹
  rw [logHeight₁_inv] at e
  linarith [logHeight₁_mul_le (derivation_expansion_comparison (z (q 0)) (z (q 3))) (derivation_expansion_comparison (z (q 1)) (z (q 2))),
    logHeight₁_mul_le (derivation_expansion_comparison (z (q 0)) (z (q 1))) (derivation_expansion_comparison (z (q 3)) (z (q 2))),
    hE (q 0) (q 3), hE (q 1) (q 2), hE (q 0) (q 1), hE (q 3) (q 2)]

theorem configuration_height_le {a b x y : ℤ} (hc : y ^ 2 = x ^ 3 + a * x + b) {t : Fin 4 → F}
    (ht : four_coordinate_relation_1 (a : F) x y t) :
    pair_family_height (five_point_configuration t) ≤ (Fintype.card (Fin 4 ↪ Fin 5) * 420 : ℝ) * finrank ℚ F *
      log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|)) := by
  set L := log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|))
  have hL : log 2 ≤ L :=
    Real.log_le_log (by norm_num) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hB : 0 ≤ 26 * finrank ℚ F * L :=
    mul_nonneg (mul_nonneg (by norm_num) hd) (le_trans (Real.log_nonneg (by norm_num)) hL)
  have h_loc_18213 := pair_coord_log_height_le hB (four_coordinate_log_height_le hc ht)
  have h_le_6417 := mul_le_mul_of_nonneg_left hL hd
  unfold pair_family_height
  calc ∑ q : Fin 4 ↪ Fin 5, logHeight₁ (four_point_invariant (five_point_configuration t) q)
      ≤ ∑ _q : Fin 4 ↪ Fin 5, 4 * (finrank ℚ F * log 2 + 4 * (26 * finrank ℚ F * L)) :=
        Finset.sum_le_sum fun q _ => cross_ratio_log_height_le _
          (fun i j => comparison_log_height_le (h_loc_18213 i) (h_loc_18213 j)) q
    _ = Fintype.card (Fin 4 ↪ Fin 5) * (4 * (finrank ℚ F * log 2 + 4 * (26 * finrank ℚ F * L))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ Fintype.card (Fin 4 ↪ Fin 5) * (420 * finrank ℚ F * L) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem right_eq_one_of_mul_eq_one {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 ∧ b = 1 :=
  ⟨le_antisymm ha (h.symm.le.trans (mul_le_of_le_one_right' hb)),
    le_antisymm hb (h.symm.le.trans (mul_le_of_le_one_left' ha))⟩

theorem valuation_nat_abs (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    v.valuation F ((n.natAbs : ℕ) : F) = v.valuation F (n : F) := by
  rw [Nat.cast_natAbs]
  rcases abs_choice n with h | h <;> rw [h]
  rw [Int.cast_neg, Valuation.map_neg]

theorem good_reduction_of_discr_unit (hQ : dedekind_valuation_condition_4) {a b x y : ℤ}
    (hc : y ^ 2 = x ^ 3 + a * x + b) {t : Fin 4 → F} (ht : four_coordinate_relation_1 (a : F) x y t)
    (v : HeightOneSpectrum (𝓞 F))
    (wed_100 : ¬ v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1)
    (q : Fin 4 ↪ Fin 5) : v.valuation F (four_point_invariant (five_point_configuration t) q) = 1 := by
  have hint : ∀ i, v.valuation F (t i) ≤ 1 := fun i =>
    valuation_le_one_of_is_integral_of_bounded v (four_coordinates_integral ht i)
  have hd : ∀ i j, v.valuation F (t i - t j) ≤ 1 := fun i j =>
    (Valuation.map_sub _ _ _).trans (max_le (hint i) (hint j))
  have int_109 : ∀ n : ℤ, v.valuation F (n : F) ≤ 1 := fun n =>
    valuation_le_one_of_is_integral_of_bounded v (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := n))
  rw [valuation_nat_abs, not_lt] at wed_100
  push_cast at wed_100
  rw [map_mul] at wed_100
  have h_le_3096 : v.valuation F (4 * (a : F) ^ 3 + 27 * (b : F) ^ 2) ≤ 1 := by
    have := int_109 (4 * a ^ 3 + 27 * b ^ 2)
    push_cast at this
    exact this
  have h_le_4976 : v.valuation F (2 : F) ≤ 1 := by simpa using int_109 2
  obtain ⟨h2, hD1⟩ := right_eq_one_of_mul_eq_one h_le_4976 h_le_3096 (le_antisymm (mul_le_one' h_le_4976 h_le_3096) wed_100)
  have hcF : (y : F) ^ 2 = (x : F) ^ 3 + (a : F) * x + b := by exact_mod_cast congrArg (fun n : ℤ => (n : F)) hc
  have hsq := invariant_sq_eq_scaled_discriminant hQ hcF ht
  have hsplit : v.valuation F (quadruple_invariant t) = v.valuation F (t 0 - t 1) * v.valuation F (t 2 - t 3) *
      (v.valuation F (t 0 - t 2) * v.valuation F (t 3 - t 1)) *
      (v.valuation F (t 0 - t 3) * v.valuation F (t 1 - t 2)) := by
    simp only [quadruple_invariant, map_mul]
  have hA := mul_le_one' (hd 0 1) (hd 2 3)
  have hB := mul_le_one' (hd 0 2) (hd 3 1)
  have hC := mul_le_one' (hd 0 3) (hd 1 2)
  have hle : v.valuation F (quadruple_invariant t) ≤ 1 := by
    rw [hsplit]
    exact mul_le_one' (mul_le_one' hA hB) hC
  have hP : v.valuation F (quadruple_invariant t) * v.valuation F (quadruple_invariant t) = 1 := by
    rw [← map_mul, ← sq, hsq, map_mul, Valuation.map_neg, hD1,
      show (4096 : F) = 2 ^ 12 by norm_num, map_pow, h2]
    simp
  obtain ⟨hP1, -⟩ := right_eq_one_of_mul_eq_one hle hle hP
  rw [hsplit] at hP1
  obtain ⟨hAB, h₃⟩ := right_eq_one_of_mul_eq_one (mul_le_one' hA hB) hC hP1
  obtain ⟨h₁, h₂⟩ := right_eq_one_of_mul_eq_one hA hB hAB
  obtain ⟨hei_103, h23⟩ := right_eq_one_of_mul_eq_one (hd 0 1) (hd 2 3) h₁
  obtain ⟨h_ne_143, h31⟩ := right_eq_one_of_mul_eq_one (hd 0 2) (hd 3 1) h₂
  obtain ⟨h_loc_5483, h12⟩ := right_eq_one_of_mul_eq_one (hd 0 3) (hd 1 2) h₃
  have hb : ∀ i j : Fin 5, i ≠ j →
      v.valuation F (derivation_expansion_comparison (five_point_configuration t i) (five_point_configuration t j)) = 1 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [derivation_expansion_comparison, five_point_configuration] at hij ⊢ <;>
      first | assumption | rwa [Valuation.map_sub_swap]
  unfold four_point_invariant four_point_expression
  rw [map_div₀, map_mul, map_mul, hb _ _ (q.injective.ne (by decide)),
    hb _ _ (q.injective.ne (by decide)), hb _ _ (q.injective.ne (by decide)),
    hb _ _ (q.injective.ne (by decide))]
  simp

theorem pair_height_le_bad_prime_sum (hQ : dedekind_valuation_condition_4) {a b x y : ℤ} (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hc : y ^ 2 = x ^ 3 + a * x + b) {t : Fin 4 → F} (ht : four_coordinate_relation_1 (a : F) x y t) :
    pair_family_height_1 (five_point_configuration t) ≤ ∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1),
        log (Ideal.absNorm v.asIdeal) := by
  classical
  set n := (2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs
  have hn : ((n : ℕ) : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (mul_ne_zero two_ne_zero hD))
  have hfin : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (n : F) < 1}.Finite := by
    refine (HeightOneSpectrum.Support.finite (𝓞 F) ((n : F))⁻¹).subset fun v wed_100 => ?_
    change 1 < v.valuation F (n : F)⁻¹
    rw [map_inv₀, one_lt_inv₀ ((Valuation.pos_iff _).2 hn)]
    exact wed_100
  have hunit : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.valuation F (n : F) < 1 →
      ¬ ∃ q, v.valuation F (four_point_invariant (five_point_configuration t) q) ≠ 1 := fun v wed_100 ⟨q, hq⟩ =>
    hq (good_reduction_of_discr_unit hQ hc ht v wed_100 q)
  unfold pair_family_height_1
  simp only [finsum_eq_if]
  refine finsum_le_finsum ?_ ?_ fun v => ?_
  · refine hfin.subset fun v wed_100 => ?_
    by_contra h
    exact wed_100 (ite_eq_right (hunit v h))
  · refine hfin.subset fun v wed_100 => ?_
    by_contra h
    exact wed_100 (ite_eq_right h)
  · dsimp only
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd h₁ (hunit v h₂)
    · exact Real.log_natCast_nonneg _
    · exact le_rfl

theorem four_coordinate_injective (hQ : dedekind_valuation_condition_4) {a b x y : ℤ} (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hc : y ^ 2 = x ^ 3 + a * x + b) {t : Fin 4 → F} (ht : four_coordinate_relation_1 (a : F) x y t) :
    Function.Injective t := by
  have hcF : (y : F) ^ 2 = (x : F) ^ 3 + (a : F) * x + b := by
    exact_mod_cast congrArg (fun n : ℤ => (n : F)) hc
  have hDF : 4 * (a : F) ^ 3 + 27 * (b : F) ^ 2 ≠ 0 := by exact_mod_cast hD
  have hP : quadruple_invariant t ≠ 0 := by
    intro h
    have := invariant_sq_eq_scaled_discriminant hQ hcF ht
    rw [h] at this
    exact hDF (by linear_combination this / 4096)
  simp only [quadruple_invariant, ne_eq, mul_eq_zero, not_or, sub_eq_zero] at hP
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> simp_all

end dedekind_prime_of_valuation_condition

open dedekind_prime_of_valuation_condition in
theorem dedekind_extension_condition_holds_1 : dedekind_prime_of_valuation_condition := by
  intro hQ
  refine ⟨(Fintype.card (Fin 4 ↪ Fin 5) * 420 : ℝ), fun F _ _ a b x y t hD hc ht => ?_⟩
  exact ⟨four_coordinate_injective hQ hD hc ht, pair_height_le_bad_prime_sum hQ hD hc ht, configuration_height_le hc ht⟩

end w_arith.number_field_dedekind_domain_condition

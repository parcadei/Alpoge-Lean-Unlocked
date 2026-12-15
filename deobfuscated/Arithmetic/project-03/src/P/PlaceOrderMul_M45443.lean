module
public import P.PeriodNeighborhood_M54826

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.prime_abs_value_condition

open IsDedekindDomain NumberField

theorem inertia_degree_tower {L L' L'' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Field L''] [NumberField L''] [Algebra L L'] [Algebra L' L''] [Algebra L L'']
    [IsScalarTower L L' L''] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    {w'' : HeightOneSpectrum (𝓞 L'')} (h : IsAbovePlace_1 w w') (h' : IsAbovePlace_1 w' w'') :
    IsAbovePlace_1 w w'' := by
  intro c
  rw [IsScalarTower.algebraMap_apply L L' L'' c]
  exact (h' _).trans (h c)

theorem valuation_map_le_one_iff {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : IsAbovePlace_1 w w') (x : L) :
    w'.valuation L' (algebraMap L L' x) ≤ 1 ↔ w.valuation L x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' : algebraMap L L' x ≠ 0 := by simpa using hx
  rw [← not_lt, ← not_lt, Valuation.one_lt_val_iff _ hx, Valuation.one_lt_val_iff _ hx',
    ← map_inv₀]
  exact not_congr (h x⁻¹)

theorem place_order_uniformizer_extension {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : IsAbovePlace_1 w w') {π : L} (hπ : w.valuation L π = WithZero.exp (-1 : ℤ)) (x : L) :
    placeOrder_1 w' (algebraMap L L' x) = placeOrder_1 w x * placeOrder_1 w' (algebraMap L L' π) := by
  by_cases hx : x = 0
  · simp [hx, placeOrder_1]
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  set n := placeOrder_1 w x with hn
  have hwx : w.valuation L x = WithZero.exp (-n) := by
    rw [hn, placeOrder_1, neg_neg, WithZero.exp_log]
    exact (Valuation.ne_zero_iff _).2 hx
  have h_loc_8799 : w.valuation L (π ^ n) = WithZero.exp (-n) := by
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    congr 1
    simp
  set u := x / π ^ n with hu
  have hwu : w.valuation L u = 1 := by
    rw [hu, map_div₀, hwx, h_loc_8799, div_self WithZero.exp_ne_zero]
  have hle : w'.valuation L' (algebraMap L L' u) ≤ 1 :=
    (valuation_map_le_one_iff h u).2 hwu.le
  have hnlt : ¬ w'.valuation L' (algebraMap L L' u) < 1 := by
    rw [h u, hwu]
    exact lt_irrefl 1
  have hu1 : w'.valuation L' (algebraMap L L' u) = 1 := le_antisymm hle (not_lt.1 hnlt)
  have h_loc_24338 : x = u * π ^ n := by rw [hu, div_mul_cancel₀ _ (zpow_ne_zero _ uniformizer_ne_zero_1)]
  have wed_100 : w'.valuation L' (algebraMap L L' x) = (w'.valuation L' (algebraMap L L' π)) ^ n := by
    rw [h_loc_24338, map_mul, map_zpow₀, map_mul, hu1, one_mul, map_zpow₀]
  rw [placeOrder_1, wed_100, WithZero.log_zpow, placeOrder_1, smul_eq_mul]
  ring

theorem place_order_cross_mul {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : IsAbovePlace_1 w w') (x z : L) :
    placeOrder_1 w' (algebraMap L L' x) * placeOrder_1 w z =
      placeOrder_1 w x * placeOrder_1 w' (algebraMap L L' z) := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  rw [place_order_uniformizer_extension h hπ x, place_order_uniformizer_extension h hπ z]
  ring

theorem log_finite_place_eq_neg_order_mul_log_norm_2 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    Real.log (FinitePlace.mk w x) = -(placeOrder_1 w x : ℝ) * Real.log (Ideal.absNorm w.asIdeal) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  by_cases hx : x = 0
  · subst hx; simp [placeOrder_1]
  · have wed_100 : w.valuation L x ≠ 0 := by simpa using hx
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp wed_100
    have ha' : ((a : Multiplicative ℤ) :      WithZero (Multiplicative ℤ)) ≠ 0 := WithZero.coe_ne_zero
    rw [placeOrder_1, ← ha, WithZeroMulInt.toNNReal_neg_apply _ ha']
    simp [Real.log_zpow]
    exact Or.inl rfl

theorem abs_norm_ne_zero_and_valuation_lt_one {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) :
    ((Ideal.absNorm w.asIdeal : ℕ) : L) ≠ 0 ∧
      w.valuation L ((Ideal.absNorm w.asIdeal : ℕ) : L) < 1 := by
  refine ⟨Nat.cast_ne_zero.mpr (by have := NumberField.HeightOneSpectrum.one_lt_absNorm w; omega), ?_⟩
  have h := (w.valuation_lt_one_iff_mem (K := L) ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 L)).mpr
    (Ideal.absNorm_mem _)
  simpa using h

theorem exists_prime_valuation_lt_one_1 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) : ∃ l : ℕ, l.Prime ∧ w.valuation L (l : L) < 1 := by
  have hN := Ideal.absNorm_mem w.asIdeal
  have lie_103 : Ideal.absNorm w.asIdeal ≠ 0 := by have := NumberField.HeightOneSpectrum.one_lt_absNorm w; omega
  rw [← Nat.prod_primeFactorsList lie_103, Nat.cast_list_prod, ← Multiset.prod_coe] at hN
  obtain ⟨z, hz, hzw⟩ := (w.isPrime.multiset_prod_mem_iff_exists_mem _).1 hN
  rw [Multiset.mem_coe, List.mem_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  refine ⟨p, Nat.prime_of_mem_primeFactorsList hp, ?_⟩
  have h := (w.valuation_lt_one_iff_mem (K := L) (p : 𝓞 L)).mpr hzw
  simpa using h

theorem prime_pow_dvd_factorial_pow (g δ l : ℕ) (hl : l.Prime) :
    l ^ (if δ < l then 0 else g * (2 * padicValNat l δ.factorial + 2)) ∣
      δ.factorial ^ (4 * g) := by
  split_ifs with h
  · simp
  · have hl' : l ≤ δ := by omega
    have := Fact.mk hl
    have wed_100 : 1 ≤ padicValNat l δ.factorial :=
      one_le_padicValNat_of_dvd (Nat.factorial_pos δ).ne' (Nat.dvd_factorial hl.pos hl')
    calc l ^ (g * (2 * padicValNat l δ.factorial + 2))
          ∣ l ^ (padicValNat l δ.factorial * (4 * g)) := pow_dvd_pow l (by nlinarith)
      _ = (l ^ padicValNat l δ.factorial) ^ (4 * g) := by rw [pow_mul]
      _ ∣ δ.factorial ^ (4 * g) := pow_dvd_pow_of_dvd pow_padicValNat_dvd _

theorem exists_maximal_finite_place_coordinate {L : Type} [Field L] [NumberField L] {ι : Type}
    [Fintype ι] (w : HeightOneSpectrum (𝓞 L)) (y : ι → L) (hy : y ≠ 0) :
    ∃ b, y b ≠ 0 ∧ (⨆ c, FinitePlace.mk w (y c)) = FinitePlace.mk w (y b) ∧
      ∀ c, w.valuation L (y c / y b) ≤ 1 := by
  obtain ⟨c₀, hc₀⟩ : ∃ c, y c ≠ 0 := by
    by_contra! h; exact hy (funext h)
  have : Nonempty ι := ⟨c₀⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun c => FinitePlace.mk w (y c)
  have key : ∀ z : L, FinitePlace.mk w z ≤ 1 ↔ w.valuation L z ≤ 1 := by
    intro z
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', ← NNReal.coe_one, NNReal.coe_le_coe]
    exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)
  have hpos : 0 < FinitePlace.mk w (y b) :=
    lt_of_lt_of_le (FinitePlace.pos_iff.mpr hc₀) (hb c₀)
  have hyb : y b ≠ 0 := FinitePlace.pos_iff.mp hpos
  refine ⟨b, hyb, le_antisymm (ciSup_le hb)
    (le_ciSup (f := fun c => FinitePlace.mk w (y c)) (Finite.bddAbove_range _) b), fun c => ?_⟩
  rw [← key, map_div₀]
  exact (div_le_one hpos).mpr (hb c)

theorem place_order_mul_1 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : placeOrder_1 w (x * y) = placeOrder_1 w x + placeOrder_1 w y := by
  unfold placeOrder_1
  rw [map_mul, WithZero.log_mul ((map_ne_zero _).2 hx) ((map_ne_zero _).2 hy)]
  ring

theorem place_order_div {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : placeOrder_1 w (x / y) = placeOrder_1 w x - placeOrder_1 w y := by
  unfold placeOrder_1
  rw [map_div₀, WithZero.log_div ((map_ne_zero _).2 hx) ((map_ne_zero _).2 hy)]
  ring

theorem place_order_nonneg_iff {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    0 ≤ placeOrder_1 w x ↔ w.valuation L x ≤ 1 := by
  unfold placeOrder_1
  rw [neg_nonneg, WithZero.log_le_iff_le_exp ((map_ne_zero _).2 hx), WithZero.exp_zero]

theorem place_order_pos_iff_valuation_lt_one {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    0 < placeOrder_1 w x ↔ w.valuation L x < 1 := by
  unfold placeOrder_1
  rw [neg_pos, WithZero.log_lt_iff_lt_exp ((map_ne_zero _).2 hx), WithZero.exp_zero]

theorem place_order_nat_cast_nonneg {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {n : ℕ} (hn : (n : L) ≠ 0) : 0 ≤ placeOrder_1 w (n : L) := by
  rw [place_order_nonneg_iff w hn]
  have := w.valuation_le_one (K := L) (n : 𝓞 L)
  simpa using this

theorem place_order_scaled_product_bound {L L'' : Type} [Field L] [NumberField L] [Field L'']
    [NumberField L''] [Algebra L L''] {w : HeightOneSpectrum (𝓞 L)}
    {w'' : HeightOneSpectrum (𝓞 L'')} (h : IsAbovePlace_1 w w'') (a yb : L) (c : L'')
    (lE N₁ P : ℕ) (ha : a ≠ 0) (hyb : yb ≠ 0) (hc : c ≠ 0) (h_loc_1640 : lE ≠ 0) (hN₁ : N₁ ≠ 0)
    (hP : P ≠ 0) (hdvd : lE * N₁ ∣ P)
    (hint : w''.valuation L'' (algebraMap L L'' ((lE : L) * N₁ * a) /
      (c * algebraMap L L'' (yb ^ 2))) ≤ 1) :
    Real.log (FinitePlace.mk w a) - 2 * Real.log (FinitePlace.mk w yb) +
      Real.log (FinitePlace.mk w (P : L)) ≤ normalizedLogAbs_1 w w'' c := by
  obtain ⟨q, hq⟩ := hdvd
  have tan_101 : q ≠ 0 := by rintro rfl; simp at hq; exact hP hq
  have h_loc_21692 : (lE : L) ≠ 0 := Nat.cast_ne_zero.2 h_loc_1640
  have h_loc_13311 : (N₁ : L) ≠ 0 := Nat.cast_ne_zero.2 hN₁
  have h_loc_433 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 tan_101
  obtain ⟨lie_103, h_loc_19165⟩ := abs_norm_ne_zero_and_valuation_lt_one w
  set N := Ideal.absNorm w.asIdeal with h_loc_22791
  have hNN : N ≠ 0 := fun h0 => lie_103 (by rw [h0]; simp)
  have h_loc_1546 : N ≠ 1 := fun h1 => by rw [h1] at h_loc_19165; simp at h_loc_19165
  have hN1 : 1 < N := by omega
  have h_le_5243 : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN1)
  have h_lt_589 : 0 < placeOrder_1 w (N : L) := (place_order_pos_iff_valuation_lt_one w lie_103).2 h_loc_19165
  have h_loc_22608 : algebraMap L L'' (N : L) ≠ 0 := (map_ne_zero _).2 lie_103
  have h_lt_238 : 0 < placeOrder_1 w'' (algebraMap L L'' (N : L)) := by
    rw [place_order_pos_iff_valuation_lt_one w'' h_loc_22608]
    exact (h _).2 h_loc_19165
  have hnum : (lE : L) * N₁ * a ≠ 0 := mul_ne_zero (mul_ne_zero h_loc_21692 h_loc_13311) ha
  have hden : c * algebraMap L L'' (yb ^ 2) ≠ 0 :=
    mul_ne_zero hc ((map_ne_zero _).2 (pow_ne_zero _ hyb))
  have hι : algebraMap L L'' ((lE : L) * N₁ * a) ≠ 0 := (map_ne_zero _).2 hnum
  have h0 := (place_order_nonneg_iff w'' (div_ne_zero hι hden)).2 hint
  rw [place_order_div w'' hι hden, place_order_mul_1 w'' hc ((map_ne_zero _).2 (pow_ne_zero _ hyb))]
    at h0
  have p1 := place_order_cross_mul h ((lE : L) * N₁ * a) (N : L)
  have p2 := place_order_cross_mul h (yb ^ 2) (N : L)
  rw [place_order_mul_1 w (mul_ne_zero h_loc_21692 h_loc_13311) ha, place_order_mul_1 w h_loc_21692 h_loc_13311] at p1
  have hy2 : placeOrder_1 w (yb ^ 2) = 2 * placeOrder_1 w yb := by
    rw [pow_two, place_order_mul_1 w hyb hyb]; ring
  rw [hy2] at p2
  have hP' : placeOrder_1 w (P : L) = placeOrder_1 w (lE : L) + placeOrder_1 w (N₁ : L) +
      placeOrder_1 w (q : L) := by
    rw [hq]; push_cast
    rw [place_order_mul_1 w (mul_ne_zero h_loc_21692 h_loc_13311) h_loc_433, place_order_mul_1 w h_loc_21692 h_loc_13311]
  have h_loc_22326 := place_order_nat_cast_nonneg w h_loc_433
  have hPL : (P : L) ≠ 0 := Nat.cast_ne_zero.2 hP
  rw [log_finite_place_eq_neg_order_mul_log_norm_2, log_finite_place_eq_neg_order_mul_log_norm_2, log_finite_place_eq_neg_order_mul_log_norm_2, hP']
  unfold normalizedLogAbs_1
  rw [← h_loc_22791]
  set A := placeOrder_1 w'' (algebraMap L L'' ((lE : L) * N₁ * a))
  set B := placeOrder_1 w'' (algebraMap L L'' (yb ^ 2))
  set has_scaled_derivative_denominators := placeOrder_1 w'' c
  set e := placeOrder_1 w'' (algebraMap L L'' (N : L))
  set o := placeOrder_1 w (N : L)
  have key : (has_scaled_derivative_denominators : ℝ) * o / e ≤ placeOrder_1 w (lE : L) + placeOrder_1 w (N₁ : L) +
      placeOrder_1 w (q : L) + placeOrder_1 w a - 2 * placeOrder_1 w yb := by
    have he : (0 : ℝ) < e := by exact_mod_cast h_lt_238
    rw [div_le_iff₀ he]
    have h_loc_23187 : (has_scaled_derivative_denominators : ℝ) ≤ A - B := by exact_mod_cast (by linarith : has_scaled_derivative_denominators ≤ A - B)
    have ho : (0 : ℝ) ≤ o := by exact_mod_cast h_lt_589.le
    have p1' : (A : ℝ) * o = (placeOrder_1 w (lE : L) + placeOrder_1 w (N₁ : L) +
        placeOrder_1 w a) * e := by exact_mod_cast p1
    have p2' : (B : ℝ) * o = (2 * placeOrder_1 w yb) * e := by exact_mod_cast p2
    have hq' : (0 : ℝ) ≤ placeOrder_1 w (q : L) := by exact_mod_cast h_loc_22326
    nlinarith
  have := mul_le_mul_of_nonneg_right key h_le_5243.le
  push_cast
  nlinarith

end w_arith.AbelianHeights_1.prime_abs_value_condition

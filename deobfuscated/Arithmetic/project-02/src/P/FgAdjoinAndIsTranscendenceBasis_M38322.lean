import Mathlib

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.FiniteAbsoluteValues

open PowerSeries

variable {E : Type} [Field E] {v : AbsoluteValue E ℝ}

private theorem absolute_value_sum_mul_bound (wed_100 : IsNonarchimedean v) {α : Type} (s : Finset α) (g : α → E) {t c : ℝ}
    (ht : 0 ≤ t) (hc : 0 ≤ c) (hg : ∀ i ∈ s, v (g i) * t ≤ c) : v (∑ i ∈ s, g i) * t ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    calc v (g j + ∑ i ∈ s, g i) * t ≤ max (v (g j)) (v (∑ i ∈ s, g i)) * t :=
          mul_le_mul_of_nonneg_right (wed_100 _ _) ht
      _ ≤ c := by
        rw [max_mul_of_nonneg _ _ ht]
        exact max_le (hg j (Finset.mem_insert_self j s)) (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private theorem valuation_sub_mul_le_1 (wed_100 : IsNonarchimedean v) {x y : E} {t c : ℝ} (ht : 0 ≤ t)
    (hx : v x * t ≤ c) (hy : v y * t ≤ c) : v (x - y) * t ≤ c := by
  rw [sub_eq_add_neg]
  calc v (x + -y) * t ≤ max (v x) (v (-y)) * t := mul_le_mul_of_nonneg_right (wed_100 _ _) ht
    _ ≤ c := by
      rw [max_mul_of_nonneg _ _ ht, AbsoluteValue.map_neg]
      exact max_le hx hy

private theorem coeff_one_of_pos {k : ℕ} (hk : 0 < k) : coeff k (1 : PowerSeries E) = 0 := by
  rw [coeff_one]
  simp [hk.ne']

private def series_coefficient_bound (v : AbsoluteValue E ℝ) (r c : ℝ) (W : ℕ) (q : PowerSeries E) : Prop :=
  ∀ k ≤ W, v (coeff k q) * r ^ k ≤ c

private theorem series_coefficient_bound.add (wed_100 : IsNonarchimedean v) {r c : ℝ} {W : ℕ} {p q : PowerSeries E} (hr : 0 ≤ r)
    (hp : series_coefficient_bound v r c W p) (hq : series_coefficient_bound v r c W q) : series_coefficient_bound v r c W (p + q) := by
  intro k hk
  rw [map_add]
  calc v (coeff k p + coeff k q) * r ^ k ≤ max (v (coeff k p)) (v (coeff k q)) * r ^ k :=
        mul_le_mul_of_nonneg_right (wed_100 _ _) (pow_nonneg hr k)
    _ ≤ c := by
      rw [max_mul_of_nonneg _ _ (pow_nonneg hr k)]
      exact max_le (hp k hk) (hq k hk)

private theorem series_coefficient_bound.fg_adjoin_and_is_transcendence_basis (wed_100 : IsNonarchimedean v) {r c : ℝ} {W : ℕ} {p q : PowerSeries E} (hr : 0 ≤ r)
    (hp : series_coefficient_bound v r c W p) (hq : series_coefficient_bound v r c W q) : series_coefficient_bound v r c W (p - q) := by
  rw [sub_eq_add_neg]
  refine hp.add wed_100 hr fun k hk => ?_
  rw [map_neg, AbsoluteValue.map_neg]
  exact hq k hk

private theorem series_coefficient_bound.mono {r c d : ℝ} {W : ℕ} {q : PowerSeries E} (hq : series_coefficient_bound v r c W q)
    (hcd : c ≤ d) : series_coefficient_bound v r d W q :=
  fun k hk => (hq k hk).trans hcd

private theorem series_coefficient_bound.pol_100 (wed_100 : IsNonarchimedean v) {r c : ℝ} {W : ℕ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    {α : Type} (s : Finset α) (g : α → PowerSeries E) (hg : ∀ i ∈ s, series_coefficient_bound v r c W (g i)) :
    series_coefficient_bound v r c W (∑ i ∈ s, g i) := by
  intro k hk
  rw [map_sum]
  exact absolute_value_sum_mul_bound wed_100 s _ (pow_nonneg hr k) hc fun i hi => hg i hi k hk

private theorem series_coefficient_bound.tendsto_of_flat_valuation_transfer {r : ℝ} {W : ℕ} : series_coefficient_bound v r 1 W 1 := by
  intro k _
  rw [coeff_one]
  split_ifs with h
  · simp [h]
  · simp

private theorem series_coefficient_bound.bound_const_mul {r c : ℝ} {W : ℕ} {q : PowerSeries E} (x : E)
    (hq : series_coefficient_bound v r c W q) : series_coefficient_bound v r (v x * c) W (C x * q) := by
  intro k hk
  rw [coeff_C_mul, map_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq k hk) (v.nonneg x)

private theorem series_coefficient_bound.series_bound_mul (wed_100 : IsNonarchimedean v) {r c : ℝ} {K : ℕ} {p q : PowerSeries E}
    (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h : ∀ i j, i + j ≤ K → v (coeff i p) * r ^ i * (v (coeff j q) * r ^ j) ≤ c) :
    series_coefficient_bound v r c K (p * q) := by
  intro k hk
  rw [coeff_mul]
  refine absolute_value_sum_mul_bound wed_100 _ _ (pow_nonneg hr k) hc fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [map_mul, ← hx, pow_add]
  calc v (coeff x.1 p) * v (coeff x.2 q) * (r ^ x.1 * r ^ x.2)
      = v (coeff x.1 p) * r ^ x.1 * (v (coeff x.2 q) * r ^ x.2) := by ring
    _ ≤ c := h x.1 x.2 (by omega)

private theorem series_coefficient_bound.mul (wed_100 : IsNonarchimedean v) {r c d : ℝ} {W : ℕ} {p q : PowerSeries E}
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : series_coefficient_bound v r c W p) (hq : series_coefficient_bound v r d W q) :
    series_coefficient_bound v r (c * d) W (p * q) :=
  series_coefficient_bound.series_bound_mul wed_100 hr (mul_nonneg hc hd) fun i j hij =>
    mul_le_mul (hp i (by omega)) (hq j (by omega)) (mul_nonneg (v.nonneg _) (pow_nonneg hr j)) hc

private theorem series_coefficient_bound.pow (wed_100 : IsNonarchimedean v) {r : ℝ} {W : ℕ} {p : PowerSeries E} (hr : 0 ≤ r)
    (hp : series_coefficient_bound v r 1 W p) (n : ℕ) : series_coefficient_bound v r 1 W (p ^ n) := by
  induction n with
  | zero => simpa using (series_coefficient_bound.tendsto_of_flat_valuation_transfer (v := v) (r := r) (W := W))
  | succ n ih => simpa [pow_succ] using ih.mul wed_100 hr zero_le_one zero_le_one hp

private theorem series_coefficient_bound.series_coefficient_bound_mul (wed_100 : IsNonarchimedean v) {r c d : ℝ} {W : ℕ}
    {p q : PowerSeries E} (hr : 0 ≤ r) (hc : 0 ≤ c) (hd : 0 ≤ d) (hp0 : constantCoeff p = 0)
    (tan_101 : constantCoeff q = 0) (hp : series_coefficient_bound v r c W p) (hq : series_coefficient_bound v r d W q) :
    series_coefficient_bound v r (c * d) (W + 1) (p * q) := by
  refine series_coefficient_bound.series_bound_mul wed_100 hr (mul_nonneg hc hd) fun i j hij => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [coeff_zero_eq_constantCoeff_apply, hp0]
    simp only [map_zero, zero_mul]
    exact mul_nonneg hc hd
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [coeff_zero_eq_constantCoeff_apply, tan_101]
    simp only [map_zero, zero_mul, mul_zero]
    exact mul_nonneg hc hd
  exact mul_le_mul (hp i (by omega)) (hq j (by omega)) (mul_nonneg (v.nonneg _) (pow_nonneg hr j)) hc

private theorem series_coefficient_bound.filtered_taylor_mul_var_pow {r c : ℝ} {W w : ℕ} {q : PowerSeries E} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hw : 1 ≤ w) (hq : series_coefficient_bound v r c W q) : series_coefficient_bound v r (r ^ w * c) (W + 1) (X ^ w * q) := by
  intro k hk
  rw [coeff_X_pow_mul']
  split_ifs with hwk
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + w := ⟨k - w, by omega⟩
    rw [Nat.add_sub_cancel, pow_add]
    calc v (coeff j q) * (r ^ j * r ^ w) = r ^ w * (v (coeff j q) * r ^ j) := by ring
      _ ≤ r ^ w * c := mul_le_mul_of_nonneg_left (hq j (by omega)) (pow_nonneg hr w)
  · simp only [map_zero, zero_mul]
    exact mul_nonneg (pow_nonneg hr w) hc

private theorem series_coefficient_bound.series_bound_pow_sub_one (wed_100 : IsNonarchimedean v) {r c : ℝ} {W : ℕ} {p : PowerSeries E}
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hp1 : series_coefficient_bound v r c W (p - 1)) (hp : series_coefficient_bound v r 1 W p) (n : ℕ) :
    series_coefficient_bound v r c W (p ^ n - 1) := by
  induction n with
  | zero =>
    intro k _
    simpa using hc
  | succ n ih =>
    have h := ((ih.mul wed_100 hr hc zero_le_one hp).mono (mul_one c).le).add wed_100 hr hp1
    convert h using 1
    ring

theorem normalized_power_series_bound {E : Type} [Field E] (v : AbsoluteValue E ℝ) {ι : Type} (L : Finset ι) (h : ι → E) (w e f : ι → ℕ) (a b : ℕ)
    (Y Z : PowerSeries E) (B : ℝ) (h_mem_1528 : PowerSeries.constantCoeff Y = 1) (h_diff : PowerSeries.constantCoeff Z = 1)
    (hrel : Z ^ a - Y ^ b + ∑ i ∈ L, PowerSeries.C (h i) * PowerSeries.X ^ w i * Y ^ e i * Z ^ f i = 0)
    (hw : ∀ i ∈ L, 1 ≤ w i ∧ w i ≤ a * b) (hinj : Set.InjOn w L)
    (hB : 0 < B) (hY : ∀ k, v (PowerSeries.coeff k Y) ≤ B ^ k) (int_109 : ∀ k ≤ a * b, v (PowerSeries.coeff k Z) ≤ B ^ k)
    (wed_100 : IsNonarchimedean v) (ha : (a : E) ≠ 0) (k : ℕ) : v (PowerSeries.coeff k Z) * v (a : E) ^ (2 * k) ≤ B ^ k := by
  classical
  have hα0 : 0 < v (a : E) := v.pos ha
  have hα1 : v (a : E) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) wed_100
  set α := v (a : E) with h_loc_7181
  have hρ : 0 ≤ B⁻¹ := inv_nonneg.2 hB.le
  have h_le_3745 : ∀ k : ℕ, B ^ k * B⁻¹ ^ k = 1 := fun k => by
    rw [← mul_pow, mul_inv_cancel₀ hB.ne', one_pow]
  have h_loc_9506 : ∀ W, series_coefficient_bound v B⁻¹ 1 W Y := fun W k _ => by
    calc v (coeff k Y) * B⁻¹ ^ k ≤ B ^ k * B⁻¹ ^ k := mul_le_mul_of_nonneg_right (hY k) (pow_nonneg hρ k)
      _ = 1 := h_le_3745 k
  have h_loc_6403 : series_coefficient_bound v B⁻¹ 1 (a * b) Z := fun k hk => by
    calc v (coeff k Z) * B⁻¹ ^ k ≤ B ^ k * B⁻¹ ^ k := mul_le_mul_of_nonneg_right (int_109 k hk) (pow_nonneg hρ k)
      _ = 1 := h_le_3745 k
  set P : ι → PowerSeries E := fun i => Y ^ e i * Z ^ f i with h_loc_20177
  have hP0 : ∀ i, constantCoeff (P i) = 1 := fun i => by simp [h_loc_20177, h_mem_1528, h_diff]
  have h_loc_17877 : ∀ i, series_coefficient_bound v B⁻¹ 1 (a * b) (P i - 1) := fun i => by
    have := ((h_loc_9506 (a * b)).pow wed_100 hρ (e i)).mul wed_100 hρ zero_le_one zero_le_one (h_loc_6403.pow wed_100 hρ (f i))
    rw [mul_one] at this
    exact this.fg_adjoin_and_is_transcendence_basis wed_100 hρ series_coefficient_bound.tendsto_of_flat_valuation_transfer
  have h_cont_121 : series_coefficient_bound v B⁻¹ 1 (a * b) (Y ^ b - Z ^ a) :=
    ((h_loc_9506 (a * b)).pow wed_100 hρ b).fg_adjoin_and_is_transcendence_basis wed_100 hρ (h_loc_6403.pow wed_100 hρ a)
  have hsplit : ∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i =
      ∑ i ∈ L, C (h i) * X ^ w i + ∑ i ∈ L, C (h i) * (X ^ w i * (P i - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [h_loc_20177]
    ring
  have hG : Y ^ b - Z ^ a = ∑ i ∈ L, C (h i) * X ^ w i + ∑ i ∈ L, C (h i) * (X ^ w i * (P i - 1)) := by
    rw [← hsplit]
    linear_combination -hrel
  have hh : ∀ i ∈ L, v (h i) * B⁻¹ ^ w i ≤ 1 := by
    have key : ∀ n, ∀ i ∈ L, w i = n → v (h i) * B⁻¹ ^ w i ≤ 1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro i hi combine_arithmetic_bounds
      have hn : n ≤ a * b := combine_arithmetic_bounds ▸ (hw i hi).2
      have hcoeff : coeff n (Y ^ b - Z ^ a) = h i + ∑ j ∈ L, h j * coeff n (X ^ w j * (P j - 1)) := by
        rw [hG, map_add, map_sum, map_sum]
        congr 1
        · rw [Finset.sum_eq_single i]
          · rw [coeff_C_mul_X_pow]
            simp [combine_arithmetic_bounds]
          · intro j hj hji
            have eva_108 : n ≠ w j := fun hnj => hji (hinj hj hi (hnj.symm.trans combine_arithmetic_bounds.symm))
            rw [coeff_C_mul_X_pow]
            simp [eva_108]
          · intro h_loc_23611
            exact absurd hi h_loc_23611
        · exact Finset.sum_congr rfl fun j _ => coeff_C_mul _ _ _
      have hhi : h i = coeff n (Y ^ b - Z ^ a) - ∑ j ∈ L, h j * coeff n (X ^ w j * (P j - 1)) := by
        rw [hcoeff]
        ring
      have hsum : v (∑ j ∈ L, h j * coeff n (X ^ w j * (P j - 1))) * B⁻¹ ^ n ≤ 1 := by
        refine absolute_value_sum_mul_bound wed_100 L _ (pow_nonneg hρ n) zero_le_one fun j hj => ?_
        rw [coeff_X_pow_mul']
        split_ifs with hjn
        · rcases lt_or_eq_of_le hjn with hlt | heq
          · have h1 := ih (w j) hlt j hj rfl
            have h2 := h_loc_17877 j (n - w j) (by omega)
            have h_loc_20937 : B⁻¹ ^ n = B⁻¹ ^ w j * B⁻¹ ^ (n - w j) := by
              rw [← pow_add, Nat.add_sub_cancel' hjn]
            rw [map_mul, h_loc_20937]
            calc v (h j) * v (coeff (n - w j) (P j - 1)) * (B⁻¹ ^ w j * B⁻¹ ^ (n - w j))
                = (v (h j) * B⁻¹ ^ w j) * (v (coeff (n - w j) (P j - 1)) * B⁻¹ ^ (n - w j)) := by ring
              _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
              _ = 1 := one_mul 1
          · rw [heq, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_sub, hP0, map_one, sub_self]
            simp
        · simp
      rw [hhi, combine_arithmetic_bounds]
      exact valuation_sub_mul_le_1 wed_100 (pow_nonneg hρ n) (h_cont_121 n hn) hsum
    exact fun i hi => key (w i) i hi rfl
  set r := α ^ 2 * B⁻¹ with h_arg_5195
  have hr : 0 ≤ r := by positivity
  have hα2 : α ^ 2 ≤ 1 := pow_le_one₀ hα0.le hα1
  have h_le_1271 : ∀ k, 1 ≤ k → (α ^ 2) ^ k ≤ α ^ 2 := fun k hk =>
    pow_le_of_le_one (by positivity) hα2 (by omega)
  have hrk : ∀ k : ℕ, r ^ k = (α ^ 2) ^ k * B⁻¹ ^ k := fun k => by rw [h_arg_5195, mul_pow]
  have h_le_1802 : ∀ i ∈ L, v (h i) * r ^ w i ≤ α ^ 2 := fun i hi => by
    rw [hrk]
    calc v (h i) * ((α ^ 2) ^ w i * B⁻¹ ^ w i) = (v (h i) * B⁻¹ ^ w i) * (α ^ 2) ^ w i := by ring
      _ ≤ 1 * (α ^ 2) ^ w i := mul_le_mul_of_nonneg_right (hh i hi) (by positivity)
      _ ≤ α ^ 2 := by rw [one_mul]; exact h_le_1271 _ (hw i hi).1
  have h_le_6454 : ∀ W, series_coefficient_bound v r (α ^ 2) W (Y - 1) := fun W k _ => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [coeff_zero_eq_constantCoeff_apply, map_sub, h_mem_1528, map_one, sub_self]
      simp only [map_zero, zero_mul]
      positivity
    · rw [map_sub, coeff_one_of_pos hk, sub_zero, hrk]
      calc v (coeff k Y) * ((α ^ 2) ^ k * B⁻¹ ^ k) = (v (coeff k Y) * B⁻¹ ^ k) * (α ^ 2) ^ k := by ring
        _ ≤ 1 * (α ^ 2) ^ k := mul_le_mul_of_nonneg_right (h_loc_9506 k k le_rfl) (by positivity)
        _ ≤ α ^ 2 := by rw [one_mul]; exact h_le_1271 k hk
  have h_loc_23723 : ∀ W, series_coefficient_bound v r 1 W Y := fun W => by
    have := ((h_le_6454 W).mono hα2).add wed_100 hr series_coefficient_bound.tendsto_of_flat_valuation_transfer
    simpa using this
  have h_le_854 : ∀ W, series_coefficient_bound v r (α ^ 2) W (Y ^ b - 1) := fun W =>
    (h_le_6454 W).series_bound_pow_sub_one wed_100 hr (by positivity) (h_loc_23723 W) b
  set T := ∑ j ∈ Finset.range a, (Z ^ j - 1) with h_arg_14208
  have adj_101 : constantCoeff T = 0 := by simp [h_arg_14208, h_diff]
  have local_valuation_transfer_of_variable_family : C (a : E) * (Z - 1) =
      (Y ^ b - 1) - (Z - 1) * T - ∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i := by
    have hg := geom_sum_mul Z a
    have hT : T = ∑ j ∈ Finset.range a, Z ^ j - (a : PowerSeries E) := by
      rw [h_arg_14208, Finset.sum_sub_distrib]
      simp
    rw [hT, map_natCast]
    linear_combination hg + hrel
  have hδ : ∀ W, series_coefficient_bound v r α W (Z - 1) := by
    intro W
    induction W with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := by omega
      rw [coeff_zero_eq_constantCoeff_apply, map_sub, h_diff, map_one, sub_self]
      simp only [map_zero, zero_mul]
      positivity
    | succ W ih =>
      have h_loc_12931 : series_coefficient_bound v r 1 W Z := by
        have := (ih.mono hα1).add wed_100 hr series_coefficient_bound.tendsto_of_flat_valuation_transfer
        simpa using this
      have h_loc_8922 : series_coefficient_bound v r α W T :=
        series_coefficient_bound.pol_100 wed_100 hr hα0.le _ _ fun j _ => ih.series_bound_pow_sub_one wed_100 hr hα0.le h_loc_12931 j
      have h_mem_2306 : series_coefficient_bound v r (α ^ 2) (W + 1) ((Z - 1) * T) :=
        (ih.series_coefficient_bound_mul wed_100 hr hα0.le hα0.le (by simp [h_diff]) adj_101 h_loc_8922).mono (by rw [sq])
      have hS : series_coefficient_bound v r (α ^ 2) (W + 1) (∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i) := by
        refine series_coefficient_bound.pol_100 wed_100 hr (by positivity) _ _ fun i hi => ?_
        have hP : series_coefficient_bound v r 1 W (Y ^ e i * Z ^ f i) := by
          have := ((h_loc_23723 W).pow wed_100 hr (e i)).mul wed_100 hr zero_le_one zero_le_one (h_loc_12931.pow wed_100 hr (f i))
          rwa [mul_one] at this
        have := (hP.filtered_taylor_mul_var_pow hr zero_le_one (hw i hi).1).bound_const_mul (h i)
        have heq : C (h i) * X ^ w i * Y ^ e i * Z ^ f i = C (h i) * (X ^ w i * (Y ^ e i * Z ^ f i)) := by
          ring
        rw [heq]
        exact this.mono (by rw [mul_one]; exact h_le_1802 i hi)
      have hR := ((h_le_854 (W + 1)).fg_adjoin_and_is_transcendence_basis wed_100 hr h_mem_2306).fg_adjoin_and_is_transcendence_basis wed_100 hr hS
      rw [← local_valuation_transfer_of_variable_family] at hR
      intro k hk
      have h1 := hR k hk
      rw [coeff_C_mul, map_mul, mul_assoc] at h1
      have h2 : α * (v (coeff k (Z - 1)) * r ^ k) ≤ α * α := by
        rw [← sq]
        exact h1
      exact le_of_mul_le_mul_left h2 hα0
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [coeff_zero_eq_constantCoeff_apply, h_diff]
    simp
  · have h1 := hδ k k le_rfl
    rw [map_sub, coeff_one_of_pos hk, sub_zero] at h1
    have ten_101 : (α ^ 2) ^ k * B⁻¹ ^ k * B ^ k = α ^ (2 * k) := by
      rw [mul_assoc, mul_comm (B⁻¹ ^ k), h_le_3745, mul_one, ← pow_mul]
    calc v (coeff k Z) * α ^ (2 * k) = v (coeff k Z) * ((α ^ 2) ^ k * B⁻¹ ^ k) * B ^ k := by
          rw [← ten_101]
          ring
      _ = (v (coeff k Z) * r ^ k) * B ^ k := by rw [hrk]
      _ ≤ α * B ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 1 * B ^ k := mul_le_mul_of_nonneg_right hα1 (by positivity)
      _ = B ^ k := one_mul _

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.FiniteAbsoluteValues

module
public import P.LocalOrderIndex_M95243

@[expose] public section

noncomputable section

namespace w_arith.Variants_1.is_surjective_mod_prime

open AbcStatement_1 Corollaries_1 IsDedekindDomain NumberField Real Module
open scoped Classical

namespace weierstrass_model_bound_1

variable {F : Type} [Field F] [NumberField F]

lemma order_eq_zero_iff_valuation_eq_one {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) :
    finite_place_order v x = 0 ↔ v.valuation F x = 1 := by
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  constructor
  · intro h
    have h' : WithZero.log (v.valuation F x) = 0 := by
      unfold finite_place_order at h; omega
    rw [← WithZero.exp_log h0, h', WithZero.exp_zero]
  · intro h
    simp [finite_place_order, h]

lemma order_nonneg_iff_valuation_le_one_2 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) :
    0 ≤ finite_place_order v x ↔ v.valuation F x ≤ 1 := by
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  unfold finite_place_order
  rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]

lemma one_point_order_mul {v : HeightOneSpectrum (𝓞 F)} {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    finite_place_order v (x * y) = finite_place_order v x + finite_place_order v y := by
  have hx0 : v.valuation F x ≠ 0 := by simpa using hx
  have hy0 : v.valuation F y ≠ 0 := by simpa using hy
  unfold finite_place_order
  rw [map_mul, WithZero.log_mul hx0 hy0]
  ring

lemma finite_place_order_div {v : HeightOneSpectrum (𝓞 F)} {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    finite_place_order v (x / y) = finite_place_order v x - finite_place_order v y := by
  have hx0 : v.valuation F x ≠ 0 := by simpa using hx
  have hy0 : v.valuation F y ≠ 0 := by simpa using hy
  unfold finite_place_order
  rw [map_div₀, WithZero.log_div hx0 hy0]
  ring

lemma finite_place_order_pow_3 (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) :
    finite_place_order v (x ^ n) = n * finite_place_order v x := by
  unfold finite_place_order
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

lemma finite_place_valuation_nat_cast_le_one (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (n : 𝓞 F)

lemma finite_place_order_nat_cast_nonneg (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (hn : n ≠ 0) : 0 ≤ finite_place_order v (n : F) :=
  (order_nonneg_iff_valuation_le_one_2 (by exact_mod_cast hn)).2 (finite_place_valuation_nat_cast_le_one v n)

lemma valuation_j_constant_of_six_mul {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0)
    (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (1728 : F) = 1 := by
  have h_loc_6545 : finite_place_order v ((6 * p : ℕ) : F) = 0 :=
    (order_eq_zero_iff_valuation_eq_one (by exact_mod_cast Nat.mul_ne_zero (by norm_num) hp)).2 h
  have h_loc_3348 : ((6 * p : ℕ) : F) = 2 * 3 * (p : F) := by push_cast; ring
  have h_loc_23144 : (1728 : F) = 2 ^ 6 * 3 ^ 3 := by norm_num
  have h2 : 0 ≤ finite_place_order v (2 : F) := by simpa using finite_place_order_nat_cast_nonneg (F := F) v (n := 2) (by norm_num)
  have h3 : 0 ≤ finite_place_order v (3 : F) := by simpa using finite_place_order_nat_cast_nonneg (F := F) v (n := 3) (by norm_num)
  have hpn := finite_place_order_nat_cast_nonneg (F := F) v hp
  have power_growth_estimate_of_le_pow : (2 : F) ≠ 0 := by norm_num
  have polynomial_bound_by_sixth_power : (3 : F) ≠ 0 := by norm_num
  have valuation_eq_uniformizer_pow_2 : (p : F) ≠ 0 := by exact_mod_cast hp
  rw [h_loc_3348, one_point_order_mul (mul_ne_zero power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power) valuation_eq_uniformizer_pow_2, one_point_order_mul power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power] at h_loc_6545
  refine (order_eq_zero_iff_valuation_eq_one (by norm_num)).1 ?_
  rw [h_loc_23144, one_point_order_mul (pow_ne_zero _ power_growth_estimate_of_le_pow) (pow_ne_zero _ polynomial_bound_by_sixth_power), finite_place_order_pow_3, finite_place_order_pow_3]
  omega

lemma weighted_index_lower_bound {k : ℕ} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 ∨ b ≠ 0)
    (hk : k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ a) : (1 : ℝ) ≤ a / 3 + b / 2 + (integer_curve_bound k a b : ℝ) / 24 := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  unfold integer_curve_bound
  split_ifs with h1 h2 h3
  · have : (b : ℝ) = 1 := by exact_mod_cast h1
    push_cast; linarith
  · have : (a : ℝ) = 1 := by exact_mod_cast h2.2
    push_cast; linarith
  · have : (a : ℝ) = 2 := by exact_mod_cast h3.2
    push_cast; linarith
  · have : 3 ≤ a ∨ 2 ≤ b := by omega
    rcases this with h | h
    · have : (3 : ℝ) ≤ a := by exact_mod_cast h
      push_cast; linarith
    · have : (2 : ℝ) ≤ b := by exact_mod_cast h
      push_cast; linarith

lemma finite_order_index_cases (v : HeightOneSpectrum (𝓞 F)) {j : F} (hj : j ≠ 0) (hj' : j - 1728 ≠ 0) {m k : ℕ}
    (hm : v.valuation F (m : F) = 1 → v.valuation F (1728 : F) = 1)
    (hk : v.valuation F (m : F) = 1 → 0 ≤ finite_place_order v j → k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ finite_place_order v j) :
    (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) ≤
      (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) + (if 1 < v.valuation F j then (1 : ℝ) else 0) +
        (((max 0 (finite_place_order v j) : ℤ) : ℝ) / 3 + ((max 0 (finite_place_order v (j - 1728)) : ℤ) : ℝ) / 2 +
          (local_order_index m k j v : ℝ) / 24) := by
  have hL : (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have hA : (0 : ℝ) ≤ (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hB : (0 : ℝ) ≤ (if 1 < v.valuation F j then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have int_109 : (0 : ℝ) ≤ ((max 0 (finite_place_order v j) : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hZ' : (0 : ℝ) ≤ ((max 0 (finite_place_order v (j - 1728)) : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hG : (0 : ℝ) ≤ (local_order_index m k j v : ℝ) := by positivity
  by_cases abv_100 : v.valuation F (m : F) = 1
  swap
  · rw [ite_eq_left abv_100]; linarith
  by_cases h_loc_23654 : 1 < v.valuation F j
  · rw [ite_eq_left h_loc_23654]; linarith
  have hint : v.valuation F j ≤ 1 := not_lt.1 h_loc_23654
  have h1728 := hm abv_100
  have ha : 0 ≤ finite_place_order v j := (order_nonneg_iff_valuation_le_one_2 hj).2 hint
  have hb : 0 ≤ finite_place_order v (j - 1728) := by
    refine (order_nonneg_iff_valuation_le_one_2 hj').2 ((Valuation.map_sub _ _ _).trans ?_)
    rw [h1728]
    exact max_le hint le_rfl
  have h_loc_4271 : local_order_index m k j v = integer_curve_bound k (finite_place_order v j) (finite_place_order v (j - 1728)) := by
    unfold local_order_index
    rw [ite_eq_left (⟨abv_100, ha⟩ : _ ∧ _)]
  rw [h_loc_4271, max_eq_right ha, max_eq_right hb]
  by_cases hab : finite_place_order v j = 0 ∧ finite_place_order v (j - 1728) = 0
  · have e1 : v.valuation F (j / 1728) = 1 := by
      rw [map_div₀, h1728, div_one]
      exact (order_eq_zero_iff_valuation_eq_one hj).1 hab.1
    have e2 : v.valuation F (j / 1728 - 1) = 1 := by
      have : j / 1728 - 1 = (j - 1728) / 1728 := by field_simp
      rw [this, map_div₀, h1728, div_one]
      exact (order_eq_zero_iff_valuation_eq_one hj').1 hab.2
    rw [ite_eq_right (by simp [e1, e2])]
    have ha' : (0 : ℝ) ≤ finite_place_order v j := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ finite_place_order v (j - 1728) := by exact_mod_cast hb
    have hg' : (0 : ℝ) ≤ (integer_curve_bound k (finite_place_order v j) (finite_place_order v (j - 1728)) : ℝ) := by positivity
    linarith
  · have hab' : finite_place_order v j ≠ 0 ∨ finite_place_order v (j - 1728) ≠ 0 := by tauto
    have := weighted_index_lower_bound ha hb hab' (hk abv_100 ha)
    linarith


lemma finite_order_index_alternatives (v : HeightOneSpectrum (𝓞 F)) {j : F} (hj : j ≠ 0) (hj' : j - 1728 ≠ 0) {m k : ℕ}
    (hm : v.valuation F (m : F) = 1 → v.valuation F (1728 : F) = 1)
    (hk : v.valuation F (m : F) = 1 → 0 ≤ finite_place_order v j → k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ finite_place_order v j) :
    (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) *
        log (Ideal.absNorm v.asIdeal) ≤
      (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) * log (Ideal.absNorm v.asIdeal) +
        (if 1 < v.valuation F j then (1 : ℝ) else 0) * log (Ideal.absNorm v.asIdeal) +
        ((max 0 (finite_place_order v j) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) / 3 +
        ((max 0 (finite_place_order v (j - 1728)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) / 2 +
        (local_order_index m k j v : ℝ) * log (Ideal.absNorm v.asIdeal) / 24 := by
  have h := mul_le_mul_of_nonneg_right (finite_order_index_cases v hj hj' hm hk)
    (Real.log_natCast_nonneg (Ideal.absNorm v.asIdeal))
  calc _ ≤ _ := h
    _ = _ := by ring

lemma infinite_height_one_spectrum : Infinite (HeightOneSpectrum (𝓞 F)) := by
  have hinj := FaithfulSMul.algebraMap_injective ℤ (𝓞 F)
  have over_object : ∀ q : Nat.Primes, ∃ Q : Ideal (𝓞 F), Q.IsPrime ∧ Ideal.under ℤ Q = Ideal.span {((q : ℕ) : ℤ)} := by
    intro q
    have : (Ideal.span {((q : ℕ) : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast q.2.ne_zero)).mpr (Nat.prime_iff_prime_int.mp q.2)
    refine Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain _ ?_
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  choose Q hQ h_loc_16678 using over_object
  have hmem : ∀ q : Nat.Primes, algebraMap ℤ (𝓞 F) ((q : ℕ) : ℤ) ∈ Q q := fun q => by
    rw [← Ideal.mem_comap]
    change _ ∈ Ideal.under ℤ (Q q)
    rw [h_loc_16678 q]
    exact Ideal.mem_span_singleton_self _
  let e : Nat.Primes → HeightOneSpectrum (𝓞 F) := fun q => ⟨Q q, hQ q, fun h => by
    have := hmem q
    rw [h, Ideal.mem_bot] at this
    exact q.2.ne_zero (by exact_mod_cast hinj (this.trans (map_zero _).symm))⟩
  refine Infinite.of_injective e fun q r h => ?_
  have hlo_136 : Ideal.span {((q : ℕ) : ℤ)} = Ideal.span {((r : ℕ) : ℤ)} := by
    rw [← h_loc_16678 q, ← h_loc_16678 r]
    exact congrArg (fun v : HeightOneSpectrum (𝓞 F) => Ideal.under ℤ v.asIdeal) h
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at hlo_136
  exact Subtype.ext (by simpa using hlo_136)

lemma log_abs_norm_pos_1 (v : HeightOneSpectrum (𝓞 F)) : 0 < log (Ideal.absNorm v.asIdeal) := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by exact_mod_cast NumberField.HeightOneSpectrum.absNorm_ne_zero v
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  exact Real.log_pos (by exact_mod_cast Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨h0, h1⟩)

lemma log_radical_eq_zero_of_valuation {x : F}
    (h : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) : logarithmicRadical_1 x = 0 := by
  have := infinite_height_one_spectrum (F := F)
  unfold logarithmicRadical_1
  rw [finsum_of_infinite_support, zero_div]
  refine Set.infinite_univ.mono fun v _ => ?_
  rw [Function.mem_support, finsum_eq_if, ite_eq_left (h v)]
  exact (log_abs_norm_pos_1 v).ne'

lemma valuation_eq_one_off_support {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : v ∉ HeightOneSpectrum.Support (𝓞 F) x ∪ HeightOneSpectrum.Support (𝓞 F) x⁻¹) :
    v.valuation F x = 1 := by
  have h1 : ¬ 1 < v.valuation F x := fun hh => h (Or.inl hh)
  have h2 : ¬ 1 < v.valuation F x⁻¹ := fun hh => h (Or.inr hh)
  rw [map_inv₀] at h2
  have h0 : 0 < v.valuation F x := zero_lt_iff.mpr (by simpa using hx)
  exact le_antisymm (not_lt.1 h1) ((inv_le_one₀ h0).1 (not_lt.1 h2))

omit [NumberField F] in
lemma finsum_eq_sum_of_vanish_outside_1 (s : Finset (HeightOneSpectrum (𝓞 F))) (f : HeightOneSpectrum (𝓞 F) → ℝ)
    (hf : ∀ v, v ∉ s → f v = 0) : ∑ᶠ v, f v = ∑ v ∈ s, f v :=
  finsum_eq_sum_of_support_subset f fun v wed_100 => by
    by_contra h
    exact wed_100 (hf v (by simpa using h))

omit [NumberField F] in
lemma finsum_predicate_eq_indicator_sum (s : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → Prop)
    [DecidablePred P] (g : HeightOneSpectrum (𝓞 F) → ℝ) (hP : ∀ v, v ∉ s → ¬ P v) :
    (∑ᶠ (v) (_ : P v), g v) = ∑ v ∈ s, (if P v then (1 : ℝ) else 0) * g v := by
  rw [finsum_eq_sum_of_vanish_outside_1 s _ fun v wed_100 => by rw [finsum_eq_if]; simp [hP v wed_100]]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [finsum_eq_if]
  split_ifs <;> simp

lemma valuation_normalized_j_units {v : HeightOneSpectrum (𝓞 F)} {j : F} (h1728 : v.valuation F (1728 : F) = 1)
    (h1 : v.valuation F j = 1) (h2 : v.valuation F (j - 1728) = 1) :
    v.valuation F (j / 1728) = 1 ∧ v.valuation F (j / 1728 - 1) = 1 := by
  refine ⟨by rw [map_div₀, h1728, div_one, h1], ?_⟩
  have : j / 1728 - 1 = (j - 1728) / 1728 := by field_simp
  rw [this, map_div₀, h1728, div_one, h2]

end weierstrass_model_bound_1

open weierstrass_model_bound_1 in
theorem weierstrass_model_bound_holds : weierstrass_model_bound_1 := by
  intro h_le_6846 F _ _ W p k hΔ hp hk h_loc_23654 h_loc_4271
  have hp0 : p ≠ 0 := by omega
  have h_loc_18163 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h_le_7154 : log 3 ≤ log p := Real.log_le_log (by norm_num) h_loc_18163
  have h_le_2791 : 0 < log 3 := Real.log_pos (by norm_num)
  have h_loc_19600 : 0 ≤ ht (jInv_1 W) := by unfold ht; positivity
  have hrhs : 0 ≤ (23 / 24 + 1 / (p : ℝ)) * ht (jInv_1 W) + 50 * log p := by
    have : 0 ≤ (23 / 24 + 1 / (p : ℝ)) * ht (jInv_1 W) := by positivity
    linarith
  set j := jInv_1 W with h_loc_22285
  by_cases hj : j = 0
  · rw [log_radical_eq_zero_of_valuation fun v => Or.inl (by simp [hj])]
    exact hrhs
  by_cases hj' : j - 1728 = 0
  · have h0 : j / 1728 - 1 = 0 := by rw [sub_eq_zero.1 hj']; norm_num
    rw [log_radical_eq_zero_of_valuation fun v =>              Or.inr (by simp [h0])]
    exact hrhs
  have hlo_110 : W.c₄ ≠ 0 := fun h => hj (by simp [h_loc_22285, jInv_1, h])
  have hk' : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 → 0 ≤ finite_place_order v j →
      k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ finite_place_order v j := by
    intro v abv_100 ha
    rcases hk with hk | ⟨hk, h3⟩
    · exact Or.inl hk
    · refine Or.inr ⟨hk, ?_⟩
      have e : finite_place_order v j = 3 * finite_place_order v W.c₄ - finite_place_order v W.Δ := by
        rw [h_loc_22285, jInv_1, finite_place_order_div (pow_ne_zero _ hlo_110) hΔ, finite_place_order_pow_3]
        push_cast
        ring
      rw [e]
      exact dvd_sub (dvd_mul_right _ _) (h3 v abv_100 ha)
  have hc0 : ((6 * p : ℕ) : F) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero (by norm_num) hp0
  set s := (((HeightOneSpectrum.Support.finite (𝓞 F) j).union (HeightOneSpectrum.Support.finite (𝓞 F) j⁻¹)).union
    (((HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)).union
      (HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)⁻¹)).union
      ((HeightOneSpectrum.Support.finite (𝓞 F) ((6 * p : ℕ) : F)).union
        (HeightOneSpectrum.Support.finite (𝓞 F) ((6 * p : ℕ) : F)⁻¹)))).toFinset with hs
  have hout : ∀ v, v ∉ s → v.valuation F j = 1 ∧ v.valuation F (j - 1728) = 1 ∧
      v.valuation F ((6 * p : ℕ) : F) = 1 := by
    intro v wed_100
    rw [hs, Set.Finite.mem_toFinset] at wed_100
    exact ⟨valuation_eq_one_off_support hj fun h => wed_100 (Or.inl h),
      valuation_eq_one_off_support hj' fun h => wed_100 (Or.inr (Or.inl h)),
      valuation_eq_one_off_support hc0 fun h => wed_100 (Or.inr (Or.inr h))⟩
  have inverse_matrix_relations := finsum_predicate_eq_indicator_sum s (fun v => v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v wed_100 => by
      obtain ⟨h1, h2, h3⟩ := hout v wed_100
      have := valuation_normalized_j_units (valuation_j_constant_of_six_mul hp0 h3) h1 h2
      simp [this.1, this.2]
  have matrix_bound_le_polynomial_bound := finsum_predicate_eq_indicator_sum s (fun v => v.valuation F ((6 * p : ℕ) : F) ≠ 1)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v wed_100 h => h (hout v wed_100).2.2
  have EB := finsum_predicate_eq_indicator_sum s (fun v => 1 < v.valuation F j)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v wed_100 => by simp [(hout v wed_100).1]
  have h_loc_12528 := finsum_eq_sum_of_vanish_outside_1 s
    (fun v => ((max 0 (finite_place_order v j) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v wed_100 => by
      simp [(order_eq_zero_iff_valuation_eq_one hj).2 (hout v wed_100).1]
  have h_loc_18778 := finsum_eq_sum_of_vanish_outside_1 s
    (fun v => ((max 0 (finite_place_order v (j - 1728)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v wed_100 => by
      simp [(order_eq_zero_iff_valuation_eq_one hj').2 (hout v wed_100).2.1]
  have h_loc_6979 := finsum_eq_sum_of_vanish_outside_1 s
    (fun v => (local_order_index (6 * p) k j v : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v wed_100 => by
      obtain ⟨h1, h2, h3⟩ := hout v wed_100
      have ha := (order_eq_zero_iff_valuation_eq_one hj).2 h1
      have hb := (order_eq_zero_iff_valuation_eq_one hj').2 h2
      have : local_order_index (6 * p) k j v = 0 := by
        unfold local_order_index
        rw [ite_eq_left (⟨h3, ha.ge⟩ : _ ∧ _), ha, hb]
        simp [integer_curve_bound]
      simp [this]
  obtain ⟨h_mem_858, hsub, hM⟩ := h_le_6846 F j (6 * p) (by omega)
  obtain ⟨h_loc_849, -, -⟩ := h_le_6846 F (j - 1728) 1 le_rfl
  unfold arithmetic_height at h_loc_23654
  rw [matrix_bound_le_polynomial_bound] at hM
  rw [EB] at h_loc_23654
  rw [h_loc_12528] at h_mem_858
  rw [h_loc_18778] at h_loc_849
  rw [h_loc_6979] at h_loc_4271
  have key := Finset.sum_le_sum (s := s) fun v _ =>
    finite_order_index_alternatives v hj hj' (m := 6 * p) (k := k) (valuation_j_constant_of_six_mul hp0) (hk' v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div] at key
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_loc_6545 : log ((6 * p : ℕ) : ℝ) = log 6 + log p := by
    push_cast
    exact Real.log_mul (by norm_num) (by positivity)
  have abv_100 : log 6 ≤ 2 * log 3 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h_loc_11598 : log 3456 ≤ 8 * log 3 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  rw [h_loc_6545] at hM
  unfold logarithmicRadical_1
  rw [inverse_matrix_relations, add_mul]
  have hsplit : ∀ a b c d e D : ℝ,
      (a + b + c / 3 + d / 2 + e / 24) / D = a / D + b / D + c / D / 3 + d / D / 2 + e / D / 24 := by
    intros; ring
  have hlo_102 := div_le_div_of_nonneg_right key hd.le
  rw [hsplit] at hlo_102
  linarith

end w_arith.Variants_1.is_surjective_mod_prime

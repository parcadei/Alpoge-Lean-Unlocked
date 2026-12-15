import P.ExistsFieldExtensionOfIntegral_M16617

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

open NumberField Height Module Polynomial

namespace absolute_value_sum_bound_holds

lemma int_cast_abs_le_one_of_nonarchimedean {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    (n : ℤ) : w (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (by simp)
    (fun a => map_neg_eq_map w a) hw

lemma nat_cast_le_one_of_nonarchimedean_1 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    (n : ℕ) : w (n : K) ≤ 1 := by
  simpa using int_cast_abs_le_one_of_nonarchimedean w hw (n : ℤ)

lemma exponent_le_of_prime_pow_dvd {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {m n : ℤ} (h : m ∣ n) : w (n : K) ≤ w (m : K) := by
  obtain ⟨k, rfl⟩ := h
  rw [Int.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (int_cast_abs_le_one_of_nonarchimedean w hw k)

lemma abs_eq_one_or_of_coprime {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {m n : ℤ} (h : IsCoprime m n) : w (m : K) = 1 ∨ w (n : K) = 1 := by
  obtain ⟨a, b, hab⟩ := h
  have h1 : (a : K) * m + (b : K) * n = 1 := by
    have := congrArg (Int.cast : ℤ → K) hab
    push_cast at this
    exact this
  have key := hw ((a : K) * m) ((b : K) * n)
  rw [h1, map_one, map_mul, map_mul] at key
  have ha := int_cast_abs_le_one_of_nonarchimedean w hw a
  have hb := int_cast_abs_le_one_of_nonarchimedean w hw b
  have hm1 := int_cast_abs_le_one_of_nonarchimedean w hw m
  have hn1 := int_cast_abs_le_one_of_nonarchimedean w hw n
  have e1 : w (a : K) * w (m : K) ≤ w (m : K) :=
    mul_le_of_le_one_left (w.nonneg _) ha
  have e2 : w (b : K) * w (n : K) ≤ w (n : K) :=
    mul_le_of_le_one_left (w.nonneg _) hb
  by_contra hc
  push Not at hc
  have : max (w (a : K) * w (m : K)) (w (b : K) * w (n : K)) < 1 :=
    max_lt (lt_of_le_of_lt e1 (lt_of_le_of_ne hm1 hc.1))
      (lt_of_le_of_lt e2 (lt_of_le_of_ne hn1 hc.2))
  linarith

lemma exists_prime_dvd_of_abs_lt_one {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {n : ℤ} (hn : n ≠ 0) (h : w (n : K) < 1) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ n ∧ w (p : K) < 1 := by
  by_contra hc
  push Not at hc
  have habs : w ((n.natAbs : ℕ) : K) = w (n : K) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    rcases abs_choice n with h' | h' <;> rw [h']
    push_cast
    exact map_neg_eq_map w (n : K)
  have height_bound_prod : ((n.natAbs : ℕ) : K) =
      ∏ p ∈ n.natAbs.primeFactors, (p : K) ^ n.natAbs.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr hn)]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    push_cast
    rfl
  have bounded_field_representation_one : w ((n.natAbs : ℕ) : K) = 1 := by
    rw [height_bound_prod, AbsoluteValue.map_prod]
    refine Finset.prod_eq_one fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd : (p : ℤ) ∣ n := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    rw [map_pow, le_antisymm (nat_cast_le_one_of_nonarchimedean_1 w hw p) (hc p hpp hdvd), one_pow]
  linarith

end absolute_value_sum_bound_holds

namespace absolute_value_sum_bound_holds

def weighted_sum_on_count_fibre (a b : ℤ) : ℕ := ∏ p ∈ b.natAbs.primeFactors \ a.natAbs.primeFactors, p

lemma count_fiber_sum_pos (a b : ℤ) : 0 < weighted_sum_on_count_fibre a b :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos

lemma fiber_weight_dvd (a b : ℤ) : (weighted_sum_on_count_fibre a b : ℤ) ∣ b := by
  refine Int.natCast_dvd.mpr (dvd_trans ?_ (Nat.prod_primeFactors_dvd _))
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset

lemma coprime_weighted_fibre_sums {a : ℤ} (ha : a ≠ 0) (b : ℤ) : IsCoprime (weighted_sum_on_count_fibre a b : ℤ) a := by
  have hcop : Nat.Coprime (weighted_sum_on_count_fibre a b) a.natAbs := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    have hp' := Finset.mem_sdiff.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp'.1
    exact (Nat.Prime.coprime_iff_not_dvd hpp).mpr fun hd =>
      hp'.2 (Nat.mem_primeFactors.mpr ⟨hpp, hd, Int.natAbs_ne_zero.mpr ha⟩)
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact hcop

lemma combined_cover_eq_max {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : inv_product_pos_and_le_inv_mul_pow (a * b) = inv_product_pos_and_le_inv_mul_pow a * weighted_sum_on_count_fibre a b := by
  unfold inv_product_pos_and_le_inv_mul_pow weighted_sum_on_count_fibre
  rw [Int.natAbs_mul, Nat.primeFactors_mul (Int.natAbs_ne_zero.mpr ha)
    (Int.natAbs_ne_zero.mpr hb), ← Finset.union_sdiff_self_eq_union,
    Finset.prod_union Finset.disjoint_sdiff]
  push_cast
  rfl

lemma abs_eq_of_prime_dvd {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {a b : ℤ} (hb : b ≠ 0) {l : ℕ} (hl : l.Prime) (hlb : (l : ℤ) ∣ b) (hla : ¬ (l : ℤ) ∣ a)
    (hwl : w (l : K) < 1) : w (weighted_sum_on_count_fibre a b : K) = w (l : K) := by
  have hl' : l ∈ b.natAbs.primeFactors \ a.natAbs.primeFactors := by
    rw [Finset.mem_sdiff, Nat.mem_primeFactors, Nat.mem_primeFactors]
    exact ⟨⟨hl, Int.natCast_dvd.mp hlb, Int.natAbs_ne_zero.mpr hb⟩,
      fun h => hla (Int.natCast_dvd.mpr h.2.1)⟩
  unfold weighted_sum_on_count_fibre
  rw [← Finset.mul_prod_erase _ _ hl', Nat.cast_mul, map_mul]
  set S := (b.natAbs.primeFactors \ a.natAbs.primeFactors).erase l
  have hc : IsCoprime (l : ℤ) ((∏ x ∈ S, x : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hp' := Finset.mem_erase.mp hp
    exact (Nat.coprime_primes hl
      (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp'.2).1)).mpr (Ne.symm hp'.1)
  rcases abs_eq_one_or_of_coprime w hw hc with h | h
  · simp only [Int.cast_natCast] at h
    linarith
  · simp only [Int.cast_natCast] at h
    rw [h, mul_one]

end absolute_value_sum_bound_holds

namespace absolute_value_sum_bound_holds

lemma le_of_le_one_of_le_sq {x y : ℝ} (hx1 : x ≤ 1) (hy : 0 ≤ y) (h : x ≤ y ^ 2) :
    x ≤ y := by
  nlinarith

lemma le_mul_of_le_both_sq {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : x ≤ a ^ 2)
    (h2 : x ≤ b ^ 2) : x ≤ a * b := by
  have h3 : x ^ 2 ≤ (a * b) ^ 2 := by
    rw [mul_pow, sq]
    exact mul_le_mul h1 h2 hx (sq_nonneg a)
  exact (pow_le_pow_iff_left₀ hx (mul_nonneg ha hb) two_ne_zero).mp h3

lemma normalized_discriminant_bound_of_ne_zero {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : nonarchimedean_discriminant_bounds) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (hD : f.discr ≠ 0) (α : Fin d → K) (hα : is_root_family f α) :
    w ((((f.discr : ℚ) / (weighted_sum_on_count_fibre f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1)) : ℚ)) : K) ≤
      eq_pairing_of_step_bounds w α ^ (d * (d - 1)) := by
  obtain ⟨h1, h2, -⟩ := hL K w f d α hw (by omega) hf hα
  have hW : 0 ≤ eq_pairing_of_step_bounds w α := Real.iSup_nonneg fun _ => w.nonneg _
  have hP0 : (0 : ℝ) < w (weighted_sum_on_count_fibre f.discr f.leadingCoeff : K) :=
    w.pos (by exact_mod_cast (count_fiber_sum_pos _ _).ne')
  push_cast
  rw [map_div₀, map_pow, div_le_iff₀ (pow_pos hP0 _)]
  by_cases h : w (weighted_sum_on_count_fibre f.discr f.leadingCoeff : K) = 1
  · rw [h, one_pow, mul_one]
    exact h1
  · have hD1 : w (f.discr : K) = 1 := by
      rcases abs_eq_one_or_of_coprime w hw (coprime_weighted_fibre_sums hD f.leadingCoeff) with h' | h'
      · simp only [Int.cast_natCast] at h'
        exact absurd h' h
      · exact h'
    have hle : w (f.leadingCoeff : K) ≤ w (weighted_sum_on_count_fibre f.discr f.leadingCoeff : K) := by
      have := exponent_le_of_prime_pow_dvd w hw (fiber_weight_dvd f.discr f.leadingCoeff)
      simpa only [Int.cast_natCast] using this
    rw [hD1] at h2 ⊢
    have h_le_4083 : 1 ≤ w (f.leadingCoeff : K) * eq_pairing_of_step_bounds w α :=
      (pow_le_pow_iff_left₀ zero_le_one (mul_nonneg (w.nonneg _) hW) two_ne_zero).mp
        (by simpa using h2)
    have h_loc_19122 : 1 ≤ eq_pairing_of_step_bounds w α * w (weighted_sum_on_count_fibre f.discr f.leadingCoeff : K) := by
      nlinarith
    rw [← mul_pow]
    exact one_le_pow₀ h_loc_19122

lemma normalized_discriminant_bound {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : nonarchimedean_discriminant_bounds) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (α : Fin d → K) (hα : is_root_family f α) :
    w ((((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2 : ℚ)) : K) ≤ eq_pairing_of_step_bounds w α ^ 2 := by
  obtain ⟨-, h2, -⟩ := hL K w f d α hw (by omega) hf hα
  have h_ne_zero_861 : (0 : ℝ) < w (f.leadingCoeff : K) :=
    w.pos (by exact_mod_cast leadingCoeff_ne_zero.mpr hf)
  push_cast
  rw [map_div₀, map_pow, div_le_iff₀ (pow_pos h_ne_zero_861 _)]
  nlinarith

end absolute_value_sum_bound_holds

namespace absolute_value_sum_bound_holds

lemma degree_mul_discriminant_bound {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : nonarchimedean_discriminant_bounds) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (hD : f.discr ≠ 0) (α : Fin d → K) (hα : is_root_family f α) :
    w ((((d : ℚ) * f.discr / ((f.leadingCoeff : ℚ) * (weighted_sum_on_count_fibre f.leadingCoeff f.discr : ℚ)) : ℚ)) :
      K) ≤ eq_pairing_of_step_bounds w α ^ 1 := by
  obtain ⟨-, h2, h3⟩ := hL K w f d α hw (by omega) hf hα
  have hW : 0 ≤ eq_pairing_of_step_bounds w α := Real.iSup_nonneg fun _ => w.nonneg _
  have h_ne_zero_861 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have h_lt_62 : (0 : ℝ) < w (f.leadingCoeff : K) := w.pos (by exact_mod_cast h_ne_zero_861)
  have h_mem_1693 : (0 : ℝ) < w (f.discr : K) := w.pos (by exact_mod_cast hD)
  have hP0 : (0 : ℝ) < w (weighted_sum_on_count_fibre f.leadingCoeff f.discr : K) :=
    w.pos (by exact_mod_cast (count_fiber_sum_pos _ _).ne')
  have exists_normalized_moment_derivative := nat_cast_le_one_of_nonarchimedean_1 w hw d
  have hD1 := int_cast_abs_le_one_of_nonarchimedean w hw f.discr
  have hA1 := int_cast_abs_le_one_of_nonarchimedean w hw f.leadingCoeff
  have h_loc_20383 := w.nonneg (d : K)
  push_cast
  rw [map_div₀, map_mul, map_mul, pow_one, div_le_iff₀ (mul_pos h_lt_62 hP0)]
  by_cases hA : w (f.leadingCoeff : K) < 1
  · have hP : w (weighted_sum_on_count_fibre f.leadingCoeff f.discr : K) = 1 := by
      rcases abs_eq_one_or_of_coprime w hw (coprime_weighted_fibre_sums h_ne_zero_861 f.discr) with h | h
      · simpa only [Int.cast_natCast] using h
      · exact absurd h hA.ne
    rw [hP, mul_one]
    have := le_of_le_one_of_le_sq hD1 (mul_nonneg h_lt_62.le hW) h2
    nlinarith
  · have hA' : w (f.leadingCoeff : K) = 1 := le_antisymm hA1 (not_lt.mp hA)
    rw [hA', one_mul] at h2 ⊢
    have hle_118 : w (f.discr : K) ≤ w (weighted_sum_on_count_fibre f.leadingCoeff f.discr : K) := by
      have := exponent_le_of_prime_pow_dvd w hw (fiber_weight_dvd f.leadingCoeff f.discr)
      simpa only [Int.cast_natCast] using this
    by_cases polynomial_condition_6 : 1 ≤ eq_pairing_of_step_bounds w α
    · nlinarith
    · push Not at polynomial_condition_6
      have h_le_2676 : eq_pairing_of_step_bounds w α ^ 2 ≤ eq_pairing_of_step_bounds w α := by nlinarith
      have h_loc_21799 : w (f.discr : K) < 1 := by nlinarith
      obtain ⟨l, hl, h_le_8600, hwl⟩ := exists_prime_dvd_of_abs_lt_one w hw hD h_loc_21799
      have h_loc_10252 : ¬ (l : ℤ) ∣ f.leadingCoeff := fun h => by
        have := exponent_le_of_prime_pow_dvd w hw h
        simp only [Int.cast_natCast] at this
        linarith
      rw [abs_eq_of_prime_dvd w hw hD hl h_le_8600 h_loc_10252 hwl]
      have h_lt_1295 : (0 : ℝ) < w (l : K) := w.pos (by exact_mod_cast hl.ne_zero)
      by_cases hdl : w (d : K) < 1
      · have h_diff_61 : (l : ℤ) ∣ (d : ℤ) := by
          by_contra hnd
          have hcop : IsCoprime (l : ℤ) (d : ℤ) :=
            Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hl).mpr
              fun h => hnd (Int.natCast_dvd_natCast.mpr h))
          rcases abs_eq_one_or_of_coprime w hw hcop with h | h <;> simp only [Int.cast_natCast] at h <;>
            linarith
        have h_le_4336 : w (d : K) ≤ w (l : K) := by
          have := exponent_le_of_prime_pow_dvd w hw h_diff_61
          simpa only [Int.cast_natCast] using this
        nlinarith
      · have hd' : w (d : K) = 1 := le_antisymm exists_normalized_moment_derivative (not_lt.mp hdl)
        have h_loc_24669 := h3 l hl hwl (by rw [map_mul, hd', hA', one_mul]) polynomial_condition_6
        have ten_101 : w (l : K) ^ (d - 1) ≤ w (l : K) ^ 2 :=
          pow_le_pow_of_le_one h_lt_1295.le hwl.le (by omega)
        have := le_mul_of_le_both_sq h_mem_1693.le h_lt_1295.le hW (by linarith) h2
        rw [hd']
        nlinarith

end absolute_value_sum_bound_holds

namespace absolute_value_sum_bound_holds

lemma mem_specialized_roots_iff_1 {f : ℤ[X]} {α : ℂ} (h : α ∈ f.rootSet ℂ) :
    α ∈ (f.map (algebraMap ℤ ℂ)).roots := by
  classical
  rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.aroots_def] at h
  exact h

lemma gaussian_pair_bound {s : Multiset ℂ} {α β : ℂ} (ha : α ∈ s) (hb : β ∈ s) (eva_108 : α ≠ β) :
    α ::ₘ β ::ₘ 0 ≤ s := by
  refine (Multiset.le_iff_subset (by simp [eva_108])).mpr fun x hx => ?_
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
  rcases hx with rfl | rfl <;> assumption

lemma small_linear_combination_indices {f : ℤ[X]} (hf : f.natDegree ≤ 1) {α β : ℂ} (ha : α ∈ f.rootSet ℂ)
    (hb : β ∈ f.rootSet ℂ) : α = β := by
  by_contra eva_108
  have h := Multiset.card_le_card (gaussian_pair_bound (mem_specialized_roots_iff_1 ha) (mem_specialized_roots_iff_1 hb) eva_108)
  have h2 := Polynomial.card_roots' (f.map (algebraMap ℤ ℂ))
  rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)] at h2
  simp only [Multiset.card_cons, Multiset.card_zero] at h
  omega

lemma quadratic_discr_eq_leading_mul_diff_sq (h_loc_19178 : absolute_value_bound_condition_1) {f : ℤ[X]} (hfd : f.natDegree = 2) {α β : ℂ}
    (ha : α ∈ f.rootSet ℂ) (hb : β ∈ f.rootSet ℂ) (eva_108 : α ≠ β) :
    (f.discr : ℂ) = (f.leadingCoeff : ℂ) ^ 2 * (α - β) ^ 2 := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd
  have hinj : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
  have hgd : (f.map (algebraMap ℤ ℂ)).natDegree = 2 := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, hfd]
  have hcard : Multiset.card (f.map (algebraMap ℤ ℂ)).roots = (f.map (algebraMap ℤ ℂ)).natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)
  have hroots : (f.map (algebraMap ℤ ℂ)).roots = α ::ₘ β ::ₘ 0 :=
    (Multiset.eq_of_le_of_card_le (gaussian_pair_bound (mem_specialized_roots_iff_1 ha) (mem_specialized_roots_iff_1 hb) eva_108)
      (by rw [hcard, hgd]; simp)).symm
  have hIs : is_root_family f ![α, β] := by
    unfold is_root_family
    have := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [hroots, Polynomial.leadingCoeff_map_of_injective hinj] at this
    rw [← this]
    simp [Fin.prod_univ_two]
  obtain ⟨-, h⟩ := h_loc_19178 ℤ ℂ f 2 ![α, β] hf hIs
  have e0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have e1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp [Fin.prod_univ_two, e0, e1] at h
  exact h

end absolute_value_sum_bound_holds

namespace absolute_value_sum_bound_holds

lemma le_mul_min_mul {x B a b r : ℝ} (ha : x ≤ B * a * r) (hb : x ≤ B * b * r) :
    x ≤ B * min a b * r := by
  rcases min_cases a b with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption

lemma product_bound_of_factorization_1 {x Int_101 R h_arg_12237 lie_representation_prod P Y exists_continuous_polynomial_divided_difference : ℝ} (hBc : 0 ≤ Int_101) (h_le_3574 : 0 ≤ h_arg_12237) (h_loc_7313 : 0 ≤ lie_representation_prod)
    (hY : 0 ≤ Y) (hP : 0 < P) (hd : 1 ≤ exists_continuous_polynomial_divided_difference) (hR : R = lie_representation_prod * P)
    (h : x ≤ Int_101 * (R * h_arg_12237) * (Y / P)) : x ≤ Int_101 * exists_continuous_polynomial_divided_difference * (lie_representation_prod * Y) * h_arg_12237 := by
  have e : Int_101 * (lie_representation_prod * P * h_arg_12237) * (Y / P) = Int_101 * (lie_representation_prod * Y) * h_arg_12237 := by
    field_simp
  rw [hR, e] at h
  have : 0 ≤ Int_101 * (lie_representation_prod * Y) * h_arg_12237 := by positivity
  nlinarith

lemma product_bound_of_nonneg {x Int_101 R h_arg_12237 valuation_algebra_map lie_representation_prod Y a exists_continuous_polynomial_divided_difference : ℝ} (hBc : 0 ≤ Int_101) (h_le_3574 : 0 ≤ h_arg_12237) (hY : 0 ≤ Y)
    (ha : 0 < a) (hd : 1 ≤ exists_continuous_polynomial_divided_difference) (hR : R ≤ valuation_algebra_map * lie_representation_prod) (hlo_118 : 0 ≤ R)
    (h : x ≤ Int_101 * (R * h_arg_12237) * (Y / a)) : a * x ≤ Int_101 * exists_continuous_polynomial_divided_difference * valuation_algebra_map * (lie_representation_prod * Y) * h_arg_12237 := by
  have e : a * (Int_101 * (R * h_arg_12237) * (Y / a)) = Int_101 * R * Y * h_arg_12237 := by
    field_simp
  have h1 : a * x ≤ Int_101 * R * Y * h_arg_12237 := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left h ha.le
  have h2 : Int_101 * R * Y * h_arg_12237 ≤ Int_101 * (valuation_algebra_map * lie_representation_prod) * Y * h_arg_12237 := by
    gcongr
  have : 0 ≤ Int_101 * (valuation_algebra_map * lie_representation_prod) * Y * h_arg_12237 := by
    have : 0 ≤ valuation_algebra_map * lie_representation_prod := le_trans hlo_118 hR
    positivity
  nlinarith

lemma product_bound_of_factorization {x Int_101 R h_arg_12237 valuation_algebra_map P Y a exists_continuous_polynomial_divided_difference : ℝ} (hBc : 0 ≤ Int_101) (h_le_3574 : 0 ≤ h_arg_12237) (hY : 0 ≤ Y)
    (ha : 0 < a) (hP : 0 < P) (hd : 0 ≤ exists_continuous_polynomial_divided_difference) (h_le_1793 : valuation_algebra_map ≤ a) (hR : R = valuation_algebra_map * P)
    (h : x ≤ Int_101 * (R * h_arg_12237) * (exists_continuous_polynomial_divided_difference * Y / (a * P))) :
    a * x ≤ Int_101 * exists_continuous_polynomial_divided_difference * valuation_algebra_map * Y * h_arg_12237 ∧ x ≤ Int_101 * exists_continuous_polynomial_divided_difference * Y * h_arg_12237 := by
  have e : a * (Int_101 * (valuation_algebra_map * P * h_arg_12237) * (exists_continuous_polynomial_divided_difference * Y / (a * P))) = Int_101 * exists_continuous_polynomial_divided_difference * valuation_algebra_map * Y * h_arg_12237 := by
    field_simp
  rw [hR] at h
  have h1 : a * x ≤ Int_101 * exists_continuous_polynomial_divided_difference * valuation_algebra_map * Y * h_arg_12237 := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left h ha.le
  refine ⟨h1, ?_⟩
  have h2 : Int_101 * exists_continuous_polynomial_divided_difference * valuation_algebra_map * Y * h_arg_12237 ≤ a * (Int_101 * exists_continuous_polynomial_divided_difference * Y * h_arg_12237) := by
    have : 0 ≤ Int_101 * exists_continuous_polynomial_divided_difference * Y * h_arg_12237 := by positivity
    nlinarith
  have h3 : a * x ≤ a * (Int_101 * exists_continuous_polynomial_divided_difference * Y * h_arg_12237) := le_trans h1 h2
  exact le_of_mul_le_mul_left h3 ha

end absolute_value_sum_bound_holds

namespace absolute_value_sum_bound_holds

lemma exists_rescaled_parameter_bounds (h_loc_19178 : absolute_value_bound_condition_1) (hS : SearchEncodingBounds) {f : ℤ[X]} (hfd : f.natDegree = 2)
    (hD : f.discr ≠ 0) {α β : ℂ} (ha : α ∈ f.rootSet ℂ) (hb : β ∈ f.rootSet ℂ) (ε : ℝ)
    (hε : 0 < ε) :
    ‖α - β‖ ≤ 1 * integer_polynomial_height_1 f * inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ 1 * inv_product_pos_and_le_inv_mul_pow f.leadingCoeff *
        min |(f.discr : ℝ)| (inv_product_pos_and_le_inv_mul_pow f.discr * √|(f.discr : ℝ)|) *
          inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ ε := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd
  have h_ne_zero_861 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hA1 : 1 ≤ |(f.leadingCoeff : ℝ)| := by exact_mod_cast Int.one_le_abs h_ne_zero_861
  have hD1 : 1 ≤ |(f.discr : ℝ)| := by exact_mod_cast Int.one_le_abs hD
  have det_eq_weight_two_minor : √|(f.discr : ℝ)| ^ 2 = |(f.discr : ℝ)| := Real.sq_sqrt (abs_nonneg _)
  have hs0 : 0 ≤ √|(f.discr : ℝ)| := Real.sqrt_nonneg _
  have h_loc_15195 : √|(f.discr : ℝ)| ≤ |(f.discr : ℝ)| := by nlinarith
  have key : |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ √|(f.discr : ℝ)| := by
    by_cases eva_108 : α = β
    · rw [eva_108, sub_self, norm_zero, mul_zero]
      exact hs0
    · have h := congrArg norm (quadratic_discr_eq_leading_mul_diff_sq h_loc_19178 hfd ha hb eva_108)
      simp only [norm_mul, norm_pow, Complex.norm_intCast] at h
      have : (|(f.leadingCoeff : ℝ)| * ‖α - β‖) ^ 2 = √|(f.discr : ℝ)| ^ 2 := by
        rw [mul_pow, ← h, det_eq_weight_two_minor]
      exact le_of_eq ((pow_left_inj₀ (by positivity) hs0 two_ne_zero).mp this)
  have hx0 : 0 ≤ ‖α - β‖ := norm_nonneg _
  have hx : ‖α - β‖ ≤ √|(f.discr : ℝ)| := by nlinarith
  have hR : 1 ≤ inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ ε := Real.one_le_rpow (hS.1 _).1 hε.le
  have h_le_1793 : 1 ≤ inv_product_pos_and_le_inv_mul_pow f.leadingCoeff := (hS.1 _).1
  have h_loc_7313 : 1 ≤ inv_product_pos_and_le_inv_mul_pow f.discr := (hS.1 _).1
  have hdb : integer_polynomial_height_1 f = min |(f.discr : ℝ)| (inv_product_pos_and_le_inv_mul_pow f.discr * √|(f.discr : ℝ)|) := by
    unfold integer_polynomial_height_1
    rw [hfd, Real.sqrt_eq_rpow]
    norm_num
  have hm : √|(f.discr : ℝ)| ≤ min |(f.discr : ℝ)| (inv_product_pos_and_le_inv_mul_pow f.discr * √|(f.discr : ℝ)|) :=
    le_min h_loc_15195 (by nlinarith)
  have hm0 := le_trans hs0 hm
  have h_loc_15205 : 1 ≤ inv_product_pos_and_le_inv_mul_pow f.leadingCoeff * inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ ε := by nlinarith
  rw [hdb]
  constructor
  · nlinarith
  · nlinarith

end absolute_value_sum_bound_holds

theorem absolute_value_sum_bound_holds : absolute_value_sum_bound := by
  intro h_loc_19178 hS hL hC d ε hε
  rcases lt_or_ge d 3 with hd | hd
  · by_cases has_deriv_at_linear_mul_difference : d = 2
    · subst has_deriv_at_linear_mul_difference
      exact ⟨1, fun f hfd hD α hα β hβ => absolute_value_sum_bound_holds.exists_rescaled_parameter_bounds h_loc_19178 hS hfd hD hα hβ ε hε⟩
    · refine ⟨0, fun f hfd hD α hα β hβ => ?_⟩
      rw [absolute_value_sum_bound_holds.small_linear_combination_indices (by omega) hα hβ]
      simp
  · obtain ⟨Int_101, h_le_7215, hBc⟩ := hC d ε hε
    refine ⟨Int_101 * d, fun f hfd hD α hα β hβ => ?_⟩
    have hf : f ≠ 0 := by rintro rfl; simp at hfd; omega
    have h_ne_zero_861 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
    have hN : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
    have hP1 : (0 : ℝ) < (absolute_value_sum_bound_holds.weighted_sum_on_count_fibre f.discr f.leadingCoeff : ℝ) := by
      exact_mod_cast absolute_value_sum_bound_holds.count_fiber_sum_pos _ _
    have h_loc_4302 : (0 : ℝ) < (absolute_value_sum_bound_holds.weighted_sum_on_count_fibre f.leadingCoeff f.discr : ℝ) := by
      exact_mod_cast absolute_value_sum_bound_holds.count_fiber_sum_pos _ _
    have h_lt_84 : 0 < |(f.leadingCoeff : ℝ)| := abs_pos.mpr (by exact_mod_cast h_ne_zero_861)
    have r1 := hBc f (d * (d - 1))
      ((f.discr : ℚ) / (absolute_value_sum_bound_holds.weighted_sum_on_count_fibre f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1))) hfd hD hN
      (div_ne_zero (by exact_mod_cast hD)
        (pow_ne_zero _ (by exact_mod_cast (absolute_value_sum_bound_holds.count_fiber_sum_pos _ _).ne')))
      (fun K _ _ γ w hγ =>
        absolute_value_sum_bound_holds.normalized_discriminant_bound_of_ne_zero w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ) α hα β hβ
    have r2 := hBc f 2 ((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2) hfd hD two_pos
      (div_ne_zero (by exact_mod_cast hD) (pow_ne_zero _ (by exact_mod_cast h_ne_zero_861)))
      (fun K _ _ γ w hγ =>
        absolute_value_sum_bound_holds.normalized_discriminant_bound w.1 (fun x y => w.add_le x y) hL f hd hf γ hγ) α hα β hβ
    have add_le_mul_add_div := hBc f 1 ((d : ℚ) * f.discr /
        ((f.leadingCoeff : ℚ) * (absolute_value_sum_bound_holds.weighted_sum_on_count_fibre f.leadingCoeff f.discr : ℚ))) hfd hD one_pos
      (div_ne_zero (mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) (by exact_mod_cast hD))
        (mul_ne_zero (by exact_mod_cast h_ne_zero_861)
          (by exact_mod_cast (absolute_value_sum_bound_holds.count_fiber_sum_pos _ _).ne')))
      (fun K _ _ γ w hγ =>
        absolute_value_sum_bound_holds.degree_mul_discriminant_bound w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ) α hα β hβ
    have hS1 := hS.1
    have hR1 : 1 ≤ inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) := (hS1 _).1
    have h_loc_23339 : inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ (1 + ε) =
        inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) * inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ ε :=
      Real.rpow_one_add' (by linarith) (by linarith)
    have h_le_3574 : 0 ≤ inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ ε := Real.rpow_nonneg (by linarith) _
    have hRA := absolute_value_sum_bound_holds.combined_cover_eq_max h_ne_zero_861 hD
    have h_loc_13804 : inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) =
        inv_product_pos_and_le_inv_mul_pow f.discr * absolute_value_sum_bound_holds.weighted_sum_on_count_fibre f.discr f.leadingCoeff := by
      rw [mul_comm]
      exact absolute_value_sum_bound_holds.combined_cover_eq_max hD h_ne_zero_861
    have h_loc_14013 : inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ≤ inv_product_pos_and_le_inv_mul_pow f.leadingCoeff * inv_product_pos_and_le_inv_mul_pow f.discr :=
      (hS1 _).2.2 _
    have h_le_5480 : 1 ≤ inv_product_pos_and_le_inv_mul_pow f.discr := (hS1 _).1
    have h_le_3472 : inv_product_pos_and_le_inv_mul_pow f.leadingCoeff ≤ |(f.leadingCoeff : ℝ)| := (hS1 _).2.1 h_ne_zero_861
    have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    rw [h_loc_23339] at r1 r2 add_le_mul_add_div
    simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
      abs_div, abs_pow, abs_mul, Nat.abs_cast] at r1 r2 add_le_mul_add_div
    rw [Real.div_rpow (abs_nonneg _) (by positivity),
      Real.pow_rpow_inv_natCast hP1.le hN.ne'] at r1
    rw [Real.div_rpow (abs_nonneg _) (by positivity),
      Real.pow_rpow_inv_natCast (abs_nonneg _) two_ne_zero] at r2
    rw [Nat.cast_one, inv_one, Real.rpow_one] at add_le_mul_add_div
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((d * (d - 1) : ℕ) : ℝ)⁻¹ = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, one_div]
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad] at r1
    have hsq : √|(f.discr : ℝ)| = |(f.discr : ℝ)| ^ (((2 : ℕ) : ℝ)⁻¹) := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    rw [← hsq] at r2
    have evr_100 := absolute_value_sum_bound_holds.product_bound_of_factorization_1 h_le_7215 h_le_3574 (by linarith) (by positivity) hP1 exists_normalized_moment_derivative h_loc_13804 r1
    have blm_100 := absolute_value_sum_bound_holds.product_bound_of_nonneg h_le_7215 h_le_3574 (Real.sqrt_nonneg _) h_lt_84 exists_normalized_moment_derivative h_loc_14013
      (by linarith) r2
    obtain ⟨def_100, par_102⟩ := absolute_value_sum_bound_holds.product_bound_of_factorization h_le_7215 h_le_3574 (abs_nonneg _) h_lt_84 h_loc_4302
      (by linarith) h_le_3472 hRA add_le_mul_add_div
    unfold integer_polynomial_height_1
    rw [hfd]
    exact ⟨absolute_value_sum_bound_holds.le_mul_min_mul par_102 evr_100, absolute_value_sum_bound_holds.le_mul_min_mul def_100 blm_100⟩

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

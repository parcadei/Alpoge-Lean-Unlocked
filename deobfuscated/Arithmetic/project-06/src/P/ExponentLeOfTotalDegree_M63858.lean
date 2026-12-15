module
public import P.MatrixFourierTransform_M19468

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

private noncomputable def laurent_coefficient_transform (f : LaurentSeries ℂ) : LaurentSeries ℂ where
  coeff n := n * f.coeff n
  isPWO_support' := f.isPWO_support.mono fun n hn => by
    simp only [Function.mem_support, ne_eq, HahnSeries.mem_support] at hn ⊢
    exact right_ne_zero_of_mul hn

private theorem euler_derivative_coeff (f : LaurentSeries ℂ) (n : ℤ) : (laurent_coefficient_transform f).coeff n = n * f.coeff n :=
  rfl

private theorem support_euler_deriv_subset (f : LaurentSeries ℂ) : (laurent_coefficient_transform f).support ⊆ f.support :=
  fun n hn => by
    rw [HahnSeries.mem_support, euler_derivative_coeff] at hn
    exact (HahnSeries.mem_support _ _).2 (right_ne_zero_of_mul hn)

private theorem euler_deriv_add (f g : LaurentSeries ℂ) : laurent_coefficient_transform (f + g) = laurent_coefficient_transform f + laurent_coefficient_transform g := by
  ext n
  simp only [euler_derivative_coeff, HahnSeries.coeff_add, mul_add]

private theorem coeff_constant_mul_laurent (c : ℂ) (f : LaurentSeries ℂ) (n : ℤ) :
    (algebraMap ℂ (LaurentSeries ℂ) c * f).coeff n = c * f.coeff n := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private theorem euler_deriv_const_mul (c : ℂ) (f : LaurentSeries ℂ) :
    laurent_coefficient_transform (algebraMap ℂ (LaurentSeries ℂ) c * f) = algebraMap ℂ (LaurentSeries ℂ) c * laurent_coefficient_transform f := by
  ext n
  rw [euler_derivative_coeff, coeff_constant_mul_laurent, coeff_constant_mul_laurent, euler_derivative_coeff]
  ring

private theorem euler_deriv_one : laurent_coefficient_transform 1 = 0 := by
  ext n
  rw [euler_derivative_coeff, HahnSeries.coeff_one, HahnSeries.coeff_zero]
  split_ifs with h <;> simp [h]

private theorem euler_deriv_mul (f g : LaurentSeries ℂ) :
    laurent_coefficient_transform (f * g) = laurent_coefficient_transform f * g + f * laurent_coefficient_transform g := by
  ext n
  rw [HahnSeries.coeff_add, HahnSeries.coeff_mul_left' f.isPWO_support (support_euler_deriv_subset f),
    HahnSeries.coeff_mul_right' g.isPWO_support (support_euler_deriv_subset g), euler_derivative_coeff,
    HahnSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun weighted_polynomial_degree hij => ?_
  obtain ⟨-, -, hsum⟩ := Finset.mem_antidiagonal.1 hij
  rw [euler_derivative_coeff, euler_derivative_coeff, ← hsum]
  push_cast
  ring

private theorem euler_deriv_constant_coeff_zero (f : LaurentSeries ℂ) : (laurent_coefficient_transform f).coeff 0 = 0 := by
  simp [euler_derivative_coeff]

private theorem mul_euler_deriv_pow (J : LaurentSeries ℂ) (n : ℕ) :
    J * laurent_coefficient_transform (J ^ n) = (n : LaurentSeries ℂ) * (J ^ n * laurent_coefficient_transform J) := by
  induction n with
  | zero => simp [euler_deriv_one]
  | succ n ih =>
    rw [pow_succ, euler_deriv_mul]
    push_cast
    linear_combination J * ih

private theorem laurent_coeff_nat_cast_mul (k : ℕ) (x : LaurentSeries ℂ) (n : ℤ) :
    ((k : LaurentSeries ℂ) * x).coeff n = k * x.coeff n := by
  rw [← nsmul_eq_mul, HahnSeries.coeff_smul, nsmul_eq_mul]

private theorem constant_coeff_pow_mul_euler_deriv_pow {J : LaurentSeries ℂ} (blo_104 : J ≠ 0) (k a : ℕ) :
    (J ^ k * laurent_coefficient_transform (J ^ a)).coeff 0 = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [euler_deriv_one]
  have key : ((k + a : ℕ) : LaurentSeries ℂ) * (J ^ k * laurent_coefficient_transform (J ^ a)) =
      (a : LaurentSeries ℂ) * laurent_coefficient_transform (J ^ (k + a)) := by
    refine mul_left_cancel₀ blo_104 ?_
    linear_combination ((k + a : ℕ) : LaurentSeries ℂ) * J ^ k * mul_euler_deriv_pow J a -
      (a : LaurentSeries ℂ) * mul_euler_deriv_pow J (k + a)
  have := congrArg (fun x : LaurentSeries ℂ => x.coeff 0) key
  simp only [laurent_coeff_nat_cast_mul, euler_deriv_constant_coeff_zero, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast (by omega : k + a ≠ 0))

private theorem constant_coeff_pow_mul_euler_deriv_aeval {J : LaurentSeries ℂ} (blo_104 : J ≠ 0)
    (P : Polynomial ℂ) (k : ℕ) : (J ^ k * laurent_coefficient_transform (Polynomial.aeval J P)).coeff 0 = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, euler_deriv_add, mul_add, HahnSeries.coeff_add, hP, hQ, add_zero]
  | monomial a c =>
    rw [Polynomial.aeval_monomial, euler_deriv_const_mul, mul_left_comm, coeff_constant_mul_laurent,
      constant_coeff_pow_mul_euler_deriv_pow blo_104, mul_zero]

private theorem exponent_le_of_total_degree {x : LaurentSeries ℂ} {a n : ℤ} (hx : ∀ m < a, x.coeff m = 0)
    (hn : n ∈ x.support) : a ≤ n := by
  by_contra h
  exact (HahnSeries.mem_support _ _).1 hn (hx n (not_le.1 h))

private theorem coeff_mul_eq_zero_below_order {x y : LaurentSeries ℂ} {a b : ℤ} (hx : ∀ m < a, x.coeff m = 0)
    (hy : ∀ m < b, y.coeff m = 0) {n : ℤ} (hn : n < a + b) : (x * y).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun weighted_polynomial_degree hij => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hij
  have := exponent_le_of_total_degree hx h1
  have := exponent_le_of_total_degree hy h2
  omega

private theorem coeff_mul_of_vanish_below {x y : LaurentSeries ℂ} {a b : ℤ} (hx : ∀ m < a, x.coeff m = 0)
    (hy : ∀ m < b, y.coeff m = 0) : (x * y).coeff (a + b) = x.coeff a * y.coeff b := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (a, b) (fun weighted_polynomial_degree hij eva_108 => ?_) (fun hab => ?_)
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hij
    have := exponent_le_of_total_degree hx h1
    have := exponent_le_of_total_degree hy h2
    exact absurd (Prod.ext (by omega) (by omega)) eva_108
  · by_cases ha : x.coeff a = 0
    · rw [ha, zero_mul]
    by_cases hb : y.coeff b = 0
    · rw [hb, mul_zero]
    exact absurd (Finset.mem_antidiagonal.2 ⟨(HahnSeries.mem_support _ _).2 ha,
      (HahnSeries.mem_support _ _).2 hb, rfl⟩) hab

private theorem coeff_pow_eq_next_coeff {J : LaurentSeries ℂ} (blo_104 : J.coeff (-1) = 1)
    (hJ' : ∀ n < -1, J.coeff n = 0) (a : ℕ) :
    (J ^ a).coeff (-(a : ℤ)) = 1 ∧ ∀ n < -(a : ℤ), (J ^ a).coeff n = 0 := by
  induction a with
  | zero =>
    refine ⟨by simp, fun n hn => ?_⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs with h0
    · exact absurd h0 (by omega)
    · rfl
  | succ a ih =>
    rw [pow_succ]
    refine ⟨?_, fun n hn => coeff_mul_eq_zero_below_order ih.2 hJ' (by omega)⟩
    have e : -((a + 1 : ℕ) : ℤ) = -(a : ℤ) + -1 := by push_cast; ring
    rw [e, coeff_mul_of_vanish_below ih.2 hJ', ih.1, blo_104, one_mul]

private theorem coeff_euler_deriv_aeval_monomial (J : LaurentSeries ℂ) (a : ℕ) (c : ℂ) (n : ℤ) :
    (laurent_coefficient_transform (Polynomial.aeval J (Polynomial.monomial a c))).coeff n = c * (n * (J ^ a).coeff n) := by
  rw [Polynomial.aeval_monomial, euler_derivative_coeff, coeff_constant_mul_laurent]
  ring

private theorem exists_polynomial_euler_primitive {J : LaurentSeries ℂ} (blo_104 : J.coeff (-1) = 1)
    (hJ' : ∀ n < -1, J.coeff n = 0) (N : ℕ) :
    ∀ h : LaurentSeries ℂ, (∀ k : ℕ, (J ^ k * h).coeff 0 = 0) → (∀ n < -(N : ℤ), h.coeff n = 0) →
      ∃ P : Polynomial ℂ, laurent_coefficient_transform (Polynomial.aeval J P) = h := by
  have h_loc_16021 : J ≠ 0 := fun h0 => by simp [h0] at blo_104
  induction N with
  | zero =>
    intro h hh hei_109
    refine ⟨0, ?_⟩
    rw [map_zero]
    by_contra eva_108
    have hne' : h ≠ 0 := fun h0 => eva_108 (by
      rw [h0]; ext n; rw [euler_derivative_coeff, HahnSeries.coeff_zero, mul_zero])
    have hm : h.coeff h.order ≠ 0 :=
      HahnSeries.leadingCoeff_eq (x := h) ▸ HahnSeries.leadingCoeff_ne_zero.2 hne'
    have h0 : h.coeff 0 = 0 := by simpa using hh 0
    have hpos : 0 < h.order := by
      rcases lt_trichotomy h.order 0 with h1 | h1 | h1
      · exact absurd (hei_109 _ (by simpa using h1)) hm
      · exact absurd (h1 ▸ h0) hm
      · exact h1
    have key := coeff_mul_of_vanish_below (y := h) (b := h.order) (coeff_pow_eq_next_coeff blo_104 hJ' h.order.toNat).2
      (fun m hm' => HahnSeries.coeff_eq_zero_of_lt_order hm')
    rw [(coeff_pow_eq_next_coeff blo_104 hJ' h.order.toNat).1, one_mul, Int.toNat_of_nonneg hpos.le,
      neg_add_cancel] at key
    exact hm (key ▸ hh h.order.toNat)
  | succ N ih =>
    intro h hh hei_109
    obtain ⟨c, hc⟩ : ∃ c, h.coeff (-((N + 1 : ℕ) : ℤ)) = c := ⟨_, rfl⟩
    set Q : Polynomial ℂ := Polynomial.monomial (N + 1) (-(c / (N + 1)))
    obtain ⟨P, hP⟩ := ih (h - laurent_coefficient_transform (Polynomial.aeval J Q))
      (fun k => by
        rw [mul_sub, HahnSeries.coeff_sub, hh, constant_coeff_pow_mul_euler_deriv_aeval h_loc_16021, sub_zero])
      (fun n hn => by
        rw [HahnSeries.coeff_sub, coeff_euler_deriv_aeval_monomial]
        rcases lt_or_eq_of_le (show n ≤ -((N + 1 : ℕ) : ℤ) by omega) with h1 | h1
        · rw [hei_109 n h1, (coeff_pow_eq_next_coeff blo_104 hJ' (N + 1)).2 n h1]
          ring
        · rw [h1, hc, (coeff_pow_eq_next_coeff blo_104 hJ' (N + 1)).1]
          have : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
          push_cast
          field_simp
          ring)
    exact ⟨P + Q, by rw [map_add, euler_deriv_add, hP, sub_add_cancel]⟩

theorem exists_euler_primitive {J h : LaurentSeries ℂ} (blo_104 : J.coeff (-1) = 1)
    (hJ' : ∀ n < -1, J.coeff n = 0) (hh : ∀ k : ℕ, (J ^ k * h).coeff 0 = 0) :
    ∃ P : Polynomial ℂ, ∀ n : ℤ, h.coeff n = n * (Polynomial.aeval J P).coeff n := by
  obtain ⟨P, hP⟩ := exists_polynomial_euler_primitive blo_104 hJ' (-h.order).toNat h hh
    (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega))
  exact ⟨P, fun n => by rw [← hP, euler_derivative_coeff]⟩

end Corollaries_1

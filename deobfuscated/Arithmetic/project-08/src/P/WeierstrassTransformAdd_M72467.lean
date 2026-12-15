module
public import P.WeierstrassTransform_M74803

@[expose] public section

namespace Corollaries_1

open scoped Polynomial

variable {L : Type} [Field L]

private lemma rat_func_algebra_map_ne_zero {Q : L[X]} (hQ : Q ≠ 0) : algebraMap L[X] (RatFunc L) Q ≠ 0 := by
  intro h
  apply hQ
  apply RatFunc.algebraMap_injective L
  rw [h, map_zero]

private lemma rat_func_mul_denom (r : RatFunc L) :
    r * algebraMap L[X] (RatFunc L) r.denom = algebraMap L[X] (RatFunc L) r.num := by
  have h := RatFunc.num_div_denom r
  rw [div_eq_iff (rat_func_algebra_map_ne_zero r.denom_ne_zero)] at h
  exact h.symm

theorem rat_function_derivative_quotient (P Q : L[X]) (hQ : Q ≠ 0) :
    weierstrass_transform (algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q) =
      (algebraMap L[X] (RatFunc L) (Polynomial.derivative P) * algebraMap L[X] (RatFunc L) Q -
          algebraMap L[X] (RatFunc L) P *
            algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) /
        algebraMap L[X] (RatFunc L) Q ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r : RatFunc L,
      r = algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q := ⟨_, rfl⟩
  rw [← hr]
  have hQ' := rat_func_algebra_map_ne_zero hQ
  have hd' := rat_func_algebra_map_ne_zero r.denom_ne_zero
  have hm := rat_func_mul_denom r
  have hq : r * algebraMap L[X] (RatFunc L) Q = algebraMap L[X] (RatFunc L) P := by
    rw [hr, div_mul_cancel₀ _ hQ']
  have key : P * r.denom = r.num * Q := by
    apply RatFunc.algebraMap_injective L
    simp only [map_mul]
    linear_combination (-algebraMap L[X] (RatFunc L) r.denom) * hq +
      algebraMap L[X] (RatFunc L) Q * hm
  have commutator_of_weight_vector : Polynomial.derivative P * r.denom + P * Polynomial.derivative r.denom =
      Polynomial.derivative r.num * Q + r.num * Polynomial.derivative Q := by
    have := congrArg Polynomial.derivative key
    simpa only [Polynomial.derivative_mul] using this
  have e1 := congrArg (algebraMap L[X] (RatFunc L)) key
  have e2 := congrArg (algebraMap L[X] (RatFunc L)) commutator_of_weight_vector
  simp only [map_mul, map_add] at e1 e2
  unfold weierstrass_transform
  rw [div_eq_div_iff (pow_ne_zero 2 hd') (pow_ne_zero 2 hQ')]
  linear_combination (-(algebraMap L[X] (RatFunc L) r.denom * algebraMap L[X] (RatFunc L) Q)) * e2 +
    (algebraMap L[X] (RatFunc L) (Polynomial.derivative r.denom) * algebraMap L[X] (RatFunc L) Q +
      algebraMap L[X] (RatFunc L) r.denom *
        algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) * e1

theorem rational_derivative_quotient {r : RatFunc L} {P Q : L[X]} (hQ : Q ≠ 0)
    (h : r = algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q) :
    weierstrass_transform r =
      (algebraMap L[X] (RatFunc L) (Polynomial.derivative P) * algebraMap L[X] (RatFunc L) Q -
          algebraMap L[X] (RatFunc L) P *
            algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) /
        algebraMap L[X] (RatFunc L) Q ^ 2 := by
  rw [h]
  exact rat_function_derivative_quotient P Q hQ

theorem weierstrass_transform_polynomial (P : L[X]) :
    weierstrass_transform (algebraMap L[X] (RatFunc L) P) =
      algebraMap L[X] (RatFunc L) (Polynomial.derivative P) := by
  rw [rational_derivative_quotient (P := P) (Q := 1) one_ne_zero (by rw [map_one, div_one])]
  simp

theorem weierstrass_transform_const (c : L) : weierstrass_transform (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_C, weierstrass_transform_polynomial]
  simp

theorem weierstrass_transform_x : weierstrass_transform (RatFunc.X : RatFunc L) = 1 := by
  rw [← RatFunc.algebraMap_X, weierstrass_transform_polynomial]
  simp

theorem weierstrass_transform_zero : weierstrass_transform (0 : RatFunc L) = 0 := by
  have h := weierstrass_transform_polynomial (0 : L[X])
  simpa using h

theorem weierstrass_transform_constant (c : L) :
    weierstrass_transform (algebraMap L (RatFunc L) c) = 0 := by
  rw [IsScalarTower.algebraMap_apply L L[X] (RatFunc L) c, weierstrass_transform_polynomial]
  simp

private lemma rat_func_eq_num_div_denom (r : RatFunc L) :
    r = algebraMap L[X] (RatFunc L) r.num / algebraMap L[X] (RatFunc L) r.denom :=
  (RatFunc.num_div_denom r).symm

theorem weierstrass_transform_add (r s : RatFunc L) :
    weierstrass_transform (r + s) = weierstrass_transform r + weierstrass_transform s := by
  have h1 := r.denom_ne_zero
  have h2 := s.denom_ne_zero
  have a1 := rat_func_algebra_map_ne_zero h1
  have a2 := rat_func_algebra_map_ne_zero h2
  have hr := rat_func_mul_denom r
  have hs := rat_func_mul_denom s
  rw [rational_derivative_quotient h1 (rat_func_eq_num_div_denom r), rational_derivative_quotient h2 (rat_func_eq_num_div_denom s),
    rational_derivative_quotient (P := r.num * s.denom + s.num * r.denom) (mul_ne_zero h1 h2) (by
      rw [eq_div_iff (rat_func_algebra_map_ne_zero (mul_ne_zero h1 h2))]
      simp only [map_mul, map_add]
      linear_combination algebraMap L[X] (RatFunc L) s.denom * hr +
        algebraMap L[X] (RatFunc L) r.denom * hs)]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  field_simp
  ring

theorem weierstrass_transform_mul (r s : RatFunc L) :
    weierstrass_transform (r * s) = weierstrass_transform r * s + r * weierstrass_transform s := by
  have h1 := r.denom_ne_zero
  have h2 := s.denom_ne_zero
  have a1 := rat_func_algebra_map_ne_zero h1
  have a2 := rat_func_algebra_map_ne_zero h2
  have hr := rat_func_mul_denom r
  have hs := rat_func_mul_denom s
  have eval_append_rename_right := rat_func_eq_num_div_denom r
  have eval_sum_smul_basis := rat_func_eq_num_div_denom s
  rw [rational_derivative_quotient h1 eval_append_rename_right, rational_derivative_quotient h2 eval_sum_smul_basis,
    rational_derivative_quotient (P := r.num * s.num) (mul_ne_zero h1 h2) (by
      rw [eq_div_iff (rat_func_algebra_map_ne_zero (mul_ne_zero h1 h2))]
      simp only [map_mul]
      linear_combination (s * algebraMap L[X] (RatFunc L) s.denom) * hr +
        algebraMap L[X] (RatFunc L) r.num * hs)]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  clear eval_append_rename_right eval_sum_smul_basis
  set a := algebraMap L[X] (RatFunc L) r.num
  set b := algebraMap L[X] (RatFunc L) r.denom
  set c := algebraMap L[X] (RatFunc L) s.num
  set d := algebraMap L[X] (RatFunc L) s.denom
  set a' := algebraMap L[X] (RatFunc L) (Polynomial.derivative r.num)
  set b' := algebraMap L[X] (RatFunc L) (Polynomial.derivative r.denom)
  set c' := algebraMap L[X] (RatFunc L) (Polynomial.derivative s.num)
  set d' := algebraMap L[X] (RatFunc L) (Polynomial.derivative s.denom)
  clear_value a b c d a' b' c' d'
  rw [show r = a / b by rw [eq_div_iff a1]; exact hr,
    show s = c / d by rw [eq_div_iff a2]; exact hs]
  field_simp
  ring

theorem weierstrass_transform_const_mul (c : L) (r : RatFunc L) :
    weierstrass_transform (RatFunc.C c * r) = RatFunc.C c * weierstrass_transform r := by
  rw [weierstrass_transform_mul, weierstrass_transform_const, zero_mul, zero_add]

theorem weierstrass_transform_neg (r : RatFunc L) : weierstrass_transform (-r) = -weierstrass_transform r := by
  have h := weierstrass_transform_add r (-r)
  rw [add_neg_cancel, weierstrass_transform_zero] at h
  linear_combination -h

theorem weierstrass_transform_sub (r s : RatFunc L) :
    weierstrass_transform (r - s) = weierstrass_transform r - weierstrass_transform s := by
  rw [sub_eq_add_neg, weierstrass_transform_add, weierstrass_transform_neg, ← sub_eq_add_neg]

theorem weierstrass_transform_sum {ι : Type} (s : Finset ι) (f : ι → RatFunc L) :
    weierstrass_transform (∑ i ∈ s, f i) = ∑ i ∈ s, weierstrass_transform (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, weierstrass_transform_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, weierstrass_transform_add, ih]

theorem weierstrass_transform_pow (r : RatFunc L) (n : ℕ) :
    weierstrass_transform (r ^ n) = n * r ^ (n - 1) * weierstrass_transform r := by
  induction n with
  | zero =>
    rw [pow_zero, ← map_one (algebraMap L[X] (RatFunc L)), weierstrass_transform_polynomial]
    simp
  | succ n ih =>
    rw [pow_succ, weierstrass_transform_mul, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

theorem weierstrass_transform_aeval (I : RatFunc L) (P : L[X]) :
    weierstrass_transform (Polynomial.aeval I P) =
      Polynomial.aeval I (Polynomial.derivative P) * weierstrass_transform I := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, weierstrass_transform_add, hP, hQ, Polynomial.derivative_add, map_add,
      add_mul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      weierstrass_transform_mul, weierstrass_transform_pow, weierstrass_transform_constant]
    simp only [map_mul, map_natCast]
    ring

theorem weierstrass_derivation_div (r s : RatFunc L) (hs : s ≠ 0) :
    weierstrass_transform (r / s) = (weierstrass_transform r * s - r * weierstrass_transform s) / s ^ 2 := by
  have h := weierstrass_transform_mul (r / s) s
  have hc : r / s * s = r := div_mul_cancel₀ r hs
  rw [hc] at h
  rw [eq_div_iff (pow_ne_zero 2 hs)]
  linear_combination (-s) * h - weierstrass_transform s * hc

end Corollaries_1

import P.ModelLiftingPrinciples_M15797

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.MvPolynomialRename
open HahnSeries (single)

variable {R : Type} [CommRing R]

def laurent_series_of_coeffs (b M : ℕ) (c : ℕ → R) : R⸨X⸩ :=
  ∑ w ∈ Finset.range (M + 1), single ((w : ℤ) - b) (if w = 0 then 1 else c w)

open Classical in
def bivariate_series_polynomial (hF : finite_polynomial_family) (a b : ℕ) (y u : R⸨X⸩) : MvPolynomial (Fin 2) R :=
  if h : 0 < a ∧ 0 < b ∧ a.Coprime b ∧ laurent_series_condition a y ∧ laurent_series_condition b u then
    (hF R a b y u h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1.exists.choose else 0

open Classical in
def auxiliary_laurent_series (hF : finite_polynomial_family) (hP : integral_polynomial_condition_2) (a b : ℕ) (ta : R) (y u : R⸨X⸩) : R⸨X⸩ :=
  if h : 0 < a ∧ 0 < b ∧ (a : R) * ta = 1 ∧ laurent_series_condition a y ∧ bidegree_condition_1 a b (bivariate_series_polynomial hF a b y u) then
    (hP R a b ta y (bivariate_series_polynomial hF a b y u) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1.exists.choose else 0

def indexed_ring_term (g : ℕ) (t : R) (a : ℕ) : R := ((small g / a : ℕ) : R) * t

section Construction
variable (hF : finite_polynomial_family) (hP : integral_polynomial_condition_2) (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R)

def value_direct_sum_ge_log_card : ℕ → R⸨X⸩
  | 0 => single (-(2 * g : ℕ) : ℤ) 1
  | k + 1 => auxiliary_laurent_series hF hP (2 * g + k) (2 * g + k + 1) (indexed_ring_term g t (2 * g + k)) (value_direct_sum_ge_log_card k)
      (laurent_series_of_coeffs (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))

def laurent_series_term (h : ℕ) : R⸨X⸩ :=
  auxiliary_laurent_series hF hP (2 * g) (2 * g + 1) (indexed_ring_term g t (2 * g)) (value_direct_sum_ge_log_card hF hP g t x 0)
    (laurent_series_of_coeffs (2 * g + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + 1, w) + x (h, (w : ℤ) + h - (2 * g + 1)))

def exists_valuation_adapted_coordinates (j : ℕ) : R⸨X⸩ :=
  if j = 0 then 1 else if j ∈ S then 0 else if j < 2 * g then laurent_series_term hF hP g t x j - value_direct_sum_ge_log_card hF hP g t x 1
    else value_direct_sum_ge_log_card hF hP g t x (j - 2 * g)

end Construction

def laurent_series_term_1 (g : ℕ) (b : ℕ → R⸨X⸩) (j : ℕ) : R⸨X⸩ :=
  if g = 0 ∨ j ≤ 4 * g + 1 then b j else
    b (2 * g) * laurent_series_term_1 g b (j - 2 * g) -
      ∑ l : Fin j, (b (2 * g) * laurent_series_term_1 g b (j - 2 * g)).coeff (-(l : ℤ)) • laurent_series_term_1 g b l
termination_by j
decreasing_by all_goals omega

section Basic

theorem truncation_satisfies_laurent_bound (b M : ℕ) (c : ℕ → R) : laurent_series_condition b (laurent_series_of_coeffs b M c) := by
  have key : ∀ n : ℤ, (laurent_series_of_coeffs b M c).coeff n = ∑ w ∈ Finset.range (M + 1),
      if n = (w : ℤ) - b then (if w = 0 then 1 else c w) else 0 := fun n => by
    unfold laurent_series_of_coeffs
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : n = (w : ℤ) - b
    · subst h
      simp
    · simp only [h, ↓reduceIte]
      exact HahnSeries.coeff_single_of_ne h
  refine ⟨?_, fun n hn => ?_⟩
  · rw [key, Finset.sum_eq_single 0]
    · simp
    · intro w _ hw
      simp only [show ¬(-(b : ℤ) = (w : ℤ) - b) by omega, ↓reduceIte]
    · simp
  · rw [key]
    refine Finset.sum_eq_zero fun w _ => ?_
    simp only [show ¬(n = (w : ℤ) - b) by omega, ↓reduceIte]

theorem coeff_shifted_laurent_sum (b M : ℕ) (c : ℕ → R) {w : ℕ} (hw : 1 ≤ w) (h_mem_1975 : w ≤ M) :
    (laurent_series_of_coeffs b M c).coeff ((w : ℤ) - b) = c w := by
  unfold laurent_series_of_coeffs
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single w]
  · rw [HahnSeries.coeff_single_same]
    simp only [show w ≠ 0 by omega, ↓reduceIte]
  · intro w' _ hw'
    exact HahnSeries.coeff_single_of_ne (by omega)
  · intro hw'
    exact absurd (Finset.mem_range.2 (by omega)) hw'

theorem polynomial_lift_spec (hF : finite_polynomial_family) {a b : ℕ} {y u : R⸨X⸩} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hy : laurent_series_condition a y) (hu : laurent_series_condition b u) : laurent_polynomial_relation a b y u (bivariate_series_polynomial hF a b y u) := by
  unfold bivariate_series_polynomial
  split
  · exact (hF R a b y u ha hb hab hy hu).1.exists.choose_spec
  · rename_i hn
    exact absurd ⟨ha, hb, hab, hy, hu⟩ hn

theorem laurent_series_local_bound (hF : finite_polynomial_family) (hP : integral_polynomial_condition_2) {a b : ℕ} {ta : R} {y u : R⸨X⸩} (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1) (hy : laurent_series_condition a y) (hu : laurent_series_condition b u) :
    laurent_series_condition b (auxiliary_laurent_series hF hP a b ta y u) ∧ matrix_local_bound a b y (auxiliary_laurent_series hF hP a b ta y u) (bivariate_series_polynomial hF a b y u) := by
  have hs := (polynomial_lift_spec hF ha hb hab hy hu).1
  unfold auxiliary_laurent_series
  split
  · exact (hP R a b ta y (bivariate_series_polynomial hF a b y u) ha hb ht hy hs).1.exists.choose_spec
  · rename_i hn
    exact absurd ⟨ha, hb, ht, hy, hs⟩ hn

theorem nat_cast_mul_small_inverse {g a : ℕ} {t : R} (ht : small g * t = 1) (ha : 0 < a) (ha' : a ≤ 4 * g + 2) :
    (a : R) * indexed_ring_term g t a = 1 := by
  have hdvd : a ∣ small g := Nat.dvd_factorial ha
    (ha'.trans (Nat.le_self_pow (by norm_num) _))
  unfold indexed_ring_term
  rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  exact ht

theorem auxiliary_series_order_bound (hF : finite_polynomial_family) (hP : integral_polynomial_condition_2) {g : ℕ} {t : R} (x : ℕ × ℤ → R) (hg : 0 < g)
    (ht : small g * t = 1) {k : ℕ} (hk : k ≤ 2 * g + 1) : laurent_series_condition (2 * g + k) (value_direct_sum_ge_log_card hF hP g t x k) := by
  induction k with
  | zero =>
    refine ⟨?_, fun n hn => ?_⟩
    · simp [value_direct_sum_ge_log_card, HahnSeries.coeff_single_same]
    · exact HahnSeries.coeff_single_of_ne (by push_cast at hn ⊢; omega)
  | succ k ih =>
    exact (laurent_series_local_bound hF hP (by omega) (by omega) (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _))
      (nat_cast_mul_small_inverse ht (by omega) (by omega)) (ih (by omega)) (truncation_satisfies_laurent_bound _ _ _)).1

theorem matrix_local_bound_succ (hF : finite_polynomial_family) (hP : integral_polynomial_condition_2) {g : ℕ} {t : R} (x : ℕ × ℤ → R) (hg : 0 < g)
    (ht : small g * t = 1) {k : ℕ} (hk : k ≤ 2 * g) :
    matrix_local_bound (2 * g + k) (2 * g + k + 1) (value_direct_sum_ge_log_card hF hP g t x k) (value_direct_sum_ge_log_card hF hP g t x (k + 1))
      (bivariate_series_polynomial hF (2 * g + k) (2 * g + k + 1) (value_direct_sum_ge_log_card hF hP g t x k)
        (laurent_series_of_coeffs (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))) := by
  exact (laurent_series_local_bound hF hP (by omega) (by omega) (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _))
    (nat_cast_mul_small_inverse ht (by omega) (by omega)) (auxiliary_series_order_bound hF hP x hg ht (by omega))
    (truncation_satisfies_laurent_bound _ _ _)).2

theorem laurent_term_of_index_le {g j : ℕ} (b : ℕ → R⸨X⸩) (hj : j ≤ 4 * g + 1) : laurent_series_term_1 g b j = b j := by
  rw [laurent_series_term_1]
  simp only [show g = 0 ∨ j ≤ 4 * g + 1 from Or.inr hj, ↓reduceIte]

theorem laurent_principal_part {g j : ℕ} (b : ℕ → R⸨X⸩) (hg : 0 < g) (hj : 4 * g + 1 < j) :
    laurent_series_term_1 g b j = b (2 * g) * laurent_series_term_1 g b (j - 2 * g) - ∑ l ∈ Finset.range j,
      (b (2 * g) * laurent_series_term_1 g b (j - 2 * g)).coeff (-(l : ℤ)) • laurent_series_term_1 g b l := by
  rw [laurent_series_term_1]
  simp only [show ¬(g = 0 ∨ j ≤ 4 * g + 1) by omega, ↓reduceIte]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun l => (b (2 * g) * laurent_series_term_1 g b (j - 2 * g)).coeff (-(l : ℤ)) •
    laurent_series_term_1 g b l) j

end Basic

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.MvPolynomialRename

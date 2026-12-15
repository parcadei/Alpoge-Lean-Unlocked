import P.ExistsRingModelOfGaloisRatFunc_M69287

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace nonarchimedean_condition_1

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]


lemma valuation_exponent_inv_3 (j : K →ₐ[κ] κ⸨X⸩) {z : K} (hz : z ≠ 0) : (j z⁻¹).order = -(j z).order := by
  have h1 : j z ≠ 0 := (map_ne_zero j).mpr hz
  have h2 : j z⁻¹ ≠ 0 := (map_ne_zero j).mpr (inv_ne_zero hz)
  have := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hz, map_one, HahnSeries.order_one] at this
  omega

def ring (j : K →ₐ[κ] κ⸨X⸩) : ValuationSubring K where
  carrier := {z | 0 ≤ (j z).order}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    rcases eq_or_ne (j a) 0 with h1 | h1
    · simp [h1]
    rcases eq_or_ne (j b) 0 with h2 | h2
    · simp [h2]
    rw [HahnSeries.order_mul h1 h2]; omega
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    rcases eq_or_ne (j a + j b) 0 with h | h
    · simp [h]
    exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [HahnSeries.order_neg] using ha
  mem_or_inv_mem' z := by
    rcases eq_or_ne z 0 with rfl | hz
    · left; simp
    show 0 ≤ (j z).order ∨ 0 ≤ (j z⁻¹).order
    rw [valuation_exponent_inv_3 j hz]; omega

lemma mem_of_valuation_tests {j : K →ₐ[κ] κ⸨X⸩} {z : K} : z ∈ ring j ↔ 0 ≤ (j z).order := Iff.rfl

lemma algebraic_image_eq_of_residue_eq (c : κ) : algebraMap κ κ⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]

lemma algebra_map_mem_ring (j : K →ₐ[κ] κ⸨X⸩) (c : κ) : algebraMap κ K c ∈ ring j := by
  rw [mem_of_valuation_tests, AlgHom.commutes, algebraic_image_eq_of_residue_eq]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [HahnSeries.order_C]

lemma valuation_lt_one_iff_inv_not_mem_3 (P : ValuationSubring K) {z : K} (hz : z ≠ 0) : P.valuation z < 1 ↔ z⁻¹ ∉ P := by
  rw [← P.valuation_le_one_iff, map_inv₀, not_le,
    one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hz))]

lemma valuation_lt_one_iff_order_pos_3 {j : K →ₐ[κ] κ⸨X⸩} {z : K} (hz : z ≠ 0) :
    (ring j).valuation z < 1 ↔ 0 < (j z).order := by
  rw [valuation_lt_one_iff_inv_not_mem_3 _ hz, mem_of_valuation_tests, valuation_exponent_inv_3 j hz]; omega

lemma valuation_exponent_eq_neg {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h : (ring j).valuation z = 1) : (j z).order = 0 := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  have h1 : z ∈ ring j := (ring j).mem_of_valuation_le_one _ h.le
  have h2 : z⁻¹ ∈ ring j := (ring j).mem_of_valuation_le_one _ (by rw [map_inv₀, h, inv_one])
  rw [mem_of_valuation_tests] at h1 h2; rw [valuation_exponent_inv_3 j hz] at h2; omega

lemma coeff_zero_eq_zero_of_valuation_lt_one {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h : (ring j).valuation z < 1) : (j z).coeff 0 = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  exact HahnSeries.coeff_eq_zero_of_lt_order ((valuation_lt_one_iff_order_pos_3 hz).mp h)

lemma valuation_first_coordinate_sub_lt_one {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : point_coordinate_condition j x y a b) :
    (ring j).valuation (x - algebraMap κ K a) < 1 := by
  have : j (x - algebraMap κ K a) = HahnSeries.single 1 1 := by
    rw [map_sub, hj.1, AlgHom.commutes]; ring
  have hz : x - algebraMap κ K a ≠ 0 := by
    intro h; rw [h, map_zero] at this
    exact one_ne_zero (HahnSeries.single_eq_zero_iff.mp this.symm)
  rw [valuation_lt_one_iff_order_pos_3 hz, this, HahnSeries.order_single one_ne_zero]; norm_num

lemma valuation_second_coordinate_sub_lt_one {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : point_coordinate_condition j x y a b) :
    (ring j).valuation (y - algebraMap κ K b) < 1 := by
  rcases eq_or_ne (y - algebraMap κ K b) 0 with h | hz
  · rw [h, map_zero]; exact zero_lt_one
  rw [valuation_lt_one_iff_order_pos_3 hz]
  have hm : 0 ≤ (j (y - algebraMap κ K b)).order :=
    sub_mem (mem_of_valuation_tests.mpr hj.2.1.ge) (algebra_map_mem_ring j b)
  have hc : (j (y - algebraMap κ K b)).coeff 0 = 0 := by
    rw [map_sub, AlgHom.commutes, algebraic_image_eq_of_residue_eq, HahnSeries.coeff_sub, hj.2.2.1, HahnSeries.C_apply,
      HahnSeries.coeff_single_same, sub_self]
  have eva_108 : j (y - algebraMap κ K b) ≠ 0 := (map_ne_zero j).mpr hz
  rcases hm.lt_or_eq with h | h
  · exact h
  · exfalso; apply eva_108; rw [← HahnSeries.coeff_order_eq_zero, ← h]; exact hc


section
variable {P : ValuationSubring K}

lemma valuation_le_of_padic_norm_le {z : K} (h : z ∈ P) : P.valuation z ≤ 1 := (P.valuation_le_one_iff _).mpr h

lemma valuation_le_of_norm_le (hκ : ∀ a, algebraMap κ K a ∈ P) {c : κ} (hc : c ≠ 0) :
    P.valuation (algebraMap κ K c) = 1 := by
  apply le_antisymm (valuation_le_of_padic_norm_le (hκ c))
  have h := valuation_le_of_padic_norm_le (hκ c⁻¹)
  rw [map_inv₀, map_inv₀] at h
  have eva_108 : P.valuation (algebraMap κ K c) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hc)
  exact (inv_le_one₀ (zero_lt_iff.mpr eva_108)).mp h

lemma valuation_eq_one_of_close_to_nonzero_scalar (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} {c : κ} (hc : c ≠ 0)
    (h : P.valuation (z - algebraMap κ K c) < 1) : P.valuation z = 1 := by
  rw [Valuation.map_eq_of_sub_lt _ (h.trans_eq (valuation_le_of_norm_le hκ hc).symm), valuation_le_of_norm_le hκ hc]

lemma valuation_mul_lt_one_of_mem_3 {a A : K} (ha : P.valuation a < 1) (hA : A ∈ P) : P.valuation (a * A) < 1 := by
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_le_of_padic_norm_le hA)) ha

lemma mem_of_sq_mem_2 {s : K} (h : s ^ 2 ∈ P) : s ∈ P := by
  rcases P.mem_or_inv_mem s with hs | hs
  · exact hs
  rcases eq_or_ne s 0 with rfl | h0
  · exact P.zero_mem
  have : s = s ^ 2 * s⁻¹ := by field_simp
  rw [this]; exact mul_mem h hs

lemma valuation_sub_or_add_lt_one_of_sq_sub {s b : K} (h : P.valuation (s ^ 2 - b ^ 2) < 1) (hs : s ∈ P) (hb : b ∈ P) :
    P.valuation (s - b) < 1 ∨ P.valuation (s + b) < 1 := by
  rw [show s ^ 2 - b ^ 2 = (s - b) * (s + b) by ring, map_mul] at h
  by_contra hc
  simp only [not_or, not_lt] at hc
  have h1 : P.valuation (s - b) = 1 := le_antisymm (valuation_le_of_padic_norm_le (sub_mem hs hb)) hc.1
  have h2 : P.valuation (s + b) = 1 := le_antisymm (valuation_le_of_padic_norm_le (add_mem hs hb)) hc.2
  rw [h1, h2, one_mul] at h; exact lt_irrefl _ h

lemma aeval_mem_of_integral_coeffs (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} (hz : z ∈ P) (p : κ[X]) :
    aeval z p ∈ P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hκ c) (pow_mem hz n)

lemma aeval_sub_eval_valuation_lt_one (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} {a : κ} (h_loc_3506 : z ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (p : κ[X]) :
    P.valuation (aeval z p - algebraMap κ K (p.eval a)) < 1 := by
  obtain ⟨r, hr⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := a) (p := p)
  have h := congrArg (aeval z) hr
  simp only [map_sub, map_mul, aeval_C, aeval_X] at h
  rw [h]; exact valuation_mul_lt_one_of_mem_3 hz (aeval_mem_of_integral_coeffs hκ h_loc_3506 r)

lemma square_root_residue_dichotomy (hκ : ∀ a, algebraMap κ K a ∈ P) {z s : K} {a b : κ} {p : κ[X]} (h_loc_3506 : z ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (hs : s ^ 2 = aeval z p) (hb : b ^ 2 = p.eval a) :
    s ∈ P ∧ (P.valuation (s - algebraMap κ K b) < 1 ∨ P.valuation (s + algebraMap κ K b) < 1) := by
  have hsP : s ∈ P := mem_of_sq_mem_2 (hs ▸ aeval_mem_of_integral_coeffs hκ h_loc_3506 p)
  refine ⟨hsP, valuation_sub_or_add_lt_one_of_sq_sub ?_ hsP (hκ b)⟩
  rw [← map_pow, hb, hs]; exact aeval_sub_eval_valuation_lt_one hκ h_loc_3506 hz p

lemma polynomial_residue_estimate (hκ : ∀ a, algebraMap κ K a ∈ P) {z s : K} {a b : κ} (h_loc_3506 : z ∈ P) (hsP : s ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (hs : P.valuation (s - algebraMap κ K b) < 1)
    (p q : κ[X]) :
    P.valuation (aeval z p + aeval z q * s - algebraMap κ K (p.eval a + q.eval a * b)) < 1 := by
  have : aeval z p + aeval z q * s - algebraMap κ K (p.eval a + q.eval a * b) =
      (aeval z p - algebraMap κ K (p.eval a)) + ((aeval z q - algebraMap κ K (q.eval a)) * s +
        (s - algebraMap κ K b) * algebraMap κ K (q.eval a)) := by
    simp only [map_add, map_mul]; ring
  rw [this]
  exact Valuation.map_add_lt _ (aeval_sub_eval_valuation_lt_one hκ h_loc_3506 hz p)
    (Valuation.map_add_lt _ (valuation_mul_lt_one_of_mem_3 (aeval_sub_eval_valuation_lt_one hκ h_loc_3506 hz q) hsP) (valuation_mul_lt_one_of_mem_3 hs (hκ _)))

end


def prime_measure_cutoff (t : κ) : κ[X] := C (5 * t ^ 2 - 6 * t + 5) * X ^ 4 - C (18 * t ^ 2 - 12 * t + 2) * X ^ 3 +
  C (27 * t ^ 2 - 18 * t + 3) * X ^ 2 - C (20 * t ^ 2 - 12 * t) * X + C (6 * t ^ 2)

def residue_polynomial_1 (t : κ) : κ[X] := C (2 * t - 2) * X - C (2 * t)

def local_polynomial (t : κ) : κ[X] := C (5 * t ^ 2 - 6 * t + 5) - C (18 * t ^ 2 - 12 * t + 2) * X +
  C (27 * t ^ 2 - 18 * t + 3) * X ^ 2 - C (20 * t ^ 2 - 12 * t) * X ^ 3 + C (6 * t ^ 2) * X ^ 4

def parameter_polynomial_1 (t : κ) : κ[X] := C (2 * t - 2) - C (2 * t) * X

abbrev exists_exponential_counting_parameters (t : κ) (x y : K) : K := aeval x (prime_measure_cutoff t) + aeval x (-residue_polynomial_1 t) * y

abbrev estimate_of_single_depth_weight (t : κ) (x y : K) : K := aeval x (prime_measure_cutoff t) + aeval x (residue_polynomial_1 t) * y

lemma aeval_theta_coordinate_products (t : κ) (x : K) : aeval x (theta_coordinate_products t) = (4 * x ^ 2 - 4 * x + 3) *
    (algebraMap κ K t * (x - 1) ^ 2 + x * (x + 2)) *
      (algebraMap κ K t * ((x - 1) * (x - 3)) + x ^ 2) := by
  simp only [theta_coordinate_products, map_mul, map_add, map_sub, map_pow, aeval_X, aeval_C, map_ofNat, map_one]

lemma theta_coordinate_products_expansion (t : κ) : theta_coordinate_products t = C (4 * t ^ 2 + 8 * t + 4) * X ^ 6 +
    C (-28 * t ^ 2 - 24 * t + 4) * X ^ 5 + C (75 * t ^ 2 + 6 * t - 5) * X ^ 4 +
    C (-106 * t ^ 2 + 28 * t + 6) * X ^ 3 + C (88 * t ^ 2 - 36 * t) * X ^ 2 +
    C (-42 * t ^ 2 + 18 * t) * X + C (9 * t ^ 2) := by
  simp only [theta_coordinate_products, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring

lemma coeff_six_theta_coordinate_products (t : κ) : (theta_coordinate_products t).coeff 6 = 4 * (t + 1) ^ 2 := by
  rw [theta_coordinate_products_expansion]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num; ring

lemma coordinate_pow_eq_sum (t : κ) (x y : K) :
    exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y = exists_exponential_counting_parameters t x y / ((algebraMap κ K t - 3) ^ 2 * x ^ 4) := by
  simp only [exists_ring_model_of_galois_rat_func, exists_exponential_counting_parameters, prime_measure_cutoff, residue_polynomial_1, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  ring

lemma algebraic_root_basis_bound (t : κ) (x y : K) (hy : y ^ 2 = aeval x (theta_coordinate_products t)) :
    exists_exponential_counting_parameters t x y * estimate_of_single_depth_weight t x y = (algebraMap κ K t - 3) ^ 2 * (3 * algebraMap κ K t - 1) ^ 2 * x ^ 4 *
      (x - 1) ^ 4 := by
  rw [aeval_theta_coordinate_products] at hy
  simp only [exists_exponential_counting_parameters, estimate_of_single_depth_weight, prime_measure_cutoff, residue_polynomial_1, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  linear_combination (-((2 * algebraMap κ K t - 2) * x - 2 * algebraMap κ K t) ^ 2) * hy

lemma inf_distance_eq_restricted_valuation (t : κ) (x y : K) (hx : x ≠ 0) (ht : algebraMap κ K t - 3 ≠ 0) :
    exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y * (algebraMap κ K t - 3) ^ 2 =
      aeval x⁻¹ (local_polynomial t) + aeval x⁻¹ (-parameter_polynomial_1 t) * (y / x ^ 3) := by
  rw [coordinate_pow_eq_sum]
  simp only [exists_exponential_counting_parameters, prime_measure_cutoff, residue_polynomial_1, local_polynomial, parameter_polynomial_1, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  field_simp
  try ring

lemma twelve_ne_zero (abv_100 : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0) : (12 : κ) ≠ 0 := by
  have : (12 : κ) = 2 * 6 := by norm_num
  rw [this]; exact mul_ne_zero h2 abv_100

lemma map_bilinear_expression (t : κ) : (prime_measure_cutoff t).eval 0 + (-residue_polynomial_1 t).eval 0 * (3 * t) = 12 * t ^ 2 := by
  simp [prime_measure_cutoff, residue_polynomial_1]; ring
lemma e2 (t : κ) : (prime_measure_cutoff t).eval 0 + (residue_polynomial_1 t).eval 0 * -(3 * t) = 12 * t ^ 2 := by
  simp [prime_measure_cutoff, residue_polynomial_1]; ring
lemma spe_100 (t : κ) : (prime_measure_cutoff t).eval 1 + (-residue_polynomial_1 t).eval 1 * 3 = 12 := by
  simp [prime_measure_cutoff, residue_polynomial_1]; ring
lemma finite_prime_condition_of_max_valuation_diff (t : κ) : (prime_measure_cutoff t).eval 1 + (residue_polynomial_1 t).eval 1 * -3 = 12 := by
  simp [prime_measure_cutoff, residue_polynomial_1]; ring
lemma integral_polynomial_hypothesis_of_aux_conditions (t : κ) : (local_polynomial t).eval 0 + (-parameter_polynomial_1 t).eval 0 * (2 * (t + 1)) = (t - 3) ^ 2 := by
  simp [local_polynomial, parameter_polynomial_1]; ring
lemma eval_zero_combination_eq_sq (t : κ) : (local_polynomial t).eval 0 + (-parameter_polynomial_1 t).eval 0 * -(2 * (t + 1)) = (3 * t - 1) ^ 2 := by
  simp [local_polynomial, parameter_polynomial_1]; ring


lemma valuation_exponent_mul (j : K →ₐ[κ] κ⸨X⸩) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (j (a * b)).order = (j a).order + (j b).order := by
  rw [map_mul]; exact HahnSeries.order_mul ((map_ne_zero j).mpr ha) ((map_ne_zero j).mpr hb)

lemma valuation_exponent_pow (j : K →ₐ[κ] κ⸨X⸩) (a : K) (n : ℕ) : (j (a ^ n)).order = n • (j a).order := by
  rw [map_pow, HahnSeries.order_pow]

lemma order_constant_eq_zero (j : K →ₐ[κ] κ⸨X⸩) (c : κ) : (j (algebraMap κ K c)).order = 0 := by
  rw [AlgHom.commutes, algebraic_image_eq_of_residue_eq, HahnSeries.order_C]

lemma coordinate_difference_order_one {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : point_coordinate_condition j x y a b) :
    (j (x - algebraMap κ K a)).order = 1 := by
  rw [map_sub, hj.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]

lemma valuation_lt_one_of_coeff_zero {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h0 : 0 ≤ (j z).order) (hc : (j z).coeff 0 = 0) :
    (ring j).valuation z < 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [map_zero]; exact zero_lt_one
  rw [valuation_lt_one_iff_order_pos_3 hz]
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso; apply (map_ne_zero j).mpr hz; rw [← HahnSeries.coeff_order_eq_zero, ← h]; exact hc

lemma mem_of_order_nonneg (j : K →ₐ[κ] κ⸨X⸩) (V : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ V)
    (hV : ∀ z ∈ V, 0 ≤ (j z).order) {z : K} (hz : 0 ≤ (j z).order) : z ∈ V := by
  by_contra hzV
  have h_loc_8439 : z ≠ 0 := fun h => hzV (h ▸ V.zero_mem)
  have hw : z⁻¹ ∈ V := (V.mem_or_inv_mem z).resolve_left hzV
  have hw1 : V.valuation z⁻¹ < 1 := by rw [valuation_lt_one_iff_inv_not_mem_3 V (inv_ne_zero h_loc_8439), inv_inv]; exact hzV
  have h_loc_11950 : (j z⁻¹).order = 0 := by
    have := hV _ hw; rw [valuation_exponent_inv_3 j h_loc_8439] at this ⊢; omega
  have hc0 : (j z⁻¹).coeff 0 ≠ 0 := by
    rw [← h_loc_11950]; exact fun h =>
      ((map_ne_zero j).mpr (inv_ne_zero h_loc_8439)) (HahnSeries.coeff_order_eq_zero.mp h)
  set c := (j z⁻¹).coeff 0 with hc
  have he1 : V.valuation (z⁻¹ - algebraMap κ K c) = 1 :=
    valuation_eq_one_of_close_to_nonzero_scalar hκ (neg_ne_zero.mpr hc0) (by rwa [map_neg, sub_neg_eq_add, sub_add_cancel])
  have he0 : z⁻¹ - algebraMap κ K c ≠ 0 := by
    intro h; rw [h, map_zero] at he1; exact zero_ne_one he1
  have hinv : (z⁻¹ - algebraMap κ K c)⁻¹ ∈ V :=
    V.mem_of_valuation_le_one _ (by rw [map_inv₀, he1, inv_one])
  have h1 := hV _ hinv
  rw [valuation_exponent_inv_3 j he0] at h1
  have hm : 0 ≤ (j (z⁻¹ - algebraMap κ K c)).order :=
    sub_mem (show z⁻¹ ∈ ring j from h_loc_11950.ge) (algebra_map_mem_ring j c)
  have hcc : (j (z⁻¹ - algebraMap κ K c)).coeff 0 = 0 := by
    rw [map_sub, AlgHom.commutes, algebraic_image_eq_of_residue_eq, HahnSeries.coeff_sub, ← hc, HahnSeries.C_apply,
      HahnSeries.coeff_single_same, sub_self]
  have h2 := (valuation_lt_one_iff_order_pos_3 he0).mp (valuation_lt_one_of_coeff_zero hm hcc)
  omega


lemma rational_function_coordinate_formula (t : κ) (x y : K) (hy : y ^ 2 = aeval x (theta_coordinate_products t))
    (hT : algebraMap κ K t - 3 ≠ 0) (hx : x ≠ 0) (hc : estimate_of_single_depth_weight t x y ≠ 0) :
    exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y = (3 * algebraMap κ K t - 1) ^ 2 * (x - 1) ^ 4 / estimate_of_single_depth_weight t x y := by
  rw [coordinate_pow_eq_sum, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 4 hx)) hc]
  linear_combination algebraic_root_basis_bound t x y hy

lemma exists_common_exceptional_integer (t : κ) (x y : K) (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P)
    (abv_100 : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0) (exc_101 : t ≠ 0) (height_pair_one : 3 * t - 1 ≠ 0)
    (height_affine_pair_le : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) (hy : y ^ 2 = aeval x (theta_coordinate_products t))
    (hw : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (theta_coordinate_products t)))
    (hi : P.valuation (x - algebraMap κ K 1) < 1 → P.valuation (y - algebraMap κ K (-3)) < 1 →
      False)
    (hj : P.valuation (x - algebraMap κ K 0) < 1 → P.valuation (y - algebraMap κ K (3 * t)) < 1 →
      False) :
    exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y ∈ P ∧ (exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y)⁻¹ ∈ P := by
  have eT : algebraMap κ K t - 3 = algebraMap κ K (t - 3) := by rw [map_sub, map_ofNat]
  have h_loc_24143 : 3 * algebraMap κ K t - 1 = algebraMap κ K (3 * t - 1) := by
    rw [map_sub, map_mul, map_ofNat, map_one]
  have hT : algebraMap κ K t - 3 ≠ 0 := by rw [eT]; exact (_root_.map_ne_zero _).mpr height_affine_pair_le
  have hT' : 3 * algebraMap κ K t - 1 ≠ 0 := by rw [h_loc_24143]; exact (_root_.map_ne_zero _).mpr height_pair_one
  have h_loc_13373 : P.valuation (algebraMap κ K t - 3) = 1 := by rw [eT]; exact valuation_le_of_norm_le hκ height_affine_pair_le
  have h_loc_9959 : P.valuation (3 * algebraMap κ K t - 1) = 1 := by rw [h_loc_24143]; exact valuation_le_of_norm_le hκ height_pair_one
  have hN := algebraic_root_basis_bound t x y hy
  have height_bound_prod : exists_exponential_counting_parameters t x y * estimate_of_single_depth_weight t x y ≠ 0 := by
    rw [hN]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 2 hT'))
      (pow_ne_zero 4 hx0)) (pow_ne_zero 4 hx1)
  have hcon : estimate_of_single_depth_weight t x y ≠ 0 := right_ne_zero_of_mul height_bound_prod
  have hc1 := rational_function_coordinate_formula t x y hy hT hx0 hcon
  have nor_101 : (exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y)⁻¹ =
      (algebraMap κ K t - 3) ^ 2 * x ^ 4 / exists_exponential_counting_parameters t x y := by rw [coordinate_pow_eq_sum, inv_div]
  have hc3 : (exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y)⁻¹ =
      estimate_of_single_depth_weight t x y / ((3 * algebraMap κ K t - 1) ^ 2 * (x - 1) ^ 4) := by rw [hc1, inv_div]
  have h_loc_6248 : algebraMap κ K t ∈ P := hκ t
  by_cases hxP : x ∈ P
  · have h_loc_22316 : y ∈ P := mem_of_sq_mem_2 (hy ▸ aeval_mem_of_integral_coeffs hκ hxP _)
    have modular_coordinate_polynomial : exists_exponential_counting_parameters t x y ∈ P := add_mem (aeval_mem_of_integral_coeffs hκ hxP _) (mul_mem (aeval_mem_of_integral_coeffs hκ hxP _) h_loc_22316)
    have h_mem_1823 : estimate_of_single_depth_weight t x y ∈ P := add_mem (aeval_mem_of_integral_coeffs hκ hxP _) (mul_mem (aeval_mem_of_integral_coeffs hκ hxP _) h_loc_22316)
    have h_mem_2420 : x - 1 ∈ P := sub_mem hxP P.one_mem
    constructor
    · rcases (valuation_le_of_padic_norm_le hxP).lt_or_eq with hlt | heq
      · have h_loc_24277 : P.valuation (x - algebraMap κ K 0) < 1 := by simpa using hlt
        obtain ⟨-, hb⟩ := square_root_residue_dichotomy hκ hxP h_loc_24277 hy (b := 3 * t) (by simp [theta_coordinate_products]; ring)
        rcases hb with hb | hb
        · exact (hj h_loc_24277 hb).elim
        · have hb' : P.valuation (y - algebraMap κ K (-(3 * t))) <   1 := by
            rwa [map_neg, sub_neg_eq_add]
          have := polynomial_residue_estimate hκ hxP h_loc_22316 h_loc_24277 hb' (prime_measure_cutoff t) (residue_polynomial_1 t)
          rw [e2] at this
          have wed_100 := valuation_eq_one_of_close_to_nonzero_scalar hκ (mul_ne_zero (twelve_ne_zero abv_100 h2) (pow_ne_zero 2 exc_101)) this
          rw [hc1]; apply P.mem_of_valuation_le_one; rw [map_div₀,   wed_100, div_one]
          exact valuation_le_of_padic_norm_le (mul_mem (pow_mem (sub_mem (mul_mem (ofNat_mem P 3) h_loc_6248) P.one_mem) 2)
            (pow_mem h_mem_2420 4))
      · rw [coordinate_pow_eq_sum]; apply P.mem_of_valuation_le_one
        rw [map_div₀, map_mul, map_pow, map_pow, h_loc_13373, heq]; simpa using valuation_le_of_padic_norm_le modular_coordinate_polynomial
    · rcases (valuation_le_of_padic_norm_le h_mem_2420).lt_or_eq with hlt | heq
      · have h_loc_3325 : P.valuation (x - algebraMap κ K 1) < 1 := by simpa using hlt
        obtain ⟨-, hb⟩ := square_root_residue_dichotomy hκ hxP h_loc_3325 hy (b := 3) (by simp [theta_coordinate_products]; norm_num)
        rcases hb with hb | hb
        · have := polynomial_residue_estimate hκ hxP h_loc_22316 h_loc_3325 hb (prime_measure_cutoff t) (-residue_polynomial_1 t)
          rw [spe_100] at this
          have wed_100 := valuation_eq_one_of_close_to_nonzero_scalar hκ (twelve_ne_zero abv_100 h2) this
          rw [nor_101]; apply P.mem_of_valuation_le_one; rw [map_div₀, wed_100, div_one]
          exact valuation_le_of_padic_norm_le (mul_mem (pow_mem (sub_mem h_loc_6248 (ofNat_mem P 3)) 2) (pow_mem hxP 4))
        · exact (hi h_loc_3325 (by rwa [map_neg, sub_neg_eq_add])).elim
      · rw [hc3]; apply P.mem_of_valuation_le_one
        rw [map_div₀, map_mul, map_pow, map_pow, h_loc_9959, heq]; simpa using valuation_le_of_padic_norm_le h_mem_1823
  · have hu : x⁻¹ ∈ P := (P.mem_or_inv_mem x).resolve_left hxP
    have hu1 : P.valuation (x⁻¹ - algebraMap κ K 0) < 1 := by
      rw [map_zero, sub_zero, valuation_lt_one_iff_inv_not_mem_3 P (inv_ne_zero hx0), inv_inv]; exact hxP
    have analytic_polynomial_condition_of_special_linear : (2 * (t + 1)) ^ 2 = (reflect 6 (theta_coordinate_products t)).eval 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), coeff_six_theta_coordinate_products]; ring
    obtain ⟨hwP, hb⟩ := square_root_residue_dichotomy hκ hu hu1 hw analytic_polynomial_condition_of_special_linear
    have hinf := inf_distance_eq_restricted_valuation t x y hx0 hT
    have key : P.valuation (exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y) = 1 := by
      have polynomial_span_condition_holds : P.valuation ((algebraMap κ K t - 3) ^ 2) = 1 := by rw [map_pow, h_loc_13373, one_pow]
      rcases hb with hb | hb
      · have := polynomial_residue_estimate hκ hu hwP hu1 hb (local_polynomial t) (-parameter_polynomial_1 t)
        rw [integral_polynomial_hypothesis_of_aux_conditions, ← hinf] at this
        have h := valuation_eq_one_of_close_to_nonzero_scalar hκ (pow_ne_zero 2 height_affine_pair_le) this
        rwa [map_mul, polynomial_span_condition_holds, mul_one] at h
      · have hb' : P.valuation (y / x ^ 3 - algebraMap κ K (-(2 * (t + 1)))) < 1 := by
          rwa [map_neg, sub_neg_eq_add]
        have := polynomial_residue_estimate hκ hu hwP hu1 hb' (local_polynomial t) (-parameter_polynomial_1 t)
        rw [eval_zero_combination_eq_sq, ← hinf] at this
        have h := valuation_eq_one_of_close_to_nonzero_scalar hκ (pow_ne_zero 2 height_pair_one) this
        rwa [map_mul, polynomial_span_condition_holds, mul_one] at h
    exact ⟨P.mem_of_valuation_le_one _ key.le,
      P.mem_of_valuation_le_one _ (by rw [map_inv₀, key, inv_one])⟩


lemma coordinate_mem_linear_filtration {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : point_coordinate_condition j x y a b) : x ∈ ring j := by
  have : x = (x - algebraMap κ K a) + algebraMap κ K a := by ring
  rw [this]; exact add_mem ((ring j).mem_of_valuation_le_one _ (valuation_first_coordinate_sub_lt_one hj).le) (algebra_map_mem_ring j a)

lemma snd_mem_ring {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : point_coordinate_condition j x y a b) : y ∈ ring j := by
  have : y = (y - algebraMap κ K b) + algebraMap κ K b := by ring
  rw [this]; exact add_mem ((ring j).mem_of_valuation_le_one _ (valuation_second_coordinate_sub_lt_one hj).le) (algebra_map_mem_ring j b)

lemma counting_factors_ne_zero (t : κ) (x y : K) (hy : y ^ 2 = aeval x (theta_coordinate_products t)) (height_pair_one : 3 * t - 1 ≠ 0)
    (height_affine_pair_le : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) : exists_exponential_counting_parameters t x y ≠ 0 ∧ estimate_of_single_depth_weight t x y ≠ 0 := by
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr height_affine_pair_le
  have hT' : 3 * algebraMap κ K t - 1 ≠ 0 := by
    rw [show 3 * algebraMap κ K t - 1 = algebraMap κ K (3 * t - 1) by
      rw [map_sub, map_mul, map_ofNat, map_one]]
    exact (_root_.map_ne_zero _).mpr height_pair_one
  have height_bound_prod : exists_exponential_counting_parameters t x y * estimate_of_single_depth_weight t x y ≠ 0 := by
    rw [algebraic_root_basis_bound t x y hy]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 2 hT'))
      (pow_ne_zero 4 hx0)) (pow_ne_zero 4 hx1)
  exact ⟨left_ne_zero_of_mul height_bound_prod, right_ne_zero_of_mul height_bound_prod⟩

lemma theta_curve_local_coordinate_relation (t : κ) (x y : K) (i : K →ₐ[κ] κ⸨X⸩) (hi : point_coordinate_condition i x y 1 (-3)) (abv_100 : (6 : κ) ≠ 0)
    (h2 : (2 : κ) ≠ 0) (height_pair_one : 3 * t - 1 ≠ 0) (height_affine_pair_le : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0)
    (hy : y ^ 2 = aeval x (theta_coordinate_products t)) : (i (exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y)).order = 4 := by
  have hcon := (counting_factors_ne_zero t x y hy height_pair_one height_affine_pair_le hx0 hx1).2
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr height_affine_pair_le
  have := polynomial_residue_estimate (algebra_map_mem_ring i) (coordinate_mem_linear_filtration hi) (snd_mem_ring hi) (valuation_first_coordinate_sub_lt_one hi) (valuation_second_coordinate_sub_lt_one hi) (prime_measure_cutoff t) (residue_polynomial_1 t)
  rw [finite_prime_condition_of_max_valuation_diff] at this
  have wed_100 := valuation_exponent_eq_neg (valuation_eq_one_of_close_to_nonzero_scalar (algebra_map_mem_ring i) (twelve_ne_zero abv_100 h2) this)
  have hc : exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y =
      algebraMap κ K ((3 * t - 1) ^ 2) * (x - algebraMap κ K 1) ^ 4 * (estimate_of_single_depth_weight t x y)⁻¹ := by
    rw [rational_function_coordinate_formula t x y hy hT hx0 hcon]
    simp only [map_pow, map_sub, map_mul, map_ofNat, map_one]
    ring
  have h_loc_3325 : x - algebraMap κ K 1 ≠ 0 := by rwa [map_one]
  rw [hc, valuation_exponent_mul i (mul_ne_zero ((_root_.map_ne_zero _).mpr (pow_ne_zero 2 height_pair_one))
    (pow_ne_zero 4 h_loc_3325)) (inv_ne_zero hcon), valuation_exponent_mul i ((_root_.map_ne_zero _).mpr
    (pow_ne_zero 2 height_pair_one)) (pow_ne_zero 4 h_loc_3325), valuation_exponent_inv_3 i hcon, valuation_exponent_pow, order_constant_eq_zero, coordinate_difference_order_one hi, wed_100]
  norm_num

lemma order_ring_model_eq_neg_four (t : κ) (x y : K) (j : K →ₐ[κ] κ⸨X⸩) (hj : point_coordinate_condition j x y 0 (3 * t)) (abv_100 : (6 : κ) ≠ 0)
    (h2 : (2 : κ) ≠ 0) (exc_101 : t ≠ 0) (height_affine_pair_le : t - 3 ≠ 0) (hx0 : x ≠ 0) :
    (j (exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y)).order = -4 := by
  have := polynomial_residue_estimate (algebra_map_mem_ring j) (coordinate_mem_linear_filtration hj) (snd_mem_ring hj) (valuation_first_coordinate_sub_lt_one hj) (valuation_second_coordinate_sub_lt_one hj) (prime_measure_cutoff t) (-residue_polynomial_1 t)
  rw [map_bilinear_expression] at this
  have h_loc_23247 : (ring j).valuation (exists_exponential_counting_parameters t x y) = 1 :=
    valuation_eq_one_of_close_to_nonzero_scalar (algebra_map_mem_ring j) (mul_ne_zero (twelve_ne_zero abv_100 h2) (pow_ne_zero 2 exc_101)) this
  have hnum : exists_exponential_counting_parameters t x y ≠ 0 := fun h => by rw [h, map_zero] at h_loc_23247; exact zero_ne_one h_loc_23247
  have wed_100 := valuation_exponent_eq_neg h_loc_23247
  have hc0 : algebraMap κ K ((t - 3) ^ 2) ≠ 0 := (_root_.map_ne_zero _).mpr (pow_ne_zero 2 height_affine_pair_le)
  have hx' : x - algebraMap κ K 0 ≠ 0 := by rwa [map_zero, sub_zero]
  have hD : algebraMap κ K ((t - 3) ^ 2) * (x - algebraMap κ K 0) ^ 4 ≠ 0 :=
    mul_ne_zero hc0 (pow_ne_zero 4 hx')
  have hc : exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y =
      exists_exponential_counting_parameters t x y * (algebraMap κ K ((t - 3) ^ 2) * (x - algebraMap κ K 0) ^ 4)⁻¹ := by
    rw [coordinate_pow_eq_sum, div_eq_mul_inv]
    simp only [map_pow, map_sub, map_ofNat, map_zero, sub_zero]
  rw [hc, valuation_exponent_mul j hnum (inv_ne_zero hD), valuation_exponent_inv_3 j hD, valuation_exponent_mul j hc0 (pow_ne_zero 4 hx'),
    order_constant_eq_zero, valuation_exponent_pow, coordinate_difference_order_one hj, wed_100]
  norm_num


lemma constant_coeff_vanishes (t : κ) (x y : K) (q : K →ₐ[κ] κ⸨X⸩) (hq : point_coordinate_condition q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)))
    (height_affine_pair_le : t - 3 ≠ 0) (hx0 : x ≠ 0) : (q (exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y)).order = 0 ∧
      (q (exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y)).coeff 0 = 1 := by
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr height_affine_pair_le
  have hinf := inf_distance_eq_restricted_valuation t x y hx0 hT
  have := polynomial_residue_estimate (algebra_map_mem_ring q) (coordinate_mem_linear_filtration hq) (snd_mem_ring hq) (valuation_first_coordinate_sub_lt_one hq) (valuation_second_coordinate_sub_lt_one hq) (local_polynomial t) (-parameter_polynomial_1 t)
  rw [integral_polynomial_hypothesis_of_aux_conditions, ← hinf] at this
  have h1 : (ring q).valuation (exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y - algebraMap κ K 1) < 1 := by
    have e : exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y - algebraMap κ K 1 = (exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y *
        (algebraMap κ K t - 3) ^ 2 - algebraMap κ K ((t - 3) ^ 2)) *
          algebraMap κ K ((t - 3) ^ 2)⁻¹ := by
      rw [map_inv₀]; simp only [map_pow, map_sub, map_ofNat, map_one]; field_simp
    rw [e]; exact valuation_mul_lt_one_of_mem_3 this (algebra_map_mem_ring q _)
  have wed_100 := valuation_eq_one_of_close_to_nonzero_scalar (algebra_map_mem_ring q) one_ne_zero h1
  refine ⟨valuation_exponent_eq_neg wed_100, ?_⟩
  have := coeff_zero_eq_zero_of_valuation_lt_one h1
  rw [map_sub, AlgHom.commutes, algebraic_image_eq_of_residue_eq, HahnSeries.coeff_sub, HahnSeries.C_apply,
    HahnSeries.coeff_single_same, sub_eq_zero] at this
  exact this

lemma geometrically_integral_of_dominant_1 (x g : K)
    (hg : ∀ V : ValuationSubring K, (∀ a, algebraMap κ K a ∈ V) → x ∈ V → g ∈ V) :
    IsIntegral (Algebra.adjoin κ {x}) g := by
  have hmem :
      g ∈ (integralClosure (Subring.closure (Set.range (algebraMap κ K) ∪ {x})) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact hg V (fun a => hV (Or.inl ⟨a, rfl⟩)) (hV (Or.inr rfl))
  rw [← Algebra.adjoin_eq_ring_closure] at hmem
  exact hmem

lemma aeval_inv_reflect_1 {x : K} (hx : x ≠ 0) (f : κ[X]) {N : ℕ} (hf : f.natDegree ≤ N) :
    aeval x⁻¹ (reflect N f) = aeval x f * x⁻¹ ^ N := by
  let _ := invertibleOfNonzero hx
  have := eval₂_reflect_mul_pow (algebraMap κ K) x N f hf
  rw [invOf_eq_inv] at this
  simp only [aeval_def]
  rw [← this, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]

lemma constant_eq_zero_of_valuation_lt_one (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P) {c : κ}
    (h : P.valuation (algebraMap κ K c) < 1) : c = 0 := by
  by_contra hc; rw [valuation_le_of_norm_le hκ hc] at h; exact lt_irrefl _ h

lemma exists_representation_of_degree_bounds (x y h : K) (Q : K →ₐ[κ] κ⸨X⸩) (b : κ) (hQ : point_coordinate_condition Q x⁻¹ (y / x ^ 3) 0 b)
    (hx0 : x ≠ 0) (linear_forms_height_1 : h ∈ ring Q) (p qq : κ[X]) (hpq : h * x ^ 2 = aeval x p + aeval x qq * y)
    (k : ℕ) (hp : p.natDegree ≤ k + 3) (hq : qq.natDegree ≤ k) :
    p.coeff (k + 3) + qq.coeff k * b = 0 := by
  have hκ := algebra_map_mem_ring Q
  have e : h * x⁻¹ ^ (k + 1) =
      aeval x⁻¹ (reflect (k + 3) p) + aeval x⁻¹ (reflect k qq) * (y / x ^ 3) := by
    rw [aeval_inv_reflect_1 hx0 p hp, aeval_inv_reflect_1 hx0 qq hq, div_eq_mul_inv, ← inv_pow]
    have h_loc_24253 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    linear_combination x⁻¹ ^ (k + 3) * hpq - h * x⁻¹ ^ (k + 1) * (1 + x * x⁻¹) * h_loc_24253
  have h1 : (ring Q).valuation (h * x⁻¹ ^ (k + 1)) < 1 := by
    rw [show h * x⁻¹ ^ (k + 1) = (x⁻¹ - algebraMap κ K 0) * (x⁻¹ ^ k * h) by
      rw [map_zero, sub_zero]; ring]
    exact valuation_mul_lt_one_of_mem_3 (valuation_first_coordinate_sub_lt_one hQ) (mul_mem (pow_mem (coordinate_mem_linear_filtration hQ) k) linear_forms_height_1)
  have h2 := polynomial_residue_estimate hκ (coordinate_mem_linear_filtration hQ) (snd_mem_ring hQ) (valuation_first_coordinate_sub_lt_one hQ) (valuation_second_coordinate_sub_lt_one hQ) (reflect (k + 3) p) (reflect k qq)
  rw [← e] at h2
  have h3 := Valuation.map_sub_lt _ h1 h2
  rw [sub_sub_cancel] at h3
  have h4 := constant_eq_zero_of_valuation_lt_one _ hκ h3
  simpa [← coeff_zero_eq_eval_zero, coeff_reflect] using h4


lemma field_tower_derivation_property_of_uniformity (t : κ) (x y : K) (j j' q q' : K →ₐ[κ] κ⸨X⸩) (hj : point_coordinate_condition j x y 0 (3 * t))
    (hj' : point_coordinate_condition j' x y 0 (-(3 * t))) (hq : point_coordinate_condition q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)))
    (hq' : point_coordinate_condition q' x⁻¹ (y / x ^ 3) 0 (-(2 * (t + 1)))) (abv_100 : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0)
    (exc_101 : t ≠ 0) (mem_base_of_mem_dvr_localizations : t + 1 ≠ 0) (hx0 : x ≠ 0)
    (hnorm : ∀ f : K, IsIntegral (Algebra.adjoin κ {x}) f →
      ∃ p q : κ[X], f = aeval x p + aeval x q * y)
    (h : K) (hoff : regular_at_laurent_place j h) : (j h).order ≠ -1 ∧ (j h).order ≠ -2 := by
  suffices H : -2 ≤ (j h).order → (j h).order < 0 → False by
    constructor <;> intro e <;> exact H (by omega) (by omega)
  intro hlo hhi
  have h_loc_13677 : (j x).order = 1 := by simpa using coordinate_difference_order_one hj
  have h_loc_7231 : (j x⁻¹).order = -1 := by rw [valuation_exponent_inv_3 j hx0, h_loc_13677]
  have log_height_linear_family : h ≠ 0 := by rintro rfl; simp at hhi
  have hint : IsIntegral (Algebra.adjoin κ {x}) (h * x ^ 2) := by
    apply geometrically_integral_of_dominant_1
    intro V h_loc_5415 hxV
    by_cases hex : ∃ z ∈ V, (j z).order < 0
    · exact mul_mem (hoff V h_loc_5415 hex) (pow_mem hxV 2)
    · simp only [not_exists, not_and, not_lt] at hex
      apply mem_of_order_nonneg j V h_loc_5415 hex
      rw [valuation_exponent_mul j log_height_linear_family (pow_ne_zero 2 hx0), valuation_exponent_pow, h_loc_13677]; simp; omega
  obtain ⟨p, qq, hpq⟩ := hnorm _ hint
  have h_loc_10288 : ∀ Q : K →ₐ[κ] κ⸨X⸩, ∀ b, point_coordinate_condition Q x⁻¹ (y / x ^ 3) 0 b → h ∈ ring Q := fun Q b hQ =>
    hoff (ring Q) (algebra_map_mem_ring Q) ⟨x⁻¹, coordinate_mem_linear_filtration hQ, by rw [h_loc_7231]; norm_num⟩
  set k := max (p.natDegree - 3) qq.natDegree with hk
  have hp : p.natDegree ≤ k + 3 := by omega
  have rat_norm_inv_two_le_one : qq.natDegree ≤ k := le_max_right _ _
  have c1 := exists_representation_of_degree_bounds x y h q _ hq hx0 (h_loc_10288 q _ hq) p qq hpq k hp rat_norm_inv_two_le_one
  have c2 := exists_representation_of_degree_bounds x y h q' _ hq' hx0 (h_loc_10288 q' _ hq') p qq hpq k hp rat_norm_inv_two_le_one
  have h_ne_zero_1187 : qq.coeff k = 0 := by
    have : qq.coeff k * (2 * (2 * (t + 1))) = 0 := by linear_combination c1 - c2
    rcases mul_eq_zero.mp this with e | e
    · exact e
    · exact absurd e (mul_ne_zero h2 (mul_ne_zero h2 mem_base_of_mem_dvr_localizations))
  have hpk : p.coeff (k + 3) = 0 := by rw [h_ne_zero_1187, zero_mul, add_zero] at c1; exact c1
  have hlo_172 : qq = 0 := by
    by_contra tan_101
    rcases le_or_gt (p.natDegree - 3) qq.natDegree with hle | hlt
    · have : k = qq.natDegree := max_eq_right hle
      rw [this] at h_ne_zero_1187; exact tan_101 (leadingCoeff_eq_zero.mp h_ne_zero_1187)
    · have prime_measure_eq_4 : k + 3 = p.natDegree := by have := max_eq_left hlt.le; omega
      rw [prime_measure_eq_4] at hpk
      have hp0 := leadingCoeff_eq_zero.mp hpk
      rw [hp0, natDegree_zero] at hlt; omega
  have hp2 : p.natDegree ≤ 2 := by
    by_contra hgt
    have prime_measure_eq_4 : k + 3 = p.natDegree := by rw [hlo_172, natDegree_zero] at hk; omega
    rw [prime_measure_eq_4] at hpk
    have hp0 := leadingCoeff_eq_zero.mp hpk
    rw [hp0, natDegree_zero] at hgt; omega
  rw [hlo_172, map_zero, zero_mul, add_zero] at hpq
  have hpe : aeval x p = algebraMap κ K (p.coeff 0) +
      x * (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2)) := by
    conv_lhs => rw [as_sum_range' p 3 (by omega)]
    simp [Finset.sum_range_succ, aeval_monomial]; ring
  have hpq' := hpq.trans hpe
  have hyv : (ring j').valuation (y - algebraMap κ K (3 * t)) = 1 := by
    apply valuation_eq_one_of_close_to_nonzero_scalar (algebra_map_mem_ring j') (c := -(6 * t)) (neg_ne_zero.mpr (mul_ne_zero abv_100 exc_101))
    have := valuation_second_coordinate_sub_lt_one hj'
    convert this using 2
    simp only [map_neg, map_mul, map_ofNat]; ring
  have h_loc_21860 : y - algebraMap κ K (3 * t) ≠ 0 := fun e => by
    rw [e, map_zero] at hyv; exact zero_ne_one hyv
  have hjm : h ∈ ring j' := hoff (ring j') (algebra_map_mem_ring j') ⟨(y - algebraMap κ K (3 * t))⁻¹,
    (ring j').mem_of_valuation_le_one _ (by rw [map_inv₀, hyv, inv_one]),
    by rw [valuation_exponent_inv_3 j h_loc_21860]; have := (valuation_lt_one_iff_order_pos_3 h_loc_21860).mp (valuation_second_coordinate_sub_lt_one hj); omega⟩
  have hxs : (ring j').valuation (x - algebraMap κ K 0) < 1 := valuation_first_coordinate_sub_lt_one hj'
  have hxP := coordinate_mem_linear_filtration hj'
  have hκ := algebra_map_mem_ring j'
  have hxz : x - algebraMap κ K 0 = x := by rw [map_zero, sub_zero]
  have hc0 : p.coeff 0 = 0 := by
    apply constant_eq_zero_of_valuation_lt_one (ring j') hκ
    have e : algebraMap κ K (p.coeff 0) = (x - algebraMap κ K 0) *
        (x * h - (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2))) := by
      rw [hxz]; linear_combination -hpq'
    rw [e]
    exact valuation_mul_lt_one_of_mem_3 hxs (sub_mem (mul_mem hxP hjm) (add_mem (hκ _) (mul_mem hxP (hκ _))))
  rw [hc0, map_zero, zero_add] at hpq'
  have hc1 : p.coeff 1 = 0 := by
    apply constant_eq_zero_of_valuation_lt_one (ring j') hκ
    have h' : x * (h * x - (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2))) = 0 := by
      linear_combination hpq'
    have h'' := (mul_eq_zero.mp h').resolve_left hx0
    have e : algebraMap κ K (p.coeff 1) =
        (x - algebraMap κ K 0) * (h - algebraMap κ K (p.coeff 2)) := by
      rw [hxz]; linear_combination -h''
    rw [e]; exact valuation_mul_lt_one_of_mem_3 hxs (sub_mem hjm (hκ _))
  rw [hc1, map_zero, zero_add] at hpq'
  have h_loc_6867 : h = algebraMap κ K (p.coeff 2) := by
    have : x ^ 2 * (h - algebraMap κ K (p.coeff 2)) = 0 := by linear_combination hpq'
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hx0))
  rw [h_loc_6867, order_constant_eq_zero] at hhi; exact lt_irrefl _ hhi


theorem prime_specialization_of_uniformizer (field_data : SlopeComparisonHypotheses) (pop : bombieri_lang_conjecture_10) (t : κ) (x y : K)
    (ht : 6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0) (hH : HyperellipticLaurentPair (theta_coordinate_products t) x y) :
    (∃ i j : K →ₐ[κ] κ⸨X⸩, embedding_comparison_condition i j 4 (exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y) ∧
      ∀ h, regular_at_laurent_place j h → (j h).order ≠ -1 ∧ (j h).order ≠ -2) ∧
      ∃ q : K →ₐ[κ] κ⸨X⸩, (∃ s, (q s).order = 1) ∧ (q (exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y)).order = 0 ∧
        (q (exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y)).coeff 0 = 1 := by
  have abv_100 : (6 : κ) ≠ 0 := left_ne_zero_of_mul ht
  have hc := right_ne_zero_of_mul ht
  have height_affine_pair_le : t - 3 ≠ 0 := right_ne_zero_of_mul hc
  have hc' := left_ne_zero_of_mul hc
  have height_pair_one : 3 * t - 1 ≠ 0 := right_ne_zero_of_mul hc'
  have combined_constant_le := left_ne_zero_of_mul hc'
  have mem_base_of_mem_dvr_localizations : t + 1 ≠ 0 := right_ne_zero_of_mul combined_constant_le
  have exc_101 : t ≠ 0 := left_ne_zero_of_mul combined_constant_le
  have h2 : (2 : κ) ≠ 0 := by
    intro e; apply abv_100; rw [show (6 : κ) = 2 * 3 by norm_num, e, zero_mul]
  have h3 : (3 : κ) ≠ 0 := by
    intro e; apply abv_100; rw [show (6 : κ) = 2 * 3 by norm_num, e, mul_zero]
  have good := (field_data.radical_extension_eq κ t abv_100).1 hc
  have hsep := good.2.1
  have h_loc_21260 : 0 < (theta_coordinate_products t).natDegree := by rw [good.2.2.1]; norm_num
  have zero_free_polydisc_iff_ring_bifiltration := field_data.radical_field_eq κ K (theta_coordinate_products t) x y h2 hsep h_loc_21260 hH
  have rev := field_data.reverse κ K 2 (theta_coordinate_products t) good
  have h_le_7456 := rev.2.2 x y hH
  have h_loc_4273 := field_data.radical_field_eq κ K _ _ _ h2 rev.1 rev.2.1 h_le_7456
  have exists_spanning_field_generators := field_data.normal κ K (theta_coordinate_products t) x y h2 hsep h_loc_21260 hH
  have hx0 : x ≠ 0 := by rintro rfl; exact hH.1 isAlgebraic_zero
  have hx1 : x - 1 ≠ 0 := by
    intro e; apply hH.1; rw [sub_eq_zero.mp e]; exact isAlgebraic_one
  have hy := hH.2.1
  have hw : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (theta_coordinate_products t)) := h_le_7456.2.1
  have analytic_polynomial_condition_of_special_linear : ∀ s : κ, s ^ 2 = (2 * (t + 1)) ^ 2 →
      s ^ 2 = (reflect (2 * 2 + 2) (theta_coordinate_products t)).eval 0 := by
    intro s hs
    show _ = (reflect 6 (theta_coordinate_products t)).eval 0
    rw [hs, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), coeff_six_theta_coordinate_products]; ring
  obtain ⟨i, hi⟩ := zero_free_polydisc_iff_ring_bifiltration 1 (-3) (neg_ne_zero.mpr h3) (by simp [theta_coordinate_products]; norm_num)
  obtain ⟨j, hj⟩ := zero_free_polydisc_iff_ring_bifiltration 0 (3 * t) (mul_ne_zero h3 exc_101) (by simp [theta_coordinate_products]; ring)
  obtain ⟨j', hj'⟩ :=
    zero_free_polydisc_iff_ring_bifiltration 0 (-(3 * t)) (neg_ne_zero.mpr (mul_ne_zero h3 exc_101)) (by simp [theta_coordinate_products]; ring)
  obtain ⟨q, hq⟩ := h_loc_4273 0 (2 * (t + 1)) (mul_ne_zero h2 mem_base_of_mem_dvr_localizations) (analytic_polynomial_condition_of_special_linear _ rfl)
  obtain ⟨q', hq'⟩ :=
    h_loc_4273 0 (-(2 * (t + 1))) (neg_ne_zero.mpr (mul_ne_zero h2 mem_base_of_mem_dvr_localizations)) (analytic_polynomial_condition_of_special_linear _ (by ring))
  have hq3 : point_coordinate_condition q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)) := hq
  have h_loc_15694 : point_coordinate_condition q' x⁻¹ (y / x ^ 3) 0 (-(2 * (t + 1))) := hq'
  have witt_pair_kernel := pop κ K (theta_coordinate_products t) x y h2 hsep h_loc_21260 hH
  have hoff := fun (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P)
      (hPi : ∃ z ∈ P, (i z).order < 0) (h_loc_21592 : ∃ z ∈ P, (j z).order < 0) =>
    exists_common_exceptional_integer t x y P hκ abv_100 h2 exc_101 height_pair_one height_affine_pair_le hx0 hx1 hy hw
      (fun h1 h_loc_21736 => by
        obtain ⟨z, hz, hlt⟩ := hPi
        exact absurd (witt_pair_kernel i 1 (-3) hi P hκ h1 h_loc_21736 z hz) (not_le.mpr hlt))
      (fun h1 h_loc_21736 => by
        obtain ⟨z, hz, hlt⟩ := h_loc_21592
        exact absurd (witt_pair_kernel j 0 (3 * t) hj P hκ h1 h_loc_21736 z hz) (not_le.mpr hlt))
  refine ⟨⟨i, j, ⟨⟨_, coordinate_difference_order_one hi⟩, ⟨_, coordinate_difference_order_one hj⟩, by norm_num, ?_, ?_,
    fun P hκ hPi h_loc_21592 => (hoff P hκ hPi h_loc_21592).1, fun P hκ hPi h_loc_21592 => (hoff P hκ hPi h_loc_21592).2⟩,
    fun h hh => field_tower_derivation_property_of_uniformity t x y j j' q q' hj hj' hq3 h_loc_15694 abv_100 h2 exc_101 mem_base_of_mem_dvr_localizations hx0
      (fun f hf => (exists_spanning_field_generators.2.2 f).2.mp hf) h hh⟩, q, ⟨_, coordinate_difference_order_one hq⟩,
    (constant_coeff_vanishes t x y q hq3 height_affine_pair_le hx0).1, (constant_coeff_vanishes t x y q hq3 height_affine_pair_le hx0).2⟩
  · rw [theta_curve_local_coordinate_relation t x y i hi abv_100 h2 height_pair_one height_affine_pair_le hx0 hx1 hy]; norm_num
  · rw [order_ring_model_eq_neg_four t x y j hj abv_100 h2 exc_101 height_affine_pair_le hx0]; norm_num

end nonarchimedean_condition_1

theorem number_field_absolute_value_property_3 : place_height_condition_1 := by
  intro field_data pop κ K _ _ _ t x y ht hH
  exact nonarchimedean_condition_1.prime_specialization_of_uniformizer field_data pop t x y ht hH

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

import Mathlib
import P.IterateGrowthBounds_M05918

set_option autoImplicit false

namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix

section h_arg_5441
variable {m : ℕ}

def rational_denominator_condition (q : ℕ) (a : ℚ) : Prop := ∃ z : ℤ, (q : ℚ) * a = z

theorem denominator_condition_of_dvd {q : ℕ} {a : ℚ} (h : a.den ∣ q) : rational_denominator_condition q a := by
  obtain ⟨k, hk⟩ := h
  refine ⟨(k : ℤ) * a.num, ?_⟩
  have h1 : a * (a.den : ℚ) = a.num := Rat.mul_den_eq_num a
  rw [hk]; push_cast
  calc ((a.den : ℚ) * k) * a = k * (a * a.den) := by ring
    _ = k * a.num := by rw [h1]

theorem den_dvd_of_denominator_condition {q : ℕ} {a : ℚ} (hq : 0 < q) (h : rational_denominator_condition q a) : a.den ∣ q := by
  obtain ⟨z, hz⟩ := h
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have ha : a = (z : ℚ) / (q : ℚ) := by
    rw [eq_div_iff hq', mul_comm]; exact hz
  have h2 := Rat.den_dvd z (q : ℤ)
  rw [Rat.divInt_eq_div] at h2
  push_cast at h2
  rw [← ha] at h2
  exact_mod_cast h2

theorem rational_denominator_add {q : ℕ} {a b : ℚ} (ha : rational_denominator_condition q a) (hb : rational_denominator_condition q b) : rational_denominator_condition q (a + b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x + y, by push_cast; rw [mul_add, hx, hy]⟩

theorem rational_denominator_sub {q : ℕ} {a b : ℚ} (ha : rational_denominator_condition q a) (hb : rational_denominator_condition q b) : rational_denominator_condition q (a - b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x - y, by push_cast; rw [mul_sub, hx, hy]⟩

theorem rational_denominator_neg {q : ℕ} {a : ℚ} (ha : rational_denominator_condition q a) : rational_denominator_condition q (-a) := by
  obtain ⟨x, hx⟩ := ha
  exact ⟨-x, by push_cast; rw [mul_neg, hx]⟩

theorem denominator_condition_mul {p r : ℕ} {a b : ℚ} (ha : rational_denominator_condition p a) (hb : rational_denominator_condition r b) : rational_denominator_condition (p * r) (a * b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x * y, by push_cast; rw [← hx, ← hy]; ring⟩

theorem denominator_condition_of_dvd_1 {p r : ℕ} {a : ℚ} (h : p ∣ r) (ha : rational_denominator_condition p a) : rational_denominator_condition r a := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨x, hx⟩ := ha
  exact ⟨(k : ℤ) * x, by push_cast; rw [← hx]; ring⟩

theorem rational_denominator_sum {q : ℕ} (f : Fin m → ℚ) (h : ∀ i, rational_denominator_condition q (f i)) : rational_denominator_condition q (∑ i, f i) :=
  Finset.sum_induction f (rational_denominator_condition q) (fun _ _ => rational_denominator_add) ⟨0, by simp⟩ (fun i _ => h i)

theorem rational_denominator_mul_vec {p r : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ)
    (hA : ∀ i j, rational_denominator_condition p (A i j)) (wed_100 : ∀ i, rational_denominator_condition r (v i)) (i : Fin m) : rational_denominator_condition (p * r) ((A *ᵥ v) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact rational_denominator_sum _ fun j => denominator_condition_mul (hA i j) (wed_100 j)

theorem vec_mul_denominator_bound {p r : ℕ} (v : Fin m → ℚ) (A : Matrix (Fin m) (Fin m) ℚ)
    (wed_100 : ∀ i, rational_denominator_condition r (v i)) (hA : ∀ i j, rational_denominator_condition p (A i j)) (j : Fin m) : rational_denominator_condition (r * p) ((v ᵥ* A) j) := by
  simp only [Matrix.vecMul, dotProduct]
  exact rational_denominator_sum _ fun i => denominator_condition_mul (wed_100 i) (hA i j)

def rational_matrix_pairing (ψ : Matrix (Fin m) (Fin m) ℚ) (u v : Fin m → ℚ) : ℚ := u ⬝ᵥ (ψ *ᵥ v)

theorem matrix_pairing_skew_2 {ψ : Matrix (Fin m) (Fin m) ℚ} (hψ : ψᵀ = -ψ) (u v : Fin m → ℚ) :
    rational_matrix_pairing ψ u v = - rational_matrix_pairing ψ v u := by
  unfold rational_matrix_pairing
  rw [dotProduct_mulVec u, dotProduct_comm, ← mulVec_transpose, hψ, neg_mulVec, dotProduct_neg]

theorem pairing_self_eq_zero {ψ : Matrix (Fin m) (Fin m) ℚ} (hψ : ψᵀ = -ψ) (u : Fin m → ℚ) : rational_matrix_pairing ψ u u = 0 := by
  have := matrix_pairing_skew_2 hψ u u; linarith

theorem pairing_self_adjoint {ψ e : Matrix (Fin m) (Fin m) ℚ} (h : eᵀ * ψ = ψ * e) (u v : Fin m → ℚ) :
    rational_matrix_pairing ψ (e *ᵥ u) v = rational_matrix_pairing ψ u (e *ᵥ v) := by
  unfold rational_matrix_pairing
  have h1 : (e *ᵥ u) ⬝ᵥ (ψ *ᵥ v) = u ⬝ᵥ (eᵀ *ᵥ (ψ *ᵥ v)) := by rw [dotProduct_mulVec u, vecMul_transpose]
  rw [h1, mulVec_mulVec, h, ← mulVec_mulVec]

theorem matrix_pairing_sub_smul (ψ : Matrix (Fin m) (Fin m) ℚ) (u v w : Fin m → ℚ) (a b : ℚ) :
    rational_matrix_pairing ψ u (a • v - b • w) = a * rational_matrix_pairing ψ u v - b * rational_matrix_pairing ψ u w := by
  simp [rational_matrix_pairing, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]

theorem matrix_pairing_zero_left (ψ : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ) : rational_matrix_pairing ψ 0 v = 0 := by
  simp [rational_matrix_pairing]

theorem sum_vec_mul_eq_pairing (ψ : Matrix (Fin m) (Fin m) ℚ) (u v : Fin m → ℚ) : ∑ i, (u ᵥ* ψ) i * v i = rational_matrix_pairing ψ u v := by
  unfold rational_matrix_pairing; rw [dotProduct_mulVec]; rfl

def paired_rank_matrix (ψ : Matrix (Fin m) (Fin m) ℚ) (x y : Fin m → ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  vecMulVec y (x ᵥ* ψ) - vecMulVec x (y ᵥ* ψ)

theorem outer_product_mul_vec (u w v : Fin m → ℚ) : vecMulVec u w *ᵥ v = (w ⬝ᵥ v) • u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem vec_mul_outer_product (w u t : Fin m → ℚ) : w ᵥ* vecMulVec u t = (w ⬝ᵥ u) • t := by
  funext j
  simp only [Matrix.vecMul, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem alternating_operator_mul_vec (ψ : Matrix (Fin m) (Fin m) ℚ) (x y v : Fin m → ℚ) :
    paired_rank_matrix ψ x y *ᵥ v = rational_matrix_pairing ψ x v • y - rational_matrix_pairing ψ y v • x := by
  unfold paired_rank_matrix rational_matrix_pairing
  rw [sub_mulVec, outer_product_mul_vec, outer_product_mul_vec, ← dotProduct_mulVec, ← dotProduct_mulVec]

theorem rational_matrix_ext_mul_vec {A B : Matrix (Fin m) (Fin m) ℚ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem rank_lt_of_strict_range (A B : Matrix (Fin m) (Fin m) ℚ) (hBA : ∀ v, ∃ w, B *ᵥ v = A *ᵥ w) (x : Fin m → ℚ)
    (hx : ∃ w, x = A *ᵥ w) (hxB : ∀ w, x ≠ B *ᵥ w) : B.rank < A.rank := by
  unfold Matrix.rank
  apply Submodule.finrank_lt_finrank_of_lt
  rw [SetLike.lt_iff_le_and_exists]
  refine ⟨?_, x, ?_, ?_⟩
  · intro z hz
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hz
    obtain ⟨w, hw⟩ := hBA v
    exact LinearMap.mem_range.2 ⟨w, by rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hw]⟩
  · obtain ⟨w, rfl⟩ := hx
    exact LinearMap.mem_range.2 ⟨w, Matrix.mulVecLin_apply _ _⟩
  · intro hz
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hz
    exact hxB w (by rw [← hw, Matrix.mulVecLin_apply])

theorem exists_common_divisor_bezout (v : Fin m → ℤ) (i0 : Fin m) (h0 : v i0 ≠ 0) :
    ∃ d : ℤ, ∃ a : Fin m → ℤ, d ≠ 0 ∧ (∀ i, d ∣ v i) ∧ ∑ i, a i * v i = d := by
  haveI := IsPrincipalIdealRing.principal (Ideal.span (Set.range v))
  obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal (Ideal.span (Set.range v))
  have hmem : d ∈ Ideal.span (Set.range v) := by rw [hd]; exact Submodule.mem_span_singleton_self d
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hmem
  have h_loc_17015 : ∀ i, d ∣ v i := fun i => by
    have h3 : v i ∈ Ideal.span (Set.range v) := Ideal.subset_span ⟨i, rfl⟩
    rw [hd] at h3
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h3
    exact ⟨a, by rw [← ha, smul_eq_mul, mul_comm]⟩
  refine ⟨d, c, fun h => h0 ?_, h_loc_17015, by simpa [smul_eq_mul] using hc⟩
  have h4 := h_loc_17015 i0
  rw [h] at h4
  exact zero_dvd_iff.1 h4

theorem inverse_pairing_denominator_bound (ψ : Matrix (Fin m) (Fin m) ℚ) (bracket_quadratic_form_le definable_formula_exists_arrays : ℕ) (hψ : ψᵀ = -ψ) (hd : ψ.det ≠ 0)
    (h1 : ∀ i j, rational_denominator_condition bracket_quadratic_form_le (ψ i j)) (h2 : ∀ i j, rational_denominator_condition definable_formula_exists_arrays (ψ⁻¹ i j))
    (e : Matrix (Fin m) (Fin m) ℚ) (matrix_intertwines_complexification : ℕ) (h_loc_5649 : 0 < matrix_intertwines_complexification) (intertwine_transformed_operator : e * e = e) (heψ : eᵀ * ψ = ψ * e)
    (he : ∀ i j, rational_denominator_condition matrix_intertwines_complexification (e i j)) (he0 : e ≠ 0) :
    ∃ x y : Fin m → ℚ, (∀ i, rational_denominator_condition 1 (x i)) ∧ (∀ i, rational_denominator_condition (matrix_intertwines_complexification * definable_formula_exists_arrays) (y i)) ∧ rational_matrix_pairing ψ x y = 1 ∧
      e *ᵥ x = x ∧ e *ᵥ y = y ∧
      (e - paired_rank_matrix ψ x y) * (e - paired_rank_matrix ψ x y) = e - paired_rank_matrix ψ x y ∧
      (e - paired_rank_matrix ψ x y)ᵀ * ψ = ψ * (e - paired_rank_matrix ψ x y) ∧
      (∀ i j, rational_denominator_condition (matrix_intertwines_complexification * bracket_quadratic_form_le * definable_formula_exists_arrays) ((e - paired_rank_matrix ψ x y) i j)) ∧
      (e - paired_rank_matrix ψ x y).rank < e.rank ∧ (e - paired_rank_matrix ψ x y) *ᵥ x = 0 ∧ (e - paired_rank_matrix ψ x y) *ᵥ y = 0 ∧
      e * (e - paired_rank_matrix ψ x y) = e - paired_rank_matrix ψ x y := by
  classical
  obtain ⟨i0, eventually_eq_of_equal_invariants, hij⟩ : ∃ i j, e i j ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact he0 (Matrix.ext fun i j => by simpa using hc i j)
  choose nn hnn using fun i => he i eventually_eq_of_equal_invariants
  have hq : (matrix_intertwines_complexification : ℚ) ≠ 0 := by positivity
  have form_nonneg_of_mem : nn i0 ≠ 0 := by
    intro h
    have h5 := hnn i0
    rw [h] at h5
    push_cast at h5
    exact hij ((mul_eq_zero.1 h5).resolve_left hq)
  obtain ⟨d, a, has_matrix_derivative_at_ratio, h_loc_17015, hsum⟩ := exists_common_divisor_bezout nn i0 form_nonneg_of_mem
  have hdi_100 : (d : ℚ) ≠ 0 := by exact_mod_cast has_matrix_derivative_at_ratio
  obtain ⟨x, hxd⟩ : ∃ x : Fin m → ℚ, ∀ i, x i = ((nn i / d : ℤ) : ℚ) := ⟨_, fun i => rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : Fin m → ℚ, ∀ i, a' i = (a i : ℚ) := ⟨_, fun i => rfl⟩
  obtain ⟨y, h_loc_14963⟩ : ∃ y : Fin m → ℚ, y = e *ᵥ (ψ⁻¹ *ᵥ a') := ⟨_, rfl⟩
  have hxc : ∀ i, x i = (matrix_intertwines_complexification : ℚ) / d * e i eventually_eq_of_equal_invariants := by
    intro i; rw [hxd, Int.cast_div (h_loc_17015 i) hdi_100, ← hnn]; ring
  have hcol : ∀ i, ∑ k, e i k * e k eventually_eq_of_equal_invariants = e i eventually_eq_of_equal_invariants := fun i => by
    have abv_100 := congrFun (congrFun intertwine_transformed_operator i) eventually_eq_of_equal_invariants
    rwa [Matrix.mul_apply] at abv_100
  have hex : e *ᵥ x = x := by
    funext i
    simp only [Matrix.mulVec, dotProduct, hxc]
    rw [← hcol i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have int_109 : (∑ i, nn i / d * a i) = 1 := by
    have h3 : (∑ i, nn i / d * a i) * d = ∑ i, a i * nn i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mul_comm (a i), mul_right_comm, Int.ediv_mul_cancel (h_loc_17015 i)]
    exact mul_right_cancel₀ has_matrix_derivative_at_ratio (by rw [h3, hsum, one_mul])
  have hxa : x ⬝ᵥ a' = 1 := by
    have e1 : ((∑ i, nn i / d * a i : ℤ) : ℚ) = 1 := by rw [int_109]; simp
    rw [← e1]; push_cast
    simp only [dotProduct, hxd, ha']
  have h_loc_7920 : ∀ i, rational_denominator_condition 1 (x i) := fun i => ⟨nn i / d, by rw [hxd]; simp⟩
  have h_loc_24054 : ∀ i, rational_denominator_condition 1 (a' i) := fun i => ⟨a i, by rw [ha']; simp⟩
  have h_loc_2761 : ∀ i, rational_denominator_condition (matrix_intertwines_complexification * definable_formula_exists_arrays) (y i) := fun i => by
    have h7 := rational_denominator_mul_vec e _ he (rational_denominator_mul_vec ψ⁻¹ a' h2 h_loc_24054) i
    rw [mul_one] at h7
    rw [h_loc_14963]; exact h7
  have h_integrable_36 : IsUnit ψ.det := isUnit_iff_ne_zero.2 hd
  have h_loc_11048 : ψ * ψ⁻¹ = 1 := Matrix.mul_nonsing_inv ψ h_integrable_36
  have h_loc_12582 : ∀ v, e *ᵥ (e *ᵥ v) = e *ᵥ v := fun v => by rw [mulVec_mulVec, intertwine_transformed_operator]
  have h_loc_17223 : e *ᵥ y = y := by rw [h_loc_14963, h_loc_12582]
  have hxy : rational_matrix_pairing ψ x y = 1 := by
    rw [h_loc_14963, ← pairing_self_adjoint heψ, hex]
    unfold rational_matrix_pairing
    rw [mulVec_mulVec, h_loc_11048, one_mulVec, hxa]
  have hyx : rational_matrix_pairing ψ y x = -1 := by rw [matrix_pairing_skew_2 hψ, hxy]
  have hxx : rational_matrix_pairing ψ x x = 0 := pairing_self_eq_zero hψ x
  have h_loc_7969 : rational_matrix_pairing ψ y y = 0 := pairing_self_eq_zero hψ y
  obtain ⟨P, hP⟩ : ∃ P, P = paired_rank_matrix ψ x y := ⟨_, rfl⟩
  have h_mem_1051 : ∀ v, P *ᵥ v = rational_matrix_pairing ψ x v • y - rational_matrix_pairing ψ y v • x := fun v => by rw [hP, alternating_operator_mul_vec]
  have hPx : P *ᵥ x = x := by rw [h_mem_1051, hxx, hyx]; simp
  have h_loc_15097 : P *ᵥ y = y := by rw [h_mem_1051, hxy, h_loc_7969]; simp
  have h_loc_6435 : ∀ v, e *ᵥ (P *ᵥ v) = P *ᵥ v := fun v => by
    rw [h_mem_1051, mulVec_sub, mulVec_smul, mulVec_smul, hex, h_loc_17223]
  have h_loc_21056 : ∀ v, P *ᵥ (e *ᵥ v) = P *ᵥ v := fun v => by
    rw [h_mem_1051, h_mem_1051, ← pairing_self_adjoint heψ x v, ← pairing_self_adjoint heψ y v, hex, h_loc_17223]
  have h_loc_24423 : ∀ v, P *ᵥ (P *ᵥ v) = P *ᵥ v := fun v => by
    rw [h_mem_1051 v, h_mem_1051, matrix_pairing_sub_smul, matrix_pairing_sub_smul, hxy, hxx, h_loc_7969, hyx]
    simp
  have h_loc_10681 : (e - P) * (e - P) = e - P := rational_matrix_ext_mul_vec fun v => by
    rw [← mulVec_mulVec]
    simp only [sub_mulVec, mulVec_sub, h_loc_12582, h_loc_6435, h_loc_21056, h_loc_24423]
    abel
  have h_loc_14498 : ∀ u : Fin m → ℚ, u ᵥ* ψ = -(ψ *ᵥ u) := fun u => by
    rw [← mulVec_transpose, hψ, neg_mulVec]
  have h_loc_11712 : Pᵀ * ψ = ψ * P := rational_matrix_ext_mul_vec fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, h_mem_1051 v, hP]
    unfold paired_rank_matrix
    rw [vecMul_sub, vec_mul_outer_product, vec_mul_outer_product, h_loc_14498, h_loc_14498, mulVec_sub, mulVec_smul, mulVec_smul]
    unfold rational_matrix_pairing
    rw [dotProduct_comm (ψ *ᵥ v) y, dotProduct_comm (ψ *ᵥ v) x]
    simp only [smul_neg, sub_neg_eq_add]
    abel
  have h_loc_19615 : (e - P)ᵀ * ψ = ψ * (e - P) := by
    rw [transpose_sub, sub_mul, mul_sub, heψ, h_loc_11712]
  have h_loc_18389 : ∀ i j, rational_denominator_condition (matrix_intertwines_complexification * bracket_quadratic_form_le * definable_formula_exists_arrays) ((e - P) i j) := fun i j => by
    rw [Matrix.sub_apply, hP]
    unfold paired_rank_matrix
    rw [Matrix.sub_apply, vecMulVec_apply, vecMulVec_apply]
    refine rational_denominator_sub (denominator_condition_of_dvd_1 ⟨bracket_quadratic_form_le * definable_formula_exists_arrays, by ring⟩ (he i j)) (rational_denominator_sub ?_ ?_)
    · exact denominator_condition_of_dvd_1 ⟨1, by ring⟩ (denominator_condition_mul (h_loc_2761 i) (vec_mul_denominator_bound x ψ h_loc_7920 h1 j))
    · exact denominator_condition_of_dvd_1 ⟨1, by ring⟩ (denominator_condition_mul (h_loc_7920 i) (vec_mul_denominator_bound y ψ h_loc_2761 h1 j))
  have h_loc_60 : (e - P) *ᵥ x = 0 := by rw [sub_mulVec, hex, hPx, sub_self]
  have h_loc_24845 : (e - P) *ᵥ y = 0 := by rw [sub_mulVec, h_loc_17223, h_loc_15097, sub_self]
  have h_loc_20276 : ∀ v, e *ᵥ ((e - P) *ᵥ v) = (e - P) *ᵥ v := fun v => by
    rw [sub_mulVec, mulVec_sub, h_loc_12582, h_loc_6435]
  have hee' : e * (e - P) = e - P := rational_matrix_ext_mul_vec fun v => by rw [← mulVec_mulVec, h_loc_20276]
  have hlt : (e - P).rank < e.rank := by
    refine rank_lt_of_strict_range e (e - P) (fun v => ⟨(e - P) *ᵥ v, (h_loc_20276 v).symm⟩) x ⟨x, hex.symm⟩ ?_
    intro w hw
    have h_loc_9582 : (e - P) *ᵥ x = x := by rw [hw, mulVec_mulVec, h_loc_10681]
    rw [h_loc_60] at h_loc_9582
    rw [← h_loc_9582] at hxa
    simp at hxa
  subst hP
  exact ⟨x, y, h_loc_7920, h_loc_2761, hxy, hex, h_loc_17223, h_loc_10681, h_loc_19615, h_loc_18389, hlt, h_loc_60, h_loc_24845, hee'⟩


theorem matrix_denominator_induction (ψ : Matrix (Fin m) (Fin m) ℚ) (bracket_quadratic_form_le definable_formula_exists_arrays : ℕ) (tangent_size_one_of_height_axioms : 0 < bracket_quadratic_form_le) (rat_norm_inv_two_le_one : 0 < definable_formula_exists_arrays) (hψ : ψᵀ = -ψ)
    (hd : ψ.det ≠ 0) (h1 : ∀ i j, rational_denominator_condition bracket_quadratic_form_le (ψ i j)) (h2 : ∀ i j, rational_denominator_condition definable_formula_exists_arrays (ψ⁻¹ i j)) :
    ∀ n (e : Matrix (Fin m) (Fin m) ℚ) (matrix_intertwines_complexification : ℕ), 0 < matrix_intertwines_complexification → e.rank ≤ n → e * e = e → eᵀ * ψ = ψ * e →
      (∀ i j, rational_denominator_condition matrix_intertwines_complexification (e i j)) →
      ∃ k, ∃ x y : Fin k → Fin m → ℚ, (∀ l i, rational_denominator_condition 1 (x l i)) ∧
        (∀ l i, rational_denominator_condition (matrix_intertwines_complexification * (bracket_quadratic_form_le * definable_formula_exists_arrays) ^ n * definable_formula_exists_arrays) (y l i)) ∧
        (∀ l l', rational_matrix_pairing ψ (x l) (x l') = 0) ∧ (∀ l l', rational_matrix_pairing ψ (y l) (y l') = 0) ∧
        (∀ l l', rational_matrix_pairing ψ (x l) (y l') = if l = l' then 1 else 0) ∧
        (∀ l, e *ᵥ x l = x l) ∧ (∀ l, e *ᵥ y l = y l) ∧ e = ∑ l, paired_rank_matrix ψ (x l) (y l) := by
  intro n
  induction n with
  | zero =>
    intro e matrix_intertwines_complexification h_loc_5649 hr intertwine_transformed_operator heψ he
    by_cases he0 : e = 0
    · exact ⟨0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0,
        fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, by simp [he0]⟩
    · obtain ⟨x, y, -, -, -, -, -, -, -, -, hlt, -⟩ := inverse_pairing_denominator_bound ψ bracket_quadratic_form_le definable_formula_exists_arrays hψ hd h1 h2 e matrix_intertwines_complexification h_loc_5649 intertwine_transformed_operator heψ he he0
      omega
  | succ n ih =>
    intro e matrix_intertwines_complexification h_loc_5649 hr intertwine_transformed_operator heψ he
    by_cases he0 : e = 0
    · exact ⟨0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0,
        fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, by simp [he0]⟩
    obtain ⟨x, y, h_loc_7920, h_loc_2761, hxy, hex, h_loc_17223, h_loc_10681, h_loc_19615, h_loc_18389, hlt, h_loc_60, h_loc_24845, hee'⟩ :=
      inverse_pairing_denominator_bound ψ bracket_quadratic_form_le definable_formula_exists_arrays hψ hd h1 h2 e matrix_intertwines_complexification h_loc_5649 intertwine_transformed_operator heψ he he0
    obtain ⟨k, X, Y, h_loc_15161, h_le_3682, h_loc_12064, h_loc_7458, hXY, heX, h_loc_23350, hsum⟩ :=
      ih (e - paired_rank_matrix ψ x y) (matrix_intertwines_complexification * bracket_quadratic_form_le * definable_formula_exists_arrays) (by positivity) (by omega) h_loc_10681 h_loc_19615 h_loc_18389
    have h_loc_14558 : ∀ u v, (e - paired_rank_matrix ψ x y) *ᵥ u = 0 → (e - paired_rank_matrix ψ x y) *ᵥ v = v → rational_matrix_pairing ψ u v = 0 :=
      fun u v hu wed_100 => by rw [← wed_100, ← pairing_self_adjoint h_loc_19615, hu, matrix_pairing_zero_left]
    have h_loc_1397 : ∀ u v, (e - paired_rank_matrix ψ x y) *ᵥ u = 0 → (e - paired_rank_matrix ψ x y) *ᵥ v = v → rational_matrix_pairing ψ v u = 0 :=
      fun u v hu wed_100 => by rw [matrix_pairing_skew_2 hψ, h_loc_14558 u v hu wed_100, neg_zero]
    refine ⟨k + 1, Fin.cons x X, Fin.cons y Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using h_loc_7920
      · simpa using h_loc_15161 l
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · intro i
        simpa using denominator_condition_of_dvd_1 ⟨(bracket_quadratic_form_le * definable_formula_exists_arrays) ^ (n + 1), by ring⟩ (h_loc_2761 i)
      · intro i
        simpa using denominator_condition_of_dvd_1 ⟨1, by ring⟩ (h_le_3682 l i)
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using pairing_self_eq_zero hψ x
      · simpa using h_loc_14558 x (X l') h_loc_60 (heX l')
      · simpa using h_loc_1397 x (X l) h_loc_60 (heX l)
      · simpa using h_loc_12064 l l'
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using pairing_self_eq_zero hψ y
      · simpa using h_loc_14558 y (Y l') h_loc_24845 (h_loc_23350 l')
      · simpa using h_loc_1397 y (Y l) h_loc_24845 (h_loc_23350 l)
      · simpa using h_loc_7458 l l'
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using hxy
      · rw [if_neg (Fin.succ_ne_zero l').symm]
        simpa using h_loc_14558 x (Y l') h_loc_60 (h_loc_23350 l')
      · rw [if_neg (Fin.succ_ne_zero l)]
        simpa using h_loc_1397 y (X l) h_loc_24845 (heX l)
      · simpa [Fin.succ_inj] using hXY l l'
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using hex
      · simp only [Fin.cons_succ]
        rw [← heX l, mulVec_mulVec, hee']
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using h_loc_17223
      · simp only [Fin.cons_succ]
        rw [← h_loc_23350 l, mulVec_mulVec, hee']
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hsum]
      abel

theorem transpose_mul_mul_apply_eq_pairing {κ : Type} [Fintype κ] (ψ : Matrix (Fin m) (Fin m) ℚ) (M : Matrix (Fin m) κ ℚ) (a b : κ) :
    (Mᵀ * ψ * M) a b = rational_matrix_pairing ψ (fun i => M i a) (fun i => M i b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rational_matrix_pairing, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end h_arg_5441

theorem intermediate_valuation_criterion_9 : substitution_intermediate_valuation_condition := by
  intro m
  refine ⟨2 * m + 3, ?_⟩
  intro ψ e g B hψ hd h_loc_6117 h_arg_6850 heB intertwine_transformed_operator heψ hr
  obtain ⟨bracket_quadratic_form_le, tangent_size_one_of_height_axioms, h_arg_5469, h_arg_9089⟩ := h_loc_6117
  obtain ⟨definable_formula_exists_arrays, rat_norm_inv_two_le_one, h_loc_24433, h_loc_24649⟩ := h_arg_6850
  obtain ⟨matrix_intertwines_complexification, h_loc_5649, h_arg_13953, h_arg_7806⟩ := heB
  have h1 : ∀ i j, rational_denominator_condition bracket_quadratic_form_le (ψ i j) := fun i j => denominator_condition_of_dvd (h_arg_9089 i j)
  have h2 : ∀ i j, rational_denominator_condition definable_formula_exists_arrays (ψ⁻¹ i j) := fun i j => denominator_condition_of_dvd (h_loc_24649 i j)
  have he : ∀ i j, rational_denominator_condition matrix_intertwines_complexification (e i j) := fun i j => denominator_condition_of_dvd (h_arg_7806 i j)
  have hrm : e.rank ≤ m := by simpa using Matrix.rank_le_card_width e
  obtain ⟨k, x, y, hxi, hyi, hxx, h_loc_7969, hxy, hex, h_loc_17223, hsum⟩ :=
    matrix_denominator_induction ψ bracket_quadratic_form_le definable_formula_exists_arrays tangent_size_one_of_height_axioms rat_norm_inv_two_le_one hψ hd h1 h2 m e matrix_intertwines_complexification h_loc_5649 hrm intertwine_transformed_operator heψ he
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Matrix (Fin m) (Fin k ⊕ Fin k) ℚ,
      σ' = Matrix.of fun i a => Sum.elim (fun l => y l i) (fun l => x l i) a := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Matrix (Fin k ⊕ Fin k) (Fin m) ℚ,
      σ = Matrix.of fun a j => Sum.elim (fun l => (x l ᵥ* ψ) j) (fun l => -(y l ᵥ* ψ) j) a := ⟨_, rfl⟩
  have h_loc_5274 : σ * σ' = 1 := by
    ext a b
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ, hσ', Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, sum_vec_mul_eq_pairing, Matrix.one_apply]
    · simp [hxy]
    · simp [hxx]
    · simp [h_loc_7969]
    · rw [matrix_pairing_skew_2 hψ, neg_neg, hxy]; simp [eq_comm]
  have h_loc_5346 : σ' * σ = e := by
    ext i j
    conv_rhs => rw [hsum]
    simp only [hσ, hσ', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.sum_apply, paired_rank_matrix, Matrix.sub_apply, vecMulVec_apply, mul_neg, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib]
    ring
  have h_loc_14523 : σ'ᵀ * ψ * σ' = J (Fin k) ℚ := by
    have blo_104 : J (Fin k) ℚ = Matrix.fromBlocks 0 (-1) 1 0 := rfl
    rw [blo_104]
    ext a b
    rw [transpose_mul_mul_apply_eq_pairing]
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · simpa using h_loc_7969 l l'
    · rw [matrix_pairing_skew_2 hψ, hxy]; simp [Matrix.one_apply, eq_comm]
    · rw [hxy]; simp [Matrix.one_apply]
    · simpa using hxx l l'
  have hk : k = g := by
    have r1 : (σ * σ').rank = k + k := by rw [h_loc_5274, Matrix.rank_one]; simp
    have r2 : (σ * σ').rank ≤ e.rank := by
      calc (σ * σ').rank = (σ * σ' * (σ * σ')).rank := by rw [h_loc_5274, Matrix.one_mul]
        _ = (σ * e * σ').rank := by rw [← h_loc_5346]; simp only [Matrix.mul_assoc]
        _ ≤ (σ * e).rank := Matrix.rank_mul_le_left _ _
        _ ≤ e.rank := Matrix.rank_mul_le_right _ _
    have add_le_mul_add_div : e.rank ≤ k + k := by
      calc e.rank = (σ' * σ).rank := by rw [h_loc_5346]
        _ ≤ σ'.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin k ⊕ Fin k) := Matrix.rank_le_card_width _
        _ = k + k := by simp
    omega
  subst hk
  have h_mem_1226 : 0 < matrix_intertwines_complexification * (bracket_quadratic_form_le * definable_formula_exists_arrays) ^ m * definable_formula_exists_arrays * bracket_quadratic_form_le := by positivity
  have h_loc_18040 : matrix_intertwines_complexification * (bracket_quadratic_form_le * definable_formula_exists_arrays) ^ m * definable_formula_exists_arrays * bracket_quadratic_form_le ≤ (B + 2) ^ (2 * m + 3) := by
    calc matrix_intertwines_complexification * (bracket_quadratic_form_le * definable_formula_exists_arrays) ^ m * definable_formula_exists_arrays * bracket_quadratic_form_le ≤ B * (B * B) ^ m * B * B := by gcongr
      _ = B ^ (2 * m + 3) := by ring
      _ ≤ (B + 2) ^ (2 * m + 3) := Nat.pow_le_pow_left (by omega) _
  refine ⟨σ, σ', h_loc_5274, h_loc_5346, h_loc_14523, ⟨_, h_mem_1226, h_loc_18040, fun a j => ?_⟩, ⟨_, h_mem_1226, h_loc_18040, fun i a => ?_⟩⟩
  · apply den_dvd_of_denominator_condition h_mem_1226
    rcases a with l | l <;> simp only [hσ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact denominator_condition_of_dvd_1 ⟨matrix_intertwines_complexification * (bracket_quadratic_form_le * definable_formula_exists_arrays) ^ m * definable_formula_exists_arrays, by ring⟩ (vec_mul_denominator_bound (x l) ψ (hxi l) h1 j)
    · exact rational_denominator_neg (vec_mul_denominator_bound (y l) ψ (hyi l) h1 j)
  · apply den_dvd_of_denominator_condition h_mem_1226
    rcases a with l | l <;> simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact denominator_condition_of_dvd_1 ⟨bracket_quadratic_form_le, rfl⟩ (hyi l i)
    · exact denominator_condition_of_dvd_1 (one_dvd _) (hxi l i)

end finite_scale_index.polynomial_differentiation_condition_1

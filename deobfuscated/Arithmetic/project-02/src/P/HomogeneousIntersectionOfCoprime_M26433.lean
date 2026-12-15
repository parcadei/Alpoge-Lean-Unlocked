import Mathlib

open MvPolynomial

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.MvPolynomialAsPolynomial

variable {L : Type} [Field L]

private noncomputable def top_differential_form (t : L) : MvPolynomial (Fin 3) L :=
  C (t ^ 2) * X 0 + C t * X 1 + X 2

private noncomputable def ternary_polynomial_endomorphism (t : L) : MvPolynomial (Fin 3) L →ₐ[L] MvPolynomial (Fin 3) L :=
  aeval fun i => if i = 2 then -(C (t ^ 2) * X 0 + C t * X 1) else X i

private lemma ternary_endomorphism_apply_var (t : L) (i : Fin 3) :
    ternary_polynomial_endomorphism t (X i) = if i = 2 then -(C (t ^ 2) * X 0 + C t * X 1) else X i := by
  simp [ternary_polynomial_endomorphism]

private lemma ternary_endomorphism_map_constant (t a : L) : ternary_polynomial_endomorphism t (C a) = C a := by
  simp [ternary_polynomial_endomorphism, algebraMap_eq]

private lemma ternary_endomorphism_kills_top_form (t : L) : ternary_polynomial_endomorphism t (top_differential_form t) = 0 := by
  simp only [top_differential_form, map_add, map_mul, ternary_endomorphism_map_constant, ternary_endomorphism_apply_var]
  simp

private lemma ternary_endomorphism_idempotent (t : L) (p : MvPolynomial (Fin 3) L) :
    ternary_polynomial_endomorphism t (ternary_polynomial_endomorphism t p) = ternary_polynomial_endomorphism t p := by
  have h : (ternary_polynomial_endomorphism t).comp (ternary_polynomial_endomorphism t) = ternary_polynomial_endomorphism t := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply]
    match i with
    | 0 => simp [ternary_endomorphism_apply_var]
    | 1 => simp [ternary_endomorphism_apply_var]
    | 2 => simp [ternary_endomorphism_apply_var]
  exact DFunLike.congr_fun h p

private lemma sub_endomorphism_mem_span_top_form (t : L) (p : MvPolynomial (Fin 3) L) :
    p - ternary_polynomial_endomorphism t p ∈ Ideal.span {top_differential_form t} := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : p + q - ternary_polynomial_endomorphism t (p + q) = (p - ternary_polynomial_endomorphism t p) + (q - ternary_polynomial_endomorphism t q) := by
      rw [map_add]; ring
    rw [e]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have hi : X i - ternary_polynomial_endomorphism t (X i) ∈ Ideal.span {top_differential_form t} := by
      match i with
      | 0 => simp [ternary_endomorphism_apply_var]
      | 1 => simp [ternary_endomorphism_apply_var]
      | 2 =>
        have e : X (2 : Fin 3) - ternary_polynomial_endomorphism t (X 2) = top_differential_form t := by
          rw [ternary_endomorphism_apply_var]; simp only [↓reduceIte, top_differential_form]; ring
        rw [e]
        exact Ideal.mem_span_singleton_self _
    have e : p * X i - ternary_polynomial_endomorphism t (p * X i) =
        (p - ternary_polynomial_endomorphism t p) * X i + ternary_polynomial_endomorphism t p * (X i - ternary_polynomial_endomorphism t (X i)) := by
      rw [map_mul]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hi)

private lemma homogeneous_ternary_endomorphism (t : L) {A : MvPolynomial (Fin 3) L} {m : ℕ}
    (hA : A.IsHomogeneous m) : (ternary_polynomial_endomorphism t A).IsHomogeneous m := by
  have := hA.aeval (fun i => if i = 2 then -(C (t ^ 2) * X 0 + C t * X 1) else X i) (n := 1)
    (fun i => by
      split_ifs
      · exact ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).neg
      · exact isHomogeneous_X _ _)
  simpa [ternary_polynomial_endomorphism] using this

theorem homogeneous_intersection_of_coprime
    (hz : ∀ {a b : ℕ} {G H : MvPolynomial (Fin 3) L}, 0 < a → 0 < b → G.IsHomogeneous a →
      H.IsHomogeneous b → ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0)
    (hcop : ∀ {a b c : ℕ} {A B E : MvPolynomial (Fin 3) L}, A.IsHomogeneous a → B.IsHomogeneous b →
      E.IsHomogeneous c → 0 < c → A ≠ 0 →
      (∀ x, eval x A = 0 → eval x B = 0 → eval x E = 0 → x = 0) → IsRelPrime A B)
    {m : ℕ} (hm : 0 < m) {A B : MvPolynomial (Fin 3) L} (hA : A.IsHomogeneous m)
    (hB : B.IsHomogeneous m) (t : L)
    (h : ∀ x, eval x (C (t ^ 2) * X 0 + C t * X 1 + X 2) = 0 → eval x A = 0 → eval x B = 0 → x = 0)
    {g : MvPolynomial (Fin 3) L} (hg : (C (t ^ 2) * X 0 + C t * X 1 + X 2) * g ∈ Ideal.span {A, B}) :
    g ∈ Ideal.span {A, B} := by
  have height_matrix_bound_of_local_estimates : (C (t ^ 2) * X 0 + C t * X 1 + X 2 : MvPolynomial (Fin 3) L) = top_differential_form t := rfl
  rw [height_matrix_bound_of_local_estimates] at h hg
  have level_ne_one : (top_differential_form t).IsHomogeneous 1 :=
    ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_X _ _)
  have hlo_200 : top_differential_form t ≠ 0 := by
    intro h0
    have := congrArg (eval ![0, 0, 1]) h0
    simp [top_differential_form] at this
  have h_mem_1416 : ∀ p, ∃ k, p = ternary_polynomial_endomorphism t p + top_differential_form t * k := by
    intro p
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (sub_endomorphism_mem_span_top_form t p)
    exact ⟨k, by rw [← hk]; ring⟩
  have heval : ∀ p x, eval x (top_differential_form t) = 0 → eval x p = eval x (ternary_polynomial_endomorphism t p) := by
    intro p x hx
    obtain ⟨k, hk⟩ := h_mem_1416 p
    conv_lhs => rw [hk]
    simp [hx]
  have h_ne_zero_1124 : ternary_polynomial_endomorphism t A ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hxl, hxB⟩ := hz one_pos hm level_ne_one hB
    exact hx (h x hxl (by rw [heval A x hxl, h0, map_zero]) hxB)
  have h_ne_zero_375 : ternary_polynomial_endomorphism t B ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hxl, hxA⟩ := hz one_pos hm level_ne_one hA
    exact hx (h x hxl hxA (by rw [heval B x hxl, h0, map_zero]))
  have hrel : IsRelPrime (ternary_polynomial_endomorphism t A) (ternary_polynomial_endomorphism t B) :=
    hcop (homogeneous_ternary_endomorphism t hA) (homogeneous_ternary_endomorphism t hB) level_ne_one one_pos h_ne_zero_1124
      (fun x hxA hxB hxl => h x hxl (by rw [heval A x hxl, hxA]) (by rw [heval B x hxl, hxB]))
  obtain ⟨evr_100, blm_100, hb⟩ := Ideal.mem_span_pair.mp hg
  have hσ : ternary_polynomial_endomorphism t evr_100 * ternary_polynomial_endomorphism t A + ternary_polynomial_endomorphism t blm_100 * ternary_polynomial_endomorphism t B = 0 := by
    have := congrArg (ternary_polynomial_endomorphism t) hb
    rwa [map_add, map_mul, map_mul, map_mul, ternary_endomorphism_kills_top_form, zero_mul] at this
  obtain ⟨c0, hc0⟩ := hrel.symm.dvd_of_dvd_mul_right
    (⟨-ternary_polynomial_endomorphism t blm_100, by linear_combination hσ⟩ : ternary_polynomial_endomorphism t B ∣ ternary_polynomial_endomorphism t evr_100 * ternary_polynomial_endomorphism t A)
  have hb1 : ternary_polynomial_endomorphism t evr_100 = ternary_polynomial_endomorphism t B * ternary_polynomial_endomorphism t c0 := by
    have := congrArg (ternary_polynomial_endomorphism t) hc0
    rwa [ternary_endomorphism_idempotent, map_mul, ternary_endomorphism_idempotent] at this
  have hb2 : ternary_polynomial_endomorphism t blm_100 = -(ternary_polynomial_endomorphism t c0 * ternary_polynomial_endomorphism t A) := by
    have e : ternary_polynomial_endomorphism t B * (ternary_polynomial_endomorphism t blm_100 + ternary_polynomial_endomorphism t c0 * ternary_polynomial_endomorphism t A) = 0 := by
      rw [hb1] at hσ; linear_combination hσ
    linear_combination (mul_eq_zero.mp e).resolve_left h_ne_zero_375
  have hc : ternary_polynomial_endomorphism t (ternary_polynomial_endomorphism t c0) = ternary_polynomial_endomorphism t c0 := ternary_endomorphism_idempotent t c0
  have hu : ternary_polynomial_endomorphism t (evr_100 - ternary_polynomial_endomorphism t c0 * B) = 0 := by
    rw [map_sub, map_mul, hc, hb1]; ring
  have wed_100 : ternary_polynomial_endomorphism t (blm_100 + ternary_polynomial_endomorphism t c0 * A) = 0 := by
    rw [map_add, map_mul, hc, hb2]; ring
  obtain ⟨u, hu'⟩ := h_mem_1416 (evr_100 - ternary_polynomial_endomorphism t c0 * B)
  obtain ⟨v, hv'⟩ := h_mem_1416 (blm_100 + ternary_polynomial_endomorphism t c0 * A)
  rw [hu, zero_add] at hu'
  rw [wed_100, zero_add] at hv'
  have hg' : top_differential_form t * g = top_differential_form t * (u * A + v * B) := by
    rw [← hb]
    linear_combination A * hu' + B * hv'
  rw [mul_left_cancel₀ hlo_200 hg']
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.MvPolynomialAsPolynomial

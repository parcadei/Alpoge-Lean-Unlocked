import Mathlib
import P.LieRepresentationOfAdjointGeneration_M68118
import P.WeierstrassRatioEqPower_M74862

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.ExponentialPolynomials

open residue_matrix_condition_6.WeierstrassPolynomials_1

def exists_complex_absolute_value {D : ℕ} (e : Fin 4 → Fin D) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)

theorem exponent_vector_apply {D : ℕ} (e : Fin 4 → Fin D) (i : Fin 4) : exists_complex_absolute_value e i = e i := by
  simp [exists_complex_absolute_value]

theorem exponent_vector_injective_2 {D : ℕ} {e e' : Fin 4 → Fin D} (h : exists_complex_absolute_value e = exists_complex_absolute_value e') : e = e' := by
  funext i
  apply Fin.ext
  rw [← exponent_vector_apply e i, ← exponent_vector_apply e' i, h]

def polynomial_of_finsupp {D B : ℕ} (c : (Fin 4 → Fin D) → Fin B) : MvPolynomial (Fin 4) ℤ :=
  ∑ e : Fin 4 → Fin D, MvPolynomial.monomial (exists_complex_absolute_value e) (((c e : ℕ) : ℤ))

theorem coeff_polynomial_of_finsupp_1 {D B : ℕ} (c : (Fin 4 → Fin D) → Fin B) (e : Fin 4 → Fin D) :
    (polynomial_of_finsupp c).coeff (exists_complex_absolute_value e) = ((c e : ℕ) : ℤ) := by
  rw [polynomial_of_finsupp, MvPolynomial.coeff_sum, Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    rw [MvPolynomial.coeff_monomial, if_neg (fun h => hb (exponent_vector_injective_2 h))]
  · intro h
    exact absurd (Finset.mem_univ e) h

theorem coeff_eq_zero_of_not_represented {D B : ℕ} (c : (Fin 4 → Fin D) → Fin B) (m : Fin 4 →₀ ℕ)
    (hm : ∀ e : Fin 4 → Fin D, exists_complex_absolute_value e ≠ m) : (polynomial_of_finsupp c).coeff m = 0 := by
  rw [polynomial_of_finsupp, MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun e _ => by rw [MvPolynomial.coeff_monomial, if_neg (hm e)]

theorem exists_exponent_of_sub_coeff_ne_zero {D B : ℕ} (c c' : (Fin 4 → Fin D) → Fin B) (m : Fin 4 →₀ ℕ)
    (h : (polynomial_of_finsupp c - polynomial_of_finsupp c').coeff m ≠ 0) : ∃ e : Fin 4 → Fin D, exists_complex_absolute_value e = m := by
  by_contra hn
  push_neg at hn
  apply h
  rw [MvPolynomial.coeff_sub, coeff_eq_zero_of_not_represented c m hn, coeff_eq_zero_of_not_represented c' m hn, sub_zero]

theorem degree_of_sub_lt {D B : ℕ} (hD : 0 < D) (c c' : (Fin 4 → Fin D) → Fin B) (i : Fin 4) :
    (polynomial_of_finsupp c - polynomial_of_finsupp c').degreeOf i < D := by
  rw [MvPolynomial.degreeOf_lt_iff hD]
  intro m hm
  obtain ⟨e, rfl⟩ := exists_exponent_of_sub_coeff_ne_zero c c' m (MvPolynomial.mem_support_iff.mp hm)
  rw [exponent_vector_apply]
  exact (e i).isLt

theorem degree_of_coefficient_box_lt {D B : ℕ} (hD : 0 < D) (c : (Fin 4 → Fin D) → Fin B) (i : Fin 4) :
    (polynomial_of_finsupp c).degreeOf i < D := by
  rw [MvPolynomial.degreeOf_lt_iff hD]
  intro m hm
  by_cases hx : ∃ e : Fin 4 → Fin D, exists_complex_absolute_value e = m
  · obtain ⟨e, rfl⟩ := hx
    rw [exponent_vector_apply]
    exact (e i).isLt
  · push_neg at hx
    exact absurd (coeff_eq_zero_of_not_represented c m hx) (MvPolynomial.mem_support_iff.mp hm)

theorem abs_coeff_le_pow_two {D T : ℕ} (c : (Fin 4 → Fin D) → Fin (2 ^ T + 1)) (m : Fin 4 →₀ ℕ) :
    |(polynomial_of_finsupp c).coeff m| ≤ 2 ^ T := by
  by_cases hx : ∃ e : Fin 4 → Fin D, exists_complex_absolute_value e = m
  · obtain ⟨e, rfl⟩ := hx
    rw [coeff_polynomial_of_finsupp_1]
    have h1 : ((c e : ℕ) : ℤ) ≤ 2 ^ T := by
      have := (c e).isLt
      exact_mod_cast (by omega : (c e : ℕ) ≤ 2 ^ T)
    rw [abs_of_nonneg (by positivity)]
    exact h1
  · push_neg at hx
    rw [coeff_eq_zero_of_not_represented c m hx]
    simp

theorem abs_sub_coeff_le_pow_two {D T : ℕ} (c c' : (Fin 4 → Fin D) → Fin (2 ^ T + 1))
    (m : Fin 4 →₀ ℕ) : |(polynomial_of_finsupp c - polynomial_of_finsupp c').coeff m| ≤ 2 ^ T := by
  by_cases hx : ∃ e : Fin 4 → Fin D, exists_complex_absolute_value e = m
  · obtain ⟨e, rfl⟩ := hx
    rw [MvPolynomial.coeff_sub, coeff_polynomial_of_finsupp_1, coeff_polynomial_of_finsupp_1]
    have h1 : (c e : ℕ) ≤ 2 ^ T := by have := (c e).isLt; omega
    have h2 : (c' e : ℕ) ≤ 2 ^ T := by have := (c' e).isLt; omega
    rw [abs_le]
    constructor
    · have : ((c' e : ℕ) : ℤ) ≤ 2 ^ T := by exact_mod_cast h2
      have : (0 : ℤ) ≤ ((c e : ℕ) : ℤ) := by positivity
      linarith
    · have : ((c e : ℕ) : ℤ) ≤ 2 ^ T := by exact_mod_cast h1
      have : (0 : ℤ) ≤ ((c' e : ℕ) : ℤ) := by positivity
      linarith
  · push_neg at hx
    rw [MvPolynomial.coeff_sub, coeff_eq_zero_of_not_represented c m hx, coeff_eq_zero_of_not_represented c' m hx]
    simp

theorem eval_four_eq_sum {l : ℂ} (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ)
    (S : Finset (Fin 4 →₀ ℕ)) (hS : F.support ⊆ S) :
    A.eval_four_variable_polynomial Λ ℓ F t s = ∑ m ∈ S, ((F.coeff m : ℤ) : ℂ) *
      ∏ i, A.complex_component Λ ℓ i (A.dou_100 Λ ℓ i t s) ^ (2 * (BoundedTranscendenceData ℓ - m i)) *
        A.induced_specialization Λ ℓ i (A.dou_100 Λ ℓ i t s) ^ (m i) := by
  rw [A.eval_four_variable_polynomial]
  apply Finset.sum_subset hS
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm]
  simp

theorem eval_four_variable_sub {l : ℂ} (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (F G : MvPolynomial (Fin 4) ℤ) (t s : ℂ) :
    A.eval_four_variable_polynomial Λ ℓ (F - G) t s = A.eval_four_variable_polynomial Λ ℓ F t s - A.eval_four_variable_polynomial Λ ℓ G t s := by
  classical
  have h1 : F.support ⊆ F.support ∪ G.support := Finset.subset_union_left
  have h2 : G.support ⊆ F.support ∪ G.support := Finset.subset_union_right
  have h3 : (F - G).support ⊆ F.support ∪ G.support := MvPolynomial.support_sub _ F G
  rw [eval_four_eq_sum Λ ℓ F t s _ h1, eval_four_eq_sum Λ ℓ G t s _ h2, eval_four_eq_sum Λ ℓ (F - G) t s _ h3,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_sub]
  push_cast
  ring

theorem dist_lt_of_same_bin (M δ x y : ℝ) (hδ : 0 < δ) (hx : |x| ≤ M) (hy : |y| ≤ M)
    (h : min ⌊(x + M) / δ⌋₊ ⌊2 * M / δ⌋₊ = min ⌊(y + M) / δ⌋₊ ⌊2 * M / δ⌋₊) : |x - y| < δ := by
  have hx0 : 0 ≤ (x + M) / δ := div_nonneg (by linarith [neg_abs_le x]) hδ.le
  have hy0 : 0 ≤ (y + M) / δ := div_nonneg (by linarith [neg_abs_le y]) hδ.le
  have hx1 : ⌊(x + M) / δ⌋₊ ≤ ⌊2 * M / δ⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [le_abs_self x]) hδ.le)
  have hy1 : ⌊(y + M) / δ⌋₊ ≤ ⌊2 * M / δ⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [le_abs_self y]) hδ.le)
  rw [min_eq_left hx1, min_eq_left hy1] at h
  have a1 := Nat.floor_le hx0
  have a2 := Nat.lt_floor_add_one ((x + M) / δ)
  have evr_100 := Nat.floor_le hy0
  have blm_100 := Nat.lt_floor_add_one ((y + M) / δ)
  rw [h] at a1 a2
  have e : x - y = ((x + M) / δ - (y + M) / δ) * δ := by field_simp; ring
  rw [e, abs_mul, abs_of_pos hδ]
  have : |(x + M) / δ - (y + M) / δ| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  nlinarith

theorem norm_scaled_root_of_unity_le_one_1 (ℓ T k : ℕ) :
    ‖(A.commute_or_bounded_common_multiple ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((T : ℕ) : ℂ))‖ ≤ 1 := by
  have e : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((T : ℕ) : ℂ) =
      ((2 * Real.pi * k / T : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    A.commute_or_bounded_common_multiple, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, A.lie_representation_of_adjoint_generation]
  have := sq_nonneg (ℓ : ℝ)
  linarith

theorem im_nat_cast_div_nat_cast (j n : ℕ) : ((j : ℂ) / (n : ℂ)).im = 0 := by
  rw [show (j : ℂ) / (n : ℂ) = ((j / n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]

theorem derivative_independence_of_differential_condition (h3f : A.periodic_strip_evaluation_bounds) : A.derivative_independence := by
  intro l Λ ℓ K1 _ _ ι l1 r H n1 hodd hlo hhi
  have hℓ := H.large_degree
  have h_le_7570 : 1 ≤ ℓ := by omega
  have hD : 0 < BoundedTranscendenceData ℓ := by unfold BoundedTranscendenceData; positivity
  set M := A.FreeGradedGenerators ℓ with hM
  set ε := A.exi_112 ℓ with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have h_le_2761 : 0 ≤ A.lie_representation_of_adjoint_generation ℓ * (LocalModelCompatibility ℓ : ℝ) := by unfold A.lie_representation_of_adjoint_generation; positivity
  have hM1 : 1 ≤ M := by rw [hM, A.FreeGradedGenerators]; exact Real.one_le_exp (by linarith)
  have congruent_one_pow : ε ≤ 1 := by rw [hε, A.exi_112, Real.exp_le_one_iff]; linarith
  set δ := 2 * ε / 3 with hδ
  have prime_bound_le : 0 < δ := by positivity
  set K := ⌊2 * M / δ⌋₊ with hK
  let sum_vanishes_iff_on_uniqueness_sets : Fin n1 → ℂ := fun j => ((j : ℕ) : ℂ) / (n1 : ℂ)
  let sp : Fin (2 * LocalModelCompatibility ℓ) → ℂ := fun k => (A.commute_or_bounded_common_multiple ℓ : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℕ) : ℂ) / ((2 * LocalModelCompatibility ℓ : ℕ) : ℂ))
  let cell : ℝ → Fin (K + 1) := fun x => ⟨min ⌊(x + M) / δ⌋₊ K, by omega⟩
  let val : ((Fin 4 → Fin (BoundedTranscendenceData ℓ)) → Fin (2 ^ LocalModelCompatibility ℓ + 1)) → (Fin n1 × Fin (2 * LocalModelCompatibility ℓ) × Fin 2 → Fin (K + 1)) :=
    fun c p => cell (if p.2.2 = 0 then (A.eval_four_variable_polynomial Λ ℓ (polynomial_of_finsupp c) (sum_vanishes_iff_on_uniqueness_sets p.1) (sp p.2.1)).re
      else (A.eval_four_variable_polynomial Λ ℓ (polynomial_of_finsupp c) (sum_vanishes_iff_on_uniqueness_sets p.1) (sp p.2.1)).im)
  have h_loc_18314 := weierstrass_derivative_bound ℓ n1 hℓ hhi
  have hcard : Fintype.card (Fin n1 × Fin (2 * LocalModelCompatibility ℓ) × Fin 2 → Fin (K + 1)) <
      Fintype.card ((Fin 4 → Fin (BoundedTranscendenceData ℓ)) → Fin (2 ^ LocalModelCompatibility ℓ + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hK1 : ((K + 1 : ℕ) : ℝ) ≤ 4 * M / ε := by
      push_cast
      have := Nat.floor_le (show 0 ≤ 2 * M / δ by positivity)
      have e : 2 * M / δ = 3 * M / ε := by rw [hδ]; field_simp
      rw [← hK, e] at this
      have h3 : 3 * M / ε + 1 ≤ 4 * M / ε := by
        rw [div_add_one hε0.ne', div_le_div_iff_of_pos_right hε0]
        linarith
      linarith
    have hlt : (((K + 1) ^ (n1 * (2 * LocalModelCompatibility ℓ * 2)) : ℕ) : ℝ) <
        (((2 ^ LocalModelCompatibility ℓ + 1) ^ (BoundedTranscendenceData ℓ ^ 4) : ℕ) : ℝ) := by
      push_cast
      calc ((K : ℝ) + 1) ^ (n1 * (2 * LocalModelCompatibility ℓ * 2)) ≤ (4 * M / ε) ^ (n1 * (2 * LocalModelCompatibility ℓ * 2)) := by
            apply pow_le_pow_left₀ (by positivity)
            exact_mod_cast hK1
        _ = (4 * M / ε) ^ (4 * LocalModelCompatibility ℓ * n1) := by ring_nf
        _ < (2 : ℝ) ^ (LocalModelCompatibility ℓ * BoundedTranscendenceData ℓ ^ 4) := h_loc_18314
        _ = ((2 : ℝ) ^ LocalModelCompatibility ℓ) ^ (BoundedTranscendenceData ℓ ^ 4) := pow_mul _ _ _
        _ ≤ ((2 : ℝ) ^ LocalModelCompatibility ℓ + 1) ^ (BoundedTranscendenceData ℓ ^ 4) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
    exact_mod_cast hlt
  obtain ⟨c, c', eva_108, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt val hcard
  have noe_100 : ∀ (c0 : (Fin 4 → Fin (BoundedTranscendenceData ℓ)) → Fin (2 ^ LocalModelCompatibility ℓ + 1)) (j : Fin n1) (k : Fin (2 * LocalModelCompatibility ℓ)),
      ‖A.eval_four_variable_polynomial Λ ℓ (polynomial_of_finsupp c0) (sum_vanishes_iff_on_uniqueness_sets j) (sp k)‖ ≤ M := by
    intro c0 j k
    refine (h3f l Λ ℓ K1 ι l1 r H (polynomial_of_finsupp c0) (degree_of_coefficient_box_lt hD c0) (abs_coeff_le_pow_two c0)).2.2.2
      (sum_vanishes_iff_on_uniqueness_sets j) (sp k) ?_ (norm_scaled_root_of_unity_le_one_1 ℓ (2 * LocalModelCompatibility ℓ) k)
    rw [im_nat_cast_div_nat_cast, abs_zero, A.weierstrass_coordinates]
    positivity
  refine ⟨polynomial_of_finsupp c - polynomial_of_finsupp c', ?_, degree_of_sub_lt hD c c', abs_sub_coeff_le_pow_two c c', ?_⟩
  · obtain ⟨e, he⟩ := Function.ne_iff.mp eva_108
    intro h0
    have := congrArg (fun F : MvPolynomial (Fin 4) ℤ => F.coeff (exists_complex_absolute_value e)) h0
    simp only [MvPolynomial.coeff_sub, coeff_polynomial_of_finsupp_1, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, sub_eq_zero] at this
    exact he (Fin.ext (by exact_mod_cast this))
  · intro j hj k hk
    have twisted_real_part_cosine_bound := congrFun heq (⟨j, hj⟩, ⟨k, hk⟩, 0)
    have has_fderiv_at_im_of_has_deriv_at := congrFun heq (⟨j, hj⟩, ⟨k, hk⟩, 1)
    simp only [val, cell, if_pos rfl, Fin.mk.injEq] at twisted_real_part_cosine_bound
    simp only [val, cell, show (1 : Fin 2) ≠ 0 by decide, if_false, Fin.mk.injEq] at has_fderiv_at_im_of_has_deriv_at
    set z := A.eval_four_variable_polynomial Λ ℓ (polynomial_of_finsupp c) (sum_vanishes_iff_on_uniqueness_sets ⟨j, hj⟩) (sp ⟨k, hk⟩)
    set w := A.eval_four_variable_polynomial Λ ℓ (polynomial_of_finsupp c') (sum_vanishes_iff_on_uniqueness_sets ⟨j, hj⟩) (sp ⟨k, hk⟩)
    have hz := noe_100 c ⟨j, hj⟩ ⟨k, hk⟩
    have hw := noe_100 c' ⟨j, hj⟩ ⟨k, hk⟩
    have h1 := dist_lt_of_same_bin M δ z.re w.re prime_bound_le ((Complex.abs_re_le_norm z).trans hz)
      ((Complex.abs_re_le_norm w).trans hw) twisted_real_part_cosine_bound
    have h2 := dist_lt_of_same_bin M δ z.im w.im prime_bound_le ((Complex.abs_im_le_norm z).trans hz)
      ((Complex.abs_im_le_norm w).trans hw) has_fderiv_at_im_of_has_deriv_at
    have e : A.eval_four_variable_polynomial Λ ℓ (polynomial_of_finsupp c - polynomial_of_finsupp c') ((j : ℂ) / (n1 : ℂ))
        ((A.commute_or_bounded_common_multiple ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
          ((2 * LocalModelCompatibility ℓ : ℕ) : ℂ))) = z - w := eval_four_variable_sub Λ ℓ _ _ _ _
    rw [e]
    have hsq : ‖z - w‖ ^ 2 < ε ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      have u1 : (z.re - w.re) * (z.re - w.re) < δ ^ 2 := by
        have := sq_lt_sq' (abs_lt.mp h1).1 (abs_lt.mp h1).2
        nlinarith
      have mem_subfield_of_algebraic_sequence : (z.im - w.im) * (z.im - w.im) < δ ^ 2 := by
        have := sq_lt_sq' (abs_lt.mp h2).1 (abs_lt.mp h2).2
        nlinarith
      have : 2 * δ ^ 2 ≤ ε ^ 2 := by rw [hδ]; nlinarith
      linarith
    exact (lt_of_pow_lt_pow_left₀ 2 hε0.le hsq).le

end residue_matrix_condition_6.WeierstrassPolynomials_1.ExponentialPolynomials

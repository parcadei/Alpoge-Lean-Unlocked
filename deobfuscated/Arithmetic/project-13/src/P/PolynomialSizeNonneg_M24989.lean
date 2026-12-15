import P.BinaryFormShearLaws_M99866

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField Module

namespace has_common_zero_2

variable {F : Type} [Field F]

private theorem finite_place_add_le (w : InfinitePlace F) (a b : F) : w (a + b) ≤ w a + w b := by
  simpa only [InfinitePlace.coe_apply] using w.1.add_le a b

private theorem finite_place_sub_le_max_2 (w : InfinitePlace F) (a b : F) : w (a - b) ≤ w a + w b := by
  have h := w.1.add_le a (-b)
  rw [AbsoluteValue.map_neg] at h
  simpa only [InfinitePlace.coe_apply, sub_eq_add_neg] using h

private theorem infinite_place_nat_cast_mul (w : InfinitePlace F) (k : ℕ) (a : F) : w (k * a) = k * w a := by
  rw [map_mul, InfinitePlace.map_natCast]

private theorem infinite_place_add_nat_mul_le (w : InfinitePlace F) (j : ℕ) (x y : F) : w (x + j * y) ≤
    w x + j * w y :=
  (finite_place_add_le w x _).trans_eq (by rw [infinite_place_nat_cast_mul])

def specialize_bivariate {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R :=
  ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 0)

theorem eval_dehomogenize_3 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (c : R) :
    (specialize_bivariate G).eval c = eval_bivariate G c 1 := by
  simp [specialize_bivariate, eval_bivariate, MvPolynomial.eval_eq', Polynomial.eval_finsetSum, Fin.prod_univ_two]

theorem degree_fin_two_1 (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem binary_exponents_sum {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    {m : Fin 2 →₀ ℕ} (hm : G.coeff m ≠ 0) : m 0 + m 1 = q := by
  rw [← degree_fin_two_1]
  by_contra h
  exact hm (hG.coeff_eq_zero h)

theorem nat_degree_specialize_bivariate_le {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : (specialize_bivariate G).natDegree ≤ q := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have h := binary_exponents_sum hG (MvPolynomial.mem_support_iff.mp hm)
  omega

theorem coeff_dehomogenize {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (k : ℕ) :
    (specialize_bivariate G).coeff k = ∑ m ∈ G.support, if k = m 0 then G.coeff m else 0 := by
  simp [specialize_bivariate]

theorem dehomogenize_ne_zero_of_homogeneous {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (h0 : G ≠ 0) : specialize_bivariate G ≠ 0 := by
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.ne_zero_iff.mp h0
  intro hP
  have hc := congrArg (fun P => Polynomial.coeff P (m₀ 0)) hP
  simp only [coeff_dehomogenize, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single m₀] at hc
  · simp only [↓reduceIte] at hc
    exact hm₀ hc
  · intro m hm eva_108
    rw [ite_eq_right_iff]
    intro heq
    have h1 := binary_exponents_sum hG (MvPolynomial.mem_support_iff.mp hm)
    have h2 := binary_exponents_sum hG hm₀
    refine absurd ?_ eva_108
    ext i
    fin_cases i
    · exact heq.symm
    · simp only [Fin.mk_one]
      omega
  · intro hm
    exact absurd (MvPolynomial.mem_support_iff.mpr hm₀) hm

open Classical in
theorem card_linear_relation_fiber [NumberField F] {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q) (h0 : G ≠ 0)
    (s : Finset ℕ) : (s.filter fun j : ℕ => eval_bivariate G (-(j : 𝓞 F)) 1 = 0).card ≤ q := by
  classical
  have hP := dehomogenize_ne_zero_of_homogeneous hG h0
  calc _ ≤ (specialize_bivariate G).roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : 𝓞 F)) ?_ ?_
        · intro j hj
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
          simp [Polynomial.mem_roots hP, eval_dehomogenize_3, hj.2]
        · intro a _ b _ hab
          simpa using hab
    _ ≤ (specialize_bivariate G).roots.card := Multiset.toFinset_card_le _
    _ ≤ (specialize_bivariate G).natDegree := Polynomial.card_roots' _
    _ ≤ q := nat_degree_specialize_bivariate_le hG

theorem card_infinite_places_le [NumberField F] : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, Fintype.card_eq_sum_ones]
  exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos

theorem not_both_linear_forms_small (w : InfinitePlace F) (x y : F) {n j j' : ℕ} (hj' : j' < n + 1) (hlt : j < j')
    (h : 2 * (n + 1) * w (x + j * y) < max (w x) (w y))
    (h' : 2 * (n + 1) * w (x + j' * y) < max (w x) (w y)) : False := by
  have hy : w y ≤ w (x + j' * y) + w (x + j * y) := by
    have e : (((j' - j : ℕ) : F)) * y = (x + j' * y) - (x + j * y) := by
      push_cast [Nat.cast_sub hlt.le]
      ring
    have h1 := finite_place_sub_le_max_2 w (x + j' * y) (x + j * y)
    rw [← e, infinite_place_nat_cast_mul] at h1
    have h2 : (1 : ℝ) ≤ ((j' - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j' - j)
    nlinarith [apply_nonneg w y]
  have hx : w x ≤ w (x + j * y) + j * w y := by
    have h1 := finite_place_sub_le_max_2 w (x + j * y) (j * y)
    rwa [add_sub_cancel_right, infinite_place_nat_cast_mul] at h1
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
  have hA := apply_nonneg w (x + j * y)
  have hB := apply_nonneg w (x + j' * y)
  have hM : max (w x) (w y) ≤ (n + 1) * (w (x + j * y) + w (x + j' * y)) := by
    refine max_le ?_ ?_
    · nlinarith [apply_nonneg w y]
    · nlinarith
  nlinarith

theorem card_small_translates_le_one_1 (w : InfinitePlace F) (x y : F) (n : ℕ) :
    ((Finset.range (n + 1)).filter fun j : ℕ =>
        2 * (n + 1) * w (x + j * y) < max (w x) (w y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb
  by_contra eva_108
  rcases lt_or_gt_of_ne eva_108 with hab | hab
  · exact not_both_linear_forms_small w x y hb.1 hab ha.2 hb.2
  · exact not_both_linear_forms_small w x y ha.1 hab hb.2 ha.2

theorem sub_log_le_log_of_le_mul {H M A c : ℝ} (first_period_eq : 0 ≤ M) (hA : M = 0 → A = 0) (h_loc_10337 : M ≤ c * A) (hc : 1 ≤ c)
    (hH : H ≤ Real.log M) : H - Real.log c ≤ Real.log A := by
  rcases eq_or_lt_of_le first_period_eq with h0 | hpos
  · rw [hA h0.symm, Real.log_zero]
    rw [← h0, Real.log_zero] at hH
    linarith [Real.log_nonneg hc]
  · have h_ne_zero_1198 : 0 < A := by
      by_contra hle
      nlinarith
    have := Real.log_le_log hpos h_loc_10337
    rw [Real.log_mul (by positivity) h_ne_zero_1198.ne'] at this
    linarith

end has_common_zero_2

open has_common_zero_2 in
theorem has_common_zero : has_common_zero_2 := by
  intro F _ _ q G hne_106 hG x y H hH
  classical
  let n := finrank ℚ F + q
  let small : InfinitePlace F → Finset ℕ := fun w =>
    (Finset.range (n + 1)).filter fun j : ℕ =>
        2 * (n + 1) * w ((x : F) + j * y) < max (w (x : F)) (w (y : F))
  let zeros : Finset ℕ := (Finset.range (n + 1)).filter fun j : ℕ => eval_bivariate G (-(j : 𝓞 F)) 1 = 0
  have hcard : (zeros ∪ Finset.univ.biUnion small).card < (Finset.range (n + 1)).card := by
    rw [Finset.card_range]
    have h1 : (Finset.univ.biUnion small).card ≤ finrank ℚ F :=
      (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun w _ => card_small_translates_le_one_1 w _ _ n).trans
        (by simpa using card_infinite_places_le (F := F)))
    have h2 : zeros.card ≤ q := card_linear_relation_fiber hG hne_106 _
    have := Finset.card_union_le zeros (Finset.univ.biUnion small)
    omega
  obtain ⟨j, hj, h_arg_5739⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or,
      not_exists] at h_arg_5739
  have hjn : j < n + 1 := Finset.mem_range.mp hj
  refine ⟨j, by omega, fun hz => h_arg_5739.1 (Finset.mem_filter.mpr ⟨hj, hz⟩), fun w => ?_⟩
  have hw : ¬ 2 * (n + 1) * w ((x : F) + j * y) < max (w (x : F)) (w (y : F)) :=
    fun hlt => h_arg_5739.2 w (Finset.mem_filter.mpr ⟨hj, hlt⟩)
  have hcast : ((n : ℕ) : ℝ) + 1 = (finrank ℚ F : ℝ) + q + 1 := by push_cast [n]; ring
  refine sub_log_le_log_of_le_mul (le_max_of_le_left (apply_nonneg w _)) (fun h0 => ?_) ?_ ?_ (hH w)
  · have hx : w (x : F) = 0 := le_antisymm (h0 ▸ le_max_left _ _) (apply_nonneg w _)
    have hy : w (y : F) = 0 := le_antisymm (h0 ▸ le_max_right _ _) (apply_nonneg w _)
    have := infinite_place_add_nat_mul_le w j x y
    rw [hx, hy, mul_zero, add_zero] at this
    exact le_antisymm this (apply_nonneg w _)
  · rw [← hcast]
    exact not_lt.mp hw
  · rw [← hcast]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

end w_arith.ridout_form_condition

end

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField w_arith.translated_modular_norm

variable {F : Type} [Field F] [NumberField F]

private theorem house_coe_zero : house (((0 : 𝓞 F)) : F) = 0 := by
  have h := house_intCast (K := F) 0
  simp only [Int.cast_zero, abs_zero] at h
  simpa using h

private def bivariate_polynomial_height_1 (P : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ P.support, house ((P.coeff m : 𝓞 F) : F)

private theorem polynomial_size_nonneg (P : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ bivariate_polynomial_height_1 P :=
  Finset.sum_nonneg fun _ _ => house_nonneg _

private theorem height_eq_sum_house (P : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : P.support ⊆ s) : bivariate_polynomial_height_1 P = ∑ m ∈ s, house ((P.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]
  exact house_coe_zero

private theorem house_coeff_le_height_1 (P : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((P.coeff m : 𝓞 F) : F) ≤ bivariate_polynomial_height_1 P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun m => house ((P.coeff m : 𝓞 F) : F))
      (fun _ _ => house_nonneg _) hm
  · rw [notMem_support_iff.mp hm, house_coe_zero]
    exact polynomial_size_nonneg P

private theorem bivariate_polynomial_height_add_le (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    bivariate_polynomial_height_1 (P + Q) ≤ bivariate_polynomial_height_1 P + bivariate_polynomial_height_1 Q := by
  classical
  rw [height_eq_sum_house (P + Q) (support_add (p := P) (q := Q)),
    height_eq_sum_house P Finset.subset_union_left,
        height_eq_sum_house Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from rfl]
  push_cast
  exact house_add_le _ _

private theorem bivariate_height_sum_le_1 {ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    bivariate_polynomial_height_1 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, bivariate_polynomial_height_1 (P i) :=
  Finset.le_sum_of_subadditive bivariate_polynomial_height_1 (by simp [bivariate_polynomial_height_1]) bivariate_polynomial_height_add_le s P

private theorem bivariate_height_monomial_le (d : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    bivariate_polynomial_height_1 (monomial d c) ≤ house ((c : 𝓞 F) : F) := by
  classical
  rw [height_eq_sum_house _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem polynomial_height_mul_le (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    bivariate_polynomial_height_1 (P * Q) ≤ bivariate_polynomial_height_1 P * bivariate_polynomial_height_1 Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have e : bivariate_polynomial_height_1 P * bivariate_polynomial_height_1 Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      house ((P.coeff a : 𝓞 F) : F) * house ((Q.coeff b : 𝓞 F) : F) := by
    unfold bivariate_polynomial_height_1
    exact Finset.sum_mul_sum _ _ _ _
  rw [h, e]
  refine (bivariate_height_sum_le_1 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (bivariate_height_sum_le_1 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (bivariate_height_monomial_le _ _).trans ?_
  push_cast
  exact house_mul_le _ _

private theorem polynomial_bound_one_le_one : bivariate_polynomial_height_1 (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (bivariate_height_monomial_le 0 1).trans ?_
  have h : (((1 : 𝓞 F) : F)) = ((1 : ℤ) : F) := by push_cast; rfl
  rw [h, house_intCast]
  simp

private theorem polynomial_norm_pow_le (P : MvPolynomial (Fin 2) (𝓞 F)) (n : ℕ) :
    bivariate_polynomial_height_1 (P ^ n) ≤ bivariate_polynomial_height_1 P ^ n := by
  induction n with
  | zero => simpa using polynomial_bound_one_le_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (polynomial_height_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (polynomial_size_nonneg P))

private theorem house_int_cast_eq_abs (n : ℤ) : house ((n : 𝓞 F) : F) = |(n : ℝ)| := by
  have h : ((n : 𝓞 F) : F) = ((n : ℤ) : F) := by simp
  rw [h, house_intCast]
  push_cast
  rfl

private theorem height_second_variable_le_one : bivariate_polynomial_height_1 (X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (bivariate_height_monomial_le _ 1).trans ?_
  have := house_int_cast_eq_abs (F := F) 1
  push_cast at this
  simp [this]

private theorem height_linear_form_le_succ (j : ℕ) :
    bivariate_polynomial_height_1 (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ j + 1 := by
  have h : (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) =
      monomial (Finsupp.single 0 1) ((1 : ℤ) : 𝓞 F) + monomial (Finsupp.single 1 1)
          ((-(j : ℤ) : ℤ) : 𝓞 F) := by
    rw [sub_eq_add_neg, C_mul_X_eq_monomial, ← map_neg]
    push_cast
    rfl
  rw [h]
  refine (bivariate_polynomial_height_add_le _ _).trans ?_
  refine (add_le_add (bivariate_height_monomial_le _ _) (bivariate_height_monomial_le _ _)).trans ?_
  rw [house_int_cast_eq_abs, house_int_cast_eq_abs]
  push_cast
  rw [abs_neg, Nat.abs_cast]
  simp [add_comm]

omit [NumberField F] in
private theorem bivariate_polynomial_expansion (j : 𝓞 F) (G : MvPolynomial (Fin 2) (𝓞 F)) :
    finite_polynomial_system_estimate j G = ∑ d ∈ G.support, C (G.coeff d) * ((X 0 - C j * X 1) ^ d 0 * X 1 ^ d 1) := by
  rw [finite_polynomial_system_estimate, aeval_def, eval₂_eq']
  simp [Fin.prod_univ_two, algebraMap_eq]

omit [NumberField F] in
private theorem support_exponents_add_eq_degree {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ G.support) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG (mem_support_iff.mp hd)

omit [NumberField F] in
private theorem card_support_le_of_homogeneous {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} (hG : G.IsHomogeneous q) :
    G.support.card ≤ q + 1 := by
  calc G.support.card ≤ (Finset.range (q + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun d => d 0) (fun d hd => ?_)
            (fun d hd e he hde => ?_)
        · have := support_exponents_add_eq_degree hG hd
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · have h1 := support_exponents_add_eq_degree hG hd
          have h2 := support_exponents_add_eq_degree hG he
          simp only at hde
          ext i
          fin_cases i
          · exact hde
          · simp only [Fin.mk_one, Fin.isValue]
            omega
    _ = q + 1 := Finset.card_range _

private theorem house_le_exp_of_height_bound (c : 𝓞 F) {B : ℝ} (h : lie_hom_of_commutator c ≤ B) : house ((c : 𝓞 F) : F) ≤
    Real.exp B := by
  have e : max 1 (house ((c : 𝓞 F) : F)) = Real.exp (lie_hom_of_commutator c) := by
    unfold lie_hom_of_commutator
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc house ((c : 𝓞 F) : F) ≤ max 1 (house ((c : 𝓞 F) : F)) := le_max_right _ _
    _ = Real.exp (lie_hom_of_commutator c) := e
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

private theorem house_eval_le_of_coeff_bound {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (j : ℕ)
    (hG : G.IsHomogeneous q) (hc : ∀ i, lie_hom_of_commutator (G.coeff i) ≤ B) :
    bivariate_polynomial_height_1 (finite_polynomial_system_estimate (j : 𝓞 F) G) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) := by
  rw [bivariate_polynomial_expansion]
  refine (bivariate_height_sum_le_1 _ _).trans ?_
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h_loc_5629 : ∀ d ∈ G.support, bivariate_polynomial_height_1
      (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1)) ≤
      Real.exp B * ((j : ℝ) + 1) ^ q := by
    intro d hd
    have hq : d 0 ≤ q := by have := support_exponents_add_eq_degree hG hd; omega
    calc _ ≤ bivariate_polynomial_height_1 (C (G.coeff d)) * bivariate_polynomial_height_1 ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1) :=
          polynomial_height_mul_le _ _
      _ ≤ Real.exp B * (((j : ℝ) + 1) ^ d 0 * 1) := by
          apply mul_le_mul ?_ ?_ (polynomial_size_nonneg _) (Real.exp_pos _).le
          · rw [C_apply]
            exact (bivariate_height_monomial_le 0 _).trans (house_le_exp_of_height_bound _ (hc d))
          · refine (polynomial_height_mul_le _ _).trans
                (mul_le_mul ?_ ?_ (polynomial_size_nonneg _) (by positivity))
            · exact (polynomial_norm_pow_le _ _).trans
                  (pow_le_pow_left₀ (polynomial_size_nonneg _) (height_linear_form_le_succ j) _)
            · exact (polynomial_norm_pow_le _ _).trans (pow_le_one₀ (polynomial_size_nonneg _) height_second_variable_le_one)
      _ ≤ Real.exp B * ((j : ℝ) + 1) ^ q := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj hq) (Real.exp_pos _).le
  calc ∑ d ∈ G.support, bivariate_polynomial_height_1 (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1))
        ≤ ∑ _d ∈ G.support, Real.exp B * ((j : ℝ) + 1) ^ q := Finset.sum_le_sum h_loc_5629
    _ = G.support.card * (Real.exp B * ((j : ℝ) + 1) ^ q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_support_le_of_homogeneous hG) (by positivity)

theorem indexed_witt_vector_1 : specialized_integral_coeff_bound := by
  intro F _ _ q G B j hG hB hc i
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hq : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have pol_110 : (1 : ℝ) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    one_le_mul_of_one_le_of_one_le hq (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB)
        (one_le_pow₀ hj))
  have h_loc_2879 : house ((((finite_polynomial_system_estimate (j : 𝓞 F) G).coeff i : 𝓞 F)) : F) ≤
      (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    (house_coeff_le_height_1 _ _).trans (house_eval_le_of_coeff_bound j hG hc)
  have exh_100 : lie_hom_of_commutator ((finite_polynomial_system_estimate (j : 𝓞 F) G).coeff i) ≤
      Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) := by
    unfold lie_hom_of_commutator
    exact Real.log_le_log (by positivity) (max_le pol_110 h_loc_2879)
  have e : Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) =
      Real.log ((q : ℝ) + 1) + (B + q * Real.log ((j : ℝ) + 1)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_exp,
      Real.log_pow]
  have h2 : Real.log ((j : ℝ) + 1) ≤ Real.log (2 * ((j : ℝ) + 1)) :=
      Real.log_le_log (by positivity) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  linarith

end w_arith.ridout_form_condition

end

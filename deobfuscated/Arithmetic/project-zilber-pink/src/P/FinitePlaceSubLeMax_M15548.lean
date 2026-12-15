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

private theorem infinite_place_add_nat_mul_le (w : InfinitePlace F) (j : ℕ) (x y : F) : w (x + j * y) ≤ w x + j * w y :=
  (finite_place_add_le w x _).trans_eq (by rw [infinite_place_nat_cast_mul])

def specialize_bivariate {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R :=
  ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 0)

theorem eval_dehomogenize_3 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (c : R) :
    (specialize_bivariate G).eval c = eval_bivariate G c 1 := by
  simp [specialize_bivariate, eval_bivariate, MvPolynomial.eval_eq', Polynomial.eval_finsetSum, Fin.prod_univ_two]

theorem degree_fin_two_1 (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem binary_exponents_sum {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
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
theorem card_linear_relation_fiber [NumberField F] {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} (hG : G.IsHomogeneous q) (h0 : G ≠ 0)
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
    ((Finset.range (n + 1)).filter fun j : ℕ => 2 * (n + 1) * w (x + j * y) < max (w x) (w y)).card ≤ 1 := by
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
    (Finset.range (n + 1)).filter fun j : ℕ => 2 * (n + 1) * w ((x : F) + j * y) < max (w (x : F)) (w (y : F))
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
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or, not_exists] at h_arg_5739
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

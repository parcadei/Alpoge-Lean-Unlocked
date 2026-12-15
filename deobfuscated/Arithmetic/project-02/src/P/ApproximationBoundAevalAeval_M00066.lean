module
public import P.FgAdjoinAndIsTranscendenceBasis_M20980

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 NumberField Polynomial
open scoped Polynomial.Bivariate

namespace algebraic_approximation_bound

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} {u v w : K}
include hG

private theorem approximation_bound_sum_mul_pow {d : ℕ} {a : ℕ → K} (hd : d ≤ G^[i] b)
    (ha : ∀ j, algebraic_approximation_bound F J x y (G^[i] b) (a j)) (wed_100 : algebraic_approximation_bound F J x y (G^[i] b) v) :
    algebraic_approximation_bound F J x y (G^[i + 3] b) (∑ j ∈ Finset.range (d + 1), a j * v ^ j) := by
  have hcard : (Finset.range (d + 1)).card ≤ G^[i + 2] b := by
    rw [Finset.card_range]
    have h₁ := hG.add_le_iterate_succ_of_le_iterate_2 1 (G^[i] b)
    rw [← Function.iterate_add_apply] at h₁
    exact hG.up (i := 1 + i) (by omega) (by omega)
  refine algebraic_approximation_bound.pol_100 hG (i := i + 2) hcard fun j hj => ?_
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact algebraic_approximation_bound.mul hG (i := i + 1) (algebraic_approximation_bound.up hG (ha j) (Nat.le_succ i))
    (algebraic_approximation_bound.pow hG wed_100 (hj'.trans hd))

theorem aeval {p : F[X]} (h : algebraic_approximation_bound F J x y (G^[i] b) w) (hp : (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b) :
    algebraic_approximation_bound F J x y (G^[i + 5] b) (Polynomial.aeval w p) := by
  rw [aeval_def, eval₂_eq_sum_range]
  refine algebraic_approximation_bound.up hG (approximation_bound_sum_mul_pow hG (i := i + 1) ?_ ?_ ?_) (by omega)
  · exact hG.up ((field_weight_filtration F J).minpoly_nat_degree_le_of_size hG hp) (Nat.le_succ i)
  · exact fun j => const ((field_weight_filtration F J).exp_bound_of_scale_separation hG hp j)
  · exact algebraic_approximation_bound.up hG h (Nat.le_succ i)

theorem approximation_bound_aeval_aeval {P : F[X][Y]} (hu : algebraic_approximation_bound F J x y (G^[i] b) u)
    (wed_100 : algebraic_approximation_bound F J x y (G^[i] b) v) (hP : (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size P ≤ G^[i] b) :
    algebraic_approximation_bound F J x y (G^[i + 10] b) (Polynomial.aevalAeval u v P) := by
  have e : Polynomial.aevalAeval u v P =
      ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.aeval u (P.coeff j) * v ^ j := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  rw [e]
  refine algebraic_approximation_bound.up hG (approximation_bound_sum_mul_pow hG (i := i + 6) ?_ ?_ ?_) (by omega)
  · exact hG.up ((field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.minpoly_nat_degree_le_of_size hG hP) (by omega)
  · exact fun j => algebraic_approximation_bound.aeval hG (i := i + 1) (algebraic_approximation_bound.up hG hu (Nat.le_succ i))
      ((field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hG hP j)
  · exact algebraic_approximation_bound.up hG wed_100 (by omega)

theorem trans (h : algebraic_approximation_bound F J u v (G^[i] b) w) (hu : algebraic_approximation_bound F J x y (G^[i] b) u)
    (wed_100 : algebraic_approximation_bound F J x y (G^[i] b) v) : algebraic_approximation_bound F J x y (G^[i + 11] b) w := by
  obtain ⟨P, Q, hP, hQ, h_ne_zero_368, e⟩ := h
  have hw : w = Polynomial.aevalAeval u v P / Polynomial.aevalAeval u v Q := by
    rw [← e, mul_div_cancel_right₀ _ h_ne_zero_368]
  rw [hw]
  exact algebraic_approximation_bound.hol_100 hG (i := i + 10) (algebraic_approximation_bound.approximation_bound_aeval_aeval hG hu wed_100 hP)
    (algebraic_approximation_bound.approximation_bound_aeval_aeval hG hu wed_100 hQ)

theorem exists_common_denominator_of_log_height {α : Type*} [Finite α] {f : α → K} (hα : Nat.card α ≤ G^[i] b)
    (hf : ∀ a, algebraic_approximation_bound F J x y (G^[i] b) (f a)) :
    ∃ (P : α → F[X][Y]) (Q : F[X][Y]), (∀ a, (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size (P a) ≤ G^[i + 2] b) ∧
      (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size Q ≤ G^[i + 2] b ∧ Polynomial.aevalAeval x y Q ≠ 0 ∧
      ∀ a, f a * Polynomial.aevalAeval x y Q = Polynomial.aevalAeval x y (P a) := by
  classical
  have := Fintype.ofFinite α
  unfold algebraic_approximation_bound at hf
  choose P Q hP hQ h_ne_zero_368 e using hf
  have hcard : (Finset.univ : Finset α).card ≤ G^[i] b := by
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]
  have h_loc_11165 : ∀ a, (Finset.univ.erase a).card ≤ G^[i] b := fun a => Finset.card_erase_le.trans hcard
  refine ⟨fun a => P a * ∏ c ∈ Finset.univ.erase a, Q c, ∏ c, Q c, fun a => ?_, ?_, ?_, fun a => ?_⟩
  · exact (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up (hP a) (Nat.le_succ i))
      ((field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.nonarchimedean_prod_bound hG (h_loc_11165 a) fun c _ => hQ c)
  · exact hG.up ((field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.nonarchimedean_prod_bound hG hcard fun c _ => hQ c) (Nat.le_succ _)
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun c _ => h_ne_zero_368 c
  · rw [map_mul, map_prod, map_prod,
      ← Finset.mul_prod_erase Finset.univ (fun c => Polynomial.aevalAeval x y (Q c)) (Finset.mem_univ a),
      ← mul_assoc, e a]

end algebraic_approximation_bound

end w_arith.scalar_extension_condition_1

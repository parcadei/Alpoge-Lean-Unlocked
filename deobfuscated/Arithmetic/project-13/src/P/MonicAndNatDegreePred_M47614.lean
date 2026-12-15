import P.ExistsCommonNumberField_M31033

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests
open Polynomial w_arith.One

namespace polynomial_absolute_value_bound_3

section Ring
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem monic_and_nat_degree_pred [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (indexed_polynomial_transform_1 n g).Monic ∧ (indexed_polynomial_transform_1 n g).natDegree = n := by
  have hc : ∀ m, (indexed_polynomial_transform_1 n g).coeff m =
      ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * ((m : R) + 1)) := by
    intro m
    rw [indexed_polynomial_transform_1, coeff_smul, coeff_derivative]
  have hlead : g.coeff (n + 1) = 1 := hd ▸ hg.coeff_natDegree
  have hn : (indexed_polynomial_transform_1 n g).coeff n = 1 := by
    rw [hc, hlead, one_mul, Algebra.smul_def]
    have h : ((n : R) + 1) = algebraMap ℚ R (n + 1) := by simp
    rw [h, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hle : (indexed_polynomial_transform_1 n g).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [hc, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, smul_zero]
  have exists_weighted_homogeneous_monic_relation : (indexed_polynomial_transform_1 n g).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hn]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, exists_weighted_homogeneous_monic_relation, hn], exists_weighted_homogeneous_monic_relation⟩

theorem transform_monic_and_degree [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (polynomial_transform n k g).Monic ∧ (polynomial_transform n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [polynomial_transform, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem coeff_mem_recursive_coefficients_1 {m k : ℕ} (g : R[X]) (hk : k < m) : g.coeff k ∈ recursive_coefficients m g := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [recursive_coefficients, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, hk, rfl⟩)

theorem transform_coeff_mem_recursive_coefficients_1 {n : ℕ} {g : R[X]} {s : R}
    (hs : s ∈ recursive_coefficients n (indexed_polynomial_transform_1 n g)) :
    s ∈ recursive_coefficients (n + 1) g := by
  simp only [recursive_coefficients, List.mem_append]
  exact Or.inl (Or.inr hs)

theorem indexed_coeff_mem_recursive_coefficients_1 {n k : ℕ} {g : R[X]} {s : R} (hk : k ≤ n)
    (hs : s ∈ recursive_coefficients n (polynomial_transform n k g)) : s ∈ recursive_coefficients (n + 1) g := by
  simp only [recursive_coefficients, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩

end Ring

variable {L : Type} [Field L]

theorem coeff_eq_zero_of_constant_coeff_zero [CharZero L] {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hd : P.natDegree = m)
    (h : ∀ s ∈ recursive_coefficients m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ) :
    PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0 := by
  intro h0
  rcases lt_trichotomy k m with hk | rfl | hk
  · exact h _ (coeff_mem_recursive_coefficients_1 P hk) h0
  · rw [← hd, hP.coeff_natDegree] at h0
    simp at h0
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem coeff_one_eq_mul_witt_coordinate {s : PowerSeries L} (h : PowerSeries.coeff 0 s = 0 → s = 0) :
    PowerSeries.coeff 1 s = PowerSeries.coeff 0 s * witt_coordinate s := by
  by_cases h0 : PowerSeries.coeff 0 s = 0
  · simp [h h0]
  · rw [witt_coordinate]
    field_simp

theorem eval_constant_coeff_eq_coeff_zero (p : (PowerSeries L)[X]) (s : PowerSeries L) :
    (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 s) =
        PowerSeries.coeff 0 (p.eval s) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      eval_map,
    eval₂_at_apply]

theorem derivative_eval_one_eq_sum (G : L[X]) (N : ℕ) (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  rw [derivative_eval, sum_over_range' G (fun m => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

theorem nonarchimedean_finset_sum_le_of_forall_le (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) (s : Finset ℕ)
    (f : ℕ → L) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, w (f i) ≤ B) : w (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hna _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem factorial_valuation_eq_one_of_le (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) {m d : ℕ}
    (h_le_3771 : m ≤ d)
    (hd : w (d.factorial : L) = 1) : w (m.factorial : L) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h_le_3771
  have h1 : ∀ k : ℕ, w (k : L) ≤ 1 := fun k =>
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (d.factorial : L) = w (m.factorial : L) * w (c : L) := by
    rw [hc, Nat.cast_mul, map_mul]
  refine le_antisymm (h1 _) ?_
  nlinarith [h1 c, w.nonneg (m.factorial : L), w.nonneg (c : L)]

end polynomial_absolute_value_bound_3

theorem polynomial_absolute_value_estimate_1 : polynomial_absolute_value_bound_3 := by
  intro hCB h_loc_10601 h_loc_17646 h_loc_10562 h_le_822 L _ _ _ w d n hnd hna transformed_vector_eigenvalue hB g hg exists_weighted_homogeneous_monic_relation hS x hx hx0
  have h_le_3771 := polynomial_absolute_value_bound_3.monic_and_nat_degree_pred hg exists_weighted_homogeneous_monic_relation
  have h_loc_16800 : local_power_series_bound w n (indexed_polynomial_transform_1 n g) :=
    fun s hs => hS s (polynomial_absolute_value_bound_3.transform_coeff_mem_recursive_coefficients_1 hs)
  have hunit : ∀ s ∈ recursive_coefficients (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hS s hs).1
  have hlead : g.coeff (n + 1) = 1 := exists_weighted_homogeneous_monic_relation ▸ hg.coeff_natDegree
  have h_ne_zero_63 : PowerSeries.coeff 0 x ≠ 0 :=
    h_loc_10601 L g x hg (polynomial_absolute_value_bound_3.coeff_eq_zero_of_constant_coeff_zero hg exists_weighted_homogeneous_monic_relation hunit) hx hx0
  obtain ⟨a, ha, hy, hwy, h_loc_19040, hc, h_le_1258⟩ := h_le_822 L w n g x hg exists_weighted_homogeneous_monic_relation hunit hx
  have h_ne_28 : w (witt_coordinate a) ≤ 1 := by
    by_cases ha0 : a = 0
    · simp [ha0, witt_coordinate]
    · exact hB _ h_le_3771.1 h_le_3771.2 h_loc_16800 a (ha.resolve_left ha0) ha0
  have harnack_imaginary_part : PowerSeries.coeff 1 a = PowerSeries.coeff 0 a * witt_coordinate a := by
    refine polynomial_absolute_value_bound_3.coeff_one_eq_mul_witt_coordinate fun h0 => ?_
    by_contra ha0
    exact h_loc_10601 L _ a h_le_3771.1 (polynomial_absolute_value_bound_3.coeff_eq_zero_of_constant_coeff_zero h_le_3771.1 h_le_3771.2 fun s hs => (h_loc_16800 s hs).1)
      (ha.resolve_left ha0) ha0 h0
  obtain ⟨y, rfl⟩ : ∃ y, x = a + y := ⟨x - a, by ring⟩
  simp only [add_sub_cancel_left] at hy hwy h_loc_19040
  rcases hy with hy0 | hy0
  · rw [hy0, add_zero]
    exact h_ne_28
  have hjc : ∀ k ∈ Finset.range (n + 1 + 1), w (witt_coordinate ((hasseDeriv k g).eval a)) ≤ 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases analytic_bound_of_normalizer_reduction : k = n + 1
    · subst analytic_bound_of_normalizer_reduction
      have h1 : hasseDeriv (n + 1) g = 1 := by
        ext m
        rw [hasseDeriv_coeff, coeff_one]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [hlead]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [hm.ne']
      rw [h1, eval_one]
      simp [witt_coordinate]
    have hk' : k ≤ n := by omega
    by_cases h_loc_24255 : (hasseDeriv k g).eval a = 0
    · rw [h_loc_24255]
      simp [witt_coordinate]
    by_cases ha0 : a = 0
    · have h0 : (hasseDeriv k g).eval a = g.coeff k := by
        rw [ha0, ← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
        simp
      rw [h0]
      exact (hS _ (polynomial_absolute_value_bound_3.coeff_mem_recursive_coefficients_1 g (by omega))).2
    · have commute_adjoin_of_commute_pow := polynomial_absolute_value_bound_3.transform_monic_and_degree n k g
      exact hB _ commute_adjoin_of_commute_pow.1 commute_adjoin_of_commute_pow.2 (fun s hs => hS s (polynomial_absolute_value_bound_3.indexed_coeff_mem_recursive_coefficients_1 hk' hs)) _
        (h_le_1258 ha0 k hk') h_loc_24255
  have hsub : PowerSeries.coeff 0 (a + y) - PowerSeries.coeff 0 a = PowerSeries.coeff 0 y := by
    rw [map_add]
    ring
  have exi_115 : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 (a + y)) = 0 := by
    rw [polynomial_absolute_value_bound_3.eval_constant_coeff_eq_coeff_zero, hx, map_zero]
  have eva_108 : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 (a + y) := by
    intro h
    apply hy0
    rw [map_add] at h
    linear_combination -h
  obtain ⟨continuous_matrix_eq, h_loc_19712, h_le_2682, h_le_8549, hco_100⟩ := h_loc_10562 L w (g.map PowerSeries.constantCoeff) _ _ exi_115 eva_108
    fun b hb => by rw [hsub]; exact h_loc_19040 b hb
  rw [hsub] at continuous_matrix_eq h_loc_19712 h_le_8549 hco_100
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 y) * X)
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k =
      G.coeff k := by
    intro k
    rw [hco_100, hasseDeriv_map, polynomial_absolute_value_bound_3.eval_constant_coeff_eq_coeff_zero]
  have h_le_8386 : G.natDegree ≤ n + 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [← hz, hasseDeriv_eq_zero_of_lt_natDegree g m (by omega), eval_zero, map_zero, zero_mul]
  have hD0 : (derivative G).eval 1 ≠ 0 := by
    rw [h_loc_19712]
    exact mul_ne_zero hy0 h_le_2682
  have hfac : w ((n + 1).factorial : L) = 1 := polynomial_absolute_value_bound_3.factorial_valuation_eq_one_of_le w hna hnd transformed_vector_eigenvalue
  have h_loc_5154 : ∀ k, w (G.coeff k) ≤ w ((derivative G).eval 1) := by
    intro k
    have := (hCB L w G (n + 1) k h_le_8386 continuous_matrix_eq h_le_8549).2 hna
    rwa [hfac, inv_one, one_mul] at this
  obtain ⟨-, hT⟩ := h_loc_17646 L g a y hx hy0 hc
  rw [exists_weighted_homogeneous_monic_relation] at hT
  simp only [hz] at hT
  rw [← polynomial_absolute_value_bound_3.derivative_eval_one_eq_sum G (n + 1) h_le_8386] at hT
  have h_loc_10244 : w (witt_coordinate y) ≤ 1 := by
    have hpos : 0 < w ((derivative G).eval 1) := w.pos hD0
    have hsum : w ((derivative G).eval 1 * witt_coordinate y) ≤ w ((derivative G).eval 1) * 1 := by
      rw [eq_neg_of_add_eq_zero_left hT, w.map_neg, mul_one]
      refine polynomial_absolute_value_bound_3.nonarchimedean_finset_sum_le_of_forall_le w hna _ _ hpos.le fun k hk => ?_
      rw [map_mul]
      calc w (G.coeff k) * w (witt_coordinate ((hasseDeriv k g).eval a))
          ≤ w ((derivative G).eval 1) * 1 := mul_le_mul (h_loc_5154 k) (hjc k hk) (w.nonneg _) hpos.le
        _ = w ((derivative G).eval 1) := mul_one _
    rw [map_mul] at hsum
    exact le_of_mul_le_mul_left hsum hpos
  have hy1 : PowerSeries.coeff 1 y = PowerSeries.coeff 0 y * witt_coordinate y :=
      polynomial_absolute_value_bound_3.coeff_one_eq_mul_witt_coordinate fun h => absurd h hy0
  have h_le_2154 : witt_coordinate (a + y) =
      (PowerSeries.coeff 0 a * witt_coordinate a + PowerSeries.coeff 0 y * witt_coordinate y) / PowerSeries.coeff 0
          (a + y) := by
    rw [witt_coordinate, map_add, harnack_imaginary_part, hy1]
  have hxpos : 0 < w (PowerSeries.coeff 0 (a + y)) := w.pos h_ne_zero_63
  have hwa : w (PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 (a + y)) := by
    have h := hna (PowerSeries.coeff 0 (a + y)) (-PowerSeries.coeff 0 y)
    have e : PowerSeries.coeff 0 (a + y) + -PowerSeries.coeff 0 y = PowerSeries.coeff 0 a := by
      rw [map_add]
      ring
    rw [e, w.map_neg] at h
    exact h.trans (max_le le_rfl hwy)
  rw [h_le_2154, map_div₀, div_le_one hxpos]
  refine (hna _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_mul hwa h_ne_28 (w.nonneg _) hxpos.le).trans (mul_one _).le
  · exact (mul_le_mul hwy h_loc_10244 (w.nonneg _) hxpos.le).trans (mul_one _).le

end w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests

end

end

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests
open Polynomial w_arith.One

private lemma eval_add_eq_sum_hasse_derivatives {R : Type} [CommRing R] (g : R[X]) (a y : R) :
    g.eval (a + y) = ∑ k ∈ Finset.range (g.natDegree + 1), (hasseDeriv k g).eval a * y ^ k := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range, natDegree_taylor]
  simp only [taylor_coeff]

private lemma coeff_one_mul_pow {L : Type} [Field L] (c y : PowerSeries L) (k : ℕ)
    (hy : PowerSeries.coeff 0 y ≠ 0) (hc : PowerSeries.coeff 0 c = 0 → c = 0) :
    PowerSeries.coeff 1 (c * y ^ k) =
      (k : L) * (PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k) * witt_coordinate y +
        PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k * witt_coordinate c := by
  by_cases h0 : PowerSeries.coeff 0 c = 0
  · simp [hc h0]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hy h0
    simp only [witt_coordinate, PowerSeries.coeff_one_mul, PowerSeries.coeff_one_pow, map_pow,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rcases k with _ | k
    · field_simp
      simp
    · field_simp
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

theorem truncated_weight_sum : polynomial_norm_condition_2 := by
  intro L _ g a y hg hy hc
  have hsum := eval_add_eq_sum_hasse_derivatives g a y
  rw [hg] at hsum
  constructor
  · have h := congrArg (PowerSeries.coeff 0) hsum
    simpa [map_sum, PowerSeries.coeff_zero_eq_constantCoeff_apply] using h.symm
  · have h := congrArg (PowerSeries.coeff 1) hsum
    rw [map_zero, map_sum] at h
    simp_rw [coeff_one_mul_pow _ _ _ hy (hc _)] at h
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact h.symm

end w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests

end

end

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests

open Finset

private theorem valuation_sum_bound {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hna : IsNonarchimedean w)
    (s : Finset ℕ) (t : ℕ → L) {M : ℝ} (hM : 0 < M) (h : ∀ k ∈ s, w (t k) < M) :
    w (∑ k ∈ s, t k) < M := by
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hna _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem exists_equal_valuation_of_sum_zero {L : Type} [Field L] {w : AbsoluteValue L ℝ}
    (hna : IsNonarchimedean w) (N : ℕ)
    (t : ℕ → L) (hN : t N ≠ 0) (hsum : ∑ k ∈ range (N + 1), t k = 0) :
    ∃ a b : ℕ, a < b ∧ b ≤ N ∧ t a ≠ 0 ∧ t b ≠ 0 ∧ w (t a) = w (t b) := by
  obtain ⟨m, hm, hmax⟩ := (range (N + 1)).exists_max_image (fun k => w (t k)) ⟨N, by simp⟩
  have h_loc_4948 : w (t N) ≤ w (t m) := hmax N (by simp)
  have h_lt_1269 : 0 < w (t m) := lt_of_lt_of_le (w.pos hN) h_loc_4948
  have hm0 : t m ≠ 0 := fun h => by simp [h] at h_lt_1269
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have key : ∃ k ∈ (range (N + 1)).erase m, w (t k) = w (t m) := by
    by_contra H
    push Not at H
    have hlt : w (∑ k ∈ (range (N + 1)).erase m, t k) < w (t m) :=
      valuation_sum_bound hna _ t h_lt_1269 fun k hk => lt_of_le_of_ne (hmax k (mem_of_mem_erase hk)) (H k hk)
    have h_mem_588 : ∑ k ∈ (range (N + 1)).erase m, t k = -t m := by
      rw [← Finset.add_sum_erase _ _ hm] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    rw [h_mem_588, map_neg_eq_map] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, hk, global_bound_of_local_estimates_1⟩ := key
  have h_ne_210 : k ≠ m := ne_of_mem_erase hk
  have h_loc_21313 : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hk))
  have matrix_comparison_of_local_data : t k ≠ 0 := fun h => by simp [h] at global_bound_of_local_estimates_1; linarith
  rcases lt_or_gt_of_ne h_ne_210 with h | h
  · exact ⟨k, m, h, hmN, matrix_comparison_of_local_data, hm0, global_bound_of_local_estimates_1⟩
  · exact ⟨m, k, h, h_loc_21313, hm0, matrix_comparison_of_local_data, global_bound_of_local_estimates_1.symm⟩

private theorem not_dvd_den_sub_div_succ {q : ℕ} (hq : q.Prime) (u v : ℚ) (n : ℕ) (hu : ¬ q ∣ u.den)
    (wed_100 : ¬ q ∣ v.den)
    (hn : ¬ q ∣ n + 1) : ¬ q ∣ ((u - v) / ((n + 1 : ℕ) : ℚ)).den := by
  have hf : (u - v) / ((n + 1 : ℕ) : ℚ) =
      Rat.divInt (u - v).num (((u - v).den * (n + 1) : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [← div_div, Rat.num_div_den]
  have h1 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ (u - v).den * (n + 1) := by
    rw [hf]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have h2 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ u.den * v.den * (n + 1) :=
    h1.trans (Nat.mul_dvd_mul_right (Rat.sub_den_dvd u v) _)
  intro hd
  rcases (Nat.Prime.dvd_mul hq).mp (hd.trans h2) with h | h
  · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact hu h
    · exact wed_100 h
  · exact hn h

theorem absolute_polynomial_condition_holds : absolute_polynomial_condition := by
  intro L _ w q N c e y hq h_loc_21562 hna hy hle_103 hsum com_102
  have hQ : (0 : ℝ) < q := by exact_mod_cast hq.pos
  obtain ⟨a, b, hab, h_le_3292, ha0, analytic_polynomial_condition_of_special_linear, heq⟩ :=
    exists_equal_valuation_of_sum_zero hna N (fun k => c k * y ^ k) (mul_ne_zero hle_103 (pow_ne_zero _ hy)) hsum
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hca : c a ≠ 0 := left_ne_zero_of_mul ha0
  have hcb : c (a + n + 1) ≠ 0 := left_ne_zero_of_mul analytic_polynomial_condition_of_special_linear
  obtain ⟨hda, hwa⟩ := com_102 a (by omega) hca
  obtain ⟨hdb, hwb⟩ := com_102 (a + n + 1) h_le_3292 hcb
  have hn : ¬ q ∣ n + 1 := fun h => by
    have := Nat.le_of_dvd (Nat.succ_pos n) h
    omega
  refine ⟨(e a - e (a + n + 1)) / ((n + 1 : ℕ) : ℚ), not_dvd_den_sub_div_succ hq _ _ n hda hdb hn, ?_⟩
  have hwy : 0 < w y := w.pos hy
  simp only [map_mul, map_pow, hwa, hwb] at heq
  have ten_101 : w y ^ (n + 1) = (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) := by
    have hya : 0 < w y ^ a := pow_pos hwy a
    have h1 : (q : ℝ) ^ (-(e a : ℝ)) = (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1) := by
      have : (q : ℝ) ^ (-(e a : ℝ)) * w y ^ a =
          ((q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1)) * w y ^ a := by
        rw [heq]; ring
      exact mul_right_cancel₀ hya.ne' this
    have h2 : (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) =
        (q : ℝ) ^ (-(e a : ℝ)) / (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) := by
      rw [← Real.rpow_sub hQ]; ring_nf
    rw [h2, h1, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hQ _).ne']
  rw [← pow_left_inj₀ hwy.le (Real.rpow_pos_of_pos hQ _).le (Nat.succ_ne_zero n), ten_101,
    ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
  congr 1
  push_cast
  field_simp
  ring

end w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests

end

end

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests
open Polynomial

namespace absolute_polynomial_estimate

variable {L : Type} [Field L]

theorem order_unit_mul_pow {c y : PowerSeries L} {m : ℕ} (hc : PowerSeries.coeff 0 c ≠ 0)
    (hy : y.order = m)
    (e : ℕ) : (c * y ^ e).order = ((e * m : ℕ) : ℕ∞) := by
  have hc0 : c.order = 0 := by
    simpa using (PowerSeries.order_eq_nat (φ := c) (n := 0)).2
        ⟨hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.order_mul, PowerSeries.order_pow, hc0, hy, zero_add, nsmul_eq_mul]
  push_cast
  rfl

end absolute_polynomial_estimate

open absolute_polynomial_estimate in
theorem absolute_polynomial_bound_1 : absolute_polynomial_estimate := by
  intro L _ P y hP hunit scaled_root_bound hy
  by_contra h0
  set m := y.order.toNat
  have h_loc_22616 : y.order = m := (ENat.natCast_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : y.order = ((0 : ℕ) : ℕ∞) := by rw [h_loc_22616, h]
      exact ((PowerSeries.order_eq_nat.1 this).1) h0
    · exact h
  have hP0 : P ≠ 0 := hP.ne_zero
  set k₀ := P.natTrailingDegree
  have h_loc_11524 : ∀ k ∈ P.support, PowerSeries.coeff 0 (P.coeff k) ≠ 0 := fun k hk h =>
    (mem_support_iff.1 hk) (hunit k h)
  have key : PowerSeries.coeff (k₀ * m) (P.eval y) ≠ 0 := by
    rw [eval_eq_sum, Polynomial.sum_def, map_sum,
      Finset.sum_eq_single_of_mem k₀ (natTrailingDegree_mem_support_of_nonzero hP0)]
    · have := order_unit_mul_pow (h_loc_11524 k₀ (natTrailingDegree_mem_support_of_nonzero hP0)) h_loc_22616 k₀
      exact (PowerSeries.order_eq_nat.1 this).1
    · intro k hk eva_108
      have hlt : k₀ < k := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp k hk) (Ne.symm eva_108)
      apply PowerSeries.coeff_of_lt_order
      rw [order_unit_mul_pow (h_loc_11524 k hk) h_loc_22616 k]
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt hm1
  rw [scaled_root_bound, map_zero] at key
  exact key rfl

end w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests

end

end

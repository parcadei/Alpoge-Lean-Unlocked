module
public import P.EnergyGapLePerturbedNormSq_M83181
public import P.PolynomialFamilyTransform_M80980
public import P.AnalyticGroupCoordinatesAtOne_M09964
public import P.AevalAevalEqSumSmul_M54963
public import P.FramePoleHypotheses_M60797

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 Polynomial
open scoped Polynomial.Bivariate

namespace WeightedRingFiltration

private theorem coeff_swap_coeff {R : Type} [CommRing R] (u : R[X][Y]) (j k : ℕ) :
    ((Bivariate.swap u).coeff j).coeff k = (u.coeff k).coeff j := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, coeff_add, hf, hg]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

private theorem nat_degree_le_of_coeff_ne_zero {S : Type} [Semiring S] {p : S[X]} {B : ℕ} (h : ∀ k, p.coeff k ≠ 0 → k ≤ B) :
    p.natDegree ≤ B :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
    by_contra h'
    have := h N h'
    omega

variable {R : Type} [CommRing R] (ν : WeightedRingFiltration R) {G : ℕ → ℕ} (hG : Num_100 G) {i b n d : ℕ} {u v w q : R[X][Y]}
include hG

private theorem bivariate_size_le_of_coeff_bound (hB : ∀ k l, (u.coeff l).coeff k ≠ 0 → k ≤ G^[i] b ∧ l ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.energy_gap_le_perturbed_norm_sq.size u ≤ G^[i + 2] b := by
  refine ν.bivariate_size_le_of_coeff_bound_1 hG (nat_degree_le_of_coeff_ne_zero fun l hl => ?_) (fun l => nat_degree_le_of_coeff_ne_zero fun k hk => (hB k l hk).1) hc
  by_contra h
  exact hl (Polynomial.ext fun k => by_contra fun hk => h (hB k l hk).2)

private theorem bivariate_indices_le_of_coeff_ne_zero (hu : ν.energy_gap_le_perturbed_norm_sq.size u ≤ G^[i] b) {k l : ℕ} (h : (u.coeff l).coeff k ≠ 0) :
    k ≤ G^[i + 1] b ∧ l ≤ G^[i + 1] b := by
  have hl : u.coeff l ≠ 0 := fun h0 => h (by simp [h0])
  exact ⟨(le_natDegree_of_ne_zero h).trans (ν.minpoly_nat_degree_le_of_size hG (ν.map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hG hu l)),
    hG.up ((le_natDegree_of_ne_zero hl).trans (ν.map_pow_and_aeval_of_map_mul_right.minpoly_nat_degree_le_of_size hG hu)) (by omega)⟩

private theorem nested_coeff_size_le (hu : ν.energy_gap_le_perturbed_norm_sq.size u ≤ G^[i] b) (k l : ℕ) : ν.size ((u.coeff l).coeff k) ≤ G^[i + 2] b :=
  ν.exp_bound_of_scale_separation hG (ν.map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hG hu l) k

theorem matrix_gauge_comparison (hu : ν.energy_gap_le_perturbed_norm_sq.size u ≤ G^[i] b) : ν.energy_gap_le_perturbed_norm_sq.size (Bivariate.swap u) ≤ G^[i + 6] b := by
  refine hG.up (ν.bivariate_size_le_of_coeff_bound hG (i := i + 2) (fun k l h => ?_) (fun k l => ?_)) (by omega)
  · rw [coeff_swap_coeff] at h
    obtain ⟨h1, h2⟩ := ν.bivariate_indices_le_of_coeff_ne_zero hG hu h
    exact ⟨hG.up h2 (by omega), hG.up h1 (by omega)⟩
  · rw [coeff_swap_coeff]
    exact ν.nested_coeff_size_le hG hu l k

theorem transform_size_le_iterate (hu : ν.energy_gap_le_perturbed_norm_sq.size u ≤ G^[i] b) : ν.energy_gap_le_perturbed_norm_sq.size (polynomial_family_transform u) ≤ G^[i + 16] b := by
  unfold polynomial_family_transform
  exact hG.up (ν.matrix_gauge_comparison hG (ν.map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG (ν.matrix_gauge_comparison hG hu))) (by omega)

theorem scalar_extension_combine_size_le (hq : ν.energy_gap_le_perturbed_norm_sq.size q ≤ G^[i] b) (hu : ν.energy_gap_le_perturbed_norm_sq.size u ≤ G^[i] b) :
    ν.energy_gap_le_perturbed_norm_sq.size (scalar_extension_combine q u) ≤ G^[i + 18] b := by
  unfold scalar_extension_combine
  exact hG.up (ν.energy_gap_le_perturbed_norm_sq.functional_sub_le_of_replacement hG
    (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up (ν.map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG hq) (by omega)) (ν.transform_size_le_iterate hG hu))
    (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (ν.transform_size_le_iterate hG hq) (hG.up (ν.map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG hu) (by omega)))) (by omega)

theorem size_scalar_extension_ternary_le (hq : ν.energy_gap_le_perturbed_norm_sq.size q ≤ G^[i] b) (hu : ν.energy_gap_le_perturbed_norm_sq.size u ≤ G^[i] b)
    (wed_100 : ν.energy_gap_le_perturbed_norm_sq.size v ≤ G^[i] b) : ν.energy_gap_le_perturbed_norm_sq.size (scalar_extension_ternary q u v) ≤ G^[i + 20] b := by
  unfold scalar_extension_ternary
  exact hG.up (ν.energy_gap_le_perturbed_norm_sq.functional_sub_le_of_replacement hG
    (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up hu (by omega)) (ν.scalar_extension_combine_size_le hG hq wed_100))
    (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up wed_100 (by omega)) (ν.scalar_extension_combine_size_le hG hq hu))) (by omega)

omit ν in
theorem _root_.w_arith.V.EffectiveForm_1.Num_100.degree_data_card_le_iterate (hd : d ≤ G^[i] b) : Nat.card (degree_polynomial_data d) ≤ G^[i + 2] b := by
  have h1 : Nat.card (degree_polynomial_data d) ≤ (d + 1) * (d + 1) :=
    (Finite.card_subtype_le _).trans (by simp)
  have h2 : (d + 1) * (d + 1) ≤ G^[i + 1] b := by
    rw [← sq]
    exact hG.pow_le_iterate_succ_of_prime_power_window (by omega) (by omega)
  exact hG.up (h1.trans h2) (by omega)

theorem size_reindexed_coordinates_le {A : degree_polynomial_data d → R} (hd : d ≤ G^[i] b) (hA : ∀ t, ν.size (A t) ≤ G^[i] b) :
    ν.energy_gap_le_perturbed_norm_sq.size (coordinate_reindex_condition A) ≤ G^[i + 4] b := by
  unfold coordinate_reindex_condition
  have hc : (Finset.univ : Finset (degree_polynomial_data d)).card ≤ G^[i + 2] b := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hG.degree_data_card_le_iterate hd
  refine hG.up (ν.energy_gap_le_perturbed_norm_sq.bound_of_disjoint_prime_supports hG hc fun t _ => ?_) (by omega)
  have h1 : t.1.1.val ≤ G^[i] b := (Nat.lt_succ_iff.mp t.1.1.isLt).trans hd
  have h2 : t.1.2.val ≤ G^[i] b := (Nat.lt_succ_iff.mp t.1.2.isLt).trans hd
  exact ν.map_pow_and_aeval_of_map_mul_right.abs_monomial_le_sup_pow hG (hG.up h2 (by omega)) (ν.abs_monomial_le_sup_pow hG h1 (hA t))

theorem polynomial_size_le_of_family_bound {A : degree_polynomial_data d → R} (hd : d ≤ G^[i] b) (hA : ∀ t, ν.size (A t) ≤ G^[i] b) :
    ν.energy_gap_le_perturbed_norm_sq.size (polynomial_bound_reindex A) ≤ G^[i + 5] b := by
  unfold polynomial_bound_reindex
  have h1 := ν.size_reindexed_coordinates_le hG (A := fun t => if t.1.2.val < d then A t else 0) hd
    (fun t => ν.size_ite_le hG (hA t) (ν.nonneg_of_filtration_level hG))
  have h2 := ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG (ν.map_pow_and_aeval_of_map_mul_right.cubic_coordinate_le hG (i := i + 2) (b := b)) (hG.up hd (show i ≤ i + 3 by omega))
  exact ν.energy_gap_le_perturbed_norm_sq.lev_100 hG h2 h1

theorem bivariate_coeff_size_le (hu : ν.energy_gap_le_perturbed_norm_sq.size u ≤ G^[i] b) (t : degree_polynomial_data d) :
    ν.size (bivariate_coeff_1 d u t) ≤ G^[i + 2] b := by
  unfold bivariate_coeff_1
  exact ν.nested_coeff_size_le hG hu _ _

theorem nested_monomial_size_le {k l : ℕ} (hk : k ≤ G^[i] b) (hl : l ≤ G^[i] b) :
    ν.energy_gap_le_perturbed_norm_sq.size (monomial l (monomial k (1 : R))) ≤ G^[i + 2] b :=
  ν.map_pow_and_aeval_of_map_mul_right.abs_monomial_le_sup_pow hG (hG.up hl (by omega)) (ν.abs_monomial_le_sup_pow hG hk (ν.one_le_log_norm_discr_sum hG))

theorem indexed_bivariate_size_le (hn : n ≤ G^[i] b) (a : Fin (n + 1) × Fin (n - 1)) :
    ν.energy_gap_le_perturbed_norm_sq.size (indexed_bivariate_polynomial R n a) ≤ G^[i + 2] b := by
  unfold indexed_bivariate_polynomial
  exact ν.nested_monomial_size_le hG ((Nat.lt_succ_iff.mp a.1.isLt).trans hn)
    ((a.2.isLt.le.trans (Nat.sub_le n 1)).trans hn)

theorem bivariate_evaluation_size_le {S : Type} [CommRing S] [Algebra R S] (μ : WeightedRingFiltration S)
    (hμ : ∀ r, μ.size (algebraMap R S r) ≤ ν.size r) {x y z : S} (hd : d ≤ G^[i] b)
    (hq : ν.energy_gap_le_perturbed_norm_sq.size q ≤ G^[i] b) (hx : μ.size x ≤ G^[i] b) (hy : μ.size y ≤ G^[i] b) (hz : μ.size z ≤ G^[i] b) :
    μ.size (polynomial_map_of_coefficients d q x y z) ≤ G^[i + 8] b := by
  unfold polynomial_map_of_coefficients
  have exists_normalized_moment_derivative : d + 1 ≤ G^[i + 1] b :=
    le_trans (by simp) (hG.pow_le_iterate_succ_of_prime_power_window (i := i) (b := b) (x := d + 1) (y := 1) (by omega) (by omega))
  refine hG.up (μ.bound_of_disjoint_prime_supports hG (i := i + 7) ?_ fun j hj => μ.bound_of_disjoint_prime_supports hG (i := i + 6) ?_ fun k hk => ?_) (by omega)
  · rw [Finset.card_range]
    exact hG.up exists_normalized_moment_derivative (by omega)
  · rw [Finset.card_range]
    exact hG.up ((Nat.sub_le _ _).trans exists_normalized_moment_derivative) (by omega)
  · have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    have h_loc_2026 : j ≤ G^[i + 2] b := hG.up ((show j ≤ d by omega).trans hd) (by omega)
    have entry_bound_and_exists_pullback : k ≤ G^[i + 2] b := hG.up ((show k ≤ d by omega).trans hd) (by omega)
    have h_diff_64 : d - k - j ≤ G^[i + 2] b := hG.up ((show d - k - j ≤ d by omega).trans hd) (by omega)
    have ha : μ.size (algebraMap R S ((q.coeff j).coeff k)) ≤ G^[i + 2] b := (hμ _).trans (ν.nested_coeff_size_le hG hq k j)
    have hy' := μ.pow_le_span_bounded_monomials hG (hG.up hy (show i ≤ i + 2 by omega)) entry_bound_and_exists_pullback
    have hz' := μ.pow_le_span_bounded_monomials hG (hG.up hz (show i ≤ i + 2 by omega)) h_loc_2026
    have hx' := μ.pow_le_span_bounded_monomials hG (hG.up hx (show i ≤ i + 2 by omega)) h_diff_64
    have h1 := μ.mat_101 hG (hG.up ha (show i + 2 ≤ i + 3 by omega)) hy'
    have h2 := μ.mat_101 hG h1 (hG.up hz' (by omega))
    exact μ.mat_101 hG h2 (hG.up hx' (by omega))

theorem polynomial_map_size_le (hd : d ≤ G^[i] b) (hq : ν.energy_gap_le_perturbed_norm_sq.size q ≤ G^[i] b) (hw : ν.energy_gap_le_perturbed_norm_sq.size w ≤ G^[i] b)
    (hu : ν.energy_gap_le_perturbed_norm_sq.size u ≤ G^[i] b) (wed_100 : ν.energy_gap_le_perturbed_norm_sq.size v ≤ G^[i] b) :
    ν.energy_gap_le_perturbed_norm_sq.size (polynomial_map_of_coefficients d q w u v) ≤ G^[i + 8] b := by
  have hμ : ∀ r, ν.energy_gap_le_perturbed_norm_sq.size (algebraMap R R[X][Y] r) ≤ ν.size r := fun r => by
    rw [show algebraMap R R[X][Y] r = C (C r) by simp [Polynomial.algebraMap_apply]]
    exact (ν.map_pow_and_aeval_of_map_mul_right.polynomial_size_constant_le _).trans (ν.polynomial_size_constant_le r)
  exact ν.bivariate_evaluation_size_le hG ν.energy_gap_le_perturbed_norm_sq hμ hd hq hw hu wed_100

theorem size_indexed_polynomial_le {ι : Type} [Fintype ι] [DecidableEq ι] {r : admissible_support_index ι → R} (hι : Nat.card ι ≤ G^[i] b)
    (hr : ∀ t, ν.size (r t) ≤ G^[i] b) (a : polynomial_index_space ι) : ν.map_pow_and_aeval_of_map_mul_right.size (polynomial_of_indexed_coefficients r a) ≤ G^[i + 5] b := by
  simp only [polynomial_of_indexed_coefficients, FramePoleData.witt_auxiliary_polynomial_1]
  have hc : (Finset.univ : Finset ι).card ≤ G^[i + 3] b := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hG.up hι (by omega)
  refine hG.up (ν.map_pow_and_aeval_of_map_mul_right.nonarchimedean_prod_bound hG hc fun l _ => ?_) (by omega)
  unfold FramePoleData.indexed_coefficient_poly
  refine ν.map_pow_and_aeval_of_map_mul_right.size_ite_le hG ?_ ?_
  · exact hG.up (ν.map_pow_and_aeval_of_map_mul_right.functional_sub_le_of_replacement hG (ν.cubic_coordinate_le hG (i := i)) (hG.up (ν.size_const_le_iterate hG (hr _)) (by omega))) (by omega)
  · exact ν.map_pow_and_aeval_of_map_mul_right.functional_sub_le_of_replacement hG (ν.map_pow_and_aeval_of_map_mul_right.one_le_log_norm_discr_sum hG)
      (ν.map_pow_and_aeval_of_map_mul_right.mat_101 hG (hG.up (ν.size_const_le_iterate hG (hr _)) (show i ≤ i + 1 by omega)) (ν.cubic_coordinate_le hG (i := i)))

theorem bivariate_size_le_iterate_of_coeff_bounds (hu : bivariate_total_degree_le_1 d u) (hd : d ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.energy_gap_le_perturbed_norm_sq.size u ≤ G^[i + 2] b := by
  refine ν.bivariate_size_le_of_coeff_bound hG (fun k l h => ?_) hc
  have := hu k l h
  exact ⟨(show k ≤ d by omega).trans hd, (show l ≤ d by omega).trans hd⟩

end WeightedRingFiltration

end w_arith.scalar_extension_condition_1

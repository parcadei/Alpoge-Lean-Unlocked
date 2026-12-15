module
public import P.EnergyGapLePerturbedNormSq_M83181
public import P.MonicMapSubX_M48354

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 Polynomial
open scoped Polynomial.Bivariate

namespace WeightedRingFiltration

section Division

variable {R : Type} [CommRing R] (ν : WeightedRingFiltration R)

private theorem nontrivial_of_positive_nat_degree {q : R[X]} (hd : 1 ≤ q.natDegree) : Nontrivial R := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  rw [Subsingleton.elim q 0, natDegree_zero] at hd
  omega

private theorem eq_sum_range_of_nat_degree_lt (p : R[X]) :
    p = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (X : R[X]) ^ j := by
  simp only [smul_eq_C_mul]
  exact as_sum_range_C_mul_X_pow p

private theorem mod_by_monic_sum_smul_powers (q : R[X]) (f : ℕ → R) (s : Finset ℕ) :
    (∑ j ∈ s, f j • (X : R[X]) ^ j) %ₘ q = ∑ j ∈ s, f j • (X ^ j %ₘ q) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_modByMonic]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_modByMonic, smul_modByMonic, ih]

private theorem div_by_monic_sum_smul_powers (q : R[X]) (f : ℕ → R) (s : Finset ℕ) :
    (∑ j ∈ s, f j • (X : R[X]) ^ j) /ₘ q = ∑ j ∈ s, f j • (X ^ j /ₘ q) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_divByMonic]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_divByMonic, smul_divByMonic, ih]

private theorem mod_by_monic_eq_coeff_sum (p q : R[X]) :
    p %ₘ q = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (X ^ j %ₘ q) := by
  conv_lhs => rw [eq_sum_range_of_nat_degree_lt p]
  exact mod_by_monic_sum_smul_powers q _ _

private theorem div_by_monic_eq_coeff_sum (p q : R[X]) :
    p /ₘ q = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (X ^ j /ₘ q) := by
  conv_lhs => rw [eq_sum_range_of_nat_degree_lt p]
  exact div_by_monic_sum_smul_powers q _ _

private theorem monic_division_power_recurrence {q : R[X]} (hq : q.Monic) (hd : 1 ≤ q.natDegree) (j : ℕ) :
    X ^ (j + 1) /ₘ q = C ((X ^ j %ₘ q).coeff (q.natDegree - 1)) + X * (X ^ j /ₘ q) ∧
      X ^ (j + 1) %ₘ q = X * (X ^ j %ₘ q) - C ((X ^ j %ₘ q).coeff (q.natDegree - 1)) * q := by
  have := nontrivial_of_positive_nat_degree hd
  have exists_log_height_bound_of_monic : X ^ j %ₘ q + q * (X ^ j /ₘ q) = X ^ j := modByMonic_add_div _ q
  have h_loc_3709 : q.degree = (q.natDegree : WithBot ℕ) := degree_eq_natDegree hq.ne_zero
  have hrd : (X ^ j %ₘ q).degree < q.degree := degree_modByMonic_lt _ hq
  refine div_modByMonic_unique _ _ hq ⟨by linear_combination X * exists_log_height_bound_of_monic, ?_⟩
  rw [h_loc_3709, degree_lt_iff_coeff_zero]
  intro m hm
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [coeff_sub, coeff_X_mul, coeff_C_mul]
  rcases Nat.lt_or_ge m q.natDegree with h | h
  · have hm' : m = q.natDegree - 1 := by omega
    have h1 : m + 1 = q.natDegree := by omega
    rw [h1, hq.coeff_natDegree, hm', mul_one, sub_self]
  · rw [coeff_eq_zero_of_degree_lt (hrd.trans_le (by rw [h_loc_3709]; exact_mod_cast h)),
      coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < m + 1), mul_zero, sub_zero]

private theorem mod_div_monic_coeff_size_bound {q : R[X]} (hq : q.Monic) (hd : 1 ≤ q.natDegree) {e : ℕ}
    (he : ∀ k, ν.size (q.coeff k) ≤ e) (j k : ℕ) :
    ν.size ((X ^ j %ₘ q).coeff k) + (e + 1) ≤ 2 ^ j * (e + 1) ∧
      ν.size ((X ^ j /ₘ q).coeff k) + (e + 1) ≤ 2 ^ j * (e + 1) := by
  have := nontrivial_of_positive_nat_degree hd
  induction j generalizing k with
  | zero =>
    have h_loc_3709 : q.degree = (q.natDegree : WithBot ℕ) := degree_eq_natDegree hq.ne_zero
    have h1 : (1 : R[X]).degree < q.degree := by
      rw [degree_one, h_loc_3709]
      exact_mod_cast (by omega : 0 < q.natDegree)
    obtain ⟨height_ratio_le, orbit_height⟩ := div_modByMonic_unique (f := (1 : R[X])) 0 1 hq ⟨by ring, h1⟩
    rw [pow_zero, height_ratio_le, orbit_height, coeff_one, coeff_zero]
    split_ifs <;> simp
  | succ j ih =>
    obtain ⟨height_ratio_le, orbit_height⟩ := monic_division_power_recurrence hq hd j
    have hA : 2 ^ (j + 1) * (e + 1) = 2 * (2 ^ j * (e + 1)) := by ring
    have hpos : e + 1 ≤ 2 ^ j * (e + 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j)
    have hc := (ih (q.natDegree - 1)).1
    rw [height_ratio_le, orbit_height, hA]
    constructor
    · rw [coeff_sub, coeff_C_mul]
      have h1 := ν.alg_of_size_sub ((X * (X ^ j %ₘ q)).coeff k) ((X ^ j %ₘ q).coeff (q.natDegree - 1) * q.coeff k)
      have h2 := ν.alg_of_size_mul_2 ((X ^ j %ₘ q).coeff (q.natDegree - 1)) (q.coeff k)
      have h3 := he k
      have h4 : ν.size ((X * (X ^ j %ₘ q)).coeff k) + (e + 1) ≤ 2 ^ j * (e + 1) := by
        cases k with
        | zero => simpa using hpos
        | succ k => rw [coeff_X_mul]; exact (ih k).1
      generalize 2 ^ j * (e + 1) = A at *
      omega
    · cases k with
      | zero =>
        simp only [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
        generalize 2 ^ j * (e + 1) = A at *
        omega
      | succ k =>
        simp only [coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
        have h5 := (ih k).2
        generalize 2 ^ j * (e + 1) = A at *
        omega

private theorem remainder_coefficient_size_bound {p q : R[X]} (hq : q.Monic) (hd : 1 ≤ q.natDegree) {a e : ℕ}
    (ha : ∀ k, ν.size (p.coeff k) ≤ a) (he : ∀ k, ν.size (q.coeff k) ≤ e) (k : ℕ) :
    ν.size ((p %ₘ q).coeff k) ≤ (p.natDegree + 1) * (a + 2 ^ p.natDegree * (e + 1) + 1) ∧
      ν.size ((p /ₘ q).coeff k) ≤ (p.natDegree + 1) * (a + 2 ^ p.natDegree * (e + 1) + 1) := by
  have hj : ∀ j ∈ Finset.range (p.natDegree + 1), 2 ^ j * (e + 1) ≤ 2 ^ p.natDegree * (e + 1) :=
    fun j hj => Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  constructor
  · rw [mod_by_monic_eq_coeff_sum, finsetSum_coeff]
    refine (ν.residue_perturbation_weight_bound (a := a + 2 ^ p.natDegree * (e + 1)) fun j hj' => ?_).trans (by rw [Finset.card_range])
    rw [coeff_smul, smul_eq_mul]
    have h1 := ν.alg_of_size_mul_2 (p.coeff j) ((X ^ j %ₘ q).coeff k)
    have h2 := (mod_div_monic_coeff_size_bound ν hq hd he j k).1
    have h3 := ha j
    have h4 := hj j hj'
    generalize 2 ^ j * (e + 1) = A at *
    generalize 2 ^ p.natDegree * (e + 1) = B at *
    omega
  · rw [div_by_monic_eq_coeff_sum, finsetSum_coeff]
    refine (ν.residue_perturbation_weight_bound (a := a + 2 ^ p.natDegree * (e + 1)) fun j hj' => ?_).trans (by rw [Finset.card_range])
    rw [coeff_smul, smul_eq_mul]
    have h1 := ν.alg_of_size_mul_2 (p.coeff j) ((X ^ j /ₘ q).coeff k)
    have h2 := (mod_div_monic_coeff_size_bound ν hq hd he j k).2
    have h3 := ha j
    have h4 := hj j hj'
    generalize 2 ^ j * (e + 1) = A at *
    generalize 2 ^ p.natDegree * (e + 1) = B at *
    omega

end Division

variable {R : Type} [CommRing R] (ν : WeightedRingFiltration R) {G : ℕ → ℕ} (hG : Num_100 G) {i b n m : ℕ} {p q : R[X]}
include hG

private theorem monic_division_coeff_size_le (hm : q.Monic) (hd : 1 ≤ q.natDegree) (hp : ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b)
    (hq : ν.map_pow_and_aeval_of_map_mul_right.size q ≤ G^[i] b) (k : ℕ) :
    ν.size ((p %ₘ q).coeff k) ≤ G^[i + 6] b ∧ ν.size ((p /ₘ q).coeff k) ≤ G^[i + 6] b := by
  have hN : p.natDegree ≤ G^[i] b := ν.minpoly_nat_degree_le_of_size hG hp
  have h1 : 1 ≤ G^[i + 1] b := le_trans (by omega) (hG.add_le_iterate_succ_of_le_iterate_2 (i + 1) b)
  have h2 : 2 ^ p.natDegree ≤ G^[i + 1] b := hG.two_pow_succ_le_of_scale_separation hN
  have h3 : G^[i + 1] b + 1 ≤ G^[i + 2] b := hG.lev_100 le_rfl h1
  have h4 : 2 ^ p.natDegree * (G^[i + 1] b + 1) ≤ G^[i + 3] b := hG.mat_101 (hG.up h2 (by omega)) h3
  have h5 : G^[i + 1] b + 2 ^ p.natDegree * (G^[i + 1] b + 1) ≤ G^[i + 4] b :=
    hG.lev_100 (hG.up (le_refl (G^[i + 1] b)) (by omega)) h4
  have abv_100 : G^[i + 1] b + 2 ^ p.natDegree * (G^[i + 1] b + 1) + 1 ≤ G^[i + 5] b :=
    hG.lev_100 h5 (hG.up h1 (by omega))
  have h7 : p.natDegree + 1 ≤ G^[i + 5] b := hG.lev_100 (hG.up hN (by omega)) (hG.up h1 (by omega))
  have hB := hG.mat_101 h7 abv_100
  have hc := remainder_coefficient_size_bound ν hm hd (fun k => ν.exp_bound_of_scale_separation hG hp k) (fun k => ν.exp_bound_of_scale_separation hG hq k) k
  exact ⟨hc.1.trans hB, hc.2.trans hB⟩

theorem size_mod_by_monic_le (hp : ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b) (hq : ν.map_pow_and_aeval_of_map_mul_right.size q ≤ G^[i] b) :
    ν.map_pow_and_aeval_of_map_mul_right.size (p %ₘ q) ≤ G^[i + 8] b := by
  by_cases hm : q.Monic
  · by_cases hd : 1 ≤ q.natDegree
    · refine hG.up (ν.size_le_of_degree_coeff_le hG (i := i + 6) ?_
        fun k => (monic_division_coeff_size_le ν hG hm hd hp hq k).1) (by omega)
      exact hG.up ((natDegree_modByMonic_le p hm).trans (ν.minpoly_nat_degree_le_of_size hG hq)) (by omega)
    · rw [eq_one_of_monic_natDegree_zero hm (by omega), modByMonic_one]
      exact ν.map_pow_and_aeval_of_map_mul_right.nonneg_of_filtration_level hG
  · rw [modByMonic_eq_of_not_monic p hm]
    exact hG.up hp (by omega)

theorem monic_quotient_size_le_iterate (hp : ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b) (hq : ν.map_pow_and_aeval_of_map_mul_right.size q ≤ G^[i] b) :
    ν.map_pow_and_aeval_of_map_mul_right.size (p /ₘ q) ≤ G^[i + 8] b := by
  by_cases hm : q.Monic
  · by_cases hd : 1 ≤ q.natDegree
    · refine hG.up (ν.size_le_of_degree_coeff_le hG (i := i + 6) ?_
        fun k => (monic_division_coeff_size_le ν hG hm hd hp hq k).2) (by omega)
      rw [natDegree_divByMonic p hm]
      exact hG.up ((Nat.sub_le _ _).trans (ν.minpoly_nat_degree_le_of_size hG hp)) (by omega)
    · rw [eq_one_of_monic_natDegree_zero hm (by omega), divByMonic_one]
      exact hG.up hp (by omega)
  · rw [divByMonic_eq_of_not_monic p hm]
    exact ν.map_pow_and_aeval_of_map_mul_right.nonneg_of_filtration_level hG

theorem finset_polynomial_size_le (hn : n ≤ G^[i] b) (hq : ν.map_pow_and_aeval_of_map_mul_right.size q ≤ G^[i] b) (hp : ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b) :
    ν.size (polynomial_pair_coefficient n q p) ≤ G^[i + 13] b := by
  unfold polynomial_pair_coefficient
  refine hG.up (ν.bound_of_disjoint_prime_supports hG (i := i + 12) ?_ fun j hj => ?_) (by omega)
  · rw [Finset.card_range]
    exact hG.up hn (by omega)
  · have hj' : j ≤ G^[i + 1] b := hG.up ((Finset.mem_range.mp hj).le.trans hn) (by omega)
    have hX : ν.map_pow_and_aeval_of_map_mul_right.size ((X : R[X]) ^ j) ≤ G^[i + 2] b := ν.map_pow_and_aeval_of_map_mul_right.pow_le_span_bounded_monomials hG (ν.cubic_coordinate_le hG (i := i)) hj'
    have hpX : ν.map_pow_and_aeval_of_map_mul_right.size (p * X ^ j) ≤ G^[i + 3] b := ν.map_pow_and_aeval_of_map_mul_right.mat_101 hG (hG.up hp (by omega)) hX
    have orbit_height := ν.size_mod_by_monic_le hG hpX (hG.up hq (by omega))
    exact hG.up (ν.exp_bound_of_scale_separation hG orbit_height j) (by omega)

theorem adjoin_polynomial_size_le {E P : R[X][Y]} (hn : n ≤ G^[i] b) (hm : m ≤ G^[i] b) (hE : ν.energy_gap_le_perturbed_norm_sq.size E ≤ G^[i] b)
    (hq : ν.map_pow_and_aeval_of_map_mul_right.size q ≤ G^[i] b) (hP : ν.energy_gap_le_perturbed_norm_sq.size P ≤ G^[i] b) :
    ν.map_pow_and_aeval_of_map_mul_right.size (bivariate_auxiliary_univariate_polynomial n m E q P) ≤ G^[i + 26] b := by
  unfold bivariate_auxiliary_univariate_polynomial
  have h1 : ν.map_pow_and_aeval_of_map_mul_right.size (polynomial_pair_coefficient n E P) ≤ G^[i + 13] b := ν.map_pow_and_aeval_of_map_mul_right.finset_polynomial_size_le hG hn hE hP
  have h2 := ν.size_map_constant_le hG h1
  have h3 : ν.energy_gap_le_perturbed_norm_sq.size (q.map C) ≤ G^[i + 1] b := ν.size_map_constant_le hG (hG.up hq (by omega))
  have h4 : ν.energy_gap_le_perturbed_norm_sq.size (C (X : R[X])) ≤ G^[i + 1] b := ν.map_pow_and_aeval_of_map_mul_right.size_const_le_iterate hG (ν.cubic_coordinate_le hG (i := i) (b := b))
  have h5 := ν.energy_gap_le_perturbed_norm_sq.functional_sub_le_of_replacement hG h3 h4
  have abv_100 := ν.map_pow_and_aeval_of_map_mul_right.finset_polynomial_size_le hG (hG.up hm (by omega : i ≤ i + 13)) (hG.up h5 (by omega)) h2
  exact hG.up abv_100 (by omega)

end WeightedRingFiltration

end w_arith.scalar_extension_condition_1

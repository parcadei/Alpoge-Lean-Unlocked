import Mathlib
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81519

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.V.WeierstrassPolynomial_1

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

def nat_degree_le_and_coeff_eq (p : K[X]) (d : ℕ) (c : K) : Prop := p.natDegree ≤ d ∧ p.coeff d = c

theorem top_mul_1 {p q : K[X]} {a b : ℕ} {α β : K} (hp : nat_degree_le_and_coeff_eq p a α) (hq : nat_degree_le_and_coeff_eq q b β) :
    nat_degree_le_and_coeff_eq (p * q) (a + b) (α * β) :=
  ⟨natDegree_mul_le_of_le hp.1 hq.1, by rw [coeff_mul_add_eq_of_natDegree_le hp.1 hq.1, hp.2, hq.2]⟩

theorem coefficient_condition_add {p q : K[X]} {d : ℕ} {α β : K} (hp : nat_degree_le_and_coeff_eq p d α) (hq : nat_degree_le_and_coeff_eq q d β) :
    nat_degree_le_and_coeff_eq (p + q) d (α + β) :=
  ⟨(natDegree_add_le p q).trans (max_le hp.1 hq.1), by rw [coeff_add, hp.2, hq.2]⟩

theorem polynomial_coefficient_sub {p q : K[X]} {d : ℕ} {α β : K} (hp : nat_degree_le_and_coeff_eq p d α) (hq : nat_degree_le_and_coeff_eq q d β) :
    nat_degree_le_and_coeff_eq (p - q) d (α - β) :=
  ⟨(natDegree_sub_le p q).trans (max_le hp.1 hq.1), by rw [coeff_sub, hp.2, hq.2]⟩

theorem coefficient_zero_of_degree_lt {p : K[X]} {d : ℕ} (h : p.natDegree < d) : nat_degree_le_and_coeff_eq p d 0 :=
  ⟨h.le, coeff_eq_zero_of_natDegree_lt h⟩

theorem coefficient_condition_succ_zero {p : K[X]} {d : ℕ} {α : K} (h : nat_degree_le_and_coeff_eq p d α) : nat_degree_le_and_coeff_eq p (d + 1) 0 :=
  coefficient_zero_of_degree_lt (Nat.lt_succ_of_le h.1)

theorem coefficient_condition_congr {p : K[X]} {d d' : ℕ} {α α' : K} (h : nat_degree_le_and_coeff_eq p d α) (hd : d = d') (ha : α = α') :
    nat_degree_le_and_coeff_eq p d' α' := hd ▸ ha ▸ h

theorem constant_coeff_condition (a : K) : nat_degree_le_and_coeff_eq (C a) 0 a := ⟨(natDegree_C a).le, coeff_C_zero⟩

theorem coefficient_indeterminate : nat_degree_le_and_coeff_eq (X : K[X]) 1 1 := ⟨natDegree_X_le, coeff_X_one⟩

theorem monic_top_coefficient {p : K[X]} (h : p.Monic) : nat_degree_le_and_coeff_eq p p.natDegree 1 := ⟨le_rfl, h⟩

theorem eq_zero_of_zero_coeff_condition {d : ℕ} {α : K} (h : nat_degree_le_and_coeff_eq (0 : K[X]) d α) : α = 0 := by
  rw [← h.2, coeff_zero]

theorem derivative_mul_coeff_condition {p q : K[X]} {a b D : ℕ} {α β : K} (hp : nat_degree_le_and_coeff_eq p a α) (hq : nat_degree_le_and_coeff_eq q b β)
    (hD : D + 1 = a + b) : nat_degree_le_and_coeff_eq (derivative p * q) D ((a : K) * α * β) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have : derivative p = 0 := derivative_of_natDegree_zero (Nat.le_zero.1 hp.1)
    rw [this, zero_mul]; simp only [Nat.cast_zero, zero_mul]
    exact ⟨by simp, by simp⟩
  · have hd : nat_degree_le_and_coeff_eq (derivative p) (a - 1) ((a : K) * α) := by
      refine ⟨(natDegree_derivative_le p).trans (Nat.sub_le_sub_right hp.1 1), ?_⟩
      rw [coeff_derivative, Nat.sub_add_cancel ha, hp.2]
      rw [show ((a - 1 : ℕ) : K) + 1 = a by rw [Nat.cast_sub ha]; simp]
      ring
    exact coefficient_condition_congr (top_mul_1 hd hq) (by omega) (by ring)

theorem wronskian_coefficient {p q : K[X]} {a b D : ℕ} {α β : K} (hp : nat_degree_le_and_coeff_eq p a α) (hq : nat_degree_le_and_coeff_eq q b β)
    (hD : D + 1 = a + b) :
    nat_degree_le_and_coeff_eq (derivative p * q - p * derivative q) D (((a : K) - b) * α * β) := by
  have h1 := derivative_mul_coeff_condition hp hq hD
  have h2 := derivative_mul_coeff_condition hq hp (D := D) (by omega)
  rw [show p * derivative q = derivative q * p by ring]
  exact coefficient_condition_congr (polynomial_coefficient_sub h1 h2) rfl (by ring)

theorem rat_func_transform_div (p q : K[X]) (hq : q ≠ 0) :
    rat_func_transform (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (derivative p * q - p * derivative q) /
        (algebraMap K[X] (RatFunc K) q) ^ 2 := by
  set z := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q with h_arg_1171
  have wed_100 : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have hq' := RatFunc.algebraMap_ne_zero hq
  have hv' := RatFunc.algebraMap_ne_zero wed_100
  have key : z.num * q = p * z.denom := by
    apply RatFunc.algebraMap_injective K
    have hz := RatFunc.num_div_denom z
    rw [h_arg_1171, div_eq_div_iff hv' hq'] at hz
    rw [map_mul, map_mul]; exact hz
  have commutator_of_weight_vector := congrArg derivative key
  simp only [derivative_mul] at commutator_of_weight_vector
  unfold rat_func_transform
  rw [div_eq_div_iff (pow_ne_zero 2 hv') (pow_ne_zero 2 hq'), ← map_pow, ← map_pow, ← map_mul,
    ← map_mul]
  congr 1
  linear_combination (z.denom * q) * commutator_of_weight_vector - (derivative z.denom * q + derivative q * z.denom) * key

theorem rat_func_transform_sub (z w : RatFunc K) : rat_func_transform (z - w) = rat_func_transform z - rat_func_transform w := by
  obtain ⟨u, v, wed_100, rfl⟩ : ∃ u v : K[X], v ≠ 0 ∧
      z = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v :=
    ⟨_, _, RatFunc.denom_ne_zero z, (RatFunc.num_div_denom z).symm⟩
  obtain ⟨u', v', polynomial_span_condition_holds, rfl⟩ : ∃ u v : K[X], v ≠ 0 ∧
      w = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v :=
    ⟨_, _, RatFunc.denom_ne_zero w, (RatFunc.num_div_denom w).symm⟩
  have h1 := RatFunc.algebraMap_ne_zero wed_100
  have h2 := RatFunc.algebraMap_ne_zero polynomial_span_condition_holds
  have e : algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v -
      algebraMap K[X] (RatFunc K) u' / algebraMap K[X] (RatFunc K) v' =
      algebraMap K[X] (RatFunc K) (u * v' - v * u') / algebraMap K[X] (RatFunc K) (v * v') := by
    rw [div_sub_div _ _ h1 h2]; simp only [map_mul, map_sub]
  rw [e, rat_func_transform_div _ _ (mul_ne_zero wed_100 polynomial_span_condition_holds), rat_func_transform_div _ _ wed_100, rat_func_transform_div _ _ polynomial_span_condition_holds]
  simp only [derivative_mul, map_sub, map_mul, map_add]
  field_simp
  ring

theorem exists_monic_denominator_sum_proper {ι : Type*} (s : Finset ι) (h : ι → RatFunc K)
    (hh : ∀ i ∈ s, ∃ u v : K[X], v.Monic ∧ u.degree < v.degree ∧
      h i = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v) :
    ∃ U B : K[X], B.Monic ∧ U.degree < B.degree ∧
      ∑ i ∈ s, h i = algebraMap K[X] (RatFunc K) U / algebraMap K[X] (RatFunc K) B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, monic_one, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨U, B, hB, h_loc_2730, hs⟩ := ih (fun i hi => hh i (Finset.mem_insert_of_mem hi))
    obtain ⟨u, v, wed_100, huv, hi⟩ := hh a (Finset.mem_insert_self a s)
    refine ⟨u * B + U * v, v * B, wed_100.mul hB, ?_, ?_⟩
    · have hB0 : B.degree ≠ ⊥ := degree_ne_bot.2 hB.ne_zero
      have height_cons_one_le_sum : v.degree ≠ ⊥ := degree_ne_bot.2 wed_100.ne_zero
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right hB0 huv
      · rw [degree_mul, degree_mul, add_comm v.degree]; exact WithBot.add_lt_add_right height_cons_one_le_sum h_loc_2730
    · rw [Finset.sum_insert ha, hs, hi, div_add_div _ _ (RatFunc.algebraMap_ne_zero wed_100.ne_zero)
        (RatFunc.algebraMap_ne_zero hB.ne_zero)]
      simp only [map_mul, map_add]
      ring

theorem monic_eq_of_cross_derivative_eq {P Q : K[X]} [CharZero K] (hP : P.Monic) (hQ : Q.Monic)
    (h : derivative P * Q = P * derivative Q) : P = Q := by
  have exists_weighted_homogeneous_monic_relation : P.natDegree = Q.natDegree := by
    rcases Nat.eq_zero_or_pos (P.natDegree + Q.natDegree) with h0 | h0
    · omega
    · have t := wronskian_coefficient (monic_top_coefficient hP) (monic_top_coefficient hQ) (D := P.natDegree + Q.natDegree - 1) (by omega)
      rw [h, sub_self] at t
      have := eq_zero_of_zero_coeff_condition t
      simp only [mul_one, sub_eq_zero, Nat.cast_inj] at this
      exact this
  by_contra eva_108
  have hW : P - Q ≠ 0 := sub_ne_zero.2 eva_108
  have hlt : (P - Q).degree < P.degree :=
    degree_sub_lt_left (by rw [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree hQ.ne_zero, exists_weighted_homogeneous_monic_relation])
      hP.ne_zero (by rw [hP.leadingCoeff, hQ.leadingCoeff])
  have hj : (P - Q).natDegree < Q.natDegree := by
    rw [← exists_weighted_homogeneous_monic_relation]; exact natDegree_lt_natDegree hW hlt
  have mem_103 : nat_degree_le_and_coeff_eq (P - Q) (P - Q).natDegree (P - Q).leadingCoeff := ⟨le_rfl, rfl⟩
  have t := wronskian_coefficient mem_103 (monic_top_coefficient hQ) (D := (P - Q).natDegree + Q.natDegree - 1)
    (by omega)
  have e : derivative (P - Q) * Q - (P - Q) * derivative Q = 0 := by
    rw [derivative_sub]; linear_combination h
  rw [e] at t
  have := eq_zero_of_zero_coeff_condition t
  rw [mul_one, mul_eq_zero, sub_eq_zero, Nat.cast_inj] at this
  rcases this with h1 | h1
  · omega
  · exact hW (leadingCoeff_eq_zero.1 h1)


section FixedPairDecomposition

variable {characteristic_locus : Type} [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus]

theorem finite_of_finite_affine_subgroup (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] :
    (marked_points l C).Finite :=
  Set.Finite.subset (@Set.toFinite _ (C : Set (MarkedLabel l).toAffine.Point) (inferInstanceAs (Finite C)))
    Set.sdiff_subset

theorem proper_fraction_of_pole_sum (a b c : characteristic_locus) : ∃ u v : characteristic_locus[X], v.Monic ∧ u.degree < v.degree ∧
    algebraMap characteristic_locus (RatFunc characteristic_locus) a / (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) b) +
      2 * algebraMap characteristic_locus (RatFunc characteristic_locus) c / (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) b) ^ 2 =
    algebraMap characteristic_locus[X] (RatFunc characteristic_locus) u / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) v := by
  refine ⟨C a * (X - C b) + C (2 * c), (X - C b) ^ 2, (monic_X_sub_C b).pow 2, ?_, ?_⟩
  · have h1 : (C a * (X - C b) + C (2 * c)).degree ≤ 1 := by compute_degree
    refine h1.trans_lt ?_
    rw [degree_pow, degree_X_sub_C]
    decide
  · have eva_108 : (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) b) ≠ 0 := by
      rw [← RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← map_sub]
      exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero b)
    simp only [map_add, map_mul, map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_ofNat]
    field_simp

theorem rational_function_quotient_identity (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] :
    ∃ U B : characteristic_locus[X], B.Monic ∧ U.degree < B.degree ∧
      complex_vector_action l C = algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (X * B + U) / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) B := by
  obtain ⟨U, B, hB, h_loc_2730, hs⟩ := exists_monic_denominator_sum_proper (finite_of_finite_affine_subgroup l C).toFinset
    (fun T => algebraMap characteristic_locus (RatFunc characteristic_locus) ((derivative (f l)).eval (definable_exists_of_reindexing T)) /
        (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) (definable_exists_of_reindexing T)) +
      2 * algebraMap characteristic_locus (RatFunc characteristic_locus) ((f l).eval (definable_exists_of_reindexing T)) /
        (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) (definable_exists_of_reindexing T)) ^ 2) (fun T _ => proper_fraction_of_pole_sum _ _ _)
  refine ⟨U, B, hB, h_loc_2730, ?_⟩
  rw [complex_vector_action, finsum_mem_eq_finite_toFinset_sum _ (finite_of_finite_affine_subgroup l C), hs, map_add, map_mul,
    RatFunc.algebraMap_X, add_div, mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hB.ne_zero)]

theorem nat_degree_eq_subgroup_card (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] : (polynomial_ideal_point_set_condition l C).Monic := by
  rw [polynomial_ideal_point_set_condition, finprod_mem_eq_finite_toFinset_prod _ (finite_of_finite_affine_subgroup l C)]
  exact monic_prod_of_monic _ _ (fun T _ => monic_X_sub_C _)

theorem torsion_product_formula (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] (t : characteristic_locus) :
    (polynomial_ideal_point_set_condition l C).eval t = 0 ↔ ∃ T ∈ marked_points l C, t = definable_exists_of_reindexing T := by
  rw [polynomial_ideal_point_set_condition, finprod_mem_eq_finite_toFinset_prod _ (finite_of_finite_affine_subgroup l C), eval_prod,
    Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem cubic_coefficient_condition (l : characteristic_locus) : nat_degree_le_and_coeff_eq (f l) 3 1 := by
  have h1 : nat_degree_le_and_coeff_eq (X - 1 : characteristic_locus[X]) 1 1 :=
    coefficient_condition_congr (polynomial_coefficient_sub coefficient_indeterminate (coefficient_zero_of_degree_lt (p := (1 : characteristic_locus[X])) (by simp))) rfl (by ring)
  have h2 : nat_degree_le_and_coeff_eq (X - C l) 1 1 := coefficient_condition_congr (polynomial_coefficient_sub coefficient_indeterminate (coefficient_zero_of_degree_lt (by simp))) rfl (by ring)
  exact coefficient_condition_congr (top_mul_1 (top_mul_1 coefficient_indeterminate h1) h2) rfl (by ring)

theorem squarefree_of_ne_zero_ne_one {l : characteristic_locus} (hlo_200 : l ≠ 0) (level_ne_one : l ≠ 1) : Squarefree (f l) := by
  have e : f l = (X - C 0) * (X - C 1) * (X - C l) := by simp [f]
  rw [e]
  refine Separable.squarefree ((separable_X_sub_C.mul separable_X_sub_C ?_).mul separable_X_sub_C ?_)
  · exact isCoprime_X_sub_C_of_isUnit_sub (by norm_num : (0 : characteristic_locus) - 1 ≠ 0).isUnit
  · exact IsCoprime.mul_left
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Ne.symm hlo_200)).isUnit)
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Ne.symm level_ne_one)).isUnit)

theorem submodule_exponent_ne_zero (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] :
    (valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.card_pos (α := C)).ne'

end FixedPairDecomposition

theorem polynomial_differential_identity_impossible [CharZero K] {f A B : K[X]} (c : K) (hf : Squarefree f) (hcop : IsCoprime A B)
    (hA : 0 < A.natDegree)
    (h : f * (derivative A * B - A * derivative B) ^ 2 = A ^ 2 * (A + C c * B) * B) : False := by
  have h_ne_zero_861 : A ≠ 0 := by rintro rfl; simp at hA
  have h_loc_504 : ¬ IsUnit A := fun hu => by
    rw [natDegree_eq_zero_of_isUnit hu] at hA; exact lt_irrefl 0 hA
  obtain ⟨π, hπ, h_mem_2018⟩ := WfDvdMonoid.exists_irreducible_factor h_loc_504 h_ne_zero_861
  obtain ⟨k, u, hu, h_loc_2316⟩ := WfDvdMonoid.max_power_factor h_ne_zero_861 hπ
  have h_loc_10901 : ¬ π ∣ B := fun hB => hπ.not_isUnit (hcop.isUnit_of_dvd' h_mem_2018 hB)
  have hp : Prime π := hπ.prime
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    rcases k with _ | j
    · exfalso; rw [pow_zero, one_mul] at h_loc_2316; exact hu (h_loc_2316 ▸ h_mem_2018)
    · exact ⟨j, rfl⟩
  set w := C ((j : K) + 1) * derivative π * u * B + π * (derivative u * B - u * derivative B)
    with hw
  have hW : derivative A * B - A * derivative B = π ^ j * w := by
    rw [h_loc_2316, hw]
    simp only [derivative_mul, derivative_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have h_loc_19231 : ¬ π ∣ w := by
    intro hd
    have h1 : π ∣ C ((j : K) + 1) * derivative π * u * B := by
      have := dvd_sub hd (dvd_mul_right π (derivative u * B - u * derivative B))
      rwa [hw, add_sub_cancel_right] at this
    have uniformizer_ne_zero_1 : 0 < π.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hπ)
    rcases hp.dvd_or_dvd h1 with h1 | h1
    · rcases hp.dvd_or_dvd h1 with h1 | h1
      · rcases hp.dvd_or_dvd h1 with h1 | h1
        · have hu1 : IsUnit (C ((j : K) + 1)) := isUnit_C.2 (Ne.isUnit (Nat.cast_add_one_ne_zero j))
          exact hπ.not_isUnit (isUnit_of_dvd_unit h1 hu1)
        · have has_matrix_derivative_at_ratio : derivative π ≠ 0 := fun h0 => by
            rw [derivative_eq_zero.1 h0] at uniformizer_ne_zero_1; exact lt_irrefl 0 uniformizer_ne_zero_1
          have := natDegree_le_of_dvd h1 has_matrix_derivative_at_ratio
          have := natDegree_derivative_le π
          omega
      · exact hu h1
    · exact h_loc_10901 h1
  rw [hW] at h
  have h' : π ^ (2 * j) * (f * w ^ 2) = π ^ (2 * j) * (π ^ 2 * (u ^ 2 * (A + C c * B) * B)) := by
    linear_combination h + (A + π ^ (j + 1) * u) * (A + C c * B) * B * h_loc_2316
  have h2 := mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) h'
  have h_loc_23918 : IsCoprime (π ^ 2) (w ^ 2) := ((hπ.coprime_iff_not_dvd).2 h_loc_19231).pow
  have hf2 : π ^ 2 ∣ f := h_loc_23918.dvd_of_dvd_mul_right ⟨_, h2⟩
  exact hπ.not_isUnit (hf π (by rw [← sq]; exact hf2))

theorem polynomial_jacobian_of_rational_field (h_arg_13183 : weierstrass_field_condition_3) : polynomial_jacobian_condition_1 := by
  intro characteristic_locus _ _ _ l hlo_200 level_ne_one C _ hD
  have hQR : Q l C ^ 3 = R l C ^ 2 := by
    simp [real_regularity_at, weierstrass_coordinates_1, weierstrass_index_2, has_deriv_at_matrix_subst] at hD
    linear_combination hD
  have hn := submodule_exponent_ne_zero l C
  obtain ⟨r, hQ, hR⟩ : ∃ r : characteristic_locus, Q l C = r ^ 2 ∧ R l C = r ^ 3 := by
    by_cases hq : Q l C = 0
    · refine ⟨0, by simp [hq], ?_⟩
      have : R l C ^ 2 = 0 := by rw [← hQR, hq]; ring
      simpa using this
    · refine ⟨R l C / Q l C, ?_, ?_⟩
      · field_simp
        linear_combination hQR
      · field_simp
        linear_combination R l C * hQR
  obtain ⟨e, he⟩ : ∃ e : characteristic_locus, e = (valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) * r - exists_adjoin_generator_smul_sq l / 3 := ⟨_, rfl⟩
  obtain ⟨e2, intertwine_transformed_operator⟩ : ∃ e2 : characteristic_locus, e2 = -(exists_adjoin_generator_smul_sq l / 3) - 2 * (valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) * r := ⟨_, rfl⟩
  have h_loc_7783 : 9 * (valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) ^ 2 * Q l C = exists_adjoin_generator_smul_sq l ^ 2 - 3 * (l - 5 * affine_height_le_of_pullback_vanishes l C) := by
    unfold Q; field_simp
  have h_loc_13445 : 2 * (valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) ^ 3 * R l C =
      2 * exists_adjoin_generator_smul_sq l ^ 3 / 27 - exists_adjoin_generator_smul_sq l * (l - 5 * affine_height_le_of_pullback_vanishes l C) / 3 + (-4 * exists_adjoin_generator_smul_sq l * affine_height_le_of_pullback_vanishes l C - 7 * homogeneous_quotient_span_eq_iff l C) := by
    unfold R; field_simp
  have c1 : l - 5 * affine_height_le_of_pullback_vanishes l C = e ^ 2 + 2 * e * e2 := by
    rw [he, intertwine_transformed_operator]; linear_combination (1 / 3 : characteristic_locus) * h_loc_7783 - 3 * (valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) ^ 2 * hQ
  have c0 : -4 * exists_adjoin_generator_smul_sq l * affine_height_le_of_pullback_vanishes l C - 7 * homogeneous_quotient_span_eq_iff l C = -(e ^ 2 * e2) := by
    have := c1
    rw [he, intertwine_transformed_operator] at this ⊢
    linear_combination -h_loc_13445 + 2 * (valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) ^ 3 * hR + (exists_adjoin_generator_smul_sq l / 3) * this
  have c2 : exists_adjoin_generator_smul_sq l = -(2 * e + e2) := by rw [he, intertwine_transformed_operator]; ring
  have hg : g l C = (X - Polynomial.C e) ^ 2 * (X - Polynomial.C e2) := by
    rw [g, c0, c1, c2]
    simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
    ring
  obtain ⟨U, B, hB, h_loc_2730, hX⟩ := rational_function_quotient_identity l C
  have h2 := h_arg_13183 characteristic_locus l hlo_200 level_ne_one C
  rw [hg] at h2
  simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C] at h2
  set A := X * B + U - Polynomial.C e * B with hA
  have hB0 := hB.ne_zero
  have h_loc_5107 : A.natDegree = B.natDegree + 1 := by
    have hXB : (X * B).natDegree = B.natDegree + 1 := by
      exact natDegree_X_mul hB0
    have hei_109 : (U - Polynomial.C e * B).natDegree < (X * B).natDegree := by
      rw [hXB]
      have := natDegree_le_natDegree h_loc_2730.le
      have := natDegree_C_mul_le e B
      have := natDegree_sub_le U (Polynomial.C e * B)
      omega
    rw [show A = X * B + (U - Polynomial.C e * B) by rw [hA]; ring,
      natDegree_add_eq_left_of_natDegree_lt hei_109, hXB]
  have h_ne_zero_861 : A ≠ 0 := by intro h0; rw [h0] at h_loc_5107; simp at h_loc_5107
  obtain ⟨A1, hA1⟩ := gcd_dvd_left A B
  obtain ⟨vector_submodule_of_matrix, hB1⟩ := gcd_dvd_right A B
  have h_loc_13028 := isCoprime_div_gcd_div_gcd (p := A) hB0
  have hne_106 : gcd A B ≠ 0 := gcd_ne_zero_of_right hB0
  generalize gcd A B = G at hA1 hB1 h_loc_13028 hne_106
  have hcop : IsCoprime A1 vector_submodule_of_matrix := by
    rw [hA1, hB1, mul_div_cancel_left₀ _ hne_106, mul_div_cancel_left₀ _ hne_106] at h_loc_13028
    exact h_loc_13028
  have h_ne_zero_77 : A1 ≠ 0 := by rintro rfl; rw [mul_zero] at hA1; exact h_ne_zero_861 hA1
  have h_ne_zero_141 : vector_submodule_of_matrix ≠ 0 := by rintro rfl; rw [mul_zero] at hB1; exact hB0 hB1
  have h_loc_18111 : A1.natDegree = vector_submodule_of_matrix.natDegree + 1 := by
    rw [hA1, natDegree_mul hne_106 h_ne_zero_77] at h_loc_5107
    rw [hB1, natDegree_mul hne_106 h_ne_zero_141] at h_loc_5107
    omega
  have h_loc_24704 : complex_vector_action l C = algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (A1 + Polynomial.C e * vector_submodule_of_matrix) /
      algebraMap characteristic_locus[X] (RatFunc characteristic_locus) vector_submodule_of_matrix := by
    rw [hX, show X * B + U = G * (A1 + Polynomial.C e * vector_submodule_of_matrix) by
        linear_combination hA1 - hA + Polynomial.C e * hB1,
      hB1, map_mul, map_mul, mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero hne_106)]
  rw [h_loc_24704, rat_func_transform_div _ _ h_ne_zero_141] at h2
  have h_loc_20682 := RatFunc.algebraMap_ne_zero h_ne_zero_141
  refine polynomial_differential_identity_impossible (e - e2) (squarefree_of_ne_zero_ne_one hlo_200 level_ne_one) hcop (by omega) ?_
  apply RatFunc.algebraMap_injective characteristic_locus
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add] at h2
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C] at h2 ⊢
  field_simp at h2
  linear_combination h2

theorem polynomial_coefficient_sq {p : K[X]} {a : ℕ} {α : K} (h : nat_degree_le_and_coeff_eq p a α) : nat_degree_le_and_coeff_eq (p ^ 2) (a + a) (α * α) := by
  rw [sq]; exact top_mul_1 h h

theorem compare_weierstrass_differential_solutions (f N B N' B' : K[X]) (a c1 c0 : K)
    (decode_assignment : f * (derivative N * B - N * derivative B) ^ 2 =
      (N ^ 3 + C a * N ^ 2 * B + C c1 * N * B ^ 2 + C c0 * B ^ 3) * B)
    (E2 : f * (derivative N' * B' - N' * derivative B') ^ 2 =
      (N' ^ 3 + C a * N' ^ 2 * B' + C c1 * N' * B' ^ 2 + C c0 * B' ^ 3) * B') :
    f * (derivative (N * B' - N' * B) * (B * B') - (N * B' - N' * B) * derivative (B * B')) *
        ((derivative N * B - N * derivative B) * B' ^ 2 +
          (derivative N' * B' - N' * derivative B') * B ^ 2) =
      (N * B' - N' * B) * (N ^ 2 * B' ^ 2 + N * N' * (B * B') + N' ^ 2 * B ^ 2 +
        C a * (N * B' + N' * B) * (B * B') + C c1 * (B * B') ^ 2) * (B * B') := by
  simp only [derivative_mul, derivative_sub]
  linear_combination B' ^ 4 * decode_assignment - B ^ 4 * E2

section polynomial_differential_condition_18

variable {characteristic_locus : Type} [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus]

theorem rational_function_coordinate_identity (h_arg_13183 : weierstrass_field_condition_3) (l : characteristic_locus) (hlo_200 : l ≠ 0) (level_ne_one : l ≠ 1)
    (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] {U B : characteristic_locus[X]} (hB : B.Monic)
    (hX : complex_vector_action l C = algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (X * B + U) / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) B) :
    f l * (derivative (X * B + U) * B - (X * B + U) * derivative B) ^ 2 =
      ((X * B + U) ^ 3 + Polynomial.C (exists_adjoin_generator_smul_sq l) * (X * B + U) ^ 2 * B +
        Polynomial.C (l - 5 * affine_height_le_of_pullback_vanishes l C) * (X * B + U) * B ^ 2 +
        Polynomial.C (-4 * exists_adjoin_generator_smul_sq l * affine_height_le_of_pullback_vanishes l C - 7 * homogeneous_quotient_span_eq_iff l C) * B ^ 3) * B := by
  have h := h_arg_13183 characteristic_locus l hlo_200 level_ne_one C
  rw [hX, rat_func_transform_div _ _ hB.ne_zero, g] at h
  have hB' := RatFunc.algebraMap_ne_zero hB.ne_zero
  apply RatFunc.algebraMap_injective characteristic_locus
  simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C] at h
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C] at h ⊢
  field_simp at h
  linear_combination h

theorem le_of_ideal_point_eq {l : characteristic_locus} (C C' : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] [Finite C']
    (h : polynomial_ideal_point_set_condition l C = polynomial_ideal_point_set_condition l C') : C ≤ C' := by
  intro T hT
  by_cases h0 : T = 0
  · rw [h0]; exact C'.zero_mem
  obtain ⟨T', ⟨h_loc_5998, hlo_132⟩, hx⟩ := (torsion_product_formula l C' (definable_exists_of_reindexing T)).1
    (by rw [← h]; exact (torsion_product_formula l C (definable_exists_of_reindexing T)).2 ⟨T, ⟨hT, h0⟩, rfl⟩)
  cases T with
  | zero => exact absurd rfl h0
  | some x y hxy =>
    cases T' with
    | zero => exact absurd (Set.mem_singleton_iff.2 rfl) hlo_132
    | some x' y' hxy' =>
      simp only [definable_exists_of_reindexing] at hx
      subst hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hxy.1 hxy'.1 rfl with hy | hy
      · subst hy; exact h_loc_5998
      · subst hy
        have := C'.neg_mem h_loc_5998
        rwa [WeierstrassCurve.Affine.Point.neg_some] at this

theorem polynomial_differential_of_rat_func (h_arg_3668 : weierstrass_field_condition_9) (h_arg_13183 : weierstrass_field_condition_3) (h_arg_2777 : weierstrass_arithmetic_condition_20) : polynomial_differential_condition_18 := by
  intro characteristic_locus _ _ _ l hlo_200 level_ne_one C C' _ _ hn wed_100
  have hP : P l C = P l C' := by simpa [has_deriv_at_matrix_subst] using congrFun wed_100 2
  have hQ : Q l C = Q l C' := by simpa [has_deriv_at_matrix_subst] using congrFun wed_100 3
  have hR : R l C = R l C' := by simpa [has_deriv_at_matrix_subst] using congrFun wed_100 4
  have form_nonneg_of_mem := submodule_exponent_ne_zero l C
  have h_loc_4055 := submodule_exponent_ne_zero l C'
  have mem_base_of_mem_dvr_localizations : affine_height_le_of_pullback_vanishes l C = affine_height_le_of_pullback_vanishes l C' := by
    unfold Q at hQ; rw [hn] at hQ
    have := (div_left_inj' (mul_ne_zero (by norm_num) (pow_ne_zero _ h_loc_4055))).1 hQ
    linear_combination this / 15
  have height_pair_one : homogeneous_quotient_span_eq_iff l C = homogeneous_quotient_span_eq_iff l C' := by
    unfold R at hR; rw [hn, mem_base_of_mem_dvr_localizations] at hR
    have := (div_left_inj' (mul_ne_zero (by norm_num) (pow_ne_zero _ h_loc_4055))).1 hR
    linear_combination -this / 7
  have hp : p l C = p l C' := by unfold P at hP; linear_combination hP
  obtain ⟨U, B, hB, h_loc_2730, hX⟩ := rational_function_quotient_identity l C
  obtain ⟨U', B', hB', h_loc_4872, hX'⟩ := rational_function_quotient_identity l C'
  have decode_assignment := rational_function_coordinate_identity h_arg_13183 l hlo_200 level_ne_one C hB hX
  have E2 := rational_function_coordinate_identity h_arg_13183 l hlo_200 level_ne_one C' hB' hX'
  rw [← mem_base_of_mem_dvr_localizations, ← height_pair_one] at E2
  have local_valuation_transfer_of_variable_family := compare_weierstrass_differential_solutions _ _ _ _ _ _ _ _ decode_assignment E2
  have h_loc_12064 : complex_vector_action l C = complex_vector_action l C' := by
    by_contra eva_108
    set W := (X * B + U) * B' - (X * B' + U') * B with h_loc_14994
    have h_ne_zero_699 : W ≠ 0 := by
      intro h0; apply eva_108
      rw [hX, hX', div_eq_div_iff (RatFunc.algebraMap_ne_zero hB.ne_zero)
        (RatFunc.algebraMap_ne_zero hB'.ne_zero), ← map_mul, ← map_mul]
      congr 1; linear_combination h0
    have h_loc_20404 : (B * B').natDegree = B.natDegree + B'.natDegree := hB.natDegree_mul hB'
    have hj : W.natDegree < B.natDegree + B'.natDegree := by
      rw [← h_loc_20404]
      refine natDegree_lt_natDegree h_ne_zero_699 ?_
      have hW : W = U * B' - U' * B := by rw [h_loc_14994]; ring
      rw [hW]
      have hB0 : B.degree ≠ ⊥ := degree_ne_bot.2 hB.ne_zero
      have h_ne_155 : B'.degree ≠ ⊥ := degree_ne_bot.2 hB'.ne_zero
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right h_ne_155 h_loc_2730
      · rw [degree_mul, degree_mul, add_comm B.degree]; exact WithBot.add_lt_add_right hB0 h_loc_4872
    have hN : nat_degree_le_and_coeff_eq (X * B + U) (B.natDegree + 1) 1 := by
      have := natDegree_le_natDegree h_loc_2730.le
      exact coefficient_condition_congr (coefficient_condition_add (top_mul_1 coefficient_indeterminate (monic_top_coefficient hB)) (coefficient_zero_of_degree_lt (by omega))) (by omega)
        (by ring)
    have hN' : nat_degree_le_and_coeff_eq (X * B' + U') (B'.natDegree + 1) 1 := by
      have := natDegree_le_natDegree h_loc_4872.le
      exact coefficient_condition_congr (coefficient_condition_add (top_mul_1 coefficient_indeterminate (monic_top_coefficient hB')) (coefficient_zero_of_degree_lt (by omega))) (by omega)
        (by ring)
    have valuation_test_element := wronskian_coefficient hN (monic_top_coefficient hB) (D := B.natDegree + B.natDegree) (by omega)
    have h_loc_12188 := wronskian_coefficient hN' (monic_top_coefficient hB') (D := B'.natDegree + B'.natDegree) (by omega)
    have hS := coefficient_condition_add (top_mul_1 valuation_test_element (polynomial_coefficient_sq (monic_top_coefficient hB')))
      (coefficient_condition_congr (top_mul_1 h_loc_12188 (polynomial_coefficient_sq (monic_top_coefficient hB))) (add_comm _ _) rfl)
    have h_loc_18133 := top_mul_1 (monic_top_coefficient hB) (monic_top_coefficient hB')
    have h_loc_11380 : nat_degree_le_and_coeff_eq W W.natDegree W.leadingCoeff := ⟨le_rfl, rfl⟩
    have h_loc_999 := wronskian_coefficient h_loc_11380 h_loc_18133 (D := W.natDegree + (B.natDegree + B'.natDegree) - 1) (by omega)
    have hL := top_mul_1 (top_mul_1 (cubic_coefficient_condition l) h_loc_999) hS
    have hS1 := top_mul_1 (polynomial_coefficient_sq hN) (polynomial_coefficient_sq (monic_top_coefficient hB'))
    have hS2 := top_mul_1 (top_mul_1 hN hN') h_loc_18133
    have root_relations := top_mul_1 (polynomial_coefficient_sq hN') (polynomial_coefficient_sq (monic_top_coefficient hB))
    have integral_polynomial_data_1 := coefficient_condition_succ_zero (top_mul_1 (top_mul_1 (constant_coeff_condition (exists_adjoin_generator_smul_sq l))
      (coefficient_condition_add (top_mul_1 hN (monic_top_coefficient hB')) (coefficient_condition_congr (top_mul_1 hN' (monic_top_coefficient hB)) (by omega) rfl)))
      h_loc_18133)
    have polynomial_field_data := coefficient_condition_succ_zero (coefficient_condition_succ_zero (top_mul_1 (constant_coeff_condition (l - 5 * affine_height_le_of_pullback_vanishes l C)) (polynomial_coefficient_sq h_loc_18133)))
    have hSig := coefficient_condition_add (coefficient_condition_add (coefficient_condition_add (coefficient_condition_add hS1 (coefficient_condition_congr hS2 (by omega) rfl))
      (coefficient_condition_congr root_relations (by omega) rfl)) (coefficient_condition_congr integral_polynomial_data_1 (by omega) rfl)) (coefficient_condition_congr polynomial_field_data (by omega) rfl)
    have h_loc_7742 := top_mul_1 (top_mul_1 h_loc_11380 hSig) h_loc_18133
    rw [← local_valuation_transfer_of_variable_family] at h_loc_7742
    have hc := h_loc_7742.2.symm.trans (coefficient_condition_congr hL (by omega) rfl).2
    have hlc : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h_ne_zero_699
    have hcast : ((2 * W.natDegree : ℕ) : characteristic_locus) = ((2 * (B.natDegree + B'.natDegree) + 3 : ℕ) : characteristic_locus) := by
      push_cast at hc ⊢
      apply mul_left_cancel₀ hlc
      linear_combination -hc
    have := Nat.cast_injective hcast
    omega
  have hM : M l (CompatibleLieEmbedding l C - CompatibleLieEmbedding l C') = 0 := by
    have h1 := h_arg_3668 characteristic_locus l C
    have h2 := h_arg_3668 characteristic_locus l C'
    have h_loc_10002 : weighted_pair_height l C = weighted_pair_height l C' := by unfold weighted_pair_height; rw [h_loc_12064, hn]
    rw [h_loc_10002, h2, hp] at h1
    unfold M at h1 ⊢
    rw [rat_func_transform_sub]
    linear_combination h1
  have hL := (h_arg_2777 characteristic_locus l hlo_200 level_ne_one (CompatibleLieEmbedding l C - CompatibleLieEmbedding l C') 0 0 (by simp [hM])).1
  rw [sub_eq_zero] at hL
  have hnR : ((valuation_pow_degree_le_of_total_degree_le l C' : ℕ) : RatFunc characteristic_locus) ≠ 0 := by
    rw [← map_natCast (algebraMap characteristic_locus (RatFunc characteristic_locus))]
    exact (_root_.map_ne_zero _).2 h_loc_4055
  have hD0 := RatFunc.algebraMap_ne_zero (nat_degree_eq_subgroup_card l C).ne_zero
  have h_loc_7325 := RatFunc.algebraMap_ne_zero (nat_degree_eq_subgroup_card l C').ne_zero
  unfold CompatibleLieEmbedding at hL
  rw [hn, div_eq_div_iff (mul_ne_zero hnR hD0) (mul_ne_zero hnR h_loc_7325)] at hL
  have h_loc_18223 : derivative (polynomial_ideal_point_set_condition l C) * polynomial_ideal_point_set_condition l C' = polynomial_ideal_point_set_condition l C * derivative (polynomial_ideal_point_set_condition l C') := by
    apply RatFunc.algebraMap_injective characteristic_locus
    rw [map_mul, map_mul]
    apply mul_left_cancel₀ hnR
    linear_combination hL
  have h_loc_1639 := monic_eq_of_cross_derivative_eq (nat_degree_eq_subgroup_card l C) (nat_degree_eq_subgroup_card l C') h_loc_18223
  exact le_antisymm (le_of_ideal_point_eq C C' h_loc_1639) (le_of_ideal_point_eq C' C h_loc_1639.symm)

end polynomial_differential_condition_18

theorem field_condition_of_rat_func (h_arg_13183 : weierstrass_field_condition_3) : weierstrass_field_criterion := by
  intro characteristic_locus _ _ _ l hlo_200 level_ne_one C _
  refine ⟨?_, polynomial_jacobian_of_rational_field h_arg_13183 characteristic_locus l hlo_200 level_ne_one C⟩
  have h1 : l - 1 ≠ 0 := sub_ne_zero.2 level_ne_one
  simp [tendsto_inv_pow_at_top_zero, weierstrass_coordinates, weierstrass_index_1, has_deriv_at_matrix_subst, a]
  field_simp
  ring

end

end residue_matrix_condition_6.V.WeierstrassPolynomial_1

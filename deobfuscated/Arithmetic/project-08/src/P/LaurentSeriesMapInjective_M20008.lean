module

public import P.WeierstrassTransform_M74803
public import P.WeierstrassTransformAdd_M72467

@[expose] public section

namespace Corollaries_1

open scoped PowerSeries Polynomial

variable {K : Type} [Field K]

private noncomputable def coefficient_derivation (K : Type) [Field K] (P : K⟦X⟧[X]) : K⟦X⟧[X] :=
  PolynomialModule.equivPolynomialSelf ((PowerSeries.derivative (R := K)).mapCoeffs P)

private theorem coeff_coefficient_derivation (P : K⟦X⟧[X]) (n : ℕ) :
    (coefficient_derivation K P).coeff n = PowerSeries.derivative (R := K) (P.coeff n) :=
  rfl

private theorem coefficient_derivation_add (P Q : K⟦X⟧[X]) :
    coefficient_derivation K (P + Q) = coefficient_derivation K P + coefficient_derivation K Q := by
  ext n
  simp only [Polynomial.coeff_add, coeff_coefficient_derivation, map_add]

private theorem coefficient_derivation_sub (P Q : K⟦X⟧[X]) :
    coefficient_derivation K (P - Q) = coefficient_derivation K P - coefficient_derivation K Q := by
  ext n
  simp only [Polynomial.coeff_sub, coeff_coefficient_derivation, map_sub]

private theorem coefficient_derivation_mul (P Q : K⟦X⟧[X]) :
    coefficient_derivation K (P * Q) = P * coefficient_derivation K Q + Q * coefficient_derivation K P := by
  simp only [coefficient_derivation, Derivation.leibniz, map_add, LinearEquiv.map_smul, smul_eq_mul]

private theorem coefficient_derivation_constant (a : K⟦X⟧) :
    coefficient_derivation K (Polynomial.C a) = Polynomial.C (PowerSeries.derivative (R := K) a) := by
  ext n
  rw [coeff_coefficient_derivation, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

private theorem coefficient_derivation_variable : coefficient_derivation K (Polynomial.X : K⟦X⟧[X]) = 0 := by
  ext n
  rw [coeff_coefficient_derivation, Polynomial.coeff_X]
  split_ifs <;> simp

private theorem coefficient_derivation_derivative (P : K⟦X⟧[X]) :
    coefficient_derivation K (Polynomial.derivative P) =
      Polynomial.derivative (coefficient_derivation K P) := by
  ext n
  rw [coeff_coefficient_derivation, Polynomial.coeff_derivative, Polynomial.coeff_derivative,
    coeff_coefficient_derivation]
  have h : ((n : K⟦X⟧) + 1) = ((n + 1 : ℕ) : K⟦X⟧) := by push_cast; ring
  rw [h, Derivation.leibniz, Derivation.map_natCast, smul_zero, zero_add, smul_eq_mul, mul_comm]

private noncomputable def map_laurent_series_1 (K : Type) [Field K] :
    K⟦X⟧[X] →+* RatFunc (LaurentSeries K) :=
  (algebraMap (LaurentSeries K)[X] (RatFunc (LaurentSeries K))).comp
    (Polynomial.mapRingHom (HahnSeries.ofPowerSeries ℤ K))

private theorem laurent_series_map_injective : Function.Injective (map_laurent_series_1 K) :=
  (IsFractionRing.injective (LaurentSeries K)[X] (RatFunc (LaurentSeries K))).comp
    (Polynomial.map_injective _ HahnSeries.ofPowerSeries_injective)

private theorem map_laurent_series_ne_zero {P : K⟦X⟧[X]} (hP : P ≠ 0) : map_laurent_series_1 K P ≠ 0 := by
  rw [Ne, ← map_zero (map_laurent_series_1 K)]
  exact fun h => hP (laurent_series_map_injective h)

private theorem map_laurent_series_x : map_laurent_series_1 K Polynomial.X = RatFunc.X := by
  simp [map_laurent_series_1, RatFunc.algebraMap_X]

private theorem laurent_map_constant (a : K⟦X⟧) :
    map_laurent_series_1 K (Polynomial.C a) = RatFunc.C (HahnSeries.ofPowerSeries ℤ K a) := by
  simp [map_laurent_series_1, RatFunc.algebraMap_C]

private theorem laurent_derivative_quotient (n q : K⟦X⟧[X]) (hq : q ≠ 0) :
    weierstrass_transform (map_laurent_series_1 K n / map_laurent_series_1 K q) =
      map_laurent_series_1 K (Polynomial.derivative n * q - n * Polynomial.derivative q) /
        map_laurent_series_1 K q ^ 2 := by
  have hq' : q.map (HahnSeries.ofPowerSeries ℤ K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff HahnSeries.ofPowerSeries_injective).mpr hq
  have h := rat_function_derivative_quotient (n.map (HahnSeries.ofPowerSeries ℤ K))
    (q.map (HahnSeries.ofPowerSeries ℤ K)) hq'
  simp only [Polynomial.derivative_map] at h
  simp only [map_laurent_series_1, RingHom.comp_apply, Polynomial.coe_mapRingHom, map_sub, map_mul]
  exact h

private theorem sum_div_eq_div_prod {F : Type} [Field F] (s : Finset ℕ) (u v : ℕ → F)
    (wed_100 : ∀ k ∈ s, v k ≠ 0) :
    ∑ k ∈ s, u k / v k = (∑ k ∈ s, u k * ∏ j ∈ s.erase k, v j) / ∏ k ∈ s, v k := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hP : ∏ j ∈ s.erase k, v j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => wed_100 j (Finset.mem_of_mem_erase hj)
  rw [← Finset.mul_prod_erase s v hk, mul_div_mul_right _ _ hP]

private noncomputable def series_root_polynomial (p : ℕ) (x : ℕ → K⟦X⟧) : K⟦X⟧[X] :=
  ∏ k ∈ Finset.Ico 1 p, (Polynomial.X - Polynomial.C (x k)) ^ 2

private noncomputable def series_auxiliary_polynomial (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) : K⟦X⟧[X] :=
  ∑ k ∈ Finset.Ico 1 p,
    (Polynomial.C (3 * x k ^ 2 + A) * (Polynomial.X - Polynomial.C (x k)) +
        Polynomial.C (2 * (x k ^ 3 + A * x k + B))) *
      ∏ j ∈ (Finset.Ico 1 p).erase k, (Polynomial.X - Polynomial.C (x j)) ^ 2

private theorem map_isogeny_polynomial (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) :
    map_laurent_series_1 K (Polynomial.X * series_root_polynomial p x + series_auxiliary_polynomial A B p x) /
        map_laurent_series_1 K (series_root_polynomial p x) =
      weierstrass_rational_function (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) := by
  have he : ∀ k, map_laurent_series_1 K (Polynomial.X - Polynomial.C (x k)) =
      RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k)) := by
    intro k
    rw [map_sub, map_laurent_series_x, laurent_map_constant]
  have eva_108 : ∀ k, RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k)) ≠ 0 := by
    intro k
    rw [← he]
    exact map_laurent_series_ne_zero (Polynomial.X_sub_C_ne_zero _)
  have hQ : map_laurent_series_1 K (series_root_polynomial p x) ≠ 0 := by
    rw [series_root_polynomial, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by rw [map_pow, he]; exact pow_ne_zero 2 (eva_108 k)
  unfold weierstrass_rational_function
  rw [map_add, add_div, map_mul, mul_div_assoc, div_self hQ, mul_one, map_laurent_series_x]
  congr 1
  have h_loc_5629 : ∀ k ∈ Finset.Ico 1 p,
      RatFunc.C (3 * HahnSeries.ofPowerSeries ℤ K (x k) ^ 2 + HahnSeries.ofPowerSeries ℤ K A) /
          (RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k))) +
        2 * RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k) ^ 3 +
            HahnSeries.ofPowerSeries ℤ K A * HahnSeries.ofPowerSeries ℤ K (x k) +
              HahnSeries.ofPowerSeries ℤ K B) /
          (RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k))) ^ 2 =
      map_laurent_series_1 K (Polynomial.C (3 * x k ^ 2 + A) * (Polynomial.X - Polynomial.C (x k)) +
          Polynomial.C (2 * (x k ^ 3 + A * x k + B))) /
        map_laurent_series_1 K ((Polynomial.X - Polynomial.C (x k)) ^ 2) := by
    intro k _
    have h1 := eva_108 k
    simp only [map_add, map_mul, map_pow, map_sub, laurent_map_constant, map_laurent_series_x, map_ofNat] at h1 ⊢
    field_simp
  rw [Finset.sum_congr rfl h_loc_5629, sum_div_eq_div_prod _ _ _ fun k _ => map_laurent_series_ne_zero
    (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)), series_auxiliary_polynomial, series_root_polynomial, map_sum, map_prod]
  simp only [map_mul, map_prod]

private theorem monic_root_product (p : ℕ) (x : ℕ → K⟦X⟧) : (series_root_polynomial p x).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ => (Polynomial.monic_X_sub_C (x k)).pow 2

private theorem nat_degree_prod_linear_sq (s : Finset ℕ) (x : ℕ → K⟦X⟧) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (x j)) ^ 2).natDegree = 2 * s.card := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => (Polynomial.monic_X_sub_C (x k)).pow 2]
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, Finset.sum_const,
    smul_eq_mul]
  ring

private theorem isogeny_correction_degree_le (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) :
    (series_auxiliary_polynomial A B p x).natDegree ≤ 2 * (Finset.Ico 1 p).card - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  have hc := Finset.card_erase_of_mem hk
  have hpos : 0 < (Finset.Ico 1 p).card := Finset.card_pos.mpr ⟨k, hk⟩
  have h1 : (Polynomial.C (3 * x k ^ 2 + A) * (Polynomial.X - Polynomial.C (x k)) +
      Polynomial.C (2 * (x k ^ 3 + A * x k + B))).natDegree ≤ 1 := by
    compute_degree
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [nat_degree_prod_linear_sq, hc]
  omega

private theorem isogeny_wronskian_ne_zero (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) :
    Polynomial.derivative (Polynomial.X * series_root_polynomial p x + series_auxiliary_polynomial A B p x) *
        series_root_polynomial p x -
      (Polynomial.X * series_root_polynomial p x + series_auxiliary_polynomial A B p x) *
        Polynomial.derivative (series_root_polynomial p x) ≠ 0 := by
  have h_monic_17 : (series_root_polynomial p x).Monic := monic_root_product p x
  have exists_weighted_homogeneous_monic_relation : (series_root_polynomial p x).natDegree = 2 * (Finset.Ico 1 p).card :=
    nat_degree_prod_linear_sq _ x
  have htail := isogeny_correction_degree_le A B p x
  set Q := series_root_polynomial p x with hQ
  set M := series_auxiliary_polynomial A B p x with hM
  have hW : Polynomial.derivative (Polynomial.X * Q + M) * Q -
        (Polynomial.X * Q + M) * Polynomial.derivative Q =
      Q ^ 2 + (Polynomial.derivative M * Q - M * Polynomial.derivative Q) := by
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring
  rw [hW]
  intro h0
  have h1 : (Q ^ 2).coeff (2 * Q.natDegree) = 1 := by
    have h := (h_monic_17.pow 2).coeff_natDegree
    rwa [h_monic_17.natDegree_pow 2] at h
  have h2 : (Polynomial.derivative M * Q - M * Polynomial.derivative Q).coeff
      (2 * Q.natDegree) = 0 := by
    rcases Nat.eq_zero_or_pos (Finset.Ico 1 p).card with hs | hs
    · have first_period_eq : M = 0 := by
        rw [hM, series_auxiliary_polynomial, Finset.card_eq_zero.mp hs, Finset.sum_empty]
      simp [first_period_eq]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · refine Polynomial.natDegree_mul_le.trans_lt ?_
        have := Polynomial.natDegree_derivative_le M
        omega
      · refine Polynomial.natDegree_mul_le.trans_lt ?_
        have := Polynomial.natDegree_derivative_le Q
        omega
  have hc := congrArg (fun P => Polynomial.coeff P (2 * Q.natDegree)) h0
  simp only [Polynomial.coeff_add, h1, h2, add_zero, Polynomial.coeff_zero] at hc
  exact one_ne_zero hc

private theorem wronskian_polynomial_relation (A B derivative_independence local_analytic_sublevel_bound_1 : K⟦X⟧) (N Q f W M : K⟦X⟧[X])
    (hf : f = Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B)
    (h_loc_999 : W = Polynomial.derivative N * Q - N * Polynomial.derivative Q)
    (h_loc_14898 : M = coefficient_derivation K N * Q - N * coefficient_derivation K Q) (hW : W ≠ 0)
    (hP : f * W ^ 2 = Q * (N ^ 3 + Polynomial.C derivative_independence * N * Q ^ 2 + Polynomial.C local_analytic_sublevel_bound_1 * Q ^ 3)) :
    Q * (Polynomial.C (PowerSeries.derivative (R := K) derivative_independence) * N * Q ^ 2 +
        Polynomial.C (PowerSeries.derivative (R := K) local_analytic_sublevel_bound_1) * Q ^ 3) =
      (Polynomial.C (PowerSeries.derivative (R := K) A) * Polynomial.X +
          Polynomial.C (PowerSeries.derivative (R := K) B)) * W ^ 2 +
        2 * f * W * Polynomial.derivative M - Polynomial.derivative f * W * M -
          2 * f * Polynomial.derivative W * M := by
  have h1 := congrArg (coefficient_derivation K) hP
  have h2 := congrArg Polynomial.derivative hP
  subst hf h_loc_999 h_loc_14898
  apply mul_left_cancel₀ hW
  simp only [pow_two, pow_three, coefficient_derivation_add, coefficient_derivation_sub, coefficient_derivation_mul,
    coefficient_derivation_constant, coefficient_derivation_variable, coefficient_derivation_derivative, Polynomial.derivative_add,
    Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
    Polynomial.derivative_C] at h1 h2 ⊢
  linear_combination
    (-(Polynomial.derivative N * Q - N * Polynomial.derivative Q)) * h1 +
      4 * (Polynomial.derivative N * coefficient_derivation K Q -
        coefficient_derivation K N * Polynomial.derivative Q) * hP +
      (coefficient_derivation K N * Q - N * coefficient_derivation K Q) * h2

theorem rational_derivative_criterion : elliptic_polynomial_identity := by
  intro K _ _ A B p x H
  have hI := map_isogeny_polynomial A B p x
  have h_ne_zero_368 : series_root_polynomial p x ≠ 0 := (monic_root_product p x).ne_zero
  have h_ne_zero_699 := isogeny_wronskian_ne_zero A B p x
  have matrix_differential_eq : HahnSeries.ofPowerSeries ℤ K (weierstrass_a_expression A p x) =
      weierstrass_a_expression (HahnSeries.ofPowerSeries ℤ K A) p (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) := by
    simp only [weierstrass_a_expression, map_sub, map_mul, map_sum, map_add, map_pow, map_ofNat]
  have h_le_8763 : HahnSeries.ofPowerSeries ℤ K (weierstrass_ab_expression A B p x) =
      weierstrass_ab_expression (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) := by
    simp only [weierstrass_ab_expression, map_sub, map_mul, map_sum, map_add, map_pow, map_ofNat]
  set Q := series_root_polynomial p x
  set N := Polynomial.X * Q + series_auxiliary_polynomial A B p x
  set W := Polynomial.derivative N * Q - N * Polynomial.derivative Q with h_loc_999
  set f : K⟦X⟧[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B with hf
  set M := coefficient_derivation K N * Q - N * coefficient_derivation K Q with h_loc_14898
  set derivative_independence := weierstrass_a_expression A p x
  set local_analytic_sublevel_bound_1 := weierstrass_ab_expression A B p x
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    intro h
    have h3 : f.coeff 3 = 1 := by
      rw [hf]
      simp
    rw [h, Polynomial.coeff_zero] at h3
    exact zero_ne_one h3
  have h_loc_2947 : map_laurent_series_1 K f =
      weierstrass_rational_function_2 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) := by
    simp [hf, weierstrass_rational_function_2, map_laurent_series_x, laurent_map_constant]
  have has_deriv_at_radial_eval : weierstrass_transform (map_laurent_series_1 K N / map_laurent_series_1 K Q) =
      map_laurent_series_1 K W / map_laurent_series_1 K Q ^ 2 := laurent_derivative_quotient N Q h_ne_zero_368
  have hq := map_laurent_series_ne_zero h_ne_zero_368
  have hw := map_laurent_series_ne_zero h_ne_zero_699
  have hfq := map_laurent_series_ne_zero eq_zero_of_rat_mul_integral
  unfold division_sequence_condition at H
  rw [← hI, ← matrix_differential_eq, ← h_le_8763, ← h_loc_2947, has_deriv_at_radial_eval, ← laurent_map_constant, ← laurent_map_constant] at H
  have hP : f * W ^ 2 = Q * (N ^ 3 + Polynomial.C derivative_independence * N * Q ^ 2 + Polynomial.C local_analytic_sublevel_bound_1 * Q ^ 3) := by
    apply laurent_series_map_injective
    field_simp at H
    simp only [map_mul, map_add, map_pow]
    linear_combination H
  have hT := congrArg (map_laurent_series_1 K) (wronskian_polynomial_relation A B derivative_independence local_analytic_sublevel_bound_1 N Q f W M hf h_loc_999 h_loc_14898 h_ne_zero_699 hP)
  refine ⟨map_laurent_series_1 K M / map_laurent_series_1 K (f * W), ?_⟩
  have hPi := congrArg (map_laurent_series_1 K) hP
  have hd : Polynomial.derivative f = 3 * Polynomial.X ^ 2 + Polynomial.C A := by
    rw [hf, Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero]
    simp only [Nat.cast_ofNat, Nat.reduceSub, map_ofNat]
  have hf' : map_laurent_series_1 K (Polynomial.derivative f) =
      3 * RatFunc.X ^ 2 + RatFunc.C (HahnSeries.ofPowerSeries ℤ K A) := by
    rw [hd]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_laurent_series_x, laurent_map_constant]
  have h2 : (2 : RatFunc (LaurentSeries K)) ≠ 0 := by
    have h2' : (2 : K⟦X⟧[X]) ≠ 0 := by
      intro h
      have h0 : ((2 : ℕ) : K⟦X⟧[X]) = 0 := by exact_mod_cast h
      have h' := congrArg (fun P : K⟦X⟧[X] => PowerSeries.constantCoeff (R := K) (P.coeff 0)) h0
      simp only [Polynomial.natCast_coeff_zero, map_natCast, Polynomial.coeff_zero, map_zero] at h'
      exact two_ne_zero (by exact_mod_cast h' : (2 : K) = 0)
    rw [← map_ofNat (map_laurent_series_1 K) 2]
    exact map_laurent_series_ne_zero h2'
  rw [← hI]
  unfold weierstrass_rat_transform
  rw [← h_loc_2947, laurent_derivative_quotient M (f * W) (mul_ne_zero eq_zero_of_rat_mul_integral h_ne_zero_699), ← hf']
  simp only [← laurent_map_constant, ← map_laurent_series_x]
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat] at hT
  simp only [map_mul, map_add, map_pow] at hPi
  simp only [Polynomial.derivative_mul, map_mul, map_add, map_sub]
  have hg : (map_laurent_series_1 K N / map_laurent_series_1 K Q) ^ 3 +
      map_laurent_series_1 K (Polynomial.C derivative_independence) * (map_laurent_series_1 K N / map_laurent_series_1 K Q) +
        map_laurent_series_1 K (Polynomial.C local_analytic_sublevel_bound_1) =
      map_laurent_series_1 K f * map_laurent_series_1 K W ^ 2 / map_laurent_series_1 K Q ^ 4 := by
    rw [eq_div_iff (pow_ne_zero 4 hq)]
    field_simp
    linear_combination (-1 : RatFunc (LaurentSeries K)) * hPi
  rw [hg]
  field_simp
  linear_combination hT

end Corollaries_1

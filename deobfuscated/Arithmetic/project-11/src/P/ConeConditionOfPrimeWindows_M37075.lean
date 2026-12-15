import P.PolynomialSpecializationProperty_M84950
import P.AdjustedMultiplicityInjective_M24398

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.exists_tuple_avoiding_bounded_condition
open MvPolynomial Finset

theorem card_filtered_grid_bound {k : ℕ} {P : MvPolynomial (Fin k) ℤ} (hP : P ≠ 0) (T : Finset ℚ)
    (hT : T.Nonempty) :
    #{t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0} * #T ≤ P.totalDegree * #T ^ k := by
  classical
  set Q : MvPolynomial (Fin k) ℚ := map (algebraMap ℤ ℚ) P with hQ
  have h_ne_zero_368 : Q ≠ 0 := by
    intro h
    apply hP
    apply map_injective (algebraMap ℤ ℚ) (RingHom.injective_int (algebraMap ℤ ℚ))
    rw [← hQ, h, map_zero]
  have exists_weighted_homogeneous_monic_relation : Q.totalDegree ≤ P.totalDegree := Finset.sup_mono (support_map_subset _ _)
  have h_mem_1268 : ({t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0} : Finset (Fin k → ℚ)) =
      {t ∈ Fintype.piFinset fun _ : Fin k => T | eval t Q = 0} := by
    refine Finset.filter_congr fun t _ => ?_
    rw [hQ, eval_map, aeval_def]
  rw [h_mem_1268]
  have log_height_le_of_size_bound := schwartz_zippel_totalDegree h_ne_zero_368 T
  have h_loc_18580 : (0 : ℚ≥0) < #T := by exact_mod_cast hT.card_pos
  have h_mem_1604 : (0 : ℚ≥0) < (#T : ℚ≥0) ^ k := pow_pos h_loc_18580 k
  rw [div_le_div_iff₀ h_mem_1604 h_loc_18580] at log_height_le_of_size_bound
  have : (#{t ∈ Fintype.piFinset fun _ : Fin k => T | eval t Q = 0} * #T : ℚ≥0) ≤
      (P.totalDegree * #T ^ k : ℚ≥0) :=
    log_height_le_of_size_bound.trans (by gcongr)
  exact_mod_cast this

theorem coeff_nat_abs_le_height {σ : Type} (P : MvPolynomial σ ℤ) (s : σ →₀ ℕ) :
    (P.coeff s).natAbs ≤ coefficient_height P := by
  unfold coefficient_height
  by_cases h : P.coeff s = 0
  · simp [h]
  · exact Finset.single_le_sum (f := fun s => (P.coeff s).natAbs) (fun _ _ => Nat.zero_le _)
      (MvPolynomial.mem_support_iff.mpr h)

def homogeneous_coefficient_bound (m E : ℕ) (J : ℝ) : ℤ := ⌊Real.exp (E * J / m)⌋

theorem exists_bounded_vanishing_polynomial {m E k : ℕ} {J : ℝ} (hm : 0 < m) {t : Fin k → ℚ}
    (h : rational_tuple_condition m E J t) :
    ∃ P ∈ NumberFieldIdeals_1.Choice.bounded_integer_polynomials_1 k E (homogeneous_coefficient_bound m E J), P ≠ 0 ∧ P.totalDegree ≤ E ∧ aeval
        t P = 0 := by
  obtain ⟨X, hX, exh_100, H, h_ne_zero_173, ⟨exists_weighted_homogeneous_monic_relation, level_ne_one⟩, house_zero_2⟩ := h
  refine ⟨H, NumberFieldIdeals_1.Choice.mem_bounded_polynomials_1 exists_weighted_homogeneous_monic_relation fun s => ?_, h_ne_zero_173, exists_weighted_homogeneous_monic_relation, house_zero_2⟩
  have h_loc_24386 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have h_loc_23855 : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : |H.coeff s| ≤ ((X ^ E : ℕ) : ℤ) := by
    have := (coeff_nat_abs_le_height H s).trans level_ne_one
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have hcR : ((|H.coeff s| : ℤ) : ℝ) ≤ (X : ℝ) ^ E := by exact_mod_cast hc
  have h_le_3053 : Real.log X ≤ J / m := by
    rw [le_div_iff₀ h_loc_23855]
    linarith
  have hXE : (X : ℝ) ^ E ≤ Real.exp (E * J / m) := by
    calc (X : ℝ) ^ E = Real.exp (E * Real.log X) := by rw [Real.exp_nat_mul, Real.exp_log h_loc_24386]
      _ ≤ Real.exp (E * (J / m)) := Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left h_le_3053 (Nat.cast_nonneg _))
      _ = Real.exp (E * J / m) := by rw [mul_div_assoc]
  unfold homogeneous_coefficient_bound
  rw [Int.le_floor]
  exact hcR.trans hXE

theorem card_polynomial_family_le_exp {m E k : ℕ} {J : ℝ} (blo_104 : 0 ≤ J) :
    (#(NumberFieldIdeals_1.Choice.bounded_integer_polynomials_1 k E (homogeneous_coefficient_bound m E J)) : ℝ) ≤
        3 ^ ((E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m) := by
  have hnn : 0 ≤ (E : ℝ) * J / m := div_nonneg (mul_nonneg (Nat.cast_nonneg _) blo_104)
      (Nat.cast_nonneg _)
  have hH : 1 ≤ Real.exp (E * J / m) := Real.one_le_exp hnn
  have ten_101 : Real.exp (E * J / m) ^ ((E + 1) ^ k) = Real.exp ((E + 1) ^ k * E * J / m) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hB0 : 0 ≤ homogeneous_coefficient_bound m E J := Int.floor_nonneg.2 (by linarith)
  have h_lt_921 : ((homogeneous_coefficient_bound m E J : ℤ) : ℝ) ≤ Real.exp (E * J / m) := Int.floor_le _
  have h_loc_14752 : (#(Icc (-homogeneous_coefficient_bound m E J) (homogeneous_coefficient_bound m E J)) : ℝ) ≤ 3 * Real.exp (E * J / m) := by
    have h1 := Int.card_Icc_of_le (a := -homogeneous_coefficient_bound m E J) (b := homogeneous_coefficient_bound m E J) (by linarith)
    have h2 : (#(Icc (-homogeneous_coefficient_bound m E J) (homogeneous_coefficient_bound m E J)) : ℝ) =
        (((homogeneous_coefficient_bound m E J + 1 - -homogeneous_coefficient_bound m E J : ℤ)) : ℝ) := by
      rw [← h1]; norm_cast
    rw [h2]; push_cast; linarith
  calc (#(NumberFieldIdeals_1.Choice.bounded_integer_polynomials_1 k E (homogeneous_coefficient_bound m E J)) : ℝ)
      ≤ ((#(Icc (-homogeneous_coefficient_bound m E J) (homogeneous_coefficient_bound m E J)) ^ ((E + 1) ^ k) : ℕ) : ℝ) := by
        exact_mod_cast NumberFieldIdeals_1.Choice.card_bounded_polynomials_le_3 k E _
    _ = (#(Icc (-homogeneous_coefficient_bound m E J) (homogeneous_coefficient_bound m E J)) : ℝ) ^ ((E + 1) ^ k) := by push_cast; rfl
    _ ≤ (3 * Real.exp (E * J / m)) ^ ((E + 1) ^ k) := by gcongr
    _ = 3 ^ ((E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m) := by rw [mul_pow, ten_101]

theorem card_mul_degree_lt_exp {a k E m : ℕ} {J : ℝ} (ha : 0 < a)
    (h_loc_17229 : 4 * a * (E + 2) ^ (k + 1) = m)
    (blo_104 : (m : ℝ) ≤ J) : (#(NumberFieldIdeals_1.Choice.bounded_integer_polynomials_1 k E (homogeneous_coefficient_bound m E J)) : ℝ) * E <
             Real.exp (J / a) := by
  have h_mem_925 : (0 : ℝ) < a := by exact_mod_cast ha
  have h_loc_16714 : (m : ℝ) = 4 * a * ((E : ℝ) + 2) ^ (k + 1) := by rw [← h_loc_17229]; push_cast; ring
  have hN1 : (1 : ℝ) ≤ ((E : ℝ) + 2) ^ (k + 1) :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)])
  have h_loc_23855 : (0 : ℝ) < m := by rw [h_loc_16714]; positivity
  have h_loc_16021 : 0 ≤ J := by linarith
  have hL : ((E : ℝ) + 2) ^ (k + 1) ≤ J / (4 * a) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h_loc_19534 : ((E : ℝ) + 1) ^ k * E ≤ ((E : ℝ) + 2) ^ (k + 1) := by
    rw [pow_succ]
    have h1 : ((E : ℝ) + 1) ^ k ≤ ((E : ℝ) + 2) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    exact mul_le_mul h1 (by linarith) (Nat.cast_nonneg _) (by positivity)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((E : ℝ) + 1) ^ k * E * J / m ≤ J / (4 * a) := by
    calc ((E : ℝ) + 1) ^ k * E * J / m ≤ ((E : ℝ) + 2) ^ (k + 1) * J / m := by
          rw [div_le_div_iff_of_pos_right h_loc_23855]
          exact mul_le_mul_of_nonneg_right h_loc_19534 h_loc_16021
      _ = J / (4 * a) := by
          rw [h_loc_16714]
          field_simp
  have height_bound_scaled_monomial := card_polynomial_family_le_exp (m := m) (E := E) (k := k) h_loc_16021
  have hcast : ((((E + 1) ^ k : ℕ)) : ℝ) = ((E : ℝ) + 1) ^ k := by push_cast; ring
  have specialize_rename_eq_aeval : (E : ℝ) ≤ 3 ^ E := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
  have log_height_nat_cast_le_finrank_mul : E + (E + 1) ^ k ≤ (E + 2) ^ (k + 1) := by
    have h1 : (E + 1) ^ k ≤ (E + 2) ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : 1 ≤ (E + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h_loc_2275 : (3 : ℝ) ^ (E + (E + 1) ^ k) ≤ Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1)) := by
    calc (3 : ℝ) ^ (E + (E + 1) ^ k) ≤ 3 ^ ((E + 2) ^ (k + 1)) :=
          pow_le_pow_right₀ (by norm_num) log_height_nat_cast_le_finrank_mul
      _ ≤ Real.exp 2 ^ ((E + 2) ^ (k + 1)) := pow_le_pow_left₀ (by norm_num) h3 _
      _ = Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
  have h_loc_2432 : 4 * (J / (4 * a)) = J / a := by field_simp
  calc (#(NumberFieldIdeals_1.Choice.bounded_integer_polynomials_1 k E (homogeneous_coefficient_bound m E J)) : ℝ) * E
      ≤ (3 ^ ((E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m)) * 3 ^ E :=
        mul_le_mul height_bound_scaled_monomial specialize_rename_eq_aeval (Nat.cast_nonneg _) (by positivity)
    _ = 3 ^ (E + (E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m) := by rw [pow_add]; ring
    _ ≤ Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1)) * Real.exp (J / (4 * a)) := by
        refine mul_le_mul h_loc_2275 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
        exact_mod_cast parabolic_lie_automorphism_exp_of_nilpotent_ad
    _ = Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1) + J / (4 * a)) := by rw [Real.exp_add]
    _ < Real.exp (J / a) := by
        rw [Real.exp_lt_exp, ← h_loc_2432]
        linarith

theorem cone_condition_of_prime_windows {a k E m : ℕ} {J : ℝ} {T : Finset ℚ} (ha : 0 < a)
    (h_loc_17229 : 4 * a * (E + 2) ^ (k + 1) = m)
    (blo_104 : (m : ℝ) ≤ J) (hT : Real.exp (J / a) ≤ #T) :
    ∃ t : Fin k → ℚ, (∀ j, t j ∈ T) ∧ ¬ rational_tuple_condition m E J t := by
  classical
  have hm0 : 0 < m := by rw [← h_loc_17229]; positivity
  let Qs : Finset (MvPolynomial (Fin k) ℤ) :=
    (NumberFieldIdeals_1.Choice.bounded_integer_polynomials_1 k E (homogeneous_coefficient_bound m E J)).filter
        fun P => P ≠ 0 ∧ P.totalDegree ≤ E
  let CoprimeTripleSequence : Finset (Fin k → ℚ) := Qs.biUnion fun P =>
      {t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0}
  have h_loc_18580 : 0 < #T := by
    have : (0 : ℝ) < #T := lt_of_lt_of_le (Real.exp_pos _) hT
    exact_mod_cast this
  have h_ne_zero_192 : T.Nonempty := card_pos.1 h_loc_18580
  have h_loc_3471 := (card_mul_degree_lt_exp ha h_loc_17229 blo_104).trans_le hT
  have log_height_nat_cast_le_finrank_mul : #(NumberFieldIdeals_1.Choice.bounded_integer_polynomials_1 k E (homogeneous_coefficient_bound m E J)) * E < #T :=
      by exact_mod_cast h_loc_3471
  have h_loc_24408 : #CoprimeTripleSequence * #T ≤ #(NumberFieldIdeals_1.Choice.bounded_integer_polynomials_1 k E (homogeneous_coefficient_bound m E J)) * E * #T ^ k :=
      by
    calc #CoprimeTripleSequence * #T ≤ (∑ P ∈ Qs, #{t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0}) * #T :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ P ∈ Qs, #{t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0} * #T := sum_mul _ _ _
      _ ≤ ∑ P ∈ Qs, E * #T ^ k := sum_le_sum fun P hP => by
          obtain ⟨-, h0, hd⟩ := mem_filter.1 hP
          exact (card_filtered_grid_bound h0 T h_ne_zero_192).trans (Nat.mul_le_mul_right _ hd)
      _ = #Qs * (E * #T ^ k) := by rw [sum_const, smul_eq_mul]
      _ ≤ #(NumberFieldIdeals_1.Choice.bounded_integer_polynomials_1 k E (homogeneous_coefficient_bound m E J)) * (E * #T ^ k) :=
          Nat.mul_le_mul_right _ (card_filter_le _ _)
      _ = #(NumberFieldIdeals_1.Choice.bounded_integer_polynomials_1 k E (homogeneous_coefficient_bound m E J)) * E * #T ^ k := by ring
  have h_mem_1604 : 0 < #T ^ k := pow_pos h_loc_18580 k
  have hlt : #CoprimeTripleSequence < #T ^ k := by
    by_contra hc
    rw [not_lt] at hc
    have h1 : #T ^ k * #T ≤ #CoprimeTripleSequence * #T := Nat.mul_le_mul_right _ hc
    have h2 : #(NumberFieldIdeals_1.Choice.bounded_integer_polynomials_1 k E (homogeneous_coefficient_bound m E J)) * E * #T ^ k < #T * #T ^
        k :=
        Nat.mul_lt_mul_of_pos_right log_height_nat_cast_le_finrank_mul h_mem_1604
    nlinarith
  obtain ⟨t, ht, h_loc_9423⟩ := exists_mem_notMem_of_card_lt_card (s := CoprimeTripleSequence)
      (t := Fintype.piFinset fun _ : Fin k => T)
    (by rw [Fintype.card_piFinset_const]; exact hlt)
  refine ⟨t, fun j => Fintype.mem_piFinset.1 ht j, fun h => h_loc_9423 ?_⟩
  obtain ⟨P, h_arg_5509, hP0, h_loc_13041, hPz⟩ := exists_bounded_vanishing_polynomial hm0 h
  exact mem_biUnion.2 ⟨P, mem_filter.2 ⟨h_arg_5509, hP0, h_loc_13041⟩, mem_filter.2 ⟨ht, hPz⟩⟩

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.exists_tuple_avoiding_bounded_condition

namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100

theorem polynomial_support_condition_holds : exists_tuple_avoiding_bounded_condition := by
  intro a k E J T ha blo_104 hT
  exact exists_tuple_avoiding_bounded_condition.cone_condition_of_prime_windows ha rfl blo_104 hT

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100

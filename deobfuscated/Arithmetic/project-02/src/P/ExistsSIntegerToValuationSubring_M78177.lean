import P.EquivariantRadialContraction_M86133
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds.PolynomialCoefficients_9

open IntermediateFieldIndependence_2 Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section Ord

variable [IsCurveFunctionField k K]

theorem valuation_exponent_zero_of_close_const (hL : Bou_101) (Q : Place_1 k K) {f : K} {a : k} (ha : a ≠ 0)
    (h : Q.finrank_le_sum_local_contributions 1 (f - algebraMap k K a)) : f ≠ 0 ∧ Q.valuation_pow_degree_le_of_total_degree_le f = 0 := by
  have eq_zero_of_rat_mul_integral : Q.finrank_le_sum_local_contributions 0 f := by
    have h2 : f = (f - algebraMap k K a) + algebraMap k K a := by ring
    rw [h2]
    exact hL.to_add_valuation_1 k K Q 0 _ _ (Q.place_order_antitone (by norm_num) h) (Q.constant_regular_at_place hL.field_algebra_condition a)
  have eva_108 : f ≠ 0 := by
    intro hf
    rw [hf, zero_sub] at h
    have h3 := Q.local_bound_neg hL.intermediate_field_polynomial_condition_holds_6 h
    rw [neg_neg] at h3
    exact ha (Q.constant_eq_zero_of_vanishing hL.field_algebra_condition h3)
  refine ⟨eva_108, ?_⟩
  have h0 : 0 ≤ Q.valuation_pow_degree_le_of_total_degree_le f := (Q.filtration_iff_le_valuation eva_108).mp eq_zero_of_rat_mul_integral
  by_contra h1
  have h_loc_21736 : Q.finrank_le_sum_local_contributions 1 f := (Q.filtration_iff_le_valuation eva_108).mpr (by omega)
  have h3 := Q.local_bound_sub hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 h_loc_21736 h
  rw [sub_sub_cancel] at h3
  exact ha (Q.constant_eq_zero_of_vanishing hL.field_algebra_condition h3)

theorem local_bound_aeval (hL : Bou_101) (Q : Place_1 k K) {x : K} (hx : Q.finrank_le_sum_local_contributions 0 x) (p : k[X]) :
    Q.finrank_le_sum_local_contributions 0 (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C a => simpa [aeval_C] using Q.constant_regular_at_place hL.field_algebra_condition a
  | add p q hp hq => rw [map_add]; exact hL.to_add_valuation_1 k K Q 0 _ _ hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    simpa using Q.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 ih hx

theorem local_contribution_of_polynomial_approximation (hL : Bou_101) (Q : Place_1 k K) {x : K} {c : k} (hx : Q.finrank_le_sum_local_contributions 0 x)
    (ht : Q.finrank_le_sum_local_contributions 1 (x - algebraMap k K c)) (q : k[X]) :
    Q.finrank_le_sum_local_contributions 1 (aeval x q - algebraMap k K (q.eval c)) := by
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (p := q) (a := c)
  have h2 : aeval x q - algebraMap k K (q.eval c) = (x - algebraMap k K c) * aeval x s := by
    have h3 := congrArg (aeval x) hs
    simpa [map_sub, aeval_C, aeval_X, map_mul] using h3
  rw [h2]
  simpa using Q.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 ht (local_bound_aeval hL Q hx s)

end Ord

def bounded_frame_representation (x : K) (c : k) (r : K) : Prop :=
  ∃ p q : k[X], q.eval c ≠ 0 ∧ r = aeval x p / aeval x q

section EquivariantDomainMap

variable {x : K} {c : k}

theorem bounded_frame_aeval (p : k[X]) : bounded_frame_representation x c (aeval x p) :=
  ⟨p, 1, by simp, by simp⟩

theorem bounded_frame_add (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) {r s : K} (hr : bounded_frame_representation x c r) (hs : bounded_frame_representation x c s) : bounded_frame_representation x c (r + s) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨p', q', hq', rfl⟩ := hs
  refine ⟨p * q' + p' * q, q * q', by simp [eval_mul, hq, hq'], ?_⟩
  rw [div_add_div _ _ (hU q hq) (hU q' hq')]
  simp only [map_add, map_mul]
  ring

theorem bounded_frame_mul {r s : K} (hr : bounded_frame_representation x c r) (hs : bounded_frame_representation x c s) : bounded_frame_representation x c (r * s) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨p', q', hq', rfl⟩ := hs
  refine ⟨p * p', q * q', by simp [eval_mul, hq, hq'], ?_⟩
  rw [div_mul_div_comm]
  simp [map_mul]

theorem bounded_frame_sum (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, bounded_frame_representation x c (f i)) :
    bounded_frame_representation x c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_frame_aeval (x := x) (c := c) 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact bounded_frame_add hU (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem bounded_frame_derivation (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) (D : Derivation k K K) (hD : D x = 1) {r : K} (hr : bounded_frame_representation x c r) :
    bounded_frame_representation x c (D r) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  refine ⟨q * derivative p - p * derivative q, q ^ 2, by simp [eval_pow, hq], ?_⟩
  have h0 := hU q hq
  rw [Derivation.leibniz_div, D.map_aeval, D.map_aeval, hD]
  simp only [smul_eq_mul, mul_one, map_sub, map_mul, map_pow]
  field_simp

theorem exists_s_integer_to_valuation_subring (x : K) (c : k) {q : k[X]} (hq : q ≠ 0) :
    ∃ (m : ℕ) (q₁ : k[X]), q₁.eval c ≠ 0 ∧ aeval x q = (x - algebraMap k K c) ^ m * aeval x q₁ := by
  obtain ⟨q₁, h, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq c
  refine ⟨q.rootMultiplicity c, q₁, fun h0 => hn (dvd_iff_isRoot.mpr h0), ?_⟩
  conv_lhs => rw [h]
  simp [map_mul, map_pow, map_sub, aeval_X, aeval_C]

theorem exists_pow_mul_mem_subring (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0)
    (exc_101 : x - algebraMap k K c ≠ 0) {r : K} (hr : r ∈ k⟮x⟯) :
    ∃ m : ℕ, bounded_frame_representation x c ((x - algebraMap k K c) ^ m * r) := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k r).mp hr
  by_cases hq : aeval x q = 0
  · exact ⟨0, by simpa [hq] using bounded_frame_aeval (x := x) (c := c) 0⟩
  have tan_101 : q ≠ 0 := by rintro rfl; simp at hq
  obtain ⟨m, q₁, hq₁, he⟩ := exists_s_integer_to_valuation_subring x c tan_101
  refine ⟨m, p, q₁, hq₁, ?_⟩
  rw [he]
  have h1 := hU q₁ hq₁
  field_simp

end EquivariantDomainMap

section h_arg_14364

variable [IsCurveFunctionField k K] {x : K} {c : k}

theorem aeval_order_zero_of_eval_ne_zero (hL : Bou_101) (Q : Place_1 k K) (hx : Q.finrank_le_sum_local_contributions 0 x)
    (ht : Q.finrank_le_sum_local_contributions 1 (x - algebraMap k K c)) {q : k[X]} (hq : q.eval c ≠ 0) :
    aeval x q ≠ 0 ∧ Q.valuation_pow_degree_le_of_total_degree_le (aeval x q) = 0 :=
  valuation_exponent_zero_of_close_const hL Q hq (local_contribution_of_polynomial_approximation hL Q hx ht q)

theorem local_bound_of_bounded_frame (hL : Bou_101) (Q : Place_1 k K) (hx : Q.finrank_le_sum_local_contributions 0 x)
    (ht : Q.finrank_le_sum_local_contributions 1 (x - algebraMap k K c)) {r : K} (hr : bounded_frame_representation x c r) : Q.finrank_le_sum_local_contributions 0 r := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨h0, h_loc_11950⟩ := aeval_order_zero_of_eval_ne_zero hL Q hx ht hq
  rw [div_eq_mul_inv]
  have hi : Q.finrank_le_sum_local_contributions 0 (aeval x q)⁻¹ := Or.inr (by rw [Q.valuation_exponent_inv_3 hL.intermediate_field_polynomial_condition_holds_6 h0, h_loc_11950]; simp)
  simpa using Q.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (local_bound_aeval hL Q hx p) hi

theorem bounded_frame_of_local_bound (hL : Bou_101) (Q : Place_1 k K) (hx : Q.finrank_le_sum_local_contributions 0 x)
    (ht : Q.finrank_le_sum_local_contributions 1 (x - algebraMap k K c)) (exc_101 : x - algebraMap k K c ≠ 0) {r : K}
    (hr : r ∈ k⟮x⟯) (hr0 : Q.finrank_le_sum_local_contributions 0 r) : bounded_frame_representation x c r := by
  have he : 1 ≤ Q.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k K c) := (Q.filtration_iff_le_valuation exc_101).mp ht
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k r).mp hr
  by_cases hq : aeval x q = 0
  · simpa [hq] using bounded_frame_aeval (x := x) (c := c) 0
  by_cases hp : aeval x p = 0
  · simpa [hp] using bounded_frame_aeval (x := x) (c := c) 0
  have tan_101 : q ≠ 0 := by rintro rfl; simp at hq
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨m, q₁, hq₁, h_loc_5649⟩ := exists_s_integer_to_valuation_subring x c tan_101
  obtain ⟨m', p₁, hp₁, hpe⟩ := exists_s_integer_to_valuation_subring x c hp0
  obtain ⟨h_ne_zero_1000, h_ne_1⟩ := aeval_order_zero_of_eval_ne_zero hL Q hx ht hq₁
  obtain ⟨h_loc_12824, hp₁o⟩ := aeval_order_zero_of_eval_ne_zero hL Q hx ht hp₁
  by_cases hmm : m ≤ m'
  · refine ⟨(X - C c) ^ (m' - m) * p₁, q₁, hq₁, ?_⟩
    rw [h_loc_5649, hpe, map_mul, map_pow, map_sub, aeval_X, aeval_C]
    have ten_101 : (x - algebraMap k K c) ^ m' =
        (x - algebraMap k K c) ^ m * (x - algebraMap k K c) ^ (m' - m) := by
      rw [← pow_add]; congr 1; omega
    rw [ten_101]
    field_simp
  · exfalso
    have eva_108 : aeval x p / aeval x q ≠ 0 := div_ne_zero hp hq
    have h1 := (Q.filtration_iff_le_valuation eva_108).mp hr0
    rw [Q.ord_div hL.intermediate_field_polynomial_condition_holds_6 hp hq, hpe, h_loc_5649, hL.intermediate_field_polynomial_condition_holds_6 k K Q _ _ (pow_ne_zero _ exc_101) h_loc_12824,
      hL.intermediate_field_polynomial_condition_holds_6 k K Q _ _ (pow_ne_zero _ exc_101) h_ne_zero_1000, Q.valuation_exponent_pow hL.intermediate_field_polynomial_condition_holds_6 exc_101,
      Q.valuation_exponent_pow hL.intermediate_field_polynomial_condition_holds_6 exc_101, hp₁o, h_ne_1] at h1
    have h2 : (m' : ℤ) + 1 ≤ m := by omega
    nlinarith

end h_arg_14364

theorem pole_order_interpolation_bound [IsCurveFunctionField k K] (hL : Bou_101) (X : Frame k K) (Q : Place_1 k K) {h : K}
    (hh : h ≠ 0) {m : ℕ} (hm : Q.valuation_pow_degree_le_of_total_degree_le h = m + 1) : X.D h ≠ 0 ∧ Q.valuation_pow_degree_le_of_total_degree_le (X.D h) = m - X.K Q := by
  have : CharZero k := IsCurveFunctionField.field_identity_eq (F := K)
  set z := Q.exists_bounded_homogeneous_reduction with h_arg_1171
  have hz : Q.valuation_pow_degree_le_of_total_degree_le z = 1 := Q.rec_101 hL.algebraic_extension_condition_3
  have h_loc_8439 : z ≠ 0 := Q.homogeneous_reduction_ne_zero hL.algebraic_extension_condition_3
  have hnc : ∀ c : k, z ≠ algebraMap k K c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, Q.valuation_eq_exp_neg_order] at hz; exact absurd hz (by norm_num)
    · rw [hc, hL.field_algebra_condition k K Q c h0] at hz; exact absurd hz (by norm_num)
  obtain ⟨ReductionBounds, hDz⟩ := hL.continuous_polynomial_eq k K z hnc
  have derivation_mem_2 := hL.field_algebra_condition_10 k K ReductionBounds X.D z hDz
  obtain ⟨h_arg_8438, h_loc_21352⟩ := X.canonical_order_of_uniformizer hL.field_algebra_condition hL.continuous_polynomial_eq hL.field_algebra_condition_10 hL.field_extension_condition_11 Q hz
  have h_le_267 : ∀ f ∈ Q.R, ReductionBounds f ∈ Q.R := by
    have hE := hL.field_finset_condition k K Q z (ReductionBounds.restrictScalars ℤ) 0 hz (by intro c; simp)
    have h1 : (ReductionBounds.restrictScalars ℤ) z ∈ Q.R := by
      rw [Derivation.restrictScalars_apply, hDz]; exact Q.R.one_mem
    intro f hf
    exact hE.1.mpr h1 f hf
  set w := h / z ^ (m + 1) with h_arg_5646
  have h_lt_49 : z ^ (m + 1) ≠ 0 := pow_ne_zero _ h_loc_8439
  have hw0 : w ≠ 0 := div_ne_zero hh h_lt_49
  have hwo : Q.valuation_pow_degree_le_of_total_degree_le w = 0 := by
    rw [h_arg_5646, Q.ord_div hL.intermediate_field_polynomial_condition_holds_6 hh h_lt_49, Q.valuation_exponent_pow hL.intermediate_field_polynomial_condition_holds_6 h_loc_8439, hm, hz]; push_cast; ring
  have h_loc_11357 : w ∈ Q.R := (hL.field_algebra_condition_4 k K Q w).mpr (Or.inr hwo.ge)
  have h_le_1648 : Q.finrank_le_sum_local_contributions 0 (ReductionBounds w) := (hL.field_algebra_condition_4 k K Q _).mp (h_le_267 w h_loc_11357)
  have h_loc_9557 : h = z ^ (m + 1) * w := by rw [h_arg_5646]; field_simp
  set v := Q.val w with h_arg_12360
  have hv1 : Q.finrank_le_sum_local_contributions 1 (w - algebraMap k K v) := Q.sub_residue_mem_next hL.field_extension_condition_31 (Or.inr hwo.ge)
  have height_cons_one_le_sum : v ≠ 0 := by
    intro wed_100
    rw [wed_100, map_zero, sub_zero] at hv1
    have h2 := (Q.filtration_iff_le_valuation hw0).mp hv1
    omega
  set u := ((m + 1 : ℕ) : K) * w + z * ReductionBounds w with h_arg_9824
  have h_loc_17935 : ReductionBounds h = z ^ m * u := by
    rw [h_loc_9557, Derivation.leibniz, Derivation.leibniz_pow, hDz, h_arg_9824]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_one]
    push_cast
    ring
  have hu : Q.finrank_le_sum_local_contributions 1 (u - algebraMap k K (((m + 1 : ℕ) : k) * v)) := by
    have h2 : u - algebraMap k K (((m + 1 : ℕ) : k) * v) =
        algebraMap k K ((m + 1 : ℕ) : k) * (w - algebraMap k K v) + z * ReductionBounds w := by
      rw [h_arg_9824, map_mul, map_natCast]; ring
    rw [h2]
    refine hL.to_add_valuation_1 k K Q 1 _ _ ?_ ?_
    · simpa using Q.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (Q.constant_regular_at_place hL.field_algebra_condition ((m + 1 : ℕ) : k)) hv1
    · simpa using Q.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (Or.inr hz.ge : Q.finrank_le_sum_local_contributions 1 z) h_le_1648
  obtain ⟨hu0, huo⟩ := valuation_exponent_zero_of_close_const hL Q
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) height_cons_one_le_sum) hu
  have h_loc_10002 : X.D h = X.D z * (z ^ m * u) := by
    have h3 := congrArg (fun D' : Derivation k K K => D' h) derivation_mem_2
    simp only [Derivation.smul_apply, smul_eq_mul] at h3
    rw [h3, h_loc_17935]
  have h_le_1494 : z ^ m ≠ 0 := pow_ne_zero _ h_loc_8439
  refine ⟨?_, ?_⟩
  · rw [h_loc_10002]; exact mul_ne_zero h_arg_8438 (mul_ne_zero h_le_1494 hu0)
  · rw [h_loc_10002, hL.intermediate_field_polynomial_condition_holds_6 k K Q _ _ h_arg_8438 (mul_ne_zero h_le_1494 hu0), hL.intermediate_field_polynomial_condition_holds_6 k K Q _ _ h_le_1494 hu0,
      Q.valuation_exponent_pow hL.intermediate_field_polynomial_condition_holds_6 h_loc_8439, hz, huo, h_loc_21352]
    ring

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds.PolynomialCoefficients_9

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds

open IntermediateFieldIndependence_2 Polynomial IntermediateField PolynomialCoefficients_9

theorem intermediate_field_polynomial_relation_1 : intermediate_coordinate_condition := by
  intro hL hne_103 k K _ _ _ _ X Q n e a hx hlo_136 hreg
  obtain ⟨hnc, -, hK⟩ := hne_103 k K X Q
  set c := Q.val X.x with hc
  set t := X.x - algebraMap k K c with h_arg_10601
  have mem_base_of_mem_dvr_localizations : Q.finrank_le_sum_local_contributions 1 t := Q.sub_residue_mem_next hL.field_extension_condition_31 hx
  have exc_101 : t ≠ 0 := sub_ne_zero.mpr (hnc c)
  have he1 : 1 ≤ Q.valuation_pow_degree_le_of_total_degree_le t := (Q.filtration_iff_le_valuation exc_101).mp mem_base_of_mem_dvr_localizations
  have h_le_4909 : X.K Q = Q.valuation_pow_degree_le_of_total_degree_le t - 1 := by
    have h1 : (1 : k) • X.x + algebraMap k K (-c) = t := by
      rw [one_smul, map_neg, ← sub_eq_add_neg]
    have h2 := hK 1 (-c) one_ne_zero (by rw [h1]; omega)
    rwa [h1] at h2
  obtain ⟨E, hE⟩ : ∃ E : ℕ, Q.valuation_pow_degree_le_of_total_degree_le t = E := ⟨(Q.valuation_pow_degree_le_of_total_degree_le t).toNat, by omega⟩
  suffices number_field_polynomial_4 : E = 1 by rw [h_le_4909, hE, number_field_polynomial_4]; norm_num
  by_contra number_field_polynomial_4
  have hU : ∀ q : k[X], q.eval c ≠ 0 → aeval X.x q ≠ 0 := fun q hq =>
    (aeval_order_zero_of_eval_ne_zero hL Q hx mem_base_of_mem_dvr_localizations hq).1
  let M : K → Prop := fun h => ∃ r : Fin n → K, (∀ j, bounded_frame_representation X.x c (r j)) ∧ h = ∑ j, r j * e j
  have h_loc_3178 : ∀ h, M h → Q.finrank_le_sum_local_contributions 0 h := by
    rintro h ⟨r, hr, rfl⟩
    refine Q.local_bound_sum hL.to_add_valuation_1 _ 0 _ fun j _ => ?_
    simpa using Q.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (local_bound_of_bounded_frame hL Q hx mem_base_of_mem_dvr_localizations (hr j)) (hreg j).1
  have ha : ∀ j l, bounded_frame_representation X.x c (a j l : K) := fun j l =>
    bounded_frame_of_local_bound hL Q hx mem_base_of_mem_dvr_localizations exc_101 (a j l).2 ((hreg j).2.2 l)
  have h_loc_17268 : ∀ h, M h → M (X.D h) := by
    rintro h ⟨r, hr, rfl⟩
    refine ⟨fun l => X.D (r l) + ∑ j, r j * (a j l : K), fun l => bounded_frame_add hU
      (bounded_frame_derivation hU X.D X.hD (hr l)) (bounded_frame_sum hU _ _ fun j _ => bounded_frame_mul (hr j) (ha j l)), ?_⟩
    rw [map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, (hreg _).2.1, IntermediateField.smul_def,
      Finset.mul_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [add_comm, Finset.sum_comm (f := fun x i => r i * (a i x : K) * e x)]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have hz := Q.rec_101 hL.algebraic_extension_condition_3
  have h_loc_8439 := Q.homogeneous_reduction_ne_zero hL.algebraic_extension_condition_3
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (hlo_136 ▸ Submodule.mem_top (x := Q.exists_bounded_homogeneous_reduction))
  choose m hm using fun j => exists_pow_mul_mem_subring hU exc_101 (b j).2
  let N := ∑ j, m j
  have hmN : ∀ j, m j ≤ N := fun j =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have first_period_eq : M (t ^ N * Q.exists_bounded_homogeneous_reduction) := by
    refine ⟨fun j => t ^ N * (b j : K), fun j => ?_, ?_⟩
    · have h1 : t ^ N * (b j : K) = t ^ (N - m j) * (t ^ m j * b j) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hmN j)]
      show bounded_frame_representation X.x c (t ^ N * (b j : K))
      rw [h1]
      refine bounded_frame_mul ?_ (hm j)
      have h2 := bounded_frame_aeval (x := X.x) (c := c) ((Polynomial.X - C c) ^ (N - m j))
      rwa [map_pow, map_sub, aeval_X, aeval_C] at h2
    · rw [← hb, Finset.mul_sum]
      simp only [IntermediateField.smul_def, smul_eq_mul, mul_assoc]
  have hdesc : ∀ j : ℕ, ∀ h, M h → h ≠ 0 → Q.valuation_pow_degree_le_of_total_degree_le h = 1 + j * E → False := by
    intro j
    induction j with
    | zero =>
      intro h hM hh ho
      obtain ⟨hD0, h_loc_19411⟩ := pole_order_interpolation_bound hL X Q hh (m := 0) (by rw [ho]; simp)
      have h1 := (Q.filtration_iff_le_valuation hD0).mp (h_loc_3178 _ (h_loc_17268 h hM))
      rw [h_loc_19411, h_le_4909, hE] at h1
      push_cast at h1
      omega
    | succ j ih =>
      intro h hM hh ho
      obtain ⟨hD0, h_loc_19411⟩ := pole_order_interpolation_bound hL X Q hh (m := (j + 1) * E) (by rw [ho]; push_cast; ring)
      exact ih _ (h_loc_17268 h hM) hD0 (by rw [h_loc_19411, h_le_4909, hE]; push_cast; ring)
  have log_height_linear_family : t ^ N * Q.exists_bounded_homogeneous_reduction ≠ 0 := mul_ne_zero (pow_ne_zero _ exc_101) h_loc_8439
  exact hdesc N _ first_period_eq log_height_linear_family (by
    rw [hL.intermediate_field_polynomial_condition_holds_6 k K Q _ _ (pow_ne_zero _ exc_101) h_loc_8439, Q.valuation_exponent_pow hL.intermediate_field_polynomial_condition_holds_6 exc_101, hE, hz]; ring)

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds

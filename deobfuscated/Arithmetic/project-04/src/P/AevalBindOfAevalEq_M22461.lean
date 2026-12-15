import Mathlib
import P.LogProductRatioLeMatrixBound_M49818
import P.AnalyticIndexList_M55075
import P.LogPowLeOfLift_M07915
import P.StableUnderFiberExtension_M15053
import P.HeightOnePrimeCriterion_M45638
import P.ExistsDerivationOverAlgebraicExtension_M35506
import P.ExistsUniversalSupportPolynomial_M54150
import P.ModularMatrixValuationMatrixConditionH_M73073
import P.FiniteScaleIndexExists_M36368
import P.SumMapProductsFactor_M05466
import P.ExistsMinorBoundedCoordinates_M21857
import P.FiniteSumIdentity_M51229
import P.ModularPolynomialCondition_M50018
import P.RationalBoxIndexReduction_M06492
import P.ExistsQuarticDuplicationMatrix_M96336

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X.NumberRingIdeals

open MvPolynomial NumberField IsDedekindDomain residue_matrix_condition_6.G residue_matrix_condition_6.E

noncomputable section

theorem valuation_aeval_int_mv_polynomial_le_one {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    {ι : Type} (x : ι → F) (hx : ∀ i, w.valuation F (x i) ≤ 1) (P : MvPolynomial ι ℤ) :
    w.valuation F (aeval x P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    have h := w.valuation_le_one (K := F) (a : 𝓞 F)
    exact_mod_cast h
  | add p r hp hr =>
    rw [map_add]
    exact (Valuation.map_add _ _ _).trans (max_le hp hr)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Valuation.map_mul]
    exact mul_le_one' hp (hx i)

theorem coordinate_substitution_inverse (h_loc_2238 : differential_system_valuation_condition) (j : Fin 10) (c : Fin 10 → ℕ) (P : LocalScaleSystem) :
    bind₁ (triangular_coordinate_shear j c) (bind₁ (finite_polynomial_system_estimate j c) P) = P :=
  (h_loc_2238 10 j c (Finset.univ.sup c) (fun i => Finset.le_sup (Finset.mem_univ i)) P).2.2.2.2.2.1

theorem bind_coordinates_inverse (h_loc_2238 : differential_system_valuation_condition) (j : Fin 10) (c : Fin 10 → ℕ) (P : LocalScaleSystem) :
    bind₁ (finite_polynomial_system_estimate j c) (bind₁ (triangular_coordinate_shear j c) P) = P :=
  (h_loc_2238 10 j c (Finset.univ.sup c) (fun i => Finset.le_sup (Finset.mem_univ i)) P).2.2.2.2.1

theorem aeval_inverse_substitution (h_loc_2238 : differential_system_valuation_condition) {R : Type} [CommRing R] (η : Fin 10 → R) (j : Fin 10)
    (c : Fin 10 → ℕ) (P : LocalScaleSystem) :
    aeval (fun i => aeval η (triangular_coordinate_shear j c i)) (bind₁ (finite_polynomial_system_estimate j c) P) = aeval η P := by
  have h := aeval_bind₁ η (triangular_coordinate_shear j c) (bind₁ (finite_polynomial_system_estimate j c) P)
  rw [coordinate_substitution_inverse h_loc_2238] at h
  exact h.symm

theorem aeval_coordinate_substitution_1 {R : Type} [CommRing R] (η : Fin 10 → R) (j : Fin 10)
    (c : Fin 10 → ℕ) (P : LocalScaleSystem) :
    aeval η (bind₁ (triangular_coordinate_shear j c) P) = aeval (fun i => aeval η (triangular_coordinate_shear j c i)) P :=
  aeval_bind₁ η (triangular_coordinate_shear j c) P

theorem transfer {F : Type} [Field F] [CharZero F] {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField]
    {z δ : ℕ} {ξ : Fin 10 → F} {m : Fin 10 → LocalScaleSystem} {η : Fin 10 → CyclotomicBaseField} (hG : cyclotomic_coordinate_condition z δ ξ m η)
    (P : LocalScaleSystem) (hP : aeval η P = 0) : aeval ξ P = 0 := by
  have h := hG.2.2.2.2.2.2 (MvPolynomial.map (algebraMap ℤ ℚ) P)
    (by rw [MvPolynomial.aeval_map_algebraMap]; exact hP)
  rwa [MvPolynomial.aeval_map_algebraMap] at h

theorem eval_map_local_scale {R : Type} [CommRing R] (η : Fin 10 → R) (N : Polynomial LocalScaleSystem) (u : LocalScaleSystem) :
    (N.map (ev η)).eval (aeval η u) = aeval η (N.eval u) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_hom (ev η) u

theorem subset_polynomial_expansion {R : Type} [CommRing R] (subset_polynomial : Polynomial LocalScaleSystem) (η : Fin 10 → R) (U V : LocalScaleSystem) :
    polynomial_map_of_coefficients subset_polynomial η (aeval η U) (aeval η V) =
      aeval η (∑ n ∈ Finset.range (subset_polynomial.natDegree + 1),
        subset_polynomial.coeff n * U ^ n * V ^ (subset_polynomial.natDegree - n)) := by
  simp [polynomial_map_of_coefficients, ev, map_sum, map_mul, map_pow]

theorem coordinate_valuation_le_one {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (hy : ∀ i, w.valuation F (y i) ≤ 1) (hq : ∀ i, w.valuation F (q i) ≤ 1) :
    ∀ i, w.valuation F (coordinate_combination y q i) ≤ 1 := by
  have key : ∀ i : Fin (5 + 5), w.valuation F (Fin.append y q i) ≤ 1 := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hy j
    · rw [Fin.append_right]; exact hq j
  exact key

theorem recover_coordinates_by_evaluation {F : Type} [Field F] {δ : ℕ} {lam mu : Fin 10 → LocalScaleSystem} (hLP : polynomial_pair_degree_condition_1 δ lam mu)
    (ξ x : Fin 10 → F) (homogeneous_pred : ∀ i, aeval ξ (lam i) = x i) : ∀ i, ξ i = aeval x (mu i) := by
  intro i
  have h := congrArg (aeval ξ) (hLP.2.2.1 i)
  rw [aeval_X, aeval_bind₁] at h
  rw [show (fun j => aeval ξ (lam j)) = x from funext homogeneous_pred] at h
  exact h.symm

theorem aeval_bind_of_aeval_eq {F : Type} [Field F] (ξ x : Fin 10 → F) (lam : Fin 10 → LocalScaleSystem)
    (homogeneous_pred : ∀ i, aeval ξ (lam i) = x i) (P : LocalScaleSystem) : aeval ξ (bind₁ lam P) = aeval x P := by
  rw [aeval_bind₁, show (fun j => aeval ξ (lam j)) = x from funext homogeneous_pred]

theorem aeval_local_scale_eq_sub {F : Type} [Field F] (y q : Fin 5 → F) : aeval (coordinate_combination y q) local_scale_system = q 0 - y 0 := by
  simp only [local_scale_system, fin_five_int_polynomial_family, integral_coordinate_polynomial, map_sub, aeval_X, coordinate_combination, Fin.append_left, Fin.append_right]

theorem cyclotomic_value_eq_aeval_bind {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (lam : Fin 10 → LocalScaleSystem) (η : Fin 10 → CyclotomicBaseField) :
    cyclotomic_polynomial_value lam η = aeval η (bind₁ lam local_scale_system) := by
  simp [cyclotomic_polynomial_value, cyclotomic_coordinate_vector, cyclotomic_coordinate_map, local_scale_system, fin_five_int_polynomial_family, integral_coordinate_polynomial]

theorem integral_matrix_witness_mono {F : Type} [Field F] [NumberField F] (y : Fin 5 → F) (M M' : ℕ) (h : M ≤ M')
    (hL : Core.IntegralMatrixWitness y M) : Core.IntegralMatrixWitness y M' := by
  intro i hi
  obtain ⟨G, hG, exists_weighted_homogeneous_monic_relation, hD⟩ := hL i hi
  exact ⟨G, hG, exists_weighted_homogeneous_monic_relation.trans h, hD⟩

theorem inverse_substitution_vars_subset (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (finite_polynomial_system_estimate j c i).vars ⊆ {i, j} := by
  unfold finite_polynomial_system_estimate
  split_ifs
  · refine (vars_add_subset _ _).trans ?_
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · rw [vars_X] at h
      simp [Finset.mem_singleton.mp h]
    · have h2 := vars_mul (C (c i : ℤ)) (X j : LocalScaleSystem) h
      rw [vars_C, vars_X, Finset.empty_union] at h2
      simp [Finset.mem_singleton.mp h2]
  · intro a ha
    rw [vars_X] at ha
    simp [Finset.mem_singleton.mp ha]

theorem coordinate_substitution_vars_subset (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (triangular_coordinate_shear j c i).vars ⊆ {i, j} := by
  unfold triangular_coordinate_shear
  split_ifs
  · intro a ha
    have hs : (X i - C (c i : ℤ) * X j : LocalScaleSystem).vars ⊆ (X i : LocalScaleSystem).vars ∪ (C (c i : ℤ) * X j : LocalScaleSystem).vars :=
      vars_sub_subset ..
    rcases Finset.mem_union.mp (hs ha) with h | h
    · rw [vars_X] at h
      simp [Finset.mem_singleton.mp h]
    · have h2 := vars_mul (C (c i : ℤ)) (X j : LocalScaleSystem) h
      rw [vars_C, vars_X, Finset.empty_union] at h2
      simp [Finset.mem_singleton.mp h2]
  · intro a ha
    rw [vars_X] at ha
    simp [Finset.mem_singleton.mp ha]

theorem vars_bind_subset_digit_indices (f : Fin 10 → LocalScaleSystem) (z : ℕ) (j : Fin 10) (hj : j.val < z)
    (hf : ∀ i, (f i).vars ⊆ {i, j}) (P : LocalScaleSystem) (hP : P.vars ⊆ digit_indices z) :
    (bind₁ f P).vars ⊆ digit_indices z := by
  classical
  refine (vars_bind₁ f P).trans ?_
  intro a ha
  rw [Finset.mem_biUnion] at ha
  obtain ⟨i, hi, hai⟩ := ha
  have h1 := hf i hai
  rcases Finset.mem_insert.mp h1 with h | h
  · rw [h]; exact hP hi
  · rw [Finset.mem_singleton.mp h]
    simp [digit_indices, hj]

theorem factorial_scaled_bezout_identity (lam : Fin 10 → LocalScaleSystem) (μ T' c : ℕ) (N subset_polynomial : Polynomial LocalScaleSystem) (α β' : LocalScaleSystem) :
    (local_scale_polynomial_1 lam μ T' c N subset_polynomial α β').coeff 0 =
      C (((T' + μ).factorial ^ subset_polynomial.natDegree : ℕ) : ℤ) * (α * N.coeff 0 + β' * subset_polynomial.leadingCoeff) := by
  unfold local_scale_polynomial_1
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff, Finset.sum_range_succ']
  have h0 : ∀ i ∈ Finset.range subset_polynomial.natDegree,
      (Polynomial.C (subset_polynomial.coeff (subset_polynomial.natDegree - (i + 1)) *
          C (((T' + μ).factorial ^ (subset_polynomial.natDegree - (i + 1)) : ℕ) : ℤ)) *
        (Polynomial.X * (local_scale_polynomial μ (T' + μ) c).map (bind₁ lam)) ^ (i + 1)).coeff 0 = 0 := by
    intro i _
    rw [Polynomial.coeff_C_mul, mul_pow, Polynomial.coeff_X_pow_mul', if_neg (by omega), mul_zero]
  rw [Finset.sum_eq_zero h0, zero_add, pow_zero, Polynomial.coeff_C_mul, Polynomial.coeff_one_zero,
    mul_one, Nat.sub_zero, Polynomial.leadingCoeff]
  ring

theorem power_le_valuation_error (K δ e : ℕ) (hK : 1 ≤ K) (hδ : δ ≤ K ^ (50000 ^ 10)) (he : e ≤ 50000) :
    δ ^ e ≤ Core.valuation_intertwining_error_le K := by
  unfold Core.valuation_intertwining_error_le
  calc δ ^ e ≤ (K ^ (50000 ^ 10)) ^ e := Nat.pow_le_pow_left hδ e
    _ = K ^ (50000 ^ 10 * e) := (pow_mul K _ e).symm
    _ ≤ K ^ (50000 ^ 10 * 50000) := Nat.pow_le_pow_right hK (Nat.mul_le_mul_left _ he)
    _ = K ^ (50000 ^ 11) := by rw [← pow_succ]

theorem double_mul_pow_le_pow (δ a : ℕ) (hδ : 2 ≤ δ) : 2 * δ ^ a ≤ δ ^ (a + 1) := by
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ hδ

theorem index_le_height_div_add (I H d bounded_linear_family : ℝ) (n0 : ℤ) (E M : ℕ) (hI : I ≤ Real.log |(n0 : ℝ)|)
    (hn : n0.natAbs ≤ 2 ^ E) (hE : E ≤ M) (form_nonneg_of_mem : n0 ≠ 0) (hH : 0 ≤ H) (hd : 0 < d)
    (hK : 0 < bounded_linear_family) : I ≤ H / d / bounded_linear_family + M := by
  have h1 : (1 : ℝ) ≤ (n0.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr form_nonneg_of_mem
  have h2 : Real.log |(n0 : ℝ)| = Real.log (n0.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h3 : Real.log (n0.natAbs : ℝ) ≤ Real.log ((2 ^ E : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hn)
  have h4 := log_pow_le_of_lift E
  have h5 : (E : ℝ) ≤ M := by exact_mod_cast hE
  have abv_100 : 0 ≤ H / d / bounded_linear_family := div_nonneg (div_nonneg hH hd.le) hK.le
  linarith

end

end residue_matrix_condition_6.X.NumberRingIdeals

namespace residue_matrix_condition_6.X

open MvPolynomial NumberField IsDedekindDomain residue_matrix_condition_6.G residue_matrix_condition_6.E Height

attribute [local irreducible] residue_matrix_condition_6.Core.valuation_intertwining_error_le

theorem modular_matrix_analytic_index_bound (h_arg_10560 : exists_char_zero_realization_1) (h_arg_8460 : cyclotomic_coordinates_under_substitution) (h_arg_7450 : exists_unique_coordinate_derivation) (h_arg_11115 : refined_point_equations_and_nonvanishing) (h_arg_11063 : coordinate_bound_of_derivation_vanishing) (h_loc_9068 : finite_scale_index)
    (h_loc_22039 : integral_denominator_condition) (h_cont_62 : dedekind_extension_hypothesis_4) (h_arg_1298 : residue_matrix_condition_6.M.number_field_valuation_condition_35) (h_le_5598 : residue_matrix_condition_6.M.analytic_index_list_1) (h_loc_17350 : residue_matrix_condition_6.M.valued_number_field_extension_property)
    (hX1 : exists_minor_with_bounded_coordinates_1) (hX2 : log_product_ratio_le_matrix_bound) (h_le_4943 : sum_finite_place_le_height) (h_arg_3287 : finite_place_local_scale_error_bound) (h_arg_146 : finite_place_local_scale_eval_bound) (h_arg_2741 : arithmetic_ideal_condition_1) : dedekind_integrality_condition_5 := by
  intro F _ _ y q hy hq ht K hK z δ ξ lam mu m h_le_6700 h_loc_19991 hS h_loc_8050 hlm hm
  classical
  have h_loc_2238 := residue_matrix_condition_6.E.polynomial_conversion_property_2
  have h_loc_14905 := residue_matrix_condition_6.X.height_one_prime_criterion
  have hδ : 1024 ≤ δ := hK.trans h_le_6700
  have hK1 : 1 ≤ K := by omega
  have h_loc_10337 : ∀ e, e ≤ 50000 → δ ^ e ≤ Core.valuation_intertwining_error_le K := fun e he =>
    NumberRingIdeals.power_le_valuation_error K δ e hK1 h_loc_19991 he
  have ten_101 : ∀ a b : ℕ, a ≤ b → δ ^ a ≤ δ ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have h_loc_21199 : ∀ a : ℕ, 2 * δ ^ a ≤ δ ^ (a + 1) := fun a => NumberRingIdeals.double_mul_pow_le_pow δ a (by omega)
  have h_loc_9470 : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have h_loc_13761 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have h_ne_zero_173 : 0 ≤ Height.logHeight (Core.paired_coordinate_vector y q) := logHeight_nonneg _
  have h_loc_2015 : ∀ i, ξ i = aeval (coordinate_combination y q) (mu i) := NumberRingIdeals.recover_coordinates_by_evaluation hS.2.1 ξ (coordinate_combination y q) hS.2.2.1
  have h_loc_5365 : ∀ w : HeightOneSpectrum (𝓞 F), (∀ i, w.valuation F (y i) ≤ 1) →
      (∀ i, w.valuation F (q i) ≤ 1) → ∀ i, w.valuation F (ξ i) ≤ 1 := by
    intro w hy' hq' i
    rw [h_loc_2015 i]
    exact NumberRingIdeals.valuation_aeval_int_mv_polynomial_le_one w _ (NumberRingIdeals.coordinate_valuation_le_one w y q hy' hq') _
  have h_loc_2509 : aeval ξ (bind₁ lam local_scale_system) = q 0 - y 0 := by
    rw [NumberRingIdeals.aeval_bind_of_aeval_eq ξ (coordinate_combination y q) lam hS.2.2.1, NumberRingIdeals.aeval_local_scale_eq_sub]
  obtain ⟨CyclotomicBaseField, _, _, η, hη⟩ := h_arg_10560 F (coordinate_combination y q) z δ ξ lam mu m hδ hS
  obtain ⟨h_arg_2988, h_arg_13880, h_arg_13783, h_ne_zero_1029, h_ne_zero_1216, -⟩ := h_arg_11115 F y q hy hq ht z δ ξ lam mu m hδ hS h_loc_8050 CyclotomicBaseField η hη
  have h_loc_16134 : ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField, derivation_coordinate_condition z η d i :=
    h_arg_7450 F CyclotomicBaseField z δ ξ m η hη
  let d : Fin 10 → Derivation ℚ CyclotomicBaseField CyclotomicBaseField := fun i =>
    if h : i.val < z then (h_loc_16134 i h).exists.choose else 0
  have hd : ∀ i : Fin 10, i.val < z → derivation_coordinate_condition z η (d i) i := by
    intro i h
    simp only [d, dif_pos h]
    exact (h_loc_16134 i h).exists.choose_spec
  by_cases h_mem_2233 : ∀ i : Fin 10, i.val < z → d i (cyclotomic_coordinate_map lam η 0) = 0
  · left
    have h := h_arg_11063 F y q z δ ξ lam mu m CyclotomicBaseField η d hδ hS hη hd h_mem_2233
    have hΘ : reindexed_weighted_element δ ≤ Core.valuation_intertwining_error_le K := by
      unfold reindexed_weighted_element
      exact h_loc_10337 20000 (by norm_num)
    exact h.trans (by exact_mod_cast hΘ)
  push Not at h_mem_2233
  obtain ⟨i0, mul_vec_mem_kernel, h_arg_12899⟩ := h_mem_2233
  have h_le_5012 : z ≤ 10 := hS.1
  have coordinate_height_bound_one : 1 ≤ z := by omega
  let w : Fin 10 := ⟨z - 1, by omega⟩
  have hw : w.val + 1 = z := by simp [w]; omega
  have hwz : w.val < z := by omega
  obtain ⟨N, lie_103, h_le_8308, h_le_2560, h_le_4828⟩ := h_loc_22039 F y q ht z δ ξ lam mu m hδ hS CyclotomicBaseField η hη
  have h_loc_18748 : (N.map (ev ξ)).eval (q 0 - y 0) = 0 := by
    rw [← h_loc_2509, NumberRingIdeals.eval_map_local_scale]
    apply NumberRingIdeals.transfer hη
    rw [← NumberRingIdeals.eval_map_local_scale, ← NumberRingIdeals.cyclotomic_value_eq_aeval_bind]
    exact h_le_4828

  by_cases hc0 : (N.coeff 0).totalDegree = 0
  · right; right
    intro S hSt
    have hC := totalDegree_eq_zero_iff_eq_C.mp hc0
    set n0 : ℤ := (N.coeff 0).coeff 0 with h_arg_6201
    have form_nonneg_of_mem : n0 ≠ 0 := by
      intro h
      apply lie_103
      rw [hC, h, map_zero]
    have hI := h_loc_14905 F S ξ (q 0 - y 0) N n0 form_nonneg_of_mem hC (fun w' hw' => by
      obtain ⟨hy', hq', ht', -⟩ := hSt w' hw' 0 (Nat.zero_le _)
      refine ⟨h_loc_5365 w' hy' hq', ht', ?_⟩
      rw [h_loc_18748]
      simp only [Core.finite_place_absolute_value, map_zero]
      exact AbsoluteValue.nonneg _ _)
    have hn : n0.natAbs ≤ 2 ^ (δ ^ 312) := by
      have h := (h_le_2560 0).2.2
      rw [hC, WeierstrassCoordinates_2.coefficient_complexity_constant] at h
      exact h
    rw [← Finset.sum_div] at hI ⊢
    exact NumberRingIdeals.index_le_height_div_add _ _ _ _ n0 (δ ^ 312) (Core.valuation_intertwining_error_le K) hI hn (h_loc_10337 312 (by norm_num)) form_nonneg_of_mem
      h_ne_zero_173 h_loc_9470 h_loc_13761

  have h_le_6229 : 0 < (N.coeff 0).totalDegree := Nat.pos_of_ne_zero hc0
  obtain ⟨c1, h_loc_6890, -, h_arg_3390, h_arg_2621⟩ := h_cont_62 F z δ ξ m CyclotomicBaseField η hη w hw (cyclotomic_coordinate_map lam η 0) d hd
    ⟨i0, mul_vec_mem_kernel, h_arg_12899⟩ (N.coeff 0) (h_le_2560 0).1 h_le_6229
  have hc1 : ∀ i, c1 i ≤ δ ^ 14 + 1 := fun i => (h_loc_6890 i).trans (by have := (h_le_2560 0).2.1; omega)
  let h_loc_10258 := modified_coordinate_tuple w c1 ξ
  let lam_fst := update_local_scales_1 w c1 lam
  let abs_stabilizer_coordinate_le_one := update_local_scales w c1 mu
  let m1 := update_local_scales_1 w c1 m
  let h_le_2666 : Fin 10 → CyclotomicBaseField := fun i => aeval η (triangular_coordinate_shear w c1 i)
  have hS1 : coordinate_polynomial_relations (coordinate_combination y q) z δ h_loc_10258 lam_fst abs_stabilizer_coordinate_le_one m1 :=
    (h_loc_9068 F (coordinate_combination y q) z δ ξ lam mu m hδ hS hlm hm w w c1 0 hwz hwz hc1 (fun _ => Nat.zero_le _)).1
  have level_ne_one : ∀ i, aeval h_loc_10258 (lam_fst i) = coordinate_combination y q i := hS1.2.2.1
  have h_le_3447 : cyclotomic_coordinate_condition z δ h_loc_10258 m1 h_le_2666 := h_arg_8460 F CyclotomicBaseField z δ ξ m η w c1 hwz hη
  have h_lt_42 : ∀ P : LocalScaleSystem, aeval h_le_2666 (bind₁ (finite_polynomial_system_estimate w c1) P) = aeval η P := fun P =>
    NumberRingIdeals.aeval_inverse_substitution h_loc_2238 η w c1 P
  have h_loc_3146 : ∀ P : LocalScaleSystem, aeval h_loc_10258 (bind₁ (finite_polynomial_system_estimate w c1) P) = aeval ξ P := fun P =>
    NumberRingIdeals.aeval_inverse_substitution h_loc_2238 ξ w c1 P
  have hy1 : cyclotomic_coordinate_map lam_fst h_le_2666 = cyclotomic_coordinate_map lam η := funext fun i => h_lt_42 _
  have tangent_size_one_of_height_axioms : cyclotomic_coordinate_vector lam_fst h_le_2666 = cyclotomic_coordinate_vector lam η := funext fun i => h_lt_42 _
  have mem_base_of_mem_dvr_localizations : cyclotomic_polynomial_value lam_fst h_le_2666 = cyclotomic_polynomial_value lam η := by simp only [cyclotomic_polynomial_value, hy1, tangent_size_one_of_height_axioms]
  have h_loc_3380 : ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField, derivation_coordinate_condition z h_le_2666 d i :=
    h_arg_7450 F CyclotomicBaseField z δ h_loc_10258 m1 h_le_2666 h_le_3447
  let d1 : Fin 10 → Derivation ℚ CyclotomicBaseField CyclotomicBaseField := fun i =>
    if h : i.val < z then (h_loc_3380 i h).exists.choose else 0
  have exists_normalized_moment_derivative : ∀ i : Fin 10, i.val < z → derivation_coordinate_condition z h_le_2666 (d1 i) i := by
    intro i h
    simp only [d1, dif_pos h]
    exact (h_loc_3380 i h).exists.choose_spec
  have h_ne_zero_386 : d1 w (cyclotomic_coordinate_map lam_fst h_le_2666 0) ≠ 0 := by
    rw [hy1]
    exact h_arg_2621 (d1 w) (exists_normalized_moment_derivative w hwz)
  by_cases szp_100 : ∀ i : Fin 10, i.val < z → residue_matrix_condition_6.M.IsUltrametricSeminorm (d1 i) (cyclotomic_coordinate_map lam_fst h_le_2666) 0
  · right; left
    exact NumberRingIdeals.integral_matrix_witness_mono y _ _ (h_loc_10337 14 (by norm_num))
      (h_le_5598 F y q hy hq ht z δ h_loc_10258 lam_fst abs_stabilizer_coordinate_le_one m1 hδ coordinate_height_bound_one hS1 CyclotomicBaseField h_le_2666 d1 h_le_3447 (by rw [hy1]; exact h_arg_2988)
        exists_normalized_moment_derivative w hw h_ne_zero_386 szp_100)
  push Not at szp_100
  obtain ⟨ist_101, hi1, h_arg_12967⟩ := szp_100
  obtain ⟨n, hn, -⟩ := h_arg_1298 CyclotomicBaseField (d1 ist_101) (cyclotomic_coordinate_map lam_fst h_le_2666) (by rw [hy1]; exact h_ne_zero_1029)
  obtain ⟨n', hn', -⟩ := h_arg_1298 CyclotomicBaseField (d1 ist_101) (cyclotomic_coordinate_vector lam_fst h_le_2666) (by rw [tangent_size_one_of_height_axioms]; exact h_ne_zero_1216)
  have hnn : n ≠ 0 := by
    rintro rfl
    exact h_arg_12967 hn
  have h_loc_4358 := h_loc_17350 F y q hy hq ht z δ h_loc_10258 lam_fst abs_stabilizer_coordinate_le_one m1 hδ coordinate_height_bound_one hS1 CyclotomicBaseField h_le_2666 d1 h_le_3447
    ⟨by rw [hy1]; exact h_arg_2988, by rw [tangent_size_one_of_height_axioms]; exact h_arg_13880⟩ exists_normalized_moment_derivative w hw h_ne_zero_386 ist_101 hi1 n n' hn hn' hnn
  let polynomial_continuation_holds : LocalScaleSystem →+* LocalScaleSystem := (bind₁ (finite_polynomial_system_estimate w c1)).toRingHom
  let N' := N.map polynomial_continuation_holds
  have h_loc_19282 : ∀ i, N'.coeff i = bind₁ (finite_polynomial_system_estimate w c1) (N.coeff i) := fun i => Polynomial.coeff_map _ _
  have number_field_polynomial_4 := fun H => h_loc_2238 10 w c1 (δ ^ 14 + 1) hc1 H
  have h_le_5917 : ∀ i, (N'.coeff i).totalDegree ≤ δ ^ 14 := fun i => by
    rw [h_loc_19282, (number_field_polynomial_4 _).1]
    exact (h_le_2560 i).2.1
  have h_le_3551 : ∀ i, coefficient_complexity (N'.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) := fun i => by
    rw [h_loc_19282]
    calc _ ≤ coefficient_complexity (N.coeff i) * (δ ^ 14 + 1 + 1) ^ (N.coeff i).totalDegree := (number_field_polynomial_4 _).2.2.1
      _ ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) := by
          apply Nat.mul_le_mul (h_le_2560 i).2.2
          calc (δ ^ 14 + 1 + 1) ^ (N.coeff i).totalDegree
              ≤ (δ ^ 14 + 2) ^ (N.coeff i).totalDegree := Nat.pow_le_pow_left (by omega) _
            _ ≤ (δ ^ 14 + 2) ^ (δ ^ 14) := Nat.pow_le_pow_right (by omega) (h_le_2560 i).2.1
  have h_subset_7 : ∀ i, (N'.coeff i).vars ⊆ digit_indices z := fun i => by
    rw [h_loc_19282]
    exact NumberRingIdeals.vars_bind_subset_digit_indices _ z w hwz (NumberRingIdeals.inverse_substitution_vars_subset w c1) _ (h_le_2560 i).1
  have h_loc_23205 : polynomial_variable_condition_1 w (N'.coeff 0) := by
    rw [h_loc_19282]
    exact h_arg_3390
  have h_le_6211 : N'.natDegree ≤ scaled_adjoint_representation_bound δ := Polynomial.natDegree_map_le.trans h_le_8308
  have h_loc_1369 : (N'.map (ev h_loc_10258)).eval (q 0 - y 0) = 0 := by
    rw [Polynomial.map_map]
    have : (ev h_loc_10258).comp polynomial_continuation_holds = ev ξ := RingHom.ext fun P => h_loc_3146 P
    rw [this]
    exact h_loc_18748
  have h_ne_zero_270 : cyclotomic_polynomial_value lam_fst h_le_2666 ≠ 0 := by
    rw [mem_base_of_mem_dvr_localizations]
    exact h_arg_13783
  obtain ⟨c, hc, height_cons_one_le_sum, h_arg_9351⟩ := hX1 F z δ h_loc_10258 lam_fst m1 hδ CyclotomicBaseField h_le_2666 h_le_3447 w hw (N'.coeff 0) h_loc_23205
    (h_le_5917 0) h_ne_zero_270 h_loc_4358
  obtain ⟨subset_polynomial, h_mem_1051, hPdeg, h_arg_2587, h_loc_23806, hcop⟩ := hX2 F y q z δ h_loc_10258 lam_fst abs_stabilizer_coordinate_le_one m1 hδ hS1 CyclotomicBaseField h_le_2666 h_le_3447
    w hw (N'.coeff 0) h_loc_23205 (h_le_5917 0) c hc h_ne_zero_270 height_cons_one_le_sum (fun nu π hp h0 => (h_arg_9351 nu π hp h0).2)
  have h_le_544 : subset_polynomial.leadingCoeff.totalDegree ≤ δ ^ 43 := by
    have := hPdeg subset_polynomial.natDegree le_rfl
    unfold Polynomial.leadingCoeff
    omega
  have h_le_6928 : coefficient_complexity subset_polynomial.leadingCoeff ≤ 2 ^ (δ ^ 892) :=
    (Finset.single_le_sum (f := fun n => coefficient_complexity (subset_polynomial.coeff n)) (fun n _ => Nat.zero_le _)
      (Finset.self_mem_range_succ subset_polynomial.natDegree)).trans h_arg_2587
  obtain ⟨α, β', h_loc_3241, h_loc_23535, h_ne_zero_1146, h_loc_8309, h_loc_3527, h_arg_5688, h_arg_11333, h_le_4205, h_loc_13390, h_arg_486⟩ :=
    h_le_4943 z δ w hw hδ (N'.coeff 0) subset_polynomial.leadingCoeff h_loc_23205 (h_le_5917 0) (h_le_3551 0) (h_mem_1051 _) h_le_544
      h_le_6928 hcop
  have h_loc_18698 : polynomial_map_of_coefficients subset_polynomial h_loc_10258 ((q 0 - y 0) ^ valuation_degree_cutoff δ) (aeval (coordinate_combination y q) (local_scale_system_1 (valuation_degree_cutoff δ) c)) = 0 := by
    have e1 : (q 0 - y 0) ^ valuation_degree_cutoff δ = aeval h_loc_10258 ((bind₁ lam_fst local_scale_system) ^ valuation_degree_cutoff δ) := by
      rw [map_pow, NumberRingIdeals.aeval_bind_of_aeval_eq h_loc_10258 _ lam_fst level_ne_one, NumberRingIdeals.aeval_local_scale_eq_sub]
    have e2 : aeval (coordinate_combination y q) (local_scale_system_1 (valuation_degree_cutoff δ) c) = aeval h_loc_10258 (bind₁ lam_fst (local_scale_system_1 (valuation_degree_cutoff δ) c)) :=
      (NumberRingIdeals.aeval_bind_of_aeval_eq h_loc_10258 _ lam_fst level_ne_one _).symm
    rw [e1, e2, NumberRingIdeals.subset_polynomial_expansion]
    apply NumberRingIdeals.transfer h_le_3447
    rw [← NumberRingIdeals.subset_polynomial_expansion, map_pow, ← NumberRingIdeals.cyclotomic_value_eq_aeval_bind]
    exact h_loc_23806

  have h_loc_6868 : ∀ w' : HeightOneSpectrum (𝓞 F), (∀ i, w'.valuation F (y i) ≤ 1) →
      (∀ i, w'.valuation F (q i) ≤ 1) → ∀ i, w'.valuation F (h_loc_10258 i) ≤ 1 := by
    intro w' hy' hq' i
    exact NumberRingIdeals.valuation_aeval_int_mv_polynomial_le_one w' ξ (h_loc_5365 w' hy' hq') _
  have hR : ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ w' ∈ S, ∀ T ≤ Core.valuation_intertwining_error_le K, Core.local_taylor_congruence w' y q T) → ∀ T', 1 ≤ T' →
      T' + valuation_degree_cutoff δ ≤ Core.valuation_intertwining_error_le K → ∀ w' ∈ S,
      Core.finite_place_absolute_value w' (((local_scale_polynomial_1 lam_fst (valuation_degree_cutoff δ) T' c N' subset_polynomial α β').map (ev h_loc_10258)).eval (q 0 - y 0)) ≤
        Core.finite_place_absolute_value w' (q 0 - y 0) ^ T' := by
    intro S hSt T' hT' h_le_1485 w' hw'
    obtain ⟨hy', hq', -, -⟩ := hSt w' hw' 0 (Nat.zero_le _)
    exact h_arg_146 F w' y q h_loc_10258 lam_fst level_ne_one (h_loc_6868 w' hy' hq') (valuation_degree_cutoff δ) T' c N' subset_polynomial α β' ht h_loc_1369 h_loc_18698
      (h_arg_3287 F w' y q (valuation_degree_cutoff δ) T' c hT' ht (hSt w' hw' _ h_le_1485))
  have h_le_3297 : 1 + valuation_degree_cutoff δ ≤ δ ^ 29 := by
    unfold valuation_degree_cutoff
    have h1 : 1 ≤ δ ^ 28 := Nat.one_le_pow _ _ (by omega)
    have : 2 * δ ^ 28 ≤ δ ^ 29 := h_loc_21199 28
    omega
  have h_le_2105 : subset_polynomial.natDegree ≤ δ ^ 43 := by
    have := hPdeg subset_polynomial.natDegree le_rfl
    omega
  by_cases h_arg_1474 : (α * N'.coeff 0 + β' * subset_polynomial.leadingCoeff).totalDegree = 0
  ·
    right; right
    intro S hSt
    have hC := totalDegree_eq_zero_iff_eq_C.mp h_arg_1474
    set nb : ℤ := (α * N'.coeff 0 + β' * subset_polynomial.leadingCoeff).coeff 0 with h_arg_20
    have hnb : nb ≠ 0 := by
      intro h
      apply h_ne_zero_1146
      rw [hC, h, map_zero]
    set n0 : ℤ := (((1 + valuation_degree_cutoff δ).factorial ^ subset_polynomial.natDegree : ℕ) : ℤ) * nb with h_arg_6201
    have form_nonneg_of_mem : n0 ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (pow_pos (Nat.factorial_pos _) _).ne') hnb
    have h_loc_16179 : (local_scale_polynomial_1 lam_fst (valuation_degree_cutoff δ) 1 c N' subset_polynomial α β').coeff 0 = C n0 := by
      rw [NumberRingIdeals.factorial_scaled_bezout_identity, hC, h_arg_6201, map_mul]
    have pol_110 : 1 + valuation_degree_cutoff δ ≤ Core.valuation_intertwining_error_le K := h_le_3297.trans (h_loc_10337 29 (by norm_num))
    have hI := h_loc_14905 F S h_loc_10258 (q 0 - y 0) (local_scale_polynomial_1 lam_fst (valuation_degree_cutoff δ) 1 c N' subset_polynomial α β') n0 form_nonneg_of_mem h_loc_16179
      (fun w' hw' => by
        obtain ⟨hy', hq', ht', -⟩ := hSt w' hw' 0 (Nat.zero_le _)
        refine ⟨h_loc_6868 w' hy' hq', ht', ?_⟩
        have h := hR S hSt 1 le_rfl pol_110 w' hw'
        rwa [pow_one] at h)
    have h_le_7058 : nb.natAbs ≤ 2 ^ (δ ^ 1530) := by
      have h := h_arg_486
      rw [hC, WeierstrassCoordinates_2.coefficient_complexity_constant] at h
      exact h
    have h_le_5527 : (1 + valuation_degree_cutoff δ).factorial ≤ 2 ^ ((1 + valuation_degree_cutoff δ) * (1 + valuation_degree_cutoff δ)) := by
      calc (1 + valuation_degree_cutoff δ).factorial ≤ (1 + valuation_degree_cutoff δ) ^ (1 + valuation_degree_cutoff δ) := Nat.factorial_le_pow _
        _ ≤ (2 ^ (1 + valuation_degree_cutoff δ)) ^ (1 + valuation_degree_cutoff δ) :=
            Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
        _ = 2 ^ ((1 + valuation_degree_cutoff δ) * (1 + valuation_degree_cutoff δ)) := (pow_mul 2 _ _).symm
    have hE : (1 + valuation_degree_cutoff δ) * (1 + valuation_degree_cutoff δ) * subset_polynomial.natDegree + δ ^ 1530 ≤ Core.valuation_intertwining_error_le K := by
      have h1 : (1 + valuation_degree_cutoff δ) * (1 + valuation_degree_cutoff δ) * subset_polynomial.natDegree ≤ δ ^ 29 * δ ^ 29 * δ ^ 43 :=
        Nat.mul_le_mul (Nat.mul_le_mul h_le_3297 h_le_3297) h_le_2105
      have h2 : δ ^ 29 * δ ^ 29 * δ ^ 43 ≤ δ ^ 1530 := by
        rw [← pow_add, ← pow_add]
        exact ten_101 _ _ (by norm_num)
      have h3 : 2 * δ ^ 1530 ≤ δ ^ 1531 := h_loc_21199 1530
      exact le_trans (by omega) (h_loc_10337 1531 (by norm_num))
    have hn : n0.natAbs ≤ 2 ^ ((1 + valuation_degree_cutoff δ) * (1 + valuation_degree_cutoff δ) * subset_polynomial.natDegree + δ ^ 1530) := by
      rw [h_arg_6201, Int.natAbs_mul, Int.natAbs_natCast, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left h_le_5527 _) h_le_7058
    rw [← Finset.sum_div] at hI ⊢
    exact NumberRingIdeals.index_le_height_div_add _ _ _ _ n0 _ (Core.valuation_intertwining_error_le K) hI hn hE form_nonneg_of_mem h_ne_zero_173 h_loc_9470 h_loc_13761
  have h_lt_167 : 0 < (α * N'.coeff 0 + β' * subset_polynomial.leadingCoeff).totalDegree := Nat.pos_of_ne_zero h_arg_1474
  obtain ⟨T', padic_field_derivation, hD0, hT', h_arg_5449, ThetaLevelHypotheses, h_arg_3564, h_arg_3989, h_arg_8871, h_loc_16694, h_arg_13858⟩ :=
    h_arg_2741 F y q z δ K h_loc_10258 lam_fst abs_stabilizer_coordinate_le_one m1 hK h_le_6700 hS1 w hw c1 hc1 c N' subset_polynomial α β' hc h_loc_23205 h_le_6211
      (fun i => ⟨h_subset_7 i, h_le_5917 i, h_le_3551 i⟩) h_mem_1051 hPdeg h_arg_2587 h_loc_3241 h_loc_23535 h_loc_3527 h_arg_5688 h_le_4205 h_loc_13390
      h_loc_8309 h_lt_167 h_arg_11333 h_loc_1369
  right; right
  intro S hSt
  have h_le_7526 : (bind₁ (triangular_coordinate_shear w c1) ThetaLevelHypotheses).totalDegree ≤ padic_field_derivation := by
    rw [(number_field_polynomial_4 ThetaLevelHypotheses).2.1]
    exact h_arg_8871
  have h_ne_zero_988 : bind₁ (triangular_coordinate_shear w c1) ThetaLevelHypotheses ≠ 0 := by
    intro h
    apply h_arg_3564
    rw [← NumberRingIdeals.bind_coordinates_inverse h_loc_2238 w c1 ThetaLevelHypotheses, h, map_zero]
  have h_subset_96 : (bind₁ (triangular_coordinate_shear w c1) ThetaLevelHypotheses).vars ⊆ digit_indices z :=
    NumberRingIdeals.vars_bind_subset_digit_indices _ z w hwz (NumberRingIdeals.coordinate_substitution_vars_subset w c1) _ h_arg_3989
  have com_102 : aeval ξ (bind₁ (triangular_coordinate_shear w c1) ThetaLevelHypotheses) = aeval h_loc_10258 ThetaLevelHypotheses := NumberRingIdeals.aeval_coordinate_substitution_1 ξ w c1 ThetaLevelHypotheses
  have eva_108 : aeval ξ (bind₁ (triangular_coordinate_shear w c1) ThetaLevelHypotheses) ≠ 0 := h_loc_8050 _ h_ne_zero_988 h_subset_96 h_loc_16694
  have h_le_8034 : 1 ≤ T' := by
    rw [hT']
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h_le_1485 : T' + valuation_degree_cutoff δ ≤ Core.valuation_intertwining_error_le K := by
    have h1 : valuation_degree_cutoff δ ≤ δ ^ 673 := by
      unfold valuation_degree_cutoff
      exact ten_101 _ _ (by norm_num)
    have h2 : 2 * δ ^ 673 ≤ δ ^ 674 := h_loc_21199 673
    exact le_trans (by omega) (h_loc_10337 674 (by norm_num))
  have h_mem_130 : ∀ w' ∈ S, Core.finite_place_absolute_value w' (aeval ξ (bind₁ (triangular_coordinate_shear w c1) ThetaLevelHypotheses)) ≤
      Core.finite_place_absolute_value w' (q 0 - y 0) ^ T' := by
    intro w' hw'
    obtain ⟨hy', hq', -, -⟩ := hSt w' hw' 0 (Nat.zero_le _)
    rw [com_102]
    exact h_arg_13858 w' (h_loc_6868 w' hy' hq') (hR S hSt T' h_le_8034 h_le_1485 w' hw')
  have h5 := number_field_height_one_condition_1 F y q ξ δ lam mu hS.2.1 hS.2.2.1 K padic_field_derivation T' _ S hK1 h_le_6700 hD0 hT' h_le_7526 h_loc_16694
    eva_108 h_mem_130
  have h_le_1350 : 2 * reindexed_weighted_element δ ≤ Core.valuation_intertwining_error_le K := by
    unfold reindexed_weighted_element
    have h : 2 * δ ^ 20000 ≤ δ ^ 20001 := h_loc_21199 20000
    exact h.trans (h_loc_10337 20001 (by norm_num))
  have h_loc_15743 : 2 * (reindexed_weighted_element δ : ℝ) ≤ (Core.valuation_intertwining_error_le K : ℝ) := by exact_mod_cast h_le_1350
  linarith


theorem dedekind_integrality_of_matrix_bound (h_loc_17350 : residue_matrix_condition_6.M.valued_number_field_extension_property) (hX2 : log_product_ratio_le_matrix_bound) (h_arg_2741 : arithmetic_ideal_condition_1) : dedekind_integrality_condition_5 :=
  modular_matrix_analytic_index_bound residue_matrix_condition_6.E.modular_polynomial_evaluation residue_matrix_condition_6.E.modular_polynomial_reduction_1 residue_matrix_condition_6.E.arithmetic_valuation_condition_holds_3 residue_matrix_condition_6.E.modular_polynomial_extension residue_matrix_condition_6.E.modular_number_field_polynomial_bound
    residue_matrix_condition_6.X.finite_scale_index_exists residue_matrix_condition_6.X.modular_number_field_polynomial_criterion residue_matrix_condition_6.X.modular_finite_field_criterion residue_matrix_condition_6.M.exists_unique_derivation_coefficients residue_matrix_condition_6.M.rational_box_index_reduction h_loc_17350
    residue_matrix_condition_6.X.exists_minor_bounded_coordinates hX2 residue_matrix_condition_6.X.finite_sum_identity residue_matrix_condition_6.X.modular_finite_place_estimate residue_matrix_condition_6.X.modular_local_scale_bound h_arg_2741

end residue_matrix_condition_6.X

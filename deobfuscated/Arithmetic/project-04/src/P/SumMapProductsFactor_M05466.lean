import Mathlib
import P.LogProductRatioLeMatrixBound_M49818

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X.DedekindPolynomial

open MvPolynomial NumberField IsDedekindDomain residue_matrix_condition_6.G residue_matrix_condition_6.E

noncomputable section

variable {F : Type*} [Field F]

theorem aeval_integral_coordinate (y q : Fin 5 → F) (i : Fin 5) : aeval (coordinate_combination y q) (integral_coordinate_polynomial i) = y i := by
  simp [integral_coordinate_polynomial, coordinate_combination]

theorem aeval_paired_coordinate (y q : Fin 5 → F) (i : Fin 5) : aeval (coordinate_combination y q) (fin_five_int_polynomial_family i) = q i := by
  simp only [fin_five_int_polynomial_family, coordinate_combination, aeval_X]
  exact Fin.append_right y q i

theorem aeval_bind_integral_coordinates (y q : Fin 5 → F) (b : Y) : aeval (coordinate_combination y q) (bind₁ integral_coordinate_polynomial b) = aeval y b := by
  simp only [aeval_bind₁, aeval_integral_coordinate]

theorem eval_first_coordinate_embedding (y q : Fin 5 → F) (b : Y) : aeval (coordinate_combination y q) (local_scale_at b) = aeval y b :=
  aeval_bind_integral_coordinates y q b

theorem aeval_local_eq_sub (y q : Fin 5 → F) : aeval (coordinate_combination y q) local_scale_system = q 0 - y 0 := by
  simp [local_scale_system, aeval_integral_coordinate, aeval_paired_coordinate]

theorem factorial_cast_ne_zero (F : Type*) [Field F] [CharZero F] (j : ℕ) : (j.factorial : F) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)

theorem eval_weighted_auxiliary_polynomial_1 [CharZero F] (y q : Fin 5 → F) (μ : ℕ) (i : Fin 5) :
    aeval (coordinate_combination y q) (weighted_auxiliary_polynomial μ i) = (μ.factorial : F) * q i -
      ∑ j ∈ Finset.range (μ + 1), ((μ.factorial : F) / (j.factorial : F)) *
        aeval y ((D ℤ)^[j] (X i)) * (q 0 - y 0) ^ j := by
  simp only [weighted_auxiliary_polynomial, map_sub, map_mul, map_natCast, map_sum, map_pow, aeval_paired_coordinate, aeval_integral_coordinate, aeval_bind_integral_coordinates]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ μ := by simpa [Nat.lt_succ_iff] using hj
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') (factorial_cast_ne_zero F j)]

theorem weighted_triple_sum_identity (y q : Fin 5 → F) (μ c : ℕ) :
    aeval (coordinate_combination y q) (local_scale_system_1 μ c) = (μ.factorial : F) * (q 0 - y 0) ^ (μ + 1) +
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * aeval (coordinate_combination y q) (weighted_auxiliary_polynomial μ (residue_matrix_condition_6.M.triple_index_map_2 i)) := by
  simp [local_scale_system_1, aeval_local_eq_sub]

theorem eval_local_scale_polynomial [CharZero F] (y q : Fin 5 → F) (μ T c : ℕ) (t : F) :
    (local_scale_polynomial μ T c).eval₂ (ev (coordinate_combination y q)) t = (μ.factorial : F) * T.factorial +
      ∑ i : Fin 3, ∑ j ∈ Finset.Ioo μ T, (c : F) ^ (i.val + 1) * μ.factorial *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (residue_matrix_condition_6.M.triple_index_map_2 i))) * t ^ (j - μ - 1) := by
  simp only [local_scale_polynomial, Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_C,
    Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  congr 1
  · simp [ev]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ T := (Finset.mem_Ioo.1 hj).2.le
  simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast, eval_first_coordinate_embedding, eq_intCast,
    Nat.cast_mul, Nat.cast_pow]
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') (factorial_cast_ne_zero F j)]
  simp

theorem sum_map_products_factor (μ T : ℕ) (h : μ < T) (f : ℕ → F) :
    ∑ j ∈ Finset.range T, f j = ∑ j ∈ Finset.range (μ + 1), f j + ∑ j ∈ Finset.Ioo μ T, f j := by
  rw [← Finset.sum_range_add_sum_Ico f (show μ + 1 ≤ T by omega)]
  congr 1

theorem factorial_taylor_remainder_identity [CharZero F] (μ T : ℕ) (h : μ < T) (t real_coordinate : F) (a : ℕ → F) :
    (T.factorial : F) * ((μ.factorial : F) * real_coordinate - ∑ j ∈ Finset.range (μ + 1),
        ((μ.factorial : F) / (j.factorial : F)) * a j * t ^ j) -
      t ^ (μ + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * ((T.factorial : F) / j.factorial) *
        a j * t ^ (j - μ - 1) =
    (μ.factorial : F) * ((T.factorial : F) * (real_coordinate - ∑ j ∈ Finset.range T, a j * t ^ j / (j.factorial : F))) := by
  have e1 : (T.factorial : F) * ∑ j ∈ Finset.range (μ + 1), ((μ.factorial : F) / (j.factorial : F)) * a j * t ^ j =
      ∑ j ∈ Finset.range (μ + 1), (μ.factorial : F) * (T.factorial : F) * (a j * t ^ j / (j.factorial : F)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : t ^ (μ + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * ((T.factorial : F) / j.factorial) *
        a j * t ^ (j - μ - 1) =
      ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * (T.factorial : F) * (a j * t ^ j / (j.factorial : F)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj : μ + 1 ≤ j := (Finset.mem_Ioo.1 hj).1
    have : t ^ j = t ^ (μ + 1) * t ^ (j - μ - 1) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  rw [sum_map_products_factor μ T h, mul_sub, e1, e2, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem local_scale_remainder_formula [CharZero F] (y q : Fin 5 → F) (μ T c : ℕ) (h : μ < T) (ht : q 0 - y 0 ≠ 0) :
    (T.factorial : F) * aeval (coordinate_combination y q) (local_scale_system_1 μ c) / (q 0 - y 0) ^ μ -
        (q 0 - y 0) * (local_scale_polynomial μ T c).eval₂ (ev (coordinate_combination y q)) (q 0 - y 0) =
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * (μ.factorial : F) *
        ((T.factorial : F) * (q (residue_matrix_condition_6.M.triple_index_map_2 i) - ∑ j ∈ Finset.range T,
          aeval y ((D ℤ)^[j] (X (residue_matrix_condition_6.M.triple_index_map_2 i))) * (q 0 - y 0) ^ j / (j.factorial : F))) / (q 0 - y 0) ^ μ := by
  have htm : (q 0 - y 0) ^ μ ≠ 0 := pow_ne_zero _ ht
  set t := q 0 - y 0 with h_arg_6956
  have hB : (local_scale_polynomial μ T c).eval₂ (ev (coordinate_combination y q)) t = (μ.factorial : F) * T.factorial +
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (residue_matrix_condition_6.M.triple_index_map_2 i))) * t ^ (j - μ - 1) := by
    rw [eval_local_scale_polynomial]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [← Finset.sum_div, eq_div_iff htm]
  calc _ = (T.factorial : F) * aeval (coordinate_combination y q) (local_scale_system_1 μ c) - t ^ (μ + 1) *
        (local_scale_polynomial μ T c).eval₂ (ev (coordinate_combination y q)) t := by rw [sub_mul, div_mul_cancel₀ _ htm]; ring
    _ = (T.factorial : F) * ∑ i : Fin 3, (c : F) ^ (i.val + 1) * aeval (coordinate_combination y q) (weighted_auxiliary_polynomial μ (residue_matrix_condition_6.M.triple_index_map_2 i)) -
        t ^ (μ + 1) * ∑ i : Fin 3, (c : F) ^ (i.val + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (residue_matrix_condition_6.M.triple_index_map_2 i))) * t ^ (j - μ - 1) := by
      rw [weighted_triple_sum_identity, hB]; ring
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_weighted_auxiliary_polynomial_1]
      linear_combination (c : F) ^ (i.val + 1) *
        factorial_taylor_remainder_identity μ T h t (q (residue_matrix_condition_6.M.triple_index_map_2 i)) (fun j => aeval y ((D ℤ)^[j] (X (residue_matrix_condition_6.M.triple_index_map_2 i))))

section Abs
variable {F : Type*} [Field F] [NumberField F]

theorem finite_place_sum_le_1 (w : HeightOneSpectrum (𝓞 F)) {ι : Type*} (s : Finset ι) (f : ι → F) (b : ℝ)
    (hb : 0 ≤ b) (h : ∀ i ∈ s, Core.finite_place_absolute_value w (f i) ≤ b) : Core.finite_place_absolute_value w (∑ i ∈ s, f i) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem finite_place_absolute_value_nat_cast_le_one (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) : Core.finite_place_absolute_value w (n : F) ≤ 1 :=
  NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F w n

theorem finite_place_int_le_one (w : HeightOneSpectrum (𝓞 F)) (n : ℤ) : Core.finite_place_absolute_value w (n : F) ≤ 1 :=
  NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F w n

theorem finite_place_absolute_value_mul (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.finite_place_absolute_value w (a * b) = Core.finite_place_absolute_value w a * Core.finite_place_absolute_value w b := AbsoluteValue.map_mul _ a b

theorem finite_place_div (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.finite_place_absolute_value w (a / b) = Core.finite_place_absolute_value w a / Core.finite_place_absolute_value w b := map_div₀ (NumberField.HeightOneSpectrum.adicAbv F w) a b

theorem finite_place_absolute_value_pow (w : HeightOneSpectrum (𝓞 F)) (a : F) (n : ℕ) :
    Core.finite_place_absolute_value w (a ^ n) = Core.finite_place_absolute_value w a ^ n := AbsoluteValue.map_pow _ a n

theorem finite_place_sub_comm (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.finite_place_absolute_value w (a - b) = Core.finite_place_absolute_value w (b - a) := AbsoluteValue.map_sub _ a b

end Abs

theorem finite_place_estimate : finite_place_local_scale_error_bound := by
  intro F _ _ w y q μ T' c hT' ht h_le_532
  rw [local_scale_remainder_formula y q μ (T' + μ) c (by omega) ht]
  refine finite_place_sum_le_1 w _ _ _ (by positivity) fun i _ => ?_
  obtain ⟨-, -, -, hE⟩ := h_le_532
  have h_loc_24041 := hE (residue_matrix_condition_6.M.triple_index_map_2 i) (by fin_cases i <;> simp [residue_matrix_condition_6.M.triple_index_map_2])
  have global_bound_of_local_estimates : 0 < Core.finite_place_absolute_value w (q 0 - y 0) := AbsoluteValue.pos _ ht
  rw [finite_place_div, finite_place_absolute_value_mul, finite_place_absolute_value_pow, div_le_iff₀ (pow_pos global_bound_of_local_estimates _), ← pow_add]
  have hc : Core.finite_place_absolute_value w ((c : F) ^ (i.val + 1) * (μ.factorial : F)) ≤ 1 := by
    have : (c : F) ^ (i.val + 1) * (μ.factorial : F) = ((c ^ (i.val + 1) * μ.factorial : ℕ) : F) := by
      push_cast; ring
    rw [this]; exact finite_place_absolute_value_nat_cast_le_one w _
  calc _ ≤ 1 * Core.finite_place_absolute_value w (q 0 - y 0) ^ (T' + μ) :=
        mul_le_mul hc h_loc_24041 (AbsoluteValue.nonneg _ _) zero_le_one
    _ = _ := one_mul _

section h_arg_8910
variable {F : Type*} [Field F] [NumberField F]

theorem finite_abs_le_one_of_valuation_le_one (w : HeightOneSpectrum (𝓞 F)) (x : F) (h : w.valuation F x ≤ 1) :
    Core.finite_place_absolute_value w x ≤ 1 := by
  have h1 := (WithZeroMulInt.toNNReal_le_one_iff
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).2 h
  show (NumberField.HeightOneSpectrum.adicAbv F w) x ≤ 1
  rw [NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast h1

theorem finite_place_aeval_le_one_1 (w : HeightOneSpectrum (𝓞 F)) (z : Fin 10 → F) (hz : ∀ i, Core.finite_place_absolute_value w (z i) ≤ 1)
    (P : LocalScaleSystem) : Core.finite_place_absolute_value w (aeval z P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using finite_place_int_le_one w a
  | add p r hp hr =>
    rw [map_add]
    exact (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le hp hr)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, finite_place_absolute_value_mul]
    exact mul_le_one₀ hp (AbsoluteValue.nonneg _ _) (hz i)

theorem eval_integral_norm_le_one (w : HeightOneSpectrum (𝓞 F)) (z : Fin 10 → F) (hz : ∀ i, Core.finite_place_absolute_value w (z i) ≤ 1)
    (p : Polynomial LocalScaleSystem) (t : F) (ht : Core.finite_place_absolute_value w t ≤ 1) : Core.finite_place_absolute_value w (p.eval₂ (ev z) t) ≤ 1 := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine finite_place_sum_le_1 w _ _ _ zero_le_one fun n _ => ?_
  rw [finite_place_absolute_value_mul, finite_place_absolute_value_pow]
  exact mul_le_one₀ (finite_place_aeval_le_one_1 w z hz _) (pow_nonneg (AbsoluteValue.nonneg _ _) _) (pow_le_one₀ (AbsoluteValue.nonneg _ _) ht)

theorem finite_place_pow_sub_pow_le (w : HeightOneSpectrum (𝓞 F)) (a b : F) (ha : Core.finite_place_absolute_value w a ≤ 1)
    (hb : Core.finite_place_absolute_value w b ≤ 1) (i : ℕ) : Core.finite_place_absolute_value w (a ^ i - b ^ i) ≤ Core.finite_place_absolute_value w (a - b) := by
  rw [← geom_sum₂_mul, finite_place_absolute_value_mul]
  have : Core.finite_place_absolute_value w (∑ j ∈ Finset.range i, a ^ j * b ^ (i - 1 - j)) ≤ 1 := by
    refine finite_place_sum_le_1 w _ _ _ zero_le_one fun j _ => ?_
    rw [finite_place_absolute_value_mul, finite_place_absolute_value_pow, finite_place_absolute_value_pow]
    exact mul_le_one₀ (pow_le_one₀ (AbsoluteValue.nonneg _ _) ha) (pow_nonneg (AbsoluteValue.nonneg _ _) _)
      (pow_le_one₀ (AbsoluteValue.nonneg _ _) hb)
  calc _ ≤ 1 * Core.finite_place_absolute_value w (a - b) := mul_le_mul_of_nonneg_right this (AbsoluteValue.nonneg _ _)
    _ = _ := one_mul _

end h_arg_8910

section NaturalScalarFamilyCondition
variable {F : Type*} [Field F]

theorem reversed_polynomial_vanishes_of_scaled_relation (k : ℕ) (b : ℕ → F) (ThetaTransformationLaw V s : F) (hs : s ≠ 0)
    (h : ∑ n ∈ Finset.range (k + 1), b n * s ^ n * V ^ (k - n) = 0) :
    ∑ i ∈ Finset.range (k + 1), b (k - i) * ThetaTransformationLaw ^ (k - i) * (ThetaTransformationLaw * V / s) ^ i = 0 := by
  have hsk : s ^ k ≠ 0 := pow_ne_zero _ hs
  have key : s ^ k * ∑ i ∈ Finset.range (k + 1), b (k - i) * ThetaTransformationLaw ^ (k - i) * (ThetaTransformationLaw * V / s) ^ i =
      ThetaTransformationLaw ^ k * ∑ n ∈ Finset.range (k + 1), b n * s ^ n * V ^ (k - n) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_range_reflect (fun n => ThetaTransformationLaw ^ k * (b n * s ^ n * V ^ (k - n)))]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
    have e1 : k + 1 - 1 - i = k - i := by omega
    have e2 : k - (k - i) = i := by omega
    have spe_100 : s ^ k = s ^ (k - i) * s ^ i := by rw [← pow_add]; congr 1; omega
    have finite_prime_condition_of_max_valuation_diff : ThetaTransformationLaw ^ k = ThetaTransformationLaw ^ (k - i) * ThetaTransformationLaw ^ i := by rw [← pow_add]; congr 1; omega
    simp only [e1, e2]
    rw [spe_100, finite_prime_condition_of_max_valuation_diff, div_pow, mul_pow]
    field_simp
  rw [h, mul_zero] at key
  exact (mul_eq_zero.1 key).resolve_left hsk

theorem eval_comp_bind (ξ x : Fin 10 → F) (lam : Fin 10 → LocalScaleSystem) (hx : ∀ i, aeval ξ (lam i) = x i) :
    (ev ξ).comp (bind₁ lam : LocalScaleSystem →ₐ[ℤ] LocalScaleSystem).toRingHom = ev x := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [ev]
  · intro i; simp [ev, hx]

theorem eval_mapped_local_scale_polynomial (ξ x : Fin 10 → F) (lam : Fin 10 → LocalScaleSystem) (hx : ∀ i, aeval ξ (lam i) = x i)
    (μ T' c : ℕ) (N subset_polynomial : Polynomial LocalScaleSystem) (α β' : LocalScaleSystem) (t : F) :
    ((local_scale_polynomial_1 lam μ T' c N subset_polynomial α β').map (ev ξ)).eval t =
      (((T' + μ).factorial : F) ^ subset_polynomial.natDegree) * aeval ξ α * (N.map (ev ξ)).eval t +
        aeval ξ β' * ∑ i ∈ Finset.range (subset_polynomial.natDegree + 1), aeval ξ (subset_polynomial.coeff (subset_polynomial.natDegree - i)) *
          ((T' + μ).factorial : F) ^ (subset_polynomial.natDegree - i) *
          (t * (local_scale_polynomial μ (T' + μ) c).eval₂ (ev x) t) ^ i := by
  have hb : ((local_scale_polynomial μ (T' + μ) c).map (bind₁ lam)).map (ev ξ) = (local_scale_polynomial μ (T' + μ) c).map (ev x) := by
    rw [Polynomial.map_map]
    congr 1
    exact eval_comp_bind ξ x lam hx
  simp only [local_scale_polynomial_1, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum,
    Polynomial.map_pow, Polynomial.map_X, hb, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_map]
  simp [ev]

end NaturalScalarFamilyCondition

theorem local_scale_finite_place_bound : finite_place_local_scale_eval_bound := by
  intro F _ _ w y q ξ lam hx hξ μ T' c N subset_polynomial α β' ht hN hP hcong
  have h_le_3961 : ∀ i, Core.finite_place_absolute_value w (ξ i) ≤ 1 := fun i => finite_abs_le_one_of_valuation_le_one w _ (hξ i)
  have hxa : ∀ i, Core.finite_place_absolute_value w (coordinate_combination y q i) ≤ 1 := fun i => by rw [← hx i]; exact finite_place_aeval_le_one_1 w ξ h_le_3961 _
  have global_bound_of_local_estimates : Core.finite_place_absolute_value w (q 0 - y 0) ≤ 1 := by rw [← aeval_local_eq_sub y q]; exact finite_place_aeval_le_one_1 w _ hxa _
  set t := q 0 - y 0 with h_arg_6956
  set B := (local_scale_polynomial μ (T' + μ) c).eval₂ (ev (coordinate_combination y q)) t with h_arg_8588
  set V := aeval (coordinate_combination y q) (local_scale_system_1 μ c) with h_arg_11849
  set k := subset_polynomial.natDegree with hk
  set ThetaTransformationLaw : F := ((T' + μ).factorial : F) with h_finite_34
  have h_le_6021 : Core.finite_place_absolute_value w (t * B) ≤ 1 := by
    rw [finite_place_absolute_value_mul]
    exact mul_le_one₀ global_bound_of_local_estimates (AbsoluteValue.nonneg _ _) (eval_integral_norm_le_one w _ hxa _ t global_bound_of_local_estimates)
  have htT : Core.finite_place_absolute_value w t ^ T' ≤ 1 := pow_le_one₀ (AbsoluteValue.nonneg _ _) global_bound_of_local_estimates
  have hua : Core.finite_place_absolute_value w (ThetaTransformationLaw * V / t ^ μ) ≤ 1 := by
    have : ThetaTransformationLaw * V / t ^ μ = (ThetaTransformationLaw * V / t ^ μ - t * B) + t * B := by ring
    rw [this]
    exact (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le (hcong.trans htT) h_le_6021)
  have hS0 := reversed_polynomial_vanishes_of_scaled_relation k (fun n => aeval ξ (subset_polynomial.coeff n)) ThetaTransformationLaw V (t ^ μ) (pow_ne_zero _ ht) hP
  rw [eval_mapped_local_scale_polynomial ξ (coordinate_combination y q) lam hx, hN, mul_zero, zero_add, finite_place_absolute_value_mul]
  refine (mul_le_of_le_one_left (AbsoluteValue.nonneg _ _) (finite_place_aeval_le_one_1 w ξ h_le_3961 β')).trans ?_
  rw [← sub_zero (∑ i ∈ Finset.range (k + 1), _), ← hS0, ← Finset.sum_sub_distrib]
  refine finite_place_sum_le_1 w _ _ _ (pow_nonneg (AbsoluteValue.nonneg _ _) _) fun i _ => ?_
  rw [← mul_sub, finite_place_absolute_value_mul]
  have h1 : Core.finite_place_absolute_value w (aeval ξ (subset_polynomial.coeff (k - i)) * ThetaTransformationLaw ^ (k - i)) ≤ 1 := by
    rw [finite_place_absolute_value_mul, finite_place_absolute_value_pow]
    exact mul_le_one₀ (finite_place_aeval_le_one_1 w ξ h_le_3961 _) (pow_nonneg (AbsoluteValue.nonneg _ _) _)
      (pow_le_one₀ (AbsoluteValue.nonneg _ _) (finite_place_absolute_value_nat_cast_le_one w _))
  have h2 : Core.finite_place_absolute_value w ((t * B) ^ i - (ThetaTransformationLaw * V / t ^ μ) ^ i) ≤ Core.finite_place_absolute_value w t ^ T' := by
    refine (finite_place_pow_sub_pow_le w _ _ h_le_6021 hua i).trans ?_
    rw [finite_place_sub_comm]
    exact hcong
  calc _ ≤ 1 * Core.finite_place_absolute_value w t ^ T' := mul_le_mul h1 h2 (AbsoluteValue.nonneg _ _) zero_le_one
    _ = _ := one_mul _

end
end residue_matrix_condition_6.X.DedekindPolynomial

namespace residue_matrix_condition_6.X

theorem modular_finite_place_estimate : residue_matrix_condition_6.X.finite_place_local_scale_error_bound := residue_matrix_condition_6.X.DedekindPolynomial.finite_place_estimate

theorem modular_local_scale_bound : residue_matrix_condition_6.X.finite_place_local_scale_eval_bound := residue_matrix_condition_6.X.DedekindPolynomial.local_scale_finite_place_bound

end residue_matrix_condition_6.X

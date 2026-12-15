module
public import P.RowSubstitutionEqSum_M51930
public import P.EvalSumElimEqAlgebraMapMul_M21259
public import P.SubmoduleMapSmul_M11413
public import P.SubmoduleMapSmul_M52716
public import P.GeneratedSublatticeLift_M40719
public import P.TransformedDerivativeBound_M27898
public import P.PairedIntegralsNonneg_M75000
public import P.IntegralMulShiftBound_M74301
public import P.SumLogBoundsLe_M67196
public import P.StatisticEqNegSumHeight_M81746
public import P.SmulEqLeftMulMatrix_M44585

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring

open Ari_102 com_125 com_125.Field MetricCone
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

def height_statistic_bound (k H : ℕ) (C : ℝ) : Prop :=
  ∀ (E : h.IntegralUnimodularLifts k) (R : ℕ), E.H ≤ H → E.uniform_polynomial_criterion (0, 1) → 1 ≤ R → (∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) R) →
    h.height_1 (E.exi_113 (0, 1)) ≤ ∑ v, h.height_1 (E.z v) + C * ∑ v, isi_100 (E.z v) ^ 2 + C * R * Real.log (2 * R)

def finite_place_size_condition (k H finite_place_sum : ℕ) (C : ℝ) : Prop :=
  ∀ (E : h.IntegralUnimodularLifts k) (s : 𝓞 L) (R : ℕ), E.H ≤ H → NumberField.house ((s : 𝓞 L) : L) ≤ finite_place_sum →
    E.uniform_polynomial_criterion (((s : 𝓞 L) : L), 1) → 1 ≤ R → (∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) R) →
      h.height_1 (E.exi_113 (((s : 𝓞 L) : L), 1)) ≤
        ∑ v, h.height_1 (E.z v) + C * ∑ v, isi_100 (E.z v) ^ 2 + C * R * Real.log (2 * R)

theorem aeval_preserves_congruence (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ height_statistic_bound h k H C := by
  obtain ⟨OrthogonalParitySystem, h_le_350, htop⟩ := lift_statistic_le h k H
  obtain ⟨BoundedProjectionData, hCs, hsum⟩ := transformed_derivative_bound h k H
  obtain ⟨Cb, h_loc_3918, hbase⟩ := coordinate_derivative_lower_bound_1 h k H
  have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * BoundedProjectionData + 4 * OrthogonalParitySystem + 6 * BoundedProjectionData + Cb / Real.log 2, by positivity, fun E R hH h₀ hR hz => ?_⟩
  have hfin : ∀ v, h.type_a_weight_parity_condition (E.z v) := E.fin
  set ν := Nat.clog 2 R with hν
  have h_loc_6735 : R ≤ 2 ^ ν := Nat.le_pow_clog (by norm_num) R
  have h_loc_1580 : 2 ^ ν ≤ 2 * R := by
    by_cases hR1 : R = 1
    · subst hR1
      simp [hν]
    · have h1 : 2 ^ ν.pred < R := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
      have hpos : ν ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at h_loc_6735
        omega
      have e : ν = ν.pred + 1 := (Nat.succ_pred_eq_of_ne_zero hpos).symm
      rw [e, pow_succ]
      omega
  have h_mem_1236 : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (2 ^ ν) := fun v => (hz v).mono h_loc_6735
  have hzI : ∀ v, ∃ R' : ℕ, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) R' := fun v => ⟨R, hz v⟩
  set T : ℕ → Fin k → ℝ := fun i v => ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)),
    (Fin_101.eta_100 ((E.z v).step (a : ℝ)) + 1 - Fin_101.eta_100 ((E.z v).step (1 - (a : ℝ)))) with hT
  set f : ℕ → ℝ := fun i => det_linear_evaluations_eq_det_mul_det h E (transform_model_tuple h E.z (2 ^ i)) (2 ^ i) with hf
  have exists_square_parameter_configuration : ∀ i, f i - BoundedProjectionData * (2 : ℝ) ^ i * ∑ v, T i v - BoundedProjectionData * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) ≤
      f (i + 1) := by
    intro i
    have key := hsum E hH h₀ E.z hfin hzI (2 ^ i) Nat.one_le_two_pow
    rw [show 2 * 2 ^ i = 2 ^ (i + 1) by ring] at key
    have e : ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ i := by push_cast; ring
    rw [e] at key
    exact key
  have hchain : ∀ n, f 0 - ∑ i ∈ Finset.range n,
      (BoundedProjectionData * (2 : ℝ) ^ i * ∑ v, T i v + BoundedProjectionData * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)) ≤ f n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [exists_square_parameter_configuration n]
  have h_loc_2107 : -Cb ≤ f 0 := by
    have := hbase E hH h₀ E.z hfin
    simpa [hf] using this
  have h_le_3629 : siegel_geometry_of_analytic_data h (transform_model_tuple h E.z (2 ^ ν)) (2 ^ ν) = siegel_geometry_of_analytic_data h E.z (2 ^ ν) := by
    unfold siegel_geometry_of_analytic_data transform_model_tuple
    congr 1
    funext p
    rw [Mri_100.truncated_filtration_step]
    have hp : (p.2 : ℕ) < 2 * 2 ^ ν := p.2.isLt
    have hp' : ((p.2 : ℕ) : ℝ) < 2 * (2 : ℝ) ^ ν := by exact_mod_cast hp
    have c1 : ¬ (((2 ^ ν : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) ≤ -(((2 ^ ν : ℕ) : ℝ≥0) : ℝ)) := by
      push_cast
      linarith
    have c2 : ((2 ^ ν : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) ≤ (((2 ^ ν : ℕ) : ℝ≥0) : ℝ) := by
      push_cast
      linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ _)]
    rw [if_neg c1, if_pos c2]
  have hfν : f ν = h.finite_model_statistic (lift_subspace_1 h E E.z (2 ^ ν)) - h.finite_model_statistic (siegel_geometry_of_analytic_data h E.z (2 ^ ν)) := by
    simp only [hf, det_linear_evaluations_eq_det_mul_det, lift_subspace_1, recursive_weight_bound]
    rw [h_le_3629]
  have h_mem_1482 := htop E hH h₀ (2 ^ ν) Nat.one_le_two_pow h_mem_1236
  have hvb := statistic_eq_neg_sum_height h E.z hfin (2 ^ ν) h_mem_1236
  set N : ℝ := ∑ v, isi_100 (E.z v) ^ 2 with hN
  have lie_103 : 0 ≤ N := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hnorm : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v ≤ 4 * N := by
    calc ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v
        = ∑ i ∈ Finset.range ν, ∑ v, (2 : ℝ) ^ i * T i v :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ v, ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * T i v := Finset.sum_comm
      _ ≤ ∑ v, 4 * isi_100 (E.z v) ^ 2 :=
          Finset.sum_le_sum fun v _ => step_mass_comparison h (E.z v) (hfin v) ν
      _ = 4 * N := by rw [hN, Finset.mul_sum]
  have h_loc_15205 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h_loc_21406 : ((2 : ℝ) ^ ν) ≤ 2 * R := by exact_mod_cast h_loc_1580
  have h_le_2760 : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num)
  have h_le_6194 : Real.log 2 ≤ Real.log (2 * R) := Real.log_le_log (by norm_num) (by linarith)
  have h_loc_24386 : 0 ≤ (R : ℝ) * Real.log (2 * R) := mul_nonneg (by linarith) (by linarith)
  have h_loc_24468 : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i ≤ (2 : ℝ) ^ ν := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    norm_num
  have h_le_4077 : Real.log (4 * (2 : ℝ) ^ ν) ≤ 3 * Real.log (2 * R) := by
    calc Real.log (4 * (2 : ℝ) ^ ν) ≤ Real.log (4 * (2 * R)) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = 2 * Real.log 2 + Real.log (2 * R) := by
          rw [Real.log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          push_cast
          ring
      _ ≤ 3 * Real.log (2 * R) := by linarith
  have h_loc_19303 : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) ≤
      6 * ((R : ℝ) * Real.log (2 * R)) := by
    have hlo_200 : 0 ≤ Real.log (4 * (2 : ℝ) ^ ν) := Real.log_nonneg (by nlinarith)
    calc ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)
        ≤ ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ ν) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Real.log_le_log (by positivity) ?_
          have : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ ν :=
            pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hi).le
          linarith
      _ = (∑ i ∈ Finset.range ν, (2 : ℝ) ^ i) * Real.log (4 * (2 : ℝ) ^ ν) := by rw [Finset.sum_mul]
      _ ≤ (2 : ℝ) ^ ν * Real.log (4 * (2 : ℝ) ^ ν) := mul_le_mul_of_nonneg_right h_loc_24468 hlo_200
      _ ≤ (2 * R) * (3 * Real.log (2 * R)) := mul_le_mul h_loc_21406 h_le_4077 hlo_200 (by linarith)
      _ = 6 * ((R : ℝ) * Real.log (2 * R)) := by ring
  have hcast : (((2 ^ ν : ℕ) : ℝ)) = (2 : ℝ) ^ ν := by push_cast; ring
  have h_loc_8721 : OrthogonalParitySystem * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * ((2 ^ ν : ℕ) : ℝ)) ≤ 4 * OrthogonalParitySystem * ((R : ℝ) * Real.log (2 * R)) := by
    rw [hcast]
    have hl : Real.log (2 * (2 : ℝ) ^ ν) ≤ 2 * Real.log (2 * R) := by
      calc Real.log (2 * (2 : ℝ) ^ ν) ≤ Real.log (2 * (2 * R)) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log (2 * R) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 2 * Real.log (2 * R) := by linarith
    have hlo_200 : 0 ≤ Real.log (2 * (2 : ℝ) ^ ν) := Real.log_nonneg (by linarith)
    calc OrthogonalParitySystem * (2 : ℝ) ^ ν * Real.log (2 * (2 : ℝ) ^ ν) = OrthogonalParitySystem * ((2 : ℝ) ^ ν * Real.log (2 * (2 : ℝ) ^ ν)) := by ring
      _ ≤ OrthogonalParitySystem * ((2 * R) * (2 * Real.log (2 * R))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h_loc_21406 hl hlo_200 (by linarith)) h_le_350
      _ = 4 * OrthogonalParitySystem * ((R : ℝ) * Real.log (2 * R)) := by ring
  have dedekind_bound_of_eliminant : Cb ≤ Cb / Real.log 2 * ((R : ℝ) * Real.log (2 * R)) := by
    have h1 : Real.log 2 ≤ (R : ℝ) * Real.log (2 * R) := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ exc_100]
    exact mul_le_mul_of_nonneg_left h1 h_loc_3918
  have hc := hchain ν
  have hsplit : ∑ i ∈ Finset.range ν,
      (BoundedProjectionData * (2 : ℝ) ^ i * ∑ v, T i v + BoundedProjectionData * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)) =
      BoundedProjectionData * ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v +
        BoundedProjectionData * ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit] at hc
  have t1 := mul_le_mul_of_nonneg_left hnorm hCs
  have t2 := mul_le_mul_of_nonneg_left h_loc_19303 hCs
  have matrix_submodule_bound_combined : 0 ≤ (4 * OrthogonalParitySystem + 6 * BoundedProjectionData + Cb / Real.log 2) * N := by positivity
  have integral_base_of_positive_level : 0 ≤ 4 * BoundedProjectionData * ((R : ℝ) * Real.log (2 * R)) := by positivity
  rw [hfν] at hc
  rw [hvb] at hc
  nlinarith [h_mem_1482, h_loc_8721, dedekind_bound_of_eliminant, h_loc_2107, hc, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level]

theorem eval_at_active_index (k H finite_place_sum : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ finite_place_size_condition h k H finite_place_sum C := by
  obtain ⟨C, hC, h_cont_63⟩ := aeval_preserves_congruence h k (2 * H * (1 + finite_place_sum))
  refine ⟨C, hC, fun E s R hH hs hoff hR hz => ?_⟩
  set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![1, s; 0, 1] with h_arg_3359
  have hγ : γ.det = 1 := by simp [γ, Matrix.det_fin_two_of]
  set hs' := NumberField.house (s : L)
  have hs0 : 0 ≤ hs' := NumberField.house_nonneg _
  have e1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
  have e0 : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
  have h_loc_15429 : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ 1 + hs' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [γ, hs', e1, e0] <;> linarith
  have h_loc_2273 : (E.H : ℝ) ≤ H := by exact_mod_cast hH
  have hsr : hs' ≤ finite_place_sum := hs
  have number_field_polynomial_4 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h_loc_576 : ∀ v i j, NumberField.house (((E.exists_factorial_unit_threshold_of_std v * γ) i j : 𝓞 L) : L) ≤ ((2 * H * (1 + finite_place_sum) : ℕ) : ℝ) := by
    intro v i j
    have e : (((E.exists_factorial_unit_threshold_of_std v * γ) i j : 𝓞 L) : L) = ((E.exists_factorial_unit_threshold_of_std v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
        ((E.exists_factorial_unit_threshold_of_std v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
    rw [e]
    refine (NumberField.house_add_le _ _).trans ?_
    refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
    have h1 := E.bound v i 0
    have h2 := E.bound v i 1
    have g1 := h_loc_15429 0 j
    have g2 := h_loc_15429 1 j
    have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
    have power_growth_estimate_of_le_pow := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
    have m1 := NumberField.house_nonneg ((E.exists_factorial_unit_threshold_of_std v i 0 : 𝓞 L) : L)
    have dot_product_singleton_words := NumberField.house_nonneg ((E.exists_factorial_unit_threshold_of_std v i 1 : 𝓞 L) : L)
    push_cast
    have h_ne_zero_173 : (0 : ℝ) ≤ H := by linarith
    nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 power_growth_estimate_of_le_pow (by linarith),
      mul_le_mul h_loc_2273 (by linarith : 1 + hs' ≤ 1 + (finite_place_sum : ℝ)) (by linarith) h_ne_zero_173]
  have hle_101 : 1 ≤ 2 * H * (1 + finite_place_sum) := by
    have := E.one_le
    have : 1 ≤ H := le_trans this hH
    nlinarith
  have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((s : L), 1) := by simp [γ]
  have h_loc_8203 : E.uniform_polynomial_criterion (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hoff
  have key := h_cont_63 (AdelicHeight.move h E γ hγ _ hle_101 h_loc_576) R (AdelicHeight.move_height_eq E γ hγ _ hle_101 h_loc_576).le
    (AdelicHeight.unimodular_lift_house_bound E γ hγ _ hle_101 h_loc_576 h_loc_8203) hR hz
  rw [AdelicHeight.move_polynomial_criterion E γ hγ _ hle_101 h_loc_576 h_loc_8203, hcol, AdelicHeight.move_z] at key
  exact key

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring

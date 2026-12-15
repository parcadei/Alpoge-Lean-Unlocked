module

public import P.ParameterIdentities_M29847
import P.ValMono_M81603
import P.ResidueWeightEqSucc_M71103

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone MeasureTheory

theorem h_arg_5339.sum_sq_sub_by_parts (V : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), (V j - V (j + 1)) * (j : ℝ) ^ 2 =
      ∑ n ∈ Finset.range M, (2 * (n : ℝ) + 1) * V (n + 1) - (M : ℝ) ^ 2 * V (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast
    ring

namespace IntegralNodeData

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

theorem valuation_bound_eq_mul : F.E.arithmetic_compatibility_of_three_comparisons = k * F.local_pair_relation := by
  simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, F.r_eq_of_denominator_ne_zero]

theorem binary_monomial_row_map_1 {p : ℚ × ℚ} (hp : F.E.uniform_polynomial_criterion p) (a : ℝ) :
    ((F.E.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons).step a =
      (F.E.map_111 ((2 * (F.E.arithmetic_compatibility_of_three_comparisons : ℤ) - ⌈a⌉ + 1).toNat)).map (binary_monomial_row p _) := by
  rw [Mri_100.shift_step, F.E.toData_1.step_eq_map_binary_monomial hp]
  have h : F.E.toData_1.exists_common_coordinate_indexing (a - (F.E.arithmetic_compatibility_of_three_comparisons : ℝ)) = (2 * (F.E.arithmetic_compatibility_of_three_comparisons : ℤ) - ⌈a⌉ + 1).toNat := by
    simp only [weighted_atlas_transform.Data_1.exists_common_coordinate_indexing, Int.ceil_sub_natCast]
    congr 1
    ring
  rw [h]

theorem valuation_step_eq {p : ℚ × ℚ} (hp : F.E.uniform_polynomial_criterion p) {a b : ℝ} (h : ⌈a⌉ = ⌈b⌉) :
    ((F.E.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons).step a = ((F.E.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons).step b := by
  rw [F.binary_monomial_row_map_1 hp, F.binary_monomial_row_map_1 hp, h]

theorem step_value_eq_top {p : ℚ × ℚ} (hp : F.E.uniform_polynomial_criterion p) {a : ℝ} (ha : a ≤ 0) :
    val (((F.E.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons).step a) = val (⊤ : A.M.Sub Unit) := by
  have hc : ⌈a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using ha)
  rw [F.binary_monomial_row_map_1 hp, F.E.toData_1.binary_monomial_map_eq_top hp (by omega)]

theorem step_value_eq_zero {p : ℚ × ℚ} (hp : F.E.uniform_polynomial_criterion p) {a : ℝ} (ha : 2 * (F.E.arithmetic_compatibility_of_three_comparisons : ℝ) < a) :
    val (((F.E.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons).step a) = 0 := by
  have hc : 2 * (F.E.arithmetic_compatibility_of_three_comparisons : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; exact ha)
  have h0 : (2 * (F.E.arithmetic_compatibility_of_three_comparisons : ℤ) - ⌈a⌉ + 1).toNat = 0 := by omega
  rw [F.binary_monomial_row_map_1 hp, Fin_101.val_eq_ratio_multiplier, F.E.toData_1.rank_map_eval_eq hp, h0]
  simp [weighted_atlas_transform.Data_1.lie_representation_of_adjoint_generation]

theorem adjoint_reflection_index {p : ℚ × ℚ} (hp : F.E.uniform_polynomial_criterion p) {n : ℕ} (hn : n < 2 * F.E.arithmetic_compatibility_of_three_comparisons) :
    val (((F.E.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons).step ((n : ℝ) + 1)) = F.E.lie_representation_of_adjoint_generation (2 * F.E.arithmetic_compatibility_of_three_comparisons - n) := by
  rw [F.binary_monomial_row_map_1 hp, Fin_101.val_eq_ratio_multiplier, F.E.toData_1.rank_map_eval_eq hp]
  have h1 : ⌈(n : ℝ) + 1⌉ = (n : ℤ) + 1 := by rw [Int.ceil_add_one, Int.ceil_natCast]
  rw [h1]
  congr 1
  omega

theorem adjoint_generation_nonneg {p : ℚ × ℚ} (hp : F.E.uniform_polynomial_criterion p) (e : ℕ) : 0 ≤ F.E.lie_representation_of_adjoint_generation e := by
  rw [← F.E.toData_1.rank_map_eval_eq hp e, ← Fin_101.val_eq_ratio_multiplier]
  exact Mri_100.padic_val_rat_nonneg_of_abs_le_one _

theorem adjoint_bound_le_one {p : ℚ × ℚ} (hp : F.E.uniform_polynomial_criterion p) (e : ℕ) : F.E.lie_representation_of_adjoint_generation e ≤ 1 := by
  rw [← F.E.toData_1.rank_map_eval_eq hp e, ← Fin_101.val_eq_ratio_multiplier, ← A.mass, ← Fin_101.weight_integral_eq_double_sum]
  exact Mri_100.val_le_total _

theorem adjoint_generation_shift {p : ℚ × ℚ} (hp : F.E.uniform_polynomial_criterion p) :
    isi_100 ((F.E.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) ^ 2 =
      ∑ n : Fin (k * (2 * F.local_pair_relation)), (2 * (n : ℝ) + 1) * F.E.lie_representation_of_adjoint_generation ((k * (2 * F.local_pair_relation)) - n) := by
  have hN : k * (2 * F.local_pair_relation) = 2 * F.E.arithmetic_compatibility_of_three_comparisons := by rw [F.valuation_bound_eq_mul]; ring
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ, V = fun j : ℕ => val (((F.E.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons).step (j : ℝ)) := ⟨_, rfl⟩
  have hw : ∀ j : ℕ, 0 ≤ V j - V (j + 1) := fun j => by
    rw [hV]
    dsimp only
    push_cast
    exact sub_nonneg.2 (Mri_100.val_mono (((F.E.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons).anti (by linarith)))
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ,
      μ = ∑ j ∈ Finset.range (2 * F.E.arithmetic_compatibility_of_three_comparisons + 1), ENNReal.ofReal (V j - V (j + 1)) • Measure.dirac (j : ℝ) :=
    ⟨_, rfl⟩
  haveI : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.2 fun j _ => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have h_loc_11455 : ((F.E.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons).exists_computable_theta_level = μ := by
    refine Mri_100.mee_100 _ fun a => ?_
    have h_loc_5629 : ∀ j ∈ Finset.range (2 * F.E.arithmetic_compatibility_of_three_comparisons + 1),
        (ENNReal.ofReal (V j - V (j + 1)) • Measure.dirac (j : ℝ)) (Set.Ici a) =
          ENNReal.ofReal (val (((F.E.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons).step (max a (j : ℝ))) -
            val (((F.E.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons).step (max a ((j + 1 : ℕ) : ℝ)))) := by
      intro j _
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ici, hV]
      dsimp only
      push_cast
      by_cases haj : a ≤ (j : ℝ)
      · rw [Set.indicator_of_mem (show (j : ℝ) ∈ Set.Ici a from haj), Pi.one_apply, mul_one,
          max_eq_right haj, max_eq_right (by linarith)]
      · push_neg at haj
        rw [Set.indicator_of_notMem (show (j : ℝ) ∉ Set.Ici a from not_le.2 haj), mul_zero,
          max_eq_left haj.le]
        by_cases harnack_imaginary_part : a ≤ (j : ℝ) + 1
        · have h1 : ⌈a⌉ = (j : ℤ) + 1 := by
            rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
          have h2 : ⌈(j : ℝ) + 1⌉ = (j : ℤ) + 1 := by rw [Int.ceil_add_one, Int.ceil_natCast]
          rw [max_eq_right harnack_imaginary_part, F.valuation_step_eq hp (h1.trans h2.symm), sub_self, ENNReal.ofReal_zero]
        · push_neg at harnack_imaginary_part
          rw [max_eq_left harnack_imaginary_part.le, sub_self, ENNReal.ofReal_zero]
    have hnn : ∀ j ∈ Finset.range (2 * F.E.arithmetic_compatibility_of_three_comparisons + 1),
        0 ≤ val (((F.E.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons).step (max a (j : ℝ))) -
          val (((F.E.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons).step (max a ((j + 1 : ℕ) : ℝ))) := fun j _ =>
      sub_nonneg.2 (Mri_100.val_mono (((F.E.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons).anti
        (max_le_max le_rfl (by push_cast; linarith))))
    rw [measureReal_def, hμ, Measure.finsetSum_apply, Finset.sum_congr rfl h_loc_5629,
      ← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]
    have h_mem_1115 := Finset.sum_range_sub'
      (fun j : ℕ => val (((F.E.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons).step (max a (j : ℝ)))) (2 * F.E.arithmetic_compatibility_of_three_comparisons + 1)
    rw [h_mem_1115, F.step_value_eq_zero hp (a := max a ((2 * F.E.arithmetic_compatibility_of_three_comparisons + 1 : ℕ) : ℝ))
      (lt_of_lt_of_le (by push_cast; linarith) (le_max_right _ _)), sub_zero]
    by_cases ha : a ≤ 0
    · rw [Nat.cast_zero, max_eq_right ha, F.step_value_eq_top hp le_rfl, F.step_value_eq_top hp ha]
    · push_neg at ha
      rw [Nat.cast_zero, max_eq_left ha.le]
  rw [Mri_100.norm_sq_eq_integral_sq, h_loc_11455, hμ,
    integral_finsetSum_measure (fun j _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  rw [Finset.sum_congr rfl fun j _ => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw j), smul_eq_mul]]
  rw [h_arg_5339.sum_sq_sub_by_parts V (2 * F.E.arithmetic_compatibility_of_three_comparisons)]
  have hV0 : V (2 * F.E.arithmetic_compatibility_of_three_comparisons + 1) = 0 := by
    rw [hV]
    exact F.step_value_eq_zero hp (by push_cast; linarith)
  rw [hV0, mul_zero, sub_zero,
    Fin.sum_univ_eq_sum_range (fun n => (2 * (n : ℝ) + 1) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n)), hN]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [hV]
  dsimp only
  push_cast
  rw [F.adjoint_reflection_index hp hn]

theorem valuation_sq_div_bound {p : ℚ × ℚ} (hp : F.E.uniform_polynomial_criterion p) :
    ∑ n : Fin (k * (2 * F.local_pair_relation)), (((n : ℕ) / k : ℕ) : ℝ) * F.E.lie_representation_of_adjoint_generation ((k * (2 * F.local_pair_relation)) - n) ≤
      isi_100 ((F.E.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) ^ 2 / (2 * k) := by
  rw [F.adjoint_generation_shift hp, Finset.sum_div]
  refine Finset.sum_le_sum fun n _ => ?_
  have hρ := F.adjoint_generation_nonneg hp (k * (2 * F.local_pair_relation) - n)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · have := n.2
    simp [hk] at this
  · have h_loc_23798 : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : (((n : ℕ) / k : ℕ) :    ℝ) ≤ (2 * (n : ℝ) + 1) / (2 * k) :=
      calc (((n : ℕ) / k : ℕ) : ℝ)    ≤ ((n : ℕ) : ℝ) / k := Nat.cast_div_le
        _ ≤ (2 * (n : ℝ) + 1) / (2    * k) := by
          rw [div_le_div_iff₀ h_loc_23798 (by positivity)]
          nlinarith
    calc (((n : ℕ) / k : ℕ) : ℝ) *    F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n)
        ≤ (2 * (n : ℝ) + 1) / (2 *    k) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) :=
          mul_le_mul_of_nonneg_right  h1 hρ
      _ = (2 * (n : ℝ) + 1) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) / (2 * k) := by ring

theorem adjoint_multiple_reflection {p : ℚ × ℚ} (hp : F.E.uniform_polynomial_criterion p) :
    isi_100 ((F.E.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) ^ 2 / (2 * k) - 2 * k * (2 * F.local_pair_relation : ℕ) ≤
      ∑ n : Fin (k * (2 * F.local_pair_relation)), ((n : ℝ) / k - 1) * F.E.lie_representation_of_adjoint_generation ((k * (2 * F.local_pair_relation)) - n) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp
  have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [F.adjoint_generation_shift hp]
  have hS : ∑ n : Fin (k * (2 * F.local_pair_relation)), F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) ≤ (k : ℝ) * (2 * F.local_pair_relation) := by
    calc ∑ n : Fin (k * (2 * F.local_pair_relation)), F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n)
        ≤ ∑ _n : Fin (k * (2 * F.local_pair_relation)), (1 : ℝ) := Finset.sum_le_sum fun n _ => F.adjoint_bound_le_one hp _
      _ = (k : ℝ) * (2 * F.local_pair_relation) := by simp
  have hS0 : 0 ≤ ∑ n : Fin (k * (2 * F.local_pair_relation)), F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) :=
    Finset.sum_nonneg fun n _ => F.adjoint_generation_nonneg hp _
  have heq : ∑ n : Fin (k * (2 * F.local_pair_relation)), ((n : ℝ) / k - 1) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) =
      (∑ n : Fin (k * (2 * F.local_pair_relation)), (2 * (n : ℝ) + 1) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n)) / (2 * k) -
        (1 + 1 / (2 * k)) * ∑ n : Fin (k * (2 * F.local_pair_relation)), F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    field_simp
    ring
  rw [heq]
  have h_loc_4741 : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hm : 1 / (2 * (k : ℝ)) * ∑ n : Fin (k * (2 * F.local_pair_relation)), F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) ≤
      1 / 2 * ∑ n : Fin (k * (2 * F.local_pair_relation)), F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) :=
    mul_le_mul_of_nonneg_right h_loc_4741 hS0
  have hlo_118 : (0 : ℝ) ≤ (k : ℝ) * (2 * F.local_pair_relation) := by positivity
  push_cast
  nlinarith

end IntegralNodeData

end ExtendedRiemannHypothesis_1.AdicLiftingConditions


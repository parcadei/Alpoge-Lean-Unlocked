import Mathlib
import P.LogProductRatioLeMatrixBound_M49818

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X.ArithmeticPolynomialSystems

open MvPolynomial residue_matrix_condition_6.G residue_matrix_condition_6.E

lemma digit_indices_eq_of_succ (z : ℕ) (w : Fin 10) (h : w.val + 1 = z) : digit_indices z = rank_preserving_evaluation_bound w := by
  apply Finset.ext; intro i
  simp only [digit_indices, rank_preserving_evaluation_bound, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega

lemma aeval_coordinate_substitution_2 {CyclotomicBaseField : Type} [Field CyclotomicBaseField] (η : Fin 10 → CyclotomicBaseField) (w : Fin 10) (c : Fin 10 → ℕ)
    (j : Fin 10) :
    aeval η (triangular_coordinate_shear w c j) = if j < w then η j - (c j : CyclotomicBaseField) * η w else η j := by
  unfold triangular_coordinate_shear
  split_ifs <;> simp

lemma derivation_add_sum_apply {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (d0 : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (s : Finset (Fin 10))
    (a : Fin 10 → CyclotomicBaseField) (d : Fin 10 → Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (x : CyclotomicBaseField) :
    (d0 + ∑ i ∈ s, a i • d i) x = d0 x + ∑ i ∈ s, a i * d i x := by
  classical
  rw [Derivation.add_apply]
  congr 1
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

end residue_matrix_condition_6.X.ArithmeticPolynomialSystems

namespace residue_matrix_condition_6.X

open MvPolynomial residue_matrix_condition_6.G residue_matrix_condition_6.E

theorem finite_field_condition_of_polynomial_data_1 (h_le_8729 : differential_system_local_valuation_condition) (h1b : differential_system_valuation_condition) (h_le_3014 : exists_unique_coordinate_derivation) : dedekind_extension_hypothesis_4 := by
  intro F _ _ z δ ξ m CyclotomicBaseField _ _ η hG w hw l d hd hex is_compatible_lie_extension h_mem_558 exists_weighted_homogeneous_monic_relation
  classical
  have qua_113 := ArithmeticPolynomialSystems.digit_indices_eq_of_succ z w hw
  have lie_103 : is_compatible_lie_extension ≠ 0 := by
    rintro rfl; simp at exists_weighted_homogeneous_monic_relation
  have hpre : d w l ≠ 0 ∨ ∃ i, i < w ∧ d i l ≠ 0 := by
    obtain ⟨i, hi, intermediate_valuation_condition_holds_2⟩ := hex
    by_cases h_integrable_8 : i = w
    · left; rw [← h_integrable_8]; exact intermediate_valuation_condition_holds_2
    · right
      refine ⟨i, ?_, intermediate_valuation_condition_holds_2⟩
      rcases lt_or_gt_of_ne h_integrable_8 with h | h
      · exact h
      · exfalso; rw [Fin.lt_def] at h; omega
  obtain ⟨c, hcb, hc0, eva_108, hlead⟩ :=
    h_le_8729 10 w is_compatible_lie_extension lie_103 (qua_113 ▸ h_mem_558) CyclotomicBaseField (d w l) (fun i => d i l) hpre
  refine ⟨c, hcb, hc0, ⟨hlead, ?_⟩, ?_⟩
  · rw [(h1b 10 w c (is_compatible_lie_extension.totalDegree + 1) hcb is_compatible_lie_extension).1]; exact exists_weighted_homogeneous_monic_relation
  intro d' hd'
  set s : Finset (Fin 10) := Finset.univ.filter (fun i => i < w) with hs
  set D : Derivation ℚ CyclotomicBaseField CyclotomicBaseField := d w + ∑ i ∈ s, (c i : CyclotomicBaseField) • d i with hD
  have hwz : w.val < z := by omega
  have h_loc_16642 : d' (η w) = 1 := by
    have := hd' w hwz
    dsimp only at this
    rw [ArithmeticPolynomialSystems.aeval_coordinate_substitution_2, if_neg (lt_irrefl w), if_pos rfl] at this
    exact this
  have h_loc_19329 : ∀ j : Fin 10, j.val < z → d' (η j) = D (η j) := by
    intro j hj
    rw [hD, ArithmeticPolynomialSystems.derivation_add_sum_apply]
    by_cases h_loc_11716 : j = w
    · subst h_loc_11716
      rw [h_loc_16642, hd j hj j hj, if_pos rfl]
      rw [Finset.sum_eq_zero]
      · simp
      intro i hi
      rw [hs, Finset.mem_filter] at hi
      rw [hd i (by rw [Fin.lt_def] at hi; omega) j hj, if_neg (ne_of_gt hi.2), mul_zero]
    · have h_lt_447 : j < w := by
        rcases lt_or_gt_of_ne h_loc_11716 with h | h
        · exact h
        · exfalso; rw [Fin.lt_def] at h; omega
      have h1 := hd' j hj
      dsimp only at h1
      rw [ArithmeticPolynomialSystems.aeval_coordinate_substitution_2, if_pos h_lt_447, if_neg h_loc_11716, map_sub, Derivation.leibniz,
        h_loc_16642, smul_eq_mul, mul_one] at h1
      have hcj : d' ((c j : CyclotomicBaseField)) = 0 := by
        have : ((c j : CyclotomicBaseField)) = algebraMap ℚ CyclotomicBaseField (c j : ℚ) := by simp
        rw [this, Derivation.map_algebraMap]
      rw [hcj, smul_zero, add_zero, sub_eq_zero] at h1
      rw [h1, hd w hwz j hj, if_neg h_loc_11716, zero_add]
      rw [Finset.sum_eq_single j]
      · rw [hd j hj j hj, if_pos rfl, mul_one]
      · intro i hi hij
        rw [hs, Finset.mem_filter] at hi
        rw [hd i (by rw [Fin.lt_def] at hi; omega) j hj, if_neg (Ne.symm hij), mul_zero]
      · intro hj'; exfalso; apply hj'; rw [hs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h_lt_447⟩
  have hE : derivation_coordinate_condition z η (d w + (d' - D)) w := by
    intro j hj
    rw [Derivation.add_apply, Derivation.sub_apply, h_loc_19329 j hj, sub_self, add_zero]
    exact hd w hwz j hj
  obtain ⟨d0, _, huniq⟩ := h_le_3014 F CyclotomicBaseField z δ ξ m η hG w hwz
  have e1 := huniq _ hE
  have e2 := huniq _ (hd w hwz)
  have h_loc_20489 : d' = D := by
    have : d w + (d' - D) = d w := e1.trans e2.symm
    have h0 : d' - D = 0 := by
      have := congrArg (fun e => e - d w) this
      simpa using this
    exact sub_eq_zero.mp h0
  rw [h_loc_20489, hD, ArithmeticPolynomialSystems.derivation_add_sum_apply]
  convert eva_108 using 2
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

end residue_matrix_condition_6.X

import P.PrimePowerConditionOfResidueConditions_M39488
import P.MemSupMultiplesIff_M70776

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.ResidueIndices.InseparableResidueComparison.residue_mod_prime_condition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel w_arith.E.ResidueIndices

theorem sum_translation_degree {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → augmented_index_sum}
    {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : ApproximateRootTranslations Z α γ y ρ k N H π') :
    ∑ v, d.D (F.E.z v) = k * d.D y := by
  have h : ∀ v, d.D (F.E.z v) = d.D y := by
    intro v
    have e := d.degree_invariant_of_weight_parity (F.g v)⁻¹ (F.E.fin v)
    rw [F.scaled_pair_sum v] at e ⊢
    have back : A.toNormalizedMeasureAction.aeval_preserves_congruence (F.g v)⁻¹ (F.g v • y) = y := inv_smul_smul (F.g v) y
    rw [back] at e
    exact e.symm
  simp [h]

theorem valuation_bound_eq_mul {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → augmented_index_sum} {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : ApproximateRootTranslations Z α γ y ρ k N H π') :
    (F.E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * ρ := by
  show ((∑ v, F.E.R v : ℕ) : ℝ) = _
  simp [F.range]

theorem uniform_core_bound : prime_residue_condition_of_congruence_1 := by
  intro _hV hW h_arg_5585 h_arg_11051 h_finite_76
  obtain ⟨-, -, -, -, -, -, -, -, -, prime_finset_condition_holds_1, -, -, prime_finset_theorem, modular_exponential_criterion, -⟩ := hW
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s T h_loc_2816 hH hT
  obtain ⟨-, det_eq_weight_two_minor, ind_103⟩ := h_loc_2816
  obtain ⟨eventually_common_zero_condition, h_arg_14725, h_arg_1625, field_tower_derivation_property_of_uniformity⟩ := S.hA.goodReduction F.E
  have h_loc_4634 : (F.E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * ρ := valuation_bound_eq_mul F
  have hsum : ∀ t : Finset Nat.Primes, ∑ P ∈ t, eventually_common_zero_condition P * Real.log (P : ℕ) ≤
      2 * ((k : ℝ) * ρ) * F.norm_sum_le_homogeneous_card S := by
    intro t
    refine (h_arg_1625 t).trans (le_of_eq ?_)
    rw [h_loc_4634, sum_translation_degree d F, F.bounded_weight_decomposition]
    unfold ApproximateRootTranslations.norm_sum_le_homogeneous_card
    ring
  have m1 := prime_finset_theorem S eventually_common_zero_condition (2 * ((k : ℝ) * ρ) * F.norm_sum_le_homogeneous_card S) S.η h_arg_14725 S.inv_sq_pos hsum
  have hM : ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) = Real.exp (ht s) := by
    unfold ht
    rw [Real.exp_log]
    exact Nat.cast_pos.2 (lt_of_lt_of_le (Int.natAbs_pos.2 det_eq_weight_two_minor) (le_max_right _ _))
  have habs : ∀ x : ℤ, x.natAbs ≤ max s.1.natAbs s.2.natAbs → |(x : ℝ)| ≤ Real.exp (ht s) := by
    intro x hx
    have c : ((x.natAbs : ℕ) : ℝ) ≤ ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) := Nat.cast_le.2 hx
    rw [Nat.cast_natAbs] at c
    rw [← hM, ← Int.cast_abs]
    exact c
  have exh_100 : 0 ≤ Real.log ((H : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)])
  have e1 := habs s.1 (le_max_left _ _)
  have e2 := habs s.2 (le_max_right _ _)
  have hb2 : |(s.2 : ℝ)| ≤ Real.exp T := e2.trans (Real.exp_le_exp.2 (by linarith))
  have hbv : ∀ v, |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    intro v
    have h_loc_15339 : |((N v : ℤ) : ℝ)| ≤ H := by
      rw [← Int.cast_abs]
      exact_mod_cast F.le v
    have hm : |((N v : ℤ) : ℝ) * s.2| ≤ H * Real.exp (ht s) := by
      rw [abs_mul]
      exact mul_le_mul h_loc_15339 e2 (abs_nonneg _) (Nat.cast_nonneg _)
    have hsub : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := by
      push_cast
      have a1 := le_abs_self (s.1 : ℝ)
      have a2 := neg_abs_le (s.1 : ℝ)
      have a3 := le_abs_self (((N v : ℤ) : ℝ) * s.2)
      have le_one_sub_inv_mul := neg_abs_le (((N v : ℤ) : ℝ) * s.2)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    calc |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := hsub
      _ = Real.exp (Real.log ((H : ℝ) + 1) + ht s) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        ring
      _ ≤ Real.exp T := Real.exp_le_exp.2 (by linarith)
  have dot_product_singleton_words := modular_exponential_criterion S s.2 T det_eq_weight_two_minor (by push_cast; exact hb2)
  have ad_cube_apply_eq_ad_apply := prime_finset_condition_holds_1 S (Finset.univ : Finset (Fin k)) (2 * T)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ (s.1 - N v * s.2) ∧
        IsUnit ((s.1 - N v * s.2 : ℤ) : ZMod ((P : ℕ) ^ n)))
    (fun v _ => modular_exponential_criterion S (s.1 - N v * s.2) T (sub_ne_zero.2 (ind_103 v))
        (by push_cast at hbv ⊢; exact hbv v))
  obtain ⟨vector_submodule_of_matrix, c1, h1⟩ := m1
  obtain ⟨differential_field_condition_11, c2, h2⟩ := dot_product_singleton_words
  obtain ⟨block_matrix_data, curve_point_vanishing_of_fiber_hypotheses, h3⟩ := ad_cube_apply_eq_ad_apply
  refine ⟨vector_submodule_of_matrix ∪ differential_field_condition_11 ∪ block_matrix_data, ?_, ?_⟩
  · have u1 := Finset.card_union_le (vector_submodule_of_matrix ∪ differential_field_condition_11) block_matrix_data
    have mem_subfield_of_algebraic_sequence := Finset.card_union_le vector_submodule_of_matrix differential_field_condition_11
    have hc : ((vector_submodule_of_matrix ∪ differential_field_condition_11 ∪ block_matrix_data).card : ℝ) ≤ vector_submodule_of_matrix.card + differential_field_condition_11.card + block_matrix_data.card := by
      have : (vector_submodule_of_matrix ∪ differential_field_condition_11 ∪ block_matrix_data).card ≤ vector_submodule_of_matrix.card + differential_field_condition_11.card + block_matrix_data.card := by omega
      exact_mod_cast this
    simp only [Finset.card_univ, Fintype.card_fin] at curve_point_vanishing_of_fiber_hypotheses
    calc ((vector_submodule_of_matrix ∪ differential_field_condition_11 ∪ block_matrix_data).card : ℝ) ≤ vector_submodule_of_matrix.card + differential_field_condition_11.card + block_matrix_data.card := hc
      _ ≤ 2 * (2 * ((k : ℝ) * ρ) * F.norm_sum_le_homogeneous_card S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  · intro P hP hB
    simp only [Finset.mem_union, not_or] at hB
    obtain ⟨⟨hB1, submodule_independence⟩, finite_module_eq⟩ := hB
    have bracket_quadratic_form_le : eventually_common_zero_condition P ≤ S.η := h1 P hP hB1
    obtain ⟨definable_formula_exists_arrays, -⟩ := h2 P hP submodule_independence
    have eva_104 := h3 P hP finite_module_eq
    have hP2 : ((s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 :=
        fun e => definable_formula_exists_arrays ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hP1 : ∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 := fun v e =>
      (eva_104 v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hp : 2 * (H : ℤ) < ((P : ℕ) : ℤ) := by
      have := (S.hP P hP).1
      omega
    have hinj : Function.Injective (fun v => (N v : ZMod (P : ℕ))) := by
      intro v w e
      have e' : ((N v : ℤ) : ZMod (P : ℕ)) = ((N w : ℤ) : ZMod (P : ℕ)) := e
      have hd : ((P : ℕ) : ℤ) ∣ N w - N v := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e'
      obtain ⟨a1, a2⟩ := abs_le.1 (F.le v)
      obtain ⟨evr_100, blm_100⟩ := abs_le.1 (F.le w)
      have hlt : |N w - N v| < ((P : ℕ) : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
      exact F.inj (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm
    have mab_100 := PrimeResidues_4.residue_specialization_bound F.E F.exists_factorial_unit_threshold_of_std P (b := 4 * ((k : ℝ) * ρ) * S.η)
      (fun E' red off => ((field_tower_derivation_property_of_uniformity P E' red).2 s off).trans (by
        rw [h_loc_4634]
        exact mul_le_mul_of_nonneg_left bracket_quadratic_form_le (by positivity))) hinj hP2 hP1
    exact ⟨definable_formula_exists_arrays, hinj, hP1, Real.le_sqrt_of_sq_le mab_100⟩

end w_arith.E.ResidueIndices.InseparableResidueComparison.residue_mod_prime_condition

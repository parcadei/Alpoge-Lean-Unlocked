module
public import P.ErrorBoundTransform_M77087
public import P.ExistsRelationWithNonzeroConstant_M30952
public import P.PrimeCountingScaleBound_M91272
public import P.PrimeWeightBoundOfUniformEstimate_M90708
public import P.IsRatSmul_M96174
public import P.EventuallyAndOfFieldExtensions_M51302

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

attribute [-instance] Ari_102.number_field_zeta_condition.instFactPrimeValNat_p

set_option maxHeartbeats 800000

theorem FlatUltrafilterModel.exists_uniform_residue_parameters (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) (S G L l η : ℝ) (q₁ specialize_first_variable : ℕ)
    [NeZero q₁] [NeZero specialize_first_variable] (U : ℝ → ℝ≥0) (X : characteristic_locus → ZMod q₁) (Y : characteristic_locus → ZMod specialize_first_variable)
    (f g : Nat.Primes → ℝ → ℝ≥0),
    UltrafilterScale ω S G → 2 ≤ L → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    L ^ c ≤ S → 100 * L ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G → Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) → (∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ specialize_first_variable) →
    (specialize_first_variable : ℝ) * S ^ 40 ≤ q₁ → siegel_uniformization_1 (exi_114 X Y) →
    Measurable U → (∀ μ, U μ ≤ 1) →
    (∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : characteristic_locus → ZMod (P : ℕ), siegel_uniformization_1 (exi_114 e₁ e₂) →
        int_109 (P : ℕ) (fun i => ((polynomial_bound_by_sixth_power i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.indicator_transform_at_six P U fun ω => e₁ ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          l.toNNReal • (w.indicator_transform_at_six P (f P) (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.indicator_transform_at_six P (g P) (fun ω => e₁ ω + 2 * e₂ ω))) →
    w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence U) (fun _ => q₁) (l * L ^ c₀) (200 / S) →
    w.prime_weight_estimate_1 ω S 1 (fun P => Sum.elim (fun (_ : Unit) => profile_sequence (f P)) (fun (_ : Unit) => profile_sequence (g P)))
      (Sum.elim (fun _ => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω)) (fun _ => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 2 * exists_uniform_adjoint_residual_bound Y ω)))
      (l * L ^ c) (650 / S) := by
  refine ⟨c₀ + 40, ?_⟩
  intro w ω S G L l η q₁ specialize_first_variable _ _ U X Y f g hreg hL2 h_le_6265 h_le_110 hLc h_loc_3728 h_loc_7240 h_loc_18329 h_arg_12147 h_arg_11980 hlt_103 h_le_7212 exc_100 h_loc_14536
    hq₁ h_le_6392 h_arg_14765 hXY h_loc_6669 dedekind_valuation hfg h_mem_195
  obtain ⟨h_loc_2220, h_loc_22808, h_le_7296, h_le_4697⟩ := id hreg
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hlo_200 : 0 < l := by linarith
  have coefficient_norm_4 : 1 ≤ L := by linarith
  have h_le_8408 : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have h_loc_17299 : L ≤ S := by linarith
  have integral_polynomial_data_1 : 40000 ≤ S := by
    have h1 : 200 ≤ √S := by linarith
    have h2 := Real.sq_sqrt hS0.le
    nlinarith
  have h_le_33 : S ≤ S ^ 60 := le_self_pow₀ hS1 (by norm_num)
  have h_mem_1551 : S ≤ l := h_le_33.trans h_loc_7240
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have h_le_7037 : Real.log l ≤ L := by
    have h1 : l ≤ (P₀ : ℝ) := by linarith [(h_loc_14536 P₀ hP₀).2]
    exact (Real.log_le_log hlo_200 h1).trans (h_le_110 P₀ hP₀)
  have h_le_6960 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => (h_le_110 P hP).trans h_loc_17299
  have hn3 : ∀ v : Fin 3, polynomial_bound_by_sixth_power v ≤ 6 := by
    intro v; fin_cases v <;> simp [polynomial_bound_by_sixth_power]
  have exists_residue_coordinates : ∀ P : Nat.Primes, ∃ E₆ E' : characteristic_locus → ZMod ((P : ℕ) ^ 1), P ∈ ω.S → siegel_uniformization_1 (exi_114 E₆ E') ∧
      Indep E' (exi_114 (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω)) E₆) ∧
      thi_100 (fun ω => E₆ ω ≠ derivation_residue_set ((P : ℕ) ^ 1) (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω)) ω) +
        thi_100 (fun ω => E' ω ≠ derivation_residue_set ((P : ℕ) ^ 1) (exists_uniform_adjoint_residual_bound Y) ω) + 12 * (specialize_first_variable : ℝ) / q₁ ≤ local_component_lifting S := by
    intro P
    by_cases hP : P ∈ ω.S
    · have h_le_1176 := (h_loc_14536 P hP).1
      have hp0 : (0 : ℝ) ≤ ((P : ℕ) ^ 1 : ℕ) := by positivity
      have hpP : (((P : ℕ) ^ 1 : ℕ) : ℝ) = (P : ℝ) := by push_cast; ring
      have h_le_2297 : 1 ≤ S ^ 60 := one_le_pow₀ hS1
      have h_le_6587 : 1 ≤ S ^ 20 := one_le_pow₀ hS1
      have h_lt_117 : (0 : ℝ) ≤ (P : ℝ) := by positivity
      have h_loc_11138 : (P : ℕ) ^ 1 ≤ q₁ := by
        have h1 := hq₁ P hP
        have h2 : (P : ℝ) ≤ q₁ := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      have h_loc_516 : (P : ℕ) ^ 1 ≤ specialize_first_variable := by
        have h1 := h_le_6392 P hP
        have h2 : (P : ℝ) ≤ specialize_first_variable := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      obtain ⟨h_loc_6843, A', hu, hi, abv_100, h'⟩ := exists_residue_pair hXY ((P : ℕ) ^ 1) h_loc_11138 h_loc_516
      have h_loc_15050 : (0 : ℝ) < specialize_first_variable := by
        have : (0 : ℕ) < specialize_first_variable := Nat.pos_of_ne_zero (NeZero.ne specialize_first_variable)
        exact_mod_cast this
      refine ⟨h_loc_6843, A', fun _ => ⟨hu, hi, ?_⟩⟩
      rw [hpP] at abv_100 h'
      exact PrimePlaceMeasure.small_ratio_sum_bound h_loc_2220 h_lt_117 h_loc_15050 abv_100 h' (hq₁ P hP) (h_le_6392 P hP) h_arg_14765
    · exact ⟨0, 0, fun h => absurd h hP⟩
  choose E₆ E' hE using exists_residue_coordinates
  have h_loc_18310 : prime_family_estimate ω S 1 fun (_ : Nat.Primes) (_ : Unit) => profile_sequence U :=
    PrimeDistribution_10.profile_bound_of_measurable_bounded (γ := fun _ => U) hS1 hS1 h_le_6960 fun _ _ => ⟨h_loc_6669, fun μ => by exact_mod_cast dedekind_valuation μ⟩
  have outside_exceptional_primes : ∀ v : Fin 3, ∃ (y : w.A.M.F) (subspace_discrepancy : Nat.Primes → ℝ),
      IsRat w.d y (20 * √L * √(1 + Real.log (√L * S)) + 2) (l * L ^ c₀) ∧ (∀ P, 0 ≤ subspace_discrepancy P) ∧
      ∑ P ∈ ω.S, ω.w P * subspace_discrepancy P ≤ 200 / S + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : Unit → characteristic_locus → ZMod ((P : ℕ) ^ 1),
        prime_power_residue_condition_1 (local_component_lifting S) E (fun _ => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => ((polynomial_bound_by_sixth_power v : ℕ) : ℤ) * exists_uniform_adjoint_residual_bound Y ω)) →
        dist (w.A.map_105 P y) (w.homogeneous_mem_span_of_degree_gt P 1 (fun (_ : Unit) => profile_sequence U) E) ≤ subspace_discrepancy P := by
    intro v
    have hV := h_mem_195 (fun _ => valuation_of_directional_difference X fun ω => ((polynomial_bound_by_sixth_power v : ℕ) : ℤ) * exists_uniform_adjoint_residual_bound Y ω)
      (PrimeDistribution_10.uniform_single_coordinate (PrimeDistribution_10.uniformization_projective_transform hXY _))
    have ht : SublatticeShiftAndTailConditions ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence U)
        (fun _ => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => ((polynomial_bound_by_sixth_power v : ℕ) : ℤ) * exists_uniform_adjoint_residual_bound Y ω)) :=
      PrimeDistribution_10.local_prime_residue_estimate h_loc_18310 (fun _ => PrimeDistribution_10.galois_translate_compatibility hXY.1 _) fun P hP =>
        ⟨_, PrimeDistribution_10.uniformized_pair_estimate hXY (hE P hP).1 (hE P hP).2.2 (polynomial_bound_by_sixth_power v) (hn3 v)⟩
    have h_loc_6445 : ∀ P ∈ ω.S, ∀ E : Unit → characteristic_locus → ZMod ((P : ℕ) ^ 1), (siegel_uniformization_1 fun o α => E α o) →
        isi_100 (w.homogeneous_mem_span_of_degree_gt P 1 ((fun (_ : Nat.Primes) (_ : Unit) => profile_sequence U) P) E) ≤ √L := by
      intro P hP E h_loc_22855
      have h := w.uniform_family_integral_bound P (h_loc_14536 P hP).1 (fun _ => profile_sequence_bound h_loc_6669 ⟨1, dedekind_valuation⟩) (ϱ := 1)
        (fun _ μ _ => by simp [profile_sequence, dedekind_valuation μ]) h_loc_22855
      refine h.trans ?_
      simp only [NNReal.coe_one, one_mul, Fintype.card_unit, Nat.cast_one]
      exact Real.sqrt_le_sqrt (h_le_110 P hP)
    have hν : 1 ≤ √L := Real.one_le_sqrt.mpr coefficient_norm_4
    have h_loc_12526 : √L ≤ S ^ 2 := by
      have h1 : √L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      nlinarith
    have he : 200 / S ≤ 3 / 2 := by
      rw [div_le_iff₀ hS0]; linarith
    exact hV.prime_weight_bound_of_uniform_estimate hreg ht he hν h_loc_12526 h_loc_6445
  choose y subspace_discrepancy hyR eq_zero_of_rat_mul_integral hfe hfd using outside_exceptional_primes
  obtain ⟨h_ne_zero_650, hR'⟩ := PrimePlaceMeasure.log_scale_two_sided_bound (S := S) hL2 hS1 h_le_6265
  set R' : ℝ := 20 * √L * √(1 + Real.log (√L * S)) + 2 with h_arg_9986
  have uniform_points_of_field_descent : ∀ v, IsRat w.d (l.toNNReal • y v) (l * R') (l * (l * L ^ c₀)) := by
    intro v
    have h := IsRat.is_rat_smul (hyR v) l.toNNReal
    rwa [Real.coe_toNNReal _ hlo_200.le] at h
  obtain ⟨dif_105, hap, hH, hp, hoff, h_loc_19600⟩ := PrimeDistribution_10.exists_separated_integer_matrices
  have h_ne_zero_383 : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans h_loc_22808
  have h_le_50 : 100 ≤ G := by linarith
  have hδ : 1 / G ≤ S⁻¹ ^ 9 := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num)).trans h_loc_22808)
  have hδ1 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hS0.le) (inv_le_one_of_one_le₀ hS1)
  have h_loc_3459 : Real.log ((6 : ℕ) : ℝ) ≤ G := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((6 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  have h_lt_43 : l ^ 4 = (l * l) * (l * l) := by ring
  have hll : 10000 ≤ l * l := by nlinarith
  have hρ : ((3 : ℕ) : ℝ) * (l * R' + 3) ≤ G := by
    have h1 : l * R' ≤ l * (41 * l) := mul_le_mul_of_nonneg_left (by linarith) hlo_200.le
    push_cast
    nlinarith
  have h_le_5310 : L ^ c₀ ≤ l := (pow_le_pow_right₀ coefficient_norm_4 (by omega : c₀ ≤ c₀ + 40)).trans (hLc.trans h_mem_1551)
  have hB : ∑ _v : Fin 3, l * (l * L ^ c₀) ≤ G := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have h1 : l * (l * L ^ c₀) ≤ l * (l * l) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_5310 hlo_200.le) hlo_200.le
    have h3 : 0 ≤ l * (l * l) := by positivity
    have h2 : 3 * (l * (l * l)) ≤ l ^ 4 :=
      calc 3 * (l * (l * l)) ≤ l * (l * (l * l)) := mul_le_mul_of_nonneg_right (by linarith) h3
        _ = l ^ 4 := by ring
    linarith
  have continuous_matrix_eq : 1 ≤ G := by linarith
  have hΛ : G ^ 20 ≤ ω.Λ := (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)).trans h_le_4697
  obtain ⟨w₀, hw₀, hM⟩ := det_one_family_estimate w.exists_bihomogeneous_coordinates ω h_le_50 hδ hδ1 (fun v => PrimeDistribution_10.integer_matrix (polynomial_bound_by_sixth_power v))
    dif_105 hap hH hp hoff (by norm_num) h_loc_3459 h_loc_19600 uniform_points_of_field_descent hρ hB hΛ
  have hyw : IsRat w.d (l⁻¹.toNNReal • w₀)
      ((l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R' + 3) + 2 * ((3 : ℕ) : ℝ))) (l * L ^ (c₀ + 40)) := by
    have h := IsRat.is_rat_smul hw₀ l⁻¹.toNNReal
    exact ⟨h.fin, h.mean, h.range, h.ht.trans (PrimePlaceMeasure.prime_counting_scale_bound hL2 exc_100 h_le_7037 h_ne_zero_650 hR')⟩
  have h_loc_20930 := PrimePlaceMeasure.scaled_length_le_pow (l := l) h_loc_2220 h_loc_17299 (by linarith) hR'
  have h_mem_1671 : ∀ τ, local_component_lifting S ≤ τ → ∀ P ∈ ω.S,
      prime_power_residue_condition_1 τ (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) ω => E₆ P ω - 4 * E' P ω))
        (Sum.elim (fun (_ : Unit) => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω))
          (fun (_ : Unit) => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 2 * exists_uniform_adjoint_residual_bound Y ω))) := by
    intro τ hτ P hP
    have h := (PrimeDistribution_10.uniform_residue_pair_of_large_prime hXY (h_loc_14536 P hP).1 (hE P hP).1 (hE P hP).2.1 ((hE P hP).2.2.trans hτ)).1
    simp only [Nat.cast_ofNat] at h
    exact h
  have hst : prime_family_estimate ω S 1 fun P =>
      Sum.elim (fun (_ : Unit) => profile_sequence (f P)) (fun (_ : Unit) => profile_sequence (g P)) := by
    refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, fun P hP => by
      simpa using h_le_6960 P hP⟩
    · rcases α with ⟨⟩ | ⟨⟩
      · exact profile_sequence_bound (hfg P hP).1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.1 μ⟩
      · exact profile_sequence_bound (hfg P hP).2.1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.2.1 μ⟩
    · rcases α with ⟨⟩ | ⟨⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, profile_sequence] <;> split_ifs
      · linarith [(hfg P hP).2.2.1 μ]
      · simp; linarith
      · linarith [(hfg P hP).2.2.2.1 μ]
      · simp; linarith
  have ht : SublatticeShiftAndTailConditions ω S 1 (fun P =>
      Sum.elim (fun (_ : Unit) => profile_sequence (f P)) (fun (_ : Unit) => profile_sequence (g P)))
      (Sum.elim (fun (_ : Unit) => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω))
        (fun (_ : Unit) => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 2 * exists_uniform_adjoint_residual_bound Y ω))) :=
    PrimeDistribution_10.local_prime_residue_estimate hst (fun α => by
      rcases α with ⟨⟩ | ⟨⟩
      · exact PrimeDistribution_10.galois_translate_compatibility hXY.1 6
      · exact PrimeDistribution_10.galois_translate_compatibility hXY.1 2) fun P hP => ⟨_, h_mem_1671 _ le_rfl P hP⟩
  have h_loc_17262 : local_component_lifting S ≤ 4 * local_component_lifting S := by
    have : 0 ≤ local_component_lifting S := by unfold local_component_lifting; positivity
    linarith
  have has_independent_restrictions : ∑ P ∈ ω.S, ω.w P * ∑ v, subspace_discrepancy v P ≤ 649 / S := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ v : Fin 3, ∑ P ∈ ω.S, ω.w P * subspace_discrepancy v P ≤ ∑ _v : Fin 3, (200 / S + 1 / S) :=
          Finset.sum_le_sum fun v _ => hfe v
      _ = 603 / S := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ 649 / S := by rw [div_le_div_iff_of_pos_right hS0]; norm_num
  have he : 649 / S ≤ S + 1 := by
    have : 649 / S ≤ 1 := (div_le_one hS0).mpr (by linarith)
    linarith
  have h_loc_18716 : (6 + S⁻¹ ^ 9) / l ≤ S⁻¹ ^ 2 := by
    have hu : S⁻¹ ^ 2 * S ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hS0.ne', one_pow]
    have h7 : 7 * S ^ 2 ≤ l := by
      have h1 : S ^ 60 = S ^ 2 * S ^ 58 := by ring
      have h2 : 7 ≤ S ^ 58 := by
        have : S ≤ S ^ 58 := le_self_pow₀ hS1 (by norm_num)
        linarith
      have h3 : 0 ≤ S ^ 2 := by positivity
      calc 7 * S ^ 2 = S ^ 2 * 7 := by ring
        _ ≤ S ^ 2 * S ^ 58 := mul_le_mul_of_nonneg_left h2 h3
        _ = S ^ 60 := by ring
        _ ≤ l := h_loc_7240
    have hu0 : 0 ≤ S⁻¹ ^ 2 := by positivity
    rw [div_le_iff₀ hlo_200]
    have h_loc_9582 : S⁻¹ ^ 2 * (7 * S ^ 2) ≤ S⁻¹ ^ 2 * l := mul_le_mul_of_nonneg_left h7 hu0
    have h_loc_102 : S⁻¹ ^ 2 * (7 * S ^ 2) = 7 := by
      rw [show S⁻¹ ^ 2 * (7 * S ^ 2) = 7 * (S⁻¹ ^ 2 * S ^ 2) by ring, hu, mul_one]
    linarith
  have h_loc_8553 : ω.hol_101 (S⁻¹ ^ 9) fun P => dist (w.A.map_105 P (l⁻¹.toNNReal • w₀))
      (w.homogeneous_mem_span_of_degree_gt P 1 (Sum.elim (fun (_ : Unit) => profile_sequence (f P)) (fun (_ : Unit) => profile_sequence (g P)))
        (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) ω => E₆ P ω - 4 * E' P ω))) ≤
        ∑ v, subspace_discrepancy v P + S⁻¹ ^ 2 := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hM le_rfl fun P hP hQ => ?_
    have h := PrimePlaceMeasure.weighted_measure_comparison w (h_loc_14536 P hP).1 exc_100 h_loc_6669 dedekind_valuation (hfg P hP).1 (hfg P hP).2.1 (hfg P hP).2.2.1
      (hfg P hP).2.2.2.1 (hfg P hP).2.2.2.2 (hE P hP).1 (y := y) (d := fun v => subspace_discrepancy v P)
      (fun v => hfd v P hP _ (PrimeDistribution_10.uniformized_pair_estimate hXY (hE P hP).1 (hE P hP).2.2 (polynomial_bound_by_sixth_power v) (hn3 v))) hQ
    linarith
  have hfin := w.rational_scale_sum_estimate hreg ht hyw h_loc_20930
    (fun P => Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) ω => E₆ P ω - 4 * E' P ω))
    (fun P hP => h_mem_1671 _ h_loc_17262 P hP) (g := fun P => ∑ v, subspace_discrepancy v P)
    (fun P => Finset.sum_nonneg fun v _ => eq_zero_of_rat_mul_integral v P) he has_independent_restrictions h_loc_8553
  rwa [show (649 : ℝ) / S + 1 / S = 650 / S by ring] at hfin

end com_125

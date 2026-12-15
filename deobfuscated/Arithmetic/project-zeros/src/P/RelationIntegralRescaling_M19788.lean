module

public import P.AbsEntryListProdLe_M44667

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteAverages_2
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ} {j n : ℕ}
  {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {τ : real_matrix_index E → κ ⊕ ρ → ℕ}

theorem relation_term_bound_antitone {Y Y' : RelationTerm indexed_three_by_three_matrix} (h : Y ≤ Y') : relation_term_bound Y' I j ≤ relation_term_bound Y I j := by
  cases isEmpty_or_nonempty (CMFieldProperties_1 I j)
  · simp [relation_term_bound]
  unfold relation_term_bound
  have hf : (CMFieldProperties_1.scaled_pair_sum Y' : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j).FactorsThrough (CMFieldProperties_1.scaled_pair_sum Y) :=
    fun _ _ => CMFieldProperties_1.scaled_pair_sum_congr h
  refine Real.log_le_log (Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _))) (Nat.cast_le.2 ?_)
  refine card_le_card_of_surjOn (Function.extend (CMFieldProperties_1.scaled_pair_sum Y) (CMFieldProperties_1.scaled_pair_sum Y') id) fun _ hb => ?_
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hb
  exact ⟨_, mem_image_of_mem _ (mem_univ ω), hf.extend_apply id ω⟩

theorem integrable_on_relation_term {x : configuration_space indexed_three_by_three_matrix} (hx : x.FiniteLeftContinuousFiltration I) (j : ℕ) :
    IntegrableOn (fun t => relation_term_bound (x t) I j) (Set.Ioi 0) := by
  obtain ⟨t₀, ht₀⟩ := hx.high
  have hanti : Antitone fun t => relation_term_bound (x t) I j := fun _ _ h => relation_term_bound_antitone (hx.mono h)
  refine ((hanti.antitoneOn _).integrableOn_isCompact (isCompact_Icc (a := 0) (b := t₀)))
    |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  rw [top_unique (ht₀.symm.le.trans (hx.mono (not_le.1 fun h => ht.2 ⟨le_of_lt ht.1, h⟩).le)),
    relation_bound_top]

theorem relation_integral_rescaling (x : configuration_space indexed_three_by_three_matrix) (I : Finset indexed_three_by_three_matrix) (j : ℕ) :
    configuration_statistic x I j = (∫ t in Set.Ioi (0 : ℝ), relation_term_bound (x (t * (det_scaled_evaluations_eq_smul j)⁻¹)) I j) / 2 := by
  have h := integral_comp_mul_right_Ioi (fun t => relation_term_bound (x t) I j) 0 (inv_pos.2 (coordinate_weight_pos_1 j))
  simp only [zero_mul, inv_inv, smul_eq_mul] at h
  rw [h, configuration_statistic]
  ring

theorem configuration_statistic_le_sum (hx : ∀ c, (s.x c).FiniteLeftContinuousFiltration I) {M : ℝ} (first_period_eq : 0 ≤ M) (hM : ∀ e ∈ E, e ≤ M)
    (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    tensor_weight (rational_configuration_weight_1 s I E j n τ) (fun e : E => e * det_scaled_evaluations_eq_smul j) ≤
      ∑ c, left_exponent_1 τ c * configuration_statistic (s.x c) I j + M * Real.log (Fintype.card κ) * n := by
  have hw := coordinate_weight_pos_1 j
  have hL : 0 ≤ (n : ℝ) * Real.log (Fintype.card κ) :=
    mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg _)
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ,
      A = (Set.Ioc 0 (M * det_scaled_evaluations_eq_smul j)).indicator fun _ => n * Real.log (Fintype.card κ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : κ → ℝ → ℝ,
      B = fun c t => left_exponent_1 τ c * relation_term_bound (s.x c (t * (det_scaled_evaluations_eq_smul j)⁻¹)) I j := ⟨_, rfl⟩
  have hBi (c : κ) : IntegrableOn (B c) (Set.Ioi 0) := by
    subst hB
    exact ((integrableOn_Ioi_comp_mul_right_iff (fun t => relation_term_bound (s.x c t) I j) 0
      (inv_pos.2 hw)).2 (by simpa using integrable_on_relation_term (hx c) j)).const_mul _
  have h_le_8091 : IntegrableOn A (Set.Ioi 0) := by
    subst hA
    exact ((integrableOn_const (μ := volume) (s := Set.Ioc 0 (M * det_scaled_evaluations_eq_smul j))
      measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have hR (t : ℝ) : 0 ≤ A t + ∑ c, B c t := by
    subst hA hB
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => hL) _)
      (sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  have hS := integrable_finsetSum univ fun c _ => hBi c
  have key : tensor_weight (rational_configuration_weight_1 s I E j n τ) (fun e : E => e * det_scaled_evaluations_eq_smul j) * 2 ≤
      ∫ t in Set.Ioi 0, (A t + ∑ c, B c t) := by
    rw [tensor_weight, div_mul_cancel₀ _ two_ne_zero]
    refine integral_mono_of_nonneg (ae_of_all _ fun t => Real.iSup_nonneg fun e => ?_) (h_le_8091.add hS)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => Real.iSup_le (fun e => ?_) (hR t))
    · split_ifs
      exacts [coordinate_influence_nonneg _ _, le_rfl]
    · split_ifs with hte
      · have h_le_1584 : t * (det_scaled_evaluations_eq_smul j)⁻¹ ≤ e := by
          simpa [hw.ne'] using mul_le_mul_of_nonneg_right hte (inv_nonneg.2 hw.le)
        subst hA hB
        dsimp only
        rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 (M * det_scaled_evaluations_eq_smul j) from
          ⟨ht, hte.trans (mul_le_mul_of_nonneg_right (hM e e.2) hw.le)⟩)]
        exact (relation_term_le_log_add_sum hn h e).trans (add_le_add le_rfl (sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (relation_term_bound_antitone ((hx c).mono h_le_1584)) (Nat.cast_nonneg _)))
      · exact hR t
  have hAint : ∫ t in Set.Ioi 0, A t = M * det_scaled_evaluations_eq_smul j * (n * Real.log (Fintype.card κ)) := by
    rw [hA, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self,
      setIntegral_const, Real.volume_real_Ioc_of_le (mul_nonneg first_period_eq hw.le), smul_eq_mul, sub_zero]
  have hBint (c : κ) : ∫ t in Set.Ioi 0, B c t = 2 * (left_exponent_1 τ c * configuration_statistic (s.x c) I j) := by
    subst hB
    rw [integral_const_mul, relation_integral_rescaling]
    ring
  rw [integral_add h_le_8091 hS, integral_finsetSum univ fun c _ => hBi c] at key
  simp only [hAint, hBint, ← mul_sum] at key
  nlinarith [abs_entry_list_prod_le j, mul_nonneg first_period_eq hL]

end Ari_102.FiniteConfigurations.FiniteAverages_2

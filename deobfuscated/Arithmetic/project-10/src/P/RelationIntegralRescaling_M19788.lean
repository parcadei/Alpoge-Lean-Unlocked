module

public import P.AbsEntryListProdLe_M44667

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteAverages_2
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ} {j n : ℕ}
  {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {τ : real_matrix_index E → κ ⊕ ρ → ℕ}

theorem relation_term_nonneg (Y : RelationTerm indexed_three_by_three_matrix) (I : Finset indexed_three_by_three_matrix) (j : ℕ) : 0 ≤ relation_term_bound Y I j := Real.log_natCast_nonneg _

theorem relation_term_bound_antitone {Y Y' : RelationTerm indexed_three_by_three_matrix} (h : Y ≤ Y') : relation_term_bound Y' I j ≤ relation_term_bound Y I j := by
  classical
  have hf : Function.FactorsThrough (CMFieldProperties_1.scaled_pair_sum Y' : CMFieldProperties_1 I j → _) (CMFieldProperties_1.scaled_pair_sum Y) := fun _ _ => CMFieldProperties_1.scaled_pair_sum_congr h
  refine log_nat_mono_1 (card_le_card_of_surjOn (Function.extend (CMFieldProperties_1.scaled_pair_sum Y) (CMFieldProperties_1.scaled_pair_sum Y') id) fun l hl => ?_)
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hl
  exact ⟨_, mem_image_of_mem _ (mem_univ ω), hf.extend_apply id ω⟩

theorem integrable_on_relation_term {x : configuration_space indexed_three_by_three_matrix} (hx : x.FiniteLeftContinuousFiltration I) (j : ℕ) :
    IntegrableOn (fun t => relation_term_bound (x t) I j) (Set.Ioi 0) := by
  obtain ⟨t₀, ht₀⟩ := hx.high
  have hanti : Antitone fun t => relation_term_bound (x t) I j := fun _ _ h => relation_term_bound_antitone (hx.mono h)
  have h1 : IntegrableOn (fun t => relation_term_bound (x t) I j) (Set.Icc 0 t₀) :=
    (hanti.antitoneOn _).integrableOn_isCompact isCompact_Icc
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  have : t₀ ≤ t := le_of_not_ge fun h => ht.2 ⟨le_of_lt ht.1, h⟩
  rw [top_le_iff.1 (ht₀.ge.trans (hx.mono this)), relation_bound_top]

theorem relation_integral_rescaling (x : configuration_space indexed_three_by_three_matrix) (I : Finset indexed_three_by_three_matrix) (j : ℕ) :
    configuration_statistic x I j = (∫ t in Set.Ioi (0 : ℝ), relation_term_bound (x (t * (det_scaled_evaluations_eq_smul j)⁻¹)) I j) / 2 := by
  rw [integral_comp_mul_right_Ioi (fun t => relation_term_bound (x t) I j) 0 (inv_pos.2 (coordinate_weight_pos_1 j)), configuration_statistic, zero_mul, inv_inv,
    smul_eq_mul]
  ring

theorem configuration_statistic_le_sum (hx : ∀ c, (s.x c).FiniteLeftContinuousFiltration I) {M : ℝ} (first_period_eq : 0 ≤ M) (hM : ∀ e ∈ E, e ≤ M) (hn : 0 < n)
    (h : rational_configuration_weight_1 s I E j n τ ≠ 0) : tensor_weight (rational_configuration_weight_1 s I E j n τ) (fun e : E => e * det_scaled_evaluations_eq_smul j) ≤
      ∑ c, left_exponent_1 τ c * configuration_statistic (s.x c) I j + M * Real.log (Fintype.card κ) * n := by
  have hw := coordinate_weight_pos_1 j
  have hκ : 0 ≤ n * Real.log (Fintype.card κ) := mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg _)
  set a : ℝ → ℝ := (Set.Ioc 0 (M * det_scaled_evaluations_eq_smul j)).indicator fun _ => n * Real.log (Fintype.card κ) with ha
  set b : κ → ℝ → ℝ := fun c t => left_exponent_1 τ c * relation_term_bound (s.x c (t * (det_scaled_evaluations_eq_smul j)⁻¹)) I j with hb
  have hai : IntegrableOn a (Set.Ioi 0) :=
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn
  have pri_105 (c : κ) : IntegrableOn (b c) (Set.Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_right_iff (fun t => relation_term_bound (s.x c t) I j) 0 (inv_pos.2 hw)).2
      (by simpa using integrable_on_relation_term (hx c) j)
    exact this.const_mul _
  have analytic_polynomial_condition_of_special_linear (t : ℝ) : 0 ≤ ∑ c, b c t := sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (relation_term_nonneg ..)
  have ha0 (t : ℝ) : 0 ≤ a t := Set.indicator_nonneg (fun _ _ => hκ) t
  have hle : (∫ t in Set.Ioi (0 : ℝ), ⨆ e : E, if t ≤ e * det_scaled_evaluations_eq_smul j then coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inr e) else 0) ≤
      ∫ t in Set.Ioi (0 : ℝ), (a t + ∑ c, b c t) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t => Real.iSup_nonneg fun e => ?_)
      (hai.add (integrable_finsetSum _ fun c _ => pri_105 c)) ?_
    · split_ifs
      exacts [coordinate_influence_nonneg .., le_rfl]
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    refine Real.iSup_le (fun e => ?_) (add_nonneg (ha0 t) (analytic_polynomial_condition_of_special_linear t))
    split_ifs with hte
    · have hmem : t ∈ Set.Ioc 0 (M * det_scaled_evaluations_eq_smul j) := ⟨ht, hte.trans (mul_le_mul_of_nonneg_right (hM e e.2) hw.le)⟩
      refine (relation_term_le_log_add_sum hn h e).trans (add_le_add (by rw [ha, Set.indicator_of_mem hmem]) ?_)
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (relation_term_bound_antitone ((hx c).mono ?_)) (Nat.cast_nonneg _)
      exact (mul_inv_le_iff₀ hw).2 hte
    · exact add_nonneg (ha0 t) (analytic_polynomial_condition_of_special_linear t)
  have hA : ∫ t in Set.Ioi (0 : ℝ), a t = M * det_scaled_evaluations_eq_smul j * (n * Real.log (Fintype.card κ)) := by
    rw [ha, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (mul_nonneg first_period_eq hw.le), sub_zero, smul_eq_mul]
  have hB : ∑ c, ∫ t in Set.Ioi (0 : ℝ), b c t = 2 * ∑ c, left_exponent_1 τ c * configuration_statistic (s.x c) I j := by
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [hb, integral_const_mul, relation_integral_rescaling]
    ring
  rw [integral_add hai (integrable_finsetSum _ fun c _ => pri_105 c), integral_finsetSum _ fun c _ => pri_105 c,
    hA, hB] at hle
  rw [tensor_weight]
  nlinarith [mul_le_mul_of_nonneg_left (abs_entry_list_prod_le j) (mul_nonneg first_period_eq hκ)]

end Ari_102.FiniteConfigurations.FiniteAverages_2

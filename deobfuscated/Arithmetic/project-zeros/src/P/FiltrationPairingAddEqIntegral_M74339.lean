module
public import P.ExistsFiniteFiberOffExceptionalSet_M82523
public import P.FiltrationDegreeEqIntegral_M45105

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 Con_101
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

namespace PolynomialIntegrals_3

def iterate_growth_rate (x : IterateGrowthBounds Λ M) : EReal := -(x.coefficient_bound_of_algebraic_independence : EReal)

theorem coefficient_bound_top_eq_zero : IterateGrowthBounds.coefficient_bound_of_algebraic_independence (⊤ : IterateGrowthBounds Λ M) = 0 := by
  simpa [IterateGrowthBounds.map_top_unit] using IterateGrowthBounds.coefficient_bound_eq_zero (Λ := Λ) (⊤ : M.Sub Unit)
theorem coefficient_bound_eq_of_relations_eq : IterateGrowthBounds.coefficient_bound_of_algebraic_independence (⊥ : IterateGrowthBounds Λ M) = 0 := by
  simpa [IterateGrowthBounds.relation_bot_eq_bot] using IterateGrowthBounds.coefficient_bound_eq_zero (Λ := Λ) (⊥ : M.Sub Unit)

theorem iterate_growth_supermodular : Mri_100.SupermodularDegree (iterate_growth_rate : IterateGrowthBounds Λ M → EReal) := by
  refine ⟨by simp [iterate_growth_rate, coefficient_bound_eq_of_relations_eq], by simp [iterate_growth_rate, coefficient_bound_top_eq_zero], fun x => by simp [iterate_growth_rate],
    fun x y => ?_, ?_⟩
  · simp only [iterate_growth_rate]
    rcases eq_or_ne x.coefficient_bound_of_algebraic_independence ∞ with hx | hx
    · simp [hx]
    rcases eq_or_ne y.coefficient_bound_of_algebraic_independence ∞ with hy | hy
    · simp [hy]
    have cont_diff_at_smul_fderiv_apply := IterateGrowthBounds.coefficient_bound_add_le x y
    have fin := ENNReal.add_ne_top.2 ⟨hx, hy⟩
    have hs : (x ⊔ y).coefficient_bound_of_algebraic_independence ≠ ∞ := ne_top_of_le_ne_top fin (le_self_add.trans cont_diff_at_smul_fderiv_apply)
    have hi : (x ⊓ y).coefficient_bound_of_algebraic_independence ≠ ∞ := ne_top_of_le_ne_top fin (le_add_self.trans cont_diff_at_smul_fderiv_apply)
    have r := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hs, hi⟩) fin).2 cont_diff_at_smul_fderiv_apply
    rw [ENNReal.toReal_add hs hi, ENNReal.toReal_add hx hy] at r
    rw [← EReal.coe_ennreal_toReal hx, ← EReal.coe_ennreal_toReal hy, ← EReal.coe_ennreal_toReal hs,
      ← EReal.coe_ennreal_toReal hi]
    exact_mod_cast (by linarith :
      -(x.coefficient_bound_of_algebraic_independence.toReal) + -(y.coefficient_bound_of_algebraic_independence.toReal) ≤ -((x ⊔ y).coefficient_bound_of_algebraic_independence.toReal) + -((x ⊓ y).coefficient_bound_of_algebraic_independence.toReal))
  · let _ := Con_101.measure_metric (L := IterateGrowthBounds Λ M)
    have eventually_rank_ge : LowerSemicontinuous (IterateGrowthBounds.coefficient_bound_of_algebraic_independence : IterateGrowthBounds Λ M → ℝ≥0∞) := fun x c hc => by
      by_contra eva_108
      obtain ⟨u, hu, hle⟩ := frequently_iff_seq_forall.1 (not_eventually.1 eva_108)
      exact (not_le.2 hc)
        (IterateGrowthBounds.bound_of_tendsto u x c (tendsto_iff_dist_tendsto_zero.1 hu) fun i => not_lt.1 (hle i))
    exact (continuous_neg.comp continuous_coe_ennreal_ereal).comp_lowerSemicontinuous_antitone eventually_rank_ge
      fun a b h => EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 h)

theorem constant_coordinate_relation : Mri_100.ExtremalGrowthParameter (iterate_growth_rate : IterateGrowthBounds Λ M → EReal) 0 := by
  refine ⟨fun S => by simp [iterate_growth_rate, EReal.coe_ennreal_nonneg], fun a => ?_⟩
  rw [Mri_100.zero_step]
  split_ifs <;> simp [iterate_growth_rate, coefficient_bound_top_eq_zero, coefficient_bound_eq_of_relations_eq]

theorem filtration_pairing_add_eq_integral (ξ : TranscendentalParameter Λ M) : Mri_100.local_derivation_defect iterate_growth_rate 0 ξ = ξ.ideal_tuple_condition := by
  simp [Mri_100.local_derivation_defect, TranscendentalParameter.ideal_tuple_condition, iterate_growth_rate]

theorem lower_semicontinuous_ideal_condition : LowerSemicontinuous (TranscendentalParameter.ideal_tuple_condition : TranscendentalParameter Λ M → ℝ≥0∞) := by
  have e : Mri_100.local_derivation_defect (iterate_growth_rate (Λ := Λ) (M := M)) 0 = TranscendentalParameter.ideal_tuple_condition := funext filtration_pairing_add_eq_integral
  exact e ▸ constant_coordinate_relation.lower_semicontinuous_derivation_defect iterate_growth_supermodular

theorem step_bound_ne_top {ξ : TranscendentalParameter Λ M} (fin : (range ξ.step).Finite) (h : ξ.transcendental_parameter_condition) (a : ℝ) : (ξ.step a).coefficient_bound_of_algebraic_independence ≠ ∞ := by
  intro ha
  obtain ⟨b, hb, e⟩ := Mri_100.exists_left_step_eq fin a
  refine h (top_unique ((le_of_eq ?_).trans (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∞) fun c hc => by
    rw [le_antisymm (e ▸ ξ.anti hc.1) (ξ.anti hc.2), ha]]
  rw [setLIntegral_const, Real.volume_Icc,
    ENNReal.top_mul (ENNReal.ofReal_pos.2 (sub_pos.2 hb)).ne']

theorem ideal_value_eq_integral {ξ : TranscendentalParameter Λ M} (fin : (range ξ.step).Finite) (h : ∀ a, (ξ.step a).coefficient_bound_of_algebraic_independence ≠ ∞) :
    ξ.ideal_tuple_condition = ENNReal.ofReal (∫ a, (ξ.step a).coefficient_bound_of_algebraic_independence.toReal) := by
  have int : Integrable fun a => (ξ.step a).coefficient_bound_of_algebraic_independence.toReal :=
    Mri_100.integrable_comp_step_1 fin (fun S => S.coefficient_bound_of_algebraic_independence.toReal) (by simp [coefficient_bound_eq_of_relations_eq]) (by simp [coefficient_bound_top_eq_zero])
  rw [TranscendentalParameter.ideal_tuple_condition, ofReal_integral_eq_lintegral_ofReal int (.of_forall fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun a => (ENNReal.ofReal_toReal (h a)).symm

theorem exists_finite_step_approximation_2 {ξ : TranscendentalParameter Λ M} (h : ξ.transcendental_parameter_condition) {ε : ℝ} (hε : 0 < ε) : ∃ y : TranscendentalParameter Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).coefficient_bound_of_algebraic_independence ≠ ∞) ∧ dist ξ y < ε ∧ y.coefficient_bound_of_algebraic_independence ≤ ξ.coefficient_bound_of_algebraic_independence := by
  obtain ⟨y, fin, -, mab_100, le⟩ := constant_coordinate_relation.exists_step_filtration_approximation iterate_growth_supermodular ξ hε
  rw [filtration_pairing_add_eq_integral, filtration_pairing_add_eq_integral] at le
  exact ⟨y, fin, step_bound_ne_top fin (ne_top_of_le_ne_top h le), mab_100, ENNReal.toReal_mono h le⟩

theorem exists_finite_exceptional_specializations (ξ : TranscendentalParameter Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ y : TranscendentalParameter Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).coefficient_bound_of_algebraic_independence ≠ ∞) ∧ dist ξ y < ε := by
  have sup : ∀ a b : IterateGrowthBounds Λ M, a.coefficient_bound_of_algebraic_independence ≠ ∞ → b.coefficient_bound_of_algebraic_independence ≠ ∞ → (a ⊔ b).coefficient_bound_of_algebraic_independence ≠ ∞ := fun a b ha hb =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ha, hb⟩) (le_self_add.trans (IterateGrowthBounds.coefficient_bound_add_le a b))
  have mab_100 : ∀ x : IterateGrowthBounds Λ M, ∀ δ > 0, ∃ b : IterateGrowthBounds Λ M, b.coefficient_bound_of_algebraic_independence ≠ ∞ ∧ Con_101.is_term_conditional_prod x b < δ := fun x δ hδ => by
    obtain ⟨f, 𝔟, hb, mab_100⟩ := x.2 (δ / 2) (half_pos hδ)
    refine ⟨IterateGrowthBounds.gen Λ f 𝔟 hb, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (IterateGrowthBounds.generator_bound_le_div f 𝔟 hb), ?_⟩
    exact ((IterateGrowthBounds.product_bound_iff x (IterateGrowthBounds.gen Λ f 𝔟 hb) (δ / 2)).2 mab_100).trans_lt (half_lt_self hδ)
  have top : (⊤ : IterateGrowthBounds Λ M).coefficient_bound_of_algebraic_independence ≠ ∞ := by simp [coefficient_bound_top_eq_zero]
  have bot : (⊥ : IterateGrowthBounds Λ M).coefficient_bound_of_algebraic_independence ≠ ∞ := by simp [coefficient_bound_eq_of_relations_eq]
  have dense := Mri_100.dense_finite_step_filtrations (𝒟 := {x : IterateGrowthBounds Λ M | x.coefficient_bound_of_algebraic_independence ≠ ∞}) top bot
    (fun a ha b hb => sup a b ha hb)
    fun x δ hδ => mab_100 x δ hδ
  obtain ⟨y, hy, fin, hd⟩ := Metric.dense_iff.1 dense ξ ε hε
  refine ⟨y, fin, hd, ?_⟩
  rw [dist_comm]
  exact Metric.mem_ball.1 hy

end PolynomialIntegrals_3
end weighted_atlas_transform
end Ari_102

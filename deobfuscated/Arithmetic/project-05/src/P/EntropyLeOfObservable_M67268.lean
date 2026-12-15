module

public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable {Γ Δ Θ : Type}

namespace FiniteMeasureModels
theorem compatible_extension_property {Z : characteristic_locus → Γ} {I : Finset prime_measure_index} (h : DependsOn Z (I : Set prime_measure_index)) (P : Γ → Prop) :
    thi_100 (fun ω => P (Z ω)) = complex_function_condition_2.thi_100 fun x : finite_configuration_1 I => P (Z (exists_countable_compatible_extension I x)) :=
  event_weight_eq_finite_weight (depends_on_of_observable h (observable_relation_comp_1 Z P))

theorem entropy_eq_finite_restriction {Z : characteristic_locus → Γ} {I : Finset prime_measure_index} (h : DependsOn Z (I : Set prime_measure_index)) :
    H Z = complex_function_condition_2.H fun x : finite_configuration_1 I => Z (exists_countable_compatible_extension I x) := by
  classical
  rw [H, complex_function_condition_2.H, finsum_eq_sum_of_support_subset (s := Finset.univ.image fun x : finite_configuration_1 I => Z (exists_countable_compatible_extension I x))]
  · exact Finset.sum_congr (by congr) fun c _ => congrArg _ (compatible_extension_property h (· = c))
  · intro c hc
    by_contra hc'
    refine hc ((congrArg _ (measure_eq_zero_of_forall_not fun ω e => hc' ?_)).trans Real.negMulLog_zero)
    exact Finset.mem_image.2 ⟨fin_110 I ω, Finset.mem_univ _, (apply_extension_projection h ω).trans e⟩

theorem depends_on_trace_pairing {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {S : Set prime_measure_index} (h : DependsOn Z S) (h' : DependsOn Z' S) :
    DependsOn (exi_114 Z Z') S := fun _ _ e => Prod.ext (h e) (h' e)
end FiniteMeasureModels

theorem entropy_eq_kernel_bound {Z : characteristic_locus → Γ} {I : Finset prime_measure_index} (h : DependsOn Z (I : Set prime_measure_index)) : H Z = exists_uniform_residue_bound I (Setoid.ker Z) := by
  rw [FiniteMeasureModels.entropy_eq_finite_restriction h, quotient_entropy_eq]
  exact complex_function_condition_2.entropy_eq_of_same_fibers fun _ _ => Quotient.eq
theorem entropy_nonneg (Z : characteristic_locus → Γ) : 0 ≤ H Z :=
  finsum_nonneg fun _ => Real.negMulLog_nonneg (FiniteMeasureModels.frame_weight_nonneg _) (FiniteMeasureModels.event_weight_le_one _)
theorem siegel_uniformization_1.H [Fintype Γ] {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) : H E = Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h.1
  rw [FiniteMeasureModels.entropy_eq_finite_restriction hI]
  exact complex_function_condition_2.entropy_uniform fun c => (FiniteMeasureModels.compatible_extension_property hI (· = c)).symm.trans (h.2 c)
theorem entropy_le_of_observable {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : observable_relation Z' Z) : H Z' ≤ H Z := by
  obtain ⟨I, hI⟩ := h
  rw [FiniteMeasureModels.entropy_eq_finite_restriction hI, FiniteMeasureModels.entropy_eq_finite_restriction (FiniteMeasureModels.depends_on_of_observable hI h')]
  exact complex_function_condition_2.entropy_le_of_fiber_refinement fun _ _ => h' _ _
theorem joint_entropy_le_add {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : Loc Z') : H (exi_114 Z Z') ≤ H Z + H Z' := by
  obtain ⟨I, hI, hI'⟩ := FiniteMeasureModels.exists_common_finite_support_1 h h'
  rw [FiniteMeasureModels.entropy_eq_finite_restriction hI, FiniteMeasureModels.entropy_eq_finite_restriction hI', FiniteMeasureModels.entropy_eq_finite_restriction (FiniteMeasureModels.depends_on_trace_pairing hI hI')]
  exact complex_function_condition_2.joint_entropy_le_add _ _
theorem Indep.H {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') : H (exi_114 Z Z') = H Z + H Z' := by
  obtain ⟨I, hI, hI'⟩ := FiniteMeasureModels.exists_common_finite_support_1 h.1 h.2.1
  rw [FiniteMeasureModels.entropy_eq_finite_restriction hI, FiniteMeasureModels.entropy_eq_finite_restriction hI', FiniteMeasureModels.entropy_eq_finite_restriction (FiniteMeasureModels.depends_on_trace_pairing hI hI')]
  refine complex_function_condition_2.entropy_pair_eq_add_of_independent fun a b => ?_
  rw [← FiniteMeasureModels.compatible_extension_property hI (· = a), ← FiniteMeasureModels.compatible_extension_property hI' (· = b), ← h.2.2]
  exact (FiniteMeasureModels.compatible_extension_property (FiniteMeasureModels.depends_on_trace_pairing hI hI') fun x => x.1 = a ∧ x.2 = b).symm
theorem disagreement_log_bound {Z Z' : characteristic_locus → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H (exi_114 Z Z') - H Z' ≤ Real.binEntropy (thi_100 fun ω => Z ω ≠ Z' ω) + (thi_100 fun ω => Z ω ≠ Z' ω) * Real.log N := by
  obtain ⟨I, hI, hI'⟩ := FiniteMeasureModels.exists_common_finite_support_1 h h'
  have exists_uniform_approximation_exponent := complex_function_condition_2.conditional_entropy_error_bound (fun x : FiniteMeasureModels.finite_configuration_1 I => Z (exists_countable_compatible_extension I x)) (fun x => Z' (exists_countable_compatible_extension I x)) id h.finite_range_of_map_mem_finset.toFinset
    fun x => by simp
  have log : Real.log h.finite_range_of_map_mem_finset.toFinset.card ≤ Real.log N :=
    Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 ⟨Z 0, by simp⟩))
      (Nat.cast_le.2 (Set.ncard_eq_toFinset_card _ h.finite_range_of_map_mem_finset ▸ hN))
  rw [FiniteMeasureModels.entropy_eq_finite_restriction hI', FiniteMeasureModels.entropy_eq_finite_restriction (FiniteMeasureModels.depends_on_trace_pairing hI hI'),
    FiniteMeasureModels.compatible_extension_property (FiniteMeasureModels.depends_on_trace_pairing hI hI') fun x => x.1 ≠ x.2]
  exact exists_uniform_approximation_exponent.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left log (complex_function_condition_2.frame_weight_nonneg _)))
theorem entropy_le_bin_entropy_add_mul_log [Fintype Γ] {Z : characteristic_locus → Γ} (h : Loc Z) (c₀ : Γ) : H Z ≤ Real.binEntropy (thi_100 fun ω => Z ω ≠ c₀) +
    (thi_100 fun ω => Z ω ≠ c₀) * Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  have exists_uniform_approximation_exponent := complex_function_condition_2.exists_uniform_approximation_exponent (fun x : FiniteMeasureModels.finite_configuration_1 I => Z (exists_countable_compatible_extension I x)) (fun _ => ()) fun _ => c₀
  have unit : complex_function_condition_2.H (fun _ : FiniteMeasureModels.finite_configuration_1 I => ()) ≤ 0 := by simpa using complex_function_condition_2.entropy_le_log_card_of_loc fun _ : FiniteMeasureModels.finite_configuration_1 I => ()
  have mono : complex_function_condition_2.H (fun x : FiniteMeasureModels.finite_configuration_1 I => Z (exists_countable_compatible_extension I x)) ≤ complex_function_condition_2.H fun x : FiniteMeasureModels.finite_configuration_1 I => (Z (exists_countable_compatible_extension I x), ()) :=
    complex_function_condition_2.entropy_le_of_fiber_refinement fun _ _ => congrArg Prod.fst
  rw [FiniteMeasureModels.entropy_eq_finite_restriction hI, FiniteMeasureModels.compatible_extension_property hI (· ≠ c₀)]
  rw [complex_function_condition_2.joint_statistic] at exists_uniform_approximation_exponent
  linarith

end Ari_102.PrimeLocalAnalysis

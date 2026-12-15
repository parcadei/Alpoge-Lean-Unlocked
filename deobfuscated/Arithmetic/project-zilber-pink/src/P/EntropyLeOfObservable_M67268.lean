module

public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis

variable {Γ Δ Θ : Type}

namespace FiniteMeasureModels

theorem compatible_extension_property {Z : characteristic_locus → Γ} {I : Finset prime_measure_index} (h : DependsOn Z (I : Set prime_measure_index))
    (P : Γ → Prop) : thi_100 (fun ω => P (Z ω)) = complex_function_condition_2.thi_100 fun x : finite_configuration_1 I => P (Z (exists_countable_compatible_extension I x)) :=
  event_weight_eq_finite_weight fun _ _ hxy ↦ by simp only [h hxy]

theorem entropy_eq_finite_restriction {Z : characteristic_locus → Γ} {I : Finset prime_measure_index} (h : DependsOn Z (I : Set prime_measure_index)) :
    H Z = complex_function_condition_2.H fun x : finite_configuration_1 I => Z (exists_countable_compatible_extension I x) := by
  classical
  unfold H complex_function_condition_2.H
  rw [finsum_congr fun c ↦ congrArg Real.negMulLog (compatible_extension_property h (· = c))]
  exact finsum_eq_sum_of_support_subset _ fun _ hc ↦ by_contra fun _ ↦ hc (by simp_all [complex_function_condition_2.thi_100])

theorem depends_on_trace_pairing {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {S : Set prime_measure_index} (h : DependsOn Z S)
    (h' : DependsOn Z' S) : DependsOn (exi_114 Z Z') S :=
  fun _ _ hxy ↦ Prod.ext (h hxy) (h' hxy)

end FiniteMeasureModels

open FiniteMeasureModels

theorem entropy_eq_kernel_bound {Z : characteristic_locus → Γ} {I : Finset prime_measure_index} (h : DependsOn Z (I : Set prime_measure_index)) :
    H Z = exists_uniform_residue_bound I (Setoid.ker Z) := by
  rw [entropy_eq_finite_restriction h, quotient_entropy_eq]
  exact complex_function_condition_2.entropy_eq_of_same_fibers fun _ _ ↦ Quotient.eq

theorem entropy_nonneg (Z : characteristic_locus → Γ) : 0 ≤ H Z :=
  finsum_nonneg fun _ ↦ Real.negMulLog_nonneg (frame_weight_nonneg _) (event_weight_le_one _)

theorem siegel_uniformization_1.H [Fintype Γ] {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) : H E = Real.log (Fintype.card Γ) := by
  obtain ⟨⟨I, hI⟩, hu⟩ := h
  rw [entropy_eq_finite_restriction hI]
  exact complex_function_condition_2.entropy_uniform fun a ↦ (compatible_extension_property hI (· = a)).symm.trans (hu a)

theorem entropy_le_of_observable {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : observable_relation Z' Z) : H Z' ≤ H Z := by
  obtain ⟨I, hI⟩ := h
  rw [entropy_eq_finite_restriction hI, entropy_eq_finite_restriction fun x y hxy ↦ h' x y (hI hxy)]
  exact complex_function_condition_2.entropy_le_of_fiber_refinement fun _ _ hxy ↦ h' _ _ hxy

private theorem exists_common_dependency_set {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : Loc Z) (hZ' : Loc Z') :
    ∃ K : Finset prime_measure_index, DependsOn Z (K : Set prime_measure_index) ∧ DependsOn Z' (K : Set prime_measure_index) :=
  let ⟨I, hI⟩ := int_109; let ⟨J, blo_104⟩ := hZ'
  ⟨I ∪ J, hI.mono (by simp), blo_104.mono (by simp)⟩

theorem joint_entropy_le_add {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : Loc Z') :
    H (exi_114 Z Z') ≤ H Z + H Z' := by
  obtain ⟨K, hK, hK'⟩ := exists_common_dependency_set h h'
  rw [entropy_eq_finite_restriction (depends_on_trace_pairing hK hK'), entropy_eq_finite_restriction hK, entropy_eq_finite_restriction hK']
  exact complex_function_condition_2.joint_entropy_le_add _ _

theorem Indep.H {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') : H (exi_114 Z Z') = H Z + H Z' := by
  obtain ⟨K, hK, hK'⟩ := exists_common_dependency_set h.1 h.2.1
  have hP := depends_on_trace_pairing hK hK'
  rw [entropy_eq_finite_restriction hP, entropy_eq_finite_restriction hK, entropy_eq_finite_restriction hK']
  refine complex_function_condition_2.entropy_pair_eq_add_of_independent fun a b => ?_
  rw [← compatible_extension_property hK (· = a), ← compatible_extension_property hK' (· = b), ← h.2.2 a b]
  exact (compatible_extension_property hP fun p => p.1 = a ∧ p.2 = b).symm

theorem disagreement_log_bound {Z Z' : characteristic_locus → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ}
    (hN : (Set.range Z).ncard ≤ N) : H (exi_114 Z Z') - H Z' ≤
      Real.binEntropy (thi_100 fun ω => Z ω ≠ Z' ω) + (thi_100 fun ω => Z ω ≠ Z' ω) * Real.log N := by
  classical
  obtain ⟨K, hK, hK'⟩ := exists_common_dependency_set h h'
  set s : Finset Γ := Finset.univ.image fun x => Z (exists_countable_compatible_extension K x)
  have hR : Set.range (fun x => Z (exists_countable_compatible_extension K x)) = Set.range Z :=
    (Set.range_subset_iff.2 fun x => Set.mem_range_self _).antisymm
      (Set.range_subset_iff.2 fun ω => ⟨fin_110 K ω, apply_extension_projection hK ω⟩)
  have hcard : s.card ≤ N := by
    rwa [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ, hR]
  have exh_100 : Real.log s.card ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos s.card with h | h
    · simp [h, Real.log_natCast_nonneg]
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hcard)
  have hF := complex_function_condition_2.conditional_entropy_error_bound (fun x => Z (exists_countable_compatible_extension K x)) (fun x => Z' (exists_countable_compatible_extension K x)) id s
    fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hP := depends_on_trace_pairing hK hK'
  simp only [complex_function_condition_2.joint_statistic, id] at hF
  rw [entropy_eq_finite_restriction hP, entropy_eq_finite_restriction hK', compatible_extension_property hP fun p => p.1 ≠ p.2]
  linarith [mul_le_mul_of_nonneg_left exh_100
    (complex_function_condition_2.frame_weight_nonneg fun x => Z (exists_countable_compatible_extension K x) ≠ Z' (exists_countable_compatible_extension K x))]

theorem entropy_le_bin_entropy_add_mul_log [Fintype Γ] {Z : characteristic_locus → Γ} (h : Loc Z) (c₀ : Γ) :
    H Z ≤ Real.binEntropy (thi_100 fun ω => Z ω ≠ c₀) +
      (thi_100 fun ω => Z ω ≠ c₀) * Real.log (Fintype.card Γ) := by
  obtain ⟨K, hK⟩ := h
  have hF := complex_function_condition_2.exists_uniform_approximation_exponent (fun x => Z (exists_countable_compatible_extension K x)) (fun _ => ()) fun _ => c₀
  have h0 := complex_function_condition_2.entropy_le_log_card_of_loc fun _ : finite_configuration_1 K => ()
  simp [complex_function_condition_2.joint_statistic] at hF h0
  rw [entropy_eq_finite_restriction hK, compatible_extension_property hK fun c => c ≠ c₀]
  linarith [complex_function_condition_2.entropy_le_of_fiber_refinement (Y := fun x => Z (exists_countable_compatible_extension K x)) (Z := fun x => (Z (exists_countable_compatible_extension K x), ()))
    fun _ _ => congrArg Prod.fst]

end Ari_102.PrimeLocalAnalysis

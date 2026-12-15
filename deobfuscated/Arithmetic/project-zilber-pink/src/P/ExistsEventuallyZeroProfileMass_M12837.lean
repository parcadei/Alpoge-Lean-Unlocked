module
public import P.LintegralWeightedMeasureLe_M51666

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeIntegrals_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

def combined_weight_family (p n : ℕ) (A C : ℕ → ℝ → ℝ≥0) {J : Type} (ρ : J → ℕ → ℝ → ℝ≥0) : Fin n ⊕ (J × Fin n) → ℝ → ℝ :=
  Sum.elim (fun m => (ima_100 p).indicator fun μ => ((A m μ : ℝ) - C m μ) / μ)
    (fun q => (ima_100 p).indicator fun μ => (ρ q.1 q.2 μ : ℝ))

def modular_event_scalar (S : DerivationEmbeddingInvariance D) (n : ℕ) (N' : Finset (OnePoint (ZMod p))) (U : ι → Set ℝ) (A C : ℕ → ℝ → ℝ≥0)
    (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) : scalar_extension_condition_1 p W.M :=
  theta_residue_extension S n N' U (indexed_profile_mass n U A C) (combine_profiles n U A C) E₁ E₂

omit [Fintype ι] [Fintype J] in
theorem prime_projection_estimate (hW : pri_102) {V : Set ℝ} (hV : MeasurableSet V) (h_loc_23300 : V ⊆ ima_100 p) {j : ℕ}
    (hj : j ≤ n) : nonnegative_function_family_bound n (pri_103 j (recursive_weight_bound V)) := by
  refine ⟨fun m => ?_, ⟨(p : ℝ).toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [pri_103]
    split_ifs
    · exact Measurable.indicator measurable_real_toNNReal hV
    · exact measurable_const
  · simp only [pri_103]
    split_ifs
    · by_cases hμ : μ ∈ V
      · have h := h_loc_23300 hμ
        rw [hW.1 p] at h
        simp only [recursive_weight_bound, Set.indicator_of_mem hμ]
        exact Real.toNNReal_le_toNNReal h.2.le
      · simp [recursive_weight_bound, Set.indicator_of_notMem hμ]
    · exact zero_le
  · simp only [pri_103]
    split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  · simp only [pri_103]
    rw [if_neg (by omega)]

theorem exists_eventually_zero_profile_mass {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ} {U : ι → Set ℝ} (hU : local_family_condition p δ' f U) :
    (∀ i, ∀ μ ∈ U i, 0 < μ) ∧ (∀ i, U i ⊆ ima_100 p) ∧ ∀ m, n ≤ m → indexed_profile_mass n U A C m = 0 := by
  obtain ⟨-, -, hUc, hlo, -⟩ := hU
  refine ⟨fun i μ hμ => ?_, fun i => (Set.subset_iUnion U i).trans hUc.le, fun m hm => ?_⟩
  · obtain ⟨lo, hle_130, hsub⟩ := hlo i
    exact lt_of_lt_of_le hle_130 (hsub hμ).1
  · funext i
    simp [indexed_profile_mass, not_lt.2 hm]

omit [Fintype J] in
theorem combined_weight_bounded (hW : pri_102) (hA : nonnegative_function_family_bound n A) (hC : nonnegative_function_family_bound n C) (ρ : J → ℕ → ℝ → ℝ≥0)
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ ima_100 p, (ρ j m μ : ℝ) ≤ μ) :
    ∀ k, Measurable (combined_weight_family p n A C ρ k) ∧ ∃ B : ℝ, ∀ μ, |combined_weight_family p n A C ρ k μ| ≤ B := by
  have h_loc_18809 : MeasurableSet (ima_100 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  obtain ⟨mem_top_of_mem_bot, hBA⟩ := hA.2.1
  obtain ⟨bounded_presentation_embedding, hBC⟩ := hC.2.1
  intro k
  rcases k with m | q
  · simp only [combined_weight_family, Sum.elim_inl]
    refine ⟨Measurable.indicator ((((hA.1 m).coe_nnreal_real).sub (hC.1 m).coe_nnreal_real).div measurable_id) h_loc_18809,
      mem_top_of_mem_bot + bounded_presentation_embedding, fun μ => ?_⟩
    by_cases hμ : μ ∈ ima_100 p
    · rw [Set.indicator_of_mem hμ]
      have h1 : (1 : ℝ) < μ := by
        have h := hμ
        rw [hW.1 p] at h
        exact h.1
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < μ)]
      refine (div_le_self (abs_nonneg _) h1.le).trans ?_
      have hA' : ((A m μ : ℝ)) ≤ mem_top_of_mem_bot := by exact_mod_cast hBA m μ
      have hC' : ((C m μ : ℝ)) ≤ bounded_presentation_embedding := by exact_mod_cast hBC m μ
      have h0 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have h_loc_23187 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      rw [abs_le]
      constructor <;> push_cast <;> linarith
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity
  · simp only [combined_weight_family, Sum.elim_inr]
    refine ⟨Measurable.indicator (hρ q.1 q.2).1.coe_nnreal_real h_loc_18809, p, fun μ => ?_⟩
    by_cases hμ : μ ∈ ima_100 p
    · rw [Set.indicator_of_mem hμ, abs_of_nonneg (NNReal.coe_nonneg _)]
      have h := hμ
      rw [hW.1 p] at h
      exact ((hρ q.1 q.2).2 μ hμ).trans h.2.le
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity

theorem combined_residue_profile_bound (hW : pri_102) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : nonnegative_function_family_bound n A)
    (hC : nonnegative_function_family_bound n C) (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (combine_residue_coordinates_with_add_hom relation_idempotent_presentation ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, nonnegative_function_family_bound n (combine_residue_coordinates_with_add_hom j)) (h_loc_7048 : ∀ j, nonnegative_function_family_bound n (relation_idempotent_presentation j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ ima_100 p, (ρ j m μ : ℝ) ≤ μ)
    (h_loc_19504 : ∀ j m, ∀ μ ∈ ima_100 p, C m μ < A m μ → relation_idempotent_presentation j m μ + ρ j m μ ≤ combine_residue_coordinates_with_add_hom j m μ)
    (h_mem_2241 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ ima_100 p, ρ j m μ ≤ t ∧ t ≤ combine_residue_coordinates_with_add_hom j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ ima_100 p, relation_idempotent_presentation j m μ ≤ combine_residue_coordinates_with_add_hom j m μ ∧ combine_residue_coordinates_with_add_hom j (m + 1) μ ≤ relation_idempotent_presentation j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : local_family_condition p δ' (combined_weight_family p n A C ρ) U) : (modular_event_scalar S n N' U A C E₁ E₂).transcendental_parameter_condition := by
  obtain ⟨hpos, hUI, hγ⟩ := exists_eventually_zero_profile_mass (A := A) (C := C) (n := n) hU
  exact (disjoint_family_estimate S hW hN' hE hU.1 hU.2.1 hUI (indexed_profile_mass n U A C) hγ
    (disjoint_partition_estimate hC hU.1 hU.2.1 hpos hU.2.2.1 hAC)).1

theorem combined_residue_integral_bound (hW : pri_102) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : nonnegative_function_family_bound n A)
    (hC : nonnegative_function_family_bound n C) (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (combine_residue_coordinates_with_add_hom relation_idempotent_presentation ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, nonnegative_function_family_bound n (combine_residue_coordinates_with_add_hom j)) (h_loc_7048 : ∀ j, nonnegative_function_family_bound n (relation_idempotent_presentation j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ ima_100 p, (ρ j m μ : ℝ) ≤ μ)
    (h_loc_19504 : ∀ j m, ∀ μ ∈ ima_100 p, C m μ < A m μ → relation_idempotent_presentation j m μ + ρ j m μ ≤ combine_residue_coordinates_with_add_hom j m μ)
    (h_mem_2241 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ ima_100 p, ρ j m μ ≤ t ∧ t ≤ combine_residue_coordinates_with_add_hom j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ ima_100 p, relation_idempotent_presentation j m μ ≤ combine_residue_coordinates_with_add_hom j m μ ∧ combine_residue_coordinates_with_add_hom j (m + 1) μ ≤ relation_idempotent_presentation j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : local_family_condition p δ' (combined_weight_family p n A C ρ) U) :
    ∀ s : OnePoint (padic_matrix_set_transform p), bou_100 (exi_114 E₁ E₂) ((modular_event_scalar S n N' U A C E₁ E₂).exi_113 s) := by
  obtain ⟨hpos, hUI, hγ⟩ := exists_eventually_zero_profile_mass (A := A) (C := C) (n := n) hU
  exact (disjoint_family_estimate S hW hN' hE hU.1 hU.2.1 hUI (indexed_profile_mass n U A C) hγ
    (disjoint_partition_estimate hC hU.1 hU.2.1 hpos hU.2.2.1 hAC)).2.1

theorem combined_residue_pairing_bound (hW : pri_102) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : nonnegative_function_family_bound n A)
    (hC : nonnegative_function_family_bound n C) (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (combine_residue_coordinates_with_add_hom relation_idempotent_presentation ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, nonnegative_function_family_bound n (combine_residue_coordinates_with_add_hom j)) (h_loc_7048 : ∀ j, nonnegative_function_family_bound n (relation_idempotent_presentation j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ ima_100 p, (ρ j m μ : ℝ) ≤ μ)
    (h_loc_19504 : ∀ j m, ∀ μ ∈ ima_100 p, C m μ < A m μ → relation_idempotent_presentation j m μ + ρ j m μ ≤ combine_residue_coordinates_with_add_hom j m μ)
    (h_mem_2241 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ ima_100 p, ρ j m μ ≤ t ∧ t ≤ combine_residue_coordinates_with_add_hom j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ ima_100 p, relation_idempotent_presentation j m μ ≤ combine_residue_coordinates_with_add_hom j m μ ∧ combine_residue_coordinates_with_add_hom j (m + 1) μ ≤ relation_idempotent_presentation j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : local_family_condition p δ' (combined_weight_family p n A C ρ) U) :
    ∀ u : W.M.F, admissible_parameter u → 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) (modular_event_scalar S n N' U A C E₁ E₂) := by
  obtain ⟨hpos, hUI, hγ⟩ := exists_eventually_zero_profile_mass (A := A) (C := C) (n := n) hU
  have hφ := disjoint_partition_estimate hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  intro u hu
  have outside_exceptional_primes : ∀ {b e : ℕ → ℝ → ℝ≥0}, nonnegative_function_family_bound n b → nonnegative_function_family_bound n e → ∀ w,
      0 ≤ matrix_family_bilinear_form u (projective_residue_weight S n b e E₁ E₂ w) := by
    intro b e hb he w
    have hl := (uniformization_projective_transform (p := p) hE w).1
    simp only [projective_residue_weight, scaled_pair_sum]
    have h1 := pairing_increments_nonneg S hb (siegel_uniformization_1.exists_level_three_translate hl) hu
    have h2 := pairing_increments_nonneg S he (siegel_uniformization_1.snd hl) hu
    rw [matrix_family_pairing_comm] at h1 h2
    linarith [pairing_box_add_of_opposite u (sum_filtration_increments S n b (projective_linear_combination E₁ E₂ w)) (sum_filtration_increments S n e (projective_cases E₁ E₂ w))]
  unfold modular_event_scalar theta_residue_extension
  refine le_trans ?_ (pairing_box_add_of_opposite _ _ _)
  refine add_nonneg ?_ ?_
  · refine le_trans ?_ (sum_bilinear_form_le _ _ _)
    refine Finset.sum_nonneg fun q hq => ?_
    rw [matrix_family_bilinear_form_smul_right]
    refine mul_nonneg (NNReal.coe_nonneg _) ?_
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    have hg := projective_residue_form_bound S hW (hU.1 q.2) (hUI q.2) hm hN' hE u
    refine le_trans (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun w _ => outside_exceptional_primes ?_ ?_ w)) hg
    · exact prime_projection_estimate hW (hU.1 q.2) (hUI q.2) (by omega)
    · exact prime_projection_estimate hW (hU.1 q.2) (hUI q.2) (by omega)
  · rw [TranscendentalParameter.bilinear_form_eq_of_frame]
    exact outside_exceptional_primes hφ hφ _

theorem weight_sum_le {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K} {κ : Type} (t : Finset κ)
    (ξ : κ → TranscendentalParameter Λ M) : (prime_power_fiber_scaling_finset_sum t ξ).ideal_tuple_condition ≤ ∑ i ∈ t, (ξ i).ideal_tuple_condition := by
  have h0 : (0 : TranscendentalParameter Λ M).ideal_tuple_condition = 0 := by
    rw [← MetricCone.nnreal_zero_smul (0 : TranscendentalParameter Λ M), TranscendentalParameter.differential_operator_smul]
    simp
  have key : ∀ l : List κ, ((l.map ξ).foldr (· ⊞₂ ·) 0 : TranscendentalParameter Λ M).ideal_tuple_condition ≤ (l.map fun i => (ξ i).ideal_tuple_condition).sum := by
    intro l
    induction l with
    | nil => simp [h0]
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (TranscendentalParameter.ideal_tuple_subadditive _ _).trans (add_le_add le_rfl ih)
  rw [← Finset.sum_map_toList]
  exact key t.toList

theorem combined_residue_error_bound (hW : pri_102) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : nonnegative_function_family_bound n A)
    (hC : nonnegative_function_family_bound n C) (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (combine_residue_coordinates_with_add_hom relation_idempotent_presentation ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, nonnegative_function_family_bound n (combine_residue_coordinates_with_add_hom j)) (h_loc_7048 : ∀ j, nonnegative_function_family_bound n (relation_idempotent_presentation j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ ima_100 p, (ρ j m μ : ℝ) ≤ μ)
    (h_loc_19504 : ∀ j m, ∀ μ ∈ ima_100 p, C m μ < A m μ → relation_idempotent_presentation j m μ + ρ j m μ ≤ combine_residue_coordinates_with_add_hom j m μ)
    (h_mem_2241 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ ima_100 p, ρ j m μ ≤ t ∧ t ≤ combine_residue_coordinates_with_add_hom j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ ima_100 p, relation_idempotent_presentation j m μ ≤ combine_residue_coordinates_with_add_hom j m μ ∧ combine_residue_coordinates_with_add_hom j (m + 1) μ ≤ relation_idempotent_presentation j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : local_family_condition p δ' (combined_weight_family p n A C ρ) U) :
    (modular_event_scalar S n N' U A C E₁ E₂).coefficient_bound_of_algebraic_independence ≤ ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((A m μ : ℝ) - C m μ) * μ ∂rea_101 p := by
  classical
  haveI hfm : IsFiniteMeasure (rea_101 p) := by
    haveI : IsFiniteMeasure (volume.restrict (Set.Ico (1 : ℝ) p)) :=
      isFiniteMeasure_restrict.2 measure_Ico_lt_top.ne
    have hinv : Integrable (fun μ : ℝ => μ⁻¹) (volume.restrict (Set.Ico (1 : ℝ) p)) := by
      refine Integrable.of_bound measurable_inv.aestronglyMeasurable 1
        ((ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ fun μ hμ => ?_))
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith [hμ.1]))]
      exact inv_le_one_of_one_le₀ hμ.1
    unfold rea_101
    exact isFiniteMeasure_withDensity_ofReal hinv.2
  obtain ⟨hpos, hUI, -⟩ := exists_eventually_zero_profile_mass (A := A) (C := C) (n := n) hU
  have h_loc_18809 : MeasurableSet (ima_100 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hmem : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hfin : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (theta_scalar_extension S n N' (U q.2) q.1 E₁ E₂).transcendental_parameter_condition :=
    fun q hq => theta_scalar_extension_condition S hW (hU.1 q.2) (hUI q.2) (hmem q hq) hN' hE
  have h_loc_2606 : (modular_event_scalar S n N' U A C E₁ E₂).ideal_tuple_condition ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (indexed_profile_mass n U A C q.1 q.2 : ENNReal) * (theta_scalar_extension S n N' (U q.2) q.1 E₁ E₂).ideal_tuple_condition := by
    unfold modular_event_scalar theta_residue_extension
    refine (TranscendentalParameter.ideal_tuple_subadditive _ _).trans ?_
    rw [TranscendentalParameter.specialization_relation_vanishes, add_zero]
    exact (weight_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun q _ => TranscendentalParameter.differential_operator_smul _ _))
  have eva_108 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (indexed_profile_mass n U A C q.1 q.2 : ENNReal) * (theta_scalar_extension S n N' (U q.2) q.1 E₁ E₂).ideal_tuple_condition ≠ ⊤ :=
    fun q hq => ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin q hq)
  have h1 : (modular_event_scalar S n N' U A C E₁ E₂).coefficient_bound_of_algebraic_independence ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (indexed_profile_mass n U A C q.1 q.2 : ℝ) * (theta_scalar_extension S n N' (U q.2) q.1 E₁ E₂).coefficient_bound_of_algebraic_independence := by
    have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 eva_108) h_loc_2606
    rw [ENNReal.toReal_sum eva_108] at h
    simpa only [TranscendentalParameter.coefficient_bound_of_algebraic_independence, ENNReal.toReal_mul, ENNReal.coe_toReal] using h
  have h2 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (indexed_profile_mass n U A C q.1 q.2 : ℝ) * (theta_scalar_extension S n N' (U q.2) q.1 E₁ E₂).coefficient_bound_of_algebraic_independence ≤
        (indexed_profile_mass n U A C q.1 q.2 : ℝ) * pri_101 p (recursive_weight_bound (U q.2)) (recursive_weight_bound (U q.2)) := by
    intro q hq
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    have hd := prime_pairing_contraction S hW (hU.1 q.2) (hUI q.2) (hmem q hq) hN' hE
    have h_le_5261 : 0 ≤ pri_101 p (recursive_weight_bound (U q.2)) (recursive_weight_bound (U q.2)) := by
      unfold pri_101
      exact integral_nonneg fun μ => by positivity
    have hk : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    nlinarith
  have length_condition : ∀ i μ, (recursive_weight_bound (U i) μ : ℝ) ≤ p := by
    intro i μ
    by_cases hμ : μ ∈ U i
    · have h := hUI i hμ
      rw [hW.1 p] at h
      simp only [recursive_weight_bound, Set.indicator_of_mem hμ, Real.coe_toNNReal _ (hpos i μ hμ).le]
      exact h.2.le
    · simp [recursive_weight_bound, Set.indicator_of_notMem hμ]
  have h3 : ∀ m, ∑ i, (indexed_profile_mass n U A C m i : ℝ) * pri_101 p (recursive_weight_bound (U i)) (recursive_weight_bound (U i)) ≤
      ∫ μ in ima_100 p, ((A m μ : ℝ) - C m μ) * μ ∂rea_101 p := by
    intro m
    have hmeas : ∀ i, Measurable fun μ => (recursive_weight_bound (U i) μ : ℝ) * recursive_weight_bound (U i) μ := fun i =>
      have h := (Measurable.indicator measurable_real_toNNReal (hU.1 i)).coe_nnreal_real
      h.mul h
    have hint : ∀ i ∈ (Finset.univ : Finset ι),
        Integrable (fun μ => (indexed_profile_mass n U A C m i : ℝ) * ((recursive_weight_bound (U i) μ : ℝ) * recursive_weight_bound (U i) μ)) (rea_101 p) := by
      intro i _
      refine (Integrable.of_bound (hmeas i).aestronglyMeasurable ((p : ℝ) * p)
        (ae_of_all _ fun μ => ?_)).const_mul _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (length_condition i μ) (length_condition i μ) (NNReal.coe_nonneg _) (Nat.cast_nonneg _)
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ μ, ∑ i, (indexed_profile_mass n U A C m i : ℝ) * ((recursive_weight_bound (U i) μ : ℝ) * recursive_weight_bound (U i) μ) =
        (weighted_set_profile U (indexed_profile_mass n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) := by
      intro μ
      unfold weighted_set_profile
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hμ : μ ∈ U i
      · simp only [recursive_weight_bound, Set.indicator_of_mem hμ]
        ring
      · simp [recursive_weight_bound, Set.indicator_of_notMem hμ]
    have house_zero_2 : ∀ μ, μ ∉ ima_100 p → (weighted_set_profile U (indexed_profile_mass n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) = 0 := by
      intro μ hμ
      rw [weighted_profile_zero_outside _ _ fun i hi => hμ (hUI i hi)]
      simp
    obtain ⟨mem_top_of_mem_bot, hBA⟩ := hA.2.1
    obtain ⟨bounded_presentation_embedding, hBC⟩ := hC.2.1
    have hf_int : Integrable (fun μ => (weighted_set_profile U (indexed_profile_mass n U A C) m μ : ℝ) * (μ.toNNReal : ℝ)) (rea_101 p) := by
      refine Integrable.of_bound (((measurable_weighted_set_profile hU.1 _ m).coe_nnreal_real).mul
        measurable_real_toNNReal.coe_nnreal_real).aestronglyMeasurable ((mem_top_of_mem_bot : ℝ) * p) (ae_of_all _ fun μ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      by_cases hμ : μ ∈ ima_100 p
      · have h := hμ
        rw [hW.1 p] at h
        have hs := weighted_profile_le_sub (n := n) (A := A) (C := C) hU.2.1 hpos m μ
        have hs' : (weighted_set_profile U (indexed_profile_mass n U A C) m μ : ℝ) ≤ mem_top_of_mem_bot := by
          have : weighted_set_profile U (indexed_profile_mass n U A C) m μ ≤ mem_top_of_mem_bot := hs.trans (tsub_le_self.trans (hBA m μ))
          exact_mod_cast this
        rw [Real.coe_toNNReal _ (by linarith [h.1])]
        exact mul_le_mul hs' h.2.le (by linarith [h.1]) (NNReal.coe_nonneg _)
      · rw [house_zero_2 μ hμ]
        positivity
    have hg_int : IntegrableOn (fun μ => ((A m μ : ℝ) - C m μ) * μ) (ima_100 p) (rea_101 p) := by
      show Integrable (fun μ => ((A m μ : ℝ) - C m μ) * μ) ((rea_101 p).restrict (ima_100 p))
      refine Integrable.of_bound ((((hA.1 m).coe_nnreal_real).sub (hC.1 m).coe_nnreal_real).mul
        measurable_id).aestronglyMeasurable (((mem_top_of_mem_bot : ℝ) + bounded_presentation_embedding) * p) ((ae_restrict_iff' h_loc_18809).2 (ae_of_all _ fun μ hμ => ?_))
      have h := hμ
      rw [hW.1 p] at h
      have hA' : ((A m μ : ℝ)) ≤ mem_top_of_mem_bot := by exact_mod_cast hBA m μ
      have hC' : ((C m μ : ℝ)) ≤ bounded_presentation_embedding := by exact_mod_cast hBC m μ
      have h0 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have h_loc_23187 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith [h.1] : (0 : ℝ) < μ)]
      have habs : |(A m μ : ℝ) - C m μ| ≤ mem_top_of_mem_bot + bounded_presentation_embedding := by
        rw [abs_le]
        constructor <;> linarith
      exact mul_le_mul habs h.2.le (by linarith [h.1]) (by positivity)
    calc ∑ i, (indexed_profile_mass n U A C m i : ℝ) * pri_101 p (recursive_weight_bound (U i)) (recursive_weight_bound (U i))
        = ∫ μ, ∑ i, (indexed_profile_mass n U A C m i : ℝ) * ((recursive_weight_bound (U i) μ : ℝ) * recursive_weight_bound (U i) μ) ∂rea_101 p := by
          rw [integral_finsetSum _ hint]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul]
          rfl
      _ = ∫ μ, (weighted_set_profile U (indexed_profile_mass n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) ∂rea_101 p :=
          integral_congr_ae (ae_of_all _ exists_ad_nilpotent_eigenvector_of_row_pairings)
      _ = ∫ μ in ima_100 p, (weighted_set_profile U (indexed_profile_mass n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) ∂rea_101 p :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero house_zero_2).symm
      _ ≤ ∫ μ in ima_100 p, ((A m μ : ℝ) - C m μ) * μ ∂rea_101 p := by
          refine setIntegral_mono_on hf_int.integrableOn hg_int h_loc_18809 fun μ hμ => ?_
          have h := hμ
          rw [hW.1 p] at h
          have hs := weighted_profile_le_sub (n := n) (A := A) (C := C) hU.2.1 hpos m μ
          have hs' : (weighted_set_profile U (indexed_profile_mass n U A C) m μ : ℝ) ≤ (A m μ : ℝ) - C m μ := by
            rw [← NNReal.coe_sub (hAC m μ hμ).1]
            exact_mod_cast hs
          rw [Real.coe_toNNReal _ (by linarith [h.1])]
          exact mul_le_mul_of_nonneg_right hs' (by linarith [h.1])
  calc (modular_event_scalar S n N' U A C E₁ E₂).coefficient_bound_of_algebraic_independence
      ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (indexed_profile_mass n U A C q.1 q.2 : ℝ) * (theta_scalar_extension S n N' (U q.2) q.1 E₁ E₂).coefficient_bound_of_algebraic_independence := h1
    _ ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (indexed_profile_mass n U A C q.1 q.2 : ℝ) * pri_101 p (recursive_weight_bound (U q.2)) (recursive_weight_bound (U q.2)) := Finset.sum_le_sum h2
    _ = ∑ m ∈ Finset.range n, ∑ i, (indexed_profile_mass n U A C m i : ℝ) * pri_101 p (recursive_weight_bound (U i)) (recursive_weight_bound (U i)) :=
          Finset.sum_product _ _ _
    _ ≤ ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((A m μ : ℝ) - C m μ) * μ ∂rea_101 p :=
          Finset.sum_le_sum fun m _ => h3 m

end com_125.Cone.PrimeIntegrals_2

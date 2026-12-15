module
public import P.ExistsBoundedProjectiveScaling_M61405
public import P.CubicSplittingHeightBounds_M52367
public import P.ExistsCommonNumberField_M45846
public import P.SumFiltrationIncrementsCongr_M91076
public import P.PrimePowerShiftEstimate_M74850
public import P.NonemptyClosedConvexClosedBall_M39319
public import P.FiniteCoordinateAction_M81204
public import P.SuccessiveMeasureBounds_M36440
public import P.LieRepresentationOfAdjointGeneration_M49111
public import P.ObservableRelationPrimePowerZeroOne_M72875

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeMeasure_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} {n : ℕ}

theorem prime_weight_subring_coordinate_bound (hW : pri_102) {t lam e RootCorootAxioms : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : PrimeMeasureWeights.PositiveScaleParameters t lam e RootCorootAxioms k i₀ n om) (i : ℕ) (μ : ℝ) (hμ : μ ∈ ima_100 p) :
    Cone.min_average_profile (PrimeMeasureWeights.subring_mem_of_generators t lam e om n) (PrimeMeasureWeights.coordinate_subspace t lam e om n) i μ =
      (PrimeMeasureWeights.scaled_weight_family t lam e om n + (1 / 2 : ℝ≥0) • Cone.pri_103 (n + 1) 1) i μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  have hy := PrimeMeasureWeights.cubic_splitting_height_rescale h hμ0
  have hn : 1 ≤ n := by
    have h1 := h.measure_eq_of_bound
    have h2 : 0 < 1 / (2 * e) := by have := h.ramification_index_pos; positivity
    have h3 : (0 : ℝ) ≤ i₀ := Nat.cast_nonneg _
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  apply NNReal.eq
  rcases i with _ | m
  · obtain ⟨-, -, h3, h4⟩ := PrimeMeasureWeights.scaled_coefficients_eq h hμ0 0
    simp only [Cone.min_average_profile, Pi.add_apply, Pi.smul_apply, Cone.pri_103, smul_eq_mul, NNReal.coe_add,
      NNReal.coe_mul, h4 (Nat.zero_le _), (h3 hn).2.2.1, (Nat.succ_pos n), ↓reduceIte]
    simp [analytic_differentiability_condition_24.running_minimum]
  · obtain ⟨-, -, h3, h4⟩ := PrimeMeasureWeights.scaled_coefficients_eq h hμ0 (m + 1)
    obtain ⟨-, -, h_loc_24669, -⟩ := PrimeMeasureWeights.scaled_coefficients_eq h hμ0 m
    rcases lt_trichotomy (m + 1) n with hlt | heq | hgt
    · have hm : m < n := by omega
      simp only [Cone.min_average_profile, Pi.add_apply, Pi.smul_apply, Cone.pri_103, smul_eq_mul, NNReal.coe_add,
        NNReal.coe_mul, NNReal.coe_min, NNReal.coe_div, h4 hlt.le, (h_loc_24669 hm).2.2.2.2, (h3 hlt).2.2.1,
        (show m + 1 < n + 1 by omega), ↓reduceIte]
      simp [analytic_differentiability_condition_24.running_minimum, analytic_differentiability_condition_24.mul_volume_ball_le_lintegral_of_circle_average]
    · have hm : m < n := by omega
      have hx := analytic_differentiability_condition_24.running_minimum_self hy
      have hu : PrimeMeasureWeights.scaled_weight_family t lam e om n (m + 1) μ = 0 := by
        simp [PrimeMeasureWeights.scaled_weight_family, PrimeMeasureWeights.optional_place_transition, hμ0, heq]
      simp only [Cone.min_average_profile, Pi.add_apply, Pi.smul_apply, Cone.pri_103, smul_eq_mul, NNReal.coe_add,
        NNReal.coe_mul, NNReal.coe_min, NNReal.coe_div, h4 heq.le, (h_loc_24669 hm).2.2.2.2, hu,
        (show m + 1 < n + 1 by omega), ↓reduceIte]
      have hx' : analytic_differentiability_condition_24.running_minimum e (PrimeMeasureWeights.exists_bounded_projective_scaling t μ) (PrimeMeasureWeights.normalized_coordinate_ratio lam μ) (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) n (m + 1) = 1 / 2 := by
        rw [heq]; exact hx
      simp only [analytic_differentiability_condition_24.running_minimum, analytic_differentiability_condition_24.mul_volume_ball_le_lintegral_of_circle_average] at hx'
      convert hx' using 1 <;> norm_num
    · have ha : PrimeMeasureWeights.subring_mem_of_generators t lam e om n (m + 1) μ = 0 := by
        simp [PrimeMeasureWeights.subring_mem_of_generators, PrimeMeasureWeights.optional_place_transition, hμ0, show ¬ m + 1 ≤ n by omega]
      have hu : PrimeMeasureWeights.scaled_weight_family t lam e om n (m + 1) μ = 0 := by
        simp [PrimeMeasureWeights.scaled_weight_family, PrimeMeasureWeights.optional_place_transition, hμ0, show ¬ m + 1 < n by omega]
      simp [Cone.min_average_profile, Cone.pri_103, ha, hu, show ¬ m + 1 < n + 1 by omega]

theorem prime_weight_coordinate_subspace_comparison (hW : pri_102) {t lam e RootCorootAxioms : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : PrimeMeasureWeights.PositiveScaleParameters t lam e RootCorootAxioms k i₀ n om) (i : ℕ) (μ : ℝ) (hμ : μ ∈ ima_100 p) :
    Cone.combine_profiles_1 (PrimeMeasureWeights.subring_mem_of_generators t lam e om n) (PrimeMeasureWeights.coordinate_subspace t lam e om n) i μ =
      (PrimeMeasureWeights.rescale_weight_family t lam e om n + (1 / 2 : ℝ≥0) • Cone.pri_103 n 1) i μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  apply NNReal.eq
  rcases lt_or_ge i n with hlt | has_independent_restrictions
  · obtain ⟨-, -, h3, -⟩ := PrimeMeasureWeights.scaled_coefficients_eq h hμ0 i
    obtain ⟨-, -, -, h4⟩ := PrimeMeasureWeights.scaled_coefficients_eq h hμ0 (i + 1)
    simp only [Cone.combine_profiles_1, Pi.add_apply, Pi.smul_apply, Cone.pri_103, smul_eq_mul, NNReal.coe_add,
      NNReal.coe_mul, NNReal.coe_max, NNReal.coe_div, h4 (by omega), (h3 hlt).2.2.2.2, (h3 hlt).2.2.2.1,
      hlt, ↓reduceIte]
    simp [analytic_differentiability_condition_24.evaluate_siegel_family, analytic_differentiability_condition_24.mul_volume_ball_le_lintegral_of_circle_average]
  · have ha : PrimeMeasureWeights.subring_mem_of_generators t lam e om n (i + 1) μ = 0 := by
      simp [PrimeMeasureWeights.subring_mem_of_generators, PrimeMeasureWeights.optional_place_transition, hμ0, show ¬ i + 1 ≤ n by omega]
    have hc : PrimeMeasureWeights.coordinate_subspace t lam e om n i μ = 0 := by
      simp [PrimeMeasureWeights.coordinate_subspace, PrimeMeasureWeights.optional_place_transition, hμ0, show ¬ i < n by omega]
    have hu : PrimeMeasureWeights.rescale_weight_family t lam e om n i μ = 0 := by
      simp [PrimeMeasureWeights.rescale_weight_family, PrimeMeasureWeights.optional_place_transition, hμ0, show ¬ i < n by omega]
    simp [Cone.combine_profiles_1, Cone.pri_103, ha, hc, hu, show ¬ i < n by omega]

theorem family_bound_succ {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) : nonnegative_function_family_bound (n + 1) a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (by omega)⟩

theorem family_bound_smul_1 {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound m a) (t : ℝ≥0) : nonnegative_function_family_bound m (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hB i μ
  · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hanti i μ
  · simp [hz i hi]

theorem family_bound_component {m j : ℕ} (hj : j ≤ m) : nonnegative_function_family_bound m (Cone.pri_103 j 1) := by
  refine ⟨fun i => ?_, ⟨1, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Cone.pri_103]; split_ifs <;> exact measurable_const
  · simp only [Cone.pri_103]; split_ifs <;> simp
  · simp only [Cone.pri_103]; split_ifs with h1 h2 <;> simp; omega
  · simp [Cone.pri_103, show ¬ i < j by omega]

theorem rescaled_weight_le_scaled (hW : pri_102) {t lam e RootCorootAxioms : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : PrimeMeasureWeights.PositiveScaleParameters t lam e RootCorootAxioms k i₀ n om) (m : ℕ) (μ : ℝ) (hμ : μ ∈ ima_100 p) :
    PrimeMeasureWeights.rescale_weight_family t lam e om n m μ ≤ PrimeMeasureWeights.scaled_weight_family t lam e om n m μ ∧
      PrimeMeasureWeights.scaled_weight_family t lam e om n (m + 1) μ ≤ PrimeMeasureWeights.rescale_weight_family t lam e om n m μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  have hy := PrimeMeasureWeights.cubic_splitting_height_rescale h hμ0
  rcases lt_or_ge m n with hm | hm
  · obtain ⟨-, -, h3, -⟩ := PrimeMeasureWeights.scaled_coefficients_eq h hμ0 m
    have hpi := analytic_differentiability_condition_24.cubic_splitting_height_bounds hy m hm
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, (h3 hm).2.2.1, (h3 hm).2.2.2.1]; linarith [hpi.2.2.1]
    · rcases lt_or_ge (m + 1) n with hm' | hm'
      · obtain ⟨-, -, h_loc_24669, -⟩ := PrimeMeasureWeights.scaled_coefficients_eq h hμ0 (m + 1)
        rw [← NNReal.coe_le_coe, (h_loc_24669 hm').2.2.1, (h3 hm).2.2.2.1]; linarith [hpi.2.2.2]
      · have hu : PrimeMeasureWeights.scaled_weight_family t lam e om n (m + 1) μ = 0 := by
          simp [PrimeMeasureWeights.scaled_weight_family, PrimeMeasureWeights.optional_place_transition, hμ0, show ¬ m + 1 < n by omega]
        rw [hu]; simp
  · have hu : ∀ j, n ≤ j → PrimeMeasureWeights.scaled_weight_family t lam e om n j μ = 0 := fun j hj => by
      simp [PrimeMeasureWeights.scaled_weight_family, PrimeMeasureWeights.optional_place_transition, hμ0, show ¬ j < n by omega]
    have wed_100 : PrimeMeasureWeights.rescale_weight_family t lam e om n m μ = 0 := by
      simp [PrimeMeasureWeights.rescale_weight_family, PrimeMeasureWeights.optional_place_transition, hμ0, show ¬ m < n by omega]
    rw [hu m hm, hu (m + 1) (by omega), wed_100]; exact ⟨le_rfl, le_rfl⟩

theorem mid_eq_half_box_add [Fact p.Prime] {W : prime_measure_space_2 p} (x y : W.M.F) : Had_100.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  simp only [box, smul_smul]
  norm_num

open PrimeMeasureWeights in
theorem root_coroot_residue_relation [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) (hW : pri_102) {t lam e RootCorootAxioms : ℝ}
    {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : PositiveScaleParameters t lam e RootCorootAxioms k i₀ n om) {v : ℤ} {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)}
    (h_loc_23810 : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136)) {ρ : Type} [Fintype ρ] [DecidableEq ρ] {E₁ E₂ : characteristic_locus → ZMod (p ^ (n + 1))}
    {R R' : characteristic_locus → ρ} (hu : siegel_uniformization_1 fun o => (E₁ o, E₂ o, R o, R' o))
    (residue_affine_eq : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o)
    (cast_lift_eq : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = h_arg_7136 o) :
    Had_100.mid ((sum_filtration_increments S (n + 1) (subring_mem_of_generators t lam e om n) E₁ ⊞₂ sum_filtration_increments S (n + 1) (coordinate_subspace t lam e om n) E₂) ⊞₂ witt_lift_matrix_condition W R)
        ((sum_filtration_increments S (n + 1) (subring_mem_of_generators t lam e om n) (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) ⊞₂
          sum_filtration_increments S (n + 1) (coordinate_subspace t lam e om n) E₂) ⊞₂ witt_lift_matrix_condition W R') =
      Cone.projective_residue_weight S n (scaled_weight_family t lam e om n) (rescale_weight_family t lam e om n) h_arg_9710 h_arg_7136 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
        (1 / 2 : ℝ≥0) • witt_lift_matrix_condition W (fun o => (E₁ o, h_arg_7136 o, R o, R' o)) := by
  classical
  obtain ⟨hX, hY, hc, ha⟩ := coordinate_family_bounds h
  have hn : n ≠ 0 := by
    have h1 := h.measure_eq_of_bound
    have h2 : 0 < 1 / (2 * e) := by have := h.ramification_index_pos; positivity
    have h3 : (0 : ℝ) ≤ i₀ := Nat.cast_nonneg _
    have : (1 : ℝ) ≤ n := by linarith
    have : 1 ≤ n := by exact_mod_cast this
    omega
  have h_lt_332 : siegel_uniformization_1 (exi_114 E₁ (exi_114 E₂ (exi_114 R R'))) := hu
  obtain ⟨h_loc_9427, h_mem_588, hi1⟩ := uniform_pair_iff.1 h_lt_332
  obtain ⟨h_loc_11752, h_loc_4634, norm_inv_two_mul_i_le_one⟩ := uniform_pair_iff.1 h_mem_588
  obtain ⟨hR, hR', h_loc_21953⟩ := uniform_pair_iff.1 h_loc_4634
  have h_loc_4110 : siegel_uniformization_1 (exi_114 (exi_114 E₁ E₂) (exi_114 R R')) := by
    have := h_lt_332.comp (uniform_fibers_of_equiv (Equiv.prodAssoc _ _ _).symm)
    convert this using 1
    funext ω; rfl
  obtain ⟨h_loc_17808, -, h_arg_2469⟩ := uniform_pair_iff.1 h_loc_4110
  have hi12 : Indep E₁ E₂ := (uniform_pair_iff.1 h_loc_17808).2.2
  obtain ⟨h_arg_7050, h_arg_10464⟩ := ModularMeasure_3.shift (f := fun o => (p : ZMod (p ^ (n + 1))) * E₂ o) h_loc_9427 hi12
    (fun ω ω' hω => by simp only [hω])
  have hF : siegel_uniformization_1 fun ω (α : Fin 2) => (![E₁, E₂] α) ω := by
    have := h_loc_17808.comp (uniform_fibers_of_equiv (finTwoArrowEquiv (ZMod (p ^ (n + 1)))).symm)
    convert this using 1
    funext ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, h_arg_13434, hmem, hN, -⟩ := S.exists_additive_pairing_cone_2 (E := ![E₁, E₂]) hF
  have h_loc_22432 : observable_relation (fun ω (α : Fin 2) => (![E₁, E₂] α) ω) (exi_114 E₁ E₂) := by
    intro ω ω' hω
    simp only [exi_114, Prod.mk.injEq] at hω
    funext α
    fin_cases α <;> simp [hω.1, hω.2]
  have h_loc_4797 : ∀ x ∈ ℒ, mem_polar_cone_1 x ∧ bou_100 (exi_114 E₁ E₂) x := fun x hx => ⟨(hN x hx).1, (hN x hx).2.mono h_loc_22432⟩
  have m1 : ∀ s, nonnegative_function_family_bound (n + 1) s → sum_filtration_increments S (n + 1) s E₁ ∈ ℒ := fun s hs => hmem 0 _ (Cone.cone_of_nonnegative_family S hs)
  have dot_product_singleton_words : ∀ s, nonnegative_function_family_bound (n + 1) s → sum_filtration_increments S (n + 1) s E₂ ∈ ℒ := fun s hs => hmem 1 _ (Cone.cone_of_nonnegative_family S hs)
  have hf1 : observable_relation E₁ (exi_114 E₁ E₂) := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1
  have hf2 : observable_relation E₂ (exi_114 E₁ E₂) := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2
  have hfp : observable_relation (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) (exi_114 E₁ E₂) :=
    fun ω ω' hω => by
      simp only [exi_114, Prod.mk.injEq] at hω
      simp only [hω.1, hω.2]
  have hfR : observable_relation R (exi_114 R R') := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1
  have h_loc_17403 : observable_relation R' (exi_114 R R') := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2
  have hc1 := family_bound_succ hc
  have hX1 := family_bound_succ hX
  have h_le_6454 := family_bound_succ hY
  have hB1 : nonnegative_function_family_bound (n + 1) (Cone.pri_103 (n + 1) 1) :=
    family_bound_component le_rfl
  have submodule_independence : nonnegative_function_family_bound (n + 1) (Cone.pri_103 n 1) :=
    family_bound_component n.le_succ
  set a := subring_mem_of_generators t lam e om n with h_arg_1638
  set c := coordinate_subspace t lam e om n with h_arg_3144
  set h_loc_4397 : characteristic_locus → ZMod (p ^ (n + 1)) := fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o with h_arg_1872
  set A := sum_filtration_increments S (n + 1) a E₁ with h_arg_13123
  set C := sum_filtration_increments S (n + 1) c E₂ with h_arg_4861
  set A' := sum_filtration_increments S (n + 1) a h_loc_4397 with h_arg_7001
  have eventually_eq_chart_transition := (S.cone_additive_and_bounded h_loc_9427).2 _ (Cone.cone_of_nonnegative_family S (E := E₁) ha)
  have scaled_degree_difference_correction := (S.cone_additive_and_bounded h_loc_11752).2 _ (Cone.cone_of_nonnegative_family S (E := E₂) hc1)
  have h_loc_7146 := (S.cone_additive_and_bounded h_arg_7050).2 _ (Cone.cone_of_nonnegative_family S (E := h_loc_4397) ha)
  have h_loc_7381 := Cone.filtration_increments_linear_combination S ha hc h_loc_17808 1 1
  have h_loc_20222 : (fun ω => ((1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E₁ ω +
      (p : ZMod (p ^ (n + 1))) * ((1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E₂ ω) = h_loc_4397 := by
    funext ω; simp [h_arg_1872]
  rw [h_loc_20222] at h_loc_7381
  set X := A ⊞₂ C with h_arg_8804
  set X' := A' ⊞₂ C with h_arg_12943
  have h_loc_6093 : sum_filtration_increments S (n + 1) (Cone.min_average_profile a c) E₁ =
      sum_filtration_increments S (n + 1) (scaled_weight_family t lam e om n) E₁ ⊞₂ (1 / 2 : ℝ≥0) • sum_filtration_increments S (n + 1) (Cone.pri_103 (n + 1) 1) E₁ := by
    rw [Cone.sum_filtration_increments_congr_1 S (fun i μ hμ => prime_weight_subring_coordinate_bound hW h i μ hμ), Cone.add_head_shift S hX1 (family_bound_smul_1 hB1 _) h_loc_9427,
      Cone.sum_filtration_increments_smul S hB1 _ h_loc_9427]
  have h_loc_13446 : sum_filtration_increments S (n + 1) (Cone.combine_profiles_1 a c) E₂ =
      sum_filtration_increments S (n + 1) (rescale_weight_family t lam e om n) E₂ ⊞₂ (1 / 2 : ℝ≥0) • sum_filtration_increments S (n + 1) (Cone.pri_103 n 1) E₂ := by
    rw [Cone.sum_filtration_increments_congr_1 S (fun i μ hμ => prime_weight_coordinate_subspace_comparison hW h i μ hμ), Cone.add_head_shift S h_le_6454 (family_bound_smul_1 submodule_independence _) h_loc_11752,
      Cone.sum_filtration_increments_smul S submodule_independence _ h_loc_11752]
  set homogeneous_component_function := sum_filtration_increments S (n + 1) (scaled_weight_family t lam e om n) E₁ with h_arg_12124
  set local_section_family := sum_filtration_increments S (n + 1) (rescale_weight_family t lam e om n) E₂ with h_arg_10814
  set B₁ := sum_filtration_increments S (n + 1) (Cone.pri_103 (n + 1) 1) E₁ with h_arg_7723
  set B₂ := sum_filtration_increments S (n + 1) (Cone.pri_103 n 1) E₂ with h_arg_12393
  have h_loc_4568 := m1 _ hX1
  have h_loc_1943 := dot_product_singleton_words _ h_le_6454
  have h_loc_19578 := h_arg_13434.smul (1 / 2) _ (m1 _ hB1)
  have h_loc_5838 := h_arg_13434.smul (1 / 2) _ (dot_product_singleton_words _ submodule_independence)
  have h_loc_16317 : (homogeneous_component_function ⊞₂ (1 / 2 : ℝ≥0) • B₁) ⊞₂ (local_section_family ⊞₂ (1 / 2 : ℝ≥0) • B₂) ∈ ℒ :=
    h_arg_13434.box _ (h_arg_13434.box _ h_loc_4568 _ h_loc_19578) _ (h_arg_13434.box _ h_loc_1943 _ h_loc_5838)
  have invariant_mem_algebra_map_range : bou_100 (exi_114 R R') (witt_lift_matrix_condition W R) := (bounded_parameter_set_of_loc hR.1).mono hfR
  have h_loc_2046 : bou_100 (exi_114 R R') (witt_lift_matrix_condition W R') := (bounded_parameter_set_of_loc hR'.1).mono h_loc_17403
  have h_loc_305 := fun {Γ : Type} (Z : characteristic_locus → Γ) => (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z).1
  have measure_element : mem_polar_cone_1 X := (indep_sum_polar_properties hi12 eventually_eq_chart_transition.1 eventually_eq_chart_transition.2 scaled_degree_difference_correction.2).2 scaled_degree_difference_correction.1
  have h_loc_8299 : mem_polar_cone_1 X' := (indep_sum_polar_properties h_arg_10464 h_loc_7146.1 h_loc_7146.2 scaled_degree_difference_correction.2).2 scaled_degree_difference_correction.1
  have variable_mem_family : bou_100 (exi_114 E₁ E₂) X := (h_loc_305 _).box _ (eventually_eq_chart_transition.2.mono hf1) _ (scaled_degree_difference_correction.2.mono hf2)
  have h_loc_23169 : bou_100 (exi_114 E₁ E₂) X' := (h_loc_305 _).box _ (h_loc_7146.2.mono hfp) _ (scaled_degree_difference_correction.2.mono hf2)
  have h_loc_19971 : mem_polar_cone_1 (X ⊞₂ X') := by
    have e2 : X ⊞₂ X' = (2 : ℝ≥0) • Had_100.mid X X' := rfl
    rw [e2, h_loc_7381, h_loc_6093, h_loc_13446]
    exact (hN _ h_loc_16317).1.smul 2
  have grading_compatibility_of_conjugation := (polar_cone_of_indep h_arg_2469 measure_element h_loc_8299 h_loc_19971 variable_mem_family h_loc_23169 invariant_mem_algebra_map_range h_loc_2046).2.2
  have hL : Had_100.mid ((sum_filtration_increments S (n + 1) (subring_mem_of_generators t lam e om n) E₁ ⊞₂ sum_filtration_increments S (n + 1) (coordinate_subspace t lam e om n) E₂) ⊞₂ witt_lift_matrix_condition W R)
      ((sum_filtration_increments S (n + 1) (subring_mem_of_generators t lam e om n) (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) ⊞₂
        sum_filtration_increments S (n + 1) (coordinate_subspace t lam e om n) E₂) ⊞₂ witt_lift_matrix_condition W R') =
      ((homogeneous_component_function ⊞₂ (1 / 2 : ℝ≥0) • B₁) ⊞₂ (local_section_family ⊞₂ (1 / 2 : ℝ≥0) • B₂)) ⊞₂
        ((1 / 2 : ℝ≥0) • witt_lift_matrix_condition W R ⊞₂ (1 / 2 : ℝ≥0) • witt_lift_matrix_condition W R') := by
    show Had_100.mid (X ⊞₂ witt_lift_matrix_condition W R) (X' ⊞₂ witt_lift_matrix_condition W R') = _
    rw [mid_eq_half_box_add, grading_compatibility_of_conjugation, smul_metric_cone_box, ← mid_eq_half_box_add, h_loc_7381, h_loc_6093, h_loc_13446, smul_metric_cone_box]
  have h_loc_24748 : dist_le_of_rare_residue_error p n ∘ E₁ = fun o => h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o := funext residue_affine_eq
  have h_loc_21790 : dist_le_of_rare_residue_error p n ∘ E₂ = h_arg_7136 := funext cast_lift_eq
  have h_loc_16646 : dist_le_of_rare_residue_error p (n + 1) ∘ E₁ = E₁ := by funext o; simp [dist_le_of_rare_residue_error]
  have h_loc_3210 : sum_filtration_increments S n (scaled_weight_family t lam e om n) (fun o => h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) = homogeneous_component_function := by
    rw [← h_loc_24748, h_arg_12124, (Cone.filtration_sum_descends S hX n.le_succ h_loc_9427).2]
  have h_loc_14302 : sum_filtration_increments S n (rescale_weight_family t lam e om n) h_arg_7136 = local_section_family := by
    rw [← h_loc_21790, h_arg_10814, (Cone.filtration_sum_descends S hY n.le_succ h_loc_11752).2]
  have h_mem_1956 : witt_lift_matrix_condition W E₁ = B₁ := by rw [h_arg_7723, Cone.rare_error_matrix_condition S hW le_rfl h_loc_9427, h_loc_16646]
  have h_loc_22078 : witt_lift_matrix_condition W h_arg_7136 = B₂ := by rw [h_arg_12393, Cone.rare_error_matrix_condition S hW n.le_succ h_loc_11752, h_loc_21790]
  have hframe : Cone.projective_direction_relation h_arg_9710 h_arg_7136 ((v : ZMod p) : OnePoint (ZMod p))
      (fun o => h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) h_arg_7136 := by
    refine ⟨!![1, (v : ZMod (p ^ n)); 0, 1], by simp, ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two]
    · funext ω; simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two]
    · have hd : p ∣ p ^ n := dvd_pow_self p hn
      simp only [admissible_ray_of_local_bounds, pow_zero, Nat.div_one]
      simp only [projective_linear_combination, Units.val_one, one_mul]
      rw [← ZMod.cast_eq_val, ← ZMod.cast_eq_val, ZMod.cast_add hd, ZMod.cast_add hd, ZMod.cast_mul hd,
        ZMod.cast_mul hd, ZMod.cast_intCast hd, ZMod.cast_natCast hd, ZMod.natCast_zmod_val]
  have h_loc_17868 : Cone.projective_residue_weight S n (scaled_weight_family t lam e om n) (rescale_weight_family t lam e om n) h_arg_9710 h_arg_7136 ((v : ZMod p) : OnePoint (ZMod p)) =
      homogeneous_component_function ⊞₂ local_section_family := by
    rw [Cone.uniformized_line_comparison S hX hY (fun m μ hμ => rescaled_weight_le_scaled hW h m μ hμ) h_loc_23810 hframe, h_loc_3210, h_loc_14302]
  have h_loc_1819 : observable_relation (exi_114 h_arg_7136 (exi_114 R R')) (exi_114 E₂ (exi_114 R R')) := fun ω ω' hω => by
    simp only [exi_114, Prod.mk.injEq] at hω ⊢
    refine ⟨?_, hω.2⟩
    rw [← cast_lift_eq, ← cast_lift_eq, hω.1]
  have h_loc_1265 : Indep E₁ (exi_114 h_arg_7136 (exi_114 R R')) := hi1.mono (fun ω ω' h => h) h_loc_1819
  have h_le_2527 : Indep h_arg_7136 (exi_114 R R') :=
    norm_inv_two_mul_i_le_one.mono (fun ω ω' hω => by rw [← cast_lift_eq, ← cast_lift_eq, hω]) (fun ω ω' h => h)
  have submodule_norm_bounds : witt_lift_matrix_condition W (fun o => (E₁ o, h_arg_7136 o, R o, R' o)) = B₁ ⊞₂ (B₂ ⊞₂ (witt_lift_matrix_condition W R ⊞₂ witt_lift_matrix_condition W R')) := by
    rw [show (fun o => (E₁ o, h_arg_7136 o, R o, R' o)) = exi_114 E₁ (exi_114 h_arg_7136 (exi_114 R R')) from rfl,
      (independent_sum_and_orthogonality h_loc_1265).1, (independent_sum_and_orthogonality h_le_2527).1, (independent_sum_and_orthogonality h_loc_21953).1, h_mem_1956, h_loc_22078]
  have h_loc_7758 : bou_100 E₁ ((1 / 2 : ℝ≥0) • B₁) :=
    (h_loc_305 _).smul _ _ ((S.cone_additive_and_bounded h_loc_9427).2 _ (Cone.cone_of_nonnegative_family S (E := E₁) hB1)).2
  have h_loc_6469 : bou_100 (exi_114 E₂ (exi_114 R R')) ((1 / 2 : ℝ≥0) • B₂) :=
    ((h_loc_305 _).smul _ _ ((S.cone_additive_and_bounded h_loc_11752).2 _ (Cone.cone_of_nonnegative_family S (E := E₂) submodule_independence)).2 : bou_100 E₂ _).mono
      (fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1)
  set G := (1 / 2 : ℝ≥0) • witt_lift_matrix_condition W R ⊞₂ (1 / 2 : ℝ≥0) • witt_lift_matrix_condition W R' with h_arg_8043
  have h_loc_9016 : bou_100 (exi_114 R R') G := (h_loc_305 _).box _ ((h_loc_305 _).smul _ _ invariant_mem_algebra_map_range) _ ((h_loc_305 _).smul _ _ h_loc_2046)
  have h_loc_6167 : bou_100 (exi_114 E₂ (exi_114 R R')) G := h_loc_9016.mono (fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2)
  have h_loc_21996 := (indep_dist_and_assoc hi1 (hN _ h_loc_19578).1 h_loc_7758 h_loc_6469 h_loc_6167).2
  have h_loc_14702 : (1 / 2 : ℝ≥0) • witt_lift_matrix_condition W (fun o => (E₁ o, h_arg_7136 o, R o, R' o)) =
      ((1 / 2 : ℝ≥0) • B₁ ⊞₂ (1 / 2 : ℝ≥0) • B₂) ⊞₂ G := by
    rw [submodule_norm_bounds, smul_metric_cone_box, smul_metric_cone_box, smul_metric_cone_box, h_loc_21996]
  have hcomm := h_arg_13434.partial_add_interchange h_loc_4568 h_loc_19578 h_loc_1943 h_loc_5838
  have mU : homogeneous_component_function ⊞₂ local_section_family ∈ ℒ := h_arg_13434.box _ h_loc_4568 _ h_loc_1943
  have mem_range_iff_mul_vec_eq : (1 / 2 : ℝ≥0) • B₁ ⊞₂ (1 / 2 : ℝ≥0) • B₂ ∈ ℒ := h_arg_13434.box _ h_loc_19578 _ h_loc_5838
  have hfin := (polar_cone_of_indep h_arg_2469 (h_loc_4797 _ mU).1 (h_loc_4797 _ mem_range_iff_mul_vec_eq).1 (h_loc_4797 _ (h_arg_13434.box _ mU _ mem_range_iff_mul_vec_eq)).1 (h_loc_4797 _ mU).2
    (h_loc_4797 _ mem_range_iff_mul_vec_eq).2 (h_loc_305 _).zero h_loc_9016).2.2
  rw [box_zero_eq_top, zero_box_add_1] at hfin
  rw [hL, hcomm, h_loc_17868, h_loc_14702, hfin]


end com_125.PrimeMeasure_2

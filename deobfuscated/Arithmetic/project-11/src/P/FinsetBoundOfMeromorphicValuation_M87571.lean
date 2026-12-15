import P.ReplaceProjectionEqSelf_M94023
import P.DependsOnReindexedSet_M96652
import P.ValuationProjectionAdd_M91024
import P.WeightedSumOnCountFibre_M95182
import P.DistNormalizeLeOfZero_M88122
import P.FiltrationSumProjection_M65838
import P.IndependentSumMatrixEstimate_M99878
import P.ValCongrOfEqOnSupport_M58202
import P.ValuationNormConditionHolds_M81101

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.PrimeConfigurations
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

private theorem exists_common_finset {ι : Type} (W : Finset ι) (q : ι → Finset prime_measure_index → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset prime_measure_index, ∀ i ∈ W, q i N := by
  classical
  choose! J blo_104 using h
  exact ⟨W.sup J, fun i hi => mono i _ _ (Finset.le_sup hi) (blo_104 i hi)⟩

private theorem chord_le_sqrt_two_mul_add {X r D δ : ℝ} (hX : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) :
    X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  refine (pow_le_pow_iff_left₀ hX (by positivity) two_ne_zero).1 ?_
  rcases le_total δ (Real.sqrt 2 * r) with hc | hc
  · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 hc) hD 2, mul_nonneg (mul_nonneg hs0 hr) hδ]
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr, sq_nonneg D]

private theorem dist_smul_sq_identity {A : DenseRationalPlaceSystem} (g : configuration_permutation_subgroup) (y : A.M.F) :
    isi_100 (y ⊞₂ g • y).exists_maximal_ideal_of_valuation ^ 2 = 4 * isi_100 y.exists_maximal_ideal_of_valuation ^ 2 - dist y (g • y) ^ 2 := by
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.mass
  have h_loc_6445 : isi_100 (g • y).exists_maximal_ideal_of_valuation = isi_100 y.exists_maximal_ideal_of_valuation := coprime_power_twist_height_bound.norm_action_invariant g y
  have h_loc_21451 : (g • y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average := NormalizedMeasureAction.projection_coloring_invariant A.toNormalizedMeasureAction g y
  have height_bound_scaled_monomial := MetricCone.norm_add_sq_1 y.exists_maximal_ideal_of_valuation (g • y).exists_maximal_ideal_of_valuation
  have hdist := MetricCone.dist_sq_eq_symm_integral y.exists_maximal_ideal_of_valuation (g • y).exists_maximal_ideal_of_valuation
  have h_mem_2130 : dist y (g • y) ^ 2 = dist y.exists_maximal_ideal_of_valuation (g • y).exists_maximal_ideal_of_valuation ^ 2 := by
    rw [Mri_100.dist_sq_eq_base_add_coord_sq h_loc_18941 y (g • y), h_loc_21451]
    ring
  rw [← ExplicitBounds_1.Foundations.valuation_projection_add_1]
  rw [h_loc_6445] at height_bound_scaled_monomial hdist
  linarith

theorem finset_bound_of_meromorphic_valuation (hR : meromorphic_valuation_condition_2.modular_matrix_and_residue_cover_conditions) : modular_comparison_condition := by
  classical
  obtain ⟨-, -, -, hT, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, h_loc_25090, -⟩ := hR
  intro A d n S I y e m h_le_2504 ⟨B₁, hB₁, h_loc_19040⟩ he h_loc_2028
  have h_lt_1077 : ∀ g : configuration_permutation_subgroup, S.ArithmeticComplexityBounds (g • y) := fun g => by
    obtain ⟨filtered_interpolant, hInt, hD⟩ := h_le_2504
    obtain ⟨h₁, h₂, h₃⟩ := h_loc_25090 d y S.unimodular_lift_bound_2 g filtered_interpolant hInt
    exact ⟨h₁, h₂, h₃.le.trans hD⟩
  have trace_bound_of_entry_bounds : 0 ≤ S.residue_constant_2 := Real.sqrt_nonneg _
  have h_loc_10644 (P : Nat.Primes) (k : configuration_permutation_subgroup) : A.map_105 P (k • y) = k • A.map_105 P y := A.residue_map_permute P k y
  have hcard (B B' : Finset Nat.Primes) (h : (B.card : ℝ) ≤ m) (h' : (B'.card : ℝ) ≤ S.residue_scale) :
      ((B ∪ B').card : ℝ) ≤ m + S.residue_scale := by
    have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := by exact_mod_cast Finset.card_union_le B B'
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_common_finset S.finite_place_sum_bound (fun P J => P ∉ B₁ → ∃ (Γ : Type) (E : characteristic_locus → Γ)
      (w : (A.res P).M.F), DependsOn E ((I ∪ J : Finset prime_measure_index) : Set prime_measure_index) ∧
        Indep E (PrimeLocalAnalysis.fin_110 I) ∧ (∀ h : configuration_permutation_subgroup, prime_power_lift_condition_reindex h E = E → h • w = w) ∧ dist (A.map_105 P y) w ≤ e)
    (fun P J J' blo_104 hq hP => by
      obtain ⟨Γ, E, w, hE, hw⟩ := hq hP
      exact ⟨Γ, E, w, hE.mono (Finset.coe_subset.2 (Finset.union_subset_union_right blo_104)), hw⟩)
    (fun P hP => by
      by_cases h_loc_24806 : P ∈ B₁
      · exact ⟨∅, fun h => (h h_loc_24806).elim⟩
      obtain ⟨Γ, E, w, h_loc_10636, hfix, hdist⟩ := h_loc_19040 P hP h_loc_24806
      obtain ⟨J, blo_104⟩ := h_loc_10636.1
      exact ⟨J, fun _ => ⟨Γ, E, w, blo_104.mono (Finset.coe_subset.2 Finset.subset_union_right), h_loc_10636,
        hfix, hdist⟩⟩)
  set K := N₀ \ I
  have hIK : I ∪ K = I ∪ N₀ := Finset.union_sdiff_self_eq_union
  obtain ⟨g, K', hK', h_loc_4299⟩ := PrimeLocalAnalysis.exists_disjoint_translate K I
  have hKK' : Disjoint K' K := (Finset.disjoint_union_right.1 hK').1
  have h_loc_2580 : Disjoint I (K ∪ K') := Finset.disjoint_union_right.2
    ⟨Finset.disjoint_sdiff, (Finset.disjoint_union_right.1 hK').2.symm⟩
  have h_le_8745 {Γ : Type} {E : characteristic_locus → Γ} (hE : DependsOn E ((I ∪ N₀ : Finset prime_measure_index) : Set prime_measure_index))
      (h_loc_10636 : Indep E (PrimeLocalAnalysis.fin_110 I)) :=
    finite_index_set_bound E I K K' g h_loc_2580 hKK' (by rwa [hIK]) h_loc_4299 h_loc_10636
  obtain ⟨g', N', hNN', h_le_8549, homogeneous_component_mem_move⟩ := finite_type_finset_bound y h_le_2504.1 (I ∪ N₀)
  obtain ⟨B₃, h_loc_708, h₃⟩ := hT S y (g' • y) h_le_2504 (h_lt_1077 g')
  obtain ⟨P, h_loc_19122, h_loc_24806⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₃) (t := S.finite_place_sum_bound) <|
      by
    have : ((B₁ ∪ B₃).card : ℝ) < S.finite_place_sum_bound.card := by
      linarith [hcard B₁ B₃ hB₁ h_loc_708, (Nat.cast_nonneg _ : (0 : ℝ) ≤ B₃.card).trans h_loc_708]
    exact_mod_cast this
  rw [Finset.mem_union, not_or] at h_loc_24806
  obtain ⟨Γ, E, w, h_loc_13491, h_loc_10636, hfix, hdist⟩ := hN₀ P h_loc_19122 h_loc_24806.1
  obtain ⟨-, -, h_arg_10391, -⟩ := h₃ P h_loc_19122 h_loc_24806.2
  rw [h_loc_10644 P g'] at h_arg_10391
  have heq := finite_metric_estimate E w g g' hfix (h_le_8745 h_loc_13491 h_loc_10636).1
    (PrimeLocalAnalysis.indep_of_disjoint_supports (homogeneous_component_mem_move E h_loc_13491) h_loc_13491 hNN'.symm)
  have hlip : dist (A.map_105 P y) (g • A.map_105 P y) ≤ dist y (g • y) := by
    simpa [h_loc_10644] using (A.dist_map_to_residue_field_le P).dist_le_mul y (g • y)
  have a₁ := dist_triangle4 w (A.map_105 P y) (g • A.map_105 P y) (g • w)
  have a₂ := dist_triangle4 (A.map_105 P y) w (g' • w) (g' • A.map_105 P y)
  have b₁ := dist_smul g (A.map_105 P y) w
  have b₂ := dist_smul g' w (A.map_105 P y)
  have b₃ := dist_comm w (A.map_105 P y)
  have h_loc_24339 : Real.sqrt 2 * isi_100 y.exists_maximal_ideal_of_valuation ≤ dist y (g' • y) := by
    have h₀ : 0 ≤ Real.sqrt 2 * isi_100 y.exists_maximal_ideal_of_valuation := mul_nonneg (Real.sqrt_nonneg _) (MetricCone.matrix_norm_nonneg _)
    refine (pow_le_pow_iff_left₀ h₀ dist_nonneg two_ne_zero).1 ?_
    rw [h_le_8549, mul_pow, Real.sq_sqrt (by norm_num)]
  have hnorm : isi_100 (y ⊞₂ g • y).exists_maximal_ideal_of_valuation ≤ Real.sqrt 2 * isi_100 y.exists_maximal_ideal_of_valuation + (4 * e + S.residue_constant_2) :=
    chord_le_sqrt_two_mul_add (MetricCone.matrix_norm_nonneg _) (MetricCone.matrix_norm_nonneg _) (by linarith)
      (dist_smul_sq_identity g y) (by linarith)
  obtain ⟨B₂, hB₂, h₂⟩ := hT S y (g • y) h_le_2504 (h_lt_1077 g)
  refine ⟨g, ⟨K ∪ K', h_loc_2580, (PrimeLocalAnalysis.residue_index_sets_compatible.renaming h_loc_4299).1⟩, hnorm, B₁ ∪ B₂, hcard B₁ B₂ hB₁ hB₂,
    fun Q hQ h_loc_7348 => ?_⟩
  rw [Finset.mem_union, not_or] at h_loc_7348
  obtain ⟨Γ, E, w, h_loc_13491, h_loc_10636, hfix, hdist⟩ := hN₀ Q hQ h_loc_7348.1
  obtain ⟨-, height_bound_scaled_monomial, -, -⟩ := h₂ Q hQ h_loc_7348.2
  rw [h_loc_10644 Q g] at height_bound_scaled_monomial
  refine ⟨Γ × Γ, PrimeLocalAnalysis.exi_114 (prime_power_lift_condition_reindex g E) E, w ⊞₂ g • w, (h_le_8745 h_loc_13491 h_loc_10636).2, fun h hh => ?_, ?_⟩
  · have h_loc_2252 : prime_power_lift_condition_reindex h (prime_power_lift_condition_reindex g E) = prime_power_lift_condition_reindex g E := congrArg (fun F ω => (F ω).1) hh
    have hw : h • w = w := hfix h (congrArg (fun F ω => (F ω).2) hh)
    have h_loc_18451 : h • g • w = g • w := by
      have hc := hfix (g⁻¹ * h * g) <| by
        change prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex h (prime_power_lift_condition_reindex g E)) = E
        rw [h_loc_2252]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω)
      rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hc
    exact (NormalizedMeasureAction.action_map_add (A.res Q) h w (g • w)).trans (congrArg₂ (· ⊞₂ ·) hw h_loc_18451)
  · have := MetricCone.dist_translate_scaled_sum (A.map_105 Q y) (g • A.map_105 Q y) w (g • w)
    have := dist_smul g (A.map_105 Q y) w
    linarith [dist_triangle (A.map_105 Q (y ⊞₂ g • y)) (A.map_105 Q y ⊞₂ g • A.map_105 Q y) (w ⊞₂ g • w)]

end ExplicitBounds_1.PrimeConfigurations

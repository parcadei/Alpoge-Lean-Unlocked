module
public import P.FiltrationSumTranslate_M92599
public import P.TraceObservableEquivalence_M90421
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.FinsetSumCharacterCongr_M50030
public import P.FinitePolynomialSystemEstimate_M25480
public import P.BoundedParameterSetOfLoc_M68071

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : characteristic_locus → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : characteristic_locus → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem bounded_parameter_set_add {Γ : Type} {Z : characteristic_locus → Γ} {x y : W.M.F} (hx : bou_100 Z x) (hy : bou_100 Z y) : bou_100 Z (x ⊞₂ y) := by
  intro g hg
  rw [smul_box_add, hx g hg, hy g hg]

theorem bilinear_form_list_fold {Γ : Type} [Fintype Γ] {Z : characteristic_locus → Γ} (int_109 : siegel_uniformization_1 Z) {ι : Type} (u : ι → W.M.F) (l : List ι)
    (hl : ∀ i ∈ l, bou_100 Z (u i)) :
    bou_100 Z ((l.map u).foldr (· ⊞₂ ·) 0) ∧
      matrix_family_bilinear_form (witt_lift_matrix_condition W Z) ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => matrix_family_bilinear_form (witt_lift_matrix_condition W Z) (u i)).sum := by
  induction l with
  | nil => exact ⟨fun g _ => pri_109 g, by simp⟩
  | cons i l ih =>
    have hi := hl i (List.mem_cons_self ..)
    obtain ⟨h₁, h₂⟩ := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    refine ⟨bounded_parameter_set_add hi h₁, ?_⟩
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [bilinear_form_add int_109 hi h₁, h₂]

theorem homogeneous_form_bound (hA : ∀ α, nonnegative_function_family_bound n (A α)) (hF : siegel_uniformization_1 F) (B : FilteredNilpotentGenerators) :
    -(∑ α, paired_integrals_eq_diagonal p n (A α)) ≤ matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n A F) (B.exi_106 W) := by
  classical
  have h_ne_zero_725 : ∀ α, siegel_uniformization_1 fun ω => F ω α := fun α => ((joint_iff_marginals_and_independence (E := fun α ω => F ω α)).1 hF).1 α
  obtain ⟨K, hK⟩ := hF.1.prime_power_lift_condition_reindex B.g⁻¹
  have hd : Disjoint B.I (K \ B.I) := Finset.disjoint_sdiff
  have hsplit := PrimeIndexedMeasures.adjoint_spectral_condition_of_disjoint B.g hd
  have hneg : B.exi_106 W = (⟨B.g, K \ B.I⟩ : FilteredNilpotentGenerators).top W ⊞₂ (⟨B.g, B.I ∪ (K \ B.I)⟩ : FilteredNilpotentGenerators).exi_106 W :=
    (hsplit.level_seven_fiber_relations (W := W)).2.2
  have step₁ : matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n A F) ((⟨B.g, K \ B.I⟩ : FilteredNilpotentGenerators).top W) +
      matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : FilteredNilpotentGenerators).exi_106 W) ≤ matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n A F) (B.exi_106 W) := by
    rw [hneg]
    exact pairing_box_add_of_opposite _ _ _
  have hloc : Loc (prime_power_lift_condition_reindex B.g (fin_110 (K \ B.I))) := (loc_finite_coordinate_projection _).prime_power_lift_condition_reindex B.g
  have h_loc_6181 : admissible_parameter ((⟨B.g, K \ B.I⟩ : FilteredNilpotentGenerators).top W) := by
    rw [FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement, smul_local_observable B.g (loc_finite_coordinate_projection _)]
    exact (bounded_parameter_set_of_loc hloc).parameter_condition_of_local hloc
  have step₂ : 0 ≤ matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n A F) ((⟨B.g, K \ B.I⟩ : FilteredNilpotentGenerators).top W) := by
    rw [matrix_family_pairing_comm]
    refine le_trans ?_ (sum_bilinear_form_le _ Finset.univ _)
    refine Finset.sum_nonneg fun α _ => ?_
    rw [matrix_family_pairing_comm]
    exact pairing_increments_nonneg S (hA α) (h_ne_zero_725 α) h_loc_6181
  have hIs : (⟨B.g, B.I ∪ (K \ B.I)⟩ : FilteredNilpotentGenerators).Is (prime_power_lift_condition_reindex B.g (fin_110 (B.I ∪ (K \ B.I)))) := by
    have h₀ : (FilteredNilpotentGenerators.extract_weighted_indices (B.I ∪ (K \ B.I))).Is (fin_110 (B.I ∪ (K \ B.I))) :=
      FiniteMeasureModels.is_iff_ker_eq.2 (ker_finite_coordinate_projection _)
    simpa [FilteredNilpotentGenerators.move, FilteredNilpotentGenerators.extract_weighted_indices] using FiniteMeasureModels.moved_realization h₀ B.g
  have hKL : K ⊆ B.I ∪ (K \ B.I) := fun k hk => by
    by_cases h : k ∈ B.I
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hk, h⟩)
  have key : ∀ ν ν' : characteristic_locus, fin_110 (B.I ∪ (K \ B.I)) ν = fin_110 (B.I ∪ (K \ B.I)) ν' →
      prime_power_lift_condition_reindex B.g⁻¹ F ν = prime_power_lift_condition_reindex B.g⁻¹ F ν' := by
    intro ν ν' hν
    have h_loc_8899 : fin_110 K ν = fin_110 K ν' := funext fun k => congrFun hν ⟨k.1, hKL k.2⟩
    rw [← apply_extension_projection hK ν, ← apply_extension_projection hK ν', h_loc_8899]
  have h_loc_22432 : observable_relation F (prime_power_lift_condition_reindex B.g (fin_110 (B.I ∪ (K \ B.I)))) := by
    intro ω ω' hω
    calc F ω = prime_power_lift_condition_reindex B.g (prime_power_lift_condition_reindex B.g⁻¹ F) ω := by rw [reindex_inv_cancel]
      _ = prime_power_lift_condition_reindex B.g⁻¹ F (B.g.1.symm ω) := rfl
      _ = prime_power_lift_condition_reindex B.g⁻¹ F (B.g.1.symm ω') := key _    _ hω
      _ = prime_power_lift_condition_reindex B.g (prime_power_lift_condition_reindex B.g⁻¹ F) ω' := rfl
      _ = F ω' := by rw [reindex_inv_cancel]
  have h_mem_1067 : (⟨B.g, B.I ∪ (K \ B.I)⟩ : FilteredNilpotentGenerators).power_series_evaluation_condition (homogeneous_mem_span_of_degree_gt S n A F) :=
    ((bounded_parameter_of_uniform S hA hF).mono h_loc_22432).on hIs.ge
  have h_le_3935 : matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : FilteredNilpotentGenerators).top W) +
      matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : FilteredNilpotentGenerators).exi_106 W) = 0 :=
    ((FilteredNilpotentGenerators.adj_100 (W := W) _).filtration_split_iff _).1 (FilteredNilpotentGenerators.weighted_condition_of_power_series h_mem_1067)
  have h_le_452 : siegel_uniformization_1 (prime_power_lift_condition_reindex B.g (fin_110 (B.I ∪ (K \ B.I)))) := (finite_projection_uniformization _).prime_power_lift_condition_reindex B.g
  have h_loc_18213 : ∀ α, observable_relation (fun ω => F ω α) (prime_power_lift_condition_reindex B.g (fin_110 (B.I ∪ (K \ B.I)))) :=
    fun α ω ω' h => congrFun (h_loc_22432 ω ω' h) α
  have h_loc_18941 : ∀ α, matrix_family_bilinear_form (witt_lift_matrix_condition W (prime_power_lift_condition_reindex B.g (fin_110 (B.I ∪ (K \ B.I))))) (sum_filtration_increments S n (A α) fun ω => F ω α) =
      paired_integrals_eq_diagonal p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := trace_observable_equivalence h_le_452 (h_ne_zero_725 α) (h_loc_18213 α)
    rw [valuation_matrix_eq_of_same_fibers h₂ h₁]
    exact filtration_pairing_eq_diagonal S (hA α) (h_ne_zero_725 α) hind
  have h_loc_19832 : matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : FilteredNilpotentGenerators).top W) = ∑ α, paired_integrals_eq_diagonal p n (A α) := by
    rw [hIs.top, matrix_family_pairing_comm]
    have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, bou_100 (prime_power_lift_condition_reindex B.g (fin_110 (B.I ∪ (K \ B.I))))
        (sum_filtration_increments S n (A α) fun ω => F ω α) :=
      fun α _ => ((equivariant_sum_filtration_increments S (hA α)).eqv.exists_base_coordinates_of_galois_stable_line (h_ne_zero_725 α)).mono (h_loc_18213 α)
    have h := (bilinear_form_list_fold h_le_452 (fun α => sum_filtration_increments S n (A α) fun ω => F ω α) _ hfix).2
    show matrix_family_bilinear_form _ (prime_power_fiber_scaling_finset_sum Finset.univ fun α => sum_filtration_increments S n (A α) fun ω => F ω α) = _
    rw [prime_power_fiber_scaling_finset_sum, h, Finset.sum_map_toList]
    exact Finset.sum_congr rfl fun α _ => h_loc_18941 α
  linarith

end com_125.Cone

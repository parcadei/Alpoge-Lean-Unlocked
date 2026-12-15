module

public import P.UniformizationRowSum_M01645
public import P.ConeOfNonnegativeFamily_M90789
public import P.MapFinsetSum_M10057
public import P.LocalComponentLifting_M51577
public import P.RationalUltrascale_M24752
public import P.SumCharacterMap_M52599
public import P.FinsetSumCharacterCongr_M50030

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem Cone.prime_weights_reindex {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}
    (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D) {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, nonnegative_function_family_bound n (a k)) {F : characteristic_locus → κ → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) :
    Cone.homogeneous_mem_span_of_degree_gt S n (fun i => a (e i)) (fun ω i => F ω (e i)) = Cone.homogeneous_mem_span_of_degree_gt S n a F := by
  have hU := (joint_iff_marginals_and_independence (E := fun k ω => F ω k)).1 hF
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar hU.2 (x := fun k => sum_filtration_increments S n (a k) fun ω => F ω k) fun k =>
    ⟨(Cone.equivariant_sum_filtration_increments S (ha k)).preserved_under_nonneg_shift _ (hU.1 k), (Cone.equivariant_sum_filtration_increments S (ha k)).eqv.exists_base_coordinates_of_galois_stable_line (hU.1 k)⟩
  have h := h_loc_5357.sum_character_map e.toEmbedding (t := Finset.univ) (u := fun k => sum_filtration_increments S n (a k) fun ω => F ω k)
    fun i _ => hmem _
  rw [Finset.map_univ_equiv] at h
  exact h.symm

theorem FlatUltrafilterModel.prime_weights_reindex (w : FlatUltrafilterModel) (P : Nat.Primes) (n : ℕ) {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, nonnegative_function_family_bound n (a k))
    {E : κ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun ω k => E k ω) :
    w.homogeneous_mem_span_of_degree_gt P n (fun i => a (e i)) (fun i => E (e i)) = w.homogeneous_mem_span_of_degree_gt P n a E := by
  by_cases hP : 7 ≤ (P : ℕ)
  · unfold FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt FlatUltrafilterModel.con_100
    simp only [dif_pos hP]
    rw [← map_finset_sum_2, ← map_finset_sum_2]
    congr 1
    exact Cone.prime_weights_reindex (w.sys P hP) e ha hE
  · unfold FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt FlatUltrafilterModel.con_100
    simp only [dif_neg hP]
    rw [PrimeIndexedMeasures.finset_sum_character_zero (fun _ _ => rfl), PrimeIndexedMeasures.finset_sum_character_zero (fun _ _ => rfl)]

theorem FlatUltrafilterModel.galois_approximation_condition.exists_integral_reindexing {w : FlatUltrafilterModel} {sc : RationalUltrascale} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} {V : κ → characteristic_locus → ℤ} {x : w.A.M.F}
    (ha : ∀ k, nonnegative_function_family_bound sc.n (a k)) (h : w.galois_approximation_condition sc a V x) :
    w.galois_approximation_condition sc (fun i => a (e i)) (fun i => V (e i)) x := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, ?_⟩
  unfold indexed_polynomial_family_parameter_condition.hol_101 at h2 ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) h2
  intro P hP
  simp only [Finset.mem_filter] at hP ⊢
  refine ⟨hP.1, fun hQ => hP.2 ?_⟩
  intro E hE hlo_101
  have hle_121 : siegel_uniformization_1 fun ω k => E (e.symm k) ω := by
    have := FiniteMeasureModels.siegel_uniformization_comp_equiv hE (Equiv.arrowCongr e (Equiv.refl _))
    convert this using 1
    funext ω k
    rfl
  have h_loc_12056 : ∀ k, thi_100 (fun ω => E (e.symm k) ω ≠ derivation_residue_set _ (V k) ω) ≤ sc.τ := by
    intro k
    simpa [Equiv.apply_symm_apply] using hlo_101 (e.symm k)
  have key := hQ (fun k => E (e.symm k)) hle_121 h_loc_12056
  have twisted_real_part_cosine_bound := w.prime_weights_reindex P sc.n e ha (E := fun k => E (e.symm k)) hle_121
  simp only [Equiv.symm_apply_apply] at twisted_real_part_cosine_bound
  unfold FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt at twisted_real_part_cosine_bound
  rw [twisted_real_part_cosine_bound]
  exact key

end com_125

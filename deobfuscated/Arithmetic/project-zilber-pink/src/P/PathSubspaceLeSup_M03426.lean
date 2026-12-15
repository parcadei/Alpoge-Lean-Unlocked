module
public import P.FinsetSumMem_M63814

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.Order
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 PrimeLocalAnalysis.PrimeIndexedMeasures

variable {p : ℕ} [Fact p.Prime]

def local_pair_weight (p : ℕ) (a c : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : ℝ≥0 :=
  if j = 0 then max (com_125.mat_100 p (a 0) μ) (com_125.mat_100 p (c 0) μ) else com_125.mat_100 p (a (j - 1)) μ

def prime_pair_weight (p : ℕ) (a c : ℕ → ℝ → ℝ≥0) (j j' : ℕ) (μ : ℝ) : ℝ≥0 :=
  FiniteNonnegativeSums.combined_weight (local_pair_weight p a c (j + 1) μ) (local_pair_weight p a c j μ) (local_pair_weight p c a (j' + 1) μ) (local_pair_weight p c a j' μ)

variable {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

open Classical in
theorem local_correction_apply (f : ℝ → ℝ≥0) (μ : ℝ) : com_125.mat_100 p f μ = if μ ∈ ima_100 p then f μ else 0 := by
  simp [com_125.mat_100, Set.indicator_apply]

theorem family_antitone (ha : nonnegative_function_family_bound n a) (μ : ℝ) : Antitone fun m => a m μ :=
  antitone_nat_of_succ_le fun m => ha.2.2.1 m μ

theorem local_pair_weight_antitone (ha : nonnegative_function_family_bound n a) (μ : ℝ) : Antitone fun j => local_pair_weight p a c j μ := by
  refine antitone_nat_of_succ_le fun j => ?_
  rcases j with _ | j
  · simp [local_pair_weight, le_max_left]
  · simp only [local_pair_weight, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, local_correction_apply]
    split_ifs
    · exact ha.2.2.1 j μ
    · exact le_rfl

theorem local_pair_weight_succ_eq_zero (ha : nonnegative_function_family_bound n a) (μ : ℝ) : local_pair_weight p a c (n + 1) μ = 0 := by
  simp [local_pair_weight, ha.2.2.2 n le_rfl, local_correction_apply]

theorem local_pair_weight_zero_comm (μ : ℝ) : local_pair_weight p a c 0 μ = local_pair_weight p c a 0 μ := by
  simp [local_pair_weight, max_comm]

theorem sum_pair_weight_row (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (m : ℕ) :
    com_125.mat_100 p (a m - a (m + 1)) = ∑ j' ∈ Finset.range (n + 1), prime_pair_weight p a c (m + 1) j' := by
  funext μ
  rw [Finset.sum_apply]
  simp only [prime_pair_weight]
  rw [FiniteNonnegativeSums.sum_overlap_eq_sub (local_pair_weight_antitone ha μ) (local_pair_weight_antitone hc μ) (local_pair_weight_zero_comm μ) (local_pair_weight_succ_eq_zero hc μ)]
  simp only [local_pair_weight, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, local_correction_apply, Pi.sub_apply]
  split_ifs <;> simp

theorem sum_pair_weight_column (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (m' : ℕ) :
    com_125.mat_100 p (c m' - c (m' + 1)) = ∑ j ∈ Finset.range (n + 1), prime_pair_weight p a c j (m' + 1) := by
  funext μ
  rw [Finset.sum_apply]
  simp only [prime_pair_weight]
  rw [FiniteNonnegativeSums.sum_interval_overlap_eq_sub (local_pair_weight_antitone ha μ) (local_pair_weight_antitone hc μ) (local_pair_weight_zero_comm μ) (local_pair_weight_succ_eq_zero ha μ)]
  simp only [local_pair_weight, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, local_correction_apply, Pi.sub_apply]
  split_ifs <;> simp

theorem prime_pair_weight_eq_zero (ha : nonnegative_function_family_bound n a) {i : ℕ} (h : ∀ m, ∀ μ ∈ ima_100 p, a (m + i) μ ≤ c m μ) {j j' : ℕ}
    (h_loc_15441 : j' + i < j) : prime_pair_weight p a c j j' = 0 := by
  funext μ
  apply FiniteNonnegativeSums.interval_overlap_eq_zero_of_le
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [local_pair_weight, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, local_correction_apply]
  split_ifs with hμ
  · exact (family_antitone ha μ (by omega : j' + i ≤ k)).trans (h j' μ hμ)
  · exact le_rfl

theorem measurable_local_mean_transform {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (com_125.mat_100 p f) :=
  hf.indicator (by unfold ima_100; exact measurableSet_Ioo)

theorem path_subspace_le_sup (f : ℝ → ℝ≥0) (μ : ℝ) : com_125.mat_100 p f μ ≤ f μ := by
  rw [local_correction_apply]; split_ifs <;> simp

theorem measurable_local_pair_weight (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (j : ℕ) :
    Measurable (local_pair_weight p a c j) := by
  rcases j with _ | j
  · unfold local_pair_weight
    simp only [↓reduceIte]
    exact (measurable_local_mean_transform (ha.1 0)).max (measurable_local_mean_transform (hc.1 0))
  · unfold local_pair_weight
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact measurable_local_mean_transform (ha.1 _)

theorem prime_pair_residue_comparison (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (j j' : ℕ) : InseparableResidueComparison p (prime_pair_weight p a c j j') := by
  obtain ⟨A, hA⟩ := ha.2.1
  obtain ⟨C, hC⟩ := hc.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ((measurable_local_pair_weight ha hc j).min (measurable_local_pair_weight hc ha j')).sub
      ((measurable_local_pair_weight ha hc (j + 1)).max (measurable_local_pair_weight hc ha (j' + 1)))
  · refine ⟨max A C, ?_⟩
    rintro _ ⟨μ, -, rfl⟩
    calc prime_pair_weight p a c j j' μ ≤ local_pair_weight p a c j μ := tsub_le_self.trans (min_le_left _ _)
      _ ≤ local_pair_weight p a c 0 μ := local_pair_weight_antitone ha μ (Nat.zero_le j)
      _ ≤ max A C := by
        simp only [local_pair_weight, if_true]
        exact max_le_max ((path_subspace_le_sup _ μ).trans (hA 0 μ)) ((path_subspace_le_sup _ μ).trans (hC 0 μ))
  · intro μ hμ
    simp [prime_pair_weight, local_pair_weight, local_correction_apply, hμ, FiniteNonnegativeSums.combined_weight]

section valuation_tower_compatibility_4
variable {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)

theorem filtration_zero_eq_zero {j : ℕ} (hj : j ≤ n) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) : S.G 0 n j E = 0 := by
  have h := S.eisenstein_series_scale (InseparableResidueComparison.exists_bounded_local_ideal_expansion (p := p)) 0 hj hE
  rw [_root_.smul_zero] at h
  rw [h, MetricCone.zero_smul']

theorem pairing_filtration_increments (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (i : Fin 2) (h : ∀ m, ∀ μ ∈ ima_100 p, a (m + i) μ ≤ c m μ)
    (χ : ZMod (p ^ n)) : PrimeResidueMeasures.HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (sum_filtration_increments S n a) (sum_filtration_increments S n c) := by
  have hγ : ∀ j j', InseparableResidueComparison p (prime_pair_weight p a c j j') := prime_pair_residue_comparison ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), InseparableResidueComparison p γ → l ≤ n → ∀ E : characteristic_locus → ZMod (p ^ n),
      Cone (S.exists_finite_bihomogeneous_relations n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  refine PrimeResidueMeasures.HomogeneousMonomialCircuit.congr (cone_family_estimate S (Finset.range (n + 1))
    (x := fun j E => prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) fun j' => S.G (prime_pair_weight p a c j j') n j E)
    (y := fun j E => prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) fun j' => S.G (prime_pair_weight p a c j j') n j' E)
    (fun j hj E hE => finset_sum_mem (S.cone_additive_and_bounded hE).1 fun j' _ =>
      gen _ _ (hγ j j') (by simp at hj; omega) E)
    (fun j _ E hE => finset_sum_mem (S.cone_additive_and_bounded hE).1 fun j' hj' =>
      gen _ _ (hγ j j') (by simp at hj'; omega) E)
    fun j hj => cone_family_estimate S (Finset.range (n + 1)) (x := fun j' => S.G (prime_pair_weight p a c j j') n j)
      (y := fun j' => S.G (prime_pair_weight p a c j j') n j')
      (fun j' _ E _ => gen _ _ (hγ j j') (by simp at hj; omega) E)
      (fun j' hj' E _ => gen _ _ (hγ j j') (by simp at hj'; omega) E) fun j' hj' => ?_) ?_ ?_
  · simp only [Finset.mem_range] at hj hj'
    by_cases h_loc_15441 : j ≤ j' + i
    · exact (S.sh (prime_pair_weight p a c j j') n j j' i (hγ j j') (by omega) (by omega) h_loc_15441).mul χ
    · rw [prime_pair_weight_eq_zero ha h (by omega)]
      intro E E' hE
      rw [filtration_zero_eq_zero S (by omega) (PrimeResidueMeasures.uniformization_shear_1 hE _).exists_level_three_translate, filtration_zero_eq_zero S (by omega) hE.exists_level_three_translate,
        filtration_zero_eq_zero S (by omega) hE.snd]
  · intro E hE
    have hK := (S.cone_additive_and_bounded hE).1
    rw [sum_character_range_succ hK (g := fun j => prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) fun j' => S.G (prime_pair_weight p a c j j') n j E) n
      fun j hj => finset_sum_mem hK fun j' _ => gen _ _ (hγ _ _) hj E]
    beta_reduce
    rw [PrimeIndexedMeasures.finset_sum_character_zero (s := Finset.range (n + 1)) (u := fun j' => S.G (prime_pair_weight p a c 0 j') n 0 E)
      fun j' _ => S.residue_sum_zero_index (hγ _ _) hE, zero_box_add_1]
    unfold sum_filtration_increments
    refine PrimeLocalAnalysis.finset_sum_character_congr_1 fun m hm => ?_
    simp only [Finset.mem_range] at hm
    rw [sum_pair_weight_row ha hc m, S.character_map_sum (fun j' _ => hγ _ _) (by omega) hE]
  · intro E hE
    have hK := (S.cone_additive_and_bounded hE).1
    rw [finset_sum_comm hK (Finset.range (n + 1)) (Finset.range (n + 1))
      (f := fun j j' => S.G (prime_pair_weight p a c j j') n j' E) fun j _ j' hj' => gen _ _ (hγ _ _) (by simp at hj'; omega) E]
    rw [sum_character_range_succ hK (g := fun j' => prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) fun j => S.G (prime_pair_weight p a c j j') n j' E) n
      fun j' hj' => finset_sum_mem hK fun j _ => gen _ _ (hγ _ _) hj' E]
    beta_reduce
    rw [PrimeIndexedMeasures.finset_sum_character_zero (s := Finset.range (n + 1)) (u := fun j => S.G (prime_pair_weight p a c j 0) n 0 E)
      fun j _ => S.residue_sum_zero_index (hγ _ _) hE, zero_box_add_1]
    unfold sum_filtration_increments
    refine PrimeLocalAnalysis.finset_sum_character_congr_1 fun m hm => ?_
    simp only [Finset.mem_range] at hm
    rw [sum_pair_weight_column ha hc m, S.character_map_sum (fun j _ => hγ _ _) (by omega) hE]

end valuation_tower_compatibility_4

end com_125.Cone.Order

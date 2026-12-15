module
public import P.ExistsEventuallyZeroProfileMass_M12837
public import P.IntervalWeightSequenceApply_M47051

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

omit [Fact p.Prime] in
private theorem finite_real_line_measure : IsFiniteMeasure (rea_101 p) := by
  constructor
  unfold rea_101
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' measurableSet_Ico fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
    _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
    _ < ⊤ := by simp [Real.volume_Ico]


private theorem restricted_profile_estimate (hW : pri_102) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) {v : OnePoint (ZMod p)} {L L' : characteristic_locus → ZMod (p ^ n)}
    (hF : projective_direction_relation E₁ E₂ v L L') :
    sum_100 p n (a + c) (pri_103 m (recursive_weight_bound U)) + pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (recursive_weight_bound U) ≤
      matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (sum_filtration_increments S n a L ⊞₂ sum_filtration_increments S n c L')) (theta_scalar_extension S n N' U m E₁ E₂) := by
  have hb : nonnegative_function_family_bound n (pri_103 (m + 1) (recursive_weight_bound U)) := prime_projection_estimate hW hU hUI (by omega)
  have he : nonnegative_function_family_bound n (pri_103 m (recursive_weight_bound U)) := prime_projection_estimate hW hU hUI hm.le
  have hint : ∀ j, ∀ μ ∈ ima_100 p, pri_103 m (recursive_weight_bound U) j μ ≤ pri_103 (m + 1) (recursive_weight_bound U) j μ ∧
      pri_103 (m + 1) (recursive_weight_bound U) (j + 1) μ ≤ pri_103 m (recursive_weight_bound U) j μ := by
    intro j μ _
    simp only [pri_103]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  have hsum : ∑ j ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a j ⊓ c j))
      (com_125.mat_100 p (pri_103 (m + 1) (recursive_weight_bound U) j - pri_103 m (recursive_weight_bound U) j)) =
        pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (recursive_weight_bound U) := by
    rw [Finset.sum_eq_single m]
    · simp [pri_103, PrimeMeasure_13.local_measure_tendsto_zero hUI]
    · intro j _ hj
      have h0 : pri_103 (m + 1) (recursive_weight_bound U) j - pri_103 m (recursive_weight_bound U) j = 0 := by
        simp only [pri_103]
        split_ifs <;> first | exact tsub_self _ | (exfalso; omega)
      rw [h0]
      simp [pri_101, com_125.mat_100]
    · intro h
      exact absurd (Finset.mem_range.2 hm) h
  have hg := projective_residue_form_bound S hW hU hUI hm hN' hE (sum_filtration_increments S n a L ⊞₂ sum_filtration_increments S n c L')
  have hl : ∀ w ∈ N', sum_100 p n (a + c) (pri_103 m (recursive_weight_bound U)) + pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (recursive_weight_bound U) ≤
      matrix_family_bilinear_form (sum_filtration_increments S n a L ⊞₂ sum_filtration_increments S n c L') (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w) := by
    intro w _
    have h := one_point_weight_bound S ha hc hb he hint hE hF w
    rwa [hsum] at h
  have hs := Finset.sum_le_sum hl
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have hc0 : (0 : ℝ) < N'.card := by exact_mod_cast (by omega : 0 < N'.card)
  have hk : (N'.card : ℝ)⁻¹ * N'.card = 1 := inv_mul_cancel₀ hc0.ne'
  calc sum_100 p n (a + c) (pri_103 m (recursive_weight_bound U)) + pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (recursive_weight_bound U)
      = (N'.card : ℝ)⁻¹ * (N'.card * (sum_100 p n (a + c) (pri_103 m (recursive_weight_bound U)) + pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (recursive_weight_bound U))) := by
        rw [← mul_assoc, hk, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (Nat.cast_nonneg _))
    _ ≤ _ := hg

private theorem interlaced_disjoint_family_bound (hW : pri_102) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (hC : nonnegative_function_family_bound n C) (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {U : ι → Set ℝ} (h_loc_6669 : ∀ i, MeasurableSet (U i)) (pairwise_disjoint_1 : Pairwise (Function.onFun Disjoint U))
    (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = ima_100 p) (hUI : ∀ i, U i ⊆ ima_100 p)
    {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) {v : OnePoint (ZMod p)} {L L' : characteristic_locus → ZMod (p ^ n)}
    (hF : projective_direction_relation E₁ E₂ v L L') :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, (indexed_profile_mass n U A C q.1 q.2 : ℝ) *
        (sum_100 p n (a + c) (pri_103 q.1 (recursive_weight_bound (U q.2))) + pri_101 p (com_125.mat_100 p (a q.1 ⊓ c q.1)) (recursive_weight_bound (U q.2))) +
      sum_100 p n (a + c) (combine_profiles n U A C) ≤
    matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (sum_filtration_increments S n a L ⊞₂ sum_filtration_increments S n c L')) (modular_event_scalar S n N' U A C E₁ E₂) := by
  have hφ := disjoint_partition_estimate hC h_loc_6669 pairwise_disjoint_1 hpos hUc hAC
  unfold modular_event_scalar theta_residue_extension
  refine le_trans ?_ (pairing_box_add_of_opposite _ _ _)
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (sum_bilinear_form_le _ _ _)
    refine Finset.sum_le_sum fun q hq => ?_
    rw [matrix_family_bilinear_form_smul_right]
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    exact mul_le_mul_of_nonneg_left (restricted_profile_estimate S hW hN' hE (h_loc_6669 q.2) (hUI q.2) hm ha hc hF) (NNReal.coe_nonneg _)
  · rw [TranscendentalParameter.bilinear_form_eq_of_frame]
    have h := one_point_weight_bound S ha hc hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE hF ((0 : ZMod p) : OnePoint (ZMod p))
    have h0 : ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a m ⊓ c m))
        (com_125.mat_100 p (combine_profiles n U A C m - combine_profiles n U A C m)) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [pri_101, com_125.mat_100]
    linarith

omit [Fact p.Prime] in
private theorem ae_lt_prime : ∀ᵐ μ : ℝ ∂(rea_101 p), μ < (p : ℝ) := by
  unfold rea_101
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with μ hμ using hμ.2

omit [Fact p.Prime] in
private theorem integrable_profile_mul_bounded {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B B' : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (hgB : ∀ μ : ℝ, μ < (p : ℝ) → g μ ≤ B') : Integrable (fun μ => (f μ : ℝ) * g μ) (rea_101 p) := by
  have := finite_real_line_measure (p := p)
  refine Integrable.of_bound (hf.coe_nnreal_real.mul hg.coe_nnreal_real).aestronglyMeasurable (B * B') ?_
  filter_upwards [ae_lt_prime (p := p)] with μ hμ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by exact_mod_cast hfB μ) (by exact_mod_cast hgB μ hμ) (by positivity) (by positivity)

private theorem prime_profile_pairing_sum {κ : Type} (s : Finset κ) (F : ℝ → ℝ≥0) (w : κ → ℝ≥0) (g : κ → ℝ → ℝ≥0)
    (hi : ∀ k ∈ s, Integrable (fun μ => (F μ : ℝ) * g k μ) (rea_101 p)) :
    pri_101 p F (fun μ => ∑ k ∈ s, w k * g k μ) = ∑ k ∈ s, (w k : ℝ) * pri_101 p F (g k) := by
  unfold pri_101
  simp only [NNReal.coe_sum, NNReal.coe_mul, Finset.mul_sum]
  rw [integral_finsetSum s fun k hk => ((hi k hk).const_mul (w k : ℝ)).congr
    (Filter.Eventually.of_forall fun μ => by dsimp only; ring)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

private theorem prime_profile_pairing_add_right_2 (F g h : ℝ → ℝ≥0) (hg : Integrable (fun μ => (F μ : ℝ) * g μ) (rea_101 p))
    (hh : Integrable (fun μ => (F μ : ℝ) * h μ) (rea_101 p)) :
    pri_101 p F (fun μ => g μ + h μ) = pri_101 p F g + pri_101 p F h := by
  unfold pri_101
  simp only [NNReal.coe_add, mul_add]
  exact integral_add hg hh

omit [Fact p.Prime] in
private theorem recursive_weight_measurable_and_bounded {U : Set ℝ} (hU : MeasurableSet U) :
    Measurable (recursive_weight_bound U) ∧ ∀ μ : ℝ, μ < (p : ℝ) → recursive_weight_bound U μ ≤ (p : ℝ).toNNReal := by
  refine ⟨Measurable.indicator measurable_real_toNNReal hU, fun μ hμ => ?_⟩
  by_cases h : μ ∈ U
  · simp only [recursive_weight_bound, Set.indicator_of_mem h]
    exact Real.toNNReal_le_toNNReal hμ.le
  · simp [recursive_weight_bound, Set.indicator_of_notMem h]

private theorem disjoint_local_family_estimate (hA : nonnegative_function_family_bound n A) (hC : nonnegative_function_family_bound n C)
    (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {U : ι → Set ℝ} (h_loc_6669 : ∀ i, MeasurableSet (U i)) (pairwise_disjoint_1 : Pairwise (Function.onFun Disjoint U))
    (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = ima_100 p) (hUI : ∀ i, U i ⊆ ima_100 p)
    {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, (indexed_profile_mass n U A C q.1 q.2 : ℝ) *
        (sum_100 p n (a + c) (pri_103 q.1 (recursive_weight_bound (U q.2))) + pri_101 p (com_125.mat_100 p (a q.1 ⊓ c q.1)) (recursive_weight_bound (U q.2))) +
      sum_100 p n (a + c) (combine_profiles n U A C) =
    sum_100 p n (a + c) C + ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (weighted_set_profile U (indexed_profile_mass n U A C) m) := by
  classical
  set γ := indexed_profile_mass n U A C with h_arg_3359
  have h_loc_18809 : MeasurableSet (ima_100 p) := hUc ▸ MeasurableSet.iUnion h_loc_6669
  obtain ⟨Dua_101, h_le_6021⟩ := ha.2.1
  obtain ⟨Int_101, hBc⟩ := hc.2.1
  have hφ := disjoint_partition_estimate hC h_loc_6669 pairwise_disjoint_1 hpos hUc hAC
  obtain ⟨h_arg_5382, h_arg_781⟩ := hφ.2.1
  have path_subspace_le_sup : ∀ (f : ℝ → ℝ≥0) μ, com_125.mat_100 p f μ ≤ f μ := fun f μ => Set.indicator_le_self _ _ μ
  have h_loc_16980 : ∀ {f : ℝ → ℝ≥0}, Measurable f → Measurable (com_125.mat_100 p f) := fun hf => hf.indicator h_loc_18809
  have hF : ∀ j, Measurable (com_125.mat_100 p ((a + c) j)) ∧ ∀ μ, com_125.mat_100 p ((a + c) j) μ ≤ Dua_101 + Int_101 := fun j =>
    ⟨h_loc_16980 ((ha.1 j).add (hc.1 j)), fun μ => (path_subspace_le_sup _ μ).trans (add_le_add (h_le_6021 j μ) (hBc j μ))⟩
  have hF' : ∀ m, Measurable (com_125.mat_100 p (a m ⊓ c m)) ∧ ∀ μ, com_125.mat_100 p (a m ⊓ c m) μ ≤ Dua_101 := fun m =>
    ⟨h_loc_16980 ((ha.1 m).inf (hc.1 m)), fun μ => (path_subspace_le_sup _ μ).trans (inf_le_left.trans (h_le_6021 m μ))⟩
  have hG : ∀ (q : ℕ × ι) j, Measurable (com_125.mat_100 p (pri_103 q.1 (recursive_weight_bound (U q.2)) j)) ∧
      ∀ μ : ℝ, μ < (p : ℝ) → com_125.mat_100 p (pri_103 q.1 (recursive_weight_bound (U q.2)) j) μ ≤ (p : ℝ).toNNReal := fun q j => by
    have h := recursive_weight_measurable_and_bounded (p := p) (h_loc_6669 q.2)
    refine ⟨h_loc_16980 ?_, fun μ hμ => (path_subspace_le_sup _ μ).trans ?_⟩
    · simp only [pri_103]; split_ifs
      · exact h.1
      · exact measurable_const
    · simp only [pri_103]; split_ifs
      · exact h.2 μ hμ
      · exact zero_le
  have h_mem_803 : ∀ j, com_125.mat_100 p (C j) = fun μ =>
      ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * com_125.mat_100 p (pri_103 q.1 (recursive_weight_bound (U q.2)) j) μ +
        com_125.mat_100 p (combine_profiles n U A C j) μ := fun j => by
    funext μ
    by_cases hμ : μ ∈ ima_100 p
    · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
      rw [← piecewise_profile_of_indexed_mass pairwise_disjoint_1 hpos hUc hAC j μ, piecewise_weighted_profile, add_comm, Finset.sum_product, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hjm : j < m
      · simp [pri_103, hjm, weighted_set_profile, h_arg_3359]
      · simp [pri_103, hjm]
    · simp [com_125.mat_100, Set.indicator_of_notMem hμ]
  have number_field_polynomial_4 : ∀ j, pri_101 p (com_125.mat_100 p ((a + c) j)) (com_125.mat_100 p (C j)) =
      ∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
        pri_101 p (com_125.mat_100 p ((a + c) j)) (com_125.mat_100 p (pri_103 q.1 (recursive_weight_bound (U q.2)) j)) +
        pri_101 p (com_125.mat_100 p ((a + c) j)) (com_125.mat_100 p (combine_profiles n U A C j)) := fun j => by
    rw [h_mem_803 j, prime_profile_pairing_add_right_2, prime_profile_pairing_sum]
    · exact fun q _ => integrable_profile_mul_bounded (hF j).1 (hG q j).1 (hF j).2 (hG q j).2
    · refine integrable_profile_mul_bounded (hF j).1 (Finset.measurable_sum _ fun q _ => measurable_const.mul (hG q j).1)
        (hF j).2 (B' := ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * (p : ℝ).toNNReal) fun μ hμ => ?_
      exact Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ((hG q j).2 μ hμ) (by positivity)
    · exact integrable_profile_mul_bounded (hF j).1 (h_loc_16980 (hφ.1 j)) (hF j).2 (B' := h_arg_5382)
        fun μ _ => (path_subspace_le_sup _ μ).trans (h_arg_781 j μ)
  have double_block_equiv_1 : ∀ m, pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (weighted_set_profile U γ m) =
      ∑ i, (γ m i : ℝ) * pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (recursive_weight_bound (U i)) := fun m =>
    prime_profile_pairing_sum (p := p) Finset.univ (com_125.mat_100 p (a m ⊓ c m)) (γ m) (fun i => recursive_weight_bound (U i))
      fun i _ => integrable_profile_mul_bounded (hF' m).1 (recursive_weight_measurable_and_bounded (p := p) (h_loc_6669 i)).1 (hF' m).2 (recursive_weight_measurable_and_bounded (p := p) (h_loc_6669 i)).2
  simp only [mul_add, Finset.sum_add_distrib, sum_100, number_field_polynomial_4, double_block_equiv_1, Finset.mul_sum]
  rw [Finset.sum_product (s := Finset.range n) (t := Finset.univ)
    (f := fun q : ℕ × ι => (γ q.1 q.2 : ℝ) * pri_101 p (com_125.mat_100 p (a q.1 ⊓ c q.1)) (recursive_weight_bound (U q.2)))]
  rw [Finset.sum_comm (s := Finset.range n ×ˢ Finset.univ) (t := Finset.range n)]
  ring

omit [Fact p.Prime] in
private theorem exists_recursive_weight_bound {κ : Type} {f : κ → ℝ → ℝ} {δ' : ℝ} (prime_measure_eq_3 : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : local_family_condition p δ' f U) : ∃ B : ℝ≥0, ∀ μ, recursive_weight_bound (ima_100 p) μ ≤ B := by
  classical
  choose lo hlo hsub using hU.2.2.2.1
  refine ⟨(∑ i, (1 + δ') * lo i).toNNReal, fun μ => ?_⟩
  by_cases hμ : μ ∈ ima_100 p
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
    simp only [recursive_weight_bound, Set.indicator_of_mem hμ]
    refine Real.toNNReal_le_toNNReal ((hsub i hi).2.trans ?_)
    exact Finset.single_le_sum (f := fun j => (1 + δ') * lo j)
      (fun j _ => mul_nonneg (by linarith) (hlo j).le) (Finset.mem_univ i)
  · simp [recursive_weight_bound, Set.indicator_of_notMem hμ]

omit [Fintype J] in
private theorem interlaced_profile_difference {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} {U : ι → Set ℝ}
    (hU : local_family_condition p δ' (combined_weight_family p n A C ρ) U) (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {m : ℕ} (hm : m < n) {μ : ℝ} (hμ : μ ∈ ima_100 p) :
    ((A m μ - C m μ : ℝ≥0) : ℝ) - weighted_set_profile U (indexed_profile_mass n U A C) m μ ≤ δ' * μ := by
  obtain ⟨hpos, hUI, -⟩ := exists_eventually_zero_profile_mass (A := A) (C := C) (n := n) hU
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
  have hμ0 : 0 < μ := hpos i μ hi
  have h_loc_2504 : ∀ μ' ∈ ima_100 p, combined_weight_family p n A C ρ (Sum.inl ⟨m, hm⟩) μ' = ((A m μ' - C m μ' : ℝ≥0) : ℝ) / μ' := by
    intro μ' hμ'
    simp only [combined_weight_family, Sum.elim_inl, Set.indicator_of_mem hμ']
    rw [NNReal.coe_sub (hAC m μ' hμ').1]
  have h_loc_15796 : ∀ μ' ∈ U i, combined_weight_family p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ' ≤
      combined_weight_family p n A C ρ (Sum.inl ⟨m, hm⟩) μ' := by
    intro μ' hμ'
    have h := abs_le.1 (hU.2.2.2.2 (Sum.inl ⟨m, hm⟩) i μ hi μ' hμ')
    linarith [h.2]
  have hw : combined_weight_family p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ' ≤ (indexed_profile_mass n U A C m i : ℝ) := by
    have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
    have h : (combined_weight_family p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ').toNNReal ≤ indexed_profile_mass n U A C m i := by
      unfold indexed_profile_mass
      simp only [hm, ↓reduceIte]
      refine le_ciInf fun μ' => ?_
      rw [Real.toNNReal_le_iff_le_coe]
      have h_ne_zero_298 := hpos i μ' μ'.2
      rw [NNReal.coe_div, Real.coe_toNNReal _ h_ne_zero_298.le, ← h_loc_2504 μ' (hUI i μ'.2)]
      exact h_loc_15796 μ' μ'.2
    exact (Real.le_coe_toNNReal _).trans (by exact_mod_cast h)
  rw [weighted_set_profile_of_mem hU.2.1 _ _ hi, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have h_loc_909 : ((A m μ - C m μ : ℝ≥0) : ℝ) = combined_weight_family p n A C ρ (Sum.inl ⟨m, hm⟩) μ * μ := by
    rw [h_loc_2504 μ hμ, div_mul_cancel₀ _ hμ0.ne']
  rw [h_loc_909]
  nlinarith [mul_nonneg (sub_nonneg.2 hw) hμ0.le]

omit [Fintype J] in
private theorem prime_ideal_interpolation_formula {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} (prime_measure_eq_3 : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : local_family_condition p δ' (combined_weight_family p n A C ρ) U) (hA : nonnegative_function_family_bound n A) (hC : nonnegative_function_family_bound n C)
    (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a)
    (hc : nonnegative_function_family_bound n c) :
    ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (com_125.mat_100 p (A m - C m)) ≤
      ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (weighted_set_profile U (indexed_profile_mass n U A C) m) +
        δ' * √(n * pri_101 p (recursive_weight_bound (ima_100 p)) (recursive_weight_bound (ima_100 p))) * √(sum_100 p n a a) := by
  classical
  obtain ⟨hpos, hUI, -⟩ := exists_eventually_zero_profile_mass (A := A) (C := C) (n := n) hU
  have h_loc_18809 : MeasurableSet (ima_100 p) := hU.2.2.1 ▸ MeasurableSet.iUnion hU.1
  obtain ⟨TorsionUniformization_1, hBg⟩ := exists_recursive_weight_bound prime_measure_eq_3 hU
  obtain ⟨Dua_101, h_le_6021⟩ := ha.2.1
  obtain ⟨mem_top_of_mem_bot, hBA⟩ := hA.2.1
  have h_loc_24901 : ∀ {f : ℝ → ℝ≥0}, Measurable f → Measurable (com_125.mat_100 p f) := fun hf => hf.indicator h_loc_18809
  have h_loc_19270 : ∀ {f : ℝ → ℝ≥0} {B : ℝ≥0}, (∀ μ, f μ ≤ B) → ∀ μ, com_125.mat_100 p f μ ≤ B :=
    fun hf μ => (Set.indicator_le_self _ _ μ).trans (hf μ)
  have hgm : Measurable (recursive_weight_bound (ima_100 p)) := measurable_real_toNNReal.indicator h_loc_18809
  have h_loc_6267 : ∀ f g : ℝ → ℝ≥0, 0 ≤ pri_101 p f g := fun f g =>
    integral_nonneg fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have h_lt_1190 : ∀ μ ∈ ima_100 p, 0 < μ := fun μ hμ => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
    exact hpos i μ hi
  have h_loc_10909 : ∀ m ∈ Finset.range n,
      pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (com_125.mat_100 p (A m - C m)) ≤
        pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (weighted_set_profile U (indexed_profile_mass n U A C) m) +
          δ' * (√(pri_101 p (com_125.mat_100 p (a m)) (com_125.mat_100 p (a m))) * √(pri_101 p (recursive_weight_bound (ima_100 p)) (recursive_weight_bound (ima_100 p)))) := by
    intro m hm'
    have hm := Finset.mem_range.1 hm'
    have h_monic_9 : Measurable (com_125.mat_100 p (a m ⊓ c m)) := h_loc_24901 ((ha.1 m).inf (hc.1 m))
    have h_ne_zero_193 : ∀ μ, com_125.mat_100 p (a m ⊓ c m) μ ≤ Dua_101 := h_loc_19270 fun μ => inf_le_left.trans (h_le_6021 m μ)
    have h_measurable_13 : Measurable (com_125.mat_100 p (A m - C m)) := h_loc_24901 ((hA.1 m).sub (hC.1 m))
    have h_loc_8091 : ∀ μ, com_125.mat_100 p (A m - C m) μ ≤ mem_top_of_mem_bot := h_loc_19270 fun μ => tsub_le_self.trans (hBA m μ)
    have h_measurable_27 : Measurable (weighted_set_profile U (indexed_profile_mass n U A C) m) := measurable_weighted_set_profile hU.1 _ m
    have h_le_3281 : ∀ μ, weighted_set_profile U (indexed_profile_mass n U A C) m μ ≤ mem_top_of_mem_bot := fun μ =>
      (weighted_profile_le_sub hU.2.1 hpos m μ).trans (tsub_le_self.trans (hBA m μ))
    have ham : Measurable (com_125.mat_100 p (a m)) := h_loc_24901 (ha.1 m)
    have hab : ∀ μ, com_125.mat_100 p (a m) μ ≤ Dua_101 := h_loc_19270 (h_le_6021 m)
    have ist_101 := integrable_profile_mul_bounded (p := p) h_monic_9 h_measurable_13 h_ne_zero_193 fun μ _ => h_loc_8091 μ
    have ite_101 := integrable_profile_mul_bounded (p := p) h_monic_9 h_measurable_27 h_ne_zero_193 fun μ _ => h_le_3281 μ
    have ite_102 := integrable_profile_mul_bounded (p := p) ham hgm hab fun μ _ => hBg μ
    have key : ∫ μ, ((com_125.mat_100 p (a m ⊓ c m) μ : ℝ) * com_125.mat_100 p (A m - C m) μ -
        com_125.mat_100 p (a m ⊓ c m) μ * weighted_set_profile U (indexed_profile_mass n U A C) m μ) ∂rea_101 p ≤
        ∫ μ, δ' * ((com_125.mat_100 p (a m) μ : ℝ) * recursive_weight_bound (ima_100 p) μ) ∂rea_101 p := by
      refine integral_mono (ist_101.sub ite_101) (ite_102.const_mul δ') fun μ => ?_
      by_cases hμ : μ ∈ ima_100 p
      · have hg := interlaced_profile_difference hU hAC hm hμ
        have hμ0 := h_lt_1190 μ hμ
        simp only [com_125.mat_100, recursive_weight_bound, Set.indicator_of_mem hμ, Real.coe_toNNReal _ hμ0.le]
        have hFa : ((a m ⊓ c m) μ : ℝ) ≤ a m μ := by exact_mod_cast inf_le_left
        have hF0 : 0 ≤ ((a m ⊓ c m) μ : ℝ) := NNReal.coe_nonneg _
        calc ((a m ⊓ c m) μ : ℝ) * ((A m - C m) μ : ℝ≥0) - ((a m ⊓ c m) μ : ℝ) * weighted_set_profile U (indexed_profile_mass n U A C) m μ
            = ((a m ⊓ c m) μ : ℝ) * (((A m μ - C m μ : ℝ≥0) : ℝ) - weighted_set_profile U (indexed_profile_mass n U A C) m μ) := by
              rw [Pi.sub_apply]; ring
          _ ≤ ((a m ⊓ c m) μ : ℝ) * (δ' * μ) := mul_le_mul_of_nonneg_left hg hF0
          _ ≤ (a m μ : ℝ) * (δ' * μ) := mul_le_mul_of_nonneg_right hFa (by positivity)
          _ = δ' * ((a m μ : ℝ) * μ) := by ring
      · simp [com_125.mat_100, recursive_weight_bound, Set.indicator_of_notMem hμ]
    rw [integral_sub ist_101 ite_101, integral_const_mul] at key
    have valuation_transfer_of_weights : ∫ μ, (com_125.mat_100 p (a m) μ : ℝ) * recursive_weight_bound (ima_100 p) μ ∂rea_101 p ≤
        √(pri_101 p (com_125.mat_100 p (a m)) (com_125.mat_100 p (a m))) * √(pri_101 p (recursive_weight_bound (ima_100 p)) (recursive_weight_bound (ima_100 p))) := by
      have := finite_real_line_measure (p := p)
      have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg (com_125.mat_100 p (a m) μ))
        (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg (recursive_weight_bound (ima_100 p) μ))
        (MemLp.of_bound (μ := rea_101 p) ham.coe_nnreal_real.aestronglyMeasurable Dua_101
          (Filter.Eventually.of_forall fun μ => by simpa using hab μ))
        (MemLp.of_bound (μ := rea_101 p) hgm.coe_nnreal_real.aestronglyMeasurable TorsionUniformization_1
          (Filter.Eventually.of_forall fun μ => by simpa using hBg μ))
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
      simpa [pri_101, _root_.sq] using h
    have commutator_of_weight_vector : pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (com_125.mat_100 p (A m - C m)) -
        pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (weighted_set_profile U (indexed_profile_mass n U A C) m) ≤
        δ' * ∫ μ, (com_125.mat_100 p (a m) μ : ℝ) * recursive_weight_bound (ima_100 p) μ ∂rea_101 p := key
    nlinarith [mul_le_mul_of_nonneg_left valuation_transfer_of_weights prime_measure_eq_3]
  have hsum := Finset.sum_le_sum h_loc_10909
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  set G : ℕ → ℝ := fun m => pri_101 p (com_125.mat_100 p (a m)) (com_125.mat_100 p (a m)) with h_loc_7129
  have hne_106 : ∀ m, 0 ≤ G m := fun m => h_loc_6267 _ _
  have h_loc_3952 : sum_100 p n a a = ∑ m ∈ Finset.range n, G m := rfl
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun m => √(G m)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Real.sq_sqrt (hne_106 _)] at cs
  have hs0 : 0 ≤ ∑ m ∈ Finset.range n, √(G m) := Finset.sum_nonneg fun m _ => Real.sqrt_nonneg _
  have hcs : ∑ m ∈ Finset.range n, √(G m) ≤ √(n : ℝ) * √(sum_100 p n a a) := by
    rw [h_loc_3952, ← Real.sqrt_mul (Nat.cast_nonneg _), mul_comm]
    calc ∑ m ∈ Finset.range n, √(G m) = √((∑ m ∈ Finset.range n, √(G m)) ^ 2) := (Real.sqrt_sq hs0).symm
      _ ≤ √((∑ m ∈ Finset.range n, G m) * n) := Real.sqrt_le_sqrt cs
  have hK0 : 0 ≤ √(pri_101 p (recursive_weight_bound (ima_100 p)) (recursive_weight_bound (ima_100 p))) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  have h2 := mul_le_mul_of_nonneg_right hcs hK0
  have h3 := mul_le_mul_of_nonneg_left h2 prime_measure_eq_3
  nlinarith

theorem combined_residue_relation (hW : pri_102) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : nonnegative_function_family_bound n A)
    (hC : nonnegative_function_family_bound n C) (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (combine_residue_coordinates_with_add_hom relation_idempotent_presentation ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, nonnegative_function_family_bound n (combine_residue_coordinates_with_add_hom j)) (h_loc_7048 : ∀ j, nonnegative_function_family_bound n (relation_idempotent_presentation j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ ima_100 p, (ρ j m μ : ℝ) ≤ μ)
    (h_loc_19504 : ∀ j m, ∀ μ ∈ ima_100 p, C m μ < A m μ → relation_idempotent_presentation j m μ + ρ j m μ ≤ combine_residue_coordinates_with_add_hom j m μ)
    (h_mem_2241 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ ima_100 p, ρ j m μ ≤ t ∧ t ≤ combine_residue_coordinates_with_add_hom j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ ima_100 p, relation_idempotent_presentation j m μ ≤ combine_residue_coordinates_with_add_hom j m μ ∧ combine_residue_coordinates_with_add_hom j (m + 1) μ ≤ relation_idempotent_presentation j m μ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), local_family_condition p δ' (combined_weight_family p n A C ρ) U →
      ∀ (a c : ℕ → ℝ → ℝ≥0), nonnegative_function_family_bound n a → nonnegative_function_family_bound n c → ∀ (v : OnePoint (ZMod p)) (L L' : characteristic_locus → ZMod (p ^ n)),
        projective_direction_relation E₁ E₂ v L L' →
        sum_100 p n (a + c) C + ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (com_125.mat_100 p (A m - C m)) -
            δ * (√(sum_100 p n a a) + √(sum_100 p n c c)) ≤
          matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (sum_filtration_increments S n a L ⊞₂ sum_filtration_increments S n c L')) (modular_event_scalar S n N' U A C E₁ E₂) := by
  classical
  set s : ℝ := √(n * pri_101 p (recursive_weight_bound (ima_100 p)) (recursive_weight_bound (ima_100 p))) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨δ / (s + 1), by positivity, fun δ' parameter_le h_le_6382 ι _ U hU a c ha hc v L L' hF => ?_⟩
  obtain ⟨hpos, hUI, -⟩ := exists_eventually_zero_profile_mass (A := A) (C := C) (n := n) hU
  have h1 := interlaced_disjoint_family_bound S hW hN' hE hC hAC hU.1 hU.2.1 hpos hU.2.2.1 hUI ha hc hF
  have h2 := disjoint_local_family_estimate (p := p) hA hC hAC hU.1 hU.2.1 hpos hU.2.2.1 hUI ha hc
  have h3 := prime_ideal_interpolation_formula parameter_le.le hU hA hC hAC ha hc
  have h4 : δ' * s ≤ δ := by
    calc δ' * s ≤ δ / (s + 1) * s := mul_le_mul_of_nonneg_right h_le_6382 hs0
      _ = δ * (s / (s + 1)) := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hδ.le
      _ = δ := mul_one δ
  rw [← hs] at h3
  nlinarith [mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg (sum_100 p n a a)),
    mul_nonneg hδ.le (Real.sqrt_nonneg (sum_100 p n c c))]

end com_125.Cone.PrimeIntegrals_2

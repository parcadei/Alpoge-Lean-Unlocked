module
public import P.OneLtAndLtPrimeOfMem_M51629
public import P.NonnegativeFamilyBoundAdd_M59085

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime]

def bounded_measurable_supported_weight (p : ℕ) (γ : ℝ → ℝ≥0) : Prop :=
  Measurable γ ∧ (∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) ∧ ∀ μ ∉ ima_100 p, γ μ = 0

theorem bounded_measurable_supported_weight.add {γ γ' : ℝ → ℝ≥0} (h : bounded_measurable_supported_weight p γ) (h' : bounded_measurable_supported_weight p γ') : bounded_measurable_supported_weight p (γ + γ') := by
  obtain ⟨hm, ⟨B, hB⟩, wed_100⟩ := h
  obtain ⟨hm', ⟨B', hB'⟩, hv'⟩ := h'
  refine ⟨hm.add hm', ⟨B + B', fun μ => add_le_add (hB μ) (hB' μ)⟩, fun μ hμ => ?_⟩
  simp [wed_100 μ hμ, hv' μ hμ]

theorem bounded_measurable_supported_weight.pol_100 {ι : Type} {t : Finset ι} {γ : ι → ℝ → ℝ≥0} (h : ∀ i ∈ t, bounded_measurable_supported_weight p (γ i)) :
    bounded_measurable_supported_weight p (∑ i ∈ t, γ i) := by
  classical
  revert h
  refine Finset.induction_on t (fun _ => ?_) (fun a s ha ih h => ?_)
  · refine ⟨?_, ⟨0, fun μ => ?_⟩, fun μ _ => ?_⟩
    · simp only [Finset.sum_empty]
      exact measurable_const
    · simp
    · simp
  · rw [Finset.sum_insert ha]
    exact bounded_measurable_supported_weight.add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem bounded_measurable_supported_weight.fg_adjoin_and_is_transcendence_basis {γ γ' : ℝ → ℝ≥0} (h : bounded_measurable_supported_weight p γ) (h' : Measurable γ') : bounded_measurable_supported_weight p (γ - γ') := by
  obtain ⟨hm, ⟨B, hB⟩, wed_100⟩ := h
  refine ⟨hm.sub h', ⟨B, fun μ => (tsub_le_self).trans (hB μ)⟩, fun μ hμ => ?_⟩
  simp [wed_100 μ hμ]

theorem recursive_weight_prime_condition (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) :
    bounded_measurable_supported_weight p (recursive_weight_bound U) := by
  exact ⟨measurable_recursive_weight_bound_1 hU, ⟨p, recursive_weight_bound_le_prime hW hUI⟩, fun μ hμ => finite_union_weight_zero fun h => hμ (hUI h)⟩

theorem prime_weight_scaled_window {η l : ℝ} (h_mem_156 : exists_group_factorization η l ⊆ ima_100 p) : bounded_measurable_supported_weight p ((lo η l).toNNReal • window_indicator η l) := by
  have hA := residue_comparison_of_window_subset h_mem_156
  have h1 : ∀ μ, window_indicator η l μ ≤ 1 := fun μ => by
    unfold window_indicator
    by_cases hμ : μ ∈ exists_group_factorization η l
    · simp [Set.indicator_of_mem hμ]
    · simp [Set.indicator_of_notMem hμ]
  refine ⟨hA.1.1.const_smul _, ⟨(lo η l).toNNReal, fun μ => ?_⟩, fun μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_right zero_le (h1 μ)
  · simp [hA.2 μ hμ]

variable {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} {m : ℕ}

private def iterate_weight_profile_1 (m : ℕ) (d : ℝ≥0) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then γ else if i = m then d • γ else 0

private theorem family_bound_of_lt {γ : ℝ → ℝ≥0} (hγ : bounded_measurable_supported_weight p γ) {n m : ℕ} (hm : m < n) {d : ℝ≥0} (hd : d ≤ 1) :
    nonnegative_function_family_bound n (iterate_weight_profile_1 m d γ) := by
  obtain ⟨hg, ⟨B, hB⟩, -⟩ := hγ
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold iterate_weight_profile_1; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold iterate_weight_profile_1; split_ifs
    · exact hB μ
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact (mul_le_of_le_one_left zero_le hd).trans (hB μ)
    · exact zero_le
  · unfold iterate_weight_profile_1; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | omega | exact le_rfl | exact zero_le | exact mul_le_of_le_one_left zero_le hd
  · unfold iterate_weight_profile_1; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]

private theorem iterate_weight_profile_add (m : ℕ) (d : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    iterate_weight_profile_1 m d (γ + γ') = iterate_weight_profile_1 m d γ + iterate_weight_profile_1 m d γ' := by
  funext i
  simp only [Pi.add_apply]
  unfold iterate_weight_profile_1
  split_ifs <;> simp [smul_add]

private theorem iterate_weight_profile_zero (m : ℕ) (d : ℝ≥0) : iterate_weight_profile_1 m d 0 = 0 := by
  funext i
  unfold iterate_weight_profile_1
  split_ifs <;> simp

private theorem iterate_weight_profile_mono {m : ℕ} {γ : ℝ → ℝ≥0} {d d' : ℝ≥0} (h : d ≤ d') (i : ℕ) (μ : ℝ) :
    iterate_weight_profile_1 m d γ i μ ≤ iterate_weight_profile_1 m d' γ i μ := by
  unfold iterate_weight_profile_1
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
  · exact le_rfl

private theorem iterate_weight_profile_eq_add {m : ℕ} {γ : ℝ → ℝ≥0} {c d : ℝ≥0} (hcd : c + d = 1) :
    c • pri_103 m γ + d • pri_103 (m + 1) γ = iterate_weight_profile_1 m d γ := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply]
  unfold pri_103 iterate_weight_profile_1
  split_ifs <;> first | omega | rw [← add_smul, hcd, one_smul] | simp

private theorem projection_succ_eq_iterate_one (m : ℕ) (γ : ℝ → ℝ≥0) : pri_103 (m + 1) γ = iterate_weight_profile_1 m 1 γ := by
  funext i
  unfold pri_103 iterate_weight_profile_1
  split_ifs <;> first | omega | simp

private theorem projection_eq_iterate_zero (m : ℕ) (γ : ℝ → ℝ≥0) : pri_103 m γ = iterate_weight_profile_1 m 0 γ := by
  funext i
  unfold pri_103 iterate_weight_profile_1
  split_ifs <;> first | omega | simp

private theorem prime_profile_pairing_smul_1 (c d : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    pri_101 p (c • γ) (d • γ') = (c : ℝ) * d * pri_101 p γ γ' := by
  unfold pri_101
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem cone_form_smul (c : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    summable_on_cone_of_polynomial_bound p (c • γ) (c • γ') = (c : ℝ) ^ 2 * summable_on_cone_of_polynomial_bound p γ γ' := by
  unfold summable_on_cone_of_polynomial_bound
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem cone_form_zero : summable_on_cone_of_polynomial_bound p 0 0 = 0 := by
  unfold summable_on_cone_of_polynomial_bound
  simp

private theorem prime_profile_pairing_nonneg_1 (γ γ' : ℝ → ℝ≥0) : 0 ≤ pri_101 p γ γ' :=
  integral_nonneg fun μ => by positivity

private theorem iterate_weight_profile_support {m : ℕ} {d : ℝ≥0} {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ ima_100 p, γ μ = 0) (i : ℕ) :
    ∀ μ ∉ ima_100 p, iterate_weight_profile_1 m d γ i μ = 0 := fun μ hμ => by
  unfold iterate_weight_profile_1
  split_ifs <;> simp [h μ hμ]

private theorem scaled_pairing {n m : ℕ} {γ γ' : ℝ → ℝ≥0} (hγ : bounded_measurable_supported_weight p γ) (hγ' : bounded_measurable_supported_weight p γ') (hm : m < n)
    (d d' : ℝ≥0) : sum_100 p n (iterate_weight_profile_1 m d γ) (iterate_weight_profile_1 m d' γ') = ((m : ℝ) + (d : ℝ) * d') * pri_101 p γ γ' := by
  unfold sum_100
  have hi : ∀ i, pri_101 p (com_125.mat_100 p (iterate_weight_profile_1 m d γ i)) (com_125.mat_100 p (iterate_weight_profile_1 m d' γ' i)) =
      (if i < m then 1 else if i = m then (d : ℝ) * d' else 0) * pri_101 p γ γ' := fun i => by
    rw [tendsto_zero_of_supported (iterate_weight_profile_support hγ.2.2 i), tendsto_zero_of_supported (iterate_weight_profile_support hγ'.2.2 i)]
    unfold iterate_weight_profile_1
    split_ifs
    · ring
    · rw [prime_profile_pairing_smul_1]
    · rw [prime_profile_pairing_zero_2]; ring
  simp_rw [hi]
  rw [← Finset.sum_mul, sum_range_step hm]
  ring

private theorem iterate_weight_profile_pairing {n m : ℕ} {γ γ' : ℝ → ℝ≥0} (hγ : bounded_measurable_supported_weight p γ) (hγ' : bounded_measurable_supported_weight p γ') (hm : m < n)
    (d : ℝ≥0) : subspace_comparison p n (iterate_weight_profile_1 m d γ) (iterate_weight_profile_1 m d γ') = ((m : ℝ) + (d : ℝ) ^ 2) * summable_on_cone_of_polynomial_bound p γ γ' := by
  unfold subspace_comparison
  have hi : ∀ i, summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (iterate_weight_profile_1 m d γ i)) (com_125.mat_100 p (iterate_weight_profile_1 m d γ' i)) =
      (if i < m then 1 else if i = m then (d : ℝ) ^ 2 else 0) * summable_on_cone_of_polynomial_bound p γ γ' := fun i => by
    rw [tendsto_zero_of_supported (iterate_weight_profile_support hγ.2.2 i), tendsto_zero_of_supported (iterate_weight_profile_support hγ'.2.2 i)]
    unfold iterate_weight_profile_1
    split_ifs
    · ring
    · rw [cone_form_smul]
    · rw [cone_form_zero]; ring
  simp_rw [hi]
  rw [← Finset.sum_mul, sum_range_step hm]
  ring

def theta_direction_element (S : DerivationEmbeddingInvariance D) (n m : ℕ) (γ : ℝ → ℝ≥0) (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (v : OnePoint (ZMod p)) : W.M.F :=
  projective_residue_weight S n (pri_103 (m + 1) γ) (pri_103 m γ) E₁ E₂ v

def theta_line_value (S : DerivationEmbeddingInvariance D) (n m : ℕ) (ε : ℝ≥0) (γ : ℝ → ℝ≥0) (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  projective_residue_weight S n (ε • pri_103 m γ + (1 - ε) • pri_103 (m + 1) γ) ((1 - ε) • pri_103 m γ + ε • pri_103 (m + 1) γ) E₁ E₂ v

private theorem iterated_profile_comparison (γ : ℝ → ℝ≥0) (v : OnePoint (ZMod p)) :
    theta_direction_element S n m γ E₁ E₂ v = projective_residue_weight S n (iterate_weight_profile_1 m 1 γ) (iterate_weight_profile_1 m 0 γ) E₁ E₂ v := by
  unfold theta_direction_element
  rw [projection_succ_eq_iterate_one, projection_eq_iterate_zero]

private theorem theta_line_value_eq_projection {ε : ℝ≥0} (hε : ε ≤ 1) (γ : ℝ → ℝ≥0) (v : OnePoint (ZMod p)) :
    theta_line_value S n m ε γ E₁ E₂ v = projective_residue_weight S n (iterate_weight_profile_1 m (1 - ε) γ) (iterate_weight_profile_1 m ε γ) E₁ E₂ v := by
  unfold theta_line_value
  rw [iterate_weight_profile_eq_add (add_tsub_cancel_of_le hε), iterate_weight_profile_eq_add (tsub_add_cancel_of_le hε)]

private theorem projective_residue_weight_zero (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) : projective_residue_weight S n 0 0 E₁ E₂ v = 0 := by
  obtain ⟨hL, -, -⟩ := uniformization_projective_transform (p := p) hE v
  unfold projective_residue_weight scaled_pair_sum
  rw [sum_filtration_increments_zero_1 S hL.exists_level_three_translate, sum_filtration_increments_zero_1 S hL.snd, box_zero_eq_top]

theorem theta_line_scale_eq (U : Set ℝ) {ε : ℝ≥0} (hε : ε ≤ 1) (v : OnePoint (ZMod p)) :
    projective_residue_weight S n (interval_weight_sequence U m ε) (scale_weight_1 U m ε) E₁ E₂ v = theta_line_value S n m ε (recursive_weight_bound U) E₁ E₂ v := by
  rw [theta_line_value_eq_projection S hε]
  rfl

theorem theta_direction_add {γ γ' : ℝ → ℝ≥0} (hγ : bounded_measurable_supported_weight p γ) (hγ' : bounded_measurable_supported_weight p γ') (hm : m < n)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) :
    theta_direction_element S n m (γ + γ') E₁ E₂ v = theta_direction_element S n m γ E₁ E₂ v ⊞₂ theta_direction_element S n m γ' E₁ E₂ v := by
  rw [iterated_profile_comparison, iterated_profile_comparison, iterated_profile_comparison, iterate_weight_profile_add, iterate_weight_profile_add]
  exact projective_residue_weight_add S (family_bound_of_lt hγ hm le_rfl) (family_bound_of_lt hγ' hm le_rfl) (family_bound_of_lt hγ hm zero_le)
    (family_bound_of_lt hγ' hm zero_le) hE v

theorem theta_line_add {γ γ' : ℝ → ℝ≥0} (hγ : bounded_measurable_supported_weight p γ) (hγ' : bounded_measurable_supported_weight p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) :
    theta_line_value S n m ε (γ + γ') E₁ E₂ v = theta_line_value S n m ε γ E₁ E₂ v ⊞₂ theta_line_value S n m ε γ' E₁ E₂ v := by
  rw [theta_line_value_eq_projection S hε, theta_line_value_eq_projection S hε, theta_line_value_eq_projection S hε, iterate_weight_profile_add, iterate_weight_profile_add]
  exact projective_residue_weight_add S (family_bound_of_lt hγ hm tsub_le_self) (family_bound_of_lt hγ' hm tsub_le_self) (family_bound_of_lt hγ hm hε)
    (family_bound_of_lt hγ' hm hε) hE v

theorem theta_line_pairing {γ γ' : ℝ → ℝ≥0} (hγ : bounded_measurable_supported_weight p γ) (hγ' : bounded_measurable_supported_weight p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1 - ε) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) :
    matrix_family_bilinear_form (theta_line_value S n m ε γ E₁ E₂ v) (theta_line_value S n m ε γ' E₁ E₂ v) =
      (2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * pri_101 p γ γ' := by
  have congruent_one_pow : ε ≤ 1 := hε.trans tsub_le_self
  rw [theta_line_value_eq_projection S congruent_one_pow, theta_line_value_eq_projection S congruent_one_pow,
    modular_estimate_of_domination S (family_bound_of_lt hγ hm tsub_le_self) (family_bound_of_lt hγ' hm tsub_le_self) (family_bound_of_lt hγ hm congruent_one_pow)
      (family_bound_of_lt hγ' hm congruent_one_pow) (fun i μ _ => iterate_weight_profile_mono hε i μ) (fun i μ _ => iterate_weight_profile_mono hε i μ) hE v,
    scaled_pairing hγ hγ' hm, scaled_pairing hγ hγ' hm]
  ring

theorem theta_line_dist_sq {γ γ' : ℝ → ℝ≥0} (hγ : bounded_measurable_supported_weight p γ) (hγ' : bounded_measurable_supported_weight p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (theta_line_value S n m ε γ E₁ E₂ v) (theta_line_value S n m ε γ' E₁ E₂ v) ^ 2 =
      (2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * summable_on_cone_of_polynomial_bound p γ γ' := by
  rw [theta_line_value_eq_projection S hε, theta_line_value_eq_projection S hε,
    FixedPairDecomposition.residue_distance_sq S (family_bound_of_lt hγ hm tsub_le_self) (family_bound_of_lt hγ hm hε)
      (family_bound_of_lt hγ' hm tsub_le_self) (family_bound_of_lt hγ' hm hε) hE v,
    iterate_weight_profile_pairing hγ hγ' hm, iterate_weight_profile_pairing hγ hγ' hm]
  ring

theorem theta_direction_dist_bound {γ γ' : ℝ → ℝ≥0} (hγ : bounded_measurable_supported_weight p γ) (hγ' : bounded_measurable_supported_weight p γ') (hm : m < n)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (theta_direction_element S n m γ E₁ E₂ v) (theta_direction_element S n m γ' E₁ E₂ v) ^ 2 = (2 * m + 1) * summable_on_cone_of_polynomial_bound p γ γ' := by
  rw [iterated_profile_comparison, iterated_profile_comparison,
    FixedPairDecomposition.residue_distance_sq S (family_bound_of_lt hγ hm le_rfl) (family_bound_of_lt hγ hm zero_le)
      (family_bound_of_lt hγ' hm le_rfl) (family_bound_of_lt hγ' hm zero_le) hE v,
    iterate_weight_profile_pairing hγ hγ' hm, iterate_weight_profile_pairing hγ hγ' hm]
  push_cast
  ring

theorem sum_theta_line_pairing {ι : Type} (t : Finset ι) {γ : ι → ℝ → ℝ≥0} (hγ : ∀ i ∈ t, bounded_measurable_supported_weight p (γ i))
    (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (u : W.M.F) (v : OnePoint (ZMod p)) :
    ∑ i ∈ t, matrix_family_bilinear_form u (theta_line_value S n m ε (γ i) E₁ E₂ v) ≤ matrix_family_bilinear_form u (theta_line_value S n m ε (∑ i ∈ t, γ i) E₁ E₂ v) := by
  classical
  revert hγ
  refine Finset.induction_on t (fun _ => ?_) (fun a s ha ih h => ?_)
  · rw [Finset.sum_empty, Finset.sum_empty, theta_line_value_eq_projection S hε, iterate_weight_profile_zero, iterate_weight_profile_zero, projective_residue_weight_zero S hE v,
      bilinear_form_zero_right]
  · have hs : ∀ i ∈ s, bounded_measurable_supported_weight p (γ i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      theta_line_add S (h a (Finset.mem_insert_self a s)) (bounded_measurable_supported_weight.pol_100 hs) hm hε hE v]
    linarith [ih hs, pairing_box_add_of_opposite u (theta_line_value S n m ε (γ a) E₁ E₂ v) (theta_line_value S n m ε (∑ i ∈ s, γ i) E₁ E₂ v)]

theorem theta_direction_self_nonneg {γ γ' : ℝ → ℝ≥0} (hγ : bounded_measurable_supported_weight p γ) (hγ' : bounded_measurable_supported_weight p γ') (hm : m < n)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (w v : OnePoint (ZMod p)) :
    0 ≤ matrix_family_bilinear_form (theta_direction_element S n m γ E₁ E₂ w) (theta_direction_element S n m γ' E₁ E₂ v) := by
  rw [iterated_profile_comparison, iterated_profile_comparison]
  have hlo_156 : ∀ i, ∀ μ ∈ ima_100 p, iterate_weight_profile_1 m 0 γ i μ ≤ iterate_weight_profile_1 m 1 γ i μ := fun i μ _ => iterate_weight_profile_mono zero_le i μ
  have h_le_6662 : ∀ i, ∀ μ ∈ ima_100 p, iterate_weight_profile_1 m 0 γ' i μ ≤ iterate_weight_profile_1 m 1 γ' i μ := fun i μ _ => iterate_weight_profile_mono zero_le i μ
  by_cases hwv : w = v
  · subst hwv
    rw [modular_estimate_of_domination S (family_bound_of_lt hγ hm le_rfl) (family_bound_of_lt hγ' hm le_rfl) (family_bound_of_lt hγ hm zero_le)
      (family_bound_of_lt hγ' hm zero_le) hlo_156 h_le_6662 hE w, scaled_pairing hγ hγ' hm, scaled_pairing hγ hγ' hm]
    have := prime_profile_pairing_nonneg_1 (p := p) γ γ'
    positivity
  · rw [uniformized_weight_comparison S (family_bound_of_lt hγ hm le_rfl) (family_bound_of_lt hγ' hm le_rfl) (family_bound_of_lt hγ hm zero_le)
      (family_bound_of_lt hγ' hm zero_le) hlo_156 h_le_6662 hE hwv, scaled_pairing hγ hγ' hm, scaled_pairing hγ hγ' hm]
    have := prime_profile_pairing_nonneg_1 (p := p) γ γ'
    positivity

end com_125.Cone

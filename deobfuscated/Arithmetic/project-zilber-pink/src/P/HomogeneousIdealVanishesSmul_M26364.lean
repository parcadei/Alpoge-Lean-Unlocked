module
public import P.ProjectiveResidueFormBound_M04298
public import P.FinsetSumCharacterCongr_M81169
public import P.FinsetSumCharacterCongr_M90102
public import P.TendstoCenteredValueLog_M94543

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeMeasure_15
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

theorem measurable_recursive_weight_bound_1 {U : Set ℝ} (hU : MeasurableSet U) : Measurable (recursive_weight_bound U) :=
  measurable_real_toNNReal.indicator hU

omit [Fact p.Prime] in
theorem weight_le_of_valuation_le {U : Set ℝ} (hUI : U ⊆ ima_100 p) (μ : ℝ) : recursive_weight_bound U μ ≤ (p : ℝ≥0) := by
  by_cases hμ : μ ∈ U
  · have h := (hUI hμ).2
    have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    simp only [recursive_weight_bound, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    push_cast
    linarith
  · simp [recursive_weight_bound, hμ]

omit [Fact p.Prime] in
theorem local_measure_tendsto_zero {U : Set ℝ} (hUI : U ⊆ ima_100 p) : com_125.mat_100 p (recursive_weight_bound U) = recursive_weight_bound U := by
  funext μ
  by_cases h : μ ∈ ima_100 p
  · simp [com_125.mat_100, h]
  · have hμ : μ ∉ U := fun hμ => h (hUI hμ)
    simp [com_125.mat_100, h, recursive_weight_bound, hμ]

theorem smul_apply_le_of_le_one {c : ℝ≥0} (hc : c ≤ 1) (g : ℝ → ℝ≥0) (μ : ℝ) : (c • g) μ ≤ g μ := by
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_left zero_le hc

theorem nonnegative_family_bound_zero_1 : nonnegative_function_family_bound n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩

theorem family_bound_smul_of_le {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) : nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hB i μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hd i μ
  · simp [hz i hi]

theorem nonnegative_family_bound_add_3 {a b : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) : nonnegative_function_family_bound n (a + b) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.add_apply]
    exact add_le_add (hB i μ) (hB' i μ)
  · simp only [Pi.add_apply]
    exact add_le_add (hd i μ) (hd' i μ)
  · simp [hz i hi, hz' i hi]

theorem nonnegative_family_bound_sum_1 {κ : Type} (t : Finset κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ i ∈ t, nonnegative_function_family_bound n (a i)) :
    nonnegative_function_family_bound n (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (nonnegative_family_bound_zero_1 (n := n))
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact nonnegative_family_bound_add_3 (ha i (Finset.mem_insert_self i t)) (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

omit [Fact p.Prime] in
theorem projection_bound_of_measurable {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {j : ℕ} (hj : j ≤ n) :
    nonnegative_function_family_bound n (pri_103 j (recursive_weight_bound U)) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold pri_103
    split_ifs
    · exact measurable_recursive_weight_bound_1 hU
    · exact measurable_const
  · unfold pri_103
    split_ifs
    · exact weight_le_of_valuation_le hUI μ
    · simp
  · unfold pri_103
    split_ifs <;> first | omega | simp
  · unfold pri_103
    simp only [show ¬ i < j by omega, ↓reduceIte]

omit [Fact p.Prime] in
theorem interval_weight_sequence_bound {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n)
    {ε : ℝ≥0} : nonnegative_function_family_bound n (interval_weight_sequence U m ε) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold interval_weight_sequence
    split_ifs
    · exact measurable_recursive_weight_bound_1 hU
    · exact (measurable_recursive_weight_bound_1 hU).const_smul _
    · exact measurable_const
  · unfold interval_weight_sequence
    split_ifs
    · exact weight_le_of_valuation_le hUI μ
    · exact (smul_apply_le_of_le_one tsub_le_self _ μ).trans (weight_le_of_valuation_le hUI μ)
    · simp
  · unfold interval_weight_sequence
    split_ifs <;> first | omega | exact le_rfl | exact smul_apply_le_of_le_one tsub_le_self _ μ | simp
  · unfold interval_weight_sequence
    simp only [show ¬ i < m by omega, show i ≠ m by omega, ↓reduceIte]

omit [Fact p.Prime] in
theorem scale_weight_bound {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n)
    {ε : ℝ≥0} (hε : ε ≤ 1) : nonnegative_function_family_bound n (scale_weight_1 U m ε) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold scale_weight_1
    split_ifs
    · exact measurable_recursive_weight_bound_1 hU
    · exact (measurable_recursive_weight_bound_1 hU).const_smul _
    · exact measurable_const
  · unfold scale_weight_1
    split_ifs
    · exact weight_le_of_valuation_le hUI μ
    · exact (smul_apply_le_of_le_one hε _ μ).trans (weight_le_of_valuation_le hUI μ)
    · simp
  · unfold scale_weight_1
    split_ifs <;> first | omega | exact le_rfl | exact smul_apply_le_of_le_one hε _ μ | simp
  · unfold scale_weight_1
    simp only [show ¬ i < m by omega, show i ≠ m by omega, ↓reduceIte]

theorem scale_weight_le_interval_weight {U : Set ℝ} {m : ℕ} {ε : ℝ≥0} (hε : ε ≤ 1 - ε) (i : ℕ) (μ : ℝ) :
    scale_weight_1 U m ε i μ ≤ interval_weight_sequence U m ε i μ := by
  unfold scale_weight_1 interval_weight_sequence
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
  · exact le_rfl

theorem finset_sum_mem_cone {X σ : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {𝒦 : Set X} (h : AdditivePairingCone 𝒦)
    (s : Finset σ) (u : σ → X) (hu : ∀ i ∈ s, u i ∈ 𝒦) : prime_power_fiber_scaling_finset_sum s u ∈ 𝒦 := by
  unfold prime_power_fiber_scaling_finset_sum
  have key : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦 := by
    intro l
    induction l with
    | nil => exact fun _ => h.zero
    | cons a l ih =>
      intro hl
      exact h.box _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem bilinear_form_le_sum_form {X σ : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (z : X) (s : Finset σ)
    (u : σ → X) : ∑ i ∈ s, matrix_family_bilinear_form z (u i) ≤ matrix_family_bilinear_form z (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  have key : ∀ l : List σ, (l.map fun i => matrix_family_bilinear_form z (u i)).sum ≤ matrix_family_bilinear_form z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      linarith [pairing_box_add_of_opposite z (u a) ((l.map u).foldr (· ⊞₂ ·) 0)]
  rw [← Finset.sum_map_toList]
  exact key _

theorem projective_residue_weight_mem (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : OnePoint (ZMod p)) :
    ∃ ℒ : Set W.M.F, AdditivePairingCone ℒ ∧
      ∀ a c : ℕ → ℝ → ℝ≥0, nonnegative_function_family_bound n a → nonnegative_function_family_bound n c → projective_residue_weight S n a c E₁ E₂ s ∈ ℒ := by
  obtain ⟨ℒ, h_arg_13434, hG, -⟩ := PrimeResidueMeasure_1.exists_common_pairing_cone S (uniformization_projective_transform (p := p) hE s).1
  have hpf : ∀ a : ℕ → ℝ → ℝ≥0, nonnegative_function_family_bound n a → ∀ m, InseparableResidueComparison p (com_125.mat_100 p (a m - a (m + 1))) := by
    intro a ha m
    obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
    refine ⟨⟨((hm m).sub (hm (m + 1))).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩, fun μ hμ => ?_⟩
    · rintro _ ⟨μ, -, rfl⟩
      by_cases h : μ ∈ ima_100 p
      · simp only [com_125.mat_100, Set.indicator_of_mem h]
        exact tsub_le_self.trans (hB m μ)
      · simp [com_125.mat_100, h]
    · simp [com_125.mat_100, hμ]
  refine ⟨ℒ, h_arg_13434, fun a c ha hc => ?_⟩
  simp only [projective_residue_weight, scaled_pair_sum]
  exact h_arg_13434.box _ (finset_sum_mem_cone h_arg_13434 _ _ fun m hm => (hG (hpf a ha m) (Finset.mem_range.1 hm)).1) _
    (finset_sum_mem_cone h_arg_13434 _ _ fun m hm => (hG (hpf c hc m) (Finset.mem_range.1 hm)).2)

theorem projective_residue_weight_smul_1 {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (t : ℝ≥0) (s : OnePoint (ZMod p)) : projective_residue_weight S n (t • a) (t • c) E₁ E₂ s = t • projective_residue_weight S n a c E₁ E₂ s := by
  have hl := (uniformization_projective_transform (p := p) hE s).1
  simp only [projective_residue_weight, scaled_pair_sum]
  rw [sum_filtration_increments_smul S ha t hl.exists_level_three_translate, sum_filtration_increments_smul S hc t hl.snd, smul_metric_cone_box]

theorem projective_residue_weight_zero (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : OnePoint (ZMod p)) : projective_residue_weight S n 0 0 E₁ E₂ s = 0 := by
  have hl := (uniformization_projective_transform (p := p) hE s).1
  simp only [projective_residue_weight, scaled_pair_sum]
  rw [sum_filtration_increments_zero_1 S hl.exists_level_three_translate, sum_filtration_increments_zero_1 S hl.snd, box_zero_eq_top]

theorem sum_projective_weights {κ : Type} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : OnePoint (ZMod p)) (t : Finset κ)
    (w : κ → ℝ≥0) (a c : κ → ℕ → ℝ → ℝ≥0) (ha : ∀ i ∈ t, nonnegative_function_family_bound n (a i)) (hc : ∀ i ∈ t, nonnegative_function_family_bound n (c i)) :
    prime_power_fiber_scaling_finset_sum t (fun i => w i • projective_residue_weight S n (a i) (c i) E₁ E₂ s) =
      projective_residue_weight S n (∑ i ∈ t, w i • a i) (∑ i ∈ t, w i • c i) E₁ E₂ s := by
  classical
  obtain ⟨ℒ, h_arg_13434, hmem⟩ := projective_residue_weight_mem S hE s
  induction t using Finset.induction_on with
  | empty => simp [projective_residue_weight_zero S hE s]
  | insert i t hi ih =>
    have ha' : ∀ j ∈ t, nonnegative_function_family_bound n (a j) := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hc' : ∀ j ∈ t, nonnegative_function_family_bound n (c j) := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have hai := ha i (Finset.mem_insert_self i t)
    have hci := hc i (Finset.mem_insert_self i t)
    rw [PrimeMeasureTheory_1.finite_family_measure_condition.insert_least_update ⟨ℒ, h_arg_13434, fun j hj => h_arg_13434.smul _ _ (hmem _ _ (ha j hj) (hc j hj))⟩ hi,
      ih ha' hc', Finset.sum_insert hi, Finset.sum_insert hi,
      projective_residue_weight_add S (family_bound_smul_of_le hai _) (nonnegative_family_bound_sum_1 t fun j hj => family_bound_smul_of_le (ha' j hj) _)
        (family_bound_smul_of_le hci _) (nonnegative_family_bound_sum_1 t fun j hj => family_bound_smul_of_le (hc' j hj) _) hE s,
      projective_residue_weight_smul_1 S hai hci hE]

theorem rank_bound_of_infinite_field {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M M' : Fin_101.{0} K}
    (φ : M.toint_102.Hom M'.toint_102) (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M') (φ.app Unit A) = Fin_101.eta_100 A) (ξ η : TranscendentalParameter Λ M) :
    TranscendentalParameter.hom φ hφ (ξ ⊞₂ η) = TranscendentalParameter.hom φ hφ ξ ⊞₂ TranscendentalParameter.hom φ hφ η :=
  Mri_100.transfer_binary_sum _ _ _ (IterateGrowthBounds.map_inf_3 φ hφ) ξ η

theorem homogeneous_ideal_vanishes_smul {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M M' : Fin_101.{0} K}
    (φ : M.toint_102.Hom M'.toint_102) (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M') (φ.app Unit A) = Fin_101.eta_100 A) (t : ℝ≥0)
    (ξ : TranscendentalParameter Λ M) : TranscendentalParameter.hom φ hφ (t • ξ) = t • TranscendentalParameter.hom φ hφ ξ :=
  Mri_100.filtration_map_smul_1 _ _ _ t ξ

theorem exists_rank_subobject {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M M' : Fin_101.{0} K}
    (φ : M.toint_102.Hom M'.toint_102) (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M') (φ.app Unit A) = Fin_101.eta_100 A) {σ : Type}
    (s : Finset σ) (u : σ → TranscendentalParameter Λ M) : TranscendentalParameter.hom φ hφ (prime_power_fiber_scaling_finset_sum s u) = prime_power_fiber_scaling_finset_sum s fun i => TranscendentalParameter.hom φ hφ (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  have key : ∀ l : List σ,
      TranscendentalParameter.hom φ hφ ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => TranscendentalParameter.hom φ hφ (u i)).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil => exact Mri_100.order_transfer_zero _ _ _
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [rank_bound_of_infinite_field, ih]
  exact key _

omit [Fact p.Prime] in
theorem local_profile_smul (c : ℝ≥0) (g : ℝ → ℝ≥0) : com_125.mat_100 p (c • g) = c • com_125.mat_100 p g := by
  funext μ
  by_cases h : μ ∈ ima_100 p <;> simp [com_125.mat_100, h]

theorem prime_profile_pairing_smul (c d : ℝ≥0) (g g' : ℝ → ℝ≥0) : pri_101 p (c • g) (d • g') = c * d * pri_101 p g g' := by
  simp only [pri_101, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem pairing_rescale (α β : ℕ → ℝ≥0) (g g' : ℝ → ℝ≥0) :
    sum_100 p n (fun k => α k • g) (fun k => β k • g') =
      (∑ k ∈ Finset.range n, (α k : ℝ) * β k) * pri_101 p (com_125.mat_100 p g) (com_125.mat_100 p g') := by
  simp only [sum_100, local_profile_smul, prime_profile_pairing_smul, Finset.sum_mul]

theorem pairing_scaled_family_sum (a : ℕ → ℝ → ℝ≥0) (β : ℕ → ℝ≥0) (g : ℝ → ℝ≥0) :
    sum_100 p n a (fun k => β k • g) = ∑ k ∈ Finset.range n, (β k : ℝ) * pri_101 p (com_125.mat_100 p (a k)) (com_125.mat_100 p g) := by
  simp only [sum_100, local_profile_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := prime_profile_pairing_smul (p := p) 1 (β k) (com_125.mat_100 p (a k)) (com_125.mat_100 p g)
  simpa using h

theorem pairing_disjoint_eq_zero {U U' : Set ℝ} (h : Disjoint U U') : pri_101 p (recursive_weight_bound U) (recursive_weight_bound U') = 0 := by
  have h0 : ∀ μ, (recursive_weight_bound U μ : ℝ) * recursive_weight_bound U' μ = 0 := by
    intro μ
    by_cases hμ : μ ∈ U
    · have hμ' : μ ∉ U' := Set.disjoint_left.1 h hμ
      simp [recursive_weight_bound, hμ']
    · simp [recursive_weight_bound, hμ]
  simp [pri_101, h0]

omit [Fact p.Prime] in
theorem prime_component_projection_apply (j : ℕ) (g : ℝ → ℝ≥0) :
    pri_103 j g = fun k => (if k < j then (1 : ℝ≥0) else 0) • g := by
  funext k
  unfold pri_103
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem interval_weight_complement_apply (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) :
    interval_weight_sequence U m ε = fun k => (if k < m then (1 : ℝ≥0) else if k = m then 1 - ε else 0) • recursive_weight_bound U := by
  funext k
  unfold interval_weight_sequence
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem interval_weight_sequence_apply (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) :
    scale_weight_1 U m ε = fun k => (if k < m then (1 : ℝ≥0) else if k = m then ε else 0) • recursive_weight_bound U := by
  funext k
  unfold scale_weight_1
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem sum_sum_diagonal_off_diagonal {α : Type} (t : Finset α) (f : α → α → ℝ) (A B : ℝ) (hA : ∀ v ∈ t, f v v = A)
    (hB : ∀ v ∈ t, ∀ w ∈ t, v ≠ w → f v w = B) :
    ∑ v ∈ t, ∑ w ∈ t, f v w = t.card * A + t.card * (t.card - 1) * B := by
  classical
  have h : ∀ v ∈ t, ∑ w ∈ t, f v w = A + (t.card - 1) * B := by
    intro v wed_100
    have h1 : 1 ≤ t.card := Finset.card_pos.2 ⟨v, wed_100⟩
    rw [← Finset.add_sum_erase t _ wed_100, hA v wed_100,
      Finset.sum_congr rfl fun w hw => hB v wed_100 w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm,
      Finset.sum_const, Finset.card_erase_of_mem wed_100, nsmul_eq_mul]
    push_cast [h1]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  ring

end com_125.PrimeMeasure_15

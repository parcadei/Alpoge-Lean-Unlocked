module
public import P.PairedIntegralsEqDiagonal_M44762
public import P.FinsetSumCharacterCongr_M81169
public import P.MeasurableBoundedOne_M20343
public import P.NumberFieldCoordinateConditions_M37555
public import P.ExistsJointModularModel_M32126
public import P.SquareCornerBounds_M41576
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.EventFunctionalMono_M01722
public import P.ExistsRootReflectionMatrix_M22305
public import P.MatrixFamilyPairingComm_M10674
public import P.InvariantFormMemBoundedCone_M35367
public import P.IntegralMulSumSubPowEqZero_M39743

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.LocalResidueMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {n : ℕ}

def prime_scale_bound (p : ℕ) (a : ℕ → ℝ → ℝ≥0) (m : ℕ) : ℝ → ℝ≥0 := com_125.mat_100 p (a m - a (m + 1))

def low (p : ℕ) (a : ℕ → ℝ → ℝ≥0) (m i : ℕ) : ℝ → ℝ≥0 := if i < m + 1 then prime_scale_bound p a m else 0

theorem residue_comparison_of_measurable_bounded {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ≥0} (hB : ∀ μ, f μ ≤ B) : InseparableResidueComparison p (com_125.mat_100 p f) := by
  refine ⟨⟨hf.indicator (show MeasurableSet (ima_100 p) from measurableSet_Ioo), ⟨B, ?_⟩⟩,
    fun μ hμ => Set.indicator_of_notMem hμ f⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ f μ).trans (hB μ)

theorem measurable_bounded_weighted_sum (s : Finset ℕ) {f : ℕ → ℝ → ℝ≥0} (h : ∀ q, measurable_bounded_on_fundamental_interval p (f q)) :
    measurable_bounded_on_fundamental_interval p (∑ q ∈ s, f q) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact measurable_bounded_on_fundamental_interval.const (p := p) 0
  | insert q s hq ih => rw [Finset.sum_insert hq]; exact (h q).add ih

omit [Fact p.Prime] in
theorem sum_group_by_prime_cutoff {a : ℕ → ℝ → ℝ≥0} (hanti : ∀ m μ, a (m + 1) μ ≤ a m μ) (house_zero_2 : ∀ m, n ≤ m → a m = 0)
    {i : ℕ} (hi : i < n) (μ : ℝ) : ∑ m ∈ Finset.range n, low p a m i μ = com_125.mat_100 p (a i) μ := by
  have h_loc_22870 : ∀ m, low p a m i μ = if i ≤ m then com_125.mat_100 p (a m - a (m + 1)) μ else 0 := by
    intro m
    unfold low prime_scale_bound
    by_cases h : i < m + 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
      rfl
  simp only [h_loc_22870]
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ, Pi.sub_apply]
    have hA : Antitone fun m => a m μ := antitone_nat_of_succ_le fun m => hanti m μ
    have step : ∀ N, i ≤ N →
        ∑ m ∈ Finset.range N, (if i ≤ m then a m μ - a (m + 1) μ else 0) = a i μ - a N μ := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base =>
        rw [tsub_self]
        exact Finset.sum_eq_zero fun m hm => if_neg (by simp at hm; omega)
      | succ N hN ih =>
        rw [Finset.sum_range_succ, ih, if_pos hN, tsub_add_tsub_cancel (hA hN) (hA (Nat.le_succ N))]
    rw [step n hi.le, house_zero_2 n le_rfl]
    simp
  · simp only [com_125.mat_100, Set.indicator_of_notMem hμ, ite_self, Finset.sum_const_zero]

theorem bilinear_form_range_sum {𝒦 : Set W.M.F} (h : AdditivePairingCone 𝒦) {u : ℕ → W.M.F} {z : W.M.F} (hz : z ∈ 𝒦) :
    ∀ k, (∀ i < k, u i ∈ 𝒦) →
      prime_power_fiber_scaling_finset_sum (Finset.range k) u ∈ 𝒦 ∧ matrix_family_bilinear_form z (prime_power_fiber_scaling_finset_sum (Finset.range k) u) = ∑ m ∈ Finset.range k, matrix_family_bilinear_form z (u m)
  | 0, _ => by simp [PrimeAverages.sum_character_empty, h.zero, matrix_family_bilinear_form, isi_100]
  | k + 1, hu => by
    obtain ⟨hm, hs⟩ := bilinear_form_range_sum h hz k fun i hi => hu i (by omega)
    rw [PrimeAverages.character_sum_range_succ h hu, Finset.sum_range_succ, h.add _ hm _ (hu k (by omega)) _ hz, hs]
    exact ⟨h.box _ hm _ (hu k (by omega)), rfl⟩

variable {W' : prime_measure_space_2 p}

theorem add_assoc_of_mem_cone {𝒦 : Set W'.M.F} (h : AdditivePairingCone 𝒦) {x y z : W'.M.F} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦)
    (hz : z ∈ 𝒦) : (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have e := PrimeAverages.cone_sum_compatibility h hy hz hx h.zero
  simp only [MetricCone.box_zero_eq_top] at e
  rw [MetricCone.binary_sum_comm x (y ⊞₂ z), e, MetricCone.binary_sum_comm y x]

theorem add_left_comm_1 {𝒦 : Set W'.M.F} (h : AdditivePairingCone 𝒦) {x y r : W'.M.F} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦)
    (hr : r ∈ 𝒦) : x ⊞₂ (y ⊞₂ r) = y ⊞₂ (x ⊞₂ r) := by
  rw [← add_assoc_of_mem_cone h hx hy hr, MetricCone.binary_sum_comm x y, add_assoc_of_mem_cone h hy hx hr]

theorem fold_box_mem {𝒦 : Set W'.M.F} (h : AdditivePairingCone 𝒦) :
    ∀ {l : List W'.M.F}, (∀ x ∈ l, x ∈ 𝒦) → l.foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | x :: l, hl => h.box _ (hl x List.mem_cons_self) _ (fold_box_mem h fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem permutation_invariant_fold {𝒦 : Set W'.M.F} (h : AdditivePairingCone 𝒦) {l₁ l₂ : List W'.M.F} (hp : l₁.Perm l₂) :
    (∀ x ∈ l₁, x ∈ 𝒦) → l₁.foldr (· ⊞₂ ·) 0 = l₂.foldr (· ⊞₂ ·) 0 := by
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  | swap x y l =>
    intro hl
    simp only [List.foldr_cons]
    exact add_left_comm_1 h (hl y (by simp)) (hl x (by simp)) (fold_box_mem h fun z hz => hl z (by simp [hz]))
  | trans p₁ _ ih₁ ih₂ =>
    intro hl
    exact (ih₁ hl).trans (ih₂ fun z hz => hl z (p₁.symm.subset hz))

theorem finset_sum_mem_cone {σ : Type} {𝒦 : Set W'.M.F} (h : AdditivePairingCone 𝒦) {s : Finset σ} {u : σ → W'.M.F}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) : prime_power_fiber_scaling_finset_sum s u ∈ 𝒦 := by
  unfold prime_power_fiber_scaling_finset_sum
  refine fold_box_mem h fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem finset_sum_character_insert {σ : Type} [DecidableEq σ] {𝒦 : Set W'.M.F} (h : AdditivePairingCone 𝒦) {s : Finset σ} {a : σ}
    (ha : a ∉ s) {u : σ → W'.M.F} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : prime_power_fiber_scaling_finset_sum (insert a s) u = u a ⊞₂ prime_power_fiber_scaling_finset_sum s u := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [permutation_invariant_fold h ((Finset.toList_insert ha).map u) fun x hx => ?_]
  · rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)

theorem finset_sum_character_union_1 {σ : Type} [DecidableEq σ] {𝒦 : Set W'.M.F} (h : AdditivePairingCone 𝒦) {s t : Finset σ}
    (hd : Disjoint s t) {u : σ → W'.M.F} (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) : prime_power_fiber_scaling_finset_sum (s ∪ t) u = prime_power_fiber_scaling_finset_sum s u ⊞₂ prime_power_fiber_scaling_finset_sum t u := by
  induction s using Finset.induction_on with
  | empty => simp [PrimeAverages.sum_character_empty]
  | insert a s ha ih =>
    have hat : a ∉ t := Finset.disjoint_left.1 hd (Finset.mem_insert_self a s)
    have hd' : Disjoint s t := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hd
    have hs : ∀ i ∈ s ∪ t, u i ∈ 𝒦 := fun i hi =>
      hu i (Finset.mem_union.2 ((Finset.mem_union.1 hi).imp_left (Finset.mem_insert_of_mem)))
    rw [Finset.insert_union, finset_sum_character_insert h (by simp [ha, hat]) fun i hi => hu i (by rwa [Finset.insert_union]),
      ih hd' hs, finset_sum_character_insert h ha fun i hi => hu i (Finset.mem_union_left _ hi)]
    exact (add_assoc_of_mem_cone h (hu a (by simp)) (finset_sum_mem_cone h fun i hi => hs i (Finset.mem_union_left _ hi))
      (finset_sum_mem_cone h fun i hi => hs i (Finset.mem_union_right _ hi))).symm

theorem sum_character_product {σ τ : Type} [DecidableEq σ] [DecidableEq τ] {𝒦 : Set W'.M.F} (h : AdditivePairingCone 𝒦)
    (s : Finset σ) (t : Finset τ) {u : σ × τ → W'.M.F} (hu : ∀ q, u q ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum (s ×ˢ t) u = prime_power_fiber_scaling_finset_sum s fun α => prime_power_fiber_scaling_finset_sum t fun β => u (α, β) := by
  induction s using Finset.induction_on with
  | empty => simp [PrimeAverages.sum_character_empty]
  | insert a s ha ih =>
    let f : τ ↪ σ × τ := ⟨fun b => (a, b), fun b b' e => (Prod.mk.inj e).2⟩
    have hf : ∀ b, f b = (a, b) := fun _ => rfl
    have h_loc_4613 : insert a s ×ˢ t = t.map f ∪ s ×ˢ t := by
      ext ⟨x, y⟩
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_union, Finset.mem_map, hf, Prod.mk.injEq]
      aesop
    have hd : Disjoint (t.map f) (s ×ˢ t) := by
      rw [Finset.disjoint_left]
      rintro q hq hq'
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hq
      exact ha (Finset.mem_product.1 hq').1
    rw [h_loc_4613, finset_sum_character_union_1 h hd fun q _ => hu q, PrimeAverages.sum_character_map h f fun i _ => hu (f i), ih,
      finset_sum_character_insert h ha fun α _ => finset_sum_mem_cone h fun β _ => hu (α, β)]
    rfl

end com_125.Cone.LocalResidueMeasures

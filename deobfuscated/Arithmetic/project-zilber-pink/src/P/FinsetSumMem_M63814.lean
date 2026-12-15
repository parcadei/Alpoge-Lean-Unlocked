module
public import P.ConeOfNonnegativeFamily_M90789
public import P.CoeIntervalIncrement_M46939
public import P.FinsetSumCharacterCongr_M50030

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.Order
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 PrimeLocalAnalysis.PrimeIndexedMeasures

section Flat
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {𝒦 : Set X}

theorem finset_sum_mem (h : AdditivePairingCone 𝒦) {σ : Type} {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum s u ∈ 𝒦 := by
  have key : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦 := by
    intro l
    induction l with
    | nil => intro _; exact h.zero
    | cons x l ih =>
      intro hl
      exact h.box _ (hl x (List.mem_cons_self ..)) _ (ih fun i hi => hl i (List.mem_cons_of_mem _ hi))
  exact key s.toList fun i hi => hu i (Finset.mem_toList.1 hi)

theorem sum_character_range_succ (h : AdditivePairingCone 𝒦) {g : ℕ → X} (n : ℕ) (hg : ∀ i, i ≤ n → g i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) g = g 0 ⊞₂ prime_power_fiber_scaling_finset_sum (Finset.range n) fun m => g (m + 1) := by
  induction n with
  | zero => simp [prime_power_fiber_scaling_finset_sum]
  | succ n ih =>
    have hB : prime_power_fiber_scaling_finset_sum (Finset.range n) (fun m => g (m + 1)) ∈ 𝒦 :=
      finset_sum_mem h fun i hi => hg _ (by simp at hi; omega)
    have h0 := hg 0 (by omega)
    have hn := hg (n + 1) le_rfl
    rw [Finset.range_add_one, uniformized_polar_family_bound h (by simp) fun i hi => hg i (by simp at hi; omega),
      ih fun i hi => hg i (by omega), Finset.range_add_one,
      uniformized_polar_family_bound h (by simp) fun i hi => hg _ (by simp at hi; omega), ← h.indep_pair_reassoc hn h0 hB, binary_sum_comm (g (n + 1)) (g 0),
      h.indep_pair_reassoc h0 hn hB]

theorem finset_sum_comm (h : AdditivePairingCone 𝒦) {ι κ : Type} [DecidableEq ι] (s : Finset ι) (t : Finset κ)
    {f : ι → κ → X} (hf : ∀ i ∈ s, ∀ j ∈ t, f i j ∈ 𝒦) :
    (prime_power_fiber_scaling_finset_sum s fun i => prime_power_fiber_scaling_finset_sum t (f i)) = prime_power_fiber_scaling_finset_sum t fun j => prime_power_fiber_scaling_finset_sum s fun i => f i j := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prime_power_fiber_scaling_finset_sum, Finset.toList_empty, List.map_nil, List.foldr_nil]
    exact (PrimeIndexedMeasures.finset_sum_character_zero fun _ _ => rfl).symm
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, ∀ j ∈ t, f i j ∈ 𝒦 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    rw [uniformized_polar_family_bound h ha fun i hi => finset_sum_mem h fun j hj => hf i hi j hj, ih hf',
      PrimeIndexedMeasures.pair_finset_sum h ha' fun j hj => finset_sum_mem h fun i hi => hf' i hi j hj]
    exact PrimeLocalAnalysis.finset_sum_character_congr_1 fun j hj => (uniformized_polar_family_bound h ha fun i hi => hf i hi j hj).symm

end Flat

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}

theorem normalized_action_comparison_1 {A B : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 A B)) :
    ∃ ℒ : Set W.M.F, AdditivePairingCone ℒ ∧ (∀ x, Cone (S.exists_finite_bihomogeneous_relations n A) x → x ∈ ℒ) ∧ ∀ x, Cone (S.exists_finite_bihomogeneous_relations n B) x → x ∈ ℒ := by
  obtain ⟨ℒ, h_arg_13434, hmem, -⟩ := S.exists_additive_pairing_cone_2 (siegel_uniformization_1.uniform_pair_to_vector h)
  exact ⟨ℒ, h_arg_13434, fun x hx => hmem 0 x hx, fun x hx => hmem 1 x hx⟩

theorem homogeneous_circuit_comparison {κ : ZMod (p ^ n)} {x x' y y' : ReductionCompatible W n} (hx : ∀ E, siegel_uniformization_1 E → Cone (S.exists_finite_bihomogeneous_relations n E) (x E))
    (hx' : ∀ E, siegel_uniformization_1 E → Cone (S.exists_finite_bihomogeneous_relations n E) (x' E)) (hy : ∀ E, siegel_uniformization_1 E → Cone (S.exists_finite_bihomogeneous_relations n E) (y E))
    (hy' : ∀ E, siegel_uniformization_1 E → Cone (S.exists_finite_bihomogeneous_relations n E) (y' E)) (h : PrimeResidueMeasures.HomogeneousMonomialCircuit κ x y) (h' : PrimeResidueMeasures.HomogeneousMonomialCircuit κ x' y') :
    PrimeResidueMeasures.HomogeneousMonomialCircuit κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := by
  intro E E' hE
  have hK := PrimeResidueMeasures.uniformization_shear_1 hE κ
  obtain ⟨ℒ, h_arg_13434, h₁, h₂⟩ := normalized_action_comparison_1 S hK
  obtain ⟨ℒ', h_arg_4608, h₁', h₂'⟩ := normalized_action_comparison_1 S hE
  have hA := hK.exists_level_three_translate
  have hB := hE.exists_level_three_translate
  have hC := hE.snd
  simp only
  rw [PrimeIndexedMeasures.AdditivePairingCone.cone_add_add_swap h_arg_13434 (h₁ _ (hx _ hA)) (h₁ _ (hx' _ hA)) (h₂ _ (hy _ hC)) (h₂ _ (hy' _ hC)), h E E' hE, h' E E' hE,
    PrimeIndexedMeasures.AdditivePairingCone.cone_add_add_swap h_arg_4608 (h₁' _ (hx _ hB)) (h₂' _ (hy _ hC)) (h₁' _ (hx' _ hB)) (h₂' _ (hy' _ hC))]

theorem cone_family_estimate {κ : ZMod (p ^ n)} {ι : Type} [DecidableEq ι] (s : Finset ι) {x y : ι → ReductionCompatible W n}
    (hx : ∀ i ∈ s, ∀ E, siegel_uniformization_1 E → Cone (S.exists_finite_bihomogeneous_relations n E) (x i E)) (hy : ∀ i ∈ s, ∀ E, siegel_uniformization_1 E → Cone (S.exists_finite_bihomogeneous_relations n E) (y i E))
    (h : ∀ i ∈ s, PrimeResidueMeasures.HomogeneousMonomialCircuit κ (x i) (y i)) :
    PrimeResidueMeasures.HomogeneousMonomialCircuit κ (fun E => prime_power_fiber_scaling_finset_sum s fun i => x i E) fun E => prime_power_fiber_scaling_finset_sum s fun i => y i E := by
  induction s using Finset.induction_on with
  | empty => intro E E' _; simp [prime_power_fiber_scaling_finset_sum]
  | insert a s ha ih =>
    have hx₁ := fun i (hi : i ∈ s) => hx i (Finset.mem_insert_of_mem hi)
    have hy₁ := fun i (hi : i ∈ s) => hy i (Finset.mem_insert_of_mem hi)
    refine PrimeResidueMeasures.HomogeneousMonomialCircuit.congr (homogeneous_circuit_comparison S (hx a (Finset.mem_insert_self a s)) (fun E hE => finset_sum_mem
      (S.cone_additive_and_bounded hE).1 fun i hi => hx₁ i hi E hE) (hy a (Finset.mem_insert_self a s)) (fun E hE => finset_sum_mem
      (S.cone_additive_and_bounded hE).1 fun i hi => hy₁ i hi E hE) (h a (Finset.mem_insert_self a s))
      (ih hx₁ hy₁ fun i hi => h i (Finset.mem_insert_of_mem hi))) ?_ ?_
    · intro E hE
      exact uniformized_polar_family_bound (S.cone_additive_and_bounded hE).1 ha fun i hi => hx i hi E hE
    · intro E hE
      exact uniformized_polar_family_bound (S.cone_additive_and_bounded hE).1 ha fun i hi => hy i hi E hE

end com_125.Cone.Order

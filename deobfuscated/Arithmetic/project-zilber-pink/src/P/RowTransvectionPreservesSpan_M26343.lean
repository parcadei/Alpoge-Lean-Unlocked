module
public import P.ProjectiveWeightedValue_M69870
public import P.UniformizationRowSum_M01645
public import P.SiegelUniformizationRowAdd_M09271

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)

theorem row_transvection_comm {m : ℕ} (E : σ → characteristic_locus → ZMod m) {i j i' j' : σ} (hi'i : i' ≠ i) (h_arg_8563 : i' ≠ j)
    (h_ne_46 : j' ≠ i) (s χ : ZMod m) :
    row_transvection (row_transvection E i' j' χ) i j s = row_transvection (row_transvection E i j s) i' j' χ := by
  funext α ω
  by_cases hα : α = i
  · subst hα
    simp [row_transvection, Function.update_of_ne hi'i.symm, Function.update_of_ne h_arg_8563.symm, Function.update_of_ne hi'i]
  · by_cases hα' : α = i'
    · subst hα'
      simp [row_transvection, Function.update_of_ne hi'i, Function.update_of_ne h_ne_46]
    · simp [row_transvection, Function.update_of_ne hα, Function.update_of_ne hα']

theorem row_transvection_preserves_span (hb : ∀ α, nonnegative_function_family_bound n (b α)) {i' j' : σ} (hi'j' : i' ≠ j') (h_ne_zero_1195 : b i' = b j')
    (χ : ZMod (p ^ n)) (E : σ → characteristic_locus → ZMod (p ^ n)) (hE : siegel_uniformization_1 fun ω α => E α ω) :
    Cone.homogeneous_mem_span_of_degree_gt S n b (fun ω α => row_transvection E i' j' χ α ω) = Cone.homogeneous_mem_span_of_degree_gt S n b (fun ω α => E α ω) := by
  have key := Cone.witness_update_of_weight_le S hb hi'j' 0 (fun m μ _ => by simp [h_ne_zero_1195]) 1 χ hE
  convert key using 2
  funext ω α
  by_cases hα : α = i'
  · subst hα; simp [row_transvection]
  · simp [row_transvection, Function.update_of_ne hα]

theorem disjoint_transvection_invariance (hb : ∀ α, nonnegative_function_family_bound n (b α)) {i j i' j' : σ} (hij : i ≠ j) (hi'i : i' ≠ i) (h_arg_8563 : i' ≠ j) (h_ne_46 : j' ≠ i)
    (h_ne_53 : j' ≠ j) (hi'j' : i' ≠ j') (h_ne_zero_1195 : b i' = b j') (χ : ZMod (p ^ n)) (E : σ → characteristic_locus → ZMod (p ^ n))
    (hE : siegel_uniformization_1 fun ω α => E α ω) :
    (siegel_uniformization_1 fun ω α => row_transvection E i' j' χ α ω) ∧
      Cone.homogeneous_mem_span_of_degree_gt S n b (fun ω α => row_transvection E i' j' χ α ω) = Cone.homogeneous_mem_span_of_degree_gt S n b (fun ω α => E α ω) ∧
      ∀ s : ℤ, residue_pair_measure_1 S n b (row_transvection E i' j' χ) i j s = residue_pair_measure_1 S n b E i j s := by
  refine ⟨siegel_uniformization_row_add hi'j' hE χ, row_transvection_preserves_span S b hb hi'j' h_ne_zero_1195 χ E hE, fun s => ?_⟩
  unfold residue_pair_measure_1
  rw [row_transvection_comm E hi'i h_arg_8563 h_ne_46]
  exact row_transvection_preserves_span S b hb hi'j' h_ne_zero_1195 χ _ (siegel_uniformization_row_add hij hE _)

theorem disjoint_transvections_invariance (hb : ∀ α, nonnegative_function_family_bound n (b α)) {i j : σ} (hij : i ≠ j) (qs : List (σ × σ × ZMod (p ^ n)))
    (hoff : ∀ q ∈ qs, q.1 ≠ i ∧ q.1 ≠ j ∧ q.2.1 ≠ i ∧ q.2.1 ≠ j) (h_ne_zero_1195 : ∀ q ∈ qs, b q.1 = b q.2.1)
    (hdisj : (qs.flatMap fun q => [q.1, q.2.1]).Nodup) (E : σ → characteristic_locus → ZMod (p ^ n))
    (hE : siegel_uniformization_1 fun ω α => E α ω) :
    let E' := qs.foldr (fun q F => row_transvection F q.1 q.2.1 q.2.2) E
    (siegel_uniformization_1 fun ω α => E' α ω) ∧ Cone.homogeneous_mem_span_of_degree_gt S n b (fun ω α => E' α ω) = Cone.homogeneous_mem_span_of_degree_gt S n b (fun ω α => E α ω) ∧
      ∀ s : ℤ, residue_pair_measure_1 S n b E' i j s = residue_pair_measure_1 S n b E i j s := by
  dsimp only
  induction qs with
  | nil => exact ⟨hE, rfl, fun _ => rfl⟩
  | cons q qs ih =>
    rw [List.flatMap_cons] at hdisj
    have hq : q.1 ≠ q.2.1 := by
      have h1 := (List.nodup_append.1 hdisj).1
      simpa using h1
    obtain ⟨hU, hM, hL⟩ := ih (fun r hr => hoff r (List.mem_cons_of_mem q hr))
      (fun r hr => h_ne_zero_1195 r (List.mem_cons_of_mem q hr)) (List.nodup_append.1 hdisj).2.1
    obtain ⟨h1, h2, h3, h4⟩ := hoff q (List.mem_cons_self ..)
    obtain ⟨hU', hM', hL'⟩ := disjoint_transvection_invariance S b hb hij h1 h2 h3 h4 hq (h_ne_zero_1195 q (List.mem_cons_self ..)) q.2.2 _ hU
    simp only [List.foldr_cons]
    exact ⟨hU', hM'.trans hM, fun s => (hL' s).trans (hL s)⟩

end com_125.Field

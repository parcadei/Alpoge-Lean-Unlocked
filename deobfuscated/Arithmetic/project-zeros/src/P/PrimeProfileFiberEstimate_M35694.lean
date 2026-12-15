module
public import P.SumLeBilinearFormFinsetSum_M68287

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

theorem prime_profile_fiber_estimate (hW : com_125.pri_102) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : Non_100 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → marked_geometric_fiber)
    (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) {Z₁ : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (h_arg_13283 : siegel_uniformization_1 fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : profile_set_condition L B) (s : marked_geometric_fiber) :
    ∃ u : ℕ → marked_geometric_fiber,
      dist (marked_projective_value S L r N ℓ (fun _ => 0) Z s)
          (fiber_measure_vector S L B Z s u ⊞₂ real_place_factor p N (fun _ => (0 : W.M.F)) (s.exists_multiple_of_eigenvalue_mem p)) ^ 2 ≤ prime_measure_bound_2 p r n ∧
      dist (marked_projective_value S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s)
          (fiber_measure_vector S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ real_place_factor p N (fun _ => (0 : W.M.F)) (s.exists_multiple_of_eigenvalue_mem p)) ^ 2 ≤ prime_measure_bound_2 p r n := by
  obtain ⟨u, hu⟩ := measure_bound_of_section S hW hn hp hrp L hN ℓ hℓ hB s
  have int_109 : siegel_uniformization_1 Z := siegel_uniformization_1.exists_level_three_translate (E := Z) (E' := Z₁) h_arg_13283
  have h_le_7113 : siegel_uniformization_1 (fun ω => Z ω + Z₁ ω) := siegel_uniformization_1.exists_level_three_translate (siegel_uniformization_1.siegel_uniformization_add_right_function (E := Z) (E' := Z₁) h_arg_13283 id)
  exact ⟨u, hu Z int_109, hu _ h_le_7113⟩

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

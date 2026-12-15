module
public import P.FamilyBoundSmul_M43210
public import P.ExistsRelationWithNonzeroConstant_M30952
import P.NonnegativeFamilyBoundAdd_M59085
import P.PrimeIdealExtensionStep_M92068
import P.BoundedAndZeroSmul_M44795
import P.EnergyGapLePerturbedNormSq_M91336
import P.SumCharacterMap_M52599
public import P.FiniteSystemHypotheses_M73987

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : characteristic_locus → σ → ZMod (p ^ n)}

theorem prime_weight_estimate_of_injective (hW : pri_102) {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (hac : ∀ i, ∀ μ ∈ ima_100 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {k : ℕ} (hk : 3 ≤ k) {u : Fin k → ℤ}
    (hu : Function.Injective fun i => (u i : ZMod p))
    (hd : ∀ m, ∀ μ ∈ ima_100 p, a m μ = c m μ ∨ (2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {Δ : Type} {Z : characteristic_locus → Δ} (h_loc_5685 : Indep (exi_114 E₁ E₂) Z) {y : Fin k → W.M.F}
    (hy : ∀ i, bou_100 Z (y i)) (s : ℤ) :
    int_109 p u (fun i => (sum_filtration_increments S n a (fun ω => E₁ ω + (u i : ZMod (p ^ n)) * E₂ ω) ⊞₂ sum_filtration_increments S n c E₂) ⊞₂ y i) s =
      (k : ℝ≥0) • (sum_filtration_increments S n (a - combined_scale_bound k a c) (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) ⊞₂
        sum_filtration_increments S n (c + combined_scale_bound k a c) E₂) ⊞₂ int_109 p u y s := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hinj := ScaledFiltrationCompatibility.fin_three_cast_injective_1 (p := p) hu
  have hcard : (ScaledFiltrationCompatibility.filtration_data_of_injective_cast p u).card = k := ScaledFiltrationCompatibility.card_one_point_triple hu
  have hw : ∀ i, y (Function.invFun (fun i => ScaledFiltrationCompatibility.prime_ideal_extension_step p (u i)) (ScaledFiltrationCompatibility.prime_ideal_extension_step p (u i))) = y i :=
    fun i => by simp only [Function.leftInverse_invFun hinj i]
  have hint : ∀ m, ∀ μ ∈ ima_100 p, a (m + 1) μ ≤ c m μ := fun m μ hμ => (hac m μ hμ).2
  rw [ScaledFiltrationCompatibility.periodic_family_of_injective_residues (w := fun v => projective_residue_weight S n a c E₁ E₂ v ⊞₂
    y (Function.invFun (fun i => ScaledFiltrationCompatibility.prime_ideal_extension_step p (u i)) v)) (fun i => by rw [hw i, filtration_increments_extension S ha hc hint hE]) s]
  have hk' : 3 ≤ (ScaledFiltrationCompatibility.filtration_data_of_injective_cast p u).card := by rw [hcard]; exact hk
  have hd' : ∀ m, ∀ μ ∈ ima_100 p, a m μ = c m μ ∨
      (2 * μ / (ScaledFiltrationCompatibility.filtration_data_of_injective_cast p u).card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) := by
    rw [hcard]; exact hd
  have hyw : ∀ v ∈ ScaledFiltrationCompatibility.filtration_data_of_injective_cast p u, bou_100 Z (y (Function.invFun (fun i => ScaledFiltrationCompatibility.prime_ideal_extension_step p (u i)) v)) := by
    intro v wed_100
    simp only [ScaledFiltrationCompatibility.filtration_data_of_injective_cast, Finset.mem_image, Finset.mem_univ, true_and] at wed_100
    obtain ⟨i, rfl⟩ := wed_100
    rw [hw i]
    exact hy i
  have hcs := weight_comparison_of_disjunction S hW ha hc hac hk' hd' hE h_loc_5685 hyw (ScaledFiltrationCompatibility.prime_ideal_extension_step p s)
  obtain ⟨ha', hc', hi'⟩ := integral_comparison_of_local_alternatives (N := ScaledFiltrationCompatibility.filtration_data_of_injective_cast p u) hW ha hc hac hk' hd'
  rw [hcard] at hcs ha' hc' hi'
  rw [hcs, ← ScaledFiltrationCompatibility.periodic_family_of_injective_residues (w := fun v => y (Function.invFun (fun i => ScaledFiltrationCompatibility.prime_ideal_extension_step p (u i)) v)) hw s]
  congr 2
  unfold projective_residue_weight scaled_pair_sum
  rw [filtration_eq_sum_increments S (a - _), filtration_eq_sum_increments S (c + _)]
  change projective_residue_weight S n (fun m => com_125.mat_100 p (a m - combined_scale_bound k a c m)) (fun m => com_125.mat_100 p (c m + combined_scale_bound k a c m))
    E₁ E₂ (ScaledFiltrationCompatibility.prime_ideal_extension_step p s) = _
  rw [filtration_increments_extension S ha' hc' (fun m μ hμ => (hi' m μ hμ).2) hE s, filtration_eq_sum_increments S (a - _), filtration_eq_sum_increments S (c + _)]
  rfl

theorem prime_family_estimate_of_injective (hW : pri_102) (hA : ∀ β, nonnegative_function_family_bound n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ ima_100 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) {k : ℕ} (hk : 3 ≤ k) {u : Fin k → ℤ}
    (hu : Function.Injective fun i => (u i : ZMod p))
    (hd : ∀ m, ∀ μ ∈ ima_100 p, A α m μ = A γ m μ ∨ (2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hF : siegel_uniformization_1 F) {Δ : Type} {Z : characteristic_locus → Δ} (h_loc_5685 : Indep F Z) {y : Fin k → W.M.F} (hy : ∀ i, bou_100 Z (y i)) (s : ℤ) :
    int_109 p u (fun i => homogeneous_mem_span_of_degree_gt S n A (fun ω => Function.update (F ω) α (F ω α + (u i : ZMod (p ^ n)) * F ω γ)) ⊞₂ y i) s =
      (k : ℝ≥0) • homogeneous_mem_span_of_degree_gt S n (Function.update (Function.update A α (A α - combined_scale_bound k (A α) (A γ))) γ
          (A γ + combined_scale_bound k (A α) (A γ))) (fun ω => Function.update (F ω) α (F ω α + (s : ZMod (p ^ n)) * F ω γ)) ⊞₂
        int_109 p u y s := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hinj := ScaledFiltrationCompatibility.fin_three_cast_injective_1 (p := p) hu
  have hcard : (ScaledFiltrationCompatibility.filtration_data_of_injective_cast p u).card = k := ScaledFiltrationCompatibility.card_one_point_triple hu
  have hw : ∀ i, y (Function.invFun (fun i => ScaledFiltrationCompatibility.prime_ideal_extension_step p (u i)) (ScaledFiltrationCompatibility.prime_ideal_extension_step p (u i))) = y i :=
    fun i => by simp only [Function.leftInverse_invFun hinj i]
  have hint : ∀ m, ∀ μ ∈ ima_100 p, A α (m + 1) μ ≤ A γ m μ := fun m μ hμ => (hac m μ hμ).2
  rw [ScaledFiltrationCompatibility.periodic_family_of_injective_residues (w := fun v => homogeneous_mem_span_of_degree_gt S n A (fun ω => Function.update (F ω) α
      (projective_linear_combination (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y (Function.invFun (fun i => ScaledFiltrationCompatibility.prime_ideal_extension_step p (u i)) v))
    (fun i => by rw [hw i, homogeneous_coordinate_translation S hA hF hαγ hint]) s]
  have hk' : 3 ≤ (ScaledFiltrationCompatibility.filtration_data_of_injective_cast p u).card := by rw [hcard]; exact hk
  have hd' : ∀ m, ∀ μ ∈ ima_100 p, A α m μ = A γ m μ ∨
      (2 * μ / (ScaledFiltrationCompatibility.filtration_data_of_injective_cast p u).card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ) := by
    rw [hcard]; exact hd
  have hyw : ∀ v ∈ ScaledFiltrationCompatibility.filtration_data_of_injective_cast p u, bou_100 Z (y (Function.invFun (fun i => ScaledFiltrationCompatibility.prime_ideal_extension_step p (u i)) v)) := by
    intro v wed_100
    simp only [ScaledFiltrationCompatibility.filtration_data_of_injective_cast, Finset.mem_image, Finset.mem_univ, true_and] at wed_100
    obtain ⟨i, rfl⟩ := wed_100
    rw [hw i]
    exact hy i
  have hN : ∀ v ∈ ScaledFiltrationCompatibility.filtration_data_of_injective_cast p u, v ≠ OnePoint.infty := by
    intro v wed_100
    simp only [ScaledFiltrationCompatibility.filtration_data_of_injective_cast, Finset.mem_image, Finset.mem_univ, true_and] at wed_100
    obtain ⟨i, rfl⟩ := wed_100
    exact OnePoint.coe_ne_infty _
  obtain ⟨ha', hc', hi'⟩ := integral_comparison_of_local_alternatives (N := ScaledFiltrationCompatibility.filtration_data_of_injective_cast p u) hW (hA α) (hA γ) hac hk' hd'
  rw [projective_profile_separation_bound S hW hA hαγ hac hk' hd' hN hF h_loc_5685 hyw (s : ZMod p),
    ← ScaledFiltrationCompatibility.periodic_family_of_injective_residues (w := fun v => y (Function.invFun (fun i => ScaledFiltrationCompatibility.prime_ideal_extension_step p (u i)) v)) hw s]
  rw [hcard] at ha' hc' hi'
  rw [hcard]
  have hB := updated_family_nonnegative (a' := A α - combined_scale_bound k (A α) (A γ))
    (c' := A γ + combined_scale_bound k (A α) (A γ)) hA hαγ ha' hc'
  congr 2
  rw [homogeneous_span_update_ne S hαγ _ _ (fun ω => Function.update (F ω) α
      (projective_linear_combination (fun ω' => F ω' α) (fun ω' => F ω' γ) ((s : ZMod p) : OnePoint (ZMod p)) ω)),
    homogeneous_span_update_ne S hαγ _ _ (fun ω => Function.update (F ω) α (F ω α + (s : ZMod (p ^ n)) * F ω γ)),
    homogeneous_coordinate_translation S hB hF hαγ (fun m μ hμ => by simpa [Function.update_of_ne hαγ] using (hi' m μ hμ).2) s]

end com_125.Cone

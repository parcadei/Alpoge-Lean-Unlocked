module

public import P.ExistsLargeMeasureExponent_M39426
public import P.QuadraticScaleErrorBound_M30458

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasureSums_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem norm_le_norm_add_dist {w : com_125.FlatUltrafilterModel} (x y : w.A.M.F) : isi_100 x ≤ isi_100 y + dist x y := by
  show dist x 0 ≤ dist y 0 + dist x y
  linarith [dist_triangle x y 0]

theorem local_comp {Γ Δ : Type} {Z : characteristic_locus → Γ} (h : Loc Z) (f : Γ → Δ) : Loc fun o => f (Z o) := by
  obtain ⟨I, hI⟩ := h
  refine ⟨I, ?_⟩
  intro x y hxy
  exact congrArg f (hI hxy)

theorem observable_relation_comp_1 {Γ Δ : Type} (Z : characteristic_locus → Γ) (f : Γ → Δ) : observable_relation (fun o => f (Z o)) Z :=
  fun o o' h => by simp only [h]

theorem bounded_parameter_smul_comp {w : com_125.FlatUltrafilterModel} {Γ Δ : Type} {Z : characteristic_locus → Γ} (h : Loc Z) (f : Γ → Δ) (t : ℝ≥0) :
    bou_100 Z (t • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => f (Z o)) :=
  (box_cone_and_is_closed_of_bounded_parameters Z).1.smul t _ (bou_100.mono (bounded_parameter_set_of_loc (local_comp h f)) (observable_relation_comp_1 Z f))

theorem weighted_endpoint_sum_bound {k : ℕ} (δ n : Fin (k + 1) → ℝ) {σ' ε T lo : ℝ} (hσ : 0 ≤ σ') (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (hle_130 : 0 ≤ lo) (hlo : 4 * lo ≤ k * σ') (h1 : ∀ u : Fin k, δ u.castSucc = 1 + 3 * σ' * ε)
    (h2 : δ (Fin.last k) = 1 + 4 * lo * ε) (hn1 : ∀ u : Fin k, n u.castSucc ≤ δ u.castSucc + 2 * σ' * T)
    (hn2 : n (Fin.last k) ≤ δ (Fin.last k) + 2 * lo * T) :
    ∑ u, δ u ≤ ((k + 1 : ℕ) : ℝ) + 4 * k * σ' * ε ∧ ∑ u, n u ≤ ∑ u, δ u + 3 * k * σ' * T := by
  have h_loc_8447 : ∑ u, δ u = k * (1 + 3 * σ' * ε) + (1 + 4 * lo * ε) := by
    rw [Fin.sum_univ_castSucc, h2]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have en : ∑ u, n u ≤ ∑ u : Fin k, (δ u.castSucc + 2 * σ' * T) + (δ (Fin.last k) + 2 * lo * T) := by
    rw [Fin.sum_univ_castSucc]
    exact add_le_add (Finset.sum_le_sum fun u _ => hn1 u) hn2
  have h_loc_10138 : ∑ u : Fin k, (δ u.castSucc + 2 * σ' * T) = k * (1 + 3 * σ' * ε) + k * (2 * σ' * T) := by
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h_le_3204 : 4 * lo * ε ≤ k * σ' * ε := mul_le_mul_of_nonneg_right hlo hε
  have h_le_851 : 2 * lo * T ≤ k * σ' * T := by nlinarith
  push_cast
  constructor
  · rw [h_loc_8447]; nlinarith
  · rw [h_loc_10138, h2] at en
    rw [h_loc_8447]
    nlinarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasureSums_1

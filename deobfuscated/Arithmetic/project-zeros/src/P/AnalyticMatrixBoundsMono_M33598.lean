module

public import P.SquareCornerBounds_M08298
public import P.AnalyticMatrixBoundsMono_M00916
import P.SeparatedScaleBounds_M23067
import P.CardPiZmod_M77798

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteIndexData

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

theorem analytic_matrix_bounds_mono_1 {Γ : Type} [Fintype Γ] {y : Inv_100 w Γ} {S S' Λ e : ℝ} (h : dist_le_of_observable_family_close y S Λ e) (hΛ : 0 ≤ Λ)
    (hS : S ≤ S') : dist_le_of_observable_family_close y S' Λ e := by
  intro X X' hX hX' τ h0 h1 hpr
  refine (h X X' hX hX' τ h0 h1 hpr).trans ?_
  unfold int_to_lex_product
  gcongr

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem analytic_matrix_bounds_corner_lift {θ : ℝ≥0} (hθ : θ ≤ 1) {y : Inv_100 w (∀ α, ZMod (q α))} {S Λ e : ℝ} (h : dist_le_of_observable_family_close y S Λ e)
    (hq : ∑ α, Real.log (q α) ≤ S) (hq' : ∑ α, Real.log (q' α) ≤ S) :
    dist_le_of_observable_family_close (square_corner_bounds_lift θ q' y) S (Λ + 20) e := by
  have eva_108 : ∀ (r : σ → ℕ) [∀ α, NeZero (r α)], ∀ α ∈ Finset.univ, ((r α : ℕ) : ℝ) ≠ 0 :=
    fun r _ α _ => Nat.cast_ne_zero.2 (NeZero.ne (r α))
  have hc : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ S := by
    rw [FiniteResidueWeights_1.card_pi_zmod, Real.log_prod (eva_108 q)]
    exact hq
  have hc' : Real.log (Fintype.card (∀ α, ZMod (q' α))) ≤ S := by
    rw [FiniteResidueWeights_1.card_pi_zmod, Real.log_prod (eva_108 q')]
    exact hq'
  have hpre : extend_product_family θ q' y = square_corner_bounds_map θ Prod.snd
      (exi_108 (fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => combine_residue_families_1 a.1 a.2)
        (FiniteResidueWeights_1.combine_coordinates_pair_uniform q') y) := rfl
  have h1 : dist_le_of_observable_family_close (extend_product_family θ q' y) S (Λ + 2 * θ) e := by
    rw [hpre]
    exact analytic_matrix_bounds_corner θ Prod.snd hc' (analytic_matrix_bounds_map_1 _ h)
  have h2 : dist_le_of_observable_family_close (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_product_family θ q' y)) S
      (Λ + 2 * θ + 2 * (2 : ℝ≥0) + 2 * (2 : ℝ≥0)) e :=
    analytic_bounds_projection 2 (analytic_matrix_bounds_corner 2 Prod.snd hc' (analytic_matrix_bounds_corner 2 Prod.fst hc h1))
  refine analytic_matrix_bounds_mono (analytic_matrix_bounds_push h2) ?_ le_rfl
  have h_le_5931 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  push_cast
  linarith

end ExtendedRiemannHypothesis_1.FiniteIndexData

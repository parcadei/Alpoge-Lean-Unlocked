module

public import P.NormalizedMomentBounds_M89833
public import P.ExistsUniformAdjointResidualBound_M84161
import P.Tower_M05596
import P.LieFactorOfResidueMeasure_M70276
import P.TransferOfAlgebraicIndependentImages_M57946

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ}

private theorem residue_measure_condition_2.mono {j a a' c c' : ℕ} (h : residue_measure_condition_2 d n C₀ j a c) (ha : a' ≤ a)
    (hc : c ≤ c') : residue_measure_condition_2 d n C₀ j a' c' := by
  filter_upwards [h, eventually_pos_and_antitone, eventually_le_scale_parameter 1] with s h he hl 𝒮 V hV hs
  obtain ⟨y, hy, hL⟩ := h 𝒮 V hV hs
  refine ⟨y, hy.mono le_rfl (pow_le_pow_right₀ hl hc), ?_⟩
  unfold CompatibleReductionLift at hL ⊢
  exact hL.mono (he.2.1 ha) fun p hp E hE => (hp E hE).trans (he.2.1 ha)
private theorem triple_place_condition.mono {j a c c' : ℕ} (h : triple_place_condition d n C₀ j a c) (hc : c ≤ c') :
    triple_place_condition d n C₀ j a c' := by
  filter_upwards [h, eventually_le_scale_parameter 1] with s h hl 𝒮
  obtain ⟨l, y, hy, hm⟩ := h 𝒮
  exact ⟨l, y, hy.mono le_rfl (pow_le_pow_right₀ hl hc), hm⟩
private theorem modular_measure_estimate.mono {C₁ : ℝ} {j a c c' : ℕ} (h : modular_measure_estimate d n C₀ C₁ j a c)
    (hc : c ≤ c') : modular_measure_estimate d n C₀ C₁ j a c' := by
  filter_upwards [h, eventually_le_scale_parameter 1] with s h hl 𝒮 z hz hzJ L hL
  obtain ⟨y, hy, hl'⟩ := h 𝒮 z hz hzJ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [pow_le_pow_right₀ hl hc]), hl'⟩
private theorem residue_measure_at_coordinate (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀) :
    ∀ j ≤ n, ∀ a, ∃ c, residue_measure_condition_2 d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, residue_measure_base hA h₀ a⟩
  | succ j ih =>
    intro hj a
    obtain ⟨a₅, h₅⟩ := residue_measure_succ_of_coprime_sum hA h₀ hj a
    obtain ⟨a₄, h₄⟩ := residue_measure_of_triple_place hA h₀ hj a₅
    obtain ⟨a₃, h₃⟩ := triple_place_of_lie_factor hA h₀ hj a₄
    obtain ⟨a₂, h₂⟩ := lie_factor_of_residue_measure hA h₀ hj a₃
    obtain ⟨c₂, t₂⟩ := ih (by omega) a₂
    obtain ⟨c₄, t₄⟩ := ih (by omega) a₄
    obtain ⟨C₂, e₂⟩ := h₂ c₂
    obtain ⟨C₃, e₃⟩ := h₃ C₂
    obtain ⟨C₄, e₄⟩ := h₄ (max C₃ c₄)
    exact (h₅ C₄).imp fun _ e =>
      e (e₄ ((e₃ (e₂ t₂)).mono (le_max_left _ _)) (t₄.mono le_rfl (le_max_right _ _)))
private theorem modular_measure_at_shifted_coordinate (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) :
    ∀ j ≤ n, ∀ a, ∃ c, modular_measure_estimate d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, modular_measure_estimate_zero hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a
    obtain ⟨b, h⟩ := modular_measure_estimate_step hA h₀ C₁ hj a
    obtain ⟨c₁, t₁⟩ := residue_measure_at_coordinate hA h₀ (j + 1) hj b
    obtain ⟨c₂, t₂⟩ := ih (by omega) b
    exact (h (max c₁ c₂)).imp fun _ e =>
      e (t₁.mono le_rfl (le_max_left _ _)) (t₂.mono (le_max_right _ _))
private theorem siegel_family_uniform_bound (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) :
    ∃ c : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ j : Fin n,
    ∀ (𝒮 : Inv_100 A n C₀ s) (z : ℝ), 10 * s.FinitePlacePairing n C₀ ≤ z → z ≤ C₁ * s.J →
      siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.eval_append_rename_right 5)
        (s.finsum_over_fiber_eq_base_add_ite * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => modular_measure_at_shifted_coordinate hA h₀ C₁ (j + 1) j.2 5
  exact ⟨_, Filter.eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩
end Ari_102.PrimeLocalAnalysis

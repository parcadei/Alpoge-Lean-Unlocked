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

private theorem eventually_eval_append_le {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in valuation_bound_of_canonical_data,
    s.eval_append_rename_right a ≤ s.eval_append_rename_right a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [eventually_pos_and_antitone, eventually_scale_bounds] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

private theorem residue_measure_condition_2.mono {j a a' c c' : ℕ} (h : residue_measure_condition_2 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') : residue_measure_condition_2 d n C₀ j a' c' := by
  filter_upwards [h, eventually_eval_append_le ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

private theorem triple_place_condition.mono {j a c c' : ℕ} (h : triple_place_condition d n C₀ j a c) (hc : c ≤ c') : triple_place_condition d n C₀ j a c' := by
  filter_upwards [h, eventually_eval_append_le (le_refl a) hc] with s H m 𝒮
  obtain ⟨l, y, hy, hl⟩ := H 𝒮
  exact ⟨l, y, hy.mono le_rfl m.2, hl⟩

private theorem modular_measure_estimate.mono {C₁ : ℝ} {j a c c' : ℕ} (h : modular_measure_estimate d n C₀ C₁ j a c) (hc : c ≤ c') : modular_measure_estimate d n C₀ C₁ j a c' := by
  filter_upwards [h, eventually_eval_append_le (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

private theorem residue_measure_at_coordinate (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀) : ∀ j ≤ n, ∀ a, ∃ c, residue_measure_condition_2 d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, residue_measure_base hA h₀ a⟩
  | succ j ih =>
    intro hj a₅
    obtain ⟨a₄, h₅⟩ := residue_measure_succ_of_coprime_sum hA h₀ hj a₅
    obtain ⟨a₃, h₄⟩ := residue_measure_of_triple_place hA h₀ hj a₄
    obtain ⟨a₂, h₃⟩ := triple_place_of_lie_factor hA h₀ hj a₃
    obtain ⟨a₁, h₂⟩ := lie_factor_of_residue_measure hA h₀ hj a₂
    obtain ⟨c, hc⟩ := ih (Nat.le_of_lt hj) (max a₁ a₃)
    obtain ⟨c₂, k₂⟩ := h₂ c
    obtain ⟨c₃, k₃⟩ := h₃ c₂
    obtain ⟨c₄, k₄⟩ := h₄ (max c c₃)
    obtain ⟨h_loc_8047, hle_110⟩ := h₅ c₄
    exact ⟨h_loc_8047, hle_110 (k₄ ((k₃ (k₂ (hc.mono (le_max_left _ _) le_rfl))).mono (le_max_right _ _))
      (hc.mono (le_max_right _ _) (le_max_left _ _)))⟩

private theorem modular_measure_at_shifted_coordinate (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∀ j ≤ n, ∀ a, ∃ c, modular_measure_estimate d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, modular_measure_estimate_zero hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a'
    obtain ⟨a, h⟩ := modular_measure_estimate_step hA h₀ C₁ hj a'
    obtain ⟨c₁, h₁⟩ := residue_measure_at_coordinate hA h₀ (j + 1) hj a
    obtain ⟨c₂, h₂⟩ := ih (Nat.le_of_lt hj) a
    obtain ⟨c, hc⟩ := h (max c₁ c₂)
    exact ⟨c, hc (h₁.mono le_rfl (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩

private theorem siegel_family_uniform_bound (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∃ c : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ j : Fin n,
    ∀ (𝒮 : Inv_100 A n C₀ s) (z : ℝ), 10 * s.FinitePlacePairing n C₀ ≤ z → z ≤ C₁ * s.J →
      siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.eval_append_rename_right 5) (s.finsum_over_fiber_eq_base_add_ite * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => modular_measure_at_shifted_coordinate hA h₀ C₁ (j + 1) j.2 5
  exact ⟨Finset.univ.sup c, eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩

end Ari_102.PrimeLocalAnalysis

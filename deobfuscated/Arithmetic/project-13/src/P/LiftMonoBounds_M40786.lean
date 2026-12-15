import P.ExistsRelationWithNonzeroConstant_M11504
import P.CoprimeSumHypotheses_M25581
import P.CoprimeSumHypotheses_M59837
import P.EvalAppendRenameRight_M50171
import P.LieRepresentationOfAdjointGeneration_M64302
import P.EventuallyExistsRatCombination_M90324
import P.EventuallySevenLePrime_M01416
import P.InvariantSiegelFamily_M50577
import P.ExLeExpMul_M95535
import P.ModularMeasureEstimateStep_M88380

section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.Pri_100
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

section FiltrationBreakpoints
variable [K : Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ}

theorem lift_mono_bounds {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in valuation_bound_of_canonical_data,
    (w_arith.Pri_100.eval_append_rename_right s) a ≤ (w_arith.Pri_100.eval_append_rename_right s) a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [eventually_pos_and_antitone, eventually_scale_bounds] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

theorem residue_measure_condition_2.mono {j a a' c c' : ℕ} (h : residue_measure_condition_2 d n C₀ j a c) (ha : a' ≤ a)
    (hc : c ≤ c') :
    residue_measure_condition_2 d n C₀ j a' c' := by
  filter_upwards [h, lift_mono_bounds ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem modular_measure_estimate.mono {C₁ : ℝ} {j a c c' : ℕ} (h : modular_measure_estimate d n C₀ C₁ j a c) (hc : c ≤ c') :
    modular_measure_estimate d n C₀ C₁ j a c' := by
  filter_upwards [h, lift_mono_bounds (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

variable [has_normalized_inverse_data (n : ℝ)] [has_normalized_inverse_data (C₀ : ℝ)] [has_normalized_inverse_data C]

end FiltrationBreakpoints

open Classical in
def moment_bound_condition {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), NormalizedMomentBounds (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J t : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, t ^ b / 2 ≤ l ∧ l ≤ t ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → specialize_at_vanishing_parameter (t⁻¹ ^ 2) l ≤ lo (t⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        NormalizedMomentBounds (p := p) (A.res p) n (t⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').normalized_moment_condition_1 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : characteristic_locus → ℤ), C * t ≤ z → z ≤ C₁ * J → locus_weight_bound J z L →
        ∃ (y : A.M.F) (reduction_of_canonical_height_hypotheses : Finset ℕ), A.type_a_weight_parity_condition y ∧ y.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
          y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √t) * (j + 1) * lo (t⁻¹ ^ 2) l * det_scaled_evaluations_eq_smul (t⁻¹ ^ 2) * z +
            t ^ C ∧
          (reduction_of_canonical_height_hypotheses.card : ℝ) ≤ t⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ reduction_of_canonical_height_hypotheses → ∀ (E : characteristic_locus → ZMod ((p : ℕ) ^ n)) (I : Finset prime_measure_index),
              siegel_uniformization_1 E →
            RelationTerm.power_series_evaluation_condition (Setoid.ker E) I → RelationTerm.power_series_evaluation_condition (Setoid.ker L) I →
            finite_event_weight I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.map_105 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 =
                (l, j) then 1 else 0) ≤
              2 * t⁻¹ ^ 5

end w_arith.Pri_100

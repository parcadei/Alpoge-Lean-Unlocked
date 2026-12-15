module

public import P.CombineResidueCoordinatesSpec_M58629
public import P.ResidueCellEstimate_M85243
public import P.RationalUltrascale_M24752
public import P.LocalExponentSumSubCorrection_M52190
public import P.PrimeUltrascaleBounds_M93821
public import P.NonnegativeFamilyBoundMono_M01628
public import P.SqrtErrorLeHalfInvPow_M03376
public import P.NonnegOfInvariantApproximation_M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem exists_parameterized_family_bound (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], PrimeUltrascaleBounds c sc g e st m l L q₀ N Q' H →
        ∀ J' : ∀ α, w.InvariantPairApproximation sc (Q' α) (st α),
          FiniteIndexData.SquareCornerBounds (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N)
            (box_siegel_family_1 e (fun α => (J' α).toEquivariantApproximation.toInv_100) u N) (sc.T ^ c₁)⁻¹ := by
  obtain ⟨cN, hN⟩ := exists_endpoint_scale_threshold hS c₁
  obtain ⟨tot_100, hC⟩ := uniform_endpoint_growth_estimate hS (cN + 1) (by omega)
  refine ⟨max cN tot_100, fun c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_loc_4613 J u hu Q' _ h_loc_4515 J' => ?_⟩
  obtain ⟨sc₂, Q₂, hQ₂, J₂, hω, hn, hlo, hY, hT, he, hG₂, hτ, hR₂, parabolic_lie_automorphism_exp_of_nilpotent_ad, exh_100, weight_difference_bound⟩ :=
    hC c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H h_loc_4613
  have hR₂' : FiniteMeasureScaleBounds cN sc₂ g := com_125.FiniteMeasureScaleBounds.mono (by omega) hR₂
  have hle : ∀ (P : σ → ℕ) [∀ α, NeZero (P α)], PrimeUltrascaleBounds c sc g e st m l L q₀ N P H →
      ∀ α, (P α : ℝ) * sc.T ^ c ≤ Q₂ α := by
    intro P _ hP α
    have hpos : (0 : ℝ) < P α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (P α))
    have hle_118 : (P α : ℝ) ≤ Real.exp (sc.T / 100) := by
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr (hP.pointwise_pos α)
    have adj_101 : (0 : ℝ) ≤ sc.T ^ c := pow_nonneg (by linarith [sc.hundred_le_thirtieth_power]) c
    exact (mul_le_mul_of_nonneg_right hle_118 adj_101).trans (parabolic_lie_automorphism_exp_of_nilpotent_ad α)
  have h1 := hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H h_loc_4613 J u hu sc₂ Q₂ J₂
    hω hn hlo hY hT he hG₂ hτ hR₂' (hle Q h_loc_4613) exh_100 weight_difference_bound
  have h2 := hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q' H h_loc_4515 J' u hu sc₂ Q₂ J₂
    hω hn hlo hY hT he hG₂ hτ hR₂' (hle Q' h_loc_4515) exh_100 weight_difference_bound
  intro X hX
  calc dist _ _ ≤ dist ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y X)
          ((box_siegel_family_1 e (fun α => (J₂ α).toEquivariantApproximation.toInv_100) u N).Y X) +
        dist ((box_siegel_family_1 e (fun α => (J' α).toEquivariantApproximation.toInv_100) u N).Y X)
          ((box_siegel_family_1 e (fun α => (J₂ α).toEquivariantApproximation.toInv_100) u N).Y X) := dist_triangle_right _ _ _
    _ ≤ (sc.T ^ c₁)⁻¹ / 2 + (sc.T ^ c₁)⁻¹ / 2 := add_le_add (h1 X hX) (h2 X hX)
    _ = (sc.T ^ c₁)⁻¹ := by ring

end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1

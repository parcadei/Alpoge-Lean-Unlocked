module
public import P.FieldRangeLeOfRatiosGenerate_M51399
public import P.GaloisNumberFieldCondition_M71675
public import P.GaloisFamilySizeEstimate_M20245
public import P.LogOneAddLeSq_M94501
public import P.NonnegOfInvariantApproximation_M68529
public import P.ReprLiftApply_M20951

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldMeasure_8

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c c' : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
  {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)]

theorem one_le_beta_mul_scale_1 (log_terms_le_fractional_powers : w.ball_scale_condition c sc g) : 1 ≤ g.β * sc.T := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans log_terms_le_fractional_powers.2.1.2.2.1
  exact one_le_mul_of_one_le_of_one_le hβ hT

def mono (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100) (h : c' ≤ c) (h_mem_2083 : 1 ≤ g.β * sc.T) :
    NumberFieldScaleData w sc g c' σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100 :=
  { integer_index_set with
    uniform_power_bounds := fun γ => ⟨by
        have h0 : 0 ≤ (g.β * sc.T) ^ c' := pow_nonneg (zero_le_one.trans h_mem_2083) _
        have h1 : (g.β * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_mem_2083 h
        have h2 := (integer_index_set.uniform_power_bounds γ).1
        rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
        · exact (mul_le_mul_of_nonneg_left h1 hY).trans h2
        · nlinarith [Nat.cast_nonneg (α := ℝ) (Alg_100 γ)], (integer_index_set.uniform_power_bounds γ).2⟩
    index_bounds := ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.hundred_le_thirtieth_power]) h)
        (Nat.cast_nonneg _)).trans integer_index_set.index_bounds.1, integer_index_set.index_bounds.2⟩ }

def extend_paired_ultrafilter_data (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100) (h : c' ≤ c) (h_mem_2083 : 1 ≤ g.β * sc.T)
    {F : Finset (𝓞 L)} (scalar_extension_condition_1 : PairedUltrafilterData (mono integer_index_set h h_mem_2083) F) : PairedUltrafilterData integer_index_set F :=
  { scalar_extension_condition_1 with }

end NumberFieldMeasure_8

theorem finite_index_measure_estimate (hH : galois_field_measure_condition L) : ∃ c₂ : ℕ, 1000 ≤ c₂ ∧ ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.ball_scale_condition c sc g →
    ∀ (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀] (h_arg_11094 h_arg_10458 : Type) [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458]
      [DecidableEq h_arg_10458] (N : ℕ) [NeZero N] (Alg_100 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (Alg_100 γ)]
      (integer_index_set : NumberFieldScaleData w sc g c σ₀ Unit h_arg_11094 h_arg_10458 N Alg_100) (F : Finset (𝓞 L)), F.card ≤ 2 →
    ∀ (p : PadicComplexValuation L) (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → integer_index_set.NumberFieldApproximationData lo hi →
    ∀ (C : Type) [Fintype C] [DecidableEq C], hi / lo ≤ Fintype.card C * (1 - 1 / sc.T) →
    ∀ (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 → Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C →
      (Fintype.card C : ℝ) ≤ sc.T → Function.Injective (fun v => p.1.ι (integer_index_set.τ • ul v)) →
      (∀ v (m : ℤ), m < 0 → integer_index_set.τ • ul v ≠ (m : 𝓞 L)) → (∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62) →
    ∃ D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p,
      D.integer_index_set = integer_index_set ∧ D.F = F ∧ D.lo = lo ∧ D.hi = hi ∧ D.c₀ = c₀ ∧ D.ul = ul := by
  obtain ⟨c₁, hc₁⟩ := galois_family_size_estimate hH
  obtain ⟨c₃, hc₃⟩ := GaloisAction_8.exists_ball_scale_threshold (L := L)
  refine ⟨max 1000 (max c₁ c₃), le_max_left _ _, ?_⟩
  intro c hc w sc g log_terms_le_fractional_powers σ₀ _ _ h_arg_11094 h_arg_10458 _ _ _ _ N _ Alg_100 _ integer_index_set F hF p lo hi h_le_6179 hlh hhi h_mem_156 C _ _ h_loc_12721 c₀ ul adjoint_intertwiner_rigidity
    hcard h_le_3236 hinj hneg h_loc_2879
  have h_le_4651 : 1000 ≤ c := le_trans (le_max_left _ _) hc
  have h_le_2345 : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_le_3521 : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have h_mem_2083 : 1 ≤ g.β * sc.T := NumberFieldMeasure_8.one_le_beta_mul_scale_1 log_terms_le_fractional_powers
  let scalar_extension_condition_1 : PairedUltrafilterData integer_index_set F := NumberFieldMeasure_8.extend_paired_ultrafilter_data integer_index_set h_le_2345 h_mem_2083
    (hc₁ w sc g (FlatUltrafilterModel.ball_scale_condition.mono w h_le_2345 log_terms_le_fractional_powers) σ₀ Unit h_arg_11094 h_arg_10458 N Alg_100 (NumberFieldMeasure_8.mono integer_index_set h_le_2345 h_mem_2083) F hF).some
  haveI : Nonempty C := ⟨c₀⟩
  have hoff : ∀ v v', integer_index_set.τ • ul v ≠ ((scalar_extension_condition_1.cN v' : ℤ) : 𝓞 L) := fun v v' =>
    hneg v _ (by have := (scalar_extension_condition_1.place_bounds v').2; omega)
  have h_loc_1740 := fun v => hc₃ c h_le_3521 w sc g log_terms_le_fractional_powers σ₀ Unit h_arg_11094 h_arg_10458 N Alg_100 integer_index_set (ul v) (h_loc_2879 v)
  have h_loc_11950 : ∀ v q, (w.res p).valuation_neighborhood_condition scalar_extension_condition_1.D.exi_107 ((p.1.ι (integer_index_set.τ • ul v) : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) q ≤
      g.β ^ 2 * sc.T ^ 40 := fun v q =>
    injective_residue_family_bound scalar_extension_condition_1 h_le_4651 log_terms_le_fractional_powers p h_le_3236 ul hinj hoff h_loc_2879 h_loc_1740 h_le_6179 hlh hhi h_mem_156 h_loc_12721 v q
  exact ⟨⟨integer_index_set, log_terms_le_fractional_powers, h_le_4651, F, scalar_extension_condition_1, lo, hi, h_le_6179, hlh, hhi, h_mem_156, h_loc_12721, c₀, ul, adjoint_intertwiner_rigidity, hcard, h_le_3236, hinj, hoff,
    h_loc_2879, h_loc_11950⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

end com_125.Field.Quantitative_1.subspace_bound_condition

module

public import P.CombineResidueCoordinatesSpec_M58629
public import P.ResidueCellEstimate_M85243
public import P.RationalUltrascale_M24752
public import P.LocalExponentSumSubCorrection_M52190
public import P.PrimeUltrascaleBounds_M93821
public import P.NonnegativeFamilyBoundMono_M01628
public import P.UniformCoordinatePairs_M10275

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeModularMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem uniform_endpoint_scale_estimate (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) →
        ∃ (Q₂ : σ → ℕ) (_ : ∀ α, NeZero (Q₂ α)) (D : characteristic_locus → Box Q₂) (a₂ : w.A.M.F),
          siegel_uniformization_1 (fun o => (B' o, Z o, D o)) ∧ a₂.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
          bou_100 (exi_114 (fun o => D o + (fun α => ((B' o α).val : ZMod (Q₂ α)))) Z) a₂ ∧
          dist ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂
              witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) (a₂ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨cS, hN⟩ := ExtendedRiemannHypothesis_1.BlockNormalForm.ExponentialMoments.exists_galois_measure_threshold hS c₁
  obtain ⟨tot_100, hC⟩ := ExtendedRiemannHypothesis_1.BlockNormalForm.uniform_endpoint_growth_estimate hS (max cS 1) (le_max_right _ _)
  refine ⟨max cS tot_100, fun c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_loc_4613 J u hu B' Z h_mem_481 => ?_⟩
  obtain ⟨sc₂, Q₂, hQ₂, J₂, hω, hn, hlo, hY, hT, he, hG₂, hτ, hR₂, parabolic_lie_automorphism_exp_of_nilpotent_ad, exh_100, weight_difference_bound⟩ :=
    hC c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H h_loc_4613
  have hle : ∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α := by
    intro α
    have hpos : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have hle_118 : (Q α : ℝ) ≤ Real.exp (sc.T / 100) := by
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr (h_loc_4613.pointwise_pos α)
    have adj_101 : (0 : ℝ) ≤ sc.T ^ c := pow_nonneg (by linarith [sc.hundred_le_thirtieth_power]) c
    exact (mul_le_mul_of_nonneg_right hle_118 adj_101).trans (parabolic_lie_automorphism_exp_of_nilpotent_ad α)
  obtain ⟨D, hD, h_loc_20039⟩ := exists_independent_subset_rank_bound (Box Q₂) h_mem_481.1
  have hP : siegel_uniformization_1 (exi_114 D (exi_114 B' Z)) := uniform_pair_iff.2 ⟨hD, h_mem_481, h_loc_20039⟩
  have hU : siegel_uniformization_1 (fun o => (B' o, Z o, D o)) :=
    hP.comp (uniform_fibers_of_equiv ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)))
  have h_loc_20222 := Indep.finite_polynomial_system_estimate hD h_loc_20039
    (fun exists_common_pullback_ring : Box Q × Box N => Equiv.addRight (fun α => ((exists_common_pullback_ring.1 α).val : ZMod (Q₂ α))))
  have hV : siegel_uniformization_1 (exi_114 (fun o => D o + fun α => ((B' o α).val : ZMod (Q₂ α))) Z) :=
    uniform_pair_iff.2 ⟨h_loc_20222.1, FiniteMeasureModels.uniformization_right h_mem_481,
      Indep.mono h_loc_20222.2 (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.observable_relation_comp_1 (exi_114 B' Z) (fun exists_common_pullback_ring : Box Q × Box N => exists_common_pullback_ring.2))⟩
  have hW : siegel_uniformization_1 (fun o => combine_residue_families_1 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) :=
    hV.comp combine_residue_coordinates_spec
  refine ⟨Q₂, hQ₂, D, (siegel_family_product e (fun α => (J₂ α).toEquivariantApproximation.toInv_100) u).Y
    (fun o => combine_residue_families_1 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)), hU,
    (siegel_family_product e (fun α => (J₂ α).toEquivariantApproximation.toInv_100) u).mean _ hW, ?_, ?_⟩
  · exact bou_100.mono ((siegel_family_product e (fun α => (J₂ α).toEquivariantApproximation.toInv_100) u).fix _ hW)
      (fun o o' h => congrArg (fun p : Box Q₂ × Box N => combine_residue_families_1 p.1 p.2) h)
  · exact hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H h_loc_4613 J u hu sc₂ Q₂ J₂
      hω hn hlo hY hT he hG₂ hτ (max cS 1) (le_max_left _ _) hR₂ hle exh_100 weight_difference_bound B' Z D hU

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeModularMeasure

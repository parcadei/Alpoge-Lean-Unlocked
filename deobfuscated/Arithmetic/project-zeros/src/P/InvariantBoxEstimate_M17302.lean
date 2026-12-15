module

public import P.CombineResidueCoordinatesSpec_M58629
public import P.ResidueCellEstimate_M85243
public import P.RationalUltrascale_M24752
public import P.LocalExponentSumSubCorrection_M52190
public import P.PrimeUltrascaleBounds_M93821
public import P.LargeScaleLocalEstimate_M76498
public import P.SiegelUniformizationCoordinate_M48199
public import P.ProjectionActionEqZeroOfLoc_M30268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem invariant_box_estimate {w : com_125.FlatUltrafilterModel} {Pl h_arg_11590 σ : Type} [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
    {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, Inv_100 w (ZMod (Q α))) (u : ℤ)
    (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N) (h : siegel_uniformization_1 (exi_114 B' Z)) :
    (box_siegel_family_1 e J u N).Y Z = filtration_level_condition_bounded_filtration_map Z (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (J α).Y fun o => e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' o) (Z o)) α) ⊞₂
      (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') := by
  unfold box_siegel_family_1
  rw [Inv_100.proj_coordinate_eq _ B' Z h]
  rfl

theorem galois_box_reduction (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ Z : characteristic_locus → Box N, siegel_uniformization_1 Z →
        w.WeightedFiberEstimate ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) (sc.G ^ 5) (sc.G ^ 5) (sc.T ^ c₁)⁻¹ := by
  refine ⟨3 * c₁ + 30, ?_⟩
  intro c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_loc_4613 J u _ Z int_109
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := hR.2.2.2.1
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans hβ
  have hme_102 : sc.T ^ c ≤ sc.G :=
    (pow_le_pow_left₀ (by linarith) (by nlinarith) c).trans hG
  have hPG : (sc.T ^ c₁) ^ 3 * sc.T ^ 30 ≤ sc.G := by
    refine le_trans (le_of_eq ?_) ((pow_le_pow_right₀ pol_110 hc).trans hme_102)
    rw [← pow_mul, ← pow_add]
    ring_nf
  have he : sc.e ≤ (sc.T ^ c₁ * sc.T ^ 2)⁻¹ := by
    refine hR.1.1.trans (inv_anti₀ (by positivity) ?_)
    rw [← pow_add]
    exact pow_le_pow_right₀ pol_110 (by omega)
  have hK : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine h_loc_4613.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨B', hB', hi⟩ := Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound (Box Q) int_109.1
  have h_mem_481 : siegel_uniformization_1 (exi_114 B' Z) := uniform_pair_iff.2 ⟨hB', int_109, hi⟩
  have hV : siegel_uniformization_1 fun o => combine_residue_families_1 (B' o) (Z o) :=
    FiniteIndexData.uniformization_comp_1 (combine_residue_coordinates_spec (Q := Q) (N := N)) _ h_mem_481
  have hW : siegel_uniformization_1 fun o => e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' o) (Z o)) :=
    FiniteIndexData.uniformization_comp_1 (e.prime_system_estimate u) _ hV
  have hX : ∀ α, siegel_uniformization_1 fun o => e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' o) (Z o)) α := fun α =>
    siegel_uniformization_coordinate_3 (X := fun α o => e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' o) (Z o)) α) hW α
  have hH : Ari_102.PrimeLocalAnalysis.H B' ≤ sc.T ^ 2 := by
    rw [entropy_uniform hB', Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_loc_4613.pointwise_pos α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  rw [invariant_box_estimate e _ u B' Z h_mem_481]
  exact FiniteCountingMeasure.large_scale_local_estimate w _ B' Z hB'.1 int_109.1 hT (one_le_pow₀ pol_110) hPG hK hH he
    (fun α => (J α).toEquivariantApproximation.mean _ (hX α)) (fun α => (J α).toEquivariantApproximation.approx _ (hX α))

end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1

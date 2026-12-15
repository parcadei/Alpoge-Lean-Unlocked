module

public import P.OppositeUnipotentFactorization_M25431
public import P.ResidueCellEstimate_M85243
public import P.ProjCoordinateEq_M26956
public import P.ExistsUniformWeightPowerBound_M38826
public import P.PairingQuadraticBound_M84256
public import P.ExistsFrameThresholdOfGaloisMeasure_M52893
public import P.FiniteMeasureScaleBounds_M81327
public import P.FiniteMeasureScaleBoundsMono_M00006
import P.ResidueFamilyCompatibility_M57371
import P.FiltrationEstimateOfIndep_M23301
import P.ProjectionActionEqZeroOfLoc_M30268
import P.CharacteristicFamilyPostcomp_M47067
import P.SumCharacterEqJointCondition_M70864

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueIntegration_3.PrimeAverage

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1

namespace PrimePlaceMeasure_1

theorem bounded_parameter_set_of_relation {A : DenseRationalPlaceSystem} {Γ Δ : Type} {Y : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (h : observable_relation Y Z) {y : A.M.F}
    (hy : bou_100 Y y) : bou_100 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

end PrimePlaceMeasure_1

open PrimePlaceMeasure_1 in
theorem exists_prime_projector_threshold (hH : galois_field_measure_condition) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : FlatUltrafilterModel), masked_coefficient_condition_1 w.A →
    ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ), AdjointInvariantProjector c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.InvariantPairApproximation sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → ResidueCellEstimate w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : characteristic_locus → ZMod (q' α)), siegel_uniformization_1 X →
        |isi_100 ((ζ' α h).Y X) ^ 2 - profile_comparison sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
    ∀ (bounded_range_condition : σ → ℕ) [∀ α, NeZero (bounded_range_condition α)], (∀ α ∈ ch, bounded_range_condition α = prime_incidence_weight Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (bounded_range_condition α) P) →
      (∀ α ∈ ch, (bounded_range_condition α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : characteristic_locus → OppositeUnipotentFactorization N ch q bounded_range_condition) (Z : characteristic_locus → reindexed_fiber_set N ch q q'), siegel_uniformization_1 (exi_114 C Z) →
      matrix_family_bilinear_form (w.invariant_pair_value N J fun k ω => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) ≤
        100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T := by
  classical
  obtain ⟨c₁, h₁⟩ := ExtendedRiemannHypothesis_1.RationalUltrafilter.exists_uniform_ball_estimate hH
  refine ⟨c₁, ?_⟩
  intro c hc w hw sc g S z h_loc_4049 σ _ _ N a q Ω _ hF J M hM h_loc_5860 h_loc_2104 ch q' _ h_loc_17531 h_loc_10738 ζ' hζ' m Q A _ _ _ _ _ bounded_range_condition _
    _ hcop h_loc_23331 C Z h_loc_21661
  obtain ⟨X₁, E, X', hU, h_loc_8305, hcell, -, -⟩ := trivial_reduction_bound N ch q q' bounded_range_condition w C Z h_loc_21661
  have wed_100 : (fun k ω => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k) = residue_family_transform ch X₁ E X' :=
    funext fun k => funext fun ω => h_loc_8305 k ω
  rw [wed_100, hcell]
  set V : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1) × ZMod (bounded_range_condition k.1) × ZMod (q' k.1) :=
    fun k ω => (X₁ k ω, E k ω, X' k ω) with h_arg_13208
  have hUV : siegel_uniformization_1 fun ω k => V k ω := hU
  have h_loc_10636 : joint_observable_condition V := (joint_iff_marginals_and_independence.1 hUV).2
  have h_loc_19596 : ∀ k, siegel_uniformization_1 (V k) := (joint_iff_marginals_and_independence.1 hUV).1
  have h_loc_23653 : ∀ k, siegel_uniformization_1 (residue_family_transform ch X₁ E X' k) := by
    intro k
    let hk : ZMod (bounded_range_condition k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun b =>
      if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((bounded_range_condition k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
    let e : ZMod (q k.1) × ZMod (bounded_range_condition k.1) × ZMod (q' k.1) ≃ ZMod (q k.1) × ZMod (bounded_range_condition k.1) × ZMod (q' k.1) :=
      { toFun := fun p => (p.1 + hk p.2, p.2)
        invFun := fun p => (p.1 - hk p.2, p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h1 := FiniteMeasureModels.siegel_uniformization_comp_equiv (h_loc_19596 k) e
    have h2 : (fun ω => e (V k ω)) = exi_114 (residue_family_transform ch X₁ E X' k) (fun ω => (E k ω, X' k ω)) := by
      funext ω
      simp only [e, hk, Equiv.coe_fn_mk, residue_family_transform, exi_114, h_arg_13208]
      by_cases hk' : k.1 ∈ ch <;> simp [hk', add_assoc]
    rw [h2] at h1
    exact siegel_uniformization_1.exists_level_three_translate h1
  have h_loc_24996 : ∀ k, observable_relation (residue_family_transform ch X₁ E X' k) (V k) := by
    intro k ω ω' h
    simp only [h_arg_13208, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [residue_family_transform, h1, h2, h3]
  let bounded_analytic_chart_of_prime : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (bounded_range_condition k.1) × ZMod (q' k.1) → ZMod (q k.1) × ZMod (bounded_range_condition k.1) :=
    fun _ x => (x.1, x.2.1)
  have hV2 : joint_observable_condition fun k => bounded_analytic_chart_of_prime k ∘ V k := com_125.characteristic_family_postcomp h_loc_10636 bounded_analytic_chart_of_prime
  have hL2 : ∀ k, Loc (bounded_analytic_chart_of_prime k ∘ V k) := hV2.1
  have h_loc_7251 : ∀ k, exi_114 (X₁ k) (E k) = bounded_analytic_chart_of_prime k ∘ V k := fun k => funext fun ω => rfl
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar (W := w.A.toNormalizedMeasureAction) hV2
    (x := fun k => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (bounded_analytic_chart_of_prime k ∘ V k)) fun k => ⟨mem_polar_cone_of_local (hL2 k), bounded_parameter_set_of_loc (hL2 k)⟩
  set y : σ × Fin N → w.A.M.F := fun k => if k.1 ∈ ch then witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (X₁ k) (E k)) else 0
    with h_arg_2900
  have hcp : w.residue_coordinate_family ch X₁ E = prime_power_fiber_scaling_finset_sum Finset.univ y := by
    unfold FlatUltrafilterModel.residue_coordinate_family
    exact PrimeDensityBounds.sum_filter_eq_of_neutral h_loc_5357 (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => by rw [h_loc_7251 k]; exact hmem k
  set x : σ × Fin N → w.A.M.F := fun k => (J k.1).Y (residue_family_transform ch X₁ E X' k) with h_arg_1444
  have hx : ∀ k, (x k).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (V k) (x k) := fun k =>
    ⟨(J k.1).mean _ (h_loc_23653 k), bounded_parameter_set_of_relation (h_loc_24996 k) ((J k.1).fix _ (h_loc_23653 k))⟩
  have hy : ∀ k, (y k).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (V k) (y k) := by
    intro k
    by_cases hk : k.1 ∈ ch
    · simp only [h_arg_2900, if_pos hk]
      rw [h_loc_7251 k]
      refine ⟨com_125.projection_action_eq_zero_of_loc _ (hL2 k), bounded_parameter_set_of_relation (fun ω ω' h => by simp only [Function.comp, h]) (bounded_parameter_set_of_loc (hL2 k))⟩
    · simp only [h_arg_2900, if_neg hk]
      exact ⟨Mri_100.projection_eq_zero_of_galois, (box_cone_and_is_closed_of_bounded_parameters _).1.zero⟩
  have h_loc_9239 : w.invariant_pair_value N J (residue_family_transform ch X₁ E X') = prime_power_fiber_scaling_finset_sum Finset.univ x := by
    unfold FlatUltrafilterModel.invariant_pair_value FlatUltrafilterModel.invariant_approximation_element
    rfl
  rw [h_loc_9239, hcp, (com_125.filtration_estimate_of_indep h_loc_10636 hx hy).2.2]
  have adj_101 : 0 ≤ 100 / Real.sqrt sc.T := by positivity
  have h_loc_5629 : ∀ k : σ × Fin N, matrix_family_bilinear_form (x k) (y k) ≤ 100 / Real.sqrt sc.T := by
    intro k
    by_cases hk : k.1 ∈ ch
    · have h_loc_19636 := (h₁ c hc w hw sc g S z h_loc_4049 (a k.1) (hF.tiles k.1) (q k.1) (hF.measure_eq_1 k.1) (J k.1) (M k.1)
        (hM k.1) (h_loc_5860 k.1) (h_loc_2104 k.1) (q' k.1) (h_loc_17531 k.1 hk) (ζ' k.1 hk) (hζ' k.1 hk) (bounded_range_condition k.1) (hcop k.1 hk)
        (h_loc_23331 k.1 hk) (X₁ k) (E k) (X' k) (h_loc_19596 k)).1
      have hxk : x k = (J k.1).Y fun o => X₁ k o + ((E k o).val : ZMod (q k.1)) +
          ((bounded_range_condition k.1 * (X' k o).val : ℕ) : ZMod (q k.1)) := by
        show (J k.1).Y (residue_family_transform ch X₁ E X' k) = _
        congr 1
        funext o
        simp [residue_family_transform, hk]
      rw [hxk]
      simp only [h_arg_2900, if_pos hk]
      exact (le_abs_self _).trans h_loc_19636
    · simp only [h_arg_2900, if_neg hk, bilinear_form_zero_right]
      exact adj_101
  calc ∑ k, matrix_family_bilinear_form (x k) (y k) ≤ ∑ _k : σ × Fin N, 100 / Real.sqrt sc.T := Finset.sum_le_sum fun k _ => h_loc_5629 k
    _ = 100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      ring

end ExtendedRiemannHypothesis_1.ResidueIntegration_3.PrimeAverage

end

module

public import P.EvalSumElimEqAlgebraMapMul_M09839
public import P.FiniteMeasureScaleBounds_M03453
public import P.NonnegativeFamilyOfDegreeLe_M48571
public import P.ExistsFiniteScaleExponent_M73801
public import P.SumLeBilinearFormFinsetSum_M68287
public import P.OptionalResidueWeightReindex_M66027
public import P.DisjointAverageNormDistBounds_M28661
public import P.PrimePowerLiftConditionReindex_M74183
public import P.PolynomialExpressionBoundMapOfMonomial_M47207

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

theorem prime_measure_scale_bounds : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ,
      ∃ u₀ : (characteristic_locus → Unit × Fin (coordinates_of_weight_operator β r + 1) → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F,
        Eqv u₀ ∧ ∀ E, siegel_uniformization_1 E → mem_polar_cone_1 (u₀ E) ∧ bou_100 E (u₀ E) ∧
          dist (residue_weight_element h η β r k₀ w sc.n i P E) (u₀ E) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by
  obtain ⟨c₁, h₁⟩ := PrimeResidueSelection.finite_measure_scale_estimate_3
  obtain ⟨c₂, h₂⟩ := FiniteProbability.exists_finite_scale_exponent
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc h_loc_20711 h_loc_2635 P hP i
  obtain ⟨h7, L, B, N, ℓ, s, hn, hrp, h_le_2560, hℓ, hB, hlo_133⟩ :=
    h₁ h_loc_20711 (FiniteMeasureScaleBounds.mono (le_max_left _ _) h_loc_2635) P hP i
  have hlo_101 := h₂ h_loc_20711 (FiniteMeasureScaleBounds.mono (le_max_right _ _) h_loc_2635) P hP
  haveI : (w.core P).W'.IsDense := (w.core P).dense
  obtain ⟨u, hu⟩ := ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.measure_bound_of_section (w.sys P h7) w.exists_int_of_linear_tests hn h7 hrp L h_le_2560 ℓ hℓ hB s
  have hT := ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.fiber_measure_vector_mem_polar_cone (w.sys P h7) w.exists_int_of_linear_tests hn h7 hrp L hB s u
  let projection_relations_vanish : (Unit × Fin (coordinates_of_weight_operator β r + 1) → ZMod ((P : ℕ) ^ sc.n)) ≃ (Fin (coordinates_of_weight_operator β r + 1) → ZMod ((P : ℕ) ^ sc.n)) :=
    Equiv.arrowCongr (Equiv.punitProd (Fin (coordinates_of_weight_operator β r + 1))) (Equiv.refl _)
  set t : ℝ≥0 := (((3 : ℕ) : ℝ≥0) * mem_103 h β r)⁻¹ with ht
  refine ⟨fun E => t • ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.fiber_measure_vector (w.sys P h7) L B (fun o l => E o ((), l)) s u, ?_, fun E hE => ?_⟩
  · intro g E hE
    have h1 := Eqv.comp hT.2 (PrimeLocalAnalysis.uniform_fibers_of_equiv projection_relations_vanish) g E hE
    rw [smul_comm]
    exact congrArg (t • ·) h1
  · have hle_121 : siegel_uniformization_1 fun o l => E o ((), l) := siegel_uniformization_1.comp hE (PrimeLocalAnalysis.uniform_fibers_of_equiv projection_relations_vanish)
    obtain ⟨hIn, h_loc_17295⟩ := hT.1 _ hle_121
    have hF : bou_100 E (ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.fiber_measure_vector (w.sys P h7) L B (fun o l => E o ((), l)) s u) :=
      bou_100.mono h_loc_17295 fun ω ω' hω => by simp only [hω]
    refine ⟨hIn.smul t, fun g hg => ?_, ?_⟩
    · rw [smul_comm, hF g hg]
    · rw [hlo_133 E hE, MetricCone.dist_smul_smul]
      have hd : dist (ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.marked_projective_value (w.sys P h7) L (coordinates_of_weight_operator β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) s)
          (ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.fiber_measure_vector (w.sys P h7) L B (fun o l => E o ((), l)) s u) ≤
            Real.sqrt (ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n) := by
        have h2 := hu _ hle_121
        rw [ContinuousMeasureTheory_1.finite_point_modification_zero_1, box_zero_eq_top] at h2
        exact Real.le_sqrt_of_sq_le h2
      calc (t : ℝ) * dist _ _ ≤ t * Real.sqrt (ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n) :=
            mul_le_mul_of_nonneg_left hd t.coe_nonneg
        _ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := hlo_101

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate

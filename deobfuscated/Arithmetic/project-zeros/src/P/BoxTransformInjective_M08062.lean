module

public import P.RationalBoxApproximation_M51188
public import P.IndependentFactorEstimate_M13521
public import P.FrameMatrixCongr_M62203
public import P.FieldTowerDerivationPropertyOfUniformi_M38292

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueIndex

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

variable {σ Pl h_arg_11590 : Type}

theorem box_transform_injective (e : endpoint_order_condition Pl h_arg_11590 σ) {q' : σ → ℕ} :
    Function.Injective fun B : Box q' => (e.transform_box B, e.restrict_series_degree B) := by
  intro B B' h
  funext α
  have h1 := congrFun (congrArg Prod.fst h) α
  have h2 := congrFun (congrArg Prod.snd h) α
  simp only [endpoint_order_condition.transform_box, endpoint_order_condition.restrict_series_degree] at h1 h2
  by_cases hα : e.residue_index_condition_1 α
  · simpa [hα] using h2
  · simpa [hα] using h1

theorem indep_transform_restrict [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ) {q' : σ → ℕ}
    [∀ α, NeZero (q' α)]
    (X : characteristic_locus → Box q') (hX : siegel_uniformization_1 X) :
    Indep (fun o => e.transform_box (X o)) (fun o => e.restrict_series_degree (X o)) := by
  classical
  let f := Equiv.piEquivPiSubtypeProd (fun α => ¬ e.residue_index_condition_1 α) (fun α => ZMod (q' α))
  have hU : siegel_uniformization_1 fun o => f (X o) := FiniteMeasureModels.siegel_uniformization_comp_equiv hX f
  have hI : Indep (fun o => (f (X o)).1) (fun o => (f (X o)).2) := (uniform_pair_iff.mp hU).2.2
  refine hI.mono ?_ ?_
  · intro o o' h
    funext α
    simp only [endpoint_order_condition.transform_box]
    split_ifs with hα
    · rfl
    · exact congrFun h ⟨α, hα⟩
  · intro o o' h
    funext α
    simp only [endpoint_order_condition.restrict_series_degree]
    split_ifs with hα
    · exact congrFun h ⟨α, not_not.mpr hα⟩
    · rfl



theorem auxiliary_size_estimate_2 {w : com_125.FlatUltrafilterModel} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : endpoint_order_condition Pl h_arg_11590 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q) (polynomial_differentiation : a ≤ 2) {wi : ℤ} {Hn J ϖ : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (hle_101 : 1 ≤ Hn) (blo_104 : 4 ≤ J) (weight_difference_bound : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π))
    (hϖ : ϖ ^ 2 = 10 * Real.log J / J) (h_ne_zero_1094 : 0 ≤ ϖ) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (t : ℝ≥0) (R : ℕ) (y : Inv_100 w (Box q)) (X : characteristic_locus → Box (e.skew_adjoint_of_hermitian_contraction a q)) (hX : siegel_uniformization_1 X) :
    isi_100 ((e.inv_100 hν wi t R ha y).Y X) ≤
      isi_100 ((has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.int_100 (ν v) y).Y fun o => e.ex a wi (X o)) +
        Real.sqrt (2 * Fintype.card Pl) * ϖ := by
  have h1 := integral_of_independent_maps (w := w) 1 e.transform_box e.restrict_series_degree (box_transform_injective e)
    (square_corner_bounds_map 1 (e.box_place_color a wi) (exi_108 (e.ex a wi) (e.extended_padic_condition ha wi)
      (has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.int_100 (ν v) y))) X hX
    (indep_transform_restrict e X hX)
  have hF : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.box_place_color a wi (X o)) ≤
      Real.sqrt (2 * Fintype.card Pl) * ϖ := by
    have hL : Loc (fun o => e.box_place_color a wi (X o)) := hX.1.comp (e.box_place_color a wi)
    have hsq := local_value_sq_eq (W := w.A.toNormalizedMeasureAction) hL
    have hH := e.transformed_box_estimate ha polynomial_differentiation hw hwH hle_101 blo_104 X hX weight_difference_bound
    rw [← hϖ] at hH
    have h0 : 0 ≤ isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.box_place_color a wi (X o)) := matrix_norm_nonneg _
    have hP : (0 : ℝ) ≤ Fintype.card Pl := Nat.cast_nonneg _
    rw [← Real.sqrt_sq h0, ← Real.sqrt_sq h_ne_zero_1094, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg ϖ]
  refine h1.trans ?_
  change isi_100 ((has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.int_100 (ν v) y).Y
      (fun o => e.ex a wi (X o)) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.box_place_color a wi (X o)) ≤ _
  refine (WeightFiltrationSplitting.uniformization_weighted_bound _ _).trans ?_
  rw [gauss_valuation_smul]
  simp only [NNReal.coe_one, one_mul]
  linarith

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueIndex

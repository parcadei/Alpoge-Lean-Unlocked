module

public import P.ExistsBoundAfterMatrixMap_M59365
public import P.UniformJointFiberBound_M87152
public import P.StepConvolutionFormula_M38123
import P.ExistsWeightApproximation_M67128
import P.LocalizedIndicatorWeightSubEq_M07097
import P.DistNormalizeLeOfZero_M88122
import P.NormKroneckerEqMul_M07387
import P.FiltrationSumProjection_M65838
import P.IndependentSumMatrixEstimate_M99878
import P.AlgebraicIndependentOfAdjoinEqTop_M59505
import P.MatrixFamilyPairingComm_M10674
import P.DisjointAverageNormDistBounds_M28661
import P.ExistsMaximalIdealOfValuation_M89781
import P.TranscendentalSecondCoordinate_M31256
import P.PrimePowerLiftConditionReindex_M74183
import P.FinsetSumCharacterCongr_M81169
import P.PairingSingletonEqIntegral_M11882
import P.ExistsLimitPolynomialSystem_M65294
import P.ArithmeticAction_M35644

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.MatrixVolume

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone FiniteMeasureModels
open FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem bounded_integral_filtration_mono {K : Type} [Field K] {M : Fin_101 K} {y : M.F} {ρ R : ℕ} (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ)
    (hρ : ρ ≤ R) : weighted_atlas_transform.is_bounded_integral_filtration y R := by
  obtain ⟨h1, h2, h3⟩ := h
  have hR : (ρ : ℝ) ≤ R := by exact_mod_cast hρ
  refine ⟨h1, ?_, ?_⟩
  · apply top_unique
    rw [← h2]
    exact y.anti (by linarith)
  · apply le_bot_iff.mp
    rw [← h3]
    exact y.anti (by linarith)

theorem filtration_projection_of_mem {K : Type} [Field K] {M : Fin_101 K} {y : M.F} {R : ℕ} (h : weighted_atlas_transform.is_bounded_integral_filtration y R) :
    weighted_atlas_transform.filtration_eq_self_of_bounded R y = y := by
  unfold weighted_atlas_transform.filtration_eq_self_of_bounded
  rw [number_field_zeta_condition.RealScaleEstimates.truncate_normalized_eq h]
  apply Mri_100.ext
  funext a
  rw [Mri_100.rounded_filtration_step]
  simp only [zero_add, sub_zero, div_one, one_mul]
  exact (h.1 a).symm

theorem filtration_fold_le_length_mul {K : Type} [Field K] {M : Fin_101 K} {ι : Type} (u : ι → M.F) {R : ℕ}
    (hu : ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (u i) R) (l : List ι) :
    weighted_atlas_transform.is_bounded_integral_filtration ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R) := by
  induction l with
  | nil => simpa using AverageEstimates.bounded_integral_filtration_zero
  | cons a l ih =>
    have h := bounded_integral_filtration_add (hu a) ih
    have e : (a :: l).length * R = R + l.length * R := by
      rw [List.length_cons]
      ring
    rw [e]
    exact h

theorem bounded_filtration_smul_2 {Γ : Type} {Z : characteristic_locus → Γ} {y : w.A.M.F} (h : bou_100 Z y) (t : ℝ≥0) (R : ℕ) :
    bou_100 Z (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y)) := by
  intro g hg
  have e : g • weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y) = weighted_atlas_transform.filtration_eq_self_of_bounded R (g • (t • y)) := by
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.smul_eq_left_mul_matrix]
    exact PolynomialMeasure.finite_rank_measure_comparison_1 (w.A.act.hom g) (w.A.ratio_multiplier_eq g Unit) R (t • y)
  rw [e, smul_comm g t y, h g hg]

theorem list_mem_constraint_locus {ι Γ : Type} (Z : characteristic_locus → Γ) (u : ι → w.A.M.F) (l : List ι) (h : ∀ i ∈ l, bou_100 Z (u i)) :
    bou_100 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  intro g hg
  induction l with
  | nil => exact pri_109 g
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [smul_box_add, h a List.mem_cons_self g hg, ih fun i hi => h i (List.mem_cons_of_mem a hi)]

theorem uniform_coordinate_outside_subtype {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]
    (A : ∀ α, characteristic_locus → Γ' α) (hA : siegel_uniformization_1 fun ω α => A α ω) (p : σ → Prop) [DecidablePred p] [Fintype {β // p β}] (a : σ)
    (ha : ¬ p a) : siegel_uniformization_1 (exi_114 (A a) fun ω (β : {β // p β}) => A β ω) := by
  have hpi := (joint_iff_marginals_and_independence (E := A)).mp hA
  have h2 := siegel_uniformization_comp_equiv hA (Equiv.piEquivPiSubtypeProd p Γ')
  have h3 : siegel_uniformization_1 (exi_114 (fun ω (β : {β // p β}) => A β ω) fun ω (β : {β // ¬ p β}) => A β ω) := h2
  obtain ⟨dedekind_valuation, -, hI⟩ := uniform_pair_iff.mp h3
  have hI' : Indep (A a) fun ω (β : {β // p β}) => A β ω := by
    refine (hI.mono (random_variable_relation_refl _) ?_).symm
    intro ω ω' h
    exact congrFun h ⟨a, ha⟩
  exact uniform_pair_iff.mpr ⟨hpi.1 a, dedekind_valuation, hI'⟩

theorem independent_row_pair_estimate {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0) (y : Fin k → w.A.M.F)
    (R₁ R₂ : ℕ) (h₁ : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R₁) (h₂ : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R₂) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y R₁ h₁).exi_107.exi_113 p = (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y R₂ h₂).exi_107.exi_113 p := by
  have hd := weighted_atlas_transform.dist_eval_le_sum_dist (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y R₁ h₁) (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y R₂ h₂) rfl p hp
  have h0 : ∑ v, dist ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y R₁ h₁).z v) ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y R₂ h₂).z v) = 0 :=
    Finset.sum_eq_zero fun v _ => by
      show dist (y v) (y v) = 0
      exact dist_self _
  exact dist_le_zero.mp (hd.trans h0.le)

theorem valuation_data_sum {L : Type*} [CompleteValuedLattice L] (x y : Mri_100 L) : (x ⊞₂ y).exists_maximal_ideal_of_valuation = x.exists_maximal_ideal_of_valuation ⊞₂ y.exists_maximal_ideal_of_valuation := by
  unfold Mri_100.exists_maximal_ideal_of_valuation
  rw [Mri_100.scalar_action_add_left, binary_sum_comm x (y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average)), Mri_100.scalar_action_add_left, Mri_100.shift_shift_1,
    Mri_100.filtration_sum_projection, binary_sum_comm y x]
  congr 1
  ring

theorem fold_smul_valuation {ι : Type} (c : ℝ≥0) (f : ι → w.A.M.F) (l : List ι) :
    (l.map fun i => c • (f i).exists_maximal_ideal_of_valuation).foldr (· ⊞₂ ·) 0 = c • ((l.map f).foldr (· ⊞₂ ·) 0).exists_maximal_ideal_of_valuation := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil]
    rw [Mri_100.valuation_zero_2, MetricCone.smul_zero_1]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih, valuation_data_sum, MetricCone.smul_metric_cone_box]

end ExtendedRiemannHypothesis_1.MatrixVolume

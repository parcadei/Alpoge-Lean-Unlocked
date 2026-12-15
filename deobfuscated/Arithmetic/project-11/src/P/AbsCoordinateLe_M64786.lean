import P.FiniteResidueCriterion_M14673
import P.UniformizationCoord_M98738
import P.ExistsUniformWeightPowerBound_M00188
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.CompactChartDensityGluing_M69642

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds_1.meromorphic_valuation_condition_2

open Ari_102 Ari_102.number_field_zeta_condition MetricCone

section h_arg_11492

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {S : PrimeCutoffData d n} {σ : Type} [Fintype σ] [DecidableEq
    σ]

private theorem abs_coordinate_le {P : Nat.Primes} (hP : P ∈ S.finite_place_sum_bound)
    {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hU : siegel_uniformization_1 fun ω α => E α ω) {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} (hd : dist (A.map_105 P y) (S.exists_nonsingular_derivative_matrix P E a) ≤ e) : |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ e := by
  have h := Mri_100.abs_sub_le_dist_of_normalized (L := (A.res P).M.Sub Unit) (A.res P).mass (A.map_105 P y)
    (S.exists_nonsingular_derivative_matrix P E a)
  rw [DenseRationalPlaceSystem.residue_map_preserves_invariants, (S.local_bound P hP).mean E a hU, sub_zero] at h
  exact h.trans hd

private theorem prime_cutoff_bound_of_smooth_family {Z : σ → residue_measure} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' p m m' m'' : ℝ} (h : prime_cutoff_bound S Z a y e p m)
    (h' : prime_cutoff_bound S Z b y' e' p m') (hy : S.ArithmeticComplexityBounds y) (hy' : S.ArithmeticComplexityBounds y')
    (hF : SmoothHomogeneousFamily S Z p m'') (hlt : m + m' + m'' + S.residue_scale < S.finite_place_sum_bound.card) :
    ∃ P ∈ S.finite_place_sum_bound, ∃ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), (siegel_uniformization_1 fun ω α => E α ω) ∧
      dist (A.map_105 P y) (S.exists_nonsingular_derivative_matrix P E a) ≤ e ∧ dist (A.map_105 P y') (S.exists_nonsingular_derivative_matrix P E b) ≤ e' ∧
      dist y y' ≤ dist (A.map_105 P y) (A.map_105 P y') + S.residue_constant_2 ∧
      matrix_family_bilinear_form (A.map_105 P y) (A.map_105 P y') ≤ matrix_family_bilinear_form y y' + S.residue_constant_2 ^ 2 / 2 := by
  have hM := prime_cutoff_condition_holds S _ _ _ _ (prime_cutoff_condition_holds S _ _ _ _ (prime_cutoff_condition_holds S _ _ _ _ h h') hF)
    (residue_specialization_bilinear_bound S y y' hy hy')
  obtain ⟨P, hP, ⟨⟨h₁, h₂⟩, E, hE⟩, -, -, hd, hip⟩ := prime_number_bound S _ _ hM (by linarith)
  exact ⟨P, hP, E, hE.1, h₁ E hE, h₂ E hE, hd, hip⟩

end h_arg_11492

def prime_residue_condition_111 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    prime_cutoff_bound S Z a y e p m → prime_cutoff_bound S Z b y' e' p m' → S.ArithmeticComplexityBounds y → S.ArithmeticComplexityBounds y' →
    prime_cutoff_bound S Z (a + b) (y ⊞₂ y') (e + e' + S.residue_constant_2) p (m + m' + S.residue_scale)

theorem prime_residue_index_bound : prime_residue_condition_111 := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := finite_residue_dimension_criterion S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  change dist (A.map_105 P (y ⊞₂ y')) (S.exists_nonsingular_derivative_matrix P E (a + b)) ≤ _
  rw [(S.local_bound P hP).add E a b hE.1]
  exact hT P hP h_loc_24806 E hE

def finite_field_family_condition_1 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    prime_cutoff_bound S Z a y e p m → prime_cutoff_bound S Z b y' e' p m' → S.ArithmeticComplexityBounds y → S.ArithmeticComplexityBounds y' →
        SmoothHomogeneousFamily S Z p m'' →
    m + m' + m'' + S.residue_scale < S.finite_place_sum_bound.card →
    |dist y y' - prime_cutoff_pairing S a b| ≤ e + e' + S.residue_constant_2 ∧
      |matrix_family_bilinear_form y y' - paired_residue_bound S (fun x => (a x : ℝ)) fun x =>
               (b x : ℝ)| ≤ e * prime_cutoff_pairing S b 0 + e' * isi_100 y + S.residue_constant_2 ^ 2 / 2

theorem finite_index_condition_12 : finite_field_family_condition_1 := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, E, hU, d₁, d₂, hd, hip⟩ := prime_cutoff_bound_of_smooth_family h h' hy hy' hF hlt
  obtain ⟨hdist, -, h_loc_3952⟩ := prime_measure_uniformity_holds S P E a b hP hU
  have hnb := (prime_measure_uniformity_holds S P E b a hP hU).2.1
  have hlip : dist (A.map_105 P y) (A.map_105 P y') ≤ dist y y' := by
    simpa using (DenseRationalPlaceSystem.dist_map_to_residue_field_le P).dist_le_mul y y'
  have h_loc_20412 := DenseRationalPlaceSystem.pairing_le_residue_pairing P y y'
  constructor
  · have q := dist_dist_dist_le (A.map_105 P y) (A.map_105 P y') (S.exists_nonsingular_derivative_matrix P E a) (S.exists_nonsingular_derivative_matrix P E b)
    rw [Real.dist_eq] at q
    replace q := abs_le.1 q
    rw [← hdist, abs_le]
    constructor <;> linarith [q.1, q.2]
  · have i₁ := abs_le.1 (pairing_sub_profile_bound (A.map_105 P y) (A.map_105 P y') (S.exists_nonsingular_derivative_matrix P E b))
    have i₂ := abs_le.1 (pairing_sub_profile_bound (S.exists_nonsingular_derivative_matrix P E b) (A.map_105 P y) (S.exists_nonsingular_derivative_matrix P E a))
    rw [matrix_family_pairing_comm (S.exists_nonsingular_derivative_matrix P E b), matrix_family_pairing_comm (S.exists_nonsingular_derivative_matrix P E b), hnb] at i₂
    rw [DenseRationalPlaceSystem.integrality_test_map_residue] at i₁
    have m₁ : isi_100 y * dist (A.map_105 P y') (S.exists_nonsingular_derivative_matrix P E b) ≤ e' * isi_100 y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d₂ (matrix_norm_nonneg _)
    have m₂ : prime_cutoff_pairing S b 0 * dist (A.map_105 P y) (S.exists_nonsingular_derivative_matrix P E a) ≤ e * prime_cutoff_pairing S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d₁ (Real.sqrt_nonneg _)
    rw [← h_loc_3952, abs_le]
    generalize S.residue_constant_2 ^ 2 / 2 = t at hip ⊢
    constructor <;> linarith [i₁.1, i₁.2, i₂.1, i₂.2]

def prime_modulus_condition_6 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    prime_cutoff_bound S Z a y e p m → SmoothHomogeneousFamily S Z p m'' → m + m'' < S.finite_place_sum_bound.card →
    |isi_100 y - prime_cutoff_pairing S a 0| ≤ e ∧ |isi_100 y.exists_maximal_ideal_of_valuation - prime_cutoff_pairing S a 0| ≤ e ∧ |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ e

theorem finite_residue_condition_7 : prime_modulus_condition_6 := by
  intro A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := prime_number_bound S _ _ (prime_cutoff_condition_holds S _ _ _ _ h hF) hlt
  have hd : dist (A.map_105 P y) (S.exists_nonsingular_derivative_matrix P E a) ≤ e := hT E hE
  have hn := (prime_measure_uniformity_holds S P E a a hP hE.1).2.1
  have hm : (S.exists_nonsingular_derivative_matrix P E a).mul_volume_ball_le_lintegral_of_circle_average = 0 := (S.local_bound P hP).mean E a hE.1
  have hyc : A.map_105 P y.exists_maximal_ideal_of_valuation = (A.map_105 P y).exists_maximal_ideal_of_valuation := by
    rw [show y.exists_maximal_ideal_of_valuation = y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average) from rfl, DenseRationalPlaceSystem.residue_map_commutes_with_scaling, ← DenseRationalPlaceSystem.residue_map_preserves_invariants P y]
    rfl
  have h_loc_18873 : (S.exists_nonsingular_derivative_matrix P E a).exists_maximal_ideal_of_valuation = S.exists_nonsingular_derivative_matrix P E a := by
    rw [show (S.exists_nonsingular_derivative_matrix P E a).exists_maximal_ideal_of_valuation = (S.exists_nonsingular_derivative_matrix P E a).represents_ultralimit_scalar_action (-(S.exists_nonsingular_derivative_matrix P E a).mul_volume_ball_le_lintegral_of_circle_average) from rfl, hm,
        neg_zero]
    simp
  refine ⟨?_, ?_, abs_coordinate_le hP hE.1 hd⟩
  · rw [← DenseRationalPlaceSystem.integrality_test_map_residue P y, ← hn]
    exact (abs_dist_sub_le _ _ 0).trans hd
  · rw [← DenseRationalPlaceSystem.integrality_test_map_residue P y.exists_maximal_ideal_of_valuation, hyc, ← hn, ← h_loc_18873]
    exact (abs_dist_sub_le _ _ 0).trans
      ((Mri_100.dist_normalize_le_of_zero (L := (A.res P).M.Sub Unit) (A.res P).mass _ _).trans hd)

def residue_family_condition_7 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    prime_cutoff_bound S Z a y e p m → prime_cutoff_bound S Z b y' e' p m' → S.ArithmeticComplexityBounds y → S.ArithmeticComplexityBounds y' →
        SmoothHomogeneousFamily S Z p m'' →
    m + m' + m'' + S.residue_scale < S.finite_place_sum_bound.card →
    |matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation - paired_residue_bound S (fun x => (a x : ℝ)) fun x =>
             (b x : ℝ)| ≤ e * prime_cutoff_pairing S b 0 + e' * isi_100 y + S.residue_constant_2 ^ 2 / 2 + e * e'

theorem prime_residue_card_bound : residue_family_condition_7 := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  have hip := abs_le.1 (finite_index_condition_12 S Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt).2
  obtain ⟨P, hP, E, hU, d₁, d₂, -⟩ := prime_cutoff_bound_of_smooth_family h h' hy hy' hF hlt
  have h_loc_22616 := abs_coordinate_le hP hU d₁
  have height_bound_prod := abs_le.1 <| (abs_mul y.mul_volume_ball_le_lintegral_of_circle_average y'.mul_volume_ball_le_lintegral_of_circle_average).trans_le <|
    mul_le_mul h_loc_22616 (abs_coordinate_le hP hU d₂) (abs_nonneg _) ((abs_nonneg _).trans h_loc_22616)
  rw [Mri_100.bilinear_form_centered (show Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 from A.mass), abs_le]
  generalize S.residue_constant_2 ^ 2 / 2 = t at hip ⊢
  constructor <;> linarith [hip.1, hip.2, height_bound_prod.1, height_bound_prod.2]

end ExplicitBounds_1.meromorphic_valuation_condition_2

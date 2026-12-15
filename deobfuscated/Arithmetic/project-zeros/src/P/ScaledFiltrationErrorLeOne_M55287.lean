module

public import P.LargeScaleUniformEstimate_M53687
public import P.ProductBoxFamily_M54296
public import P.ResidueCancellationEstimate_M24607
public import P.ConstantSquareCornerBounds_M88703
public import P.ExistsGroupFactorization_M78171
import P.ExistsWeightApproximation_M67128
import P.DistResidueMapLe_M30227
import P.MatrixFamilyPairingComm_M10674
import P.IndependentSumMatrixEstimate_M99878
import P.AlgebraicIndependentOfAdjoinEqTop_M59505

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.IndependentSumNormalForm

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ]

theorem real_weight_cast_identity {u : w.A.M.F} {R : ℕ} (hu : filtration_level_condition u (R : ℝ)) :
    u.prime_weight_bound_of_uniform_estimate (R : ℝ≥0) = u := by
  obtain ⟨h1, h2⟩ := hu
  apply Mri_100.ext
  funext a
  rw [Mri_100.truncated_filtration_step]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    exact c1
  · rfl
  · symm
    apply h2
    push_cast at c2
    linarith

theorem filtration_level_condition_smul {u : w.A.M.F} {R : ℝ} (hu : filtration_level_condition u R) {t : ℝ≥0} (ht : t ≠ 0) :
    filtration_level_condition (t • u) (t * R) := by
  have exc_101 : (0 : ℝ) < t := lt_of_le_of_ne t.2 (by exact_mod_cast ht.symm)
  obtain ⟨h1, h2⟩ := hu
  refine ⟨?_, fun a ha => ?_⟩
  · rw [Mri_100.smul_step_bounds ht, neg_div, mul_div_cancel_left₀ _ exc_101.ne']
    exact h1
  · rw [Mri_100.smul_step_bounds ht]
    apply h2
    rw [gt_iff_lt, lt_div_iff₀ exc_101, mul_comm]
    exact ha

theorem dist_truncation_le_twice {u x : w.A.M.F} {R : ℕ} (hu : filtration_level_condition u (R : ℝ)) :
    dist x (x.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) ≤ 2 * dist x u := by
  have h := (Mri_100.lipschitz_scaled_projection (R : ℝ≥0)).dist_le_mul u x
  rw [real_weight_cast_identity hu] at h
  simp only [NNReal.coe_one, one_mul] at h
  linarith [dist_triangle x u (x.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)), dist_comm x u]

theorem dist_rounding_le_truncation_add_one (R : ℕ) (x : w.A.M.F) :
    dist x (weighted_atlas_transform.filtration_eq_self_of_bounded R x) ≤ dist x (x.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) + 1 := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have projection_relations_vanish : dist (x.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R x) ≤ 1 := by
    have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos (x.prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  linarith [dist_triangle x (x.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R x)]

theorem scaled_filtration_error_le_one (y : Inv_100 w Γ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ}
    (hy : wit_102 y ((R : ℝ) / t) (t : ℝ)⁻¹) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    dist (t • y.Y X) (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y.Y X)) ≤ 3 := by
  obtain ⟨u, hu, hd⟩ := hy X hX
  have exc_101 : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have trace_bound_of_entry_bounds : (0 : ℝ) < t := lt_of_lt_of_le one_pos (by exact_mod_cast ht)
  have hu' : filtration_level_condition (t • u) (R : ℝ) := by
    have := filtration_level_condition_smul hu exc_101
    rwa [mul_div_cancel₀ _ trace_bound_of_entry_bounds.ne'] at this
  have hd' : dist (t • y.Y X) (t • u) ≤ 1 := by
    rw [MetricCone.dist_smul_smul, dist_comm]
    calc (t : ℝ) * dist u (y.Y X) ≤ t * (t : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ trace_bound_of_entry_bounds.ne'
  have h1 := dist_truncation_le_twice (x := t • y.Y X) hu'
  have h2 := dist_rounding_le_truncation_add_one R (t • y.Y X)
  linarith


open ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem galois_row_update_estimate {w : com_125.FlatUltrafilterModel} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (y : Fin k → w.A.M.F)
    (R : ℕ) (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R) (D : weighted_atlas_transform.Data_1 w.A.M k) (hD : ∀ u, D.g u = gal_200 (ν u)) :
    (FiniteIndexData.tra_117 hν y R hy).g = D.g := by
  funext u
  rw [hD u]
  simp only [FiniteIndexData.tra_117]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [FiniteIndexData.projective_point_matrix, gal_200, unimodular_family_construction]

theorem lattice_point_at_one {k : ℕ} {ν : Fin k → ℤ} {s : ℤ} (hs : ∀ u, s ≠ ν u) : FiniteIndexData.lattice_point_condition ν (s, 1) := by
  refine ⟨by simp, fun v => ?_⟩
  simpa [sub_eq_zero] using hs v

theorem uniform_trace_estimate {w : com_125.FlatUltrafilterModel} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : characteristic_locus → Γ} {X : characteristic_locus → Δ} (h_le_5470 : siegel_uniformization_1 (exi_114 A X))
    (D₁ : weighted_atlas_transform.Data_1 w.A.M k) (hg : ∀ u, D₁.g u = gal_200 (ν u)) {y y' : Fin k → w.A.M.F} {R R' : ℕ}
    (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R) (hy' : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y' v) R') (hA : ∀ v, bou_100 A (y v))
    (hX : ∀ v, bou_100 X (y' v)) :
    dist (D₁.exi_107.exi_113 ((s : ℚ), 1)) ((FiniteIndexData.tra_117 hν y R hy).exi_107.exi_113 ((s : ℚ), 1) ⊞₂
        (FiniteIndexData.tra_117 hν y' R' hy').exi_107.exi_113 ((s : ℚ), 1)) ≤ 10 * k + ∑ u, dist (D₁.z u) (y u ⊞₂ y' u) := by
  have hs' : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v ⊞₂ y' v) (R + R') := fun v => (hy v).box (hy' v)
  have h1 := FiniteIndexData.lattice_point_family_comparison hν (lattice_point_at_one hs) h_le_5470 hy hy' hs' hA hX
  have h2 := weighted_atlas_transform.dist_eval_le_sum_dist D₁ (FiniteIndexData.tra_117 hν (fun v => y v ⊞₂ y' v) (R + R') hs')
    (galois_row_update_estimate hν _ _ hs' D₁ hg).symm ((s : ℚ), 1) (by simp)
  have h3 : ∑ v, dist (D₁.z v) ((FiniteIndexData.tra_117 hν (fun v => y v ⊞₂ y' v) (R + R') hs').z v) =
      ∑ u, dist (D₁.z u) (y u ⊞₂ y' u) := rfl
  push_cast at h1
  linarith [dist_triangle (D₁.exi_107.exi_113 ((s : ℚ), 1))
    ((FiniteIndexData.tra_117 hν (fun v => y v ⊞₂ y' v) (R + R') hs').exi_107.exi_113 ((s : ℚ), 1))
    ((FiniteIndexData.tra_117 hν y R hy).exi_107.exi_113 ((s : ℚ), 1) ⊞₂ (FiniteIndexData.tra_117 hν y' R' hy').exi_107.exi_113 ((s : ℚ), 1))]

theorem dist_bounded_filtration_family_le {w : com_125.FlatUltrafilterModel} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (s : ℤ)
    (D : weighted_atlas_transform.Data_1 w.A.M k) (hg : ∀ u, D.g u = gal_200 (ν u)) {y : Fin k → w.A.M.F} {R : ℕ}
    (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R) :
    dist (D.exi_107.exi_113 ((s : ℚ), 1)) ((FiniteIndexData.tra_117 hν y R hy).exi_107.exi_113 ((s : ℚ), 1)) ≤ ∑ u, dist (D.z u) (y u) :=
  weighted_atlas_transform.dist_eval_le_sum_dist D (FiniteIndexData.tra_117 hν y R hy) (galois_row_update_estimate hν _ _ hy D hg).symm ((s : ℚ), 1) (by simp)

theorem siegel_shift_family_bound {w : com_125.FlatUltrafilterModel} {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ]
    (e : endpoint_order_condition Pl h_arg_11590 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, Inv_100 w (ZMod (Q α)))
    (u : ℤ) (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N) :
    (FiniteMeasure_2.product_box_family e J u N).Y (exi_114 B' Z) =
      (siegel_family_product e J u).Y (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B' := by
  simp [FiniteMeasure_2.product_box_family, FiniteIndexData.square_corner_bounds_map, FiniteIndexData.exi_108]
  rfl


theorem invariant_residue_family_bound {w : com_125.FlatUltrafilterModel} {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ]
    (e : endpoint_order_condition Pl h_arg_11590 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, Inv_100 w (ZMod (Q α)))
    (u : ℤ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ}
    (hR : FiniteIndexData.wit_102 (FiniteMeasure_2.product_box_family e J u N) ((R : ℝ) / t) (t : ℝ)⁻¹)
    (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N) (h_mem_481 : siegel_uniformization_1 (exi_114 B' Z)) (c y y' : w.A.M.F) {ε δ δ' : ℝ}
    (hε : dist ((siegel_family_product e J u).Y (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
      (c ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ ε) (hy : dist (t • c) y ≤ δ)
    (hy' : dist (t • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') y' ≤ δ') :
    dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (FiniteMeasure_2.product_box_family e J u N).Y (exi_114 B' Z))) (y ⊞₂ y') ≤ 3 + t * ε + δ + δ' := by
  have h1 := scaled_filtration_error_le_one (FiniteMeasure_2.product_box_family e J u N) ht hR (exi_114 B' Z) h_mem_481
  rw [dist_comm] at h1
  have h2 : dist (t • (FiniteMeasure_2.product_box_family e J u N).Y (exi_114 B' Z)) (t • (c ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')) ≤ t * ε := by
    rw [siegel_shift_family_bound, MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left hε (by positivity)
  have h3 : dist (t • (c ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')) (y ⊞₂ y') ≤ δ + δ' := by
    rw [smul_metric_cone_box]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add hy hy')
  linarith [dist_triangle (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (FiniteMeasure_2.product_box_family e J u N).Y (exi_114 B' Z)))
    (t • (FiniteMeasure_2.product_box_family e J u N).Y (exi_114 B' Z)) (t • (c ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')),
    dist_triangle (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (FiniteMeasure_2.product_box_family e J u N).Y (exi_114 B' Z)))
    (t • (c ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')) (y ⊞₂ y')]

section PrimePlaceMeasure_1


open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone


theorem bounded_parameter_approximation {Γ Δ : Type} {Z : characteristic_locus → Γ} {B : characteristic_locus → Δ} (hI : Indep Z B) {a b c h F : w.A.M.F}
    (ha0 : a.mul_volume_ball_le_lintegral_of_circle_average = 0) (hc0 : c.mul_volume_ball_le_lintegral_of_circle_average = 0) (ha : bou_100 Z a) (hc : bou_100 Z c) (hb : bou_100 B b) (hF : bou_100 B F) {ε : ℝ}
    (hε : dist (h ⊞₂ F) (c ⊞₂ F) ≤ ε) : matrix_family_bilinear_form (a ⊞₂ b) h ≤ matrix_family_bilinear_form a c + isi_100 (a ⊞₂ b) * ε := by
  have hN : mem_polar_cone_1 a := mem_polar_cone_of_eq_zero w.A.prod ha0
  have h_le_2560 : mem_polar_cone_1 c := mem_polar_cone_of_eq_zero w.A.prod hc0
  have h_loc_24802 : mem_polar_cone_1 (a ⊞₂ c) := mem_polar_cone_of_eq_zero w.A.prod (by rw [Mri_100.filtration_sum_projection, ha0, hc0, add_zero])
  have h1 := pairing_box_add_of_opposite (a ⊞₂ b) h F
  have h2 := pairing_sub_profile_bound (a ⊞₂ b) (h ⊞₂ F) (c ⊞₂ F)
  have h3 := (polar_cone_of_indep (W := w.A.toNormalizedMeasureAction) hI hN h_le_2560 h_loc_24802 ha hc hb hF).2.1
  have h4 := pairing_box_add_of_opposite F a b
  have h7 := bilinear_form_eq_zero_of_indep (W := w.A.toNormalizedMeasureAction) hI hN ha hF
  rw [matrix_family_pairing_comm F a, matrix_family_pairing_comm F b, matrix_family_pairing_comm F (a ⊞₂ b), h7] at h4
  have h5 := mul_le_mul_of_nonneg_left hε (matrix_norm_nonneg (a ⊞₂ b))
  have abv_100 := (abs_le.mp h2).2
  linarith

theorem dist_bounded_sum_estimate {Γ Δ : Type} {Z : characteristic_locus → Γ} {B : characteristic_locus → Δ} (hI : Indep Z B) {a b c h F : w.A.M.F}
    (hc0 : c.mul_volume_ball_le_lintegral_of_circle_average = 0) (ha : bou_100 Z a.exists_maximal_ideal_of_valuation) (hc : bou_100 Z c) (hb : bou_100 B b) (hF : bou_100 B F) {ε : ℝ}
    (hε : dist (h ⊞₂ F) (c ⊞₂ F) ≤ ε) :
    matrix_family_bilinear_form (a ⊞₂ b) h ≤ matrix_family_bilinear_form a c + isi_100 (a.exists_maximal_ideal_of_valuation ⊞₂ b) * ε + (isi_100 h + isi_100 c) * |a.mul_volume_ball_le_lintegral_of_circle_average| := by
  have h0 := bounded_parameter_approximation hI (Mri_100.filtration_invariant_eq_zero (paired_integrals_unit w.A) a) hc0 ha hc hb hF hε
  have hd : dist a.exists_maximal_ideal_of_valuation a = |a.mul_volume_ball_le_lintegral_of_circle_average| := PrimeLocalAnalysis.polynomial_point_condition.dist_normalized_eq_abs_shift (paired_integrals_unit w.A) a
  have height_bound_scaled_monomial : dist (a ⊞₂ b) (a.exists_maximal_ideal_of_valuation ⊞₂ b) ≤ |a.mul_volume_ball_le_lintegral_of_circle_average| := by
    have := dist_translate_scaled_sum a b a.exists_maximal_ideal_of_valuation b
    rw [dist_self, add_zero, dist_comm a a.exists_maximal_ideal_of_valuation, hd] at this
    exact this
  have h1 := pairing_sub_profile_bound h (a ⊞₂ b) (a.exists_maximal_ideal_of_valuation ⊞₂ b)
  have h2 := pairing_sub_profile_bound c a.exists_maximal_ideal_of_valuation a
  rw [matrix_family_pairing_comm h (a ⊞₂ b), matrix_family_pairing_comm h (a.exists_maximal_ideal_of_valuation ⊞₂ b)] at h1
  rw [matrix_family_pairing_comm c a.exists_maximal_ideal_of_valuation, matrix_family_pairing_comm c a, hd] at h2
  have h3 := mul_le_mul_of_nonneg_left height_bound_scaled_monomial (matrix_norm_nonneg h)
  have h4 := (abs_le.mp h1).2
  have h5 := (abs_le.mp h2).2
  linarith

theorem independent_of_uniform_pair {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 B Z)) :
    Indep Z B :=
  (siegel_uniformization_1.alg_100 h).symm


end PrimePlaceMeasure_1

end ExtendedRiemannHypothesis_1.IndependentSumNormalForm

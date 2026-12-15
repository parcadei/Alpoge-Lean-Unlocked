module
public import P.ExistsResidueSpecialization_M66984
public import P.PrimePowPos_M23016
import P.WittMatrixEstimate_M68778

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → BoundedLieFiltration M) (s : OnePoint K)

private theorem card_le_twice_card_filter {ε : ℝ} (hε : 0 < ε) (n : ℕ) : 2 * (n * (ε / (2 * (n + 1)))) ≤ ε := by
  have h : (0 : ℝ) < 2 * (n + 1) := by positivity
  have e := div_mul_cancel₀ ε h.ne'
  nlinarith [div_pos hε h]

theorem filtration_bilinear_form_bound {V : BoundedLieFiltration M} (h : matrix_family_bilinear_form V (finite_point_modification p N z s) ≤ ∑ v ∈ N, matrix_family_bilinear_form V (z v)) (a : ℝ) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (V.step a)) (finite_point_modification p N z s) ≤ ∑ v ∈ N, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (V.step a)) (z v) :=
  Mri_100.pairing_sum_estimate N (fun _ => PrimeMeasureBounds_2.bilinear_form_le_point_modification p N z s _) (projection_finite_modification p N z s) h a
theorem filtration_map_finite_modification (C : M.DescendingFiltration)
    (h : ∀ j, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (C.c j)) (finite_point_modification p N z s) ≤ ∑ v ∈ N, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (C.c j)) (z v)) :
    C.filtration_map_preserves_condition (finite_point_modification p N z s) = finite_point_modification p N (fun v => C.filtration_map_preserves_condition (z v)) s := by
  obtain ⟨ρ, hρ⟩ := filtration_map_le_iff_components_le C
  have hm : ∀ x : M.F, (C.filtration_map_preserves_condition x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := fun x => Mri_100.map_filtration_value _ _ _ x
  refine Mri_100.eq_of_le_of_reverse_weight_le (fun a => PrimeMeasureBounds_2.bound_iff_projected_specializations_le p N z s (fun j : Fin C.n => C.c j.castSucc) ρ
    (C.filtration_subspace_map Unit) hρ (fun j => h j.castSucc) _ (fun _ _ => rfl) a) ?_
  simp only [hm, projection_finite_modification, le_refl]
theorem finite_modification_dist_le {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : PeriodPairCorrespondence M, Fin_101.eta_100 O ≤ δ →
    dist (finite_point_modification p N (fun v => constant_coeff_mem_range_of_expansion ⊤ O le_top (z v)) s) (constant_coeff_mem_range_of_expansion ⊤ O le_top (finite_point_modification p N z s)) ≤ ε := by
  obtain ⟨A, hA⟩ := PrimeMeasureBounds_2.exists_supported_approximation N z (ε := ε / 4) (by positivity)
  set B := 2 * (N.card * (A : ℝ)) * (2 * ∑ v ∈ N, isi_100 ((z v).prime_weight_bound_of_uniform_estimate A))
  have hB : 0 ≤ B := by have := Finset.sum_nonneg fun v (_ : v ∈ N) => matrix_norm_nonneg ((z v).prime_weight_bound_of_uniform_estimate A); positivity
  refine ⟨(ε ^ 2 / (4 * (B + 1))) ^ 2, by positivity, fun O hO => ?_⟩
  have hr : √(Fin_101.eta_100 O) ≤ ε ^ 2 / (4 * (B + 1)) :=
    (Real.sqrt_le_sqrt hO).trans_eq (Real.sqrt_sq (by positivity))
  have hq : B * (ε ^ 2 / (4 * (B + 1))) ≤ (ε / 2) ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ε]
  have hmid := (PrimeMeasureBounds_2.sum_projection_sq_le p N (fun v => (z v).prime_weight_bound_of_uniform_estimate A) s A.coe_nonneg
    (fun v _ => Mri_100.bounded_filtration_truncate (z v) A) O).trans ((mul_le_mul_of_nonneg_left hr hB).trans hq)
  rw [pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero] at hmid
  have h1 := (dist_finite_modification_le p N (fun v => constant_coeff_mem_range_of_expansion ⊤ O le_top (z v)) (fun v => constant_coeff_mem_range_of_expansion ⊤ O le_top ((z v).prime_weight_bound_of_uniform_estimate A)) s).trans
    (Finset.sum_le_sum fun v _ => dist_projection_le ⊤ O le_top (z v) ((z v).prime_weight_bound_of_uniform_estimate A))
  have h3 := (dist_projection_le ⊤ O le_top _ _).trans (dist_finite_modification_le p N (fun v => (z v).prime_weight_bound_of_uniform_estimate A) z s)
  simp only [dist_comm ((z _).prime_weight_bound_of_uniform_estimate A)] at h3
  linarith [dist_triangle4 (finite_point_modification p N (fun v => constant_coeff_mem_range_of_expansion ⊤ O le_top (z v)) s)
    (finite_point_modification p N (fun v => constant_coeff_mem_range_of_expansion ⊤ O le_top ((z v).prime_weight_bound_of_uniform_estimate A)) s) (constant_coeff_mem_range_of_expansion ⊤ O le_top (finite_point_modification p N (fun v => (z v).prime_weight_bound_of_uniform_estimate A) s))
    (constant_coeff_mem_range_of_expansion ⊤ O le_top (finite_point_modification p N z s)), dist_comm (finite_point_modification p N (fun v => constant_coeff_mem_range_of_expansion ⊤ O le_top ((z v).prime_weight_bound_of_uniform_estimate A)) s)
    (constant_coeff_mem_range_of_expansion ⊤ O le_top (finite_point_modification p N (fun v => (z v).prime_weight_bound_of_uniform_estimate A) s))]
theorem dist_truncation_le_sum_dist (A : ℝ≥0) : dist (finite_point_modification p N z s) ((finite_point_modification p N z s).prime_weight_bound_of_uniform_estimate (N.card * A)) ≤
    2 * ∑ v ∈ N, dist (z v) ((z v).prime_weight_bound_of_uniform_estimate A) := by
  have hw : (finite_point_modification p N (fun v => (z v).prime_weight_bound_of_uniform_estimate A) s).BoundedFiltration ((N.card * A : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    exact PrimeMeasureBounds_2.finite_modification_bounded_filtration p N _ s fun v _ => Mri_100.bounded_filtration_truncate (z v) A
  exact (Mri_100.dist_truncation_le_twice_1 hw).trans (by gcongr; exact dist_finite_modification_le p N z _ s)
section Ultra
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → Fin_101.{0} K} {M' : Fin_101.{0} K} (U : Fin_101.UltraproductQuotient 𝒰 M M') {C : ℝ}
  (hC : ∀ i, (M i).paired_integrals_eq_diagonal ≤ C) (x : OnePoint K → ∀ i, (M i).F)
include hC
set_option linter.unusedSectionVars false in
theorem filter_family_point_modification (hx : ∀ v ∈ N, ultrafilter_family_condition 𝒰 (x v)) : ultrafilter_family_condition 𝒰 fun i => finite_point_modification p N (fun v => x v i) s := by
  intro ε hε
  obtain ⟨A, hA⟩ := eventually_dist_le_of_finite N hx (ε := ε / (2 * (N.card + 1))) (by positivity)
  refine ⟨N.card * A, hA.mono fun i hi => (dist_truncation_le_sum_dist p N _ s A).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hi) zero_le_two).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact card_le_twice_card_filter hε _
theorem ultralimit_finite_modification (hx : ∀ v ∈ N, ultrafilter_family_condition 𝒰 (x v)) (y : OnePoint K → BoundedLieFiltration M') (hy : ∀ v ∈ N, represents_ultralimit U (x v) (y v)) :
    represents_ultralimit U (fun i => finite_point_modification p N (fun v => x v i) s) (finite_point_modification p N y s) := by
  obtain ⟨L, hL⟩ := ultrafilter_family_condition.exists_ultralimit_representative U hC (filter_family_point_modification p N s hC x hx)
  suffices e : L = finite_point_modification p N y s from e ▸ hL
  refine eq_of_forall_dist_le fun ε hε => ?_
  set δ := ε / (2 * (N.card + 1))
  obtain ⟨e, R, w, hw, h_loc_19040⟩ := PrimeMeasureBounds_2.witt_matrix_estimate p N hC hx (ε := δ) (by positivity)
  have hc : ((p : ℝ≥0) ^ e)⁻¹ ≠ 0 := inv_ne_zero
    (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  have h_loc_12871 : ∀ v, ultrafilter_family_condition 𝒰 (w v) := fun v => ultrafilter_condition_of_bounded_filtration fun i => PrimeMeasureBounds_2.bounded_of_integral_filtration (hw v i)
  have h_loc_12648 : ∀ v, ultrafilter_family_condition 𝒰 fun i => ((p : ℝ≥0) ^ e)⁻¹ • w v i := fun v =>
    ultrafilter_condition_of_bounded_filtration (R := ((p : ℝ≥0) ^ e)⁻¹ * R) fun i => by
      rw [NNReal.coe_mul]; exact (PrimeMeasureBounds_2.bounded_of_integral_filtration (hw v i)).smul _
  choose y' hy' using fun v => ultrafilter_family_condition.exists_ultralimit_representative U hC (h_loc_12871 v)
  have d1 : dist L (finite_point_modification p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) ≤ N.card * δ := by
    refine represents_ultralimit.dist_le_of_approx_minimizers hC (filter_family_point_modification p N s hC x hx) (filter_family_point_modification p N s hC _ fun v _ => h_loc_12648 v) hL
      (PrimeMeasureBounds_2.limit_scaled_finite_point_modification p N s (fun v _ i => hw v i) (fun v _ => hy' v) e) (h_loc_19040.mono fun i hi => ?_)
    refine (dist_finite_modification_le p N _ _ s).trans ((Finset.sum_le_sum hi).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have d2 : dist (finite_point_modification p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) (finite_point_modification p N y s) ≤ N.card * δ := by
    refine (dist_finite_modification_le p N _ _ s).trans
      ((Finset.sum_le_sum fun v wed_100 => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    rw [dist_comm]
    exact represents_ultralimit.dist_le_of_approx_minimizers hC (hx v wed_100) (h_loc_12648 v) (hy v wed_100) ((hy' v).smul hc) (h_loc_19040.mono fun i hi => hi v wed_100)
  linarith [dist_triangle L (finite_point_modification p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) (finite_point_modification p N y s),
    card_le_twice_card_filter hε N.card]
omit hC [Infinite K] in
theorem _root_.Ari_102.weighted_atlas_transform.represents_ultralimit_iff_eq {x : ∀ i, (M i).F} (hx : Mri_100.ultrafilter_family_condition 𝒰 x) (y : M'.F) : represents_ultralimit U x y ↔ y = U.uniform_bound_of_projective_generators x := by
  have h : represents_ultralimit U x (U.uniform_bound_of_projective_generators x) := ultralimit_step_eq_infi.2 fun a => (U.submodule_ultraproduct_quotient Unit).ultrafilter_step hx a
  exact ⟨fun h' => h'.plane_interpolation_bound h, fun e => e ▸ h⟩
theorem finite_modification_preserves_generators (hx : ∀ v ∈ N, Mri_100.ultrafilter_family_condition 𝒰 (x v)) :
    finite_point_modification p N (fun v => U.uniform_bound_of_projective_generators (x v)) s = U.uniform_bound_of_projective_generators fun i => finite_point_modification p N (fun v => x v i) s :=
  (represents_ultralimit_iff_eq U (filter_family_point_modification p N s hC x hx) _).1
    (ultralimit_finite_modification p N s U hC x hx _ fun v wed_100 => (represents_ultralimit_iff_eq U (hx v wed_100) _).2 rfl)
end Ultra
theorem filtration_step_cases {I : Type} {𝒰 : Ultrafilter I} (C : I → M.DescendingFiltration) {M' : Fin_101.{0} K}
    (U : Fin_101.UltraproductQuotient 𝒰 (fun i => (C i).transfer_invariant_valuation_predicate) M') {V : BoundedLieFiltration M}
    (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t)
    (h : matrix_family_bilinear_form V (finite_point_modification p N z s) ≤ ∑ v ∈ N, matrix_family_bilinear_form V (z v)) :
    (U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map).adjoint_sub_eq_smul_imaginary_unit (finite_point_modification p N z s) =
      finite_point_modification p N (fun v => (U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map).adjoint_sub_eq_smul_imaginary_unit (z v)) s := by
  have hgr : ∀ i, (C i).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (finite_point_modification p N z s) = finite_point_modification p N (fun v => (C i).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (z v)) s := fun i =>
    filtration_map_finite_modification p N z s (C i) fun j => by
      rcases hC i j with hj | hj | ⟨t, hj⟩ <;> rw [hj]
      · simp only [Mri_100.pairing_top_eq, projection_finite_modification, le_refl]
      · simp only [Mri_100.residual_bot, bilinear_form_zero_left, Finset.sum_const_zero, le_refl]
      · exact filtration_bilinear_form_bound p N z s h t
  have h_loc_18941 : ∀ i, (C i).transfer_invariant_valuation_predicate.paired_integrals_eq_diagonal ≤ M.paired_integrals_eq_diagonal := fun i => by
    have hlg := (C i).siegel_value_le_of_polynomial_map.rank_transport_eq Unit ⊤; rw [(C i).siegel_value_le_of_polynomial_map.top_valuation_decomposition Unit] at hlg; exact hlg.le
  rw [Fin_101.UltraproductQuotient.induced_map_apply U _ (finite_point_modification p N z s), funext hgr, ← finite_modification_preserves_generators p N s U h_loc_18941 (fun v i => (C i).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (z v))
    fun v _ => Fin_101.UltraproductQuotient.ultrafilter_family_apply (𝒰 := 𝒰) (fun i => (C i).siegel_value_le_of_polynomial_map) (z v)]
  exact finite_point_modification_congr p N _ _ s fun v _ => (Fin_101.UltraproductQuotient.induced_map_apply U _ (z v)).symm
end Ari_102.PrimeLocalAnalysis

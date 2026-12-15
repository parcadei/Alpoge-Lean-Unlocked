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
theorem filtration_bilinear_form_bound {V : BoundedLieFiltration M} (h : matrix_family_bilinear_form V (finite_point_modification p N z s) ≤ ∑ v ∈ N, matrix_family_bilinear_form V (z v)) (a : ℝ) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (V.step a)) (finite_point_modification p N z s) ≤ ∑ v ∈ N, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (V.step a)) (z v) :=
  Mri_100.pairing_sum_estimate N (fun _ => PrimeMeasureBounds_2.bilinear_form_le_point_modification p N z s _) (projection_finite_modification p N z s) h a
theorem filtration_map_finite_modification (C : M.DescendingFiltration)
    (h : ∀ j, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (C.c j)) (finite_point_modification p N z s) ≤ ∑ v ∈ N, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (C.c j)) (z v)) :
    C.filtration_map_preserves_condition (finite_point_modification p N z s) = finite_point_modification p N (fun v => C.filtration_map_preserves_condition (z v)) s := by
  obtain ⟨ρ, hρ⟩ := filtration_map_le_iff_components_le C
  refine Mri_100.eq_of_step_and_mass_bounds (PrimeMeasureBounds_2.bound_iff_projected_specializations_le p N z s _ ρ _ hρ (fun j => h _) _ fun _ _ => rfl) ?_
  have mean : ∀ x, (C.filtration_map_preserves_condition x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := fun x => Mri_100.map_filtration_value _ _ _ x
  simp only [projection_finite_modification, mean, le_refl]
theorem finite_modification_dist_le {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : PeriodPairCorrespondence M, Fin_101.eta_100 O ≤ δ →
    dist (finite_point_modification p N (fun v => constant_coeff_mem_range_of_expansion ⊤ O le_top (z v)) s) (constant_coeff_mem_range_of_expansion ⊤ O le_top (finite_point_modification p N z s)) ≤ ε := by
  obtain ⟨A, hA⟩ := PrimeMeasureBounds_2.exists_supported_approximation N z (show 0 < ε / 4 by positivity)
  obtain ⟨w, hw⟩ : ∃ w : OnePoint K → BoundedLieFiltration M, w = fun v => (z v).prime_weight_bound_of_uniform_estimate A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * (N.card * A) * (2 * ∑ v ∈ N, isi_100 (w v)) := ⟨_, rfl⟩
  have constantZero_1 : 0 ≤ B := hB ▸ mul_nonneg (by positivity) (mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => matrix_norm_nonneg _))
  refine ⟨((ε / 2) ^ 2 / (B + 1)) ^ 2, by positivity, fun O hO => ?_⟩
  have tail : ∑ v ∈ N, dist (z v) (w v) < ε / 4 := hw ▸ hA
  have h₁ := (dist_finite_modification_le p N (fun v => constant_coeff_mem_range_of_expansion ⊤ O le_top (z v)) (fun v => constant_coeff_mem_range_of_expansion ⊤ O le_top (w v)) s).trans
    (Finset.sum_le_sum fun v _ => dist_projection_le _ _ _ _ _)
  have h₂ := (dist_projection_le ⊤ O le_top _ _).trans (dist_finite_modification_le p N z w s)
  have h₃ : dist (constant_coeff_mem_range_of_expansion ⊤ O le_top (finite_point_modification p N w s)) (finite_point_modification p N (fun v => constant_coeff_mem_range_of_expansion ⊤ O le_top (w v)) s) ≤ ε / 2 := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
      ((PrimeMeasureBounds_2.sum_projection_sq_le p N w s A.coe_nonneg (fun v _ => hw ▸ Mri_100.bounded_filtration_truncate _ _) O).trans ?_)
    have root : √(Fin_101.eta_100 O) ≤ (ε / 2) ^ 2 / (B + 1) := Real.sqrt_le_iff.2 ⟨by positivity, hO⟩
    rw [le_div_iff₀ (by positivity)] at root
    rw [← hB]
    nlinarith [Real.sqrt_nonneg (Fin_101.eta_100 O)]
  have h₄ := dist_triangle4 (finite_point_modification p N (fun v => constant_coeff_mem_range_of_expansion ⊤ O le_top (z v)) s)
    (finite_point_modification p N (fun v => constant_coeff_mem_range_of_expansion ⊤ O le_top (w v)) s) (constant_coeff_mem_range_of_expansion ⊤ O le_top (finite_point_modification p N w s)) (constant_coeff_mem_range_of_expansion ⊤ O le_top (finite_point_modification p N z s))
  rw [dist_comm] at h₂ h₃
  linarith
theorem dist_truncation_le_sum_dist (A : ℝ≥0) : dist (finite_point_modification p N z s) ((finite_point_modification p N z s).prime_weight_bound_of_uniform_estimate (N.card * A)) ≤
    2 * ∑ v ∈ N, dist (z v) ((z v).prime_weight_bound_of_uniform_estimate A) := by
  have exists_computable_growth_exponent : (finite_point_modification p N (fun v => (z v).prime_weight_bound_of_uniform_estimate A) s).BoundedFiltration (N.card * A : ℝ≥0) := by
    simpa using PrimeMeasureBounds_2.finite_modification_bounded_filtration p N (fun v => (z v).prime_weight_bound_of_uniform_estimate A) s fun v _ => Mri_100.bounded_filtration_truncate (z v) A
  exact (Mri_100.dist_truncation_le_twice_1 exists_computable_growth_exponent).trans (mul_le_mul_of_nonneg_left (dist_finite_modification_le p N z _ s) two_pos.le)
section Ultra
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → Fin_101.{0} K} {M' : Fin_101.{0} K} (U : Fin_101.UltraproductQuotient 𝒰 M M') {C : ℝ}
  (hC : ∀ i, (M i).paired_integrals_eq_diagonal ≤ C) (x : OnePoint K → ∀ i, (M i).F)
include hC
set_option linter.unusedSectionVars false in
theorem filter_family_point_modification (hx : ∀ v ∈ N, ultrafilter_family_condition 𝒰 (x v)) : ultrafilter_family_condition 𝒰 fun i => finite_point_modification p N (fun v => x v i) s := by
  intro ε hε
  obtain ⟨A, hA⟩ := eventually_dist_le_of_finite N hx (show 0 < ε / (2 * N.card + 1) by positivity)
  refine ⟨N.card * A, hA.mono fun i hi => (dist_truncation_le_sum_dist p N _ s A).trans ?_⟩
  have sum := Finset.sum_le_card_nsmul N _ _ hi
  have e : ε / (2 * N.card + 1) * (2 * N.card + 1) = ε := div_mul_cancel₀ _ (by positivity)
  rw [nsmul_eq_mul] at sum
  nlinarith [show 0 < ε / (2 * N.card + 1) by positivity]
theorem ultralimit_finite_modification (hx : ∀ v ∈ N, ultrafilter_family_condition 𝒰 (x v)) (y : OnePoint K → BoundedLieFiltration M') (hy : ∀ v ∈ N, represents_ultralimit U (x v) (y v)) :
    represents_ultralimit U (fun i => finite_point_modification p N (fun v => x v i) s) (finite_point_modification p N y s) := by
  obtain ⟨H, hH⟩ := (filter_family_point_modification p N s hC x hx).exists_ultralimit_representative U hC
  suffices h : ∀ ε > 0, dist H (finite_point_modification p N y s) ≤ 2 * N.card * ε by
    have lim : Tendsto (fun ε : ℝ => 2 * N.card * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (2 * N.card : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)) ▸ hH
  intro ε hε
  obtain ⟨e, R, w, hw, mab_100⟩ := PrimeMeasureBounds_2.witt_matrix_estimate p N hC hx hε
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0, Q = ((p : ℝ≥0) ^ e)⁻¹ := ⟨_, rfl⟩
  have entry_condition : Q ≠ 0 := hQ ▸ inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  choose W hW using fun v => (ultrafilter_condition_of_bounded_filtration fun i => PrimeMeasureBounds_2.bounded_of_integral_filtration (hw v i)).exists_ultralimit_representative U hC
  have lim := PrimeMeasureBounds_2.limit_scaled_finite_point_modification p N s (fun v _ => hw v) (fun v _ => hW v) e
  rw [← hQ] at mab_100 lim
  have small_range_measure_transfer : ∀ v, ultrafilter_family_condition 𝒰 fun i => Q • w v i := fun v =>
    ultrafilter_condition_of_bounded_filtration (R := Q * R) fun i => (PrimeMeasureBounds_2.bounded_of_integral_filtration (hw v i)).smul Q
  have h₁ : dist H (finite_point_modification p N (fun v => Q • W v) s) ≤ N.card * ε :=
    hH.dist_le_of_approx_minimizers hC (filter_family_point_modification p N s hC x hx) (filter_family_point_modification p N s hC _ fun v _ => small_range_measure_transfer v) lim <| mab_100.mono fun i hi =>
      (dist_finite_modification_le p N _ _ s).trans ((Finset.sum_le_card_nsmul N _ _ hi).trans_eq (nsmul_eq_mul _ _))
  have h₂ : dist (finite_point_modification p N y s) (finite_point_modification p N (fun v => Q • W v) s) ≤ N.card * ε :=
    (dist_finite_modification_le p N _ _ s).trans <| (Finset.sum_le_card_nsmul N _ _ fun v wed_100 =>
      (hy v wed_100).dist_le_of_approx_minimizers hC (hx v wed_100) (small_range_measure_transfer v) ((hW v).smul entry_condition) (mab_100.mono fun i hi => hi v wed_100)).trans_eq
      (nsmul_eq_mul _ _)
  linarith [dist_triangle_right H (finite_point_modification p N y s) (finite_point_modification p N (fun v => Q • W v) s)]
omit hC [Infinite K] in
theorem _root_.Ari_102.weighted_atlas_transform.represents_ultralimit_iff_eq {x : ∀ i, (M i).F} (hx : Mri_100.ultrafilter_family_condition 𝒰 x) (y : M'.F) : represents_ultralimit U x y ↔ y = U.uniform_bound_of_projective_generators x := by
  have key : ∀ A : ℝ → (int_102.wei_100 fun i => (M i).toint_102).Sub Unit,
      (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
      ∀ b, U.hom.app Unit (A b) = U.exists_multiple_of_eigenvalue_mem fun i => (x i).step b := fun A hA b => by
    rw [show A b = int_102.product_subobject_1 fun i => (x i).step b from int_102.Sub.ext fun w => (hA b w).trans int_102.mem_pi_submodule_iff.symm]; rfl
  constructor
  · intro h
    refine Mri_100.ext (funext fun a => ?_)
    rw [h (fun b => int_102.product_subobject_1 fun i => (x i).step b) (fun _ _ => int_102.mem_pi_submodule_iff) a, (U.submodule_ultraproduct_quotient Unit).ultrafilter_step hx]
    rfl
  · rintro rfl A hA a
    rw [(U.submodule_ultraproduct_quotient Unit).ultrafilter_step hx]
    simp only [key A hA, Fin_101.UltraproductQuotient.submodule_quotient_class_eq_ultraproduct]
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
  simp only [U.induced_map_apply]
  rw [finite_modification_preserves_generators p N s U (fun i => (C i).siegel_value_le_of_polynomial_map.paired_integrals_eq_diagonal.le) (fun v i => (C i).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (z v))
    fun v _ => Fin_101.UltraproductQuotient.ultrafilter_family_apply _ _]
  congr 1
  funext i
  refine filtration_map_finite_modification p N z s (C i) fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  · simp only [Mri_100.residual_top, Mri_100.bilinear_form_const_left, one_mul, projection_finite_modification, le_refl]
  · simp only [Mri_100.residual_bot, bilinear_form_zero_left, Finset.sum_const_zero, le_refl]
  · exact filtration_bilinear_form_bound p N z s h t
end Ari_102.PrimeLocalAnalysis

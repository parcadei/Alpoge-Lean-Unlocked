module

public import P.ExistsIntegralSpanGenerators_M98678
public import P.PrimePowPos_M23016

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_2
open MetricCone weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z : OnePoint K → BoundedLieFiltration M) (s : OnePoint K)

omit [Infinite K] in
theorem filtration_step_mono {M' : Fin_101.{0} K} (π : FiniteRankMeasureHom M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (R : ℕ) (a : ℝ) :
    π.app Unit ((filtration_eq_self_of_bounded R x).step a) ≤ (filtration_eq_self_of_bounded R y).step a := by
  simp only [filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step]
  split_ifs
  exacts [le_top, h _, (π.app_bot Unit).le]

theorem projection_backward_orbit_step_le {M' : Fin_101.{0} K} (π : FiniteRankMeasureHom M M') (Λ : ThresholdIndexedPath K) (z' : OnePoint K → BoundedLieFiltration M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (f : ℕ) (a : ℝ) :
    π.app Unit ((backward_orbit_weight Λ N z s f).step a) ≤ (backward_orbit_weight Λ N z' s f).step a := by
  classical
  have hQ : Λ.Q f ≠ 0 := (Λ.re_quadratic_form_pos f).ne'
  rw [backward_orbit_weight, backward_orbit_weight, Mri_100.smul_step_bounds (inv_ne_zero hQ), Mri_100.smul_step_bounds (inv_ne_zero hQ)]
  refine π.projection_app_unit (backward_orbit_data Λ N z f) (backward_orbit_data Λ N z' f) rfl (fun v b => ?_) (one_point_factor_ne_zero _) _
  refine filtration_step_mono π (fun c => ?_) _ b
  rw [Mri_100.smul_step_bounds hQ, Mri_100.smul_step_bounds hQ]
  obtain ⟨w, hw, e⟩ := Finset.mem_image.1 (Finset.equivFin _ |>.symm v).2
  refine hz _ ?_ _
  rwa [← e, ThresholdIndexedPath.up_specialization]

theorem lax {M' : Fin_101.{0} K} (π : FiniteRankMeasureHom M M') (z' : OnePoint K → BoundedLieFiltration M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (a : ℝ) :
    π.app Unit ((finite_point_modification p N z s).step a) ≤ (finite_point_modification p N z' s).step a :=
  Mri_100.filtration_limit_comparison (π.app Unit).mono (fun _ _ h => π.exists_eval_growth_lipschitz h) (tendsto_finite_point_modification_1 p N z s) (tendsto_finite_point_modification_1 p N z' s)
    (projection_backward_orbit_step_le N z s π _ z' hz) a

theorem bilinear_form_le_point_modification (V : BoundedLieFiltration M) : ∑ v ∈ N, matrix_family_bilinear_form V (z v) ≤ matrix_family_bilinear_form V (finite_point_modification p N z s) := by
  simpa only [matrix_family_pairing_comm V] using sum_pairing_le_modified_pairing p N z s V

theorem point_modification_projection_identity (A : PeriodPairCorrespondence M) (hA : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top A) (finite_point_modification p N z s) ≤ ∑ v ∈ N, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top A) (z v)) :
    finite_point_modification p N (fun v => constant_coeff_mem_range_of_expansion A ⊥ bot_le (z v)) s = constant_coeff_mem_range_of_expansion A ⊥ bot_le (finite_point_modification p N z s) := by
  obtain ⟨π, hπ⟩ := lift_specialization_eq_inf A
  refine Mri_100.eq_of_step_and_mass_bounds (fun a => ?_) ?_
  · have := lax p N (fun v => constant_coeff_mem_range_of_expansion A ⊥ bot_le (z v)) s π z (fun v _ b => by rw [expansion_step_eq_specialization, hπ]; exact inf_le_left) a
    obtain ⟨T, hT⟩ := residue_specialization_surjective_1 A ⊥ bot_le Unit ((finite_point_modification p N (fun v => constant_coeff_mem_range_of_expansion A ⊥ bot_le (z v)) s).step a)
    rw [← hT, hπ, submodule_sum_unit] at this
    rw [← hT, ← specialization_inf_left]
    exact (exists_residue_specialization A ⊥ bot_le Unit).mono this
  · simpa only [projection_finite_modification, pairing_difference_formula, Mri_100.residual_bot, bilinear_form_zero_left, sub_zero] using hA

theorem bound_iff_projected_specializations_le {M' : Fin_101.{0} K} {J : Type} (A : J → PeriodPairCorrespondence M) (ρ : ∀ j, FiniteRankMeasureHom (sq_le_sum_norm_pow_sq (A j) ⊥ bot_le) M')
    (transfer_invariant_valuation_predicate : PeriodPairCorrespondence M → PeriodPairCorrespondence M') (hgr : ∀ S H, transfer_invariant_valuation_predicate S ≤ H ↔ ∀ j, (ρ j).app Unit (exists_residue_specialization (A j) ⊥ bot_le Unit S) ≤ H)
    (hA : ∀ j, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (A j)) (finite_point_modification p N z s) ≤ ∑ v ∈ N, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (A j)) (z v))
    (z' : OnePoint K → BoundedLieFiltration M') (hz : ∀ v a, (z' v).step a = transfer_invariant_valuation_predicate ((z v).step a)) (a : ℝ) :
    transfer_invariant_valuation_predicate ((finite_point_modification p N z s).step a) ≤ (finite_point_modification p N z' s).step a := by
  refine (hgr _ _).2 fun j => ?_
  rw [← expansion_step_eq_specialization, ← point_modification_projection_identity p N z s (A j) (hA j)]
  exact lax p N _ s (ρ j) z' (fun v _ b => (hgr _ _).1 (hz v b).ge j) a

theorem finite_modification_bounded_filtration {R : ℝ} (hz : ∀ v ∈ N, (z v).BoundedFiltration R) : (finite_point_modification p N z s).BoundedFiltration (N.card * R) := by
  have const : ∀ c : ℝ, finite_point_modification p N (fun _ => (Mri_100.const c : BoundedLieFiltration M)) s = Mri_100.const (N.card * c) := fun c => by
    have := finite_modification_translate_sum p N (fun _ => (0 : BoundedLieFiltration M)) s fun _ => c
    simpa only [finite_point_modification_zero, Mri_100.scalar_action_preserves_constants, Finset.sum_const, nsmul_eq_mul] using this
  refine Mri_100.exists_constant_step_bounds.2 ⟨fun a => ?_, fun a => ?_⟩
  · rw [← mul_neg, ← const]
    exact finite_point_step_mono p N _ _ s (fun v wed_100 => (Mri_100.exists_constant_step_bounds.1 (hz v wed_100)).1) a
  · rw [← const]
    exact finite_point_step_mono p N _ _ s (fun v wed_100 => (Mri_100.exists_constant_step_bounds.1 (hz v wed_100)).2) a

theorem sum_projection_sq_le {R : ℝ} (hR : 0 ≤ R) (hz : ∀ v ∈ N, (z v).BoundedFiltration R) (O : PeriodPairCorrespondence M) :
    dist (constant_coeff_mem_range_of_expansion ⊤ O le_top (finite_point_modification p N z s)) (finite_point_modification p N (fun v => constant_coeff_mem_range_of_expansion ⊤ O le_top (z v)) s) ^ 2 ≤
      2 * (N.card * R) * (2 * ∑ v ∈ N, isi_100 (z v)) * √(Fin_101.eta_100 O) := by
  obtain ⟨π, hπ⟩ := exists_quotient_projection O
  have le := lax p N z s π (fun v => constant_coeff_mem_range_of_expansion ⊤ O le_top (z v)) fun v _ a => by rw [hπ, expansion_step_eq_specialization]
  rw [hπ] at le
  refine (Mri_100.filtration_coordinate_difference_bound (projection_preserves_bounded_filtration _ _ _ (finite_modification_bounded_filtration p N z s hz))
    (finite_modification_bounded_filtration p N _ s fun v wed_100 => projection_preserves_bounded_filtration _ _ _ (hz v wed_100)) le).trans ?_
  rw [mul_assoc (2 * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h_loc_21389 : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top O) = √(Fin_101.eta_100 O) := by
    rw [← Fin_101.val_eq_ratio_multiplier, ← Mri_100.sq_eq_val, Real.sqrt_sq (matrix_norm_nonneg _)]
  have h₁ : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top O) (finite_point_modification p N z s) ≤ √(Fin_101.eta_100 O) * ∑ v ∈ N, isi_100 (z v) :=
    (le_abs_self _).trans ((abs_bilinear_form_le_1 _ _).trans
      (h_loc_21389 ▸ mul_le_mul_of_nonneg_left (finite_modification_le_sum p N z s) (matrix_norm_nonneg _)))
  have h₂ : -∑ v ∈ N, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top O) (z v) ≤ √(Fin_101.eta_100 O) * ∑ v ∈ N, isi_100 (z v) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (neg_le_abs _).trans (h_loc_21389 ▸ abs_bilinear_form_le_1 _ _)
  simp only [projection_finite_modification, pairing_difference_formula, Mri_100.residual_top, Mri_100.bilinear_form_const_left, one_mul, Finset.sum_sub_distrib]
  linarith

omit [Infinite K] in
theorem exists_supported_approximation {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∑ v ∈ N, dist (z v) ((z v).prime_weight_bound_of_uniform_estimate A) < ε := by
  have := tendsto_finsetSum N fun v _ => Mri_100.tendsto_dist_approx_zero (z v)
  rw [Finset.sum_const_zero] at this
  obtain ⟨n, hn⟩ := (this.eventually_lt_const hε).exists
  exact ⟨n, hn⟩

end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_2

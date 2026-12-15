module

public import P.AlgebraicRelationOfCofiniteSpecializat_M87624
public import P.BoundedAevalOfCommonDenominator_M77634
public import P.GeodesicFunctionalEstimate_M83922
import P.InfStepLeSumStep_M77897
import P.FiltrationSumProjection_M65838

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
open weighted_atlas_transform MetricCone
variable {K : Type} [Field K] {M : Fin_101.{0} K} {m : ℕ}

theorem stab_iff_maps_to {f : M.toint_102.admissible_endomorphisms} {T : M.Sub Unit} : Stab f T ↔ ∀ x ∈ bounded_aeval_of_common_denominator T, f.1 x ∈ bounded_aeval_of_common_denominator T :=
  ⟨fun h _ hx => h ⟨_, hx, rfl⟩, fun h => by rintro _ ⟨x, hx, rfl⟩; exact h (x ()) hx⟩
theorem image_membership_criterion {f : M.toint_102.admissible_endomorphisms} {T : M.Sub Unit} {y : M.W} :
    y ∈ bounded_aeval_of_common_denominator (T.transform_submodule f) ↔ ∃ x ∈ bounded_aeval_of_common_denominator T, f.1 x = y :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨fun _ => x, hx, funext fun _ => e⟩⟩

section Cells
variable {G : SquareSummableGrading M}
theorem projection_zero_outside_interval (hG : G.DifferentialComparisonFamily m) {i : ℤ} (hi : i ∉ Finset.Ico (-(m : ℤ)) m) : G.π i = 0 :=
  hG i (by rw [Finset.mem_Ico] at hi; omega)
theorem binary_eval_eq_sum (hG : G.DifferentialComparisonFamily m) (f : ℤ → K) : G.fif_100 f = ∑ i ∈ Finset.Ico (-(m : ℤ)) m, f i • G.π i := by
  refine G.ext_of_mul_proj_eq fun j => ?_
  rw [G.spectral_sum_mul_projection, Finset.sum_mul, Finset.sum_eq_single j, smul_mul_assoc, G.idem]
  · intro i _ hi
    rw [smul_mul_assoc, G.ske_100 i j hi, _root_.smul_zero]
  · intro hj
    rw [projection_zero_outside_interval hG hj, mul_zero]
theorem sum_projections_apply (hG : G.DifferentialComparisonFamily m) (x : M.W) : ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (G.π i).1 x = x := by
  have h := congrArg (fun f : M.toint_102.admissible_endomorphisms => f.1 x) ((binary_eval_eq_sum hG 1).symm.trans G.finite_family_bound_one)
  simpa [LinearMap.sum_apply] using h
theorem projection_mem_local_bound (i : ℤ) (x : M.W) : (G.π i).1 x ∈ bounded_aeval_of_common_denominator (G.finrank_le_sum_local_contributions i) :=
  complexity_bound_mono (le_iSup₂ (f := fun l (_ : l ≥ i) => res_100 (G.π l)) i le_rfl) (image_membership_criterion.2 ⟨x, trivial, rfl⟩)
theorem projection_eq_zero_of_filtration_mem {i j : ℤ} (h : i < j) {x : M.W} (hx : x ∈ bounded_aeval_of_common_denominator (G.finrank_le_sum_local_contributions j)) : (G.π i).1 x = 0 := by
  have : (G.finrank_le_sum_local_contributions j).transform_submodule (G.π i) ≤ ⊥ := by
    rw [G.transform_tail_eq_supremum]
    refine iSup₂_le fun l hl => le_of_test_set_subset fun y hy => ?_
    obtain ⟨y', -, rfl⟩ := image_membership_criterion.1 hy
    rw [G.ske_100 i l (by omega)]
    exact zero_mem _
  exact congrFun (show (fun _ : Unit => (G.π i).1 x) = 0 from complexity_bound_mono this (image_membership_criterion.2 ⟨x, hx, rfl⟩)) ()
theorem scaled_coordinate_weight_step {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    (((2 * n : ℕ) : ℝ≥0) • G.coordinate_weight).step a = G.finrank_le_sum_local_contributions ⌈a / (2 * n) - 1 / 2⌉ := by
  rw [Mri_100.smul_step_bounds (by positivity)]
  push_cast
  rfl
theorem mem_scaled_step_of_projection (n : ℕ) (i : ℤ) (x : M.W) :
    (G.π i).1 x ∈ bounded_aeval_of_common_denominator ((((2 * n : ℕ) : ℝ≥0) • G.coordinate_weight).step (n * (2 * i + 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Mri_100.zero_step, mem_unit_submodule_iff]
  · have : (n : ℝ) * (2 * i + 1) / (2 * n) - 1 / 2 = i := by field_simp; ring
    rw [scaled_coordinate_weight_step hn, this, Int.ceil_intCast]
    exact projection_mem_local_bound i x
theorem step_le_of_projection_ne_zero {n : ℕ} {a : ℝ} {x : M.W} (hx : x ∈ bounded_aeval_of_common_denominator ((((2 * n : ℕ) : ℝ≥0) • G.coordinate_weight).step a)) {i : ℤ}
    (hi : (G.π i).1 x ≠ 0) : a ≤ n * (2 * i + 1) := by
  by_contra! ha
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, mul_zero, MetricCone.nnreal_zero_smul] at ha hx
    rw [Mri_100.zero_step, ite_eq_right ha.not_ge] at hx
    exact hi (by rw [show x = 0 from congrFun (show (fun _ : Unit => x) = 0 from hx) (), map_zero])
  · rw [scaled_coordinate_weight_step hn] at hx
    refine hi (projection_eq_zero_of_filtration_mem (Int.lt_ceil.2 ?_) hx)
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    linarith
end Cells

section Pre
variable {S : GradedOperatorFamilies M} (hS : S.toSquareSummableGrading.DifferentialComparisonFamily m)
include hS
theorem mul_vec_eq_derivative_sum (α : K) : S.u α = ∑ l ∈ Finset.range (2 * m + 1), α ^ l • S.U l := by
  refine S.toSquareSummableGrading.ext_of_mul_proj_eq fun j => S.toSquareSummableGrading.ext_of_projections fun i => ?_
  have off (l : ℕ) (h : i + l ≠ j) : S.π i * (α ^ l • S.U l * S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, S.nat_degree_le_of_embedding, mul_assoc, S.ske_100 _ _ h, mul_zero, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge j i with h | h
  · rw [S.update_mem_of_im_gt α i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.proj_mul_u_mul_proj, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      S.nat_degree_le_of_embedding, mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge i (-m) with hi | hi
    · rw [hS i (.inl hi), zero_mul]
    · rw [hS (i + l) (.inr (by omega)), mul_zero, mul_zero]
theorem valuation_eq_exp_neg_valuation_exponent (β : K) : S.v β = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • S.V l := by
  refine S.toSquareSummableGrading.ext_of_mul_proj_eq fun j => S.toSquareSummableGrading.ext_of_projections fun i => ?_
  have off (l : ℕ) (h : i ≠ j + l) : S.π i * (β ^ l • S.V l * S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← S.projection_mul_eq_mul_projection, ← mul_assoc, S.ske_100 _ _ h, zero_mul, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge i j with h | h
  · rw [S.off_diagonal_vanishes β i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.proj_mul_v_mul_proj, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← S.projection_mul_eq_mul_projection,
      ← mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge j (-m) with hj | hj
    · rw [hS j (.inl hj), mul_zero, mul_zero]
    · rw [hS (j + l) (.inr (by omega)), zero_mul]
end Pre

variable (S : SpecialLinearAction M)
def polynomial_representation_of_comparison (hS : S.toSquareSummableGrading.DifferentialComparisonFamily m) : PolynomialSLRepresentation K M.W m where
  π i := (S.π i).1
  U l := (S.U l).1
  V l := (S.V l).1
  ρ := (Units.map M.toint_102.admissible_endomorphisms.val.toRingHom.toMonoidHom).comp S.ρ
  representation_eq_sum_smul α := (congrArg Subtype.val ((S.representation_eq_sum_smul α).trans (mul_vec_eq_derivative_sum hS α))).trans (by simp)
  unipotent_expansion β := (congrArg Subtype.val ((S.unipotent_expansion β).trans (valuation_eq_exp_neg_valuation_exponent hS β))).trans (by simp)
  torus_weight_expansion t := (congrArg Subtype.val ((S.torus_weight_expansion t).trans (binary_eval_eq_sum hS _))).trans (by simp)

theorem differential_cover_transform [Infinite K] (hS : S.toSquareSummableGrading.DifferentialComparisonFamily m) : ∃ R : SubmoduleLimitModel K M.W m, R.toPolynomialSLRepresentation = polynomial_representation_of_comparison S hS := by
  obtain ⟨ϱ, h₁, h₂, h₃, h₄, h₅⟩ := (polynomial_representation_of_comparison S hS).exists_extrema_of_bounded_zpow
  exact ⟨⟨polynomial_representation_of_comparison S hS, fun i => congrArg Subtype.val (S.idem i), fun i j h => congrArg Subtype.val (S.ske_100 i j h),
    fun i hi => congrArg Subtype.val (projection_zero_outside_interval hS hi), fun i l => congrArg Subtype.val (S.projection_mul_eq_mul_projection i l),
    ϱ, h₁, h₂, h₃, h₄, h₅⟩, rfl⟩

theorem uniform_test_bounds_transfer (hS : S.toSquareSummableGrading.DifferentialComparisonFamily m) {T : M.Sub Unit} (hT : S.UniformTestBounds T) : (polynomial_representation_of_comparison S hS).UniformTestBounds (bounded_aeval_of_common_denominator T) :=
  fun l => ⟨stab_iff_maps_to.1 (hT.2 l).1, stab_iff_maps_to.1 (hT.2 l).2⟩

theorem mem_scaled_factorization_step (g : SpecialLinearGroup (Fin 2) K) (n : ℕ) {y : M.F} {a : ℝ} (hy : S.UniformTestBounds (y.step a)) (i : ℤ)
    {x : M.W} (hx : x ∈ bounded_aeval_of_common_denominator (y.step a)) : (S.ρ g).1.1 ((S.π i).1 x) ∈
      bounded_aeval_of_common_denominator ((((2 * n : ℕ) : ℝ≥0) • exists_generic_factorization (S.ρ g) S.toSquareSummableGrading.coordinate_weight ⊞₂ y).step (n * (2 * i + 1) + a)) := by
  refine complexity_bound_mono (Mri_100.inf_step_le_sum_step_1 _ _ _ _) ⟨?_, stab_iff_maps_to.1 (S.stabilizes_of_uniform_bounds hy g) _ (stab_iff_maps_to.1 (hy.1 i) x hx)⟩
  rw [← factorization_smul, step_transform]
  exact image_membership_criterion.2 ⟨_, mem_scaled_step_of_projection n i x, rfl⟩

theorem projection_factorization (u : M.toint_102.admissible_endomorphismsˣ) (x : M.F) : (exists_generic_factorization u x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [exists_generic_factorization, Fin_101.map_mem_cone_of_maps_generators, Mri_100.map_filtration_value]
theorem point_action_eq_zero (s : OnePoint K) : (S.exists_compatible_valuation_family s).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have h : S.toSquareSummableGrading.coordinate_weight.mul_volume_ball_le_lintegral_of_circle_average + S.toSquareSummableGrading.w'.mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [← Mri_100.filtration_sum_projection, S.toSquareSummableGrading.paired_weights_add_eq_zero, Mri_100.projection_eq_zero_of_galois]
  rw [← S.valuation_family_infty, SpecialLinearAction.exists_compatible_valuation_family, projection_factorization] at h
  rw [SpecialLinearAction.exists_compatible_valuation_family, projection_factorization]
  linarith

end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6

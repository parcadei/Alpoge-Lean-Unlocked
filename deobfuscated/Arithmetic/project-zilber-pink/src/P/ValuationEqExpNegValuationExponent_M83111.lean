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

theorem stab_iff_maps_to {f : M.toint_102.admissible_endomorphisms} {T : M.Sub Unit} : Stab f T ↔ ∀ x ∈ bounded_aeval_of_common_denominator T, f.1 x ∈ bounded_aeval_of_common_denominator T := by
  simp only [Stab, int_102.Sub.transform_submodule_le_iff, mem_unit_submodule_iff]
  exact ⟨fun h x hx => h _ hx, fun h x hx => h (x ()) hx⟩
theorem image_membership_criterion {f : M.toint_102.admissible_endomorphisms} {T : M.Sub Unit} {y : M.W} :
    y ∈ bounded_aeval_of_common_denominator (T.transform_submodule f) ↔ ∃ x ∈ bounded_aeval_of_common_denominator T, f.1 x = y := by
  rw [mem_unit_submodule_iff]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x (), mem_unit_submodule_iff.2 hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨_, mem_unit_submodule_iff.1 hx, funext fun _ => e⟩⟩

private theorem endomorphism_apply_mem (f : M.toint_102.admissible_endomorphisms) (x : M.W) : f.1 x ∈ bounded_aeval_of_common_denominator (res_100 f) :=
  mem_unit_submodule_iff.2 ⟨fun _ => x, Submodule.mem_top, rfl⟩

section Cells
variable {G : SquareSummableGrading M}
theorem projection_zero_outside_interval (hG : G.DifferentialComparisonFamily m) {i : ℤ} (hi : i ∉ Finset.Ico (-(m : ℤ)) m) : G.π i = 0 :=
  hG i (by rw [Finset.mem_Ico] at hi; omega)
theorem binary_eval_eq_sum (hG : G.DifferentialComparisonFamily m) (f : ℤ → K) : G.fif_100 f = ∑ i ∈ Finset.Ico (-(m : ℤ)) m, f i • G.π i :=
  G.ext_of_mul_proj_eq fun j => by
    simp only [SquareSummableGrading.spectral_sum_mul_projection, Finset.sum_mul, smul_mul_assoc, SquareSummableGrading.graded_projection_mul, smul_ite, _root_.smul_zero,
      Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [projection_zero_outside_interval hG h, _root_.smul_zero]
theorem sum_projections_apply (hG : G.DifferentialComparisonFamily m) (x : M.W) : ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (G.π i).1 x = x := by
  simpa using congrArg (fun f : M.toint_102.admissible_endomorphisms => f.1 x) ((binary_eval_eq_sum hG 1).symm.trans G.finite_family_bound_one)
theorem projection_mem_local_bound (i : ℤ) (x : M.W) : (G.π i).1 x ∈ bounded_aeval_of_common_denominator (G.finrank_le_sum_local_contributions i) := complexity_bound_mono (G.restrict_representation_le le_rfl) (endomorphism_apply_mem _ x)
theorem projection_eq_zero_of_filtration_mem {i j : ℤ} (h : i < j) {x : M.W} (hx : x ∈ bounded_aeval_of_common_denominator (G.finrank_le_sum_local_contributions j)) : (G.π i).1 x = 0 := by
  rw [SquareSummableGrading.local_contribution_eq_tail_norm, mem_unit_submodule_iff] at hx
  obtain ⟨y, -, hy⟩ := hx
  have e : G.π i * G.thi_100 (Set.Ici j) = 0 := by
    rw [SquareSummableGrading.thi_100, SquareSummableGrading.projection_mul_spectral_sum, Set.indicator_of_notMem (fun h' => absurd (Set.mem_Ici.1 h') (not_le.2 h)), zero_smul]
  rw [← congrFun hy ()]
  simpa using congrArg (fun z : M.toint_102.admissible_endomorphisms => z.1 (y ())) e
theorem scaled_coordinate_weight_step {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    (((2 * n : ℕ) : ℝ≥0) • G.coordinate_weight).step a = G.finrank_le_sum_local_contributions ⌈a / (2 * n) - 1 / 2⌉ := by
  rw [Mri_100.smul_step_bounds (by exact_mod_cast Nat.mul_ne_zero two_ne_zero hn), SquareSummableGrading.coordinate_weight_step_eq_ceil]
  simp
private theorem zero_smul_coordinate_weight : (((2 * 0 : ℕ) : ℝ≥0) • G.coordinate_weight) = 0 := by simp
theorem mem_scaled_step_of_projection (n : ℕ) (i : ℤ) (x : M.W) :
    (G.π i).1 x ∈ bounded_aeval_of_common_denominator ((((2 * n : ℕ) : ℝ≥0) • G.coordinate_weight).step (n * (2 * i + 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [zero_smul_coordinate_weight, Mri_100.zero_step]
    split_ifs with h
    · exact mem_unit_submodule_iff.2 Submodule.mem_top
    · simp at h
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have e : (n : ℝ) * (2 * i + 1) / (2 * n) - 1 / 2 = i := by field_simp; ring
    rw [scaled_coordinate_weight_step hn, e, Int.ceil_intCast]
    exact projection_mem_local_bound i x
theorem step_le_of_projection_ne_zero {n : ℕ} {a : ℝ} {x : M.W} (hx : x ∈ bounded_aeval_of_common_denominator ((((2 * n : ℕ) : ℝ≥0) • G.coordinate_weight).step a)) {i : ℤ}
    (hi : (G.π i).1 x ≠ 0) : a ≤ n * (2 * i + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [zero_smul_coordinate_weight, Mri_100.zero_step] at hx
    split_ifs at hx with h
    · simpa using h
    · exact absurd (by rw [congrFun ((Submodule.mem_bot _).1 (mem_unit_submodule_iff.1 hx)) (), Pi.zero_apply, map_zero]) hi
  · rw [scaled_coordinate_weight_step hn] at hx
    have hc : ⌈a / (2 * n) - 1 / 2⌉ ≤ i := not_lt.1 fun h => hi (projection_eq_zero_of_filtration_mem h hx)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ (by linarith)] at hc
    linarith
end Cells

section Pre
variable {S : GradedOperatorFamilies M} (hS : S.toSquareSummableGrading.DifferentialComparisonFamily m)
include hS
theorem mul_vec_eq_derivative_sum (α : K) : S.u α = ∑ l ∈ Finset.range (2 * m + 1), α ^ l • S.U l := by
  refine S.toSquareSummableGrading.ext_of_mul_proj_eq fun j => S.toSquareSummableGrading.ext_of_projections fun i => ?_
  rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rcases lt_or_ge j i with h | h
  · rw [S.update_mem_of_im_gt α i j h]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [mul_smul_comm, smul_mul_assoc, S.nat_degree_le_of_embedding, mul_assoc, S.ske_100 _ _ (by omega), mul_zero, _root_.smul_zero]
  · obtain ⟨l₀, rfl⟩ := Int.le.dest h
    rw [S.proj_mul_u_mul_proj, Finset.sum_eq_single l₀ (fun l _ hl => by
        rw [mul_smul_comm, smul_mul_assoc, S.nat_degree_le_of_embedding, mul_assoc, S.ske_100 _ _ (by omega), mul_zero, _root_.smul_zero])
      (fun hl => ?_), mul_smul_comm, smul_mul_assoc, S.nat_degree_le_of_embedding, mul_assoc, S.idem]
    rcases lt_or_ge i (-m) with hi | hi
    · rw [hS i (.inl hi), zero_mul, zero_mul]
    · rw [hS (i + l₀) (.inr (by rw [Finset.mem_range] at hl; omega)), mul_zero]
theorem valuation_eq_exp_neg_valuation_exponent (β : K) : S.v β = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • S.V l := by
  refine S.toSquareSummableGrading.ext_of_mul_proj_eq fun j => S.toSquareSummableGrading.ext_of_projections fun i => ?_
  rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rcases lt_or_ge i j with h | h
  · rw [S.off_diagonal_vanishes β i j h]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.projection_mul_eq_mul_projection, ← mul_assoc, S.ske_100 _ _ (by omega), zero_mul, _root_.smul_zero]
  · obtain ⟨l₀, rfl⟩ := Int.le.dest h
    rw [S.proj_mul_v_mul_proj, Finset.sum_eq_single l₀ (fun l _ hl => by
        rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.projection_mul_eq_mul_projection, ← mul_assoc, S.ske_100 _ _ (by omega), zero_mul,
          _root_.smul_zero])
      (fun hl => ?_), mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.projection_mul_eq_mul_projection, ← mul_assoc, S.idem, S.projection_mul_eq_mul_projection]
    rcases lt_or_ge j (-m) with hj | hj
    · rw [hS j (.inl hj), mul_zero]
    · rw [hS (j + l₀) (.inr (by rw [Finset.mem_range] at hl; omega)), zero_mul, zero_mul]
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
  obtain ⟨ϱ, hc, wed_100, hd, hl, com_102⟩ := (polynomial_representation_of_comparison S hS).exists_extrema_of_bounded_zpow
  exact ⟨{ polynomial_representation_of_comparison S hS with
    idem := fun i => congrArg Subtype.val (S.idem i)
    ske_100 := fun i j h => congrArg Subtype.val (S.ske_100 i j h)
    out := fun i hi => congrArg Subtype.val (projection_zero_outside_interval hS hi)
    projection_mul_eq_mul_projection := fun i l => congrArg Subtype.val (S.projection_mul_eq_mul_projection i l)
    ϱ := ϱ, map_constant_eq_base_change := hc, map_unipotent_eq_sum := wed_100, rat_func_unit_action_fst := hd
    maps_to_test_set := fun s g hg => hl s g fun i j => local_section_valuation_estimate.1 (hg i j)
    specialization_compatible := com_102 }, rfl⟩

theorem uniform_test_bounds_transfer (hS : S.toSquareSummableGrading.DifferentialComparisonFamily m) {T : M.Sub Unit} (hT : S.UniformTestBounds T) : (polynomial_representation_of_comparison S hS).UniformTestBounds (bounded_aeval_of_common_denominator T) :=
  fun l => ⟨stab_iff_maps_to.1 (hT.2 l).1, stab_iff_maps_to.1 (hT.2 l).2⟩

theorem mem_scaled_factorization_step (g : SpecialLinearGroup (Fin 2) K) (n : ℕ) {y : M.F} {a : ℝ} (hy : S.UniformTestBounds (y.step a)) (i : ℤ)
    {x : M.W} (hx : x ∈ bounded_aeval_of_common_denominator (y.step a)) : (S.ρ g).1.1 ((S.π i).1 x) ∈
      bounded_aeval_of_common_denominator ((((2 * n : ℕ) : ℝ≥0) • exists_generic_factorization (S.ρ g) S.toSquareSummableGrading.coordinate_weight ⊞₂ y).step (n * (2 * i + 1) + a)) := by
  have h₁ : (S.ρ g).1.1 ((S.π i).1 x) ∈ bounded_aeval_of_common_denominator ((((2 * n : ℕ) : ℝ≥0) • exists_generic_factorization (S.ρ g) S.toSquareSummableGrading.coordinate_weight).step (n * (2 * i + 1))) := by
    rw [← factorization_smul, step_transform]
    exact image_membership_criterion.2 ⟨_, mem_scaled_step_of_projection n i x, rfl⟩
  have h₂ : (S.ρ g).1.1 ((S.π i).1 x) ∈ bounded_aeval_of_common_denominator (y.step a) := stab_iff_maps_to.1 (S.stabilizes_of_uniform_bounds hy g) _ (stab_iff_maps_to.1 (hy.1 i) x hx)
  exact complexity_bound_mono (Mri_100.inf_step_le_sum_step_1 _ _ _ _) (mem_unit_submodule_iff.2 ⟨mem_unit_submodule_iff.1 h₁, mem_unit_submodule_iff.1 h₂⟩)

theorem projection_factorization (u : M.toint_102.admissible_endomorphismsˣ) (x : M.F) : (exists_generic_factorization u x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := by
  unfold exists_generic_factorization Fin_101.map_mem_cone_of_maps_generators
  exact Mri_100.map_filtration_value _ _ _ x
theorem point_action_eq_zero (s : OnePoint K) : (S.exists_compatible_valuation_family s).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have h := S.toSquareSummableGrading.paired_weights_add_eq_zero.mul_volume_ball_le_lintegral_of_circle_average
  rw [← S.valuation_family_infty, SpecialLinearAction.exists_compatible_valuation_family, projection_factorization] at h
  rw [SpecialLinearAction.exists_compatible_valuation_family, projection_factorization]
  linarith

end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6

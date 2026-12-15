module

public import P.PolynomialExpressionBoundMapOfMonomial_M23163

import P.ComputableIte_M33589

import P.WindowIndicatorMeasurableBounded_M18662

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators (filtered_generator_condition_1)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Eqv
export _root_.Ari_102.PrimeLocalAnalysis.Eqv (exists_base_coordinates_of_galois_stable_line)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Eqv
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.mem_polar_cone_1
export _root_.Ari_102.PrimeLocalAnalysis.mem_polar_cone_1 (smul)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.mem_polar_cone_1
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Le
export _root_.Ari_102.PrimeLocalAnalysis.Le (smul)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Le
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (pair_vanishing_of_compatible sum_bilinear_form_le bounded_multiplier_of_cell_bounds equivariant_transport_eq filtration_level_condition_bounded_filtration_map filtration_map_eq_of_mutual_observability)
export _root_.Ari_102.PrimeLocalAnalysis (filtration_map_independent_sum closed_cone_projection_spec up)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p}

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem observable_eq_range_character_sum {n : ℕ} {E : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ n))) (hg : IsUnit g) : observable_family_value W n (fun α => polynomial_expression_bound_map_of_monomials (g α) E) = observable_family_value W n E ∧
      observable_family_value W n E = prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => witt_lift_matrix_condition W fun ω α => dist_le_of_rare_residue_error p i (E α ω) :=
  ⟨residue_family_compatible_2.eval_auxiliary_family (residue_compatible_fraction_generators E hg) hE, valuation_matrix_eq_sum_1 hE⟩

private theorem pairing_of_independent_split {Γ Δ Θ : Type} {A : characteristic_locus → Γ} {C : characteristic_locus → Δ} {J : characteristic_locus → Θ}
    (hind : Indep A C) (hsplit : witt_lift_matrix_condition W A ⊞₂ witt_lift_matrix_condition W C = witt_lift_matrix_condition W J) {y : W.M.F} (hy : bou_100 A y ∨ bou_100 C y) :
    matrix_family_bilinear_form y (witt_lift_matrix_condition W J) = matrix_family_bilinear_form y (witt_lift_matrix_condition W A) + matrix_family_bilinear_form y (witt_lift_matrix_condition W C) := by
  rw [← hsplit, ← (independent_sum_and_orthogonality hind).1]
  rcases hy with hy | hy
  · rw [(bilinear_pair_of_indep hind hy).1, (bilinear_pair_of_indep hind hy).2, add_zero]
  · rw [(independent_sum_and_orthogonality hind).1, binary_sum_comm, ← (independent_sum_and_orthogonality hind.symm).1, (bilinear_pair_of_indep hind.symm hy).1,
      (bilinear_pair_of_indep hind.symm hy).2, zero_add]

theorem observable_family_satisfies_evaluation {n : ℕ} {E : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) {B : FilteredNilpotentGenerators}
    (hB : B.Is fun ω α => E α ω) : ∃ h_arg_3910, Mri_100.compatible_ring_filtrations (observable_family_value W n E) h_arg_3910 ∧
        (mem_polar_cone_1 (observable_family_value W n E) ∧ B.power_series_evaluation_condition (observable_family_value W n E)) ∧
      (mem_polar_cone_1 h_arg_3910 ∧ B.power_series_evaluation_condition h_arg_3910) ∧ (∀ y, B.uniform_polynomial_criterion W y → Mri_100.weighted_witt_matrix_condition (observable_family_value W n E) h_arg_3910 y) ∧
      ∀ i < n, ∀ y, bou_100 (fun ω α => admissible_ray_of_local_bounds p i (E α ω)) y → Mri_100.weighted_witt_matrix_condition (observable_family_value W n E) h_arg_3910 y := by
  obtain ⟨D⟩ := exists_indep_uniform_split (W := W)
  obtain ⟨𝒦, hK'⟩ := exists_common_uniform_family D hE
  have hK := hK'.flat
  have hKN : ∀ x ∈ 𝒦, mem_polar_cone_1 x ∧ bou_100 (fun ω α => E α ω) x := fun x hx => ⟨hK'.preserved_under_nonneg_shift x hx, hK'.fix x hx⟩
  have h_loc_9083 := valuation_matrix_eq_sum_1 (W := W) hE
  have hind : ∀ k ≤ n, Indep (reduce_coordinates k E) (upper_digits k E) := fun k hk => indep_reduced_upper_digits hE hk
  have hsplit : ∀ k ≤ n, witt_lift_matrix_condition W (reduce_coordinates k E) ⊞₂ witt_lift_matrix_condition W (upper_digits k E) = witt_lift_matrix_condition W fun ω α => E α ω :=
      fun k hk => by
    rw [← valuation_matrix_of_digit_reconstruction hk, (independent_sum_and_orthogonality (hind k hk)).1]
  have blo_104 : (witt_lift_matrix_condition W fun ω α => E α ω) ∈ 𝒦 := by
    rw [← hsplit 0 (Nat.zero_le _)]; exact hK.box _ (hK'.low (Nat.zero_le _)) _ (hK'.high 0)
  have hlo : ∀ k ∈ Finset.range n, witt_lift_matrix_condition W (reduce_coordinates k E) ∈ 𝒦 := fun k hk => hK'.low
      (Finset.mem_range.1 hk).le
  have hhi : ∀ k ∈ Finset.range n, witt_lift_matrix_condition W (upper_digits k E) ∈ 𝒦 := fun k _ => hK'.high k
  have hx : observable_family_value W n E ∈ 𝒦 := h_loc_9083 ▸ hK.finset_sum_mem_cone hlo
  have hxc : (prime_power_fiber_scaling_finset_sum (Finset.range n) fun k => witt_lift_matrix_condition W (upper_digits k E)) ∈ 𝒦 := hK.finset_sum_mem_cone hhi
  have hon : ∀ z ∈ 𝒦, B.power_series_evaluation_condition z := fun z hz => bou_100.on (hKN z hz).2 (le_of_eq hB.symm)
  have htop : FilteredNilpotentGenerators.top W B = witt_lift_matrix_condition W fun ω α => E α ω := FilteredNilpotentGenerators.Is.top hB
  have hsum : observable_family_value W n E ⊞₂ (prime_power_fiber_scaling_finset_sum (Finset.range n) fun k => witt_lift_matrix_condition W (upper_digits k E)) = (n : NNReal) •
      FilteredNilpotentGenerators.top W B := by
    rw [htop]
    refine hK.ext (hK.box _ hx _ hxc) (hK.smul _ _ blo_104) fun z hz => ?_
    rw [hK.add _ hx _ hxc _ hz, h_loc_9083, hK.sum_bilinear_form_le hz hlo, hK.sum_bilinear_form_le hz hhi,
      ← Finset.sum_add_distrib, matrix_family_bilinear_form_smul_right,
      Finset.sum_congr rfl fun k hk => (hK.add _ (hlo k hk) _ (hhi k hk) _ hz).symm]
    rw [Finset.sum_congr rfl fun k hk => by rw [hsplit k (Finset.mem_range.1 hk).le]]
    simp
  obtain ⟨h_loc_8599, hN', h_loc_24644, h_le_267⟩ := polar_cone_membership_pair ⟨(hKN _ hxc).1, hon _ hxc⟩ (hon _ hx) hsum
  refine ⟨_, h_loc_8599, ⟨(hKN _ hx).1, hon _ hx⟩, ⟨hN', h_loc_24644⟩,
    fun y hy => (pair_vanishing_of_compatible h_loc_8599 ⟨(hKN _ hx).1, hon _ hx⟩ ⟨hN', h_loc_24644⟩ hy).1, fun i hi y hy => ?_⟩
  have h_le_6014 : observable_relation (fun ω α => admissible_ray_of_local_bounds p i (E α ω)) fun ω α => E α ω := fun ω ω' e => by
    funext α; exact congrArg (admissible_ray_of_local_bounds p i) (congrFun e α)
  have h_loc_8275 : B.power_series_evaluation_condition y := bou_100.on hy (by unfold FilteredNilpotentGenerators.filtered_generator_condition_1; rw [← hB]; exact ker_le_of_observable_relation h_le_6014)
  refine h_le_267 y h_loc_8275 ?_
  have heq : ∀ k ∈ Finset.range n, matrix_family_bilinear_form y (FilteredNilpotentGenerators.top W B) = matrix_family_bilinear_form y (witt_lift_matrix_condition W (reduce_coordinates k E)) + matrix_family_bilinear_form y
      (witt_lift_matrix_condition W (upper_digits k E)) :=
    fun k hk => by
      have analytic_bound_of_normalizer_reduction := (Finset.mem_range.1 hk).le
      rw [htop]
      refine pairing_of_independent_split (hind k analytic_bound_of_normalizer_reduction) (hsplit k analytic_bound_of_normalizer_reduction) ?_
      by_cases hik : k ≤ i
      · exact .inr (bou_100.mono hy fun ω ω' e => funext fun α => congrFun e ⟨(α, ⟨i, hi⟩), hik⟩)
      · refine .inl (bou_100.mono hy fun ω ω' e => funext fun α => ?_)
        rw [← ray_truncate_of_lt (not_le.1 hik) analytic_bound_of_normalizer_reduction, show dist_le_of_rare_residue_error p k (E α ω) = _ from congrFun e α,
          ray_truncate_of_lt (not_le.1 hik) analytic_bound_of_normalizer_reduction]
  have h1 := sum_bilinear_form_le y (Finset.range n) fun k => witt_lift_matrix_condition W (reduce_coordinates k E)
  have h2 := sum_bilinear_form_le y (Finset.range n) fun k => witt_lift_matrix_condition W (upper_digits k E)
  rw [h_loc_9083]
  calc ((n : NNReal) : ℝ) * matrix_family_bilinear_form y (FilteredNilpotentGenerators.top W B)
      = ∑ k ∈ Finset.range n, (matrix_family_bilinear_form y (witt_lift_matrix_condition W (reduce_coordinates k E)) + matrix_family_bilinear_form y (witt_lift_matrix_condition W (upper_digits k E))) := by
        rw [← Finset.sum_congr rfl heq]; simp
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add h1 h2

theorem exists_chart_for_parameter_fiber {n : ℕ} {E : σ → characteristic_locus → ZMod (p ^ (n + 1))} (hE : siegel_uniformization_1 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (γ : σ → ℕ → ℝ → ℝ≥0)
        (hγ : ∀ α i, measurable_bounded_on_fundamental_interval p (γ α i))
    (x : σ → W.M.F) (hx : ∀ α, bou_100 (polynomial_expression_bound_map_of_monomials (g α) E) (x α))
    (h : ∀ α, SquareCornerBounds (invariant_form_matrix W (n + 1) (polynomial_expression_bound_map_of_monomials (g α) E)) (x α) (residue_profile_mem D (n + 1) (γ α) (polynomial_expression_bound_map_of_monomials (g α) E)))
        (hp : 3 ≤ p) :
    SquareCornerBounds (observable_family_value W (n + 1) E) (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ fun α =>
      prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) fun i => D.indicator_transform_at_six (γ α i) (linear_combination_digit i (g α) E)) := by
  have key := fundamental_interval_parameter_bound (D := D) hE hg hγ hx h hp
  convert key using 2
  funext α
  rw [residue_profile_mem]
  exact finset_sum_character_congr_1 fun i hi => by rw [digit_linear_combination _ _ (Finset.mem_range.1 hi)]

theorem observable_square_corner_bounds {n : ℕ} {E : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
    {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : bou_100 (fun ω β => E (i β) ω) x) (hy : bou_100 (fun ω β => E (i β) ω) y) :
    SquareCornerBounds (observable_family_value W n E) x y ↔ SquareCornerBounds (observable_family_value W n (E ∘ i)) x y := by
  show weighted_pairing _ x y = 0 ↔ weighted_pairing _ x y = 0
  rw [weighted_pairing_of_parameter_bound hE i hx hy]

theorem uniformization_coefficient_estimate (h : HomogeneousEliminationData p η l) {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : measurable_bounded_on_fundamental_interval p γ)
    {q y : ReductionCompatible W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (quadratic_forms_eq_sum_embeddings : ∀ L, siegel_uniformization_1 L → SquareCornerBounds (invariant_form_matrix W (j + 1) L) (q L) (coefficient_bound_of_algebraic_independence D η l j ϱ γ L))
    (ny : ∀ L, siegel_uniformization_1 L → SquareCornerBounds (invariant_form_matrix W (j + 1) L) (y L) (coefficient_bound_of_algebraic_independence D η l j ϱ 0 L))
        {E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))}
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (C : Finset (OnePoint (ZMod p))) (s) :
    isi_100 (real_place_factor p C (scaled_pair_sum q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * det_scaled_evaluations_eq_smul η) + ∫ μ, (exists_integrable_majorant C).choose μ (γ μ) ∂rea_101 p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * det_scaled_evaluations_eq_smul η) + ∫ μ, (exists_integrable_majorant C).choose μ (γ μ) ∂rea_101 p ≤
        isi_100 (real_place_factor p C (scaled_pair_sum q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      SquareCornerBounds (observable_family_value W (j + 1) ![E₁, E₂]) (real_place_factor p C (scaled_pair_sum q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • residue_pair_measure D η l j E₁ E₂ ⊞₂ projective_average_term D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, mem_polar_cone_1 (real_place_factor p C (scaled_pair_sum q y E₁ E₂) s ⊞₂ t • observable_family_value W (j + 1) ![E₁, E₂])) :=
  uniform_coefficient_control hE h hγ hq hy quadratic_forms_eq_sum_embeddings ny C s

private theorem eq_of_norm_le_and_pairing {x y : W.M.F} (h : isi_100 x ≤ isi_100 y)
    (h' : isi_100 y ^ 2 ≤ matrix_family_bilinear_form x y) : x = y := by
  have hx : 0 ≤ isi_100 x := dist_nonneg
  have hd : dist x y ^ 2 ≤ 0 := by simp only [matrix_family_bilinear_form] at h'; nlinarith
  exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := x) (y := y)])

private theorem equivariant_smul {j : ℕ} {G : ReductionCompatible W j} (hG : Eqv G) (t : ℝ≥0) : Eqv fun L => t • G L :=
  fun g L hL => by rw [smul_comm, hG g L hL]

theorem Num_100.bounded_multiplier_smul (h : HomogeneousEliminationData p η l) {j : ℕ} {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
    {c ϱ : ℝ≥0} (h_loc_1054 : c ≤ ϱ)
    {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) : bounded_multiplier_of_cell_bounds W c (fun E => ϱ • G E) E = c • G E := by
  obtain ⟨E', hle_121, hI⟩ := exists_independent_subset_rank_bound (ZMod (p ^ j)) hE.1
  have hP : siegel_uniformization_1 (exi_114 E E') := uniform_pair_iff.mpr ⟨hE, hle_121, hI.symm⟩
  rw [equivariant_transport_eq (equivariant_smul hG.equivariant_filtration_assignment_of_approx.eqv ϱ) c hP]
  obtain ⟨-, -, hI⟩ := uniform_pair_iff.mp hP
  have hK := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) E
  have hpr := closed_cone_projection_spec hK.1 hK.2 (ϱ • G E' ⊞₂ c • witt_lift_matrix_condition W fun ω => E ω + E' ω)
  cases j with
  | zero =>
    have hz : ∀ {L : characteristic_locus → ZMod (p ^ 0)}, siegel_uniformization_1 L → G L = 0 := fun hL => by
      have h := Num_100.norm_sq_eq_step_sum h hG hL
      rw [Nat.cast_zero, zero_mul] at h
      exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    have hA : (fun ω => E ω + E' ω) = fun _ => (0 : ZMod (p ^ 0)) := funext fun _ =>
        Subsingleton.elim _ _
    rw [hA, valuation_matrix_const, hz hE, hz hle_121, MetricCone.smul_zero_1, MetricCone.smul_zero_1, box_zero_eq_top]
    have h2 := (closed_cone_projection_spec hK.1 hK.2 0).2.1
    rw [bilinear_form_zero_left] at h2
    exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2.symm)
  | succ n =>
  set A : characteristic_locus → ZMod (p ^ (n + 1)) := fun ω => E ω + E' ω with hA
  have h_loc_3018 : Indep A E := (Indep.finite_polynomial_system_estimate hle_121 hI.symm fun a => Equiv.addLeft a).2
  have h_loc_6229 : Indep A E' := (Indep.finite_polynomial_system_estimate hE hI fun a => Equiv.addRight a).2
  have hme_110 : siegel_uniformization_1 A := (Indep.finite_polynomial_system_estimate hE hI fun a => Equiv.addRight a).1
  have hfix : ∀ {Γ : Type} (Z : characteristic_locus → Γ), _ := fun {Γ} Z => (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z).1
  have h_loc_12878 : ∀ {L : characteristic_locus → ZMod (p ^ (n + 1))}, siegel_uniformization_1 L → bou_100 L (G L) := fun hL =>
      Eqv.exists_base_coordinates_of_galois_stable_line hG.equivariant_filtration_assignment_of_approx.eqv hL
  have h_le_4422 : ∀ {L : characteristic_locus → ZMod (p ^ (n + 1))}, siegel_uniformization_1 L → mem_polar_cone_1 (G L) := fun hL => hG.equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ hL
  have h_ne_zero_1014 : bou_100 A (c • witt_lift_matrix_condition W A) := (hfix A).smul c _ (bounded_parameter_set_of_loc hme_110.1)
  have hu : bou_100 E (c • G E) := (hfix E).smul c _ (h_loc_12878 hE)
  set z := ϱ • G E' ⊞₂ c • witt_lift_matrix_condition W A with hz
  show proj {y | bou_100 E y} z = c • G E
  set m := proj {y : W.M.F | bou_100 E y} z
  have hnm : isi_100 m ^ 2 ≤ isi_100 (c • G E) * isi_100 m := by
    rw [← hpr.2.1, hz, binary_sum_comm]; exact Num_100.pairing_le_smul_norm_mul_norm hP h hG h_loc_1054 hpr.1
  have h1 : isi_100 m ≤ isi_100 (c • G E) := by
    by_contra hlt
    have h0 : 0 ≤ isi_100 (c • G E) := dist_nonneg
    nlinarith [mul_lt_mul_of_pos_right (not_le.1 hlt) (h0.trans_lt (not_le.1 hlt))]
  have hX : ϱ • G E' = (ϱ - c) • G E' ⊞₂ c • G E' := by rw [smul_add_smul_same, tsub_add_cancel_of_le h_loc_1054]
  have h_le_5481 : mem_polar_cone_1 ((ϱ - c) • G E' ⊞₂ c • G E') := by rw [← hX]; exact mem_polar_cone_1.smul (h_le_4422 hle_121) ϱ
  have h_loc_20502 := (polar_cone_of_indep h_loc_6229.symm (mem_polar_cone_1.smul (h_le_4422 hle_121) (ϱ - c)) (mem_polar_cone_1.smul (h_le_4422 hle_121) c) h_le_5481
    ((hfix E').smul _ _ (h_loc_12878 hle_121)) ((hfix E').smul _ _ (h_loc_12878 hle_121)) (hfix A).zero h_ne_zero_1014).2.2
  rw [box_zero_eq_top, binary_sum_comm 0, box_zero_eq_top] at h_loc_20502
  have hneg : (fun ω => E ω + -A ω) = fun ω =>
      (((-1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E' ω) := by
    funext ω; simp only [hA, Units.val_neg, Units.val_one]; ring
  have hshift := independent_shift_identity (equivariant_smul hG.equivariant_filtration_assignment_of_approx.eqv c) (Le.smul (Num_100.indicator_transform_le_smul h hG) c) hE
      h_loc_3018.symm fun a => -a
  beta_reduce at hshift
  rw [hneg, hG.unit _ E' hle_121] at hshift
  have hzeq : z = (ϱ - c) • G E' ⊞₂ (c • G E ⊞₂ c • witt_lift_matrix_condition W A) := by rw [hz, hX, ← h_loc_20502, hshift]
  have h_loc_2595 : matrix_family_bilinear_form (c • G E) ((ϱ - c) • G E') = 0 := bilinear_form_eq_zero_of_indep hI (mem_polar_cone_1.smul (h_le_4422 hE) c) hu
      ((hfix E').smul _ _ (h_loc_12878 hle_121))
  have h_loc_906 : matrix_family_bilinear_form (c • G E) (c • witt_lift_matrix_condition W A) = 0 := bilinear_form_eq_zero_of_indep h_loc_3018.symm (mem_polar_cone_1.smul (h_le_4422 hE) c) hu h_ne_zero_1014
  have hei_109 : isi_100 (c • G E) ^ 2 ≤ matrix_family_bilinear_form (c • G E) z := by
    rw [hzeq]
    have e1 := pairing_box_add_of_opposite (c • G E) ((ϱ - c) • G E') (c • G E ⊞₂ c • witt_lift_matrix_condition W A)
    have e2 := pairing_box_add_of_opposite (c • G E) (c • G E) (c • witt_lift_matrix_condition W A)
    have spe_100 := pairing_self_eq_norm_sq (c • G E)
    linarith
  exact eq_of_norm_le_and_pairing h1 ((hei_109.trans_eq (matrix_family_pairing_comm _ _)).trans (hpr.2.2.1 _ hu))

theorem Num_100.bounded_scaled_filtration_map (h : HomogeneousEliminationData p η l) {j : ℕ} {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
    {c ϱ : ℝ≥0} (h_loc_1054 : c ≤ ϱ)
    {E : characteristic_locus → ZMod (p ^ (j + 1))} {E' : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 (exi_114 E E')) :
    filtration_level_condition_bounded_filtration_map E (c • witt_lift_matrix_condition W (fun ω => E ω + up p j (E' ω)) ⊞₂ ϱ • G E') = c • reduction_compatible_succ G E := by
  obtain ⟨h_loc_9427, h_loc_11752, hI⟩ := uniform_pair_iff.1 hE
  have hS : siegel_uniformization_1 (exi_114 (admissible_ray_of_local_bounds p 0 ∘ E) (reduce_prime_power p j ∘ E)) :=
    h_loc_9427.comp (uniform_fibers_of_equiv (Equiv.ofBijective _ (bijective_residue_digit_split j)))
  obtain ⟨v₀, v₁, h_loc_24030⟩ := uniform_pair_iff.1 hS
  have bilinear_operation_bound : observable_relation E (exi_114 (admissible_ray_of_local_bounds p 0 ∘ E) (reduce_prime_power p j ∘ E)) := fun _ _ e => (bijective_residue_digit_split j).1 e
  have witt_linear_map : observable_relation (exi_114 (admissible_ray_of_local_bounds p 0 ∘ E) (reduce_prime_power p j ∘ E)) E := fun _ _ e => by simp [e]
  have iA : Indep (admissible_ray_of_local_bounds p 0 ∘ E) (exi_114 E' (reduce_prime_power p j ∘ E)) :=
    ((hI.symm.mono (fun _ _ e => e) witt_linear_map).indep_pair_reassoc h_loc_24030).2
  have mem_period_index_set : Indep (reduce_prime_power p j ∘ E) E' := hI.mono (fun _ _ => congrArg _) fun _ _ e => e
  have hU := (mem_period_index_set.finite_polynomial_system_estimate v₁ fun a => Equiv.addRight a).1
  change siegel_uniformization_1 fun ω => (reduce_prime_power p j ∘ E) ω + E' ω at hU
  have lo : observable_relation (fun ω => (reduce_prime_power p j ∘ E) ω + E' ω) (exi_114 E' (reduce_prime_power p j ∘ E)) := fun _ _ e =>
    congrArg (fun a => a.2 + a.1) e
  have hF : witt_lift_matrix_condition W (fun ω => E ω + up p j (E' ω)) = witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ E) ⊞₂ witt_lift_matrix_condition W fun ω => (reduce_prime_power p j ∘ E)
      ω + E' ω := by
    rw [← (independent_sum_and_orthogonality (iA.mono (fun _ _ e => e) lo)).1]
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' e => (bijective_residue_digit_split j).1 ?_) fun ω ω' e => ?_
    · simp only [base_residue_add_up]; exact e
    · have := congrArg (fun a => (admissible_ray_of_local_bounds p 0 a, reduce_prime_power p j a)) e
      simp only [base_residue_add_up] at this; exact this
  have is_compatible_lie_extension := (mem_polar_cone_of_local (W := W) v₀.1).smul c
  have first_variable_not_mem_ideal := (box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ (bounded_parameter_set_of_loc (W := W) v₀.1)
  have differential_terms := (box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ ((bounded_parameter_set_of_loc (W := W) hU.1).mono lo)
  have correspondence_matrix := (box_cone_and_is_closed_of_bounded_parameters (exi_114 E' (reduce_prime_power p j ∘ E))).1.smul ϱ _
      ((hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line h_loc_11752).mono fun _ _ => congrArg Prod.fst)
  rw [hF, smul_metric_cone_box, ← (indep_dist_and_assoc iA is_compatible_lie_extension first_variable_not_mem_ideal differential_terms correspondence_matrix).2, filtration_map_eq_of_mutual_observability bilinear_operation_bound witt_linear_map,
    filtration_map_independent_sum iA (fun _ _ => congrArg Prod.snd) is_compatible_lie_extension first_variable_not_mem_ideal ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ differential_terms _ correspondence_matrix),
        binary_sum_comm _ (ϱ • _),
    ← equivariant_transport_eq (equivariant_smul hG.equivariant_filtration_assignment_of_approx.eqv ϱ) c (uniform_pair_iff.2 ⟨v₁, h_loc_11752, mem_period_index_set⟩), hG.bounded_multiplier_smul h h_loc_1054 v₁,
    reduction_compatible_succ, smul_metric_cone_box]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis

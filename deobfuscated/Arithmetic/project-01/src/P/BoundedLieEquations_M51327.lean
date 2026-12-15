import Mathlib
import P.EventuallyAndOfFieldExtensions_M17692
import P.SignedLevelActionGrowthBounds_M80857
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace DifferentialMatrices

private theorem arithmetic_action_mul_and_mem (hL2 : nondegenerate_matrix_conditions) (γ δ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (γ * δ).1 τ = arithmeticAction_1 γ.1 (arithmeticAction_1 δ.1 τ) ∧ arithmeticAction_1 δ.1 τ ∈ exi_130 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hmul : exists_derivation_over_algebraic_extension (γ * δ).1 = exists_derivation_over_algebraic_extension γ.1 * exists_derivation_over_algebraic_extension δ.1 := by
    ext i j
    simp [exists_derivation_over_algebraic_extension, Matrix.mul_apply]
  obtain ⟨h_mem_15, hcomp⟩ := (h4 _ (h2 δ).1).2 τ hτ
  refine ⟨?_, by rw [h1]; exact h_mem_15⟩
  rw [h1, h1, h1, hmul, hcomp.2 _ (h2 γ).1]

private theorem arithmetic_action_one_1 (hL2 : nondegenerate_matrix_conditions) (τ : WittCoordinateLift g) : arithmeticAction_1 (1 : GermExpressionBound g).1 τ = τ := by
  have bounded_field_representation_one : exists_derivation_over_algebraic_extension (1 : GermExpressionBound g).1 = 1 := by
    ext i j
    simp [exists_derivation_over_algebraic_extension, Matrix.one_apply]
  rw [(hL2 g).1, bounded_field_representation_one, ((hL2 g).2.2.1 τ).1]

private theorem inverse_arithmetic_action (hL2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 γ⁻¹.1 (arithmeticAction_1 γ.1 τ) = τ := by
  rw [← (arithmetic_action_mul_and_mem hL2 _ _ hτ).1, inv_mul_cancel, arithmetic_action_one_1 hL2]

private theorem action_image_mul_stabilizer (hL2 : nondegenerate_matrix_conditions) {M : ℕ} {V : Set (WittCoordinateLift g)} (hV : Closed_1 (level_function_space M) V)
    (hinv : mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) V = V) (γ h : GermExpressionBound g) (hh : h ∈ trace_span_of_paired_scalars g M) :
    arithmeticAction_1 (γ * h).1 '' V = arithmeticAction_1 γ.1 '' V := by
  have hVs : V ⊆ exi_130 g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have hmem : ∀ k ∈ trace_span_of_paired_scalars g M, ∀ τ ∈ V, arithmeticAction_1 k.1 τ ∈ V := fun k hk τ hτ => by
    rw [← hinv]
    exact ⟨k, hk, τ, hτ, rfl⟩
  ext y
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨arithmeticAction_1 h.1 τ, hmem h hh τ hτ, ((arithmetic_action_mul_and_mem hL2 γ h (hVs hτ)).1).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨arithmeticAction_1 h⁻¹.1 τ, hmem _ (inv_mem hh) τ hτ, ?_⟩
    rw [← (arithmetic_action_mul_and_mem hL2 _ _ (hVs hτ)).1, mul_inv_cancel_right]

private theorem exists_compatible_lie_element (hL2 : nondegenerate_matrix_conditions) (group_module_condition_3 : continuous_polynomial_condition_36) (γ : GermExpressionBound g) {p : WittCoordinateLift g} (hp : p ∈ exi_130 g)
    {𝔥 : Lie g} {N : ℕ} (hA : SmallRangeSequence 𝔥 p) (h_le_3771 : dyadic_quadratic_valuation_bound 𝔥 p = sd p) (hD : subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N) :
    ∃ h_arg_9587 : Lie g, SmallRangeSequence h_arg_9587 (arithmeticAction_1 γ.1 p) ∧ dyadic_quadratic_valuation_bound h_arg_9587 (arithmeticAction_1 γ.1 p) = sd (arithmeticAction_1 γ.1 p) ∧ subalgebra_compatibility (h_arg_9587 : Set (upper_half_plane_relation g ℚ)) N := by
  have hα := ((hL2 g).2.1 γ).1
  obtain ⟨hcj, exists_ad_nilpotent_eigenvector_of_row_pairings, h_mem_588⟩ := group_module_condition_3 g _ hα
  obtain ⟨h_arg_9587, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := h_mem_588 𝔥 h_arg_9587 h'
  obtain ⟨-, -, hadm, -, h_loc_18453⟩ := hτ p hp
  rw [(hL2 g).1]
  exact ⟨h_arg_9587, hadm hA, by rw [h_loc_18453, h_le_3771, (exists_ad_nilpotent_eigenvector_of_row_pairings p hp).2.1], hden γ rfl N hD⟩

private theorem degree_arithmetic_action (hL2 : nondegenerate_matrix_conditions) (group_module_condition_3 : continuous_polynomial_condition_36) (γ : GermExpressionBound g) {p : WittCoordinateLift g} (hp : p ∈ exi_130 g) :
    sd (arithmeticAction_1 γ.1 p) = sd p := by
  rw [(hL2 g).1]
  exact ((group_module_condition_3 g _ ((hL2 g).2.1 γ).1).2.1 p hp).2.1

private theorem homogeneous_metric_cone_condition (polynomial_continuity_10 : polynomial_continuity_condition_17) (polynomial_matrix_data_4 : small_range_lie_subspace_laws) (h_loc_9697 : average_norm_continuous_polynomial_condition) {𝔥 : Lie g} {N : ℕ} {v : HomogeneousDerivationPolynomial g ℤ}
    {p q : WittCoordinateLift g} (hA : SmallRangeSequence 𝔥 p) (h_le_3771 : dyadic_quadratic_valuation_bound 𝔥 p = sd p) (wed_100 : HomogeneousMetricData 𝔥 N v) (hq : q ∈ exi_130 g)
    (hk : weighted_witt_matrix_condition (v.map (Int.cast : ℤ → ℂ)) q) (hs : sd q = sd p) : SmallRangeSequence 𝔥 q ∧ dyadic_quadratic_valuation_bound 𝔥 q = sd q := by
  obtain ⟨h_loc_12790, hdom, hdn, hda, -⟩ := (polynomial_matrix_data_4 g p).2.1 𝔥 hA
  have hnq : lie_subspace_compatible 𝔥 q := (h_loc_9697 g 𝔥 N v p h_loc_12790 wed_100 q hq).1 hk
  have hdi_100 : q ∈ exists_uniform_specialization_bounds 𝔥 := (hdn q).2 hnq
  refine ⟨(hda q).1 hdi_100, ?_⟩
  rw [((polynomial_continuity_10 g 𝔥 p h_loc_12790).2.1 q (hdom ▸ hdi_100)).2.2, h_le_3771, hs]

private theorem bounded_lie_equations (polynomial_matrix_data_4 : small_range_lie_subspace_laws) (h_loc_9697 : average_norm_continuous_polynomial_condition) {c C K : ℝ} (hC : ∀ (𝔩 : Lie g) τ N, Med_100 c τ → lie_subspace_compatible 𝔩 τ →
      subalgebra_compatibility (𝔩 : Set (upper_half_plane_relation g ℚ)) N → ∃ v : HomogeneousDerivationPolynomial g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
        ∀ A : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • exists_derivation_over_algebraic_extension A - exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v A)) * Y).trace = 0)
    (hK : C ≤ K) (hK0 : 0 ≤ K) {T : ℕ} {τ : WittCoordinateLift g} (hτ : Med_100 c τ) {𝔥 : Lie g} {N : ℕ} (h_loc_17465 : N ≤ T)
    (hA : SmallRangeSequence 𝔥 τ) (hD : subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N) :
    ∃ v : HomogeneousDerivationPolynomial g ℤ, HomogeneousMetricData 𝔥 N v ∧ weighted_witt_matrix_condition (v.map (Int.cast : ℤ → ℂ)) τ ∧
      ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
  have h_loc_12790 : lie_subspace_compatible 𝔥 τ := ((polynomial_matrix_data_4 g τ).2.1 𝔥 hA).1
  obtain ⟨v, hb, wed_100⟩ := hC 𝔥 τ N hτ h_loc_12790 hD
  have hp : HomogeneousMetricData 𝔥 N v := ⟨hD.1, wed_100⟩
  refine ⟨v, hp, (h_loc_9697 g 𝔥 N v τ h_loc_12790 hp τ hA.1).2 h_loc_12790, fun a b => (hb a b).trans ?_⟩
  have hN : (N : ℝ) ≤ T := by exact_mod_cast h_loc_17465
  have lie_103 : (0 : ℝ) ≤ N := N.cast_nonneg
  have h2 : (N : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by gcongr
  calc C * (N : ℝ) ^ 2 ≤ K * (N : ℝ) ^ 2 := by gcongr
    _ ≤ K * (T : ℝ) ^ 2 := by gcongr

end DifferentialMatrices

end SiegelGeometry

theorem SiegelGeometry.DifferentialMatrices.polynomial_condition_of_generating_triple : SiegelGeometry.nondegenerate_matrix_conditions → SiegelGeometry.polynomial_continuity_condition_17 → SiegelGeometry.small_range_lie_subspace_laws → SiegelGeometry.continuous_polynomial_condition_36 → SiegelGeometry.average_norm_continuous_polynomial_condition → SiegelGeometry.unlikely_intersection_height_bound → SiegelGeometry.binary_lie_comparison_property → SiegelGeometry.extension_polynomial_atlas_condition → SiegelGeometry.adjoint_translation_formula → SiegelGeometry.AdjointGeneratingTriple → SiegelGeometry.multivariate_polynomial_condition_29 := by
  intro hL2 polynomial_continuity_10 polynomial_matrix_data_4 group_module_condition_3 h_loc_9697 intermediate_field_differential_1 hA2 h_loc_3925 polynomial_relation_iff combined_bound_eq g M 𝒯 c hl h_le_13 hc h_loc_10644 h_loc_18314 V hV ε hε
  classical
  obtain ⟨hstab, -, hfin, -, hclosed, h_mem_439, -, -⟩ := hA2 g M 𝒯 hl
  have hVs : V ⊆ exi_130 g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have := hfin
  let Q := GermExpressionBound g ⧸ trace_span_of_paired_scalars g M
  let _ : Fintype Q := Fintype.ofFinite Q
  have hε2 : 0 < ε / 2 := half_pos hε
  choose BoundedCoefficientFamily h_loc_16694 using fun x : Q => h_loc_18314 (arithmeticAction_1 (Quotient.out x).1 '' V) (ε / 2) (hclosed _ V hV) hε2
  obtain ⟨coordinate_sublattice_2, hCS⟩ := intermediate_field_differential_1 g c hc
  set K : ℝ := max coordinate_sublattice_2 1 with h_loc_10744
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  set B : ℝ := ∑ x, max (BoundedCoefficientFamily x) 0 with h_arg_4920
  refine ⟨(Fintype.card Q : ℝ) * B * K ^ (ε / 2), ?_⟩
  intro r T S hT hS to_homogeneous_elimination_data hcard
  have hγ : ∀ τ, ∃ γ : GermExpressionBound g, τ ∈ exi_130 g → Med_100 c (arithmeticAction_1 γ.1 τ) := by
    intro τ
    by_cases h : τ ∈ exi_130 g
    · obtain ⟨γ, hγ⟩ := h_loc_10644 τ h
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose h_arg_10919 h_loc_4771 using hγ
  let cls : WittCoordinateLift g → Q := fun p => (h_arg_10919 p : Q)
  have hout : ∀ p, arithmeticAction_1 (Quotient.out (cls p)).1 '' V = arithmeticAction_1 (h_arg_10919 p).1 '' V := by
    intro p
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (trace_span_of_paired_scalars g M) (h_arg_10919 p)
    change arithmeticAction_1 (Quotient.out (QuotientGroup.mk (h_arg_10919 p) : Q)).1 '' V = _
    rw [hh]
    exact DifferentialMatrices.action_image_mul_stabilizer hL2 hV (h_mem_439 V hV) _ _ h.2
  have h_loc_8922 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have ten_101 : ((T : ℝ) ^ ε) = ((T : ℝ) ^ 2) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring_nf
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S)
    (t := Finset.univ) (f := cls) (b := B * K ^ (ε / 2) * (T : ℝ) ^ ε) (fun _ _ => Finset.mem_univ _) (by
      rw [nsmul_eq_mul, Finset.card_univ]
      calc _ = (Fintype.card Q : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε := by ring
        _ < _ := hcard)
  set induced_specialization := S.filter fun p => cls p = x with h_le_2334
  have h_mem_51 : ∀ p ∈ induced_specialization, p ∈ S ∧ cls p = x := fun p hp => Finset.mem_filter.1 hp
  have h_mem_328 : ∀ p ∈ S, sd p = r ∧ ∃ 𝔥 : Lie g, ∃ N ≤ T, SmallRangeSequence 𝔥 (arithmeticAction_1 (h_arg_10919 p).1 p) ∧
      dyadic_quadratic_valuation_bound 𝔥 (arithmeticAction_1 (h_arg_10919 p).1 p) = sd (arithmeticAction_1 (h_arg_10919 p).1 p) ∧ subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N := by
    intro p hp
    obtain ⟨hpV, hr, N, h_loc_17465, hN⟩ := hS p hp
    have hps := hVs hpV
    have h0 := (h_loc_3925 g M 𝒯 hl).2.2 p hps
    refine ⟨h0.2.1.symm.trans hr, ?_⟩
    obtain ⟨𝔥, hA, h_le_3771, hD⟩ := (h0.2.2 N).1 hN
    obtain ⟨h_arg_9587, h'⟩ := DifferentialMatrices.exists_compatible_lie_element hL2 group_module_condition_3 (h_arg_10919 p) hps hA h_le_3771 hD
    exact ⟨h_arg_9587, N, h_loc_17465, h'⟩
  have wed_100 : ∀ τ : WittCoordinateLift g, ∃ v : HomogeneousDerivationPolynomial g ℤ, (∃ p ∈ S, τ = arithmeticAction_1 (h_arg_10919 p).1 p) → ∃ 𝔥 : Lie g, ∃ N,
      SmallRangeSequence 𝔥 τ ∧ dyadic_quadratic_valuation_bound 𝔥 τ = sd τ ∧ HomogeneousMetricData 𝔥 N v ∧ weighted_witt_matrix_condition (v.map (Int.cast : ℤ → ℂ)) τ ∧
        ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
    intro τ
    by_cases h : ∃ p ∈ S, τ = arithmeticAction_1 (h_arg_10919 p).1 p
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨-, 𝔥, N, h_loc_17465, hA, h_le_3771, hD⟩ := h_mem_328 p hp
      obtain ⟨v, hv1, polynomial_span_condition_holds, h_le_6051⟩ := DifferentialMatrices.bounded_lie_equations polynomial_matrix_data_4 h_loc_9697 hCS (le_max_left _ _) hK0
        (h_loc_4771 p (hVs (hS p hp).1)) h_loc_17465 hA hD
      exact ⟨v, fun _ => ⟨𝔥, N, hA, h_le_3771, hv1, polynomial_span_condition_holds, h_le_6051⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose complex_differentiable_iff_antilinear_zero hvf using wed_100
  set S' := induced_specialization.image fun p => arithmeticAction_1 (h_arg_10919 p).1 p with hS'
  have hinj : Set.InjOn (fun p => arithmeticAction_1 (h_arg_10919 p).1 p) induced_specialization := by
    intro p hp q hq hpq
    obtain ⟨hpS, hpx⟩ := h_mem_51 p hp
    obtain ⟨h_mem_1460, h_loc_6467⟩ := h_mem_51 q hq
    have hps := hVs (hS p hpS).1
    have hqs := hVs (hS q h_mem_1460).1
    have nonvanishing_on_closed_ball_of_frequently : ((h_arg_10919 p)⁻¹ * h_arg_10919 q) ∈ trace_span_of_paired_scalars g M := QuotientGroup.eq.1 (hpx.trans h_loc_6467.symm)
    have hpq' : p = arithmeticAction_1 ((h_arg_10919 p)⁻¹ * h_arg_10919 q).1 q := by
      rw [(DifferentialMatrices.arithmetic_action_mul_and_mem hL2 _ _ hqs).1, ← show arithmeticAction_1 (h_arg_10919 p).1 p = arithmeticAction_1 (h_arg_10919 q).1 q from hpq,
        DifferentialMatrices.inverse_arithmetic_action hL2 _ hps]
    have := (hstab _).1 nonvanishing_on_closed_ball_of_frequently q hqs
    rw [← hpq'] at this
    exact (to_homogeneous_elimination_data q h_mem_1460 p hpS this).symm
  have h_loc_11129 : S'.card = induced_specialization.card := Finset.card_image_of_injOn hinj
  obtain ⟨p₁, hp₁, p₂, hp₂, τ, w, h_loc_16116, h_loc_22819, h_le_4907, hw0, hrk, h_arg_9225⟩ := h_loc_16694 x (K * (T : ℝ) ^ 2) S' complex_differentiable_iff_antilinear_zero
    (by nlinarith) (by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨hpS, hpx⟩ := h_mem_51 p hp
      obtain ⟨𝔥, N, -, -, -, hk, hb⟩ := hvf _ ⟨p, hpS, rfl⟩
      refine ⟨?_, h_loc_4771 p (hVs (hS p hpS).1), hk, hb⟩
      rw [← hpx, hout p]
      exact ⟨p, (hS p hpS).1, rfl⟩) (by
      rw [h_loc_11129]
      refine lt_of_le_of_lt ?_ hx
      rw [Real.mul_rpow hK0 (by positivity), ← ten_101]
      have h1 : BoundedCoefficientFamily x ≤ B := (le_max_left _ _).trans
        (Finset.single_le_sum (f := fun y => max (BoundedCoefficientFamily y) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ x))
      have h2 : 0 ≤ K ^ (ε / 2) * (T : ℝ) ^ ε := by positivity
      nlinarith)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp₁
  obtain ⟨h_mem_1460, h_loc_6467⟩ := h_mem_51 q hq
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp₂
  obtain ⟨h_arg_9052, -⟩ := h_mem_51 q' hq'
  have hqs := hVs (hS q h_mem_1460).1
  obtain ⟨𝔥, N, hA, h_le_3771, h_loc_10773, -, -⟩ := hvf _ ⟨q', h_arg_9052, rfl⟩
  have matrix_comparison_of_local_data : weighted_witt_matrix_condition ((complex_differentiable_iff_antilinear_zero (arithmeticAction_1 (h_arg_10919 q').1 q')).map (Int.cast : ℤ → ℂ)) (arithmeticAction_1 (h_arg_10919 q).1 q) := by
    have := (h_arg_9225 0 (Metric.mem_ball_self one_pos)).2
    rwa [h_le_4907, hw0] at this
  have module_condition_of_valuation_and_aut : sd (arithmeticAction_1 (h_arg_10919 q).1 q) = sd (arithmeticAction_1 (h_arg_10919 q').1 q') := by
    rw [DifferentialMatrices.degree_arithmetic_action hL2 group_module_condition_3 _ hqs, DifferentialMatrices.degree_arithmetic_action hL2 group_module_condition_3 _ (hVs (hS q' h_arg_9052).1), (h_mem_328 q h_mem_1460).1,
      (h_mem_328 q' h_arg_9052).1]
  obtain ⟨hA₁, h_arg_11385⟩ := DifferentialMatrices.homogeneous_metric_cone_condition polynomial_continuity_10 polynomial_matrix_data_4 h_loc_9697 hA h_le_3771 h_loc_10773
    (DifferentialMatrices.arithmetic_action_mul_and_mem hL2 1 (h_arg_10919 q) hqs).2 matrix_comparison_of_local_data module_condition_of_valuation_and_aut
  have hA₀ : SmallRangeSequence 𝔥 (τ 0) := by rw [h_le_4907]; exact hA₁
  have h_loc_9403 : dyadic_quadratic_valuation_bound 𝔥 (τ 0) = sd (τ 0) := by rw [h_le_4907]; exact h_arg_11385
  have blo_104 := polynomial_relation_iff g M 𝒯 hl h_le_13 (arithmeticAction_1 (Quotient.out x).1 '' V) 𝔥 N (complex_differentiable_iff_antilinear_zero (arithmeticAction_1 (h_arg_10919 q').1 q')) τ w
    (hclosed _ V hV) h_loc_16116 h_loc_22819 hrk hw0 h_loc_10773 hA₀ h_loc_9403 h_arg_9225
  have hVx : arithmeticAction_1 (Quotient.out x).1 '' V = arithmeticAction_1 (h_arg_10919 q).1 '' V := by rw [← h_loc_6467]; exact hout q
  rw [h_le_4907, hVx] at blo_104
  exact ⟨q, h_mem_1460, combined_bound_eq g M 𝒯 hl (h_arg_10919 q) V q hVs hqs blo_104⟩

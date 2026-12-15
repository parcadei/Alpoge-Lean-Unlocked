import P.LieRepresentationOfAdjointGeneration_M24506
import P.ExistsUniformTraceBound_M20678
import P.HomogeneousVanishingBound_M68019
import P.ValuationBoundOfCanonicalData_M92083
import P.AlgebraicAdjoinOfDimensionGap_M06903

set_option autoImplicit false
noncomputable section
namespace Sym_100.AbsoluteValueDerivative
open Matrix Complex differential_continuity_condition differential_continuity_condition.OrthogonalCoordinateConditions differential_continuity_condition.ClosedProjectiveEmbedding differential_continuity_condition.intermediate_field_matrix_condition_8
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation GermExpressionBound Lie power_series_order_ideal arithmeticAction_1 den is_compatible_complex_structure_1 exists_uniform_specialization_bounds exi_130 complex_of_rooted_direction_system toR exists_derivation_over_algebraic_extension SmallRangeSequence dyadic_quadratic_valuation_bound derivation_residue_set dist_le_of_approximates_linear PlaceSpecialization coefficientNorm_1 nondegenerate_matrix_conditions period_coordinate_list exponential_coordinate_list finite_type_of_open_fiber_point lie_subspace_compatible analytic_sequence_of_auxiliary_hypotheses)
open finite_scale_index (IntegralLieBracket ad scaled_mul_mem_filtration homogeneous_system_of_integral_extension prime_quotient_substitution_relations mollify_support_and_fderiv DifferentialGeneratingSystem IntegralDifferentialBasis real_matrix_condition is_arithmetic_subgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : IntegralLieBracket n} {J₀ : Fin n → ℝ}

variable {𝔥 : Lie g}

theorem graph_coordinates_mul (δ δ' : GermExpressionBound g) : graph_coordinates (δ * δ') = graph_coordinates δ * graph_coordinates δ' := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem graph_coordinates_one : graph_coordinates (1 : GermExpressionBound g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem normalized_weights_of_eigenvector {δ : GermExpressionBound g} (h : δ ∈ vanishes_on_lifts 𝔥) : NormalizedWeightCoordinates 𝔥 (graph_coordinates δ) := by
  induction h using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact fun A a => ⟨A, a, by rw [graph_coordinates_one, one_mul, mul_one]⟩
  | mul x y _ _ hx hy =>
    intro A a
    obtain ⟨B, b, e⟩ := hy A a
    obtain ⟨C, c, e'⟩ := hx B b
    exact ⟨C, c, by rw [graph_coordinates_mul, mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩
  | inv x _ hx =>
    have ist_101 : graph_coordinates x * graph_coordinates x⁻¹ = 1 := by rw [← graph_coordinates_mul, mul_inv_cancel, graph_coordinates_one]
    have ite_101 : graph_coordinates x⁻¹ * graph_coordinates x = 1 := by rw [← graph_coordinates_mul, inv_mul_cancel, graph_coordinates_one]
    have inj : Function.Injective (toR (g := g)) := Matrix.map_injective (Rat.cast_injective (α := ℝ))
    let f := (LinearMap.mulLeft ℚ (exists_derivation_over_algebraic_extension x.1)).comp (LinearMap.mulRight ℚ (exists_derivation_over_algebraic_extension (x⁻¹).1))
    have z : ∀ y : GermExpressionBound g, toR (exists_derivation_over_algebraic_extension y.1) = graph_coordinates y := fun y => Matrix.ext fun _ _ => Rat.cast_intCast _
    have scaled_det_eq_of_mem_span : ∀ A B : upper_half_plane_relation g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
    have e : ∀ A, toR (f A) = graph_coordinates x * (toR A * graph_coordinates x⁻¹) := fun A => by rw [← z, ← z, ← scaled_det_eq_of_mem_span, ← scaled_det_eq_of_mem_span]; rfl
    have e' : ∀ A, graph_coordinates x⁻¹ * toR (f A) = toR A * graph_coordinates x⁻¹ := fun A => by rw [e, ← mul_assoc, ite_101, one_mul]
    have mp : ∀ A ∈ 𝔥.toSubmodule, f A ∈ 𝔥.toSubmodule := fun A a => by
      obtain ⟨B, b, u⟩ := hx A a
      rwa [inj ((e A).trans (((mul_assoc _ _ _).symm.trans (congrArg (· * graph_coordinates x⁻¹) u)).trans
        ((mul_assoc _ _ _).trans (by rw [ist_101]; exact mul_one (toR B)))))]
    intro A a
    obtain ⟨B, u⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (f.restrict mp) from fun B B' u =>
      Subtype.ext (inj (by
        rw [← mul_one (toR B.1), ← ite_101, ← mul_assoc, ← e', show f B.1 = f B'.1 from congrArg Subtype.val u, e', mul_assoc,
          ite_101, mul_one]))) ⟨A, a⟩
    exact ⟨B.1, B.2, (show f B.1 = A from congrArg Subtype.val u) ▸ e' B.1⟩

theorem approximate_translations_of_small_range (ac : complex_tuple_arithmetic_condition) (pow_100 : siegel_action_translation_condition) {τ₀ : WittCoordinateLift g} (h : SmallRangeSequence 𝔥 τ₀) (h0 : τ₀ ∈ exists_uniform_specialization_bounds 𝔥) :
    ApproximateRootTranslations 𝔥 (fun δ : vanishes_on_lifts 𝔥 => arithmeticAction_1 δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 := by
  obtain ⟨a1, a2, -⟩ := ac g
  let ι : vanishes_on_lifts 𝔥 →* symplecticGroup (Fin g) ℝ := MonoidHom.mk' (fun δ => ⟨graph_coordinates δ.1, a2 _⟩) fun _ _ => Subtype.ext (graph_coordinates_mul _ _)
  have d := pow_100 g 𝔥 ι.range h.2.1 ⟨_, h0⟩ (by rintro _ ⟨δ, rfl⟩; exact normalized_weights_of_eigenvector δ.2)
    ⟨{1}, fun ⟨_, δ, e⟩ => ⟨1, Finset.mem_singleton_self _, δ.1, by rw [inv_one, mul_one]; exact congrArg Subtype.val e.symm⟩⟩
    ⟨1, one_pos, fun δ _ u => ⟨ι.rangeRestrict ⟨δ, Subgroup.subset_closure u⟩, rfl⟩⟩
  have e1 : (fun δ : vanishes_on_lifts 𝔥 => arithmeticAction_1 δ.1.1) = fun δ => siegel_transform_1 (ι.rangeRestrict δ).1.1 := funext₂ fun δ τ => (a1 δ.1 τ).1.symm
  have e2 : (fun (δ : vanishes_on_lifts 𝔥) τ => (den δ.1.1 τ).det) = fun δ τ => (witt_lift_upper_half_plane_transform (ι.rangeRestrict δ).1.1 τ).det :=
    funext₂ fun δ τ => congrArg det (a1 δ.1 τ).2.symm
  rw [e1, e2]
  refine ⟨d.sp, d.ne, one_pos, fun τ u => ⟨?_, fun γ => ⟨((d.mul τ u).2 _).1, fun δ => ?_⟩⟩, fun γ => d.integral_of_derivation_valuation_bounds _,
    fun γ => d.rat _, fun γ => d.exists_universal_support_polynomial _, ⊤, 1, inferInstance, inferInstance, one_pos, fun γ _ => ⟨γ.1, fun τ _ =>
      ⟨(a1 _ τ).1, (congrArg det (a1 _ τ).2).trans (pow_one _).symm⟩⟩, fun δ _ u => ⟨⟨δ, Subgroup.subset_closure u⟩,
        trivial, fun τ _ => ⟨(a1 _ τ).1, (congrArg det (a1 _ τ).2).trans (pow_one _).symm⟩⟩⟩
  · simp only [map_one]
    exact (d.mul τ u).1
  · simp only [map_mul]
    exact ((d.mul τ u).2 _).2 _

theorem eq_one_add_gram_trace (τ : WittCoordinateLift g) : hom_200 τ = 1 + ((finite_type_of_open_fiber_point τ)ᵀ * finite_type_of_open_fiber_point τ).trace := by
  rw [finite_type_of_open_fiber_point, transpose_neg, neg_mul_neg, transpose_mul, J_transpose, mul_assoc, ← mul_assoc (-_), neg_mul, J_squared, neg_neg,
    one_mul, hom_200]

theorem exists_fixed_tripotent_of_idempotent {τ₀ : WittCoordinateLift g} (h : τ₀ ∈ exi_130 g) : NilpotentPeriodMap 𝔥 fun τ => (τ.map im).det / ‖exists_congruent_factor τ τ₀‖ ^ 2 := by
  obtain ⟨κ, com_109, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ τ ∈ exi_130 g, (τ.map im).det / ‖exists_congruent_factor τ τ₀‖ ^ 2 = (κ * block_diagonal_sum (finite_type_of_open_fiber_point τ) (finite_type_of_open_fiber_point τ₀))⁻¹ :=
    ⟨2 ^ g * o153732 τ₀ ^ 2, mul_pos (by positivity) (pow_pos (positive_and_sq_eq_scaled_det h).1 2), fun τ u => by
      have a := (positive_and_sq_eq_scaled_det h).1.ne'
      have b := u.2.det_pos.ne'
      rw [← (residue_distance_lower_bound ⟨τ, u⟩ ⟨τ₀, h⟩).1, exists_residue_hom, lie_representation_of_adjoint_generation, div_pow, mul_pow, sq (o153732 τ), (positive_and_sq_eq_scaled_det u).2, ← inv_div]
      congr 1
      field_simp⟩
  have en : ∀ τ : WittCoordinateLift g, 1 ≤ hom_200 τ ∧ ∀ i j, |finite_type_of_open_fiber_point τ i j| ≤ hom_200 τ := fun τ => eq_one_add_gram_trace τ ▸ rational_box_matrix_norm_bound.residue_bound_le_log_mean_abs (finite_type_of_open_fiber_point τ)
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (power_series_order_ideal g) := ⟨_, rfl⟩
  have t0 := (en τ₀).1
  refine ⟨κ * (N.factorial * hom_200 τ₀ ^ N) + κ⁻¹ ^ (N + 4) * (1 + N * (N * (8 * hom_200 τ₀) ^ 2)), N + 4, by omega, fun τ u => ?_⟩
  obtain ⟨d1, -, d2, -⟩ := block_quadratic_form_bound h u.1
  rw [block_sum_comm] at d1 d2
  have t1 := (en τ).1
  have d3 : block_diagonal_sum (finite_type_of_open_fiber_point τ) (finite_type_of_open_fiber_point τ₀) ≤ N.factorial * hom_200 τ₀ ^ N * hom_200 τ ^ (N + 4) := by
    have := Matrix.det_le (abv := AbsoluteValue.abs) (A := (2 : ℝ)⁻¹ • (finite_type_of_open_fiber_point τ + finite_type_of_open_fiber_point τ₀)) (x := hom_200 τ₀ * hom_200 τ) fun i j => by
      have a := abs_le.1 ((en τ).2 i j)
      have b := abs_le.1 ((en τ₀).2 i j)
      have c := mul_nonneg (sub_nonneg.2 t0) (sub_nonneg.2 t1)
      exact abs_le.2 (show -(hom_200 τ₀ * hom_200 τ) ≤ 2⁻¹ * (finite_type_of_open_fiber_point τ i j + finite_type_of_open_fiber_point τ₀ i j) ∧ 2⁻¹ * (finite_type_of_open_fiber_point τ i j + finite_type_of_open_fiber_point τ₀ i j) ≤ hom_200 τ₀ * hom_200 τ from
        ⟨by nlinarith, by nlinarith⟩)
    rw [← hN, nsmul_eq_mul, mul_pow, ← mul_assoc] at this
    exact ((le_abs_self _).trans this).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (by omega)) (by positivity))
  have analytic_complexity_bound : hom_200 τ ≤ (1 + N * (N * (8 * hom_200 τ₀) ^ 2)) * block_diagonal_sum (finite_type_of_open_fiber_point τ) (finite_type_of_open_fiber_point τ₀) ^ 4 := by
    have p := ((SiegelGeometry.coefficient_norm_estimate g).1 τ u.1).2.2.1
    have dg : ∀ i, finite_type_of_open_fiber_point τ i i ≤ 4 * block_diagonal_sum (finite_type_of_open_fiber_point τ) (finite_type_of_open_fiber_point τ₀) ^ 2 * hom_200 τ₀ := fun i => le_trans (by simpa using d2 (Pi.single i 1))
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((en τ₀).2 i i)) (by positivity))
    have of : ∀ i j, finite_type_of_open_fiber_point τ i j * finite_type_of_open_fiber_point τ i j ≤ (8 * hom_200 τ₀) ^ 2 * block_diagonal_sum (finite_type_of_open_fiber_point τ) (finite_type_of_open_fiber_point τ₀) ^ 4 := fun i j => by
      have s : finite_type_of_open_fiber_point τ j i = finite_type_of_open_fiber_point τ i j := p.1.apply i j
      have a := p.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
      have b := p.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
      simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct, one_mul,
        mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, s] at a b
      have c : 0 ≤ block_diagonal_sum (finite_type_of_open_fiber_point τ) (finite_type_of_open_fiber_point τ₀) ^ 2 * hom_200 τ₀ := by positivity
      exact (sq _).ge.trans ((sq_le_sq' (b := 8 * hom_200 τ₀ * block_diagonal_sum (finite_type_of_open_fiber_point τ) (finite_type_of_open_fiber_point τ₀) ^ 2) (by linarith [dg i, dg j])
        (by linarith [dg i, dg j])).trans_eq (by ring))
    have := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => of i j
    rw [Finset.card_univ, ← hN, nsmul_eq_mul, nsmul_eq_mul] at this
    rw [eq_one_add_gram_trace, add_mul, one_mul]
    exact add_le_add (one_le_pow₀ d1) (le_trans this (le_of_eq (by ring)))
  beta_reduce
  rw [hκ τ u.1]
  generalize block_diagonal_sum (finite_type_of_open_fiber_point τ) (finite_type_of_open_fiber_point τ₀) = D at *
  refine ⟨by positivity, ?_, le_trans ?_ (le_add_of_nonneg_left (by positivity))⟩
  · rw [mul_right_comm, ← div_eq_mul_inv, one_le_div (by positivity), add_mul, mul_assoc κ]
    exact (mul_le_mul_of_nonneg_left d3 com_109.le).trans (le_add_of_nonneg_right (by positivity))
  · rw [mul_inv, mul_pow, mul_assoc, inv_pow D]
    exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀' (by positivity)).2 (analytic_complexity_bound.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d1 (by omega)) (by positivity)))) (by positivity)

theorem period_matrix_positive_and_eigen (pow_100 : siegel_action_translation_condition) : analytic_matrix_bound_of_iteration := by
  intro ac closed_or_finite_span_obstruction g 𝔥 τ₀ h
  have l1 := SiegelGeometry.coefficient_norm_estimate
  have h_mem_1905 : ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, is_compatible_complex_structure_1 τ (complex_of_rooted_direction_system τ) := fun τ u => (((l1 g).1 τ u.1).2.2.2.2 _).2 rfl
  have h0 : τ₀ ∈ exists_uniform_specialization_bounds 𝔥 := ⟨h.1, _, h.2.2, (((l1 g).1 τ₀ h.1).2.2.2.2 _).2 rfl⟩
  have d := approximate_translations_of_small_range ac pow_100 h h0
  have K := local_bound_matrix_image (fun γ τ u => by
    rw [← ((ac g).1 γ τ).1, ← ((ac g).1 γ τ).2]; exact ((((ac g).2.2.2 _ ((ac g).2.1 γ)).2.2 τ u).2.2.1)) (vanishes_on_lifts 𝔥)
  have hn : ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, exists_congruent_factor τ τ₀ ≠ 0 := fun τ u => K.eva_108 ⟨τ, u.1⟩ ⟨τ₀, h.1⟩
  have hh : Differentiable ℂ fun τ : Fin g → Fin g → ℂ => exists_congruent_factor (of τ) τ₀ := by
    simp only [exists_congruent_factor, det_apply', Matrix.smul_apply, Matrix.sub_apply, of_apply, smul_eq_mul]
    fun_prop
  have D : ModularDivisibilityData 𝔥 (fun δ : vanishes_on_lifts 𝔥 => arithmeticAction_1 δ.1.1) (fun δ τ => (den δ.1.1 τ).det * exists_congruent_factor (arithmeticAction_1 δ.1.1 τ) τ₀ * (exists_congruent_factor τ τ₀)⁻¹)
      fun τ => (τ.map im).det / ‖exists_congruent_factor τ τ₀‖ ^ 2 := by
    refine ⟨d.sp, d.ne, fun τ u => ⟨(d.mul τ u).1, fun γ => ⟨action_mem_domain d γ u, fun δ => ⟨matrix_map_action_mul_1 d δ γ u, ?_⟩⟩⟩,
      fun γ => ⟨(DifferentiableOn.mul (d.integral_of_derivation_valuation_bounds γ).1 (hh.comp_differentiableOn (differentiableOn_pi.2 fun p =>
        differentiableOn_pi.2 fun q => (d.integral_of_derivation_valuation_bounds γ).2 p q))).mul (hh.differentiableOn.inv fun τ u => hn _ u), (d.integral_of_derivation_valuation_bounds γ).2⟩,
      fun γ => (d.rat γ).imp fun φ ⟨ψ, u, v⟩ => ⟨ψ, u, fun τ w =>
        ((((l1 g).1 _ (action_mem_domain d γ w).1).2.2.2.2 _).1 (v τ w _ (h_mem_1905 τ w))).symm⟩, fun γ τ u => ?_, exists_fixed_tripotent_of_idempotent h.1,
      Set.Finite.subset (s := (MulAction.stabilizer (vanishes_on_lifts 𝔥) (⟨τ₀, h.1⟩ : exi_130 g) : Set (vanishes_on_lifts 𝔥))) (K.fin ⟨τ₀, h.1⟩)
        fun δ u => Subtype.ext (u τ₀ h0),
      ⊤, inferInstance, fun γ _ => ⟨γ.1, γ.2, fun _ _ => rfl⟩⟩
    · obtain ⟨e1, e2⟩ := ((d.mul τ u).2 γ).2 δ
      have := hn _ (action_mem_domain d γ u)
      beta_reduce at e1 e2 this ⊢
      rw [e1, e2]
      field_simp
    · have e := d.exists_universal_support_polynomial γ τ u
      have := norm_ne_zero_iff.2 (hn _ (action_mem_domain d γ u))
      beta_reduce at e this ⊢
      rw [pow_one, pow_one] at e
      rw [← e, norm_mul, norm_mul, norm_inv]
      field_simp
  refine ⟨d, fun Γ W => ⟨fun c => ?_, fun c => ?_⟩⟩
  · obtain ⟨c1, c2⟩ := closed_iff_separated_by_functions.1 c
    refine ⟨closed_iff_separated_by_functions.2 ⟨c1, fun τ u v => (c2 τ u v).imp fun f w => ⟨?_, w.2⟩⟩,
      (invariant_iff_forall_mem d c1).2 fun γ u τ v => by_contra fun n => ?_⟩
    · obtain ⟨k, f1, -, C, e, map_ring_bifiltration_exp_mul_exp⟩ := w.1
      refine ⟨f1, 1 + |C| * g.factorial ^ k, e + g * k, fun τ u => ?_⟩
      obtain ⟨t1, t2⟩ : 1 ≤ hom_200 τ ∧ ∀ i j, |complex_of_rooted_direction_system τ i j| ≤ hom_200 τ := rational_box_matrix_norm_bound.residue_bound_le_log_mean_abs (complex_of_rooted_direction_system τ)
      have p := u.1.2.det_pos
      have a : ‖f τ‖ ^ 2 * (τ.map im).det ^ (1 * k) ≤ C * hom_200 τ ^ e := map_ring_bifiltration_exp_mul_exp τ u _ (h_mem_1905 τ u)
      have b := Matrix.det_le (abv := AbsoluteValue.abs) (A := (τ.map im)⁻¹) fun i j => t2 (.inr i) (.inl j)
      rw [det_nonsing_inv, Ring.inverse_eq_inv', Fintype.card_fin, nsmul_eq_mul] at b
      rw [one_mul, ← le_mul_inv_iff₀ (by positivity), ← inv_pow] at a
      have c : ‖f τ‖ ^ 2 ≤ |C| * hom_200 τ ^ e * (g.factorial * hom_200 τ ^ g) ^ k := a.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (pow_le_pow_left₀ (by positivity)
          ((le_abs_self _).trans b) k) (by positivity) (by positivity))
      rw [add_mul, one_mul]
      exact le_trans (b := 1 + ‖f τ‖ ^ 2) (by nlinarith [sq_nonneg (‖f τ‖ - 1), norm_nonneg (f τ)])
        (add_le_add (one_le_pow₀ t1) (c.trans_eq (by ring)))
    · obtain ⟨f, ⟨k, f1⟩, f2, map_ring_bifiltration_exp_mul_exp⟩ := c2 _ (action_mem_domain d γ (c1 v)) n
      exact f2 ((f1.inv γ u τ (c1 v)).trans (mul_eq_zero_of_right _ (map_ring_bifiltration_exp_mul_exp τ v)))
  obtain ⟨c1, c2⟩ := closed_iff_separated_by_functions.1 ((closed_or_finite_span_obstruction g 𝔥 _ _ _ _ D Γ W).2 c)
  refine closed_iff_separated_by_functions.2 ⟨c1, fun τ u v => ?_⟩
  obtain ⟨f, ⟨k, f1, f2, C, map_ring_bifiltration_exp_mul_exp⟩, tez_100, twm_100⟩ := c2 τ u v
  refine ⟨fun σ => f σ * (exists_congruent_factor σ τ₀)⁻¹ ^ k, ⟨k, DifferentiableOn.mul f1 ((hh.differentiableOn.inv fun τ u => hn _ u).pow k),
    fun γ x σ y => ?_, C, 0, fun σ y _ _ => ?_⟩, mul_ne_zero tez_100 (pow_ne_zero k (inv_ne_zero (hn τ u))),
    fun σ y => mul_eq_zero_of_left (twm_100 σ y) _⟩
  · have e := f2 γ x σ y
    have := hn _ (action_mem_domain d γ y)
    beta_reduce at e this ⊢
    rw [e, mul_pow, mul_pow, inv_pow (exists_congruent_factor (arithmeticAction_1 _ _) _)]
    field_simp
  · refine le_trans (le_of_eq ?_) ((map_ring_bifiltration_exp_mul_exp σ y).trans_eq (by rw [pow_zero, mul_one]))
    beta_reduce
    rw [norm_mul, norm_pow, norm_inv, div_eq_mul_inv]
    ring

end Sym_100.AbsoluteValueDerivative

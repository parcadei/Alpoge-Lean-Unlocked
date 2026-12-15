import P.ExistsIntermediateFieldWithIndepGenera_M54428

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.SeparatingPolynomialData
open finite_scale_index finite_scale_index.L finite_scale_index.N.monodromy_comparison_condition Matrix K
open SiegelGeometry (real_matrix_of_int)
variable {D : IsHypersurfacePresentation} {R : ℕ} (s : HeightGrowthBounds D R) {w : complex_coordinate_condition D.n ℝ} {G : transform_compatible D.n ℤ}
include s
theorem small {P : matrix_transformation_group D.n} (p : Adj_101 R P) {J : Set (Fin D.n)} {𝔮 : Submodule ℝ (complex_coordinate_condition D.n ℝ)} (q : ∀ x, x ∈ 𝔮 ↔ ∀ i ∈ J, (exists_congruent_lift_of_small_coordinates ℝ P⁻¹ *ᵥ x) i = 0)
    (o : N.A.AffineRelationSystem 𝔮 w) {V : RootCorootAxioms D.n} (e : derivation_residue_set V = N.A.ev w 2) : ∃ G, GermExpressionBound (A 47 R) G (N.A.ev w 2) := by
  have := box_parametrization_principle.local_height_condition_holds_3.coordinate_row_pairing s.1
  have : DomainScaleBound (coordinate_row_pairing s.1) D 0 := ⟨s⟩
  have : ∀ i j, ScaleDominates (coordinate_row_pairing s.1) (P⁻¹.1 i j).natAbs 0 := fun i j => .valuation_lifting_of_independent_triple (p i j).2
  obtain ⟨π, a, b, c⟩ := proj_comp_smul_add V
  have b' : ∀ x, exists_positive_trace_ratio π *ᵥ x ∈ N.A.ev w 2 := fun x => e ▸ mem_real_span_of_rational_duals.2 fun φ => linear_map_comp_rat_mul_vec φ π x ▸ b _
  have c' : ∀ x ∈ N.A.ev w 2, exists_positive_trace_ratio π *ᵥ x = x := fun x m => (mul_vec_mem_of_generators (W := LinearMap.eqLocus (exists_positive_trace_ratio π).mulVecLin .id)).2
    (fun x m => (lifted_matrix_mul_vec π x).trans (congrArg cartier_operator_of_perfect_field (c x m))) (e.ge m)
  have d : PointedDifferentialAlgebra (A 40 R) (IsScaledOrthogonalProjection (exists_congruent_lift_of_small_coordinates ℝ P⁻¹) J) := by
    unfold IsScaledOrthogonalProjection matrix_coordinate_support_condition
    exact unary_relation_complexity_bound (coordinate_row_pairing s.1) 40
  have h := ((exists_bounded_witness_and_card_bound (NumberFieldPolynomials_5.exi_138 s.1) (o097893 (coordinate_row_pairing s.1) _ 40) d (x := exists_positive_trace_ratio π) ⟨w, ⟨(q w).1 o.1, fun z m v u => N.A.mem_matrix_space_eval.1
    (o.2.1 z ((q z).2 m) v (N.A.mem_matrix_space_eval.2 u)), by rintro v _ _ _ _ rfl rfl rfl rfl; exact o.2.2 v⟩, (transpose_map ..).symm.trans (congrArg exists_positive_trace_ratio a),
    fun x => N.A.mem_matrix_space_eval.1 (b' x), fun x m => c' x (N.A.mem_matrix_space_eval.2 m)⟩).2 (countable_scaled_orthogonal_projections _ _)).1
  replace h := fun i j => (box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (K.P.dependent_map (Rat.castHom ℂ) (exists_intermediate_field_with_indep_generators (h (i, j, ()))))).2.2.2.2.2.2 _ rfl
  have k : (A 45 R).factorial * A 45 R ≤ A 47 R := o097893 (coordinate_row_pairing s.1) (((coordinate_row_pairing s.1).arithmetic_function_family_of_intertwining 45).factorial * (coordinate_row_pairing s.1).arithmetic_function_family_of_intertwining 45) 47
  rw [NumberFieldPolynomials_5.iterate_bound_add] at h
  generalize A 45 R = r at h k
  choose f hf using fun i j => Nat.dvd_factorial (π i j).den_pos (h i j).1
  have z : real_matrix_of_int (of fun i j => f i j * (π i j).num) = (r.factorial : ℝ) • exists_positive_trace_ratio π := Matrix.ext fun i j => by
    simp only [real_matrix_of_int, exists_positive_trace_ratio, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, hf i j, Rat.cast_def]
    push_cast
    field_simp
  have tendsto_inv_pow_at_top_zero : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.factorial_ne_zero
  refine ⟨of fun i j => f i j * (π i j).num, fun i j => ?_, fun x => ⟨fun m => ⟨(r.factorial : ℝ)⁻¹ • x, by
    rw [z, smul_mulVec, mulVec_smul, c' x m, smul_inv_smul₀ tendsto_inv_pow_at_top_zero]⟩, ?_⟩⟩
  · rw [of_apply, abs_mul, Nat.abs_cast]
    exact (mul_le_mul (Nat.cast_le.2 (Nat.le_of_dvd r.factorial_pos (Dvd.intro_left _ (hf i j).symm))) (h i j).2 (abs_nonneg _)
      (Nat.cast_nonneg _)).trans (by exact_mod_cast k)
  · rintro ⟨v, rfl⟩
    rw [z, smul_mulVec]
    exact Submodule.smul_mem _ _ (b' v)

open Complex Filter Topology
theorem paired_representation_bounds_on_product : PointedDifferentialAlgebra (A 99 R) fun p : ℝ × complex_coordinate_condition D.n ℝ => PairedRepresentationBounds D p.1 p.2 := by
  have := box_parametrization_principle.local_height_condition_holds_3.coordinate_row_pairing s.1
  have : DomainScaleBound (coordinate_row_pairing s.1) D 0 := ⟨s⟩
  unfold PairedRepresentationBounds
  exact quotient_mem_of_not_exceptional (coordinate_row_pairing s.1) 99
theorem pointed_algebra_of_polydisc : PointedDifferentialAlgebra (A 120 R) (ZeroFreePolydisc D R) := fun w a w' a' e ⟨m, G, i, h⟩ => ⟨m, G, i, by
  have := box_parametrization_principle.local_height_condition_holds_3.coordinate_row_pairing s.1
  have : DomainScaleBound (coordinate_row_pairing s.1) D 0 := ⟨s⟩
  have : ScaleDominates (coordinate_row_pairing s.1) m 0 := ⟨i.1.trans s.2.1.1⟩
  have : ∀ j, K.BoundedProjectionData ℝ (coordinate_row_pairing s.1) (real_matrix_of_int (G j)) 1 := fun j =>
    have : ∀ x y, ScaleDominates (coordinate_row_pairing s.1) (G j x y).natAbs 0 := fun x y => .valuation_lifting_of_independent_triple ((i.2.choose_spec.2.2 j).choose_spec.2.1 x y)
    .bounded_projection_integer_matrix
  have : ScaleDominates (coordinate_row_pairing s.1) (A 99 R) 99 := ⟨le_rfl⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing s.1) (paired_representation_bounds_on_product s)).comp₂ (S := fun _ => PairedRepresentationBounds D)
  have : PointedDifferentialAlgebra (A 120 R) (bilinear_indexed_matrix G) := by
    unfold bilinear_indexed_matrix
    exact quotient_mem_of_not_exceptional (coordinate_row_pairing s.1) 120
  exact this w a w' a' e h⟩
theorem exists_ring_model_of_galois_rat_func {P : matrix_transformation_group D.n} (p : Adj_101 R P) {c : ℝ} (c0 : 0 < c) : ∀ᶠ ρ in atTop, ∀ y, D.CompatibleValuationFamily P c y → ZeroFreePolydisc D (A 47 R) (ρ, y) := by
  obtain ⟨𝒞, -, fin, h⟩ := analytic_on_complex_ball.B.exists_ultraproduct_field_maps {y | D.CompatibleValuationFamily P c y} Set.univ (fun ρ : ℝ => {y | ZeroFreePolydisc D (A 47 R) (ρ, y)}) fun 𝒰 hS => by
    obtain ⟨J, 𝔮, m, w, S, C, B, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩ := exists_subspace_of_eventually_compatible P c0 𝒰 hS
    choose G hG using fun o => small s p a1 (le_one_sub_inv_mul o).1 (le_one_sub_inv_mul o).2.2.choose_spec
    choose σ hσ using fun j => ((hG (some j)).2 _).1 (iterate_two_pow_le_ack j).1
    choose ε ε0 hε using fun j => Metric.eventually_nhds_iff.1 ((Continuous.tendsto' (f := (real_matrix_of_int (G (some j))).mulVec)
      (real_matrix_of_int _).mulVecLin.continuous_of_finiteDimensional _ _ (hσ j)).eventually (iterate_two_pow_le_ack j).2)
    obtain ⟨ρ, r1, r2⟩ := ((eventually_ge_atTop B).and (eventually_all.2 fun j => (eventually_ge_atTop ‖σ j‖).and
      (eventually_gt_atTop (ε j)⁻¹))).exists
    refine ⟨ρ, trivial, a7.mono fun y ⟨x, m, l, t, t0, tr⟩ => ⟨_, fun j => G (some j), ⟨a2, _, a3, ⟨_, hG _⟩, fun j => ⟨_, (le_one_sub_inv_mul _).2.1, hG _⟩⟩,
      x, σ, t, ⟨m, l.trans r1⟩, fun j => ⟨t0 j, fun i => (norm_le_pi_norm (σ j) i).trans (r2 j).1⟩, by simpa only [hσ] using tr,
      fun τ v k x m => (iterate_ack_le_higher_ack _ (fun j => real_matrix_of_int (G (some j.1)) *ᵥ v j) τ (fun j => hε _ ((dist_pi_lt_iff (ε0 _)).2 fun i => ?_) (((hG _).2 _).2 ⟨_, rfl⟩)) (fun j => (k j).1) x m).imp
        fun _ q => ⟨q.1, q.2.trans r1⟩⟩⟩
    have a := (k j).2 i
    have b := (inv_pos.2 (ε0 j.1)).trans (r2 _).2
    rw [abs_mul, abs_of_pos b, ← le_div_iff₀' b, one_div] at a
    exact a.trans_lt ((inv_lt_comm₀ (ε0 _) b).1 (r2 _).2)
  obtain ⟨B, hB⟩ := fin.bddAbove
  exact (eventually_ge_atTop B).mono fun ρ l y r =>
    let ⟨_, a, m, G, i, k⟩ := h y r; ⟨m, G, i, k.up ((hB a).trans l)⟩
end PolynomialMethods.multivariate_polynomial_condition_29.SeparatingPolynomialData

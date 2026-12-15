import P.AlgebraicIndependentOfAdjoinEqTop_M08109
import P.ExistsQuarticDuplicationMatrix_M76206
import P.ExistsSpanningFamiliesOfPowerBound_M34913
import P.FieldTowerPolynomialCriterion_M77839

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.LocalPolynomialHeights
open finite_scale_index Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction Function
open W (valuative_differential_condition bounded_presentation_embedding differential_anticommutes_with_action aeval_eq_zero_iff_of_prime_relation)
open polynomial_differentiation_condition_1 (pairing_condition_of_abs_det_le FilteredRationalSection Sig_100 zilber_pink_height_conjecture)
open analytic_on_complex_ball (local_parameter smooth_continuity_condition_2)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients matrix_action_mem_of_maps_le)
variable {D D' : IsHypersurfacePresentation} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {x y : complex_coordinate_condition D.n ℝ} {M N : ℕ} {γ : matrix_transformation_group D.n} {g : matrix_transformation_group D'.n}

theorem mem_centralizer_iff_forall_mul_comm (hy : y ∈ D.X) : D.complex_matrix_function_condition y ↔ ∀ φ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ y) *ᵥ (ψ ∘ y) = 0 := by
  refine ⟨fun c φ ψ => (Submodule.mem_bot ℚ).1 (c.2.le (Submodule.subset_span
    ⟨_, mem_real_span_of_rational_duals.1 (small_range_sequence_of_det hy).2.2 φ, _, mem_real_span_of_rational_duals.1 (small_range_sequence_of_det hy).2.2 ψ, rfl⟩)), fun e => ?_⟩
  obtain ⟨U, u, k⟩ : ∃ U : RootCorootAxioms D.n, y ∈ derivation_residue_set U ∧ ∀ a, (∀ φ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ a *ᵥ (φ ∘ y) = 0) → ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 :=
    ⟨Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ y), mem_real_span_of_rational_duals.2 fun φ => Submodule.subset_span ⟨φ, rfl⟩, fun a h _ m =>
      (Submodule.span_le (p := LinearMap.ker (ad D.L ℚ a).mulVecLin)).2 (Set.range_subset_iff.2 h) m⟩
  have z : ∀ a ∈ U, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 := fun a p => k a fun φ => by rw [ad_mul_vec_eq_neg_swap, k _ (e φ) a p, neg_zero]
  have l : D.subobject_of_weighted_submodule y ≤ U := sInf_le ⟨fun a p b q => by rw [z a p b q]; exact zero_mem _, u⟩
  exact ⟨hy, Submodule.span_eq_bot.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact z a (l p) b (l q))⟩
section
variable (h : D.Hom D' α)
include h
theorem rational_matrix_bound_base (hy : y ∈ D.X) : exists_positive_trace_ratio α *ᵥ y ∈ D'.X := h.2 y hy
theorem homogeneous_eval_normalize (x) : ad D'.L ℝ (exists_positive_trace_ratio α *ᵥ x) * exists_positive_trace_ratio α = exists_positive_trace_ratio α * ad D.L ℝ x :=
  (mul_vec_mem_of_generators (W := LinearMap.eqLocus ((mulLinearMap ℝ).flip (exists_positive_trace_ratio α) ∘ₗ matrix_to_derivation_polynomial D'.L ℝ ∘ₗ (exists_positive_trace_ratio α).mulVecLin) (mulLinearMap ℝ (exists_positive_trace_ratio α) ∘ₗ matrix_to_derivation_polynomial D.L ℝ))).2
    (fun x _ => show ad D'.L ℝ (exists_positive_trace_ratio α *ᵥ _) * exists_positive_trace_ratio α = exists_positive_trace_ratio α * ad D.L ℝ _ by rw [lifted_matrix_mul_vec, ad_rat_cast_2, ad_rat_cast_2, ← matrix_transform_mul_1, ← matrix_transform_mul_1, h.1]) mem_derivation_residue_set_top
theorem complex_structure_intertwine_map (y) : D'.complex_structure_intertwine (exists_positive_trace_ratio α *ᵥ y) * (exists_positive_trace_ratio α).map ofReal = (exists_positive_trace_ratio α).map ofReal * D.complex_structure_intertwine y := by
  rw [IsHypersurfacePresentation.complex_structure_intertwine, IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, ad_complexification, ← of_real_matrix_mul_1, ← of_real_matrix_mul_1, homogeneous_eval_normalize h]
theorem projection_intertwines_matrix (y) : D'.pm (exists_positive_trace_ratio α *ᵥ y) * (exists_positive_trace_ratio α).map ofReal = (exists_positive_trace_ratio α).map ofReal * D.pm y :=
  intertwine_smul _ (intertwining_sub (intertwine_smul I (complex_structure_intertwine_map h y)) (intertwine_sq (complex_structure_intertwine_map h y)))
theorem mat_106 (y) : D'.exi_101 (exists_positive_trace_ratio α *ᵥ y) * (exists_positive_trace_ratio α).map ofReal = (exists_positive_trace_ratio α).map ofReal * D.exi_101 y := by
  rw [IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.exi_101, ← neg_smul, ← neg_smul]
  exact intertwine_smul _ (intertwines_add (intertwine_smul I (complex_structure_intertwine_map h y)) (intertwine_sq (complex_structure_intertwine_map h y)))
theorem intertwine_transformed_operator (Z) : D'.e2 ((exists_positive_trace_ratio α).map ofReal *ᵥ Z) * (exists_positive_trace_ratio α).map ofReal = (exists_positive_trace_ratio α).map ofReal * D.e2 Z := by
  have c : ad D'.L ℂ ((exists_positive_trace_ratio α).map ofReal *ᵥ Z) * (exists_positive_trace_ratio α).map ofReal = (exists_positive_trace_ratio α).map ofReal * ad D.L ℂ Z := by
    obtain ⟨u, v, rfl⟩ := weighted_monomial_mem Z
    rw [mulVec_add, mulVec_smul, ad_add_3, ad_add_3, ad_smul_of_comm_ring, ad_smul_of_comm_ring, ← complexify_mul_vec_1, ← complexify_mul_vec_1]
    exact intertwines_add (complex_structure_intertwine_map h u) (intertwine_smul I (complex_structure_intertwine_map h v))
  exact intertwines_add (intertwines_add intertwines_one c) (intertwine_smul _ (intertwine_sq c))
theorem co_mul_vec_eq_map_of_real_mul_vec (hy : y ∈ D.X) (hx : x ∈ D.X) : D'.co (exists_positive_trace_ratio α *ᵥ y) (exists_positive_trace_ratio α *ᵥ x) = (exists_positive_trace_ratio α).map ofReal *ᵥ D.co y x := by
  have k := inverse_intertwines_1 (intertwines_add (intertwine_mul (projection_intertwines_matrix h x) (projection_intertwines_matrix h y)) (intertwine_mul (intertwining_sub intertwines_one (projection_intertwines_matrix h x)) (intertwining_sub intertwines_one (projection_intertwines_matrix h y))))
    (((hypersurface_analytic_matrix_condition D').1 _ (rational_matrix_bound_base h hy)).2 _ (rational_matrix_bound_base h hx)).2.2.1.isUnit (((hypersurface_analytic_matrix_condition D).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [IsHypersurfacePresentation.co, IsHypersurfacePresentation.co, complexify_mul_vec_1, intertwine_mul_vec (projection_intertwines_matrix h x), intertwine_mul_vec k, mulVec_smul]
theorem affine_pullback_mem_of_matrix (b : D'.y₀ = exists_positive_trace_ratio α *ᵥ D.y₀) {f : complex_coordinate_condition D'.n ℝ → ℂ} (a : f ∈ D'.affine_pullback_mem) : (fun y => f (exists_positive_trace_ratio α *ᵥ y)) ∈ D.affine_pullback_mem := by
  obtain ⟨⟨F, p, r⟩, C, c, t⟩ := a
  have e : ∀ x ∈ D.X, D'.co D'.y₀ (exists_positive_trace_ratio α *ᵥ x) = (exists_positive_trace_ratio α).map ofReal *ᵥ D.co D.y₀ x := fun x m => by rw [b]; exact co_mul_vec_eq_map_of_real_mul_vec h exists_bounded_polynomial_coefficients m
  refine ⟨⟨fun ξ => F ((exists_positive_trace_ratio α).map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap ((exists_positive_trace_ratio α).map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, rational_matrix_bound_base h hx, e x hx⟩), fun x hx => (r _ (rational_matrix_bound_base h hx)).trans (congrArg F (e x hx))⟩,
    |C| * (1 + ‖LinearMap.toContinuousLinearMap (exists_positive_trace_ratio α).mulVecLin‖) ^ c, c, fun y hy => (t _ (rational_matrix_bound_base h hy)).trans ?_⟩
  have t : ‖exists_positive_trace_ratio α *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap (exists_positive_trace_ratio α).mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_nonneg y, norm_nonneg (LinearMap.toContinuousLinearMap (exists_positive_trace_ratio α).mulVecLin)]
theorem commute_adjoin_of_commute_pow (c : D.complex_matrix_function_condition y) : D'.complex_matrix_function_condition (exists_positive_trace_ratio α *ᵥ y) := (mem_centralizer_iff_forall_mul_comm (rational_matrix_bound_base h c.1)).2 fun φ ψ => by
  rw [linear_map_comp_rat_mul_vec, linear_map_comp_rat_mul_vec, intertwine_mul_vec (h.1 _).symm, (mem_centralizer_iff_forall_mul_comm c.1).1 c, mulVec_zero]
end
theorem finite_type_countable_fibre_relations {n : ℕ} (γ δ : matrix_transformation_group n) : pairing_condition_of_abs_det_le (γ * δ) = pairing_condition_of_abs_det_le γ * pairing_condition_of_abs_det_le δ := lift_mul_eq_lift_add γ δ
theorem map_zeta_ratio_inv_action {n : ℕ} : pairing_condition_of_abs_det_le (1 : matrix_transformation_group n) = 1 := matrix_lift_one
theorem mixed_monomial_coordinate {n : ℕ} (γ : matrix_transformation_group n) : pairing_condition_of_abs_det_le γ * pairing_condition_of_abs_det_le γ⁻¹ = 1 ∧ pairing_condition_of_abs_det_le γ⁻¹ * pairing_condition_of_abs_det_le γ = 1 := lift_mul_inv_and_inv_mul γ
def CompatibleLevelOperators {a b : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) : Subgroup (matrix_transformation_group b × matrix_transformation_group a) where
  carrier := {p | pairing_condition_of_abs_det_le p.2 * α = α * pairing_condition_of_abs_det_le p.1}
  mul_mem' {p q} h k := show pairing_condition_of_abs_det_le (p.2 * q.2) * α = α * pairing_condition_of_abs_det_le (p.1 * q.1) by rw [finite_type_countable_fibre_relations, finite_type_countable_fibre_relations]; exact intertwine_mul h k
  one_mem' := show pairing_condition_of_abs_det_le 1 * α = α * pairing_condition_of_abs_det_le 1 by rw [map_zeta_ratio_inv_action, map_zeta_ratio_inv_action, intertwines_one]
  inv_mem' {p} h := show pairing_condition_of_abs_det_le p.2⁻¹ * α = α * pairing_condition_of_abs_det_le p.1⁻¹ by
    rw [← Matrix.mul_one (pairing_condition_of_abs_det_le _ * α), ← (mixed_monomial_coordinate p.1).1, ← Matrix.mul_assoc, Matrix.mul_assoc _ α, ← show pairing_condition_of_abs_det_le p.2 * α = _ from h,
      ← Matrix.mul_assoc, (mixed_monomial_coordinate _).2, Matrix.one_mul]
theorem trace_ratio_intertwines_action (h : pairing_condition_of_abs_det_le g * α = α * pairing_condition_of_abs_det_le γ) : exists_congruent_lift_of_small_coordinates ℝ g * exists_positive_trace_ratio α = exists_positive_trace_ratio α * exists_congruent_lift_of_small_coordinates ℝ γ := by rw [← integral_matrix_cast_eq, ← integral_matrix_cast_eq, ← matrix_transform_mul_1, ← matrix_transform_mul_1, h]
theorem arithmetic_action_intertwines_1 (h : pairing_condition_of_abs_det_le g * α = α * pairing_condition_of_abs_det_le γ) (y) : arithmeticAction_1 g (exists_positive_trace_ratio α *ᵥ y) = exists_positive_trace_ratio α *ᵥ arithmeticAction_1 γ y := intertwine_mul_vec (trace_ratio_intertwines_action h) y
theorem local_parameter_commutes_map (h : pairing_condition_of_abs_det_le g * α = α * pairing_condition_of_abs_det_le γ) : local_parameter D' g * (exists_positive_trace_ratio α).map ofReal = (exists_positive_trace_ratio α).map ofReal * local_parameter D γ := by
  rw [local_parameter_eq_complexification, local_parameter_eq_complexification, ← of_real_matrix_mul_1, ← of_real_matrix_mul_1, trace_ratio_intertwines_action h]
theorem la (m : γ ∈ D.norm_kronecker_eq_mul M) : real_matrix_condition D.L D.y₀ γ := (((canonical_heights D M).1 γ).1 m).1
theorem exists_entry_sub_one_eq_mul (m : γ ∈ D.norm_kronecker_eq_mul M) (i j) : ∃ k : ℤ, (pairing_condition_of_abs_det_le γ - 1) i j = M * k := by
  obtain ⟨k, e⟩ := (((canonical_heights D M).1 γ).1 m).2 i j
  exact ⟨k, by rw [show (pairing_condition_of_abs_det_le γ - 1) i j = ((γ.1 - 1) i j : ℤ) by simp [pairing_condition_of_abs_det_le, one_apply], e]; push_cast; rfl⟩
theorem generated_le_of_subset (d : M ∣ N) : D.norm_kronecker_eq_mul N ≤ D.norm_kronecker_eq_mul M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem signed_level_of_index_bound {Γ : Subgroup (matrix_transformation_group D.n)} {Y : ℕ} (l : Γ ≤ D.norm_kronecker_eq_mul N) (a : Γ.relIndex (D.norm_kronecker_eq_mul N) ≠ 0 ∧ Γ.relIndex (D.norm_kronecker_eq_mul N) ≤ Y)
    (p : 0 < N) (d : 3 ∣ N) : Sig_100 D Γ (Y * N ^ D.n ^ 2) :=
  have t := is_adjoint_weight_basis.PolynomialRelations_8.field_tower_polynomial_criterion (D := D) p d
  ⟨l.trans t.1, by
    rw [← Subgroup.relIndex_mul_relIndex Γ _ _ l t.1]
    exact ⟨mul_pos (Nat.pos_of_ne_zero a.1) t.2.1, Nat.mul_le_mul a.2 t.2.2⟩⟩
theorem rational_matrix_denominator_bound_1 {ψ : Matrix (Fin D.n) (Fin D'.n) ℚ} {d d' : ℕ} (i : ψ * α = 1) (a : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (hd : ∀ i j, (d : ℚ) * ψ i j ∈ (⊥ : Subring ℚ)) (hd' : ∀ i j, (d' : ℚ) * α i j ∈ (⊥ : Subring ℚ))
    (b : ∀ (g : matrix_transformation_group D'.n) A, real_matrix_condition D'.L D'.y₀ g → pairing_condition_of_abs_det_le g * α = α * A → A * ψ = ψ * pairing_condition_of_abs_det_le g → ∀ x ∈ D.X, exists_positive_trace_ratio A *ᵥ x ∈ D.X)
    (m : g ∈ D'.norm_kronecker_eq_mul (N * (d * d'))) (c : pairing_condition_of_abs_det_le g * (α * ψ) = α * ψ * pairing_condition_of_abs_det_le g) :
    ∃ γ ∈ D.norm_kronecker_eq_mul N, pairing_condition_of_abs_det_le g * α = α * pairing_condition_of_abs_det_le γ ∧ pairing_condition_of_abs_det_le γ * ψ = ψ * pairing_condition_of_abs_det_le g := by
  have n : ∀ A B : transform_compatible D.n ℚ, α * A = α * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  have k : ∀ g ∈ D'.norm_kronecker_eq_mul (N * (d * d')), pairing_condition_of_abs_det_le g * (α * ψ) = α * ψ * pairing_condition_of_abs_det_le g → ∃ A, (pairing_condition_of_abs_det_le g * α = α * A ∧ A * ψ = ψ * pairing_condition_of_abs_det_le g) ∧
      D.Hom D A ∧ ∀ i j, ∃ m : ℤ, (A - 1) i j = N * m := fun g m c => by
    have w : pairing_condition_of_abs_det_le g * α = α * (ψ * (pairing_condition_of_abs_det_le g * α)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← c, Matrix.mul_assoc, Matrix.mul_assoc, i, Matrix.mul_one]
    have w' : ψ * (pairing_condition_of_abs_det_le g * α) * ψ = ψ * pairing_condition_of_abs_det_le g := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, c, Matrix.mul_assoc, ← Matrix.mul_assoc, i, Matrix.one_mul]
    refine ⟨_, ⟨w, w'⟩, ⟨fun x => n _ _ ?_, b g _ (la m) w w'⟩, ?_⟩
    · rw [← intertwine_mul w (a x).symm, ← intertwine_mul (a _).symm w, ← intertwine_mul_vec w]
      exact congrArg (· * α) (mul_ad_eq_ad_mul (la m) _)
    rw [show ψ * (pairing_condition_of_abs_det_le g * α) - 1 = ψ * ((pairing_condition_of_abs_det_le g - 1) * α) by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, i]]
    exact matrix_common_denominator_relation hd hd' (exists_entry_sub_one_eq_mul m)
  obtain ⟨A, p1, p2, projection_eq_of_bracket_eq_zero⟩ := k g m c
  obtain ⟨A', r1, r2, add_le_mul_add_div⟩ := k g⁻¹ (inv_mem m) ((CompatibleLevelOperators (α * ψ)).inv_mem (x := (g, g)) c)
  obtain ⟨γ, u, rfl⟩ := exists_congruence_lift (n _ _ (by rw [← intertwine_mul p1.1 r1.1, (mixed_monomial_coordinate g).1, intertwines_one])) p2 r2 projection_eq_of_bracket_eq_zero add_le_mul_add_div
  exact ⟨γ, u, p1⟩
theorem ad_mul_vec_eq_inclusion_mul_ad_mul_projection {R : Type} [Field R] {π : Matrix (Fin D.n) (Fin D'.n) R} {ι : Matrix (Fin D'.n) (Fin D.n) R}
    (h : ∀ x, ad D'.L R x * ι = ι * ad D.L R (π *ᵥ x)) (v) : ad D'.L R (ι *ᵥ v) = ι * (ad D.L R v * π) :=
  mulVec_injective (funext fun x => by
    rw [ad_mul_vec_eq_neg_swap, intertwine_mul_vec (h x), ad_mul_vec_eq_neg_swap, mulVec_neg, neg_neg, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc])
variable (D) in
def automorphic_forms (Γ : Subgroup (matrix_transformation_group D.n)) (k : ℕ) : Submodule ℂ (complex_coordinate_condition D.n ℝ → ℂ) where
  carrier := {f | f ∈ D.affine_pullback_mem ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * f y}
  add_mem' a b := ⟨(analytic_on_complex_ball.P.intertwining_condition D).add_mem a.1 b.1, fun γ m y t => by rw [Pi.add_apply, Pi.add_apply, a.2 γ m y t, b.2 γ m y t, mul_add]⟩
  zero_mem' := ⟨(analytic_on_complex_ball.P.intertwining_condition D).zero_mem, fun _ _ _ _ => (mul_zero _).symm⟩
  smul_mem' c _ a := ⟨(analytic_on_complex_ball.P.intertwining_condition D).smul_mem a.1 c, fun γ m y t => by rw [Pi.smul_apply, Pi.smul_apply, a.2 γ m y t, mul_smul_comm]⟩
theorem ope_100 {Γ k f} : FilteredRationalSection D Γ 1 k f ↔ f ∈ automorphic_forms D Γ k := is_adjoint_weight_basis.PolynomialRelations_8.filtered_section_one_iff

end PolynomialMethods.AdjointGeneratingTriple.LocalPolynomialHeights

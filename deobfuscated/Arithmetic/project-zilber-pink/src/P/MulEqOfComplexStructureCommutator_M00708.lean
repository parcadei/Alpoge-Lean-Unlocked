import P.CompatibleLevelOperators_M20610

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.LocalPolynomialHeights
open finite_scale_index Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction Function
open W (valuative_differential_condition bounded_presentation_embedding differential_anticommutes_with_action aeval_eq_zero_iff_of_prime_relation)
open polynomial_differentiation_condition_1 (pairing_condition_of_abs_det_le FilteredRationalSection Sig_100 zilber_pink_height_conjecture)
open analytic_on_complex_ball (local_parameter smooth_continuity_condition_2)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients matrix_action_mem_of_maps_le)
variable {D : IsHypersurfacePresentation} {m : ℕ} {E : Fin m → IsHypersurfacePresentation} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {x : ∀ j, complex_coordinate_condition (E j).n ℝ} {y : complex_coordinate_condition D.n ℝ} {γ : matrix_transformation_group D.n} {g : ∀ j, matrix_transformation_group (E j).n} {N d : ℕ}
variable (ι) in
def bilinear_indexed_matrix (x : ∀ j, complex_coordinate_condition (E j).n ℝ) : complex_coordinate_condition D.n ℝ := ∑ j, exists_positive_trace_ratio (ι j) *ᵥ x j
variable (D E π ι) in
structure DirectSumDecomposition : Prop where
  s : ∀ j, valuative_differential_condition (E j)
  h : ∀ j, D.Hom (E j) (π j)
  o : ∀ j, π j * ι j = 1
  z : ∀ i j, i ≠ j → π i * ι j = 0
  p : ∀ y ∈ D.X, ∑ j, exists_positive_trace_ratio (ι j) *ᵥ exists_positive_trace_ratio (π j) *ᵥ y = y
  b : ∀ j, (E j).y₀ = exists_positive_trace_ratio (π j) *ᵥ D.y₀
namespace DirectSumDecomposition
variable (c : DirectSumDecomposition D E π ι)
include c
theorem o' (j) : exists_positive_trace_ratio (π j) * exists_positive_trace_ratio (ι j) = 1 := by rw [← matrix_transform_mul_1, c.o, trace_ratio_one]
theorem z' (i j) (e : i ≠ j) : exists_positive_trace_ratio (π i) * exists_positive_trace_ratio (ι j) = 0 := by rw [← matrix_transform_mul_1, c.z i j e]; exact Matrix.map_zero _ Rat.cast_zero
theorem coordinate_components_invariant_1 (i) : exists_positive_trace_ratio (π i) *ᵥ bilinear_indexed_matrix ι x = x i := projection_sum_inclusions_1 (π := fun j => exists_positive_trace_ratio (π j)) (ι := fun j => exists_positive_trace_ratio (ι j)) c.o' c.z' x i
theorem exists_coordinate_slice_degree_lt_three (hy : y ∈ D.X) (φ : ℝ →ₗ[ℚ] ℚ) : ∑ j, ι j *ᵥ π j *ᵥ (φ ∘ y) = φ ∘ y := by
  simp only [← linear_map_comp_rat_mul_vec]
  exact (map_sum (φ.compLeft (Fin D.n)) _ _).symm.trans (congrArg (φ ∘ ·) (c.p y hy))
theorem mul_106 (j x) : ad D.L ℚ x * ι j = ι j * ad (E j).L ℚ (π j *ᵥ x) := by
  obtain ⟨G, g1, g2, lift_compatibility_of_intertwining⟩ : ∃ G : RootCorootAxioms D.n, D.y₀ ∈ derivation_residue_set G ∧ (∀ x, ∀ v ∈ G, ad D.L ℚ x *ᵥ v ∈ G) ∧ ∀ v ∈ G, ∑ j, ι j *ᵥ π j *ᵥ v = v := by
    have a : analytic_matrix_data.MatrixNorms.exists_generic_point_of_prime D ≤ derivation_residue_set (sInf {U | ∀ y ∈ D.X, y ∈ derivation_residue_set U}) := Submodule.span_le.2 fun y m => mem_residue_set_sinf.2 fun _ k => k y m
    have b : ∀ V, (∀ y ∈ D.X, y ∈ derivation_residue_set V) → sInf {U | ∀ y ∈ D.X, y ∈ derivation_residue_set U} ≤ V := fun _ k => sInf_le k
    exact ⟨_, a (Submodule.subset_span exists_bounded_polynomial_coefficients), fun x _ w => Submodule.mem_comap.1 (b (Submodule.comap (ad D.L ℚ x).mulVecLin _) (fun y m =>
      mem_residue_set_comap.2 (by rw [← ad_rat_cast_2]; exact a (analytic_matrix_data.MatrixNorms.valuation_approximation_of_dedekind _ (Submodule.subset_span m)))) w), fun v m =>
      (LinearMap.sum_apply _ (fun j => (ι j).mulVecLin ∘ₗ (π j).mulVecLin) v).symm.trans (b (LinearMap.eqLocus _ .id)
        (fun y t => mem_real_span_of_rational_duals.2 fun φ => (LinearMap.sum_apply _ _ _).trans (c.exists_coordinate_slice_degree_lt_three t φ)) m)⟩
  have shifted_commutator_sandwich_eq_zero : ∀ x, ∀ v ∈ G, (∀ i, i ≠ j → ad (E i).L ℚ (π i *ᵥ x) *ᵥ π i *ᵥ v = 0) →
      ad D.L ℚ x *ᵥ v = ι j *ᵥ ad (E j).L ℚ (π j *ᵥ x) *ᵥ π j *ᵥ v := fun x v m t => by
    rw [← lift_compatibility_of_intertwining _ (g2 x v m), Finset.sum_eq_single j (fun i _ e => by rw [← intertwine_mul_vec ((c.h i).1 x).symm, t i e, mulVec_zero]) (by simp),
      intertwine_mul_vec ((c.h j).1 x).symm]
  have mul_vec_mem_ideal_1 : ∀ v, π j *ᵥ ι j *ᵥ v = v := fun v => by rw [mulVec_mulVec, c.o, one_mulVec]
  have sum_imaginary_smul_eq : ∀ i, i ≠ j → ∀ v, π i *ᵥ ι j *ᵥ v = 0 := fun i e v => by rw [mulVec_mulVec, c.z i j e, zero_mulVec]
  have t : G.map (π j).mulVecLin = ⊤ := ((c.s j).2 _ (by
    rintro u _ ⟨v, m, rfl⟩
    exact ⟨_, g2 (ι j *ᵥ u) v m, (intertwine_mul_vec ((c.h j).1 _).symm v).symm.trans (by rw [mul_vec_mem_ideal_1]; rfl)⟩)).resolve_left fun e => (c.s j).1 (by
      have : (E j).y₀ ∈ derivation_residue_set (G.map (π j).mulVecLin) := by rw [map_mem_of_generators_mem, c.b j]; exact ⟨_, g1, rfl⟩
      rw [e] at this
      exact (mul_vec_mem_of_generators (W := ⊥)).2 (by rintro _ rfl; exact funext fun _ => Rat.cast_zero) this)
  have exists_integral_commutator_expansion : ∀ u w, ι j *ᵥ ad (E j).L ℚ u *ᵥ w ∈ G := fun u w => by
    obtain ⟨v, m, rfl⟩ := t.ge (Submodule.mem_top (x := w))
    have := g2 (ι j *ᵥ u) v m
    rwa [shifted_commutator_sandwich_eq_zero _ v m fun i e => by rw [sum_imaginary_smul_eq i e, ad_zero_2, zero_mulVec], mul_vec_mem_ideal_1] at this
  have sum_vanishes_iff_on_uniqueness_sets : ∀ v, ι j *ᵥ v ∈ G := fun v => ((c.s j).2 (G.comap (ι j).mulVecLin) fun u w _ => exists_integral_commutator_expansion u w).elim (fun e => by
    rw [eq_zero_of_ad_eq_zero (E j).mem (x := v) (mulVec_injective (funext fun w => ((Submodule.mem_bot ℚ).1 (e.le (exists_integral_commutator_expansion v w))).trans
      (zero_mulVec w).symm)), mulVec_zero]
    exact zero_mem _) fun e => e.ge trivial
  exact mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, shifted_commutator_sandwich_eq_zero x _ (sum_vanishes_iff_on_uniqueness_sets v) fun i e => by rw [sum_imaginary_smul_eq i e, mulVec_zero], mul_vec_mem_ideal_1])
theorem ad_inclusion_eq (j x) : ad D.L ℝ x * exists_positive_trace_ratio (ι j) = exists_positive_trace_ratio (ι j) * ad (E j).L ℝ (exists_positive_trace_ratio (π j) *ᵥ x) :=
  (mul_vec_mem_of_generators (W := LinearMap.eqLocus ((mulLinearMap ℝ).flip (exists_positive_trace_ratio (ι j)) ∘ₗ matrix_to_derivation_polynomial D.L ℝ)
    (mulLinearMap ℝ (exists_positive_trace_ratio (ι j)) ∘ₗ matrix_to_derivation_polynomial (E j).L ℝ ∘ₗ (exists_positive_trace_ratio (π j)).mulVecLin))).2 (fun x _ =>
      show ad D.L ℝ _ * exists_positive_trace_ratio (ι j) = exists_positive_trace_ratio (ι j) * ad (E j).L ℝ (exists_positive_trace_ratio (π j) *ᵥ _) by rw [lifted_matrix_mul_vec, ad_rat_cast_2, ad_rat_cast_2, ← matrix_transform_mul_1, ← matrix_transform_mul_1, c.mul_106]) mem_derivation_residue_set_top
theorem e721402 (hy : y ∈ D.X) (j) : AffineLieEmbedding (E j) D (exists_positive_trace_ratio (ι j)) (y - exists_positive_trace_ratio (ι j) *ᵥ exists_positive_trace_ratio (π j) *ᵥ y) 1 := by
  have mul_vec_mem_ideal_1 : ∀ v, exists_positive_trace_ratio (π j) *ᵥ exists_positive_trace_ratio (ι j) *ᵥ v = v := fun v => by rw [mulVec_mulVec, c.o', one_mulVec]
  have a : ∀ x, ad D.L ℝ (exists_positive_trace_ratio (ι j) *ᵥ x) * exists_positive_trace_ratio (ι j) = exists_positive_trace_ratio (ι j) * ad (E j).L ℝ x := fun x => by rw [c.ad_inclusion_eq, mul_vec_mem_ideal_1]
  have b : ad D.L ℝ (y - exists_positive_trace_ratio (ι j) *ᵥ exists_positive_trace_ratio (π j) *ᵥ y) * exists_positive_trace_ratio (ι j) = 0 := by rw [c.ad_inclusion_eq, mulVec_sub, mul_vec_mem_ideal_1, sub_self, ad_zero_2, Matrix.mul_zero]
  refine ⟨a, b, fun x hx => ?_, LeftInverse.injective (g := (exists_positive_trace_ratio (π j)).mulVec) mul_vec_mem_ideal_1, exists_endomorphism_of_transcendence_basis fun u v => by
    rw [one_smul, dot_killing_mul_vec_eq_trace_2, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, dot_killing_mul_vec_eq_trace_2, ad_mul_vec_eq_inclusion_mul_ad_mul_projection (c.ad_inclusion_eq j) u,
      Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, a, Matrix.mul_assoc, ← Matrix.mul_assoc (exists_positive_trace_ratio (π j)), c.o', Matrix.one_mul]⟩
  obtain ⟨v, -, rfl, -⟩ := ((exists_generic_point_of_prime (E j)).2.2.2.2 _ (rational_matrix_bound_base (c.h j) hy)).2.2.1 x hx
  have e1 : NormedSpace.exp (ad D.L ℝ (exists_positive_trace_ratio (ι j) *ᵥ v)) * exists_positive_trace_ratio (ι j) = exists_positive_trace_ratio (ι j) * NormedSpace.exp (ad (E j).L ℝ v) :=
    exp_pair_mem (intertwiner_subalgebra (exists_positive_trace_ratio (ι j))) (A := ad D.L ℝ (exists_positive_trace_ratio (ι j) *ᵥ v)) (B := ad (E j).L ℝ v) (a v)
  have e0 : ad D.L ℝ (exists_positive_trace_ratio (ι j) *ᵥ v) *ᵥ (y - exists_positive_trace_ratio (ι j) *ᵥ exists_positive_trace_ratio (π j) *ᵥ y) = 0 := by
    rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec v, b, zero_mulVec, neg_zero]
  have e2 : _ * _ = _ * _ := exp_pair_mem (intertwiner_subalgebra (replicateCol (Fin 1) (y - exists_positive_trace_ratio (ι j) *ᵥ exists_positive_trace_ratio (π j) *ᵥ y))) (A := ad D.L ℝ (exists_positive_trace_ratio (ι j) *ᵥ v))
    (B := 0) (show _ * _ = _ * _ from Matrix.ext fun i _ => (congrFun e0 i).trans (by simp))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at e2
  replace e2 : NormedSpace.exp (ad D.L ℝ (exists_positive_trace_ratio (ι j) *ᵥ v)) *ᵥ (y - exists_positive_trace_ratio (ι j) *ᵥ exists_positive_trace_ratio (π j) *ᵥ y) = y - exists_positive_trace_ratio (ι j) *ᵥ exists_positive_trace_ratio (π j) *ᵥ y :=
    funext fun i => congrFun (congrFun e2 i) 0
  rw [← intertwine_mul_vec e1, ← e2, ← mulVec_add, add_sub_cancel]
  exact (finite_family_of_mem_centralizer (exp_ad_mem_centralizer _)).2 y hy
theorem generated_degree_bound_comp_shift (j t) : bilinear_indexed_matrix ι (update x j t) = exists_positive_trace_ratio (ι j) *ᵥ t + (bilinear_indexed_matrix ι x - exists_positive_trace_ratio (ι j) *ᵥ exists_positive_trace_ratio (π j) *ᵥ bilinear_indexed_matrix ι x) := by
  rw [c.coordinate_components_invariant_1, bilinear_indexed_matrix, bilinear_indexed_matrix, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j), update_self,
    add_sub_cancel_left]
  exact congrArg _ (Finset.sum_congr rfl fun i m => by rw [update_of_ne (Finset.ne_of_mem_erase m)])
theorem ad_commutes_with_local_operators (h : ∀ j, x j ∈ (E j).X) : bilinear_indexed_matrix ι x ∈ D.X := algebraic_independent_of_adjoin_eq_top (P := fun u => bilinear_indexed_matrix ι u ∈ D.X) (x₀ := fun j => exists_positive_trace_ratio (π j) *ᵥ D.y₀)
  ((congrArg (· ∈ D.X) (c.p _ exists_bounded_polynomial_coefficients)).mpr exists_bounded_polynomial_coefficients) fun y j m => (congrArg (· ∈ D.X) (c.generated_degree_bound_comp_shift j _)).mpr ((c.e721402 m j).mem _ (h j))
theorem arithmetic_action_mem_and_mul (a : real_matrix_condition D.L D.y₀ γ) (r : ∀ j, pairing_condition_of_abs_det_le (g j) * π j = π j * pairing_condition_of_abs_det_le γ) (hy : y ∈ D.X) :
    arithmeticAction_1 γ y = bilinear_indexed_matrix ι fun j => arithmeticAction_1 (g j) (exists_positive_trace_ratio (π j) *ᵥ y) :=
  (c.p _ (matrix_action_mem_of_maps_le a hy)).symm.trans (Finset.sum_congr rfl fun j _ => congrArg _ (arithmetic_action_intertwines_1 (r j) y).symm)
theorem automorphy_factor_projection (r : ∀ j, pairing_condition_of_abs_det_le (g j) * π j = π j * pairing_condition_of_abs_det_le γ) (hy : y ∈ D.X) :
    D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y = ∏ j, (E j).automorphy_factor_pow_ne_zero_and_continuous (local_parameter (E j) (g j)) (exists_positive_trace_ratio (π j) *ᵥ y) := by
  have pl : ∀ j, (E j).exi_101 (E j).y₀ * (exists_positive_trace_ratio (π j)).map ofReal = (exists_positive_trace_ratio (π j)).map ofReal * D.exi_101 D.y₀ := fun j => by
    rw [c.b j]; exact mat_106 (c.h j) _
  have t : D.exi_101 D.y₀ = D.complex_structure_intertwine D.y₀ * -((2 : ℂ)⁻¹ • (I • 1 + D.complex_structure_intertwine D.y₀)) := by
    rw [IsHypersurfacePresentation.exi_101, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, mul_one, sq]
  generalize -((2 : ℂ)⁻¹ • (I • 1 + D.complex_structure_intertwine D.y₀)) = T at t
  refine det_eq_prod_block_dets (π := fun j => (exists_positive_trace_ratio (π j)).map ofReal) (ι := fun j => (exists_positive_trace_ratio (ι j)).map ofReal) (Y := D.complex_structure_intertwine D.y₀)
    (T := T * (local_parameter D γ * D.e2 (D.co D.y₀ y) * D.exi_101 D.y₀) - T)
    (fun j => (of_real_matrix_mul_1 _ _).symm.trans (by rw [c.o']; exact Matrix.map_one _ ofReal_zero ofReal_one))
    (fun i j e => (of_real_matrix_mul_1 _ _).symm.trans (by rw [c.z' i j e]; exact Matrix.map_zero _ ofReal_zero))
    (fun j => intertwines_add (intertwine_mul (intertwine_mul (intertwine_mul (pl j) (local_parameter_commutes_map (r j))) (by rw [c.b j, co_mul_vec_eq_map_of_real_mul_vec (c.h j) exists_bounded_polynomial_coefficients hy]; exact intertwine_transformed_operator (c.h j) _)) (pl j))
      (intertwining_sub intertwines_one (pl j))) (by rw [mul_sub, ← mul_assoc (D.complex_structure_intertwine _), ← t]; noncomm_ring) ?_
  simp only [IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, ← of_real_matrix_mul_1]
  refine (map_sum ofRealHom.mapMatrix _ _).symm.trans (congrArg (Matrix.map · ofReal) ?_)
  exact (Finset.sum_congr rfl fun j _ => by rw [ad_mul_vec_eq_inclusion_mul_ad_mul_projection (c.ad_inclusion_eq j), homogeneous_eval_normalize (c.h j)]).trans ((ad_sum_1 _ _).symm.trans (congrArg _ (c.p _ exists_bounded_polynomial_coefficients)))
theorem coordinate_field_condition_pderiv : ∑ j, differential_anticommutes_with_action (E j) ≤ differential_anticommutes_with_action D := (Nat.le_div_iff_mul_le two_pos).2 (by
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum fun j _ => Nat.div_mul_le_self _ _).trans (sum_block_ranks_le_rank (π := fun j => exists_positive_trace_ratio (π j)) (ι := fun j => exists_positive_trace_ratio (ι j))
    c.o' c.z' fun j => (c.ad_inclusion_eq j _).trans (by rw [← c.b j])))
theorem nat_abs_le_level_bound : m ≤ D.n := by
  simpa using (Finset.card_nsmul_le_sum _ _ 1 fun j _ => (is_adjoint_weight_basis.PolynomialRelations_8.exists_differential_index_succ (c.s j)).elim fun _ e => by omega).trans
    (c.coordinate_field_condition_pderiv.trans is_adjoint_weight_basis.PolynomialRelations_8.differential_index_le_dimension)
theorem residue_comparison_of_hypersurface (h : ∀ j, (E j).complex_matrix_function_condition (x j)) : D.complex_matrix_function_condition (bilinear_indexed_matrix ι x) := (mem_centralizer_iff_forall_mul_comm (c.ad_commutes_with_local_operators fun j => (h j).1)).2 fun φ ψ => by
  rw [← c.exists_coordinate_slice_degree_lt_three (c.ad_commutes_with_local_operators fun j => (h j).1) ψ, mulVec_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [intertwine_mul_vec (c.mul_106 j _), ← linear_map_comp_rat_mul_vec, ← linear_map_comp_rat_mul_vec, c.coordinate_components_invariant_1, (mem_centralizer_iff_forall_mul_comm (h j).1).1 (h j), mulVec_zero]
variable (hd : ∀ j a b, (d : ℚ) * π j a b ∈ (⊥ : Subring ℚ)) (hd' : ∀ j a b, (d : ℚ) * ι j a b ∈ (⊥ : Subring ℚ))
include hd hd'
theorem exi_145 (t : 3 ∣ N) (h : γ ∈ D.norm_kronecker_eq_mul (N * (d * d))) (j) : ∃ g ∈ (E j).norm_kronecker_eq_mul N, pairing_condition_of_abs_det_le g * π j = π j * pairing_condition_of_abs_det_le γ :=
  (rational_matrix_denominator_bound_1 (c.o j) (fun x => by rw [c.mul_106, mulVec_mulVec, c.o, one_mulVec]) (hd j) (hd' j) (fun γ A a _ e x hx => by
    have := rational_matrix_bound_base (c.h j) (matrix_action_mem_of_maps_le a (c.ad_commutes_with_local_operators (valuation_of_transcendence_basis (X := fun i => (E i).X) (fun i => exists_bounded_polynomial_coefficients) hx)))
    rwa [show exists_positive_trace_ratio (π j) *ᵥ arithmeticAction_1 γ _ = _ from (intertwine_mul_vec (show exists_positive_trace_ratio A * exists_positive_trace_ratio (π j) = exists_positive_trace_ratio (π j) * exists_congruent_lift_of_small_coordinates ℝ γ by
      rw [← integral_matrix_cast_eq, ← matrix_transform_mul_1, ← matrix_transform_mul_1, e]) _).symm, c.coordinate_components_invariant_1, update_self] at this) h
    (is_adjoint_weight_basis.IntegralMatrixPolynomials.commute_of_commute_ad (t.mul_right _) h _ fun z => by
      rw [Matrix.mul_assoc, (c.h j).1, ← Matrix.mul_assoc, ← c.mul_106, Matrix.mul_assoc]).symm).imp fun _ u => ⟨u.1, u.2.2⟩
theorem up (h : ∀ j, g j ∈ (E j).norm_kronecker_eq_mul (N * (d * d))) : ∃ γ ∈ D.norm_kronecker_eq_mul N, ∀ j, pairing_condition_of_abs_det_le (g j) * π j = π j * pairing_condition_of_abs_det_le γ := by
  have k : ∀ g : ∀ j, matrix_transformation_group (E j).n, (∀ j, g j ∈ (E j).norm_kronecker_eq_mul (N * (d * d))) → ∃ A, (∀ j, pairing_condition_of_abs_det_le (g j) * π j = π j * A) ∧
      (1 - ∑ j, ι j * π j) * A = 1 - ∑ j, ι j * π j ∧ D.Hom D A ∧ ∀ i j, ∃ m : ℤ, (A - 1) i j = N * m := fun g h => by
    have l : ∀ i, pairing_condition_of_abs_det_le (g i) * π i = π i * (1 + ∑ j, ι j * ((pairing_condition_of_abs_det_le (g j) - 1) * π j)) := fun i => by
      rw [Matrix.mul_add, projection_sum_inclusions c.o c.z, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
    refine ⟨_, l, (definable_formula_exists_arrays c.o c.z _ _).trans (mul_one _), ⟨fun x => eq_of_projections_and_complement (π := π) (ι := ι) (fun i => ?_) ?_, fun y hy => ?_⟩, fun a b => ?_⟩
    · rw [← intertwine_mul (l i) ((c.h i).1 x).symm, ← intertwine_mul ((c.h i).1 _).symm (l i), ← intertwine_mul_vec (l i)]
      exact congrArg (· * π i) (mul_ad_eq_ad_mul (la (h i)) _)
    · rw [← mul_assoc, definable_formula_exists_arrays c.o c.z, mul_one, mul_add (ad D.L ℚ _), Finset.mul_sum]
      simp only [← Matrix.mul_assoc (ad D.L ℚ _), c.mul_106, Matrix.mul_assoc (ι _)]
      rw [definable_formula_exists_arrays c.o c.z, mul_one, add_mulVec, one_mulVec, sum_mulVec, ad_add_3, ad_sum_1]
      simp only [← mulVec_mulVec, fun j => ad_mul_vec_eq_inclusion_mul_ad_mul_projection (c.mul_106 j)]
      rw [definable_formula_exists_arrays c.o c.z]
    · have e : ∀ j, (Rat.castHom ℝ).mapMatrix (ι j * ((pairing_condition_of_abs_det_le (g j) - 1) * π j)) = exists_positive_trace_ratio (ι j) * ((exists_congruent_lift_of_small_coordinates ℝ (g j) - 1) * exists_positive_trace_ratio (π j)) := fun j =>
        (matrix_transform_mul_1 _ _).trans (by
          rw [matrix_transform_mul_1, show exists_positive_trace_ratio (pairing_condition_of_abs_det_le (g j) - 1) = _ from (map_sub (Rat.castHom ℝ).mapMatrix _ _).trans (congrArg₂ _ (integral_matrix_cast_eq _) trace_ratio_one)])
      change (Rat.castHom ℝ).mapMatrix _ *ᵥ y ∈ _
      simp only [map_add, map_one, map_sum, e, add_mulVec, one_mulVec, sum_mulVec, ← mulVec_mulVec, sub_mulVec, mulVec_sub,
        Finset.sum_sub_distrib, c.p y hy, add_sub_cancel]
      exact c.ad_commutes_with_local_operators fun j => matrix_action_mem_of_maps_le (la (h j)) (rational_matrix_bound_base (c.h j) hy)
    choose t e using fun j => matrix_common_denominator_relation (hd' j) (hd j) (exists_entry_sub_one_eq_mul (h j)) a b
    exact ⟨∑ j, t j, by simp only [add_sub_cancel_left, Matrix.sum_apply, e, Int.cast_sum, Finset.mul_sum]⟩
  obtain ⟨A, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := k g h
  obtain ⟨A', r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := k (fun j => (g j)⁻¹) fun j => inv_mem (h j)
  obtain ⟨γ, u, rfl⟩ := exists_congruence_lift (eq_of_projections_and_complement (π := π) (ι := ι) (fun i => by rw [← intertwine_mul (p1 i) (r1 i), (mixed_monomial_coordinate _).1, intertwines_one])
    (by rw [← mul_assoc, p2, r2, mul_one])) projection_eq_of_bracket_eq_zero add_le_mul_add_div transpose_mul_form_eq_form_mul mul_pow_add_sq_le
  exact ⟨γ, u, p1⟩
theorem update_action_intertwines_projection (d0 : 0 < d) {Γ B} (l : Sig_100 D Γ B) (j) : ∃ Γ', Sig_100 (E j) Γ' (B * (3 * (d * d)) ^ (E j).n ^ 2) ∧
    ∀ a ∈ Γ', ∃ γ ∈ Γ, ∀ i, pairing_condition_of_abs_det_le (update (fun i => (1 : matrix_transformation_group (E i).n)) j a i) * π i = π i * pairing_condition_of_abs_det_le γ := by
  obtain ⟨φ, e⟩ : ∃ φ : ∀ i, matrix_transformation_group (E j).n × matrix_transformation_group D.n →* matrix_transformation_group D.n × matrix_transformation_group (E i).n, ∀ i p,
      φ i p = (p.2, update (fun i => (1 : matrix_transformation_group (E i).n)) j p.1 i) := ⟨fun i => (MonoidHom.snd _ _).prod ((Pi.evalMonoidHom _ i).comp
        ((MonoidHom.mulSingle (fun i => matrix_transformation_group (E i).n) j).comp (MonoidHom.fst _ _))), fun _ _ => rfl⟩
  obtain ⟨S, s⟩ : ∃ S : Subgroup (matrix_transformation_group (E j).n × matrix_transformation_group D.n), ∀ a γ, (a, γ) ∈ S ↔
      ∀ i, pairing_condition_of_abs_det_le (update (fun i => (1 : matrix_transformation_group (E i).n)) j a i) * π i = π i * pairing_condition_of_abs_det_le γ :=
    ⟨⨅ i, (CompatibleLevelOperators (π i)).comap (φ i), fun a γ => by simp only [Subgroup.mem_iInf, Subgroup.mem_comap, e]; exact Iff.rfl⟩
  have t : ∀ a ∈ (E j).norm_kronecker_eq_mul (3 * (d * d)), ∃ γ ∈ D.norm_kronecker_eq_mul 3, (a, γ) ∈ S := fun a m => by
    simp only [s]
    exact c.up hd hd' ((forall_update_iff (fun i => (1 : matrix_transformation_group (E i).n)) fun i (a : matrix_transformation_group (E i).n) => a ∈ (E i).norm_kronecker_eq_mul (3 * (d * d))).2
      ⟨m, fun i _ => one_mem _⟩)
  have u := exists_common_coordinate_indexing t l.2.1.ne'
  exact ⟨_, signed_level_of_index_bound (fun _ m => (mem_restricted_projection_iff.1 m).1) ⟨u.1, u.2.trans l.2.2⟩ (mul_pos three_pos (mul_pos d0 d0)) (dvd_mul_right _ _),
    fun a m => by simpa only [s] using (mem_restricted_projection_iff.1 m).2⟩
omit hd hd' in
theorem bilinear_matrix_update (cn : smooth_continuity_condition_2) (hx : ∀ i, x i ∈ (E i).X) {j a t} (ht : t ∈ (E j).X) (u : real_matrix_condition D.L D.y₀ γ)
    (r : ∀ i, pairing_condition_of_abs_det_le (update (fun i => (1 : matrix_transformation_group (E i).n)) j a i) * π i = π i * pairing_condition_of_abs_det_le γ) :
    bilinear_indexed_matrix ι (update x j (arithmeticAction_1 a t)) = arithmeticAction_1 γ (bilinear_indexed_matrix ι (update x j t)) ∧
      (E j).automorphy_factor_pow_ne_zero_and_continuous (local_parameter (E j) a) t = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) (bilinear_indexed_matrix ι (update x j t)) := by
  have v := c.ad_commutes_with_local_operators (valuation_of_transcendence_basis (X := fun i => (E i).X) hx ht)
  rw [c.arithmetic_action_mem_and_mul u r v, c.automorphy_factor_projection r v, Finset.prod_eq_single j (fun i _ e => by
    rw [update_of_ne e, show local_parameter (E i) 1 = 1 from matrix_lift_one]; exact analytic_on_complex_ball.P.automorphy_factor_one cn (rational_matrix_bound_base (c.h i) v)) (by simp)]
  simp only [c.coordinate_components_invariant_1, update_self, and_true]
  refine congrArg _ (funext fun i => ?_)
  by_cases e : i = j
  · subst e; simp only [update_self]
  · simp only [update_of_ne e, analytic_on_complex_ball.P.one_matrix_action]
theorem height_estimate_of_quartic_duplication (cn : smooth_continuity_condition_2) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (d0 : 0 < d) {Γ B} (l : Sig_100 D Γ B) (j) : ∃ Γ', Sig_100 (E j) Γ' (B * (3 * (d * d)) ^ (E j).n ^ 2) ∧
    ∀ k, ∀ f ∈ automorphic_forms D Γ k, ∀ x, (∀ i, x i ∈ (E i).X) → (fun t => f (bilinear_indexed_matrix ι (update x j t))) ∈ automorphic_forms (E j) Γ' k := by
  obtain ⟨Γ', p, q⟩ := c.update_action_intertwines_projection hd hd' d0 l j
  refine ⟨Γ', p, fun k f F x hx => And.intro (analytic_on_complex_ball.P.mem_of_eq_on_domain ((c.e721402 (c.ad_commutes_with_local_operators hx) j).affine_pullback_mem exists_bounded_integer_kernel_generators F.1) fun t _ => congrArg f (c.generated_degree_bound_comp_shift j t))
    fun a m t ht => ?_⟩
  obtain ⟨γ, m, r⟩ := q a m
  obtain ⟨u, v⟩ := c.bilinear_matrix_update cn hx ht (la (l.1 m)) r
  beta_reduce
  rw [u, v]
  exact F.2 γ m _ (c.ad_commutes_with_local_operators (valuation_of_transcendence_basis (X := fun i => (E i).X) hx ht))
end DirectSumDecomposition
end PolynomialMethods.AdjointGeneratingTriple.LocalPolynomialHeights

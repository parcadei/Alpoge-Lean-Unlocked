import P.ExistsIntegralCommutatorExpansion_M06523

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.LocalMatrixAlgebraData
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.polynomial_differentiation_condition_1.U finite_scale_index.is_adjoint_weight_basis.Int_101 Submodule
open analytic_matrix_data.MatrixNorms (ind_102 base_point_mem_1 completion_limit_of_lie_relations has_deriv_at_linear_exp_action)
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses BoundedCentralizerWitness SubspaceDivisorData)
open N.A (ApproximateQuadraticForm LocalProjectiveCoordinates approximate_quadratic_form_smul_diag)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix quotient_mk_eq_of_eventually_eq)
open NormedSpace (exp)
open scoped N.monodromy_comparison_condition
section
variable {D₀ D H : IsHypersurfacePresentation} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {ω A B : transform_compatible D.n ℚ} {A₀ B₀ : transform_compatible D₀.n ℚ}
theorem minpoly_eq_of_monic_irreducible {R : Type} [CommRing R] {a b : ℕ} {A B : Matrix (Fin a) (Fin b) R} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
theorem exi_111 {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} : A.rank = b ↔ Function.Injective A.mulVec := by
  have := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at this
  exact ⟨fun h => (LinearMap.ker_eq_bot (f := A.mulVecLin)).1 (finrank_eq_zero.1 (by unfold rank at h; omega)), fun h => by
    rwa [(LinearMap.ker_eq_bot (f := A.mulVecLin)).2 h, finrank_bot] at this⟩
theorem analytic_growth_of_local_bounds {R : Type} [CommRing R] {a b c : ℕ} {φ : Matrix (Fin a) (Fin b) R} (h : Function.Injective φ.mulVec)
    {A B : Matrix (Fin b) (Fin c) R} (e : φ * A = φ * B) : A = B := minpoly_eq_of_monic_irreducible fun v => h (by rw [mulVec_mulVec, e, mulVec_mulVec])
theorem sum_eval_partial_derivatives {n : ℕ} {V : Submodule ℝ (complex_coordinate_condition n ℝ)} {A : transform_compatible n ℝ} {x : complex_coordinate_condition n ℝ} (h : ∀ t : ℝ, exp (t • A) *ᵥ x - x ∈ V) : A *ᵥ x ∈ V :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun l hl => (has_deriv_at_linear_exp_action A x l).unique
    ((hasDerivAt_const 0 (l x)).congr_of_eventuallyEq (.of_forall fun t => sub_eq_zero.1 ((map_sub l _ _).symm.trans
      ((mem_dualAnnihilator l).1 hl _ (h t)))))
theorem derivation_top_eq_top (s : valuative_differential_condition D) : D.aev_100 ⊤ = ⊤ := (s.2 (D.aev_100 ⊤) fun x y _ => subset_span ⟨x, trivial, y, trivial, rfl⟩).resolve_left fun e =>
  s.1 (eq_zero_of_ad_eq_zero D.mem (minpoly_eq_of_monic_irreducible fun z => (ad_mul_residue_eq_zero e _ mem_derivation_residue_set_top z mem_derivation_residue_set_top).trans (zero_mulVec z).symm))
theorem exists_intermediate_field_with_indep_generators (s : valuative_differential_condition D) {K : RootCorootAxioms D.n} (h : ∀ y ∈ D.X, ∀ y' ∈ D.X, y - y' ∈ derivation_residue_set K) (v : complex_coordinate_condition D.n ℚ) : v ∈ K := by
  have a : ∀ Z, ∀ v ∈ analytic_matrix_data.MatrixNorms.exists_generic_point_of_prime D, ad D.L ℝ Z *ᵥ v ∈ derivation_residue_set K := fun Z => (span_le (p := (derivation_residue_set K).comap (ad D.L ℝ Z).mulVecLin)).2
    fun y m => sum_eval_partial_derivatives fun t => h _ (by rw [← ad_smul_of_comm_ring]; exact exp_ad_mem _ m) y m
  have J := (s.2 (span ℚ {u | ∃ φ : ℝ →ₗ[ℚ] ℚ, ∃ v ∈ analytic_matrix_data.MatrixNorms.exists_generic_point_of_prime D, φ ∘ v = u}) fun x y m => (span_le (p := comap (ad D.L ℚ x).mulVecLin
      (span ℚ {u | ∃ φ : ℝ →ₗ[ℚ] ℚ, ∃ v ∈ analytic_matrix_data.MatrixNorms.exists_generic_point_of_prime D, φ ∘ v = u}))).2 (by
    rintro _ ⟨φ, v, m, rfl⟩
    exact subset_span ⟨φ, _, analytic_matrix_data.MatrixNorms.valuation_approximation_of_dedekind (cartier_operator_of_perfect_field x) m, by rw [ad_rat_cast_2, linear_map_comp_rat_mul_vec]; rfl⟩) m).resolve_left fun e => s.1 (funext fun i =>
      (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (e.le (subset_span ⟨φ, _, subset_span base_point_mem_1, rfl⟩)) i)
  refine span_le.2 ?_ ((derivation_top_eq_top s).ge (mem_top (x := v)))
  rintro _ ⟨x, -, u, -, rfl⟩
  refine (span_le (p := K.comap (ad D.L ℚ x).mulVecLin)).2 ?_ (J.ge (mem_top (x := u)))
  rintro _ ⟨φ, v, m, rfl⟩
  exact (linear_map_comp_rat_mul_vec φ _ v ▸ mem_real_span_of_rational_duals.1 (ad_rat_cast_2 (L := D.L) x ▸ a _ v m) φ :)
theorem ad_annihilates_of_nilpotent_projection (s : valuative_differential_condition D₀) (h : ∀ z, ∃ B : transform_compatible D.n ℚ, ι * ad D₀.L ℚ z = B * ι) {v} (d : v ≠ 0) (e : ι *ᵥ v = 0) : ι = 0 :=
  minpoly_eq_of_monic_irreducible fun u => ((s.2 (LinearMap.ker ι.mulVecLin) fun x y m => show ι *ᵥ _ = 0 by
    obtain ⟨B, q⟩ := h x
    rw [mulVec_mulVec, q, ← mulVec_mulVec, show ι *ᵥ y = 0 from m, mulVec_zero]).resolve_left (fun z => d (z.le e))).ge trivial |>.trans
      (zero_mulVec u).symm
theorem eq_zero_of_commuting_and_kernel (s : valuative_differential_condition D) (w : ω ∈ matrix_sequence_congruence D) (d : ω ≠ 0) : Function.Injective ω.mulVec :=
  (injective_iff_map_eq_zero ω.mulVecLin).2 fun _ e => by_contra fun z => d (ad_annihilates_of_nilpotent_projection s (fun z => ⟨_, w z⟩) z e)
def coordinate_sublattice_2 (D : IsHypersurfacePresentation) : Subalgebra ℚ (transform_compatible D.n ℚ) := Subalgebra.centralizer ℚ (Set.range (ad D.L ℚ))
theorem exists_uniform_bound_of_small_sq_integral : ω ∈ coordinate_sublattice_2 D ↔ ω ∈ matrix_sequence_congruence D := Set.forall_mem_range.trans (forall_congr' fun _ => eq_comm)
theorem coeff_mul_sub_extremes_mem (a : A ∈ matrix_sequence_congruence D) (b : B ∈ matrix_sequence_congruence D) : A * B ∈ matrix_sequence_congruence D := exists_uniform_bound_of_small_sq_integral.1 (mul_mem (exists_uniform_bound_of_small_sq_integral.2 a) (exists_uniform_bound_of_small_sq_integral.2 b))
theorem combine_coordinate_families (a : A ∈ matrix_sequence_congruence D) (b : B ∈ matrix_sequence_congruence D) : A - B ∈ matrix_sequence_congruence D := exists_uniform_bound_of_small_sq_integral.1 (sub_mem (exists_uniform_bound_of_small_sq_integral.2 a) (exists_uniform_bound_of_small_sq_integral.2 b))
theorem con_100 : 1 ∈ matrix_sequence_congruence D := exists_uniform_bound_of_small_sq_integral.1 (one_mem _)
theorem proj_comp_smul_add {V : RootCorootAxioms D.n} (h : ∀ w ∈ V, (∀ x ∈ V, w ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0) → w = 0) : ∃ π : transform_compatible D.n ℚ, (∀ z, π *ᵥ z ∈ V) ∧
    (∀ z ∈ V, π *ᵥ z = z) ∧ ∀ A A' : transform_compatible D.n ℚ, Aᵀ * scaled_mul_mem_filtration D.L ℚ = scaled_mul_mem_filtration D.L ℚ * A' → (∀ z ∈ V, A *ᵥ z ∈ V ∧ A' *ᵥ z ∈ V) → A * π = π * A := by
  choose b evr_100 blm_100 using fun i => exists_orthogonal_projection_1 V h (Pi.single i 1)
  have p : ∀ z, (of b)ᵀ *ᵥ z ∈ V ∧ ∀ x ∈ V, (z - (of b)ᵀ *ᵥ z) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0 := fun z => by
    rw [mulVec_transpose, vecMul_eq_sum]
    refine ⟨sum_mem fun i _ => smul_mem _ _ (evr_100 i), fun x m => ?_⟩
    nth_rw 1 [pi_eq_sum_univ' z]
    rw [← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [← smul_sub, smul_dotProduct]; exact smul_eq_zero_of_right _ (blm_100 i x m)
  refine ⟨_, fun z => (p z).1, fun z m => (sub_eq_zero.1 (h _ (sub_mem m (p z).1) (p z).2)).symm, fun A A' a c => minpoly_eq_of_monic_irreducible fun z =>
    sub_eq_zero.1 (h _ (by simp only [← mulVec_mulVec]; exact sub_mem (c _ (p z).1).1 (p _).1) fun x m => ?_)⟩
  have := (p z).2 _ (c x m).2
  rw [mulVec_mulVec, ← a, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_sub] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_sub_sub_cancel_left _ _ (A *ᵥ z), sub_dotProduct, this, (p _).2 x m, sub_self]
theorem exists_branched_fibers_and_pullback (s : valuative_differential_condition D) : ∃ (x : complex_coordinate_condition D.n ℚ) (π : transform_compatible D.n ℚ), x ≠ 0 ∧ (∀ ω ∈ matrix_sequence_congruence D, ω * π = π * ω) ∧ π *ᵥ x = x ∧
    ∀ z, ∃ ω ∈ matrix_sequence_congruence D, ω *ᵥ x = π *ᵥ z := by
  obtain ⟨x, d⟩ : ∃ x, x ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x ≠ 0 := by
    by_contra! c
    exact killing_det_ne_zero (R := ℚ) D.mem ((congrArg det (exists_endomorphism_of_transcendence_basis (B := 0) fun u v => by
      have := c (u + v)
      simp only [mulVec_add, add_dotProduct, dotProduct_add, c, scaled_pairing_comm v u, zero_mulVec, dotProduct_zero] at this ⊢
      linarith)).trans (have : Nonempty (Fin D.n) := ⟨⟨0, valuation_eq_uniformizer_pow_2 s⟩⟩; det_zero))
  obtain ⟨π, p1, p2, projection_eq_of_bracket_eq_zero⟩ := proj_comp_smul_add (V := (coordinate_sublattice_2 D).toSubmodule.map (toLin'.toLinearMap.flip x)) (by
    rintro _ ⟨ω, w, rfl⟩ h
    by_contra z
    obtain ⟨u, rfl⟩ := mulVec_injective_iff_isUnit.1 (eq_zero_of_commuting_and_kernel s (exists_uniform_bound_of_small_sq_integral.1 w) fun e => z (by rw [e, map_zero]))
    have := h _ ⟨u⁻¹.1, exists_uniform_bound_of_small_sq_integral.2 fun z => Commute.units_inv_left (exists_uniform_bound_of_small_sq_integral.1 w z), rfl⟩
    change (u.1 *ᵥ x) ⬝ᵥ _ *ᵥ _ *ᵥ x = 0 at this
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, (Int_101.conjugate_commutation_criterion (exists_uniform_bound_of_small_sq_integral.1 w)).scaled_mul_mem_filtration, mulVec_mulVec, mul_assoc, u.mul_inv, mul_one] at this
    exact d this)
  exact ⟨x, π, fun e => d (by simp [e]), fun ω w => projection_eq_of_bracket_eq_zero ω ω (Int_101.conjugate_commutation_criterion w).scaled_mul_mem_filtration (by
    rintro _ ⟨ω', w', rfl⟩; exact and_self_iff.2 ⟨_, (coordinate_sublattice_2 D).mul_mem (exists_uniform_bound_of_small_sq_integral.2 w) w', (mulVec_mulVec x ω ω').symm⟩), p2 x ⟨1, (coordinate_sublattice_2 D).one_mem, one_mulVec x⟩,
    fun z => (p1 z).imp fun _ a => ⟨exists_uniform_bound_of_small_sq_integral.1 a.1, a.2⟩⟩
theorem constant_of_local_ad_invariance {P : transform_compatible D.n ℝ → Prop} (o : P 1) (s : ∀ g x, P g → P (g * exp (ad D.L ℝ x))) : ∀ g ∈ BoundedCentralizerWitness D, P g := fun g m =>
  isPreconnected_connectedComponentIn.induction₂' (fun a b => P a → P b) (fun a p => by
    have i := nonsing_inv_mul a (finite_family_of_mem_centralizer p).1.1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (((continuous_const.matrix_mul continuous_id).tendsto' a 1 i).eventually
      (mab_100 (D := D) Filter.univ_mem))] with b q r
    obtain ⟨x, -, e⟩ := r (finite_family_of_mem_centralizer (bounded_centralizer_mul_mem (bounded_centralizer_inv p) q)).1
    obtain rfl : b = a * exp (ad D.L ℝ x) := by rw [e, id, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
    exact ⟨s a x, fun k => by simpa only [mul_assoc, ad_neg_2, exp_neg_mul_exp, mul_one] using s _ (-x) k⟩) (fun _ _ _ _ _ _ u v => v ∘ u) one_mem_bounded_centralizer m o
theorem mul_add_eq_iff_of_lt {a b : ℕ} : Function.Injective (exists_positive_trace_ratio : Matrix (Fin a) (Fin b) ℚ → _) := map_injective Rat.cast_injective
theorem centralizer_commutes_with_polynomial {g P : transform_compatible D.n ℝ} (m : g ∈ BoundedCentralizerWitness D) (p : ind_102 D P) : P * g = g * P :=
  constant_of_local_ad_invariance (P := (Commute P ·)) (.one_right _) (fun _ x k => k.mul_right (Commute.exp_right (p x).symm)) g m
theorem fixes_vectors_of_stabilizer (m : bifiltration_and_deriv_compatibility_of_over A ∈ BoundedCentralizerWitness D) : ∀ ω ∈ matrix_sequence_congruence D, ω * A = A * ω := fun _ w => mul_add_eq_iff_of_lt (by rw [matrix_transform_mul_1, matrix_transform_mul_1]; exact centralizer_commutes_with_polynomial m (polynomial_condition_of_trace w))
variable (ι A₀ A) in
def IntegralMatrixLift : Prop := A * ι = ι * A₀ ∧ ∀ ω ∈ matrix_sequence_congruence D, ω * A = A * ω
theorem IntegralMatrixLift.tendsto_of_flat_valuation_transfer : IntegralMatrixLift ι 1 1 := ⟨by simp, by simp⟩
theorem IntegralMatrixLift.mul (a : IntegralMatrixLift ι A A₀) (b : IntegralMatrixLift ι B B₀) : IntegralMatrixLift ι (A * B) (A₀ * B₀) :=
  ⟨by rw [Matrix.mul_assoc, b.1, ← Matrix.mul_assoc, a.1, Matrix.mul_assoc], fun ω w => Commute.mul_right (a.2 ω w) (b.2 ω w)⟩
theorem IntegralMatrixLift.add (a : IntegralMatrixLift ι A A₀) (b : IntegralMatrixLift ι B B₀) : IntegralMatrixLift ι (A + B) (A₀ + B₀) :=
  ⟨by rw [Matrix.add_mul, a.1, b.1, Matrix.mul_add], fun ω w => Commute.add_right (a.2 ω w) (b.2 ω w)⟩
theorem IntegralMatrixLift.fg_adjoin_and_is_transcendence_basis (a : IntegralMatrixLift ι A A₀) (b : IntegralMatrixLift ι B B₀) : IntegralMatrixLift ι (A - B) (A₀ - B₀) :=
  ⟨by rw [Matrix.sub_mul, a.1, b.1, Matrix.mul_sub], fun ω w => Commute.sub_right (a.2 ω w) (b.2 ω w)⟩
theorem IntegralMatrixLift.smul (a : IntegralMatrixLift ι A A₀) (c : ℚ) : IntegralMatrixLift ι (c • A) (c • A₀) :=
  ⟨by rw [Matrix.smul_mul, a.1, Matrix.mul_smul], fun ω w => Commute.smul_right (a.2 ω w) c⟩
theorem IntegralMatrixLift.aeval_preserves_congruence (a : IntegralMatrixLift ι A A₀) (w : ω ∈ matrix_sequence_congruence D) (x) : A *ᵥ ω *ᵥ ι *ᵥ x = ω *ᵥ ι *ᵥ A₀ *ᵥ x := by
  simp only [mulVec_mulVec, ← a.1, ← Matrix.mul_assoc, a.2 ω w]
variable (b : bounded_presentation_embedding D₀ D ι N X)
include b
theorem IntegralMatrixLift.ad (x) : IntegralMatrixLift ι (ad D.L ℚ (ι *ᵥ x)) (ad D₀.L ℚ x) := ⟨(b.2.2.1 x).symm, fun _ w => w _⟩
theorem IntegralMatrixLift.eq (a : IntegralMatrixLift ι A A₀) (c : IntegralMatrixLift ι B B₀) (e : A₀ = B₀) : A = B := lift_unique_of_jacobian b a.2 c.2 (by rw [a.1, c.1, e])
theorem IntegralMatrixLift.adjoint_commutator_estimate (s₀ : valuative_differential_condition D₀) (a : IntegralMatrixLift ι A A₀) : ∀ ω ∈ matrix_sequence_congruence D₀, ω * A₀ = A₀ * ω := fun _ w => let ⟨ω, w, e⟩ := commute_of_centralizer s₀ b w
  analytic_growth_of_local_bounds (exi_111.1 b.2.1) (by rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, ← a.1, ← Matrix.mul_assoc, a.2 ω w, Matrix.mul_assoc, ← e,
    ← Matrix.mul_assoc,          a.1, Matrix.mul_assoc])
theorem IntegralMatrixLift.matrix_lift_compatibility {C A' B' C' : transform_compatible D.n ℚ} {C₀ A₀' h_arg_14145 C₀' : transform_compatible D₀.n ℚ} (a : IntegralMatrixLift ι A A₀) (c : IntegralMatrixLift ι B B₀) (d : IntegralMatrixLift ι C C₀) (a' : IntegralMatrixLift ι A' A₀')
    (c' : IntegralMatrixLift ι B' h_arg_14145) (d' : IntegralMatrixLift ι C' C₀') (h : ∀ x, A₀ * finite_scale_index.ad D₀.L ℚ (B₀ *ᵥ x) * C₀ = A₀' * finite_scale_index.ad D₀.L ℚ (h_arg_14145 *ᵥ x) * C₀') (x) :
    A * finite_scale_index.ad D.L ℚ (B *ᵥ x) * C = A' * finite_scale_index.ad D.L ℚ (B' *ᵥ x) * C' := gen b (P := LinearMap.eqLocus
      (LinearMap.mulRight ℚ C ∘ₗ LinearMap.mulLeft ℚ A ∘ₗ matrix_to_derivation_polynomial D.L ℚ ∘ₗ B.mulVecLin)
      (LinearMap.mulRight ℚ C' ∘ₗ LinearMap.mulLeft ℚ A' ∘ₗ matrix_to_derivation_polynomial D.L ℚ ∘ₗ B'.mulVecLin)) (fun ω w x => by
    change A * finite_scale_index.ad D.L ℚ (B *ᵥ _) * C = A' * finite_scale_index.ad D.L ℚ (B' *ᵥ _) * C'
    rw [c.aeval_preserves_congruence w, c'.aeval_preserves_congruence w, (Int_101.conjugate_commutation_criterion w).ad, (Int_101.conjugate_commutation_criterion w).ad, ← mul_assoc, ← mul_assoc, ← a.2 ω w, ← a'.2 ω w, mul_assoc ω, mul_assoc ω, mul_assoc ω,
      mul_assoc ω, IntegralMatrixLift.eq b ((a.mul (.ad b _)).mul d) ((a'.mul (.ad b _)).mul d') (h x)]) x
theorem transfer_lie_bounds (s₀ : valuative_differential_condition D₀) (s : valuative_differential_condition D) (a : IntegralMatrixLift ι A A₀) (h : ∀ ω ∈ matrix_sequence_congruence D₀, (ω * A₀).trace = 0) (w : ω ∈ matrix_sequence_congruence D) : (ω * A).trace = 0 := by
  obtain ⟨r, e, t, p, e1, -, S, -⟩ := lifted_constraint_subspace s₀ s b
  have tr : ∀ {k} (A : transform_compatible k ℚ), (exists_positive_trace_ratio A).trace = A.trace := fun A => by simp [exists_positive_trace_ratio, trace]
  rw [← Rat.cast_eq_zero (α := ℝ), ← tr, matrix_transform_mul_1, ← mul_one (exists_positive_trace_ratio ω), ← e1, Finset.mul_sum, Finset.sum_mul, trace_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨c, q⟩ := (p i).2.2.2 _ (polynomial_condition_of_trace w)
  rw [q, smul_mul_assoc, trace_smul, ← (S i).zero_free_polydisc_iff_ring_bifiltration, Matrix.mul_assoc, intertwines_of_commutes (p i) (S i) (t₀ := exists_positive_trace_ratio A₀) (by rw [← matrix_transform_mul_1, a.1, matrix_transform_mul_1])
    (fun _ => commutes_of_sequence_commutes a.2) (fun _ => commutes_of_sequence_commutes (a.adjoint_commutator_estimate b s₀)), ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  exact smul_eq_zero_of_right _ ((span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ (exists_positive_trace_ratio A₀)))).2 (by
    rintro _ ⟨ω, w, rfl⟩
    exact (congrArg trace (matrix_transform_mul_1 ω A₀).symm).trans ((tr _).trans (Rat.cast_eq_zero.2 (h ω w)))) (mem_span_of_matrix_system (S i).pm.1))
theorem trace_vanishing_transfer (s₀ : valuative_differential_condition D₀) (s : valuative_differential_condition D) {C : transform_compatible D.n ℚ} {C₀ : transform_compatible D₀.n ℚ} (a : IntegralMatrixLift ι A A₀) (c : IntegralMatrixLift ι B B₀) (d : IntegralMatrixLift ι C C₀)
    (h : ∀ x y, (A₀ * ad D₀.L ℚ (B₀ *ᵥ x) * ad D₀.L ℚ (C₀ *ᵥ y)).trace = 0) (x y) :
    (A * ad D.L ℚ (B *ᵥ x) * ad D.L ℚ (C *ᵥ y)).trace = 0 := bilinear_span_mem (V := ⊥) (((LinearMap.mul ℚ _).compl₁₂
      (LinearMap.mulLeft ℚ A ∘ₗ matrix_to_derivation_polynomial D.L ℚ ∘ₗ B.mulVecLin) (matrix_to_derivation_polynomial D.L ℚ ∘ₗ C.mulVecLin)).compr₂ (traceLinearMap _ ℚ ℚ)) (by
    rintro _ ⟨ω, x, w, rfl⟩ _ ⟨ω', y, w', rfl⟩
    change (A * ad D.L ℚ (B *ᵥ _) * ad D.L ℚ (C *ᵥ _)).trace = 0
    have k := a.mul (IntegralMatrixLift.ad b (B₀ *ᵥ x))
    rw [c.aeval_preserves_congruence w, d.aeval_preserves_congruence w', (Int_101.conjugate_commutation_criterion w).ad, (Int_101.conjugate_commutation_criterion w').ad, ← mul_assoc A, ← a.2 ω w, mul_assoc ω, mul_assoc ω, ← mul_assoc _ ω', ← k.2 ω' w',
      mul_assoc ω', ← mul_assoc ω]
    exact transfer_lie_bounds b s₀ s (k.mul (.ad b _)) (fun ω w => by
      rw [← mul_assoc, ← mul_assoc, a.adjoint_commutator_estimate b s₀ ω w, mul_assoc A₀, ← (Int_101.conjugate_commutation_criterion w).ad, mulVec_mulVec, c.adjoint_commutator_estimate b s₀ ω w, ← mulVec_mulVec, h])
      (coeff_mul_sub_extremes_mem w w')) x (b.2.2.2.2.2 trivial) y (b.2.2.2.2.2 trivial)
end
variable {D H : IsHypersurfacePresentation} {l : transform_compatible D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : complex_coordinate_condition D.n ℝ} {q : ℚ}
  {y : complex_coordinate_condition H.n ℝ} {n W : ℕ}
theorem real_matrix_map_smul {a b : ℕ} (q : ℚ) (A : Matrix (Fin a) (Fin b) ℚ) : exists_positive_trace_ratio (q • A) = (q : ℝ) • exists_positive_trace_ratio A := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem matrix_transfer_add {a b : ℕ} (A B : Matrix (Fin a) (Fin b) ℚ) : exists_positive_trace_ratio (A + B) = exists_positive_trace_ratio A + exists_positive_trace_ratio B := Matrix.ext fun _ _ => Rat.cast_add _ _
theorem form_matrix_rat_cast (D : IsHypersurfacePresentation) : exists_positive_trace_ratio (scaled_mul_mem_filtration D.L ℚ) = scaled_mul_mem_filtration D.L ℝ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem cancel_scaled_killing_matrix {R : Type} [Field R] [CharZero R] {m : ℕ} {q : R} (d : q ≠ 0) {A B : Matrix (Fin H.n) (Fin m) R}
    (e : q • scaled_mul_mem_filtration H.L R * A = q • scaled_mul_mem_filtration H.L R * B) : A = B := analytic_growth_of_local_bounds (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (by rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ d) (killing_det_ne_zero H.mem)).isUnit))) e
theorem exists_spanning_families_of_power_bound {R : Type} [Field R] [CharZero R] {q : R} (d : q ≠ 0) {φ : Matrix (Fin D.n) (Fin H.n) R} {ψ : Matrix (Fin H.n) (Fin D.n) R}
    (p : q • scaled_mul_mem_filtration H.L R * ψ = φᵀ * scaled_mul_mem_filtration D.L R) {A A' : transform_compatible D.n R} {B B' : transform_compatible H.n R} (a : A'ᵀ * scaled_mul_mem_filtration D.L R = scaled_mul_mem_filtration D.L R * A)
    (b : B'ᵀ * scaled_mul_mem_filtration H.L R = scaled_mul_mem_filtration H.L R * B) (e : A' * φ = φ * B') : ψ * A = B * ψ := cancel_scaled_killing_matrix d (by
  rw [← Matrix.mul_assoc, p, Matrix.mul_assoc, ← a, ← Matrix.mul_assoc, ← transpose_mul, e, transpose_mul, Matrix.mul_assoc, ← p,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_smul_comm, b, smul_mul_assoc])
theorem exp_mul_vec_intertwine {a b : ℕ} {α : Matrix (Fin a) (Fin b) ℝ} {A : transform_compatible b ℝ} {A' : transform_compatible a ℝ} (h : α * A = A' * α) (y) :
    α *ᵥ exp A *ᵥ y = exp A' *ᵥ α *ᵥ y := sub_left_injective (b := α *ᵥ y) ((mulVec_sub _ _ _).symm.trans (fib_100.MatrixNorm_1.map_exp_sub_of_intertwines (V := ⊤)
  (fun _ _ => trivial) trivial (fun v _ => by rw [mulVec_mulVec, h, mulVec_mulVec]) (by rw [mulVec_mulVec, h, mulVec_mulVec])))
theorem eq_of_small_weighted_congruence {v : complex_coordinate_condition D.n ℝ} (h : exists_positive_trace_ratio l *ᵥ v = v) : v ∈ derivation_residue_set (LinearMap.eqLocus l.mulVecLin .id) :=
  mem_real_span_of_rational_duals.2 fun f => (linear_map_comp_rat_mul_vec f l v).symm.trans (congrArg _ h)
theorem mem_range_residue_iff {v : complex_coordinate_condition D.n ℝ} : v ∈ derivation_residue_set (LinearMap.range φ.mulVecLin) ↔ ∃ u, exists_positive_trace_ratio φ *ᵥ u = v := by
  rw [LinearMap.range_eq_map, map_mem_of_generators_mem]; exact ⟨fun ⟨u, _, e⟩ => ⟨u, e⟩, fun ⟨u, e⟩ => ⟨u, mem_derivation_residue_set_top, e⟩⟩
theorem trace_ratio_intertwines_ad (h : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (x) : exists_positive_trace_ratio φ * ad H.L ℝ x = ad D.L ℝ (exists_positive_trace_ratio φ *ᵥ x) * exists_positive_trace_ratio φ :=
  (mul_vec_mem_of_generators (W := LinearMap.eqLocus (mulLinearMap ℝ (exists_positive_trace_ratio φ) ∘ₗ matrix_to_derivation_polynomial H.L ℝ) ((mulLinearMap ℝ).flip (exists_positive_trace_ratio φ) ∘ₗ matrix_to_derivation_polynomial D.L ℝ ∘ₗ (exists_positive_trace_ratio φ).mulVecLin))).2
    (fun x _ => show exists_positive_trace_ratio φ * ad H.L ℝ _ = ad D.L ℝ (exists_positive_trace_ratio φ *ᵥ _) * exists_positive_trace_ratio φ by rw [lifted_matrix_mul_vec, ad_rat_cast_2, ad_rat_cast_2, ← matrix_transform_mul_1, ← matrix_transform_mul_1, h]) mem_derivation_residue_set_top
variable (D H l φ ψ c q) in
structure ScaledAdjointPair_1 : Prop where
  S : RationalLieEmbedding D l H φ c
  i : D.OrderedFamilyIso D l
  q0 : 0 < q
  k : φᵀ * scaled_mul_mem_filtration D.L ℚ * φ = q • scaled_mul_mem_filtration H.L ℚ
  p : q • scaled_mul_mem_filtration H.L ℚ * ψ = φᵀ * scaled_mul_mem_filtration D.L ℚ
namespace ScaledAdjointPair_1
variable (Y : ScaledAdjointPair_1 D H l φ ψ c q)
include Y
theorem coordinate_reduction_hom : ψ * φ = 1 := cancel_scaled_killing_matrix Y.q0.ne' (by rw [← Matrix.mul_assoc, Y.p, Y.k, mul_one])
theorem intertwine_and_conjugate_hom (u) : exists_positive_trace_ratio ψ *ᵥ exists_positive_trace_ratio φ *ᵥ u = u := by rw [mulVec_mulVec, ← matrix_transform_mul_1, Y.coordinate_reduction_hom, trace_ratio_one, one_mulVec]
theorem commute_of_fixed_subspace : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.2 Y.q0.ne'
theorem exists_finite_level_representatives : (q : ℝ) • scaled_mul_mem_filtration H.L ℝ * exists_positive_trace_ratio ψ = (exists_positive_trace_ratio φ)ᵀ * scaled_mul_mem_filtration D.L ℝ := by rw [← form_matrix_rat_cast, ← form_matrix_rat_cast, ← real_matrix_map_smul, ← matrix_transform_mul_1, Y.p, matrix_transform_mul_1]; rfl
theorem transfer_of_algebraic_independent_images (u v) : valuation_specialization_of_integral_generator D (exists_positive_trace_ratio φ *ᵥ u) v = q * valuation_specialization_of_integral_generator H u (exists_positive_trace_ratio ψ *ᵥ v) := by
  change (exists_positive_trace_ratio φ *ᵥ u) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v = q * (u ⬝ᵥ scaled_mul_mem_filtration H.L ℝ *ᵥ exists_positive_trace_ratio ψ *ᵥ v)
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← Y.exists_finite_level_representatives, ← mulVec_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul]
theorem homogeneous_eval_normalize (u v) : exists_positive_trace_ratio φ *ᵥ ⁅u, v⁆ = ⁅exists_positive_trace_ratio φ *ᵥ u, exists_positive_trace_ratio φ *ᵥ v⁆ :=
  (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (trace_ratio_intertwines_ad (fun x => (Y.S.hom.2.2 x).1) u)).trans (mulVec_mulVec _ _ _).symm)
theorem siegel_lattice_integrality (u) : ⁅c, exists_positive_trace_ratio φ *ᵥ u⁆ = 0 := (mul_vec_mem_of_generators (W := LinearMap.ker (N.A.ad c ∘ₗ (exists_positive_trace_ratio φ).mulVecLin))).2
  (fun x _ => (congrArg (⁅c, ·⁆) (lifted_matrix_mul_vec φ x)).trans (Y.S.hom.2.2 x).2) mem_derivation_residue_set_top
theorem pow_mul_mem_of_span_mul_le (m : y ∈ H.X) : exists_positive_trace_ratio φ *ᵥ y + c ∈ D.X ∧ exists_positive_trace_ratio l *ᵥ (exists_positive_trace_ratio φ *ᵥ y + c) = exists_positive_trace_ratio φ *ᵥ y + c := Y.S.prime_degree_bounds_map_cast_int_matrix.le ⟨y, m, rfl⟩
theorem lie_bracket_intertwining {x} (m : x ∈ D.X) (e : exists_positive_trace_ratio l *ᵥ x = x) : ∃ y ∈ H.X, exists_positive_trace_ratio φ *ᵥ y + c = x := Y.S.prime_degree_bounds_map_cast_int_matrix.ge ⟨m, e⟩
theorem all {A : transform_compatible D.n ℚ} {K : RootCorootAxioms D.n} (h : ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ∀ x' ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), exists_positive_trace_ratio A *ᵥ x - exists_positive_trace_ratio A *ᵥ x' ∈ derivation_residue_set K) (u) : A *ᵥ φ *ᵥ u ∈ K :=
  exists_intermediate_field_with_indep_generators Y.S.hom.1 (K := (K.comap A.mulVecLin).comap φ.mulVecLin) (fun y m y' m' => mem_residue_set_comap.2 (mem_residue_set_comap.2 (by
    rw [mulVec_sub, ← add_sub_add_right_eq_sub _ _ c, mulVec_sub]; exact h _ (Y.pow_mul_mem_of_span_mul_le m) _ (Y.pow_mul_mem_of_span_mul_le m')))) u
theorem coordinate_reduction_map : l * φ = φ := minpoly_eq_of_monic_irreducible fun u => by
  simpa using Y.all (A := 1) (fun x m x' m' => eq_of_small_weighted_congruence (by rw [trace_ratio_one, one_mulVec, one_mulVec, mulVec_sub]; exact congrArg₂ _ m.2 m'.2)) u
theorem weighted_growth_inequality (u) : exists_positive_trace_ratio l *ᵥ exists_positive_trace_ratio φ *ᵥ u = exists_positive_trace_ratio φ *ᵥ u := by rw [mulVec_mulVec, ← matrix_transform_mul_1, Y.coordinate_reduction_map]
theorem map_ring_bifiltration_exp_mul_exp : exists_positive_trace_ratio l *ᵥ c = c := by simpa only [mulVec_add, Y.weighted_growth_inequality, add_right_inj] using (Y.pow_mul_mem_of_span_mul_le base_point_mem_1).2
theorem exi_103 {x x'} (m : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (m' : x' ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : x - x' ∈ derivation_residue_set (LinearMap.range φ.mulVecLin) := by
  obtain ⟨y, -, rfl⟩ := Y.lie_bracket_intertwining m.1 m.2
  obtain ⟨y', -, rfl⟩ := Y.lie_bracket_intertwining m'.1 m'.2
  exact mem_range_residue_iff.2 ⟨y - y', by rw [mulVec_sub, add_sub_add_right_eq_sub]⟩
theorem exists_product_coeff_of_bounded_degree {a x} (e : exists_positive_trace_ratio l *ᵥ a = a) (m : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : ⁅a, x⁆ ∈ derivation_residue_set (LinearMap.range φ.mulVecLin) := sum_eval_partial_derivatives fun t => Y.exi_103 ⟨by
  rw [← ad_smul_of_comm_ring]; exact exp_ad_mem _ m.1, (exp_mul_vec_intertwine (by rw [mul_smul_comm, smul_mul_assoc, (finite_family_of_ordered_iso_1 Y.i).1.2]; exact (congrArg
    (fun v => t • (ad D.L ℝ v * bifiltration_and_deriv_compatibility_of_over l)) e)) x).trans (congrArg _ m.2)⟩ m
theorem eq_zero_of_pairing_vanishes {v} (m : v ∈ derivation_residue_set (LinearMap.range φ.mulVecLin)) (h : ∀ u, valuation_specialization_of_integral_generator D (exists_positive_trace_ratio φ *ᵥ u) v = 0) : v = 0 := by
  obtain ⟨b, rfl⟩ := mem_range_residue_iff.1 m
  rw [(matrix_reduction_of_auxiliary_bounds base_point_mem_1).faithful_killing_representation (x := b) fun u => by simpa [Y.transfer_of_algebraic_independent_images, Y.intertwine_and_conjugate_hom, Y.q0.ne'] using h u, mulVec_zero]
theorem lie_bracket_matrix_intertwine {a} (e : exists_positive_trace_ratio l *ᵥ a = a) (u) : ⁅a, exists_positive_trace_ratio φ *ᵥ u⁆ = exists_positive_trace_ratio φ *ᵥ ⁅exists_positive_trace_ratio ψ *ᵥ a, u⁆ := sub_eq_zero.1 (Y.eq_zero_of_pairing_vanishes (sub_mem (ad_mem_of_rational_generators (by
    rintro a e _ ⟨u, rfl⟩
    have e : exists_positive_trace_ratio l *ᵥ cartier_operator_of_perfect_field a = cartier_operator_of_perfect_field a := (lifted_matrix_mul_vec l a).trans (congrArg cartier_operator_of_perfect_field e)
    exact rational_cast_mem_real_span (Y.all (fun x m x' m' => ad_rat_cast_2 (L := D.L) a ▸ sub_mem (Y.exists_product_coeff_of_bounded_degree e m) (Y.exists_product_coeff_of_bounded_degree e m')) u)) a (eq_of_small_weighted_congruence e) _ (mem_range_residue_iff.2 ⟨u, rfl⟩))
    (mem_range_residue_iff.2 ⟨_, rfl⟩)) fun v => by
  rw [Y.homogeneous_eval_normalize, ← sub_lie, ← lie_skew, map_neg, ← (matrix_reduction_of_auxiliary_bounds base_point_mem_1).exi_104, ← Y.homogeneous_eval_normalize, Y.transfer_of_algebraic_independent_images, mulVec_sub, Y.intertwine_and_conjugate_hom, sub_self, map_zero, mul_zero])
theorem bracket_eq_zero_of_fixed {a} (e : exists_positive_trace_ratio l *ᵥ a = a) : ⁅c, a⁆ = 0 := Y.eq_zero_of_pairing_vanishes (by
    have := sub_mem (mem_range_residue_iff.2 ⟨_, (Y.lie_bracket_matrix_intertwine e H.y₀).symm⟩) (Y.exists_product_coeff_of_bounded_degree e (Y.pow_mul_mem_of_span_mul_le base_point_mem_1))
    rwa [lie_add, sub_add_cancel_left, lie_skew] at this) fun u => by
  rw [← neg_eq_zero, ← (matrix_reduction_of_auxiliary_bounds base_point_mem_1).exi_104, Y.siegel_lattice_integrality, map_zero, LinearMap.zero_apply]
theorem bracket_map_of_fixed_vector {a} (e : exists_positive_trace_ratio l *ᵥ a = a) (v) : exists_positive_trace_ratio ψ *ᵥ ⁅a, v⁆ = ⁅exists_positive_trace_ratio ψ *ᵥ a, exists_positive_trace_ratio ψ *ᵥ v⁆ := sub_eq_zero.1 ((matrix_reduction_of_auxiliary_bounds base_point_mem_1).faithful_killing_representation fun u =>
  mul_left_cancel₀ Y.commute_of_fixed_subspace (by
    rw [map_sub, mul_sub, ← Y.transfer_of_algebraic_independent_images, ← neg_neg (valuation_specialization_of_integral_generator D _ _), ← (matrix_reduction_of_auxiliary_bounds base_point_mem_1).exi_104, Y.lie_bracket_matrix_intertwine e, Y.transfer_of_algebraic_independent_images, (matrix_reduction_of_auxiliary_bounds base_point_mem_1).exi_104]; ring))
theorem trace_matrix_mul_vec_eq_zero : exists_positive_trace_ratio ψ *ᵥ c = 0 := (matrix_reduction_of_auxiliary_bounds base_point_mem_1).ad_annihilates_of_nilpotent_projection fun u => by rw [← Y.intertwine_and_conjugate_hom u, ← Y.bracket_map_of_fixed_vector Y.map_ring_bifiltration_exp_mul_exp, Y.siegel_lattice_integrality, mulVec_zero]
theorem eventually_bounded_family_relation_of_mem_adjoin (v u) : 𝐐[D, exists_positive_trace_ratio φ *ᵥ y + c] v (exists_positive_trace_ratio φ *ᵥ u) = q * 𝐐[H, y] (exists_positive_trace_ratio ψ *ᵥ v) u := by
  rw [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, (auxiliary_minor_bound D).exists_rational_intertwiner_of_weight_vanishing, add_lie, add_lie, Y.siegel_lattice_integrality, add_zero, ← Y.homogeneous_eval_normalize, Y.siegel_lattice_integrality, add_zero, ← Y.homogeneous_eval_normalize, ← mulVec_smul, ← mulVec_add,
    ← (auxiliary_minor_bound H).exists_rational_intertwiner_of_weight_vanishing, (matrix_reduction_of_auxiliary_bounds base_point_mem_1).symm, Y.transfer_of_algebraic_independent_images, (matrix_reduction_of_auxiliary_bounds base_point_mem_1).symm, mul_neg]
theorem up (d : rational_matrix_bound_2 1 φ) (w : q ≤ W) {T : ℝ} {u} (m : u ∈ EvenHeightInequalities H y T) (m' : y ∈ H.X) : exists_positive_trace_ratio φ *ᵥ u ∈ EvenHeightInequalities D (exists_positive_trace_ratio φ *ᵥ y + c) (W * T) := by
  obtain ⟨⟨a, rfl⟩, b⟩ := m
  obtain ⟨k, com_109, shifted_commutator_sandwich_eq_zero, e⟩ := rational_cast_mul_vec_eq d
  obtain rfl : k = 1 := by omega
  exact ⟨(e a).imp fun z e => (congrArg cartier_operator_of_perfect_field (by simpa using e)).trans (lifted_matrix_mul_vec φ _).symm, by
    rw [Y.eventually_bounded_family_relation_of_mem_adjoin, Y.intertwine_and_conjugate_hom]; exact mul_le_mul (by exact_mod_cast w) b ((matrix_reduction_of_auxiliary_bounds m').dot_mul_vec_nonneg_of_mem _) W.cast_nonneg⟩
theorem exi_145 (d : rational_matrix_bound_2 W ψ) (w : 1 ≤ W * q) (m' : y ∈ H.X) : ∃ k : ℝ, k ≠ 0 ∧ ∀ T, ∀ v ∈ EvenHeightInequalities D (exists_positive_trace_ratio φ *ᵥ y + c) T,
    k • exists_positive_trace_ratio ψ *ᵥ v ∈ EvenHeightInequalities H y (W ^ 3 * T) := by
  obtain ⟨k, com_109, shifted_commutator_sandwich_eq_zero, e⟩ := rational_cast_mul_vec_eq d
  refine ⟨k, Nat.cast_ne_zero.2 com_109.ne', ?_⟩
  rintro T _ ⟨⟨a, rfl⟩, b⟩
  have p := (quadratic_form_le_of_orthogonal_sub (Y.pow_mul_mem_of_span_mul_le m').1 (v := exists_positive_trace_ratio φ *ᵥ exists_positive_trace_ratio ψ *ᵥ int_coordinate_cast _ a) (by rw [Y.eventually_bounded_family_relation_of_mem_adjoin, mulVec_sub, Y.intertwine_and_conjugate_hom, sub_self]; simp)).trans b
  have z := (matrix_reduction_of_auxiliary_bounds m').dot_mul_vec_nonneg_of_mem (exists_positive_trace_ratio ψ *ᵥ int_coordinate_cast _ a)
  rw [Y.eventually_bounded_family_relation_of_mem_adjoin, Y.intertwine_and_conjugate_hom] at p
  refine ⟨(e a).imp fun z e => (congrArg cartier_operator_of_perfect_field e).trans ((real_coordinate_scaling _ _).trans (congrArg₂ _ (Rat.cast_natCast k) (lifted_matrix_mul_vec ψ _).symm)),
    (approximate_quadratic_form_smul_diag _ _).trans_le ?_⟩
  rw [pow_succ _ 2, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ k.cast_nonneg (Nat.cast_le.2 shifted_commutator_sandwich_eq_zero) 2) ((le_mul_of_one_le_left z (by exact_mod_cast w)).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left p W.cast_nonneg))) z (by positivity)
end ScaledAdjointPair_1

end finite_scale_index.is_adjoint_weight_basis.LocalMatrixAlgebraData

import P.CoefficientBoundOfAlgebraicIndependenc_M48058
import P.ExistsUniformValuationBoundOfIsAlgebra_M86423

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralValuations.MatrixDifferentiation_3
open Matrix Set Complex Filter Topology finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.finite_family_element
variable {D : IsHypersurfacePresentation} {y y' : complex_coordinate_condition D.n ℝ} {G G' : transform_compatible D.n ℂ} {u w : complex_coordinate_condition D.n ℂ} {a b : ℂ}

theorem annihilator_eigenvalue (h : DifferentialHeightData y a u) : D.exi_101 y *ᵥ u = (-(2⁻¹ * (I * a + a * a))) • u := by
  simp only [IsHypersurfacePresentation.exi_101, neg_mulVec, smul_mulVec, add_mulVec, sq, ← mulVec_mulVec, show D.complex_structure_intertwine y *ᵥ u = a • u from h, mulVec_smul]
  module
theorem projection_fixes_neg_imaginary_eigenvector (h : DifferentialHeightData y (-I) u) : D.pm y *ᵥ u = u := by
  simp only [IsHypersurfacePresentation.pm, smul_mulVec, sub_mulVec, sq, ← mulVec_mulVec, show D.complex_structure_intertwine y *ᵥ u = -I • u from h, mulVec_smul, smul_smul, ← sub_smul]
  rw [show (2 : ℂ)⁻¹ * (I * -I - -I * -I) = 1 by linear_combination -I_mul_I, one_smul]
theorem intertwine_domain_operator (g : L.SurjectiveParabolicLieEndomorphism D.L G) (e : G *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff y') : G * D.pm y = D.pm y' * G ∧ G * D.exi_101 y = D.exi_101 y' * G := by
  have a : G * D.complex_structure_intertwine y = D.complex_structure_intertwine y' * G := by rw [IsHypersurfacePresentation.complex_structure_intertwine, g, e, IsHypersurfacePresentation.complex_structure_intertwine]
  have b : G * D.complex_structure_intertwine y ^ 2 = D.complex_structure_intertwine y' ^ 2 * G := by rw [sq, sq, ← mul_assoc, a, mul_assoc, a, mul_assoc]
  simp only [IsHypersurfacePresentation.pm, IsHypersurfacePresentation.exi_101, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, add_mul, a, b, and_self]
theorem parabolic_automorphism_fixed_vector (g : L.SurjectiveParabolicLieEndomorphism D.L G) (i : G * G' = 1) (e₀ : G *ᵥ block_mem_lie_algebra_iff D.y₀ = block_mem_lie_algebra_iff D.y₀) (e : G *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff y') :
    D.co D.y₀ y' = G *ᵥ D.co D.y₀ y := by
  have n := isUnit_det_of_right_inverse i
  have a := (intertwine_domain_operator g e).1
  have b := (intertwine_domain_operator g e₀).1
  have c : D.pm y' * D.pm D.y₀ + (1 - D.pm y') * (1 - D.pm D.y₀) = G * (D.pm y * D.pm D.y₀ + (1 - D.pm y) * (1 - D.pm D.y₀)) * G⁻¹ := by
    rw [← mul_nonsing_inv_cancel_right G (_ + _) n]
    congr 1
    linear_combination (norm := noncomm_ring) a + b - 2 * (a * D.pm D.y₀) - 2 * (D.pm y' * b)
  rw [IsHypersurfacePresentation.co, IsHypersurfacePresentation.co, c, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ n, mulVec_smul, ← congrArg (D.pm y' *ᵥ ·) e₀]
  simp only [mulVec_mulVec, ← a, mul_assoc, nonsing_inv_mul_cancel_left _ _ n]
theorem determinant_chart_identity (ch : N.analytic_matrix_condition_17) (g : L.SurjectiveParabolicLieEndomorphism D.L G) (e₀ : G *ᵥ block_mem_lie_algebra_iff D.y₀ = block_mem_lie_algebra_iff D.y₀) (h : y ∈ D.X) :
    D.automorphy_factor_pow_ne_zero_and_continuous G y = (G * D.exi_101 D.y₀ + (1 - D.exi_101 D.y₀)).det := by
  have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have x : DifferentialHeightData D.y₀ (-I) (D.co D.y₀ y) := (((ch D).1 _ frame_residual).2 y h).1 ▸ projection_mem_negative_imaginary_eigenspace frame_residual _
  rw [IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, ← (intertwine_domain_operator g e₀).2, mul_assoc, mul_assoc]
  refine congrArg (fun M => (G * M + (1 - D.exi_101 D.y₀)).det) (ext_iff_mulVec.2 fun v => ?_)
  have p := differential_height_matrix_apply frame_residual v
  simp only [IsHypersurfacePresentation.e2, sq, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul, annihilator_eigenvalue p, annihilator_eigenvalue (x.exists_integral_commutator_expansion p),
    annihilator_eigenvalue (x.exists_integral_commutator_expansion (x.exists_integral_commutator_expansion p))]
  simp [← two_mul]
theorem det_eq_prod_eigenvalues_1 {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ (complex_coordinate_condition D.n ℂ)) {d : ι → ℂ} (h : ∀ i, G *ᵥ e i = d i • e i) :
    G.det = ∏ i, d i := by
  classical
  rw [← LinearMap.det_toLin', ← LinearMap.det_toMatrix e, ← det_diagonal]
  exact congrArg det (Matrix.ext fun i j => by
    by_cases q : i = j <;> simp [LinearMap.toMatrix_apply, h, q])
theorem paired_eigenvalues_mul_eq_one {𝔱} (ρ : ArithmeticProjectorData D 𝔱) (g : L.SurjectiveParabolicLieEndomorphism D.L G) (i : G * G' = 1) {l : _ → ℂ} (h : ∀ k, G *ᵥ ρ.e k = l k • ρ.e k) (σ) :
    l (σ, 2) * l (σ, 0) = 1 := by_contra fun z => by
  have k : ∀ j, ρ.e j ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ ρ.e (σ, 0) = 0 := fun j => by_contra fun d => by
    have t := ad_skew_adjoint (L := D.L) (ρ.e (σ, 1)) (ρ.e j) (ρ.e (σ, 0))
    rw [ρ.wt, ρ.wt, smul_dotProduct, mulVec_smul, dotProduct_smul, ← neg_smul, smul_eq_mul, smul_eq_mul, mul_left_inj' d] at t
    obtain ⟨τ, c⟩ := j
    obtain rfl : σ = τ := by_contra fun q => by simp [q] at t
    obtain rfl : c = 2 := Fin.ext (Nat.cast_injective (R := ℂ) (by simp at t ⊢; linear_combination -t))
    have := congrArg (fun M => ρ.e (σ, 2) ⬝ᵥ M *ᵥ ρ.e (σ, 0)) (g.scaled_mul_mem_filtration i)
    simp only [← mulVec_mulVec] at this
    rw [dotProduct_mulVec _ Gᵀ, vecMul_transpose, h, h, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
      mul_eq_right₀ d] at this
    exact z this
  refine ρ.e.ne_zero (σ, 0) (eq_zero_of_mulVec_eq_zero (killing_det_ne_zero (R := ℂ) D.mem) (dotProduct_eq_zero_iff.1 fun v => ?_))
  rw [dotProduct_comm, ← ρ.e.sum_repr v]
  simp only [sum_dotProduct, smul_dotProduct, k, smul_zero, Finset.sum_const_zero]
theorem basis_vector_weight_relation {𝔱} (ρ : ArithmeticProjectorData D 𝔱) (i) : DifferentialHeightData D.y₀ (-I * ∑ j, InvariantTensorStabilizer.wt (ρ.J j) i) (ρ.e i) := by
  have := congrArg (fun x => -I • finite_family_element.matrix_to_derivation_polynomial D.L ℂ x *ᵥ ρ.e i) ρ.finite_criterion_of_specialization
  simp only [map_sum, map_smul, sum_mulVec, smul_mulVec, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at this
  refine this.trans ?_
  rw [mul_smul, Finset.sum_smul]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => ρ.wt _ _)
theorem sum_weights_eq_one_sub {𝔱} (ρ : ArithmeticProjectorData D 𝔱) (j c) : ∑ k, InvariantTensorStabilizer.wt (ρ.J k) (ρ.J j, c) = 1 - (c.1 : ℂ) := by simp [InvariantTensorStabilizer.wt]
theorem det_mul_coordinate_product_eq_one {𝔱} (ρ : ArithmeticProjectorData D 𝔱) (g : L.SurjectiveParabolicLieEndomorphism D.L G) (i : G * G' = 1) {l : _ → ℂ} (h : ∀ k, G *ᵥ ρ.e k = l k • ρ.e k) :
    (G * D.exi_101 D.y₀ + (1 - D.exi_101 D.y₀)).det * ∏ j, l (ρ.J j, 0) = 1 := by
  have a := det_eq_prod_eigenvalues_1 (G := G * D.exi_101 D.y₀ + (1 - D.exi_101 D.y₀)) ρ.e (d := fun k => 1 + (l k - 1) * (2⁻¹ * ((∑ j, InvariantTensorStabilizer.wt (ρ.J j) k) *
    ((∑ j, InvariantTensorStabilizer.wt (ρ.J j) k) - 1)))) fun k => by
      rw [add_mulVec, sub_mulVec, ← mulVec_mulVec, annihilator_eigenvalue (basis_vector_weight_relation ρ k), mulVec_smul, h, one_mulVec]
      generalize ∑ j, InvariantTensorStabilizer.wt (ρ.J j) k = c
      rw [show I * (-I * c) + -I * c * (-I * c) = -(c * (c - 1)) by linear_combination (c * c - c) * I_mul_I]
      module
  rw [a, ← Fintype.prod_of_injective (fun j => (ρ.J j, (2 : Fin 3))) (fun i j q => ρ.J.injective (congrArg Prod.fst q))
    (fun j => l (ρ.J j, 2)) _ ?_ fun j => ?_, ← Finset.prod_mul_distrib]
  · simp only [paired_eigenvalues_mul_eq_one ρ g i h, Finset.prod_const_one]
  · rintro ⟨σ, c⟩ q
    by_cases z : σ ∈ range ρ.J
    · obtain ⟨j, rfl⟩ := z
      rw [sum_weights_eq_one_sub]
      fin_cases c
      · simp
      · simp
      · exact (q ⟨j, rfl⟩).elim
    · rw [Finset.sum_eq_zero fun j _ => InvariantTensorStabilizer.differential_height_of_local fun r => z ⟨j, r⟩]; simp
  · rw [sum_weights_eq_one_sub, show (((2 : Fin 3).1 : ℕ) : ℂ) = 2 by simp]
    ring

section
variable {ψ : complex_coordinate_condition D.n ℂ → complex_coordinate_condition D.n ℝ} {O : Set (complex_coordinate_condition D.n ℂ)} (def_101 : IsOpen O)
  (ist_100 : D.co D.y₀ '' D.X = O ∩ LinearMap.range (D.pm D.y₀).mulVecLin) (p : ∀ y ∈ D.X, ψ (D.co D.y₀ y) = y)
theorem eq_zero_of_recursive_divisibility : D.co D.y₀ D.y₀ = 0 := by rw [IsHypersurfacePresentation.co, (differential_height_at_zero D.y₀).pm (by simp), mulVec_zero, smul_zero]
include def_101 ist_100 p
theorem mab_100 (h : D.pm D.y₀ *ᵥ u = u) : ∀ᶠ s : ℂ in 𝓝 0, ψ (s • u) ∈ D.X ∧ D.co D.y₀ (ψ (s • u)) = s • u := by
  refine ((continuous_id.smul (continuous_const (y := u))).continuousAt.eventually_mem (s := O) (def_101.mem_nhds ?_)).mono fun s m => ?_
  · exact (ist_100.le ⟨_, mem_connectedComponentIn D.mem, eq_zero_of_recursive_divisibility.trans (zero_smul ℂ u).symm⟩).1
  · obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2 : _ = s • u⟩ := ist_100.ge ⟨m, s • u, (mulVec_smul _ _ _).trans (congrArg _ h)⟩
    rw [← y2, p y mixed_anticommutator_eq_scaled_delta]
    exact ⟨mixed_anticommutator_eq_scaled_delta, rfl⟩
theorem exists_monic_division_degree_bound (ho : RationalBoxApproximation.analytic_differential_condition_7) {F} (f : D.DifferentiablePointGerm F) : ∃ Λ : complex_coordinate_condition D.n ℂ →L[ℂ] ℂ, ∀ u, D.pm D.y₀ *ᵥ u = u →
    HasDerivAt (fun s : ℂ => F (ψ (s • u))) (Λ u) 0 := by
  obtain ⟨φ, a, b⟩ := ((ho D).2.1 F f).2.1
  refine ⟨fderiv ℂ φ 0, fun u h => HasDerivAt.congr_of_eventuallyEq ?_ ((mab_100 def_101 ist_100 p h).mono fun s m => (b _ m.1).trans
    (congrArg φ m.2))⟩
  simpa only [Function.comp_def, one_smul, id] using (a 0 ⟨_, mem_connectedComponentIn D.mem, eq_zero_of_recursive_divisibility⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id (0 : ℂ)).smul_const u) (zero_smul ℂ u).symm
theorem differentiable_transition {M : ℕ} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯} (B : D.Base M θ 𝒯) (h : D.pm D.y₀ *ᵥ u = u)
    (d : ∀ (ε : ℂ) i, HasDerivAt (fun s : ℂ => θ (ψ (s • ε • u)) i) (ε * a * θ D.y₀ i) 0) : u = 0 := by_contra fun z => by
  obtain ⟨ε, e0, e⟩ := Metric.eventually_nhds_iff_ball.1 (mab_100 def_101 ist_100 p h)
  have z' := smul_ne_zero (ofReal_ne_zero.2 e0.ne') z
  replace e : ∀ t ∈ Metric.ball (0 : ℂ) 1, ψ (t • (ε : ℂ) • u) ∈ D.X ∧ D.co D.y₀ (ψ (t • (ε : ℂ) • u)) = t • (ε : ℂ) • u := fun t m => by
    rw [smul_smul]
    refine e _ ?_
    rw [mem_ball_zero_iff] at m ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg e0.le]
    exact mul_lt_of_lt_one_left e0 m
  replace d := d ε
  generalize (ε : ℂ) • u = u at e d z'
  have exi_122 := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have blm_100 : (2 : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_inv, Complex.norm_ofNat]; norm_num
  refine z' (funext fun i => Eq.trans ?_ (B.scalar_eq_zero_of_tangent_relation (fun t => ψ (t • u)) ⟨fun i => (differentiableOn_id.mul_const (u i)).congr fun t m =>
    congrFun (e t m).2 i, fun t m => (e t m).1, _, blm_100, fun q => z' ?_⟩ (ε * a) (fun i => ?_) i))
  · exact ((hasDerivAt_mul_const (u i)).congr_of_eventuallyEq (mem_of_superset (Metric.isOpen_ball.mem_nhds exi_122) fun t m =>
      congrFun (e t m).2 i)).deriv.symm
  · simpa using (e _ blm_100).2.symm.trans ((congrArg (D.co D.y₀) q).trans (e _ exi_122).2)
  · rw [(d i).deriv, zero_smul, ← eq_zero_of_recursive_divisibility, p _ (mem_connectedComponentIn D.mem)]
end
theorem integral_of_derivation_valuation_bounds {T : CompatibleLevelOperators} (o : ProjectiveRealization T D) (t : ℂˣ) (f : T.R) : D.DifferentiablePointGerm fun y => T.ev (t • o.sec y) f := by
  obtain ⟨N, g, a, rfl⟩ := T.transfer_invariant_valuation_predicate f
  choose φ b c using fun j => differentiable_sub_of_equal_dbar o (a j)
  exact ⟨fun v => ∑ j ∈ Finset.range N, t.1 ^ j * φ j v, DifferentiableOn.fun_sum fun j _ => (b j).const_mul _, fun y m =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => (a j t _).trans (congrArg _ (c j y m)))⟩
theorem tor {T : CompatibleLevelOperators} (o : ProjectiveRealization T D) {𝔱} (ρ : ArithmeticProjectorData D 𝔱) {δ} (h : ∀ a ∈ 𝔱, o.mat δ *ᵥ a = a) : L.SurjectiveParabolicLieEndomorphism D.L (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (o.mat δ)) ∧
    integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (o.mat δ) *ᵥ block_mem_lie_algebra_iff D.y₀ = block_mem_lie_algebra_iff D.y₀ ∧ ∃ l : _ → ℂ, ∀ i, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (o.mat δ) *ᵥ ρ.e i = l i • ρ.e i := by
  have g : L.SurjectiveParabolicLieEndomorphism D.L (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (o.mat δ)) := Top.U.rectangular_matrix_condition.derivation_valuation_bound_mono ℂ ((o.inj.2 _).1 ⟨δ, rfl⟩).choose_spec.2.1.1
  have f : ∀ σ, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (o.mat δ) *ᵥ ρ.e (σ, 1) = ρ.e (σ, 1) := fun σ => Submodule.span_le
    (p := LinearMap.eqLocus (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (o.mat δ)).mulVecLin .id).2 (image_subset_iff.2 fun a m =>
      (Top.U.rat_matrix_mul_vec_scalar_extension (R := ℂ) _ a).trans (congrArg _ (h a m))) (ρ.tor σ)
  refine ⟨g, smul_right_injective _ I_ne_zero ?_, Classical.skolem.1 (InvariantTensorStabilizer.exists_eigenvalue_of_fixes_basis ρ.wt g f)⟩
  simp only [← mulVec_smul, ρ.finite_criterion_of_specialization, mulVec_sum, f]

theorem eval_matrix_exponential_polynomial (ch : N.analytic_matrix_condition_17) (matrix_reduction_of_auxiliary_bounds : RationalBoxApproximation.differential_continuity_condition_36) (ho : RationalBoxApproximation.analytic_differential_condition_7) : number_field_absolute_value_condition_6 := fun D 𝔱 ρ C M T o m ⟨b, _⟩ M0 lie_word_functional_list is x base_bound_of_witness => by
  obtain ⟨-, -, -, ⟨O, def_101, ist_100⟩, ψ, -, p⟩ := matrix_reduction_of_auxiliary_bounds D
  have frame_residual := b.1.1
  have B := (C.base M M0 lie_word_functional_list).1
  obtain ⟨t, rfl⟩ : ∃ t : ℂˣ, x = t • o.sec D.y₀ := base_bound_of_witness ▸ analytic_regularity_of_matrix_identities o x
  choose Λ hΛ using fun f => exists_monic_division_degree_bound def_101 ist_100 p ho (integral_of_derivation_valuation_bounds o t f)
  have psi_cast_add : ∀ u : complex_coordinate_condition D.n ℂ, ψ ((0 : ℂ) • u) = D.y₀ := fun u => by rw [zero_smul, ← eq_zero_of_recursive_divisibility, p _ frame_residual]
  have valuation_bound_polynomial_eval : ∀ j, D.pm D.y₀ *ᵥ ρ.e (ρ.J j, 0) = ρ.e (ρ.J j, 0) := fun j => projection_fixes_neg_imaginary_eigenvector (by simpa [sum_weights_eq_one_sub] using basis_vector_weight_relation ρ (ρ.J j, 0))
  refine ⟨fun i => ⟨⟨fun f => Λ f (ρ.e (ρ.J (i.cast o.can.2), 0)), fun f f' => (hΛ _ _ (valuation_bound_polynomial_eval _)).unique (by
    simpa only [map_add] using (hΛ f _ (valuation_bound_polynomial_eval _)).fun_add (hΛ f' _ (valuation_bound_polynomial_eval _)))⟩, fun c f => (hΛ _ _ (valuation_bound_polynomial_eval _)).unique (by
      simp only [map_smul]; exact (hΛ f _ (valuation_bound_polynomial_eval _)).const_mul c.1)⟩, ⟨fun i f f' => (hΛ _ _ (valuation_bound_polynomial_eval _)).unique ?_, fun c₀ c h => ?_⟩,
    fun δ h => ?_⟩
  · have := (hΛ f' _ (valuation_bound_polynomial_eval (i.cast o.can.2))).fun_mul (hΛ f _ (valuation_bound_polynomial_eval (i.cast o.can.2)))
    simp only [psi_cast_add, ← map_mul, mul_comm f', mul_comm (Λ f' _)] at this
    exact this
  · refine funext (Fintype.linearIndependent_iff.1 (ρ.e.linearIndependent.comp (fun i => (ρ.J (Fin.cast o.can.2 i), 0))
      fun i j q => Fin.cast_injective _ (ρ.J.injective (congrArg Prod.fst q))) c ?_)
    simp only [Function.comp_apply]
    have pu : D.pm D.y₀ *ᵥ ∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0) = ∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0) := by
      simp only [mulVec_sum, mulVec_smul, valuation_bound_polynomial_eval]
    replace h : ∀ j, Λ (m.z j) (∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0)) = -(c₀ * T.ev (t • o.sec D.y₀) (m.z j)) := fun j => by
      simp only [map_sum, map_smul, smul_eq_mul]; exact eq_neg_of_add_eq_zero_right (h j)
    obtain ⟨a, e, v, -⟩ := is.exists_veronese_factorization
    obtain ⟨k, com_109 : C.θ M D.y₀ k ≠ 0⟩ := Function.ne_iff.1 (B.model.ne _ frame_residual)
    choose Θ hΘ using fun i => exists_monic_division_degree_bound def_101 ist_100 p ho (B.integral_of_derivation_valuation_bounds i).1
    have r : ∀ y ∈ D.X, ∃ s, s ≠ 0 ∧ ∀ i, T.ev (t • o.sec y) (m.z (e.symm (Fin.cons i fun _ => k))) = s * (C.θ M y i * C.θ M y k ^ a) :=
      fun y q => (v (t • o.sec y)).imp fun s w => ⟨section_ne_zero_of_interpolation m w, fun i => by
        rw [w, trace_one_ne_zero_of_finite_extension, frame_pairing_smul, (o.sc y q).1, e.apply_symm_apply, Fin.prod_univ_succ]; simp⟩
    refine differentiable_transition def_101 ist_100 p B pu (a := Θ k (∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0)) / C.θ M D.y₀ k) fun ε i =>
      (hΘ i _ (by rw [mulVec_smul, pu])).congr_deriv ?_
    have := (((hΛ (m.z (e.symm (Fin.cons i fun _ => k))) _ pu).fun_mul (hΘ k _ pu)).congr_of_eventuallyEq
      ((mab_100 def_101 ist_100 p pu).mono fun s q => by obtain ⟨_, -, w⟩ := r _ q.1; simp only [w]; ring)).unique
      ((hΛ (m.z (e.symm (Fin.cons k fun _ => k))) _ pu).fun_mul (hΘ i _ pu))
    obtain ⟨s, s0, w⟩ := r _ frame_residual
    simp only [psi_cast_add, h, w] at this
    rw [map_smul, smul_eq_mul, mul_assoc, div_mul_eq_mul_div]
    exact congrArg _ (eq_div_of_mul_eq com_109 (mul_left_cancel₀ (mul_ne_zero s0 (pow_ne_zero a com_109)) (by linear_combination -this)))
  obtain ⟨g, e₀, l, hl⟩ := tor o ρ h
  have i : integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (o.mat δ) * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (o.mat δ⁻¹) = 1 := (Top.U.map_rational_matrix_mul_1 _ _).symm.trans (by
    rw [← map_mul, mul_inv_cancel, map_one]; exact Top.U.matrix_invariant_one)
  have cg : ∀ y, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (o.mat δ) *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (o.mat δ) y) := fun y => ((complexify_mul_vec_1 _ y).trans (congrArg (· *ᵥ block_mem_lie_algebra_iff y)
    (Matrix.ext fun i j => ofReal_ratCast _))).symm
  obtain ⟨s, -, s2⟩ := (o.sc _ frame_residual).2 δ
  have s1 : ∀ y ∈ D.X, s • δ • t • o.sec y = t • o.sec (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (o.mat δ) y) := fun y q => by
    obtain ⟨s', bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (o.sc y q).2 δ
    rw [bracket_quadratic_form_le, T.adjoint_commutator_estimate, smul_comm, Units.ext (definable_formula_exists_arrays.trans (by rw [s2, determinant_chart_identity ch g e₀ q, determinant_chart_identity ch g e₀ frame_residual]))]
  refine ⟨s, fun σ => l (σ, 0), fun σ => hl _, ?_, ?_, fun Φ P i f => (hΛ _ _ (valuation_bound_polynomial_eval _)).unique ?_, fun δ' h' => ?_⟩
  · rw [s2, determinant_chart_identity ch g e₀ frame_residual, ← mul_pow, det_mul_coordinate_product_eq_one ρ g i hl, one_pow]
  · rw [s1 _ frame_residual, show integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (o.mat δ) D.y₀ = D.y₀ from funext fun k => ofReal_injective (congrFun ((cg _).symm.trans e₀) k)]
  · refine ((hΛ f (l (ρ.J (i.cast o.can.2), 0) • ρ.e _) (by rw [mulVec_smul, valuation_bound_polynomial_eval])).congr_deriv (map_smul _ _ _)).congr_of_eventuallyEq
      ((mab_100 def_101 ist_100 p (valuation_bound_polynomial_eval (i.cast o.can.2))).mono fun r q => ?_)
    have := p (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (o.mat δ) _) (((o.inj.2 _).1 ⟨δ, rfl⟩).choose_spec.2.1.2 _ q.1)
    rw [parabolic_automorphism_fixed_vector g ‹_› e₀ (cg _), q.2, mulVec_smul, hl] at this
    simp only [P _ f, s1 _ q.1, this]
  · obtain ⟨-, -, l', hl'⟩ := tor o ρ h'
    refine o.inj.1 (map_injective (Rat.cast_injective (α := ℂ)) ?_)
    simp only [map_mul]
    exact (Top.U.map_rational_matrix_mul_1 _ _).trans ((InvariantTensorStabilizer.matrix_ext_of_eval_eq ρ.e fun k => show (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses _ * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses _) *ᵥ _ = (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses _ * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses _) *ᵥ _ by
      simp only [← mulVec_mulVec, hl, hl', mulVec_smul, smul_smul, mul_comm]).trans (Top.U.map_rational_matrix_mul_1 _ _).symm)
end finite_scale_index.IntegralValuations.MatrixDifferentiation_3

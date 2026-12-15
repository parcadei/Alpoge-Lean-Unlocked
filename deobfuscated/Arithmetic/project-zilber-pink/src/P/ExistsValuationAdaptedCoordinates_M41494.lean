import P.AffineLieMorphism_M68479
import P.UltrametricThetaTorsionCriterion_M65389
import P.AdditionFormulaDerivatives_M78169
import P.MemOfCoordinateExtension_M83225
import P.EstimateOfSingleDepthWeight_M24278
import P.OneMatrixAction_M12715
import P.TrdegOfIndependentCoordinatePolynomial_M92900
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.SiegelPolynomialCharts
open Matrix Complex Filter Topology Metric SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms Kronecker finite_scale_index.holds_after_finite_extension finite_scale_index.holds_after_finite_extension.matrices_over_subring finite_scale_index.L NormedSpace
open finite_scale_index.N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1)
theorem has_deriv_at_deformation {p : Type} [Fintype p] {W : Submodule ℝ (p → ℝ)} {M : Matrix p p ℝ} (h : ∀ w ∈ W, M *ᵥ w ∈ W) {u : ℝ → p → ℝ}
    (d : ∀ t, HasDerivAt u (M *ᵥ u t) t) (m : u 0 ∈ W) : u 1 ∈ W := by
  obtain ⟨π, p1, p2⟩ : ∃ π : (p → ℝ) →ₗ[ℝ] p → ℝ, (∀ w ∈ W, π w = 0) ∧ ∀ w, w - π w ∈ W := by
    obtain ⟨g, e⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
    exact ⟨LinearMap.id - W.subtype ∘ₗ g, fun w m => sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun e ⟨w, m⟩)).symm,
      fun w => by simp⟩
  have d' := fun t => (LinearMap.toContinuousLinearMap π).hasFDerivAt.comp_hasDerivAt t (d t)
  have := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := 0) (b := 1)
    (K := ‖LinearMap.toContinuousLinearMap (π ∘ₗ M.mulVecLin)‖) (fun t _ => (d' t).continuousAt.continuousWithinAt)
    (fun t _ => (d' t).hasDerivWithinAt) (p1 _ m) (fun t _ => by
      have := p1 _ (h _ (p2 (u t)))
      rw [mulVec_sub, map_sub, sub_eq_zero] at this
      exact (congrArg norm this).trans_le ((LinearMap.toContinuousLinearMap (π ∘ₗ M.mulVecLin)).le_opNorm _)) 1
      (Set.right_mem_Icc.2 zero_le_one)
  simpa only [show π (u 1) = 0 from this, sub_zero] using p2 (u 1)
theorem kronecker_mul_vec_apply_1 {p q : Type} [Fintype p] [Fintype q] (A : Matrix p p ℝ) (B : Matrix q q ℝ) (v : p → ℝ) (w : q → ℝ) (z : p × q) :
    ((A ⊗ₖ B) *ᵥ fun y => v y.1 * w y.2) z = (A *ᵥ v) z.1 * (B *ᵥ w) z.2 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum, kroneckerMap_apply, mul_mul_mul_comm]
section
variable {g : TranslatedThresholdFamily} {n : ℕ} (R₀ : IntegralMatrixAction g (Fin n))
def LieRepresentationData (S : Submodule ℂ (complex_coordinate_condition n ℝ → ℂ)) : Prop := ∃ (p : Type) (_ : Fintype p) (_ : DecidableEq p) (R : IntegralMatrixAction g p)
  (v : complex_coordinate_condition n ℝ → p → ℝ), S ≤ Submodule.span ℂ (Set.range fun i x => (v x i : ℂ)) ∧ ∀ x i,
    (∀ γ, v (projective_line_zero_count (R₀.ρ γ) *ᵥ x) i = (projective_line_zero_count (R.ρ γ) *ᵥ v x) i) ∧ DifferentiableAt ℝ (v · i) x ∧
      ∀ w, fderiv ℝ (v · i) x (R₀.K w *ᵥ x) = (R.K w *ᵥ v x) i
variable {R₀}
theorem LieRepresentationData.mul {S S'} (h : LieRepresentationData R₀ S) (h' : LieRepresentationData R₀ S') : LieRepresentationData R₀ (S * S') := by
  obtain ⟨p, _, _, R, v, a, b⟩ := h
  obtain ⟨q, _, _, R', v', a', b'⟩ := h'
  refine ⟨p × q, inferInstance, inferInstance, exists_pos_of_local_eval_bounds R R', fun x y => v x y.1 * v' x y.2, (mul_le_mul' a a').trans ?_,
    fun x i => ⟨fun γ => ?_, (b x _).2.1.mul (b' x _).2.1, fun w => ?_⟩⟩
  · rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨(i, j), funext fun x => ofReal_mul _ _⟩
  · rw [show projective_line_zero_count ((exists_pos_of_local_eval_bounds R R').ρ γ) = _ from coordinate_map_kronecker _ _, kronecker_mul_vec_apply_1, ← (b x _).1, ← (b' x _).1]
  · rw [show (exists_pos_of_local_eval_bounds R R').K w = _ + _ from rfl, add_mulVec, Pi.add_apply, kronecker_mul_vec_apply_1, kronecker_mul_vec_apply_1, one_mulVec, one_mulVec,
      fderiv_fun_mul (b x _).2.1 (b' x _).2.1, ← (b x _).2.2, ← (b' x _).2.2]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
variable (R₀) in
def hypersurface_bound_of_jacobian : Subalgebra ℂ (complex_coordinate_condition n ℝ → ℂ) where
  carrier := {F | ∃ S, LieRepresentationData R₀ S ∧ 1 ∈ S ∧ F ∈ S}
  mul_mem' := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, a.mul a', mul_one (1 : complex_coordinate_condition n ℝ → ℂ) ▸ Submodule.mul_mem_mul b b',
    Submodule.mul_mem_mul c c'⟩
  add_mem' := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, a.mul a', mul_one (1 : complex_coordinate_condition n ℝ → ℂ) ▸ Submodule.mul_mem_mul b b', by
    simpa only [mul_one, one_mul] using add_mem (Submodule.mul_mem_mul c b') (Submodule.mul_mem_mul b c')⟩
  algebraMap_mem' t := ⟨1, ⟨Unit, inferInstance, inferInstance, triv g Unit, fun _ _ => 1,
    Submodule.one_le.2 (Submodule.subset_span ⟨(), rfl⟩), fun x i => ⟨fun γ => by
      rw [show projective_line_zero_count ((triv g Unit).ρ γ) = 1 from realification_identity_matrix, one_mulVec], differentiableAt_const _, fun w => by
        rw [show (triv g Unit).K w = 0 from rfl]; simp⟩⟩, Submodule.one_le.1 le_rfl, Submodule.algebraMap_mem t⟩
theorem exists_valuation_adapted_coordinates (u1 : dedekind_valuation_condition_1) (mem_subfield_of_algebraic_sequence : matrix_inv_and_det_derivative_formulas) {L : IntegralLieBracket n} {y : complex_coordinate_condition n ℝ} (hy : y ∈ homogeneous_system_of_integral_extension L) (a : ∀ γ, SurjectiveParabolicLieEndomorphism L (projective_line_zero_count (R₀.ρ γ)))
    (b : ∀ w, ∃ z, R₀.K w = ad L ℝ z) : local_section_family_1 (hypersurface_bound_of_jacobian R₀) block_mem_lie_algebra_iff := fun i => by
  obtain ⟨R, r1, r2⟩ : ∃ R : IntegralMatrixAction g (Fin n × Fin n), (∀ γ, projective_line_zero_count (R.ρ γ) = projective_line_zero_count (R₀.ρ γ) ⊗ₖ (projective_line_zero_count (R₀.ρ γ⁻¹))ᵀ) ∧
      ∀ v, R.K v = R₀.K v ⊗ₖ (1 : transform_compatible n ℝ)ᵀ + (1 : transform_compatible n ℝ) ⊗ₖ (-R₀.K v)ᵀ :=
    ⟨exists_pos_of_local_eval_bounds R₀ (exists_dual_coordinate_expansion u1 mem_subfield_of_algebraic_sequence R₀), fun γ => coordinate_map_kronecker (R₀.ρ γ) (R₀.ρ γ⁻¹)ᵀ, fun v => by rw [transpose_one]; rfl⟩
  have t0 : ∀ z, (ad L ℝ z).trace = 0 := fun z => mat_110 (by
    have u := (killing_det_ne_zero (R := ℝ) hy).isUnit
    have := congrArg (fun M => (M * (scaled_mul_mem_filtration L ℝ)⁻¹).trace) (transpose_ad_mul_eq_neg_mul_ad (L := L) z)
    simp only [mul_nonsing_inv_cancel_right _ _ u, trace_transpose, neg_mul, trace_neg] at this
    rwa [trace_mul_cycle, nonsing_inv_mul _ u, one_mul] at this)
  have k : ∀ A : transform_compatible n ℝ, (fun x => ((A * (ad L ℝ x + 1)).trace : ℂ)) ∈ Submodule.span ℂ
      (Set.range fun (j : Fin n × Fin n) x => ((ad L ℝ x + 1) j.1 j.2 : ℂ)) := fun A => by
    convert sum_mem (t := Finset.univ) fun j _ => sum_mem (t := Finset.univ) fun l _ =>
      Submodule.smul_mem _ (A j l : ℂ) (Submodule.subset_span (Set.mem_range_self (l, j))) using 1
    funext x
    simp only [trace, diag, mul_apply, ofReal_sum, ofReal_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨_, ⟨_, inferInstance, inferInstance, R, fun x j => (ad L ℝ x + 1) j.1 j.2, le_rfl, fun x j => ?_⟩, ?_, ?_⟩
  · have d := (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ j.1 j.2 ∘ₗ matrix_to_derivation_polynomial L ℝ)).hasFDerivAt (x := x) |>.add_const
      ((1 : transform_compatible n ℝ) j.1 j.2)
    refine ⟨fun γ => ?_, d.differentiableAt, fun w => (DFunLike.congr_fun d.fderiv _).trans ?_⟩
    · have e : projective_line_zero_count (R₀.ρ γ) * projective_line_zero_count (R₀.ρ γ⁻¹) = 1 := by rw [← cast_mul_vec, ← map_mul, mul_inv_cancel, map_one, realification_identity_matrix]
      rw [r1, kronecker_mul_vec_eq_mul, mul_add, add_mul, mul_one, e,            ← (a γ).adjoint_matrix_eq e]
    · obtain ⟨z, e⟩ := b w
      rw [r2, add_mulVec, Pi.add_apply, kronecker_mul_vec_eq_mul, kronecker_mul_vec_eq_mul, ← Matrix.add_apply, e]
      exact congrFun (congrFun ((ad_mul_vec_eq_commutator z x).trans (by noncomm_ring)) _) _
  · convert k ((n : ℝ)⁻¹ • 1) using 1
    funext x
    rw [smul_mul_assoc, one_mul, trace_smul, trace_add, t0, trace_one, Fintype.card_fin, zero_add, smul_eq_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 i.pos.ne')]
    rfl
  · convert k (ad L ℝ (Pi.single i 1 ᵥ* (scaled_mul_mem_filtration L ℝ)⁻¹)) using 1
    funext x
    rw [mul_add, mul_one, trace_add, t0, add_zero, ← dot_killing_mul_vec_eq_trace_2, dotProduct_mulVec, vecMul_vecMul,
      nonsing_inv_mul _ (killing_det_ne_zero hy).isUnit, vecMul_one, single_one_dotProduct]
    rfl
theorem conjugate_matrix_action_bound (key : arithmetic_family_specialization_condition) {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (conjugate_point_condition g d e)} {Γ : Subgroup (GermExpressionBound g)}
    (hc : InvariantPrincipalOpenData h S Γ) (hS : IsConnected S) {F} (hF : F ∈ hypersurface_bound_of_jacobian R₀) {x} (z : ∀ γ ∈ Γ, F (projective_line_zero_count (R₀.ρ γ) *ᵥ x) = 0) {A : transform_compatible n ℝ}
    (m : A ∈ Submodule.span ℝ {A | ∃ q ∈ S, ∃ q' ∈ S, A = R₀.K q.2.1 - R₀.K q'.2.1}) :
    ∀ γ ∈ Γ, F (projective_line_zero_count (R₀.ρ γ) *ᵥ exp A *ᵥ x) = 0 := fun γ hγ => by
  obtain ⟨_, ⟨p, _, _, R, v, a, b⟩, -, hF⟩ := hF
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (a hF)
  obtain ⟨M, m1, dot_product_singleton_words⟩ : ∃ M ∈ Submodule.span ℝ ((fun γ => projective_line_zero_count (R.ρ γ)) '' Γ), ∀ x i,
      fderiv ℝ (v · i) x (A *ᵥ x) = (M *ᵥ v x) i := by
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨q, hq, q', hq', rfl⟩ := m
      exact ⟨_, connected_invariant_open_comparison key hc hS R hq hq', fun x i => by simp only [sub_mulVec, map_sub, (b x i).2.2, Pi.sub_apply]⟩
    | zero => exact ⟨0, zero_mem _, fun x i => by simp⟩
    | add _ _ _ _ p q =>
      obtain ⟨⟨M, a, b⟩, M', a', b'⟩ := And.intro p q
      exact ⟨_, add_mem a a', fun x i => by simp only [add_mulVec, map_add, b, b', Pi.add_apply]⟩
    | smul t _ _ p =>
      obtain ⟨M, a, b⟩ := p
      exact ⟨_, Submodule.smul_mem _ t a, fun x i => by simp only [smul_mulVec, map_smul, b, Pi.smul_apply]⟩
  let l : (p → ℝ) →ₗ[ℝ] ℂ := Fintype.linearCombination ℝ c
  have e : ∀ γ x, (∑ i, c i • fun x => (v x i : ℂ)) (projective_line_zero_count (R₀.ρ γ) *ᵥ x) = l (projective_line_zero_count (R.ρ γ) *ᵥ v x) := fun γ x => by
    simp only [l, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, real_smul, mul_comm,
      fun i => (b x i).1]
  have mem_sup_multiples_iff : ∀ w, w ∈ ⨅ γ ∈ Γ, LinearMap.ker (l ∘ₗ (projective_line_zero_count (R.ρ γ)).mulVecLin) ↔ ∀ γ ∈ Γ, l (projective_line_zero_count (R.ρ γ) *ᵥ w) = 0 := fun w => by
    simp only [Submodule.mem_iInf]
    rfl
  have exists_continuous_polynomial_divided_difference : ∀ t, HasDerivAt (fun t : ℝ => exp (t • A) *ᵥ x) (A *ᵥ exp (t • A) *ᵥ x) t := fun t => by
    rw [mulVec_mulVec, (((Commute.refl A).smul_right t).exp_right).eq, ← mulVec_mulVec]
    exact hasDerivAt_pi.2 fun j => by simpa only [single_one_dotProduct] using analytic_on_complex_ball.G.has_deriv_at_matrix_exp_pairing A (Pi.single j 1) x t
  have := (mem_sup_multiples_iff _).1 (has_deriv_at_deformation (M := M) (u := fun t => v (exp (t • A) *ᵥ x)) (fun w hw => Submodule.span_le
    (p := Submodule.comap ((mulVecBilin ℝ ℝ).flip w) _) |>.2 (by
      rintro _ ⟨δ, hδ, rfl⟩
      refine (mem_sup_multiples_iff _).2 fun γ hγ => Eq.trans (congrArg l ?_) ((mem_sup_multiples_iff _).1 hw _ (mul_mem hγ hδ))
      rw [map_mul, cast_mul_vec]
      exact mulVec_mulVec _ _ _) m1) (fun t => hasDerivAt_pi.2 fun i =>
        ((b _ i).2.1.hasFDerivAt.comp_hasDerivAt t (exists_continuous_polynomial_divided_difference t)).congr_deriv (dot_product_singleton_words _ i))
    ((mem_sup_multiples_iff _).2 fun γ hγ => by rw [← e, zero_smul, NormedSpace.exp_zero, one_mulVec, z γ hγ])) γ hγ
  rwa [one_smul, ← e] at this
end
variable {D : IsHypersurfacePresentation}
theorem exists_exponential_counting_parameters (ch : N.analytic_matrix_condition_17) {𝓡 : Subalgebra ℂ (complex_coordinate_condition D.n ℝ → ℂ)} (h : local_section_family_1 𝓡 block_mem_lie_algebra_iff) (P : MvPolynomial (Fin D.n) ℂ) :
    ∃ F ∈ 𝓡, ∀ x ∈ D.X, MvPolynomial.eval (D.co D.y₀ x) P = 0 ↔ F x = 0 := by
  have a : theta_conjugation_relation 𝓡 D.pm := by
    have := theta_conjugation_relation.smul (𝓡.algebraMap_mem (2 : ℂ)⁻¹) fun i j => sub_mem (theta_conjugation_relation.smul (𝓡.algebraMap_mem I) h.ad i j) (h.ad.mul h.ad i j)
    simp only [← sq] at this
    exact this
  have b : is_analytic_matrix 𝓡 fun x => D.pm x * D.pm D.y₀ + (1 - D.pm x) * (1 - D.pm D.y₀) := (a.mul (.const _)).add
    (theta_conjugation_relation.mul (fun i j => sub_mem (theta_conjugation_relation.const 1 i j) (a i j)) (.const _))
  suffices k : ∃ F ∈ 𝓡, ∃ G ∈ 𝓡, ∀ x ∈ D.X, G x ≠ 0 ∧ MvPolynomial.eval (D.co D.y₀ x) P * G x = F x from
    k.imp fun F ⟨m, _, _, k⟩ => ⟨m, fun x hx => by rw [← (k x hx).2, mul_eq_zero, or_iff_left (k x hx).1]⟩
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨_, 𝓡.algebraMap_mem c, 1, one_mem _, fun x _ => by simp⟩
  | add p q i j =>
    obtain ⟨⟨F, f, G, g, i⟩, F', f', G', g', j⟩ := And.intro i j
    exact ⟨_, add_mem (mul_mem f g') (mul_mem f' g), _, mul_mem g g', fun x m => ⟨mul_ne_zero (i x m).1 (j x m).1, by
      simp only [map_add, Pi.add_apply, Pi.mul_apply, ← (i x m).2, ← (j x m).2]
      ring⟩⟩
  | mul_X p k i =>
    obtain ⟨F, f, G, g, i⟩ := i
    refine ⟨_, mul_mem f (𝓡.smul_mem (theta_conjugation_relation.aeval_preserves_congruence b.exists_spanning_families_of_power_bound (a.aeval_preserves_congruence fun i => 𝓡.algebraMap_mem (block_mem_lie_algebra_iff D.y₀ i)) k) I), _, mul_mem g b.det,
      fun x m => ?_⟩
    have n := (((ch D).1 _ NaturalScalarFamilyCondition.base_point_mem_1).2 x m).2.2.1
    refine ⟨mul_ne_zero (i x m).1 n, ?_⟩
    rw [map_mul, MvPolynomial.eval_X, Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm, (i x m).2, IsHypersurfacePresentation.co, Matrix.inv_def,
      Ring.inverse_eq_inv', smul_mulVec, smul_comm, Pi.smul_apply, smul_eq_mul, mul_comm _⁻¹]
    exact congrArg _ (inv_mul_cancel_right₀ n _)
theorem exists_adjoint_exp_parameter (polynomial_continuity_2 : F.polynomial_continuity_condition_17) {U y x} (h : D.lie_subspace_compatible U y) (m : x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y) :
    ∃ z ∈ derivation_residue_set U, x = exp (ad D.L ℝ (ad D.L ℝ y *ᵥ z)) *ᵥ y := by
  have h0 := mem_homogeneous_system_1 h.1
  have k : ∀ y, D.lie_subspace_compatible U y → ∀ v ∈ derivation_residue_set U, affine_map_intertwines D.L y *ᵥ v ∈ derivation_residue_set U := fun y h v m => by
    rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact add_mem m (Submodule.smul_mem _ _ (ad_mem_of_mem_derivation_residue h.2.2 _ (ad_mem_of_mem_derivation_residue h.2.2 _ m)))
  have h' := ((polynomial_continuity_2 D U y h).1 x m).1
  obtain ⟨Y, p, rfl⟩ := analytic_matrix_data.MatrixTopology.cont_diff_and_polynomial_of_linear_generators h.1 m.1
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h0) (p.sym h0)
  obtain ⟨d⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h0) (c.sym (analytic_matrix_data.MatrixTopology.eval_product_coeff_relation 1))
  have e := analytic_matrix_data.MatrixTopology.exists_iterate_stable_prime_subset h0 p c 1
  rw [one_smul] at e
  have := d.trace_span_of_paired_scalars (U := derivation_residue_set U) (fun v m => by
    have := k _ h _ (k _ h' v m)
    rwa [mulVec_mulVec, e, ← mul_assoc, intertwiner_mul_self h0.1, one_mul] at this)
    ((fun a => a / (Real.exp a - 1)) ∘ fun t => Real.log t / -2) _ m.2
  rw [show analytic_matrix_data.MatrixTopology.finrank_le_sum_local_contributions D.L y Y - y = (c.F Real.exp - 1) *ᵥ y by rw [sub_mulVec, one_mulVec, ← (exp_ad_and_neg_eq c).1]; rfl,
    mulVec_mulVec, c.ext' (M := _ * _) (N := ad D.L ℝ Y) fun a _ v wed_100 => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, c.cont_diff_at_complex_linear_apply wed_100, mulVec_sub, mulVec_smul, d.cont_diff_at_complex_linear_apply (c.cont_diff_at_complex_linear_apply wed_100 _), wed_100, smul_smul,
        ← sub_smul, Function.comp_apply, analytic_matrix_data.MatrixTopology.eval_product_coeff_relation, Real.log_exp, mul_one, mul_div_cancel_left₀ _ (by norm_num),
        ← sub_one_mul]
      obtain rfl | n := eq_or_ne a 0
      · simp
      · rw [mul_div_cancel₀ _ (sub_ne_zero.2 (mt (Real.exp_eq_one_iff a).1 n))]] at this
  exact ⟨_, this, by rw [ad_mul_vec_eq_neg_swap Y, mulVec_neg, ad_sq_eq_neg h.1 ((mem_fiber_iff h0).2 p), neg_neg]; rfl⟩
end finite_scale_index.H.SiegelPolynomialCharts

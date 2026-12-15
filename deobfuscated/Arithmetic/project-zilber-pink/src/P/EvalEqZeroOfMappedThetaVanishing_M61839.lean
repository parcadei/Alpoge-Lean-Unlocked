import P.PadicComplexValuation_M53575
import P.TransferInvariantValuationPredicate_M68763
import P.MapExpSubOfIntertwines_M53171
import P.ScaledMulMemFiltration_M84421
import P.PermutedCoordinateValuationGap_M68241

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.differential_independence_3
open Matrix Filter Topology Metric Asymptotics finite_scale_index.L
open NormedSpace (exp)
open finite_scale_index.analytic_on_complex_ball (smooth_continuity_condition_2 differential_height_family_condition)
open finite_scale_index.W (valuative_differential_condition)
variable {n M : ℕ} {D : IsHypersurfacePresentation} {𝒲 : Set (complex_coordinate_condition D.n ℝ)} {x y Y : complex_coordinate_condition D.n ℝ}

theorem exists_positive_recurrence_sequence {G : Type} [Monoid G] [TopologicalSpace G] [ContinuousMul G] [FirstCountableTopology G] [T2Space G] {K : Set G}
    (c : IsCompact K) {k k' : G} (e : k * k' = 1) (h : ∀ m, k ^ m ∈ K ∧ k' ^ m ∈ K) :
    ∃ ν : ℕ → ℕ, (∀ i, 0 < ν i) ∧ Tendsto (fun i => k ^ ν i) atTop (𝓝 1) := by
  obtain ⟨a, -, φ, m, t⟩ := (c.prod c).tendsto_subseq (x := fun m => (k ^ m, k' ^ m)) h
  have o : a.1 * a.2 = 1 := tendsto_nhds_unique (t.fst_nhds.mul t.snd_nhds)
    (tendsto_const_nhds.congr fun i => (pow_mul_pow_eq_one _ e).symm)
  refine ⟨fun i => φ (i + 1) - φ i, fun i => Nat.sub_pos_of_lt (m i.lt_succ_self), ?_⟩
  rw [← o]
  refine ((t.fst_nhds.comp (tendsto_add_atTop_nat 1)).mul t.snd_nhds).congr fun i => ?_
  change k ^ φ (i + 1) * k' ^ φ i = _
  rw [← pow_sub_mul_pow k (m i.lt_succ_self).le, mul_assoc, pow_mul_pow_eq_one _ e, mul_one]
theorem analytic_exp_smul_derivative {𝔸 E : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : 𝔸 →ₗ[ℝ] E) (δ : 𝔸) (t : ℝ) : AnalyticAt ℝ (fun t : ℝ => Φ (exp (t • δ))) t ∧
      HasDerivAt (fun t : ℝ => Φ (exp (t • δ))) (Φ (δ * exp (t • δ))) t :=
  ⟨(Φ.toContinuousLinearMap.analyticAt _).comp (AnalyticAt.comp (g := exp) (f := fun t : ℝ => t • δ)
    (NormedSpace.exp_analytic _) (analyticAt_id.smul analyticAt_const)),
    Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)⟩
open scoped Matrix.Norms.Operator in
theorem exists_integral_curve_on_compact (A : transform_compatible n ℝ) (y : complex_coordinate_condition n ℝ) (t : ℝ) : AnalyticAt ℝ (fun t : ℝ => exp (t • A) *ᵥ y) t ∧
    HasDerivAt (fun t : ℝ => exp (t • A) *ᵥ y) ((A * exp (t • A)) *ᵥ y) t := analytic_exp_smul_derivative (toLin'.toLinearMap.flip y) A t
theorem matrix_abs_value_polynomial_direction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℂ} {y v : E} (h : DifferentiableAt ℝ F y)
    {c : ℕ → ℝ} {d : ℕ → E} (d0 : Tendsto d atTop (𝓝 0)) (z : ∀ k, F (y + d k) = F y)
    (t : Tendsto (fun k => c k • d k) atTop (𝓝 v)) : fderiv ℝ F y v = 0 := by
  have := (isLittleO_one_iff ℝ).1 (((isBigO_refl c atTop).smul_isLittleO ((hasFDerivAt_iff_isLittleO_nhds_zero.1
    h.hasFDerivAt).comp_tendsto d0)).trans_isBigO (t.isBigO_one ℝ))
  exact neg_eq_zero.1 (tendsto_nhds_unique (((fderiv ℝ F y).continuous.tendsto v).comp t).neg (this.congr fun k => by simp [z]))
theorem annihilator_reindex_le (h : valuative_differential_condition D) {V : Submodule ℝ (complex_coordinate_condition D.n ℝ)} (i : ∀ b, ∀ a ∈ V, ad D.L ℝ b *ᵥ a ∈ V) :
    V = ⊤ ∨ ∀ a, cartier_operator_of_perfect_field a ∈ V → a = 0 :=
  (h.2 ((V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft (Fin D.n))) fun x a (m : cartier_operator_of_perfect_field a ∈ V) =>
    show cartier_operator_of_perfect_field _ ∈ V by rw [← real_ad_rat]; exact i _ _ m).symm.imp (fun e => top_unique fun v _ => (mul_vec_mem_of_generators (U := ⊤)).2
      (fun a m => e.ge m) mem_derivation_residue_set_top) fun e a m => e.le m
theorem not_countable_image_ball (h : valuative_differential_condition D) : E.UnitRatioConditions D := fun a p => by
  refine ((annihilator_reindex_le h (V := ⨅ y ∈ D.X, LinearMap.ker (ad D.L ℝ y).mulVecLin) fun b v m => ?_).resolve_left fun e =>
    h.1 (eq_zero_of_ad_eq_zero D.mem (mulVec_injective (funext fun v => ?_)))) a (by simpa using p)
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply] at m ⊢
    exact fun y c => by rw [exists_section_derivative_matrix, m y c, mulVec_zero, add_zero, ad_mul_vec_eq_neg_swap,
      analytic_matrix_data.MatrixNorms.FiniteReductionBounds.exists_generic_point_of_prime m (analytic_matrix_data.MatrixNorms.adjoint_action_mem b (Submodule.subset_span c)), neg_zero]
  · exact (((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (e.ge (Submodule.mem_top (x := v))) _) analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients :
      ad D.L ℝ D.y₀ *ᵥ v = 0)).trans (zero_mulVec v).symm
theorem proj {V : Submodule ℝ (complex_coordinate_condition D.n ℝ)} (i : ∀ b, ∀ a ∈ V, ad D.L ℝ b *ᵥ a ∈ V) : ∃ p : transform_compatible D.n ℝ, analytic_matrix_data.MatrixNorms.ind_102 D p ∧
    (∀ v ∈ V, p *ᵥ v = 0) ∧ ∀ v, v - p *ᵥ v ∈ V := by
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (scaled_mul_mem_filtration D.L ℝ)) (W := V) fun a b h => by
    rwa [toBilin'_apply', scaled_pairing_comm, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun v a b => by_contra fun z =>
      ((local_approximation_bound.matrix_pos_def_of_mem analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients).dotProduct_mulVec_pos z).ne' (by
        rw [star_trivial, local_approximation_bound.bilinear_form_eq_trace, neg_eq_zero, scaled_pairing_comm, ← toBilin'_apply']
        refine b _ ?_
        rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
        exact add_mem a (V.smul_mem _ (i _ _ (i _ _ a)))))
  have i' : ∀ b, ∀ a ∈ (toBilin' (scaled_mul_mem_filtration D.L ℝ)).orthogonal V, ad D.L ℝ b *ᵥ a ∈ (toBilin' (scaled_mul_mem_filtration D.L ℝ)).orthogonal V :=
    fun b a m v u => show toBilin' (scaled_mul_mem_filtration D.L ℝ) v _ = 0 by
      rw [toBilin'_apply', ← neg_eq_zero, ← ad_skew_adjoint, ← toBilin'_apply']; exact m _ (i b v u)
  generalize (toBilin' (scaled_mul_mem_filtration D.L ℝ)).orthogonal V = V' at c i'
  obtain ⟨p, p1, p2⟩ : ∃ p : transform_compatible D.n ℝ, (∀ v ∈ V, p *ᵥ v = 0) ∧ ∀ v ∈ V', p *ᵥ v = v :=
    ⟨LinearMap.toMatrix' (LinearMap.ofIsCompl c 0 V'.subtype), fun v m => (LinearMap.toMatrix'_mulVec _ _).trans
      (LinearMap.ofIsCompl_apply_left c ⟨v, m⟩), fun v m => (LinearMap.toMatrix'_mulVec _ _).trans
        (LinearMap.ofIsCompl_apply_right c ⟨v, m⟩)⟩
  refine ⟨p, fun z => mulVec_injective (funext fun v => ?_), p1, fun v => ?_⟩ <;>
    obtain ⟨a, s, b, q, rfl⟩ := Submodule.mem_sup.1 (c.codisjoint.eq_top.ge (Submodule.mem_top (x := v)))
  · simp only [← mulVec_mulVec, mulVec_add, p1 a s, p2 b q, p1 _ (i z a s), p2 _ (i' z b q), mulVec_zero]
  · rwa [mulVec_add, p1 a s, p2 b q, zero_add, add_sub_cancel_right]

variable (𝒲) in
def exists_product_coeff_of_bounded_degree : Submodule ℝ (complex_coordinate_condition D.n ℝ) := ⨅ (F : complex_coordinate_condition D.n ℝ → ℂ) (_ : AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) (y ∈ 𝒲),
  LinearMap.ker ((fderiv ℝ F y).toLinearMap ∘ₗ toLin'.toLinearMap.flip y ∘ₗ matrix_to_derivation_polynomial D.L ℝ)
theorem mem_specialization_locus_iff : Y ∈ exists_product_coeff_of_bounded_degree 𝒲 ↔ ∀ F : complex_coordinate_condition D.n ℝ → ℂ, (AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) → ∀ y ∈ 𝒲,
    fderiv ℝ F y (ad D.L ℝ Y *ᵥ y) = 0 := by
  simp only [exists_product_coeff_of_bounded_degree, Submodule.mem_iInf, LinearMap.mem_ker, ad_eq_structure_matrix]
  rfl
theorem exp_ad_mem_of_invariant (hx : RationalBoxApproximation.analytic_differential_condition_7) (c : SiegelGeometry.F.Closed_1 D.X D.affine_pullback_mem 𝒲) (h : Y ∈ exists_product_coeff_of_bounded_degree 𝒲) (m : y ∈ 𝒲) : exp (ad D.L ℝ Y) *ᵥ y ∈ 𝒲 := by
  obtain ⟨c1, c2⟩ := closed_iff_separated_by_functions.1 c
  have mem_span_variables_of_constant_coeff_zero : ∀ t : ℝ, exp (t • ad D.L ℝ Y) *ᵥ y ∈ D.X := fun t => by rw [← ad_smul_of_comm_ring]; exact exp_ad_mem _ (c1 m)
  have k : ∀ (i : ℕ) (F : complex_coordinate_condition D.n ℝ → ℂ), (AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) →
      iteratedDeriv i (fun t : ℝ => F (exp (t • ad D.L ℝ Y) *ᵥ y)) 0 = 0 := fun i => by
    induction i with
    | zero => exact fun F a => by simpa using a.2 y m
    | succ i ih =>
      intro F a
      rw [iteratedDeriv_succ', ← ih (fun x => fderiv ℝ F x (ad D.L ℝ Y *ᵥ x)) ⟨fun x u => AnalyticAt.comp₂
        ((ContinuousLinearMap.id ℝ (complex_coordinate_condition D.n ℝ →L[ℝ] ℂ)).analyticAt_bilinear _) (a.1 x u).fderiv
        (holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials (ad D.L ℝ Y).mulVecLin x), mem_specialization_locus_iff.1 h F a⟩]
      exact congrArg (iteratedDeriv i · 0) (funext fun t => ((a.1 _ (mem_span_variables_of_constant_coeff_zero t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
        (exists_integral_curve_on_compact _ y t).2).deriv.trans (congrArg _ (mulVec_mulVec _ _ _).symm))
  by_contra z
  obtain ⟨f, a, b, d⟩ := c2 _ (exp_ad_mem Y (c1 m)) z
  obtain ⟨φ, p, q⟩ := ((hx D).2.1 f a.1).2.1
  have ana_103 : AnalyticOnNhd ℝ (fun x => φ (D.co D.y₀ x)) D.X := fun x u =>
    (p _ ⟨x, u, rfl⟩).restrictScalars.comp (holds_after_finite_extension.AnalyticDifferentiation_5.analytic_at_symmetric_coordinate lie_norm_bound lie_matrix_norm_bound analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients u)
  have a0 : AnalyticOnNhd ℝ (fun t : ℝ => φ (D.co D.y₀ (exp (t • ad D.L ℝ Y) *ᵥ y))) Set.univ := fun t _ =>
    AnalyticAt.comp (g := fun x => φ (D.co D.y₀ x)) (ana_103 _ (mem_span_variables_of_constant_coeff_zero t)) (exists_integral_curve_on_compact _ y t).1
  have := a0.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) (analyticOrderAt_eq_top.1
    (ENat.eq_top_iff_forall_ge.2 fun m => (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (a0 0 trivial)).2 fun i _ =>
      k i _ ⟨ana_103, fun x u => (q x (c1 u)).symm.trans (b x u)⟩)) (Set.mem_univ 1)
  beta_reduce at this
  rw [one_smul] at this
  exact d ((q _ (exp_ad_mem Y (c1 m))).trans this)

theorem invariant_domain_sequence_criterion (conjugate_matrix_action_bound : growth_subalgebra.valued_polynomial_condition_4) (hx : RationalBoxApproximation.analytic_differential_condition_7) (s : valuative_differential_condition D) (M0 : 0 < M) (c : fib_100.SubspaceDivisorData D M 𝒲) (ne : 𝒲.Nonempty) {g : ℕ → transform_compatible D.n ℚ}
    (h : ∀ k, D.Hom D (g k) ∧ g k ≠ 1 ∧ ∀ y ∈ 𝒲, exists_positive_trace_ratio (g k) *ᵥ y ∈ 𝒲) (t : Tendsto (fun k => exists_positive_trace_ratio (g k)) atTop (𝓝 1)) : 𝒲 = D.X := by
  have c1 := (closed_iff_separated_by_functions.1 c.1).1
  have i := conjugate_matrix_action_bound D M ℝ M0 (not_countable_image_ball s) (exists_product_coeff_of_bounded_degree 𝒲) fun γ u a m => mem_specialization_locus_iff.2 fun F b y v => by
    obtain ⟨y, v', rfl⟩ : ∃ y' ∈ 𝒲, y = exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ y' := ⟨_, c.2.le ⟨γ⁻¹, inv_mem u, y, v, rfl⟩, (fib_100.inverse_action_action γ⁻¹ y).symm⟩
    have := mem_specialization_locus_iff.1 m (fun x => F (exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ x)) ⟨fun x w => AnalyticAt.comp (g := F) (b.1 _ (Z.Ari_100.rescaled_vector_mem u w))
      (holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials (exists_congruent_lift_of_small_coordinates ℝ γ).mulVecLin x), fun x w => b.2 _ (c.2.le ⟨γ, u, x, w, rfl⟩)⟩ y v'
    have e : HasFDerivAt (fun x => F (exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ x)) ((fderiv ℝ F (exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ y)).comp
        (exists_congruent_lift_of_small_coordinates ℝ γ).mulVecLin.toContinuousLinearMap) y := HasFDerivAt.comp (g := F) (f := fun x => exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ x) y
      (b.1 _ (c1 v)).differentiableAt.hasFDerivAt (exists_congruent_lift_of_small_coordinates ℝ γ).mulVecLin.toContinuousLinearMap.hasFDerivAt
    rw [e.fderiv] at this
    exact (congrArg _ (SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (mul_ad_eq_ad_mul (((canonical_heights D M).1 γ).1 u).1) a y).symm).trans this
  have A : ∀ y ∈ 𝒲, ∀ x ∈ D.X, x - y ∈ exists_product_coeff_of_bounded_degree 𝒲 → x ∈ 𝒲 := fun y m x u v => by
    obtain ⟨Y, a, -, rfl⟩ := fib_100.MatrixNorm_1.exists_adjoint_exponential (c1 m) (fun a _ b w => i a b w) (i y) u v
    exact exp_ad_mem_of_invariant hx c.1 a m
  refine (annihilator_reindex_le s i).elim (fun e => c1.antisymm fun x u => A _ ne.some_mem x u (e.ge trivial)) fun z => ?_
  exfalso
  obtain ⟨p, p0, p1, p2⟩ := proj i
  have pp : p * p = p := mulVec_injective (funext fun v => by
    have := p1 _ (p2 v)
    rw [mulVec_sub, sub_eq_zero, mulVec_mulVec] at this
    exact this.symm)
  have B : ∀ y ∈ 𝒲, ∀ x ∈ 𝒲, y + p *ᵥ (x - y) ∈ 𝒲 := fun y m x u => A x u _ (by
    obtain ⟨Z, -, -, rfl⟩ := fib_100.MatrixNorm_1.exists_adjoint_exponential (V := ⊤) (c1 m) (fun _ _ _ _ => trivial) (fun _ _ => trivial) (c1 u) trivial
    rw [fib_100.MatrixNorm_1.map_exp_sub_of_intertwines (V := ⊤) (fun _ _ => trivial) trivial (A' := ad D.L ℝ (p *ᵥ Z)) (y' := y) (fun v _ => by
      rw [p0.ad, mulVec_mulVec, mulVec_mulVec, mul_assoc, p0, ← mul_assoc, pp]) (by rw [p0.ad, mulVec_mulVec]), add_sub_cancel]
    exact exp_ad_mem _ (c1 m)) (by convert neg_mem (p2 (x - y)) using 1; abel)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → Fin D.n → Fin D.n → ℝ, ∀ k, of (δ k) = p * (exists_positive_trace_ratio (g k) - 1) := ⟨_, fun _ => rfl⟩
  have d0 : ∀ k, δ k ≠ 0 := fun k e => (h k).2.1 (sub_eq_zero.1 (mulVec_injective (funext fun v => (z _ (by
    have := p2 ((exists_positive_trace_ratio (g k) - 1) *ᵥ cartier_operator_of_perfect_field v)
    rw [mulVec_mulVec, ← hδ, e, of_zero, zero_mulVec, sub_zero] at this
    rwa [← lifted_matrix_mul_vec, show exists_positive_trace_ratio (g k - 1) = exists_positive_trace_ratio (g k) - exists_positive_trace_ratio 1 from Matrix.ext fun _ _ => Rat.cast_sub _ _, trace_ratio_one])).trans
      (zero_mulVec v).symm)))
  obtain ⟨d, d1, φ, h_measurable_11, h_loc_13142⟩ := (isCompact_sphere (0 : Fin D.n → Fin D.n → ℝ) 1).tendsto_subseq (x := fun k => ‖δ k‖⁻¹ • δ k)
    fun k => mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (d0 k))
  replace t := t.comp h_measurable_11.tendsto_atTop
  replace h_loc_13142 : Tendsto (fun k => ‖δ (φ k)‖⁻¹ • (p * (exists_positive_trace_ratio (g (φ k)) - 1))) atTop (𝓝 (of d)) :=
    Tendsto.congr (fun k => congrArg (‖δ (φ k)‖⁻¹ • ·) (hδ _)) h_loc_13142
  have valuation_bound_weighted_family := fun v : complex_coordinate_condition D.n ℝ => ((continuous_id.matrix_mulVec (continuous_const (y := v))).tendsto (of d)).comp h_loc_13142
  obtain ⟨Y, hY⟩ := exists_ad_eq_of_derivation D.mem (δ := of d) fun x => eq_sub_of_add_eq (by
    have := ((((matrix_to_derivation_polynomial D.L ℝ).continuous_of_finiteDimensional.tendsto _).comp (valuation_bound_weighted_family x)).mul t).add (h_loc_13142.const_mul (ad D.L ℝ x))
    rw [mul_one] at this
    refine tendsto_nhds_unique this ((h_loc_13142.mul_const _).congr fun k => ?_)
    simp only [Function.comp_apply, id, ← ad_eq_structure_matrix, smul_mulVec, ad_smul_of_comm_ring, ← mulVec_mulVec, p0.ad, sub_mulVec, one_mulVec, ad_sub_1,
      smul_mul_assoc, mul_smul_comm, ← smul_add]
    rw [← mul_assoc (ad D.L ℝ x), p0, mul_assoc, mul_assoc, mul_assoc, ← mul_add, sub_mul, sub_mul, mul_sub (ad D.L ℝ x),
      hom_intertwines_ad (h _).1, one_mul, mul_one, sub_add_sub_cancel])
  have m : Y ∈ exists_product_coeff_of_bounded_degree 𝒲 := mem_specialization_locus_iff.2 fun F b y v => by
    rw [← hY]
    refine matrix_abs_value_polynomial_direction (b.1 y (c1 v)).differentiableAt (c := fun k => ‖δ (φ k)‖⁻¹) (d := fun k => (p * (exists_positive_trace_ratio (g (φ k)) - 1)) *ᵥ y) ?_
      (fun k => ?_) ((valuation_bound_weighted_family y).congr fun k => smul_mulVec _ _ _)
    · simpa [Function.comp_def] using ((continuous_id.matrix_mulVec (continuous_const (y := y))).tendsto _).comp
        ((t.sub_const 1).const_mul p)
    · rw [← mulVec_mulVec, sub_mulVec, one_mulVec, b.2 _ (B y v _ ((h _).2.2 y v)), b.2 y v]
  have e : p * of d = of d := tendsto_nhds_unique (h_loc_13142.const_mul p) (h_loc_13142.congr fun k => by rw [mul_smul_comm, ← mul_assoc, pp])
  rw [hY, ← p0.ad, p1 Y m, ad_zero_2, ← hY] at e
  rw [show d = 0 from e.symm, mem_sphere_zero_iff_norm, norm_zero] at d1
  exact zero_ne_one d1

theorem eval_eq_zero_of_mapped_theta_vanishing (cn : smooth_continuity_condition_2) (conjugate_matrix_action_bound : growth_subalgebra.valued_polynomial_condition_4) (hx : RationalBoxApproximation.analytic_differential_condition_7) : minimal_prime_count_and_generator_bounds := by
  rintro D M 𝒲 τ s M0 - c ne i ⟨x, m, e⟩ o h
  obtain ⟨a, a', r, r', u, rfl⟩ := Z.PolynomialDifferentials_2.exists_matrix_transport m
  obtain ⟨C, -, -, b⟩ := (cn D).2.2.2.2
  have k : ∀ j : ℕ, D.OrderedFamilyIso D (τ ^ j) ∧ exists_positive_trace_ratio (τ ^ j) *ᵥ a *ᵥ D.y₀ = a *ᵥ D.y₀ ∧ ∀ y ∈ 𝒲, exists_positive_trace_ratio (τ ^ j) *ᵥ y ∈ 𝒲 := fun j => by
    induction j with
    | zero => rw [pow_zero, trace_ratio_one]; exact ⟨Z.Ari_100.ordered_family_iso_one, one_mulVec _, fun y v => by rwa [one_mulVec]⟩
    | succ j ih =>
      rw [pow_succ', matrix_transform_mul_1]
      exact ⟨Z.Ari_100.ordered_family_iso_mul_1 i ih.1, by rw [← mulVec_mulVec, ih.2.1]; exact e, fun y v => by
        rw [← mulVec_mulVec]; exact h ⟨_, ih.2.2 y v, rfl⟩⟩
  have u' := mul_eq_one_comm.1 u
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ j, (a' * exists_positive_trace_ratio τ * a) ^ j = a' * exists_positive_trace_ratio (τ ^ j) * a := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, trace_ratio_one, mul_one, u']
    | succ j ih => rw [pow_succ, pow_succ, ih, matrix_transform_mul_1, mul_assoc _ a, ← mul_assoc a, ← mul_assoc a, u, one_mul]; simp only [mul_assoc]
  have bounded_relation_complexity_of_section_coordinate := fun j => Z.PolynomialDifferentials_2.finite_family_condition_mul (Z.PolynomialDifferentials_2.finite_family_condition_mul r' (analytic_matrix_data.K.finite_family_of_ordered_iso (k j).1)) r
  haveI : FirstCountableTopology (transform_compatible D.n ℝ) := inferInstanceAs (FirstCountableTopology (Fin D.n → Fin D.n → ℝ))
  have submodule_size_bound : @IsCompact (transform_compatible D.n ℝ) _ (Set.univ.pi fun _ => Set.univ.pi fun _ => closedBall (0 : ℝ) (C * (1 + ‖D.y₀‖))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨ν, h_loc_2383, t⟩ := exists_positive_recurrence_sequence submodule_size_bound (mul_nonsing_inv _ (Z.PolynomialDifferentials_2.finite_family_condition_mul (Z.PolynomialDifferentials_2.finite_family_condition_mul r' (analytic_matrix_data.K.finite_family_of_ordered_iso i)) r).1.1) fun j => by
      have := b _ (bounded_relation_complexity_of_section_coordinate j)
      rw [← mulVec_mulVec, ← mulVec_mulVec, (k j).2.1, mulVec_mulVec, u', one_mulVec] at this
      rw [inv_pow', exists_uniform_valuation_bound_of_is_algebraic]
      exact ⟨fun p _ q _ => mem_closedBall_zero_iff.2 (this p q).1, fun p _ q _ => mem_closedBall_zero_iff.2 (this p q).2⟩
  refine invariant_domain_sequence_criterion conjugate_matrix_action_bound hx s M0 c ne (g := fun j => τ ^ ν j) (fun j => ⟨(k _).1.2.2, fun z => o (isOfFinOrder_iff_pow_eq_one.2
    ⟨_, h_loc_2383 j, z⟩), (k _).2.2⟩) ?_
  have := (t.const_mul a).mul_const a'
  rw [mul_one, u] at this
  exact this.congr fun j => by rw [exists_uniform_valuation_bound_of_is_algebraic, ← mul_assoc, ← mul_assoc, u, one_mul, mul_assoc, u, mul_one]

end finite_scale_index.indexed_polynomial_row.differential_independence_3

import P.ExistsIntegralAdjointSeparator_M59745

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.J
open Matrix Complex Filter Topology Metric Sym_100.B finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.fib_100.Ab finite_scale_index.weight_submonoid.P
open finite_scale_index.W (deriv_eval_eq_sum_linear_coeff_mul_deriv differential_anticommutes_with_action Int compatible_level_coordinates valuative_differential_condition bounded_presentation_embedding matrix_sequence_congruence AnalyticParametrization TaggedMatrixPreservation isi_100 WronskianValuationBounds SubspaceDivisorData ThetaLevelHypotheses theta_relation_ideal_1 polynomial_witness_bound aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over rational_matrix_bound_2)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.fib_100.ContinuousAnalyticMaps_1 (tendsto_diagonal_of_uniform eval_mem_weight_filtration)
open finite_scale_index.N.AnalyticDerivatives (analytic_at_subalgebra)
open MvPolynomial (eval aeval IsHomogeneous)

theorem scalar_of_preserves_annihilator {κ : Type} {P : Polynomial (MvPolynomial κ ℂ)} {k : ℕ} (h : ∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k))
    (t a : ℂ) (x : κ → ℂ) : P.eval₂ (eval (t • x)) (t ^ k * a) = t ^ (P.natDegree * k) * P.eval₂ (eval x) a := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m q => ?_
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 q))
  rw [BoundedIntegralSolution.homogeneous_ideal_vanishes_smul (h m), e, Nat.add_sub_cancel_left]
  ring

section
variable {N m : ℕ} (l : Fin m → (Fin N → ℂ) → ℂ)
def OrthogonalIdempotentDecomposition : Ideal (analytic_at_subalgebra (0 : Fin N → ℂ)) where
  carrier := {h | ∃ b : Fin m → (Fin N → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧ ∀ᶠ z in 𝓝 0, h.1 z = ∑ i, b i z * l i z}
  zero_mem' := ⟨0, fun _ => analyticAt_const, .of_forall fun _ => by simp⟩
  add_mem' := fun ⟨b, p, q⟩ ⟨b', p', q'⟩ => ⟨b + b', fun i => (p i).add (p' i), (q.and q').mono fun z e =>
    (congrArg₂ (· + ·) e.1 e.2).trans (by simp [add_mul, Finset.sum_add_distrib])⟩
  smul_mem' := fun a _ ⟨b, p, q⟩ => ⟨fun i => a.1 * b i, fun i => AnalyticAt.mul a.2 (p i), q.mono fun z e =>
    (congrArg (a.1 z * ·) e).trans (by simp [Finset.mul_sum, mul_assoc])⟩
theorem quotient_mk_eq_of_eventually_eq {f g : analytic_at_subalgebra (0 : Fin N → ℂ)} (h : ∀ᶠ z in 𝓝 0, f.1 z = g.1 z) :
    Ideal.Quotient.mkₐ ℂ (OrthogonalIdempotentDecomposition l) f = Ideal.Quotient.mkₐ ℂ (OrthogonalIdempotentDecomposition l) g :=
  Ideal.Quotient.eq.2 ⟨0, fun _ => analyticAt_const, h.mono fun z e => (sub_eq_zero.2 e).trans (by simp)⟩
theorem is_unit_mk_of_eval_ne_zero {f : analytic_at_subalgebra (0 : Fin N → ℂ)} (h : f.1 0 ≠ 0) : IsUnit (Ideal.Quotient.mkₐ ℂ (OrthogonalIdempotentDecomposition l) f) :=
  .of_mul_eq_one (Ideal.Quotient.mkₐ ℂ (OrthogonalIdempotentDecomposition l) ⟨f.1⁻¹, AnalyticAt.inv f.2 h⟩) ((map_mul _ _ _).symm.trans ((quotient_mk_eq_of_eventually_eq l (g := 1)
    (((AnalyticAt.continuousAt f.2).eventually_ne h).mono fun _ => mul_inv_cancel₀)).trans (map_one _)))
def paired_compatibility_data (z : Fin N → ℂ) : analytic_at_subalgebra (0 : Fin N → ℂ) →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ _ z).comp (analytic_at_subalgebra 0).val
theorem germ_vanishing_coordinate_expansion {κ : Type} {P : Polynomial (MvPolynomial κ ℂ)} (p : P.Monic) {u : κ → analytic_at_subalgebra (0 : Fin N → ℂ)} {T : analytic_at_subalgebra (0 : Fin N → ℂ)}
    {s : κ → ℂ} (hu : ∀ i, u i - algebraMap ℂ _ (s i) ∈ OrthogonalIdempotentDecomposition l) (t : T.1 0 = 0)
    (h : ∀ᶠ z in 𝓝 0, P.eval₂ (eval fun i => (u i).1 z) (T.1 z) = 0) : IsNilpotent (Ideal.Quotient.mkₐ ℂ (OrthogonalIdempotentDecomposition l) T) := by
  obtain ⟨r, r1, r2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (p.map (eval s)).ne_zero 0
  rw [Polynomial.C_0, sub_zero] at r1 r2
  have e := quotient_mk_eq_of_eventually_eq l (f := P.eval₂ (aeval u).toRingHom T) (g := 0) (h.mono fun z q => (Polynomial.hom_eval₂ _ _ (paired_compatibility_data z).toRingHom _).trans
    ((congrArg (P.eval₂ · _) (RingHom.ext (map_aeval_int_1 (paired_compatibility_data z) u))).trans q))
  have e' := (Polynomial.hom_eval₂ P _ (Ideal.Quotient.mkₐ ℂ (OrthogonalIdempotentDecomposition l)).toRingHom T).symm.trans (e.trans (map_zero _))
  rw [show (Ideal.Quotient.mkₐ ℂ (OrthogonalIdempotentDecomposition l)).toRingHom.comp (aeval u).toRingHom = (algebraMap ℂ _).comp (eval s) from
    RingHom.ext fun Q => (map_aeval_int_1 (Ideal.Quotient.mkₐ ℂ (OrthogonalIdempotentDecomposition l)) u Q).trans ((congrArg (aeval · Q) (funext fun i =>
      Ideal.Quotient.eq.2 (hu i))).trans (map_aeval_int_1 (Algebra.ofId ℂ _) s Q).symm), ← Polynomial.eval₂_map, ← Polynomial.aeval_def, r1,
    map_mul, Polynomial.aeval_X_pow] at e'
  refine ⟨_, (IsUnit.mul_left_eq_zero ?_).1 e'⟩
  refine (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℂ (OrthogonalIdempotentDecomposition l)) T r).symm ▸ is_unit_mk_of_eval_ne_zero l fun q => r2 (Polynomial.X_dvd_iff.2 ?_)
  rw [Polynomial.coeff_zero_eq_aeval_zero]
  exact (congrArg (Polynomial.aeval · r) t.symm).trans ((Polynomial.aeval_algHom_apply (paired_compatibility_data 0) T r).trans q)
theorem germ_linear_expansion_derivative {F : Fin N → analytic_at_subalgebra (0 : Fin N → ℂ)} {g : Matrix (Fin N) (Fin N) (analytic_at_subalgebra (0 : Fin N → ℂ))}
    (n : ∀ j, IsNilpotent (Ideal.Quotient.mkₐ ℂ (OrthogonalIdempotentDecomposition l) (F j))) (h : ∀ j, ∀ᶠ z in 𝓝 0, (F j).1 z = ∑ i, z i * (g j i).1 z)
    (d : ∀ j i, fderiv ℂ (F j).1 0 (Pi.single i 1) = (1 : transform_compatible N ℂ) j i) : ∃ μ, ∀ j, ∃ b : Fin m → (Fin N → ℂ) → ℂ,
      (∀ i, AnalyticAt ℂ (b i) 0) ∧ ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * l i z := by
  let x : Fin N → analytic_at_subalgebra (0 : Fin N → ℂ) := fun j => ⟨fun z => z j, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt 0⟩
  have symmetric_shear_conjugation : (paired_compatibility_data 0).mapMatrix g = 1 := Matrix.ext fun j i => by
    rw [← d, (EventuallyEq.fderiv_eq (h j)).trans (HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i 0).fun_mul
      (AnalyticAt.differentiableAt (g j i).2).hasFDerivAt).fderiv]
    simp [Pi.single_apply, paired_compatibility_data]
  have u := is_unit_mk_of_eval_ne_zero l (f := g.det) (((paired_compatibility_data 0).map_det g).trans_ne (by rw [symmetric_shear_conjugation, det_one]; exact one_ne_zero))
  have : ∀ j, IsNilpotent (Ideal.Quotient.mkₐ ℂ (OrthogonalIdempotentDecomposition l) (x j)) := fun j => by
    refine (u.isNilpotent_unit_mul_of_commute_iff (.all _ _)).1 ?_
    rw [← map_mul, show g.det * x j = ∑ i, g.adjugate j i * (g *ᵥ x) i from
      congrFun ((smul_mulVec _ _ _).trans (congrArg _ (one_mulVec x))).symm j |>.trans
        (congrFun ((congrArg (· *ᵥ x) (adjugate_mul g).symm).trans (mulVec_mulVec _ _ _).symm) j), map_sum]
    refine isNilpotent_sum fun i _ => ?_
    rw [map_mul, ← quotient_mk_eq_of_eventually_eq l (f := F i) (g := (g *ᵥ x) i) ((h i).mono fun z e => e.trans
      ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (map_sum (paired_compatibility_data z) (fun p => g i p * x p) _).symm))]
    exact (Commute.all _ _).isNilpotent_mul_left (n i)
  choose μ hμ using this
  obtain ⟨ν, hν⟩ := Finite.exists_le μ
  exact ⟨ν, fun j => Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow (Ideal.Quotient.mkₐ ℂ (OrthogonalIdempotentDecomposition l)) (x j) ν).trans
    (pow_eq_zero_of_le (hν j) (hμ j)))⟩
end

variable {D : IsHypersurfacePresentation} {M w : ℕ} {y : complex_coordinate_condition D.n ℝ} (c : HomogeneousConePresentation D)
theorem section_ne_zero_of_interpolation (bounded_aeval_int : absolute_value_hypothesis) {κ : Type} {s : complex_coordinate_condition D.n ℝ → κ → ℂ} (p : 0 < M) (d : 3 ∣ M) (h : ∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → Int D.X Set.univ k f s)
    (hy : y ∈ D.X) : s y ≠ 0 := fun z => by
  obtain ⟨r, θ, 𝒯, b⟩ := bounded_aeval_int D M p d
  obtain ⟨k, wt⟩ : ∃ k, RationalBoxApproximation.DifferentialHeightData D M θ k := b.full
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (b.model.ne y hy)
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h k _ (tripotent_decomposition_pow (coordinate_decomposition wt i) w)
  refine (p1.map (eval 0)).ne_zero (Polynomial.funext fun a => ?_)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (a / θ y i ^ w) wt.1
  have := scalar_of_preserves_annihilator (fun m => (p2 m).1) t (θ y i ^ w) (s y)
  rw [show P.eval₂ (eval (s y)) (θ y i ^ w) = 0 from projection_eq_of_bracket_eq_zero y hy, mul_zero, ht, z, smul_zero,
    div_mul_cancel₀ _ (pow_ne_zero w (show θ y i ≠ 0 from hi))] at this
  rw [Polynomial.eval_zero, Polynomial.eval_map]
  exact this
theorem tuple_scale_growth (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (local_congruence_of_intertwining : holds_after_finite_extension.uniform_valuative_condition) (bounded_aeval_int : absolute_value_hypothesis) (wz : fib_100.analytic_mv_polynomial_condition) (he : coordinate_decomposition_on_convex_domain) {m : ℕ} {s : complex_coordinate_condition D.n ℝ → Fin m → ℂ}
    (p : 0 < M) (d : 3 ∣ M) (wei_121 : 0 < w) (o : ∀ i, D.DifferentiablePointGerm (s · i)) (h : ∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → Int D.X Set.univ k f s) (hy : y ∈ D.X)
    {i₀ : Fin m} (n : s y i₀ ≠ 0) : ∃ μ, ∀ j, ∃ b : Fin m → (Fin c.N → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧
      ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * affine_lie_morphism_of_torsion_fixed y c (fun x => s y i₀ * s x i - s y i * s x i₀) z := by
  obtain ⟨r, θ, 𝒯, b⟩ := bounded_aeval_int D M p d
  obtain ⟨k, wt⟩ : ∃ k, RationalBoxApproximation.DifferentialHeightData D M θ k := b.full
  obtain ⟨I, hI⟩ := (wz D M _ θ 𝒯 p d b c y hy).2
  obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1⟩ := open_convex_bounded_neighborhood c hy
  have ana_103 := fun f (a : D.DifferentiablePointGerm f) => integrality_iff_valuation_le c local_congruence_of_intertwining hy (differentiable_on_of_germ c a)
  have analytic_at_of_local_condition : ∀ f, affine_lie_morphism_of_torsion_fixed y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (exists_local_polynomial_expansion c hy).2
  obtain ⟨A, hA⟩ : ∃ A, A * (of fun i => tendsto_diagonal_of_uniform c (fun x => θ x (I i)) y) = 1 := ⟨_, nonsing_inv_mul _ hI.isUnit⟩
  have arithmetic_parameter_bound_3 := fun j => tripotent_decomposition_coordinate (θ := fun x i => θ x (I i)) (fun i => coordinate_decomposition wt (I i)) A j
  have fixed_subfield : ∀ j : Fin c.N, (A *ᵥ fun i => θ y (I i)) j.succ = 0 := fun j =>
    (congrFun₂ hA j.succ 0).trans (one_apply_ne j.succ_ne_zero)
  have : ∀ j : Fin c.N, ∃ g : Fin c.N → analytic_at_subalgebra (0 : Fin c.N → ℂ), ∀ᶠ z in 𝓝 0,
      affine_lie_morphism_of_torsion_fixed y c (fun x => (A *ᵥ fun i => θ x (I i)) j.succ) z = ∑ i, z i * (g i).1 z := fun j => by
    obtain ⟨a, C, e, q⟩ := (arithmetic_parameter_bound_3 j.succ).1
    obtain ⟨g, g1, g2⟩ := he _ _ (e + 1) _ def_101 ist_100 matrix_criterion_of_valuation_reduction parameter_product_le_1 e.succ_pos (polynomial_lift_preserves_relations c hc ce hy a (C := |C|) fun x m => (q x m).trans
      (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (one_le_log_norm_discr_sum x) e.le_succ) (by positivity) (abs_nonneg C)))
    exact ⟨fun i => ⟨g i, integrality_iff_valuation_le c local_congruence_of_intertwining hy (g1 i).1⟩, (def_101.eventually_mem parameter_product_le_1).mono fun z m => by rw [g2 z m, analytic_at_of_local_condition, fixed_subfield, zero_add]⟩
  choose g hg using this
  have s0 : ∀ᶠ z in 𝓝 0, affine_lie_morphism_of_torsion_fixed y c (s · i₀) z ≠ 0 := (ana_103 _ (o i₀)).continuousAt.eventually_ne ((analytic_at_of_local_condition _).trans_ne n)
  have definable_formula_forall_of_reindex := (ana_103 _ (o i₀)).inv ((analytic_at_of_local_condition _).trans_ne n)
  let t : analytic_at_subalgebra (0 : Fin c.N → ℂ) := s y i₀ • ⟨_, definable_formula_forall_of_reindex⟩
  refine germ_linear_expansion_derivative _ (F := fun j => ⟨_, ana_103 _ (arithmetic_parameter_bound_3 j.succ).1.1⟩) (g := of g) (fun j => ?_) hg fun j i => ?_
  · obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h k _ (tripotent_decomposition_pow (arithmetic_parameter_bound_3 j.succ) w)
    have := germ_vanishing_coordinate_expansion (fun i => affine_lie_morphism_of_torsion_fixed y c fun x => s y i₀ * s x i - s y i * s x i₀) p1 (u := fun i => t * ⟨_, ana_103 _ (o i)⟩)
      (T := t ^ k * ⟨_, ana_103 _ (arithmetic_parameter_bound_3 j.succ).1.1⟩ ^ w) (s := s y) (fun i => ⟨Pi.single i (affine_lie_morphism_of_torsion_fixed y c (s · i₀))⁻¹, fun i' => by
        rcases eq_or_ne i' i with rfl | q
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne q]; exact analyticAt_const, s0.mono fun z q => by
        rw [Finset.sum_eq_single i (fun _ _ q => by rw [Pi.single_eq_of_ne q]; exact zero_mul _) (by simp), Pi.single_eq_same]
        change s y i₀ * (affine_lie_morphism_of_torsion_fixed y c (s · i₀) z)⁻¹ * affine_lie_morphism_of_torsion_fixed y c (s · i) z - s y i =
          (affine_lie_morphism_of_torsion_fixed y c (s · i₀) z)⁻¹ * (s y i₀ * affine_lie_morphism_of_torsion_fixed y c (s · i) z - s y i * affine_lie_morphism_of_torsion_fixed y c (s · i₀) z)
        field_simp⟩) (mul_eq_zero_of_right _ ((pow_eq_zero_iff wei_121.ne').2
          ((analytic_at_of_local_condition fun x => (A *ᵥ fun i => θ x (I i)) j.succ).trans (fixed_subfield j))))
      ((def_101.eventually_mem parameter_product_le_1).mono fun z m => (scalar_of_preserves_annihilator (fun m => (p2 m).1) (t.1 z)
        (affine_lie_morphism_of_torsion_fixed y c (fun x => (A *ᵥ fun i => θ x (I i)) j.succ) z ^ w) (s (c.pt (c.cd y + z)))).trans
        (mul_eq_zero_of_right _ (projection_eq_of_bracket_eq_zero _ (c.bij.1 _ m).1)))
    rw [map_mul, map_pow, map_pow] at this
    exact ((((is_unit_mk_of_eval_ne_zero _ (f := t) (mul_ne_zero n (inv_ne_zero ((analytic_at_of_local_condition (s · i₀)).trans_ne n)))).pow k).isNilpotent_unit_mul_of_commute_iff
      (.all _ _)).1 this).of_pow
  · refine Eq.trans ?_ ((congrFun₂ hA j.succ i.succ).trans (by simp [one_apply]))
    have pri_104 := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ =>
      (ana_103 _ (b.integral_of_derivation_valuation_bounds (I p)).1).differentiableAt.hasFDerivAt.const_mul (A j.succ p)
    refine (congrArg (fun l : _ →L[ℂ] ℂ => l (Pi.single i 1)) pri_104.fderiv).trans ((ContinuousLinearMap.sum_apply _ _ _).trans ?_)
    exact Finset.sum_congr rfl fun p _ => congrArg (fun l : _ →L[ℂ] ℂ => A j.succ p * l (Pi.single i 1)) (fderiv_lift_at_zero c fun x => θ x (I p))

omit c in
theorem exists_glued_residue_data (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (fr : Lie.dehomogenization_coeff_spec_1) (lv : F.CanonicalHeights_1) (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (local_congruence_of_intertwining : holds_after_finite_extension.uniform_valuative_condition)
    (matrix_lattice_of_coprime_level : finite_family_type) (commuting_span_involution_bound : complex_intermediate_field_bound.filter_topology_condition) (auxiliary_polynomial_substitution_1 : valuative_matrix_condition_2) (wz : fib_100.analytic_mv_polynomial_condition) (he : coordinate_decomposition_on_convex_domain) (bounded_aeval_int : absolute_value_hypothesis) (dg : graded_generator_separating_origin) (matrix_transform_bound_mono_1 : differentiable_germ_decomposition_criterion) : dedekind_ideal_property := fun n => by
  obtain ⟨c₁, -, H⟩ := matrix_transform_bound_mono_1 n
  refine ⟨c₁ * (2 * ((n + 1) * (4 * n + 1)) + 1), fun D _ hn _ _ M w s p d wei_121 fs h k hk y hy g mem_of_compatible_ring_lift => ?_⟩
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (section_ne_zero_of_interpolation bounded_aeval_int p d h hy)
  obtain ⟨μ, hμ⟩ := tuple_scale_growth c hc ce local_congruence_of_intertwining bounded_aeval_int wz he p d wei_121 (fun i => (fs i).1.1) h hy n0
  obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1⟩ := open_convex_bounded_neighborhood c hy
  obtain ⟨G, g1, g2, lift_compatibility_of_intertwining⟩ := dg _ _ ((4 * n + 1) * w) _ μ _ def_101 ist_100 matrix_criterion_of_valuation_reduction parameter_product_le_1 (by positivity) (fun i => by
    have f : D.OrthogonalTripotentDecomposition M w fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(intertwining_condition D).sub_mem ((intertwining_condition D).smul_mem (fs i).1 _)
      ((intertwining_condition D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := scaled_span_pow_mul_mem ch weighted_projectors_mul_inverse cn matrix_lattice_of_coprime_level commuting_span_involution_bound auxiliary_polynomial_substitution_1 p d f
    exact polynomial_lift_preserves_relations c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (one_le_log_norm_discr_sum x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := exists_polynomial_growth_bound c hy (holds_after_finite_extension.AnalyticMap_3.inv_product_pos_and_le_inv_mul_pow c hc ce fr) g1
  have mG : admissible_polynomial_family_estimate y c G ∈ intertwining_condition D := ⟨differentiable_polynomial_family c g1.1, C, _, hC⟩
  have bounded_relation_complexity_comp := (integrality_iff_valuation_le c local_congruence_of_intertwining hy g1.1).differentiableAt
  have h_loc_16586 := ((integrality_iff_valuation_le c local_congruence_of_intertwining hy (differentiable_on_of_germ c mem_of_compatible_ring_lift)).differentiableAt.fun_mul ((bounded_relation_complexity_comp.fun_pow 2).fun_inv (pow_ne_zero 2 g2))).hasFDerivAt
  generalize fderiv ℂ (fun z => affine_lie_morphism_of_torsion_fixed y c g z * (G z ^ 2)⁻¹) 0 = a at h_loc_16586
  have dA : Differentiable ℂ fun z => affine_lie_morphism_of_torsion_fixed y c g 0 * (G 0 ^ 2)⁻¹ + a z := by fun_prop
  obtain ⟨C', hC'⟩ := matrix_criterion_of_valuation_reduction.isCompact_closure.exists_bound_of_continuousOn dA.continuous.continuousOn
  replace hC' := fun x m => hC' _ (subset_closure (exists_local_polynomial_expansion c (x := x) (f := 0) m).1)
  have image_mem_of_dual_frames : admissible_polynomial_family_estimate y c (fun z => affine_lie_morphism_of_torsion_fixed y c g 0 * (G 0 ^ 2)⁻¹ + a z) ∈ intertwining_condition D :=
    ⟨differentiable_polynomial_family c dA.differentiableOn, C', 0, fun x m => (hC' x m).trans_eq (by simp)⟩
  have hA := fun z m => polynomial_lift_apply c (y := y) (G := fun z => affine_lie_morphism_of_torsion_fixed y c g 0 * (G 0 ^ 2)⁻¹ + a z) (z := z) m
  change ∀ x ∈ D.X, ‖admissible_polynomial_family_estimate y c (fun z => affine_lie_morphism_of_torsion_fixed y c g 0 * (G 0 ^ 2)⁻¹ + a z) x‖ ≤ C' at hC'
  generalize admissible_polynomial_family_estimate y c (fun z => affine_lie_morphism_of_torsion_fixed y c g 0 * (G 0 ^ 2)⁻¹ + a z) = A at image_mem_of_dual_frames hA hC'
  have mul_height_le_exp_of_log_height := mul_mem (_root_.pow_mem mG 2) image_mem_of_dual_frames
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := H D hn M ((differential_anticommutes_with_action D + 1) * ((4 * n + 1) * w) * 2) k _ (C ^ 2 * C') p d mul_height_le_exp_of_log_height.1 (fun x m => by
    rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, pow_mul, mul_right_comm, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC x m) 2) (hC' x m) (norm_nonneg _) (sq_nonneg _)) (le_trans (by
      have : differential_anticommutes_with_action D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
      rw [mul_assoc c₁]
      exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_right ((4 * n + 1) * w) this])) hk)
  have z0 : ∀ x ∈ D.X, SiegelGeometry.HomogeneousEliminationData (s x) (s y) → ∀ γ ∈ D.norm_kronecker_eq_mul M, arithmeticAction_1 γ x ≠ y → admissible_polynomial_family_estimate y c G (arithmeticAction_1 γ x) = 0 := fun x m ⟨t, _, e⟩ γ i q => by
    have m' := matrix_action_mem_of_maps_le (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level i) m
    refine lift_compatibility_of_intertwining _ (exists_local_polynomial_expansion c (f := 0) m').1 (fun z => q ?_) fun j => ?_
    · rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(exists_local_polynomial_expansion c m').2, show s (arithmeticAction_1 γ x) j = _ from (fs j).2 γ i x m, show s (arithmeticAction_1 γ x) i₀ = _ from (fs i₀).2 γ i x m, e]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  have map_zeta_ratio_inv_action : ∀ γ : D.norm_kronecker_eq_mul M, γ ≠ 1 → admissible_polynomial_family_estimate y c G (arithmeticAction_1 γ y) = 0 := fun γ q =>
    z0 y hy ⟨1, one_ne_zero, (one_smul _ _).symm⟩ γ γ.2 fun e => q (exists_embedding_transcendental_image lv d hy γ e)
  have s1 : ∀ f, ∀ x ∈ D.X, analytic_on_complex_ball.height_estimate_of_quartic_duplication D 1 k f x = f x := fun f x m => by
    rw [analytic_on_complex_ball.height_estimate_of_quartic_duplication, one_matrix_action, show local_parameter D 1 = 1 from matrix_lift_one, automorphy_factor_one cn m, one_pow, div_one]
  have analytic_at_of_local_condition : ∀ f, affine_lie_morphism_of_torsion_fixed y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (exists_local_polynomial_expansion c hy).2
  refine ⟨_, f1, f2, ?_, fun v e => ?_, fun x m q => or_iff_not_imp_right.2 fun r => ?_⟩
  · refine ((tsum_eq_single 1 fun γ q => by simp [map_zeta_ratio_inv_action γ q]).trans (s1 _ y hy)).trans ?_
    rw [Pi.mul_apply, Pi.pow_apply, ← analytic_at_of_local_condition A, hA _ parameter_product_le_1, admissible_polynomial_family_estimate, sub_self, map_zero, add_zero, analytic_at_of_local_condition]
    field_simp
  · obtain ⟨u, rfl⟩ : ∃ u, c.B *ᵥ u = v := e ▸ holds_after_finite_extension.AnalyticContinuation_1.is_unit_of_specialized_block_matrix c hc ce v
    have cont_diff_at_smul_fderiv_apply := fun γ : D.norm_kronecker_eq_mul M => fun f m => ((analytic_matrix_of_canonical_heights cn matrix_reduction_of_auxiliary_bounds lv D).2.2 γ k f (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level γ.2)).1 m
    have fd : ∀ f, D.DifferentiablePointGerm f → deriv_eval_eq_sum_linear_coeff_mul_deriv D (c.B *ᵥ u) f y = fderiv ℂ (affine_lie_morphism_of_torsion_fixed y c f) 0 u := fun f o => by rw [derivative_chart_column c o hy, fderiv_lift_at_zero]
    have transfer_definable_iff_from_distinguished_model := fun f (o : D.DifferentiablePointGerm f) => (integrality_iff_valuation_le c local_congruence_of_intertwining hy (differentiable_on_of_germ c o)).differentiableAt.hasFDerivAt
    refine ((map_ring_bifiltration_exp_mul_exp y hy _ e).unique (hasSum_single 1 fun γ q => ?_)).trans ?_
    · rw [fd _ (cont_diff_at_smul_fderiv_apply γ _ mul_height_le_exp_of_log_height).1, (((transfer_definable_iff_from_distinguished_model _ (arithmetic_pullback_mem c (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level γ.2) mG).1).pow 2).fun_mul (transfer_definable_iff_from_distinguished_model _ (cont_diff_at_smul_fderiv_apply γ _ image_mem_of_dual_frames).1)
        |>.congr_of_eventuallyEq (.of_forall fun z => mul_div_assoc _ _ _) : HasFDerivAt (affine_lie_morphism_of_torsion_fixed y c (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k (admissible_polynomial_family_estimate y c G ^ 2 * A))) _ 0).fderiv,
        analytic_at_of_local_condition, map_zeta_ratio_inv_action γ q]
      simp
    rw [fd _ (cont_diff_at_smul_fderiv_apply 1 _ mul_height_le_exp_of_log_height).1, fd _ mem_of_compatible_ring_lift, ((bounded_relation_complexity_comp.hasFDerivAt.pow 2).fun_mul h_loc_16586 |>.congr_of_eventuallyEq
      ((bounded_relation_complexity_comp.continuousAt.eventually_ne g2).mono fun z q => by field_simp) : HasFDerivAt (affine_lie_morphism_of_torsion_fixed y c g) _ 0).fderiv,
      ((bounded_relation_complexity_comp.hasFDerivAt.pow 2).fun_mul (a.hasFDerivAt.const_add (affine_lie_morphism_of_torsion_fixed y c g 0 * (G 0 ^ 2)⁻¹)) |>.congr_of_eventuallyEq
        ((def_101.eventually_mem parameter_product_le_1).mono fun z m => (s1 _ _ (c.bij.1 _ m).1).trans (congrArg₂ (· ^ 2 * ·) (polynomial_lift_apply c m) (hA z m))) :
          HasFDerivAt (affine_lie_morphism_of_torsion_fixed y c (analytic_on_complex_ball.height_estimate_of_quartic_duplication D (1 : D.norm_kronecker_eq_mul M) k (admissible_polynomial_family_estimate y c G ^ 2 * A))) _ 0).fderiv, map_zero, add_zero]
  · refine (tsum_congr fun γ => ?_).trans tsum_zero
    simp [z0 x m q γ γ.2 fun e => r ⟨γ⁻¹, inv_mem γ.2, by rw [← e, ← matrix_mul_action_eq_comp_apply, inv_mul_cancel, one_matrix_action]⟩]

end finite_scale_index.polynomial_differentiation_condition_1.J

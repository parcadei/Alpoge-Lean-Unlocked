import P.ValuationComparisonOfLinearForms_M66699
import P.SmoothContinuityCondition_M80590
import P.FixedIffComplexEigenvector_M37063

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.N.monodromy_comparison_condition
open Matrix Complex Filter Topology finite_scale_index.L
open NormedSpace (exp)
variable (D : IsHypersurfacePresentation)

scoped instance mul_mem_both : LieRing (complex_coordinate_condition D.n ℝ) where
  toAddCommGroup := Pi.addCommGroup
  bracket x y := ad D.L ℝ x *ᵥ y
  add_lie x y z := (congrArg (· *ᵥ z) (ad_add_3 x y)).trans (add_mulVec _ _ _)
  lie_add _ _ _ := mulVec_add _ _ _
  lie_self := ad_mul_vec_self_1
  leibniz_lie := exists_section_derivative_matrix
scoped instance la : LieAlgebra ℝ (complex_coordinate_condition D.n ℝ) where
  toModule := Pi.Function.module (Fin D.n) ℝ ℝ
  lie_smul _ _ _ := mulVec_smul _ _ _
def valuation_specialization_of_integral_generator : complex_coordinate_condition D.n ℝ →ₗ[ℝ] complex_coordinate_condition D.n ℝ →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ y)
  (fun _ _ _ => add_dotProduct _ _ _) (fun _ _ _ => smul_dotProduct _ _ _)
  (fun _ _ _ => by simp only [mulVec_add, dotProduct_add]) fun _ _ _ => by simp only [mulVec_smul, dotProduct_smul]
def coordinate_field_condition_matrix (y : complex_coordinate_condition D.n ℝ) : complex_coordinate_condition D.n ℝ →ₗ[ℝ] complex_coordinate_condition D.n ℝ := (affine_map_intertwines D.L y).mulVecLin
def summand_witt_lift (Z : complex_coordinate_condition D.n ℝ) : complex_coordinate_condition D.n ℝ →ₗ[ℝ] complex_coordinate_condition D.n ℝ := (exp (ad D.L ℝ Z)).mulVecLin
abbrev matrix_family_regular_at : Prop := A.BoundedArithmeticTheta (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D) (summand_witt_lift D) D.X (fun y _ e => OrthogonalCoordinateConditions D y e) fun Y => D.PeriodUniformization (I • block_mem_lie_algebra_iff Y)
def lie_representation_of_adjoint_generation (φ : ℝ →ₗ[ℚ] ℚ) : complex_coordinate_condition D.n ℝ →+ complex_coordinate_condition D.n ℝ := .mk' (fun x => cartier_operator_of_perfect_field (φ ∘ x)) fun x y => funext fun i => by simp [cartier_operator_of_perfect_field]
variable {D}
def exists_subst_hom_preserving_constant (S : Submodule ℝ (complex_coordinate_condition D.n ℝ)) : RootCorootAxioms D.n := (S.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _)

theorem residue_set_subst_hom {S : Submodule ℝ (complex_coordinate_condition D.n ℝ)} (h : A.GradedDomain (lie_representation_of_adjoint_generation D) S) : derivation_residue_set (exists_subst_hom_preserving_constant S) = S :=
  le_antisymm (mul_vec_mem_of_generators.2 fun _ => id) fun x m => mem_real_span_of_rational_duals.2 fun φ => h φ x m
theorem definable_coordinate_bounds : ∃ φ, A.ArithmeticProjectorData (lie_representation_of_adjoint_generation D) φ := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  refine ⟨φ, fun S x h => (mul_vec_mem_of_generators (U := exists_subst_hom_preserving_constant S)).2 (fun _ => id) (mem_real_span_of_rational_duals.2 h), fun φ ψ u x => ?_,
    fun ψ u => congrArg cartier_operator_of_perfect_field (funext fun i => LinearMap.congr_fun e (ψ (u i)))⟩
  show cartier_operator_of_perfect_field (φ ∘ (ad D.L ℝ (cartier_operator_of_perfect_field (ψ ∘ u)) *ᵥ x)) = ad D.L ℝ (cartier_operator_of_perfect_field (ψ ∘ u)) *ᵥ cartier_operator_of_perfect_field (φ ∘ x)
  rw [real_ad_rat, ad_rat_cast_2, linear_map_comp_rat_mul_vec]

theorem quotient_mk_eq_of_eventually_eq (y u v : complex_coordinate_condition D.n ℝ) : A.ApproximateQuadraticForm (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D y) u v = u ⬝ᵥ D.exists_exponential_summability y *ᵥ v := by
  rw [IsHypersurfacePresentation.exists_exponential_summability, neg_mulVec, dotProduct_neg, ← mulVec_mulVec]
  rfl
theorem exists_image_pair_of_cartier {y : complex_coordinate_condition D.n ℝ} (h : y ∈ homogeneous_system_of_integral_extension D.L) : A.LocalProjectiveCoordinates (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D y) where
  tr x z := (dot_killing_mul_vec_eq_trace_2 x z).trans ((trace_toLin'_eq _).symm.trans
    (congrArg _ (LinearMap.ext fun v => (mulVec_mulVec v _ _).symm)))
  sq := hom_200 h
  lie := (parabolic_lie_automorphism_affine h.1).exists_integral_commutator_expansion
  iso x z := by
    show (affine_map_intertwines D.L y *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ z = x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ affine_map_intertwines D.L y *ᵥ z
    rw [← vecMul_transpose _ x, ← dotProduct_mulVec, mulVec_mulVec, transpose_intertwining_identity h, mulVec_mulVec]
  pos x n := neg_pos.1 (((fiber_matrix_pos_def h).dotProduct_mulVec_pos n).trans_eq (quotient_mk_eq_of_eventually_eq y x x).symm)

theorem map_aeval_eq_aeval_map_of_compatible (Z x : complex_coordinate_condition D.n ℝ) : SemiconjBy ((exp (ad D.L ℝ Z)).map ofReal) (D.complex_structure_intertwine x) (D.complex_structure_intertwine (exp (ad D.L ℝ Z) *ᵥ x)) := by
  rw [IsHypersurfacePresentation.complex_structure_intertwine, IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, ad_complexification]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (map_exp_ad_eq_conj Z x)).trans
    (Matrix.map_mul (f := ofRealHom)))
theorem real_pair_transform_of_vanishing {g : transform_compatible D.n ℂ} {x y : complex_coordinate_condition D.n ℝ} (h : real_pair_transform_condition D g x y) (Z : complex_coordinate_condition D.n ℝ) :
    real_pair_transform_condition D ((exp (ad D.L ℝ Z)).map ofReal * g) x (exp (ad D.L ℝ Z) *ᵥ y) :=
  ⟨exp_ad_mem Z h.1, (fixed_iff_complex_eigenvector (mem_homogeneous_system_1 (exp_ad_mem Z h.1))).2 (by
    rw [complexify_mul_vec_1, ← mulVec_mulVec, ← mulVec_sub, mulVec_mulVec, ← (map_aeval_eq_aeval_map_of_compatible Z y).eq, ← mulVec_mulVec, (fixed_iff_complex_eigenvector (mem_homogeneous_system_1 h.1)).1 h.2,
      mulVec_smul])⟩

theorem minimal_prime_eq_ker_aeval (sp : special_locus_height_condition) {y : complex_coordinate_condition D.n ℝ} (h : y ∈ D.X) : A.CentralFixedElement (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D y) y fun _ e => OrthogonalCoordinateConditions D y e := by
  refine ⟨exists_image_pair_of_cartier (mem_homogeneous_system_1 h), affine_matrix_mul_vec_self, fun _ => adjoint_zero_of_fixed (mem_homogeneous_system_1 h), fun H m => ?_⟩
  obtain ⟨r, e, l, a, b, o, k⟩ := sp D y h H ((mem_fiber_iff (mem_homogeneous_system_1 h)).2 m)
  refine ⟨r, e, fun i => l i / 2, fun _ _ u => div_lt_div_of_pos_right (a u) two_pos, fun i => ⟨half_pos (b i).1, (b i).2⟩, o,
    ⟨fun i j => (o.adjoint_commutator_estimate i j).1, fun i j => (o.adjoint_commutator_estimate i j).2, o.com_108, fun i => (smul_lie _ _ _).trans
      ((congrArg ((-4 : ℝ) • ·) (o.sl2 i)).trans ?_)⟩, k.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  · exact (smul_smul _ _ _).trans (congrArg (· • e i) (by norm_num))
  · exact (congrArg (· • exists_integral_commutator_expansion D ℝ (e i) (exists_rational_intertwiner_of_weight_vanishing D y *ᵥ e i)) (by ring)).trans (smul_smul (l i / 2) (-4 : ℝ) _).symm

theorem eventually_analytic_orbit_relation (Z Y x y : complex_coordinate_condition D.n ℝ) (h : D.PeriodUniformization (I • block_mem_lie_algebra_iff Y) x y) : D.PeriodUniformization (I • block_mem_lie_algebra_iff (summand_witt_lift D Z Y)) (summand_witt_lift D Z x) (summand_witt_lift D Z y) := by
  have s : SemiconjBy ((exp (ad D.L ℝ Z)).map ofReal) (ad D.L ℂ (I • block_mem_lie_algebra_iff Y)) (ad D.L ℂ (I • block_mem_lie_algebra_iff (summand_witt_lift D Z Y))) := by
    rw [ad_smul_of_comm_ring, ad_smul_of_comm_ring]
    exact (map_aeval_eq_aeval_map_of_compatible Z Y).smul_right I
  have s' : SemiconjBy _ (D.e2 (I • block_mem_lie_algebra_iff Y)) (D.e2 (I • block_mem_lie_algebra_iff (summand_witt_lift D Z Y))) :=
    ((SemiconjBy.one_right _).add_right s).add_right ((s.pow_right 2).smul_right _)
  have := real_pair_transform_of_vanishing (g := D.e2 (I • block_mem_lie_algebra_iff Y)) h Z
  rw [s'.eq, real_pair_transform_condition, ← mulVec_mulVec, ← complexify_mul_vec_1 _ x] at this
  exact this

theorem mollify_support_and_fderiv (sp : special_locus_height_condition) (s2 : joint_eigenvalue_integrality_and_bound) (tr : complexity_derivative_condition) (ev : continuous_independence_condition_1) (lt : LT) : matrix_family_regular_at D where
  minimal_prime_eq_ker_aeval _ := minimal_prime_eq_ker_aeval sp
  exists_rational_intertwiner_of_weight_vanishing y v := by
    show affine_map_intertwines D.L y *ᵥ v = v + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v
    rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
  wt y h _ e o m x n k := (s2 D _ e y h o m x n k).imp_right fun a i => (a i).1
  scale_dominates_trace_sum_mul y h _ e t o := tr D _ e t y h o
  lie Z := (map_exp_ad_eq_conj Z).exists_integral_commutator_expansion
  iso Z x y := by
    show (exp (ad D.L ℝ Z) *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ exp (ad D.L ℝ Z) *ᵥ y = x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ y
    rw [← vecMul_transpose _ x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (map_exp_ad_eq_conj Z).scaled_mul_mem_filtration (exp_mul_exp_neg _)]
  mem Z _ := exp_ad_mem Z
  inv Z v := by
    show exp (ad D.L ℝ Z) *ᵥ exp (ad D.L ℝ (-Z)) *ᵥ v = v
    rw [mulVec_mulVec, ad_neg_2, exp_mul_exp_neg, one_mulVec]
  isolate_weight_component _ := (ev.1 _ _).1
  iterated_ratio_analytic_criterion _ := (ev.1 _ _).2.1
  cont _ := (ev.2 D).1.matrix_mulVec continuous_const
  eventually_analytic_orbit_relation := eventually_analytic_orbit_relation
  cl := (map_mem_valuation_subring_iff D.mem).2
  lt S h := (lt D S h).imp_left fun k y m O o => by
    obtain ⟨ε, a, b⟩ := Metric.mem_nhds_iff.1 o
    exact (k y m ε a).mono fun x ⟨Z, u, v, w⟩ => ⟨Z, u, b (mem_ball_zero_iff.2 v), w⟩

theorem dist_le_of_rare_residue_error (s2 : SiegelGeometry.paired_coordinate_locus_1) (P : matrix_transformation_group D.n) {c : ℝ} (c0 : 0 < c) : ∃ (bs : Module.Basis (Fin D.n) ℝ (complex_coordinate_condition D.n ℝ))
    (χ : complex_coordinate_condition D.n ℝ → Option (Fin D.n) → ℝ) (C : ℝ), (∀ φ x i, bs.repr x i = 0 → bs.repr (lie_representation_of_adjoint_generation D φ x) i = 0) ∧
    (∀ y, χ y none = 1) ∧ ∀ y, D.CompatibleValuationFamily P c y → ((∀ i, 0 < χ y i) ∧
      (∀ i, c * A.ApproximateQuadraticForm (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D y) (bs i) (bs i) ≤ χ y (some i)) ∧
      ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ A.ApproximateQuadraticForm (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D y) x x) ∧ ∀ v (t ν : ℝ), 0 < t →
        A.ApproximateQuadraticForm (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → A.ApproximateQuadraticForm (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D y) (bs i) v = 0) →
          ∀ i, bs.repr v i ^ 2 ≤ C * ν * t := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  obtain ⟨bs, evr_100, blm_100⟩ : ∃ bs : Module.Basis (Fin D.n) ℝ (complex_coordinate_condition D.n ℝ), (∀ x i, bs.repr x i = (exists_congruent_lift_of_small_coordinates ℝ P⁻¹ *ᵥ x) i) ∧
      ∀ i, bs i = exists_congruent_lift_of_small_coordinates ℝ P *ᵥ Pi.single i 1 := ⟨.ofEquivFun (toLin'OfInv (lift_mul_inv_and_inv_mul P).1 (lift_mul_inv_and_inv_mul P).2), fun _ _ => rfl,
    fun i => congrFun (Module.Basis.coe_ofEquivFun _) i⟩
  choose! χ hχ using fun y (h : D.CompatibleValuationFamily P c y) => h.2
  refine ⟨bs, fun y o => o.elim 1 (χ y), C, fun φ x i h => ?_, fun _ => rfl, fun y h => ?_⟩
  · have e : exists_congruent_lift_of_small_coordinates ℝ P⁻¹ = exists_positive_trace_ratio (exists_congruent_lift_of_small_coordinates ℚ P⁻¹) := Matrix.ext fun i j => (Rat.cast_intCast _).symm
    rw [evr_100, e] at h ⊢
    refine (congrFun ((lifted_matrix_mul_vec _ _).trans (congrArg cartier_operator_of_perfect_field (linear_map_comp_rat_mul_vec φ _ x).symm)) i).trans ?_
    rw [cartier_operator_of_perfect_field, Function.comp_apply, h, map_zero, Rat.cast_zero]
  have w := hχ y h
  have k : ∀ a v, A.ApproximateQuadraticForm (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D y) (exists_congruent_lift_of_small_coordinates ℝ P *ᵥ a) v = a ⬝ᵥ ((exists_congruent_lift_of_small_coordinates ℝ P)ᵀ * D.exists_exponential_summability y * exists_congruent_lift_of_small_coordinates ℝ P) *ᵥ exists_congruent_lift_of_small_coordinates ℝ P⁻¹ *ᵥ v := fun a v => by
    rw [quotient_mk_eq_of_eventually_eq, mulVec_mulVec, mul_assoc, (lift_mul_inv_and_inv_mul P).1, mul_one, ← vecMul_transpose _ a, ← dotProduct_mulVec, mulVec_mulVec]
  have shifted_commutator_sandwich_eq_zero := fun v => k (exists_congruent_lift_of_small_coordinates ℝ P⁻¹ *ᵥ v) v
  simp only [mulVec_mulVec _ (exists_congruent_lift_of_small_coordinates ℝ P), (lift_mul_inv_and_inv_mul P).1, one_mulVec] at shifted_commutator_sandwich_eq_zero
  simp only [evr_100, blm_100]
  refine ⟨⟨fun o => o.rec one_pos w.2.1, fun i => le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (le_abs_self _)) c0.le)
    (w.2.2.1 i i), fun x i => le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) ((w.2.2.2 _).trans_eq (shifted_commutator_sandwich_eq_zero x).symm)⟩,
    fun v t ν t0 a b => hC _ _ _ t ν w t0 ((shifted_commutator_sandwich_eq_zero v).ge.trans a) fun i u => ?_⟩
  · rw [k, mulVec_mulVec _ (exists_congruent_lift_of_small_coordinates ℝ P⁻¹), (lift_mul_inv_and_inv_mul P).2, one_mulVec, single_dotProduct, one_mul, mulVec_single_one]
    rfl
  · exact Finset.single_le_sum (f := fun i => χ y i * (exists_congruent_lift_of_small_coordinates ℝ P⁻¹ *ᵥ x) i ^ 2)
      (fun j _ => mul_nonneg (w.2.1 j).le (sq_nonneg _)) (Finset.mem_univ i)
  · have := b i u
    rwa [k, single_dotProduct, one_mul] at this

end finite_scale_index.N.monodromy_comparison_condition

import P.PeriodGrowthBounds_M84981
import P.TendstoOfFlatValuationTransfer_M27418
import P.ExistsNonzeroMinorAndLargerVanish_M24906
import P.WeightedIrreducibilityBounds_M35247
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.PolynomialMatrixReduction.ModularMatrixActions_1
open Matrix Complex Filter Topology PolynomialMatrixEvaluation_1 ResidueMatrices
open finite_scale_index.analytic_on_complex_ball.P (intertwining_condition valuation_subring_coordinate_criterion matrix_mul_action_eq_comp_apply one_matrix_action matrix_action_mem_of_maps_le local_parameter_action_1)
open holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)
open analytic_on_complex_ball (local_parameter)
open SiegelGeometry (HomogeneousEliminationData)
open PolynomialExpansion_8 (relation_congr_on semilinear_relation_smul elimination_of_theta_pair exists_level_multiple_for_transform)
variable {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D) (Y : PolynomialMethods.AdjointGeneratingTriple.OrthogonalMatrixSplitting D)
def abs_sum_le_of_forall_le (N : ℕ) (γ : matrix_transformation_group D.n) (x : complex_coordinate_condition D.n ℝ) (i : Fin (Y.r N)) : ℂ := analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (Y.w N) (Y.η N · i) x
def PeriodUniformization (c : RationalAndLocalMatrixData D) (N : ℕ) (B : transform_compatible (Y.r N) ℂ) (γ : matrix_transformation_group D.n) (A : transform_compatible (Y.r N) ℂ) (β : matrix_transformation_group D.n) : Prop :=
  ∀ i, K.J c (Y.w N) (fun x => (B *ᵥ abs_sum_le_of_forall_le Y N γ x) i) fun x => (A *ᵥ abs_sum_le_of_forall_le Y N β x) i
def CanonicalAnticommutationRelations (c : RationalAndLocalMatrixData D) (N : ℕ) (u : transform_compatible D.n ℤ) (A : transform_compatible (Y.r N) ℂ) (γ β : matrix_transformation_group D.n) : Prop :=
  pairing_condition_of_abs_det_le (ZMod N) u * pairing_condition_of_abs_det_le (ZMod N) γ.1 = pairing_condition_of_abs_det_le (ZMod N) β.1 * pairing_condition_of_abs_det_le (ZMod N) u ∧ PeriodUniformization K Y c N 1 γ A β
structure CompatibleLevelCorrespondences (ζ : ℂ) (c : RationalAndLocalMatrixData D) (u : ℕ → transform_compatible D.n ℤ) : Prop where
  fix : c.σ ζ = ζ
  sec_103 : K.theta_pair_condition c (Y.w 3) (Y.η 3) (Y.η 3)
  one : ConjugatePeriodLattice 3 (u 3) 1
  co : ∀ N N', 0 < N' → N ∣ N' → ConjugatePeriodLattice N (u N) (u N')
  wr : ∀ N, 0 < N → directional_polynomial_function_condition (pairing_condition_of_abs_det_le (ZMod N) (u N))
  transcendence_basis_specialization_step : ∀ N, 0 < N → 3 ∣ N → ∃ A, (∀ γ ∈ D.norm_kronecker_eq_mul 3, ∃ β ∈ D.norm_kronecker_eq_mul 3, CanonicalAnticommutationRelations K Y c N (u N) A γ β) ∧
    ∀ β ∈ D.norm_kronecker_eq_mul 3, ∃ γ ∈ D.norm_kronecker_eq_mul 3, CanonicalAnticommutationRelations K Y c N (u N) A γ β
variable {K Y} {N w : ℕ} {γ β δ γ' β' : matrix_transformation_group D.n} {x y : complex_coordinate_condition D.n ℝ} {c d : RationalAndLocalMatrixData D} {A B A' B' : transform_compatible (Y.r N) ℂ} {f g : differential_generation_condition D} {ζ : ℂ}
  {u v : ℕ → transform_compatible D.n ℤ} (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (complex_of_rooted_direction_system : theta_relations_field_condition) (jacobian_matrix_identity : analytic_continuity_condition_9) (it : analytic_differentiability_condition_5) (uniform_bound_self_adjoint_integral_matrix : analytic_on_complex_ball.analytic_matrix_hypothesis) (c2 : F.card_common_zeros_le_of_not_dvd) (is_compatible_lie_extension : 0 < N) (integral_block_form : 3 ∣ N)

include it in
theorem matrix_specialization_of_nonzero_coord (a : f ∈ D.affine_pullback_mem) (b : g ∈ D.affine_pullback_mem) (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) : ∀ x ∈ D.X, f x = g x :=
  (it D f).2.2 g _ PolynomialExpansion_8.number_field_generation_bounds_self isPreconnected_connectedComponentIn (fun y m => ⟨(it D f).1.1 a.1 y m, (it D g).1.1 b.1 y m⟩) y hy e
include jacobian_matrix_identity in
theorem PeriodUniformization.mul (h : PeriodUniformization K Y c N B γ A β) (C : transform_compatible (Y.r N) ℂ) : PeriodUniformization K Y c N (C * B) γ (C.map c.σ * A) β := fun i => by
  have : ∀ s : Finset (Fin (Y.r N)), K.J c (Y.w N) (∑ j ∈ s, C i j • fun x => (B *ᵥ abs_sum_le_of_forall_le Y N γ x) j)
      (∑ j ∈ s, c.σ (C i j) • fun x => (A *ᵥ abs_sum_le_of_forall_le Y N β x) j) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using semilinear_relation_smul jacobian_matrix_identity (h i) 0
    | insert j s n ih =>
      rw [Finset.sum_insert n, Finset.sum_insert n]
      exact (((jacobian_matrix_identity D K c).2.2.2.1 _ _ _ (h j)).2.2.2.2 _ _ _ _ ih).2 rfl
  refine relation_congr_on jacobian_matrix_identity (this Finset.univ) (fun x _ => ?_) fun x _ => ?_ <;>
  · simp only [← mulVec_mulVec, Finset.sum_apply]; rfl
include is_compatible_lie_extension integral_block_form
theorem exists_invertible_matrix_of_embeddings {F : Fin (Y.r N) → differential_generation_condition D} (h : ∀ i, D.OrthogonalTripotentDecomposition N (Y.w N) (F i)) : ∃ A : transform_compatible (Y.r N) ℂ, ∀ x ∈ D.X, ∀ i, F i x = (A *ᵥ Y.η N x) i := by
  choose P p1 p2 using fun i => (Y.bs N is_compatible_lie_extension integral_block_form).2.2.2.2.2 1 (F i) ((mul_one (Y.w N)).symm ▸ h i)
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (MvPolynomial.homogeneousSubmodule_one_eq_span_X.le (p1 i))
  exact ⟨of a, fun x m i => by rw [p2 i x m, ← ha]; simp [mulVec, dotProduct]⟩
include uniform_bound_self_adjoint_integral_matrix in
theorem exists_valuation_comparison_family (h : β ∈ D.norm_kronecker_eq_mul 3) (A : transform_compatible (Y.r N) ℂ) (i) : D.OrthogonalTripotentDecomposition N (Y.w N) fun x => (A *ᵥ abs_sum_le_of_forall_le Y N β x) i := by
  have := fun j => ((uniform_bound_self_adjoint_integral_matrix D).2.2 β _ _ (admissible_of_mem_level h)).2.1 N ((Y.bs N is_compatible_lie_extension integral_block_form).2.2.2.1 j)
  refine ⟨?_, fun γ m y hy => ?_⟩
  · have := sum_mem (S := intertwining_condition D) fun j (_ : j ∈ Finset.univ) => (intertwining_condition D).smul_mem (this j).1 (A i j)
    rwa [Finset.sum_fn] at this
  · beta_reduce
    rw [show abs_sum_le_of_forall_le Y N β (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ Y.w N • abs_sum_le_of_forall_le Y N β y from funext fun j => (this j).2 γ m y hy, mulVec_smul]; rfl
include cn
omit is_compatible_lie_extension integral_block_form in
theorem arithmetic_action_weight_formula (h : γ ∈ D.norm_kronecker_eq_mul 3) (hx : x ∈ D.X) : abs_sum_le_of_forall_le Y N (β * γ) x = (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ^ Y.w N)⁻¹ • abs_sum_le_of_forall_le Y N β (arithmeticAction_1 γ x) :=
  funext fun _ => (Ab.translate_arithmetic_action cn h hx).symm.trans (div_eq_inv_mul _ _)
omit is_compatible_lie_extension integral_block_form in
theorem transform_matrix_coordinate (h : γ ∈ D.norm_kronecker_eq_mul 3) (hx : x ∈ D.X) (i) :
    analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (Y.w N) (fun x => (A *ᵥ abs_sum_le_of_forall_le Y N β x) i) x = (A *ᵥ abs_sum_le_of_forall_le Y N (β * γ) x) i := by
  rw [arithmetic_action_weight_formula cn h hx, mulVec_smul]; exact div_eq_inv_mul _ _
theorem level_action_eval_eq (h : δ ∈ D.norm_kronecker_eq_mul N) (hx : x ∈ D.X) : abs_sum_le_of_forall_le Y N δ x = Y.η N x :=
  funext fun i => exists_level_multiple_for_transform cn ((Y.bs N is_compatible_lie_extension integral_block_form).2.2.2.1 i) h hx
theorem sum_eq_of_congruent (h : γ ∈ D.norm_kronecker_eq_mul 3) (h' : β ∈ D.norm_kronecker_eq_mul 3) (e : pairing_condition_of_abs_det_le (ZMod N) γ.1 = pairing_condition_of_abs_det_le (ZMod N) β.1) (hx : x ∈ D.X) : abs_sum_le_of_forall_le Y N γ x = abs_sum_le_of_forall_le Y N β x :=
  funext fun i => PolynomialExpansion_8.automorphic_transform_congr cn ((Y.bs N is_compatible_lie_extension integral_block_form).2.2.2.1 i) h (exists_witness_of_equiv_pullbacks (mul_mem h' (inv_mem h)) (by
    rw [Units.val_mul, map_mul, ← e, ← map_mul, Units.mul_inv, map_one])) hx
theorem algebraic_independent_of_adjoin_eq_top (h : γ ∈ D.norm_kronecker_eq_mul 3) (e : ∀ x ∈ D.X, A *ᵥ abs_sum_le_of_forall_le Y N γ x = A' *ᵥ abs_sum_le_of_forall_le Y N γ x) : A = A' := Matrix.ext fun i =>
  (Fintype.linearIndependent_iffₛ.1 (Y.bs N is_compatible_lie_extension integral_block_form).2.2.2.2.1) _ _ (funext fun x => by
    have := congrFun (congrArg ((D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ⁻¹) x ^ Y.w N)⁻¹ • ·) (e _ (matrix_action_mem_of_maps_le (admissible_of_mem_level (inv_mem h)) x.2))) i
    simp only [← mulVec_smul, ← arithmetic_action_weight_formula cn (inv_mem h) x.2, mul_inv_cancel, level_action_eval_eq cn is_compatible_lie_extension integral_block_form (one_mem _) x.2] at this
    rw [Finset.sum_apply, Finset.sum_apply]; exact this)
include c2 in
theorem coefficient_property_of_finite_expansion (h : γ ∈ D.norm_kronecker_eq_mul 3) (h' : β ∈ D.norm_kronecker_eq_mul 3) (hx : x ∈ D.X) (a : IsUnit A) (e : A *ᵥ abs_sum_le_of_forall_le Y N γ x = A *ᵥ abs_sum_le_of_forall_le Y N β x) :
    pairing_condition_of_abs_det_le (ZMod N) γ.1 = pairing_condition_of_abs_det_le (ZMod N) β.1 := by
  obtain ⟨𝒯, b, -⟩ := (Y.bs N is_compatible_lie_extension integral_block_form).2.1
  have derivation_coordinate_eq_sum := pow_ne_zero (Y.w N) (valuation_subring_coordinate_criterion cn (admissible_of_mem_level h) hx).1
  have deriv_eq_sub_base_value := pow_ne_zero (Y.w N) (valuation_subring_coordinate_criterion cn (admissible_of_mem_level h') hx).1
  obtain ⟨δ, d1, d2⟩ := (b.sep _ (matrix_action_mem_of_maps_le (admissible_of_mem_level h) hx) _ (matrix_action_mem_of_maps_le (admissible_of_mem_level h') hx)).1 ⟨_, div_ne_zero deriv_eq_sub_base_value derivation_coordinate_eq_sum, funext fun i =>
    ((div_eq_iff deriv_eq_sub_base_value).1 (congrFun (mulVec_injective_of_isUnit a e) i).symm).trans (by
      rw [abs_sum_le_of_forall_le, analytic_on_complex_ball.height_estimate_of_quartic_duplication, Pi.smul_apply, smul_eq_mul]; ring)⟩
  rw [inv_mul_eq_one.1 (exists_embedding_transcendental_image c2 (mul_mem (inv_mem h') (mul_mem (generated_le_of_subset integral_block_form d1) h)) hx (by
    rw [matrix_mul_action_eq_comp_apply, matrix_mul_action_eq_comp_apply, ← d2, Ab.inverse_action_action])), Units.val_mul, map_mul, exists_entry_sub_one_eq_mul d1, one_mul]
include jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix
omit cn in
theorem PeriodUniformization.matrix_evaluations_eq_on_domain (h : γ ∈ D.norm_kronecker_eq_mul 3) (h' : γ' ∈ D.norm_kronecker_eq_mul 3) (a : PeriodUniformization K Y c N B γ A β) (b : PeriodUniformization K Y c N B' γ' A β) :
    ∀ x ∈ D.X, B *ᵥ abs_sum_le_of_forall_le Y N γ x = B' *ᵥ abs_sum_le_of_forall_le Y N γ' x := fun x m => funext fun i =>
  matrix_specialization_of_nonzero_coord it (exists_valuation_comparison_family uniform_bound_self_adjoint_integral_matrix is_compatible_lie_extension integral_block_form h B i).1 (exists_valuation_comparison_family uniform_bound_self_adjoint_integral_matrix is_compatible_lie_extension integral_block_form h' B' i).1 c.ok.1 ((Ab.germ_relation_iff_eventually_equal K jacobian_matrix_identity (a i)).1 (b i)) x m
omit cn in
theorem PeriodUniformization.r (h : β ∈ D.norm_kronecker_eq_mul 3) (h' : β' ∈ D.norm_kronecker_eq_mul 3) (a : PeriodUniformization K Y c N B γ A β) (b : PeriodUniformization K Y c N B γ A' β') :
    ∀ x ∈ D.X, A *ᵥ abs_sum_le_of_forall_le Y N β x = A' *ᵥ abs_sum_le_of_forall_le Y N β' x := fun x m => funext fun i =>
  matrix_specialization_of_nonzero_coord it (exists_valuation_comparison_family uniform_bound_self_adjoint_integral_matrix is_compatible_lie_extension integral_block_form h A i).1 (exists_valuation_comparison_family uniform_bound_self_adjoint_integral_matrix is_compatible_lie_extension integral_block_form h' A' i).1 c.ok.2.1 ((ComplexMatrixNorms.paired_splitting_comparison jacobian_matrix_identity (a i)).1 (b i)) x m
theorem PeriodUniformization.det (h : γ ∈ D.norm_kronecker_eq_mul 3) (a : PeriodUniformization K Y c N 1 γ A β) : IsUnit A := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => by
  obtain ⟨v, v0, e⟩ := exists_vecMul_eq_zero_iff.2 z
  have b := a.mul jacobian_matrix_identity (of fun _ j => c.σ.symm (v j))
  have b' := a.mul jacobian_matrix_identity 0
  rw [show (of fun _ j => c.σ.symm (v j)).map c.σ * A = (0 : transform_compatible (Y.r N) ℂ).map c.σ * A from Matrix.ext fun i j => by
    simpa [mul_apply, vecMul, dotProduct] using congrFun e j] at b
  have := algebraic_independent_of_adjoin_eq_top cn is_compatible_lie_extension integral_block_form h (b.matrix_evaluations_eq_on_domain jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix is_compatible_lie_extension integral_block_form h h b')
  exact v0 (funext fun j => by simpa using congrFun₂ this j j))
theorem PeriodUniformization.period_uniformization_change_basis (h : β ∈ D.norm_kronecker_eq_mul 3) (a : PeriodUniformization K Y c N A γ 1 β) : IsUnit A ∧ ∀ γ β, PeriodUniformization K Y c N A γ 1 β → PeriodUniformization K Y c N 1 γ (A⁻¹.map c.σ) β := by
  obtain ⟨d, -, -, -, -, -, i⟩ := (jacobian_matrix_identity D K c).2.2.2.2.2.2.1
  have := PeriodUniformization.det (c := d) cn jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix is_compatible_lie_extension integral_block_form h fun j => (i _ _ _).1 (a j)
  exact ⟨this, fun γ β b => by simpa only [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 this), mul_one] using b.mul jacobian_matrix_identity A⁻¹⟩
omit it uniform_bound_self_adjoint_integral_matrix in
theorem CanonicalAnticommutationRelations.tendsto_of_flat_valuation_transfer {u} (w : IsUnit (pairing_condition_of_abs_det_le (ZMod N) u)) (h : β ∈ D.norm_kronecker_eq_mul 3) (a : CanonicalAnticommutationRelations K Y c N u A 1 β) : PeriodUniformization K Y c N 1 1 A 1 := fun i =>
  relation_congr_on jacobian_matrix_identity (a.2 i) (fun _ _ => rfl) fun x m => by
    rw [sum_eq_of_congruent cn is_compatible_lie_extension integral_block_form h (one_mem _) (w.mul_right_cancel (by rw [← a.1, Units.val_one, map_one, mul_one, one_mul])) m]
omit is_compatible_lie_extension integral_block_form

theorem CompatibleLevelCorrespondences.exi_104 (h : CompatibleLevelCorrespondences K Y ζ c u) : ∃ d v, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ CompatibleLevelCorrespondences K Y ζ d v ∧
    ∀ N, 0 < N → pairing_condition_of_abs_det_le (ZMod N) (v N) * pairing_condition_of_abs_det_le (ZMod N) (u N) = 1 := by
  obtain ⟨d, d1, d2, d3, -, -, i⟩ := (jacobian_matrix_identity D K c).2.2.2.2.2.2.1
  obtain ⟨v, wed_100⟩ : ∃ v : ℕ → transform_compatible D.n ℤ, ∀ N, pairing_condition_of_abs_det_le (ZMod N) (v N) = (pairing_condition_of_abs_det_le (ZMod N) (u N))⁻¹ :=
    ⟨fun N => (pairing_condition_of_abs_det_le (ZMod N) (u N))⁻¹.map (Function.surjInv ZMod.intCast_surjective), fun N => Matrix.ext fun _ _ => Function.surjInv_eq _ _⟩
  have e : ∀ N, 0 < N → pairing_condition_of_abs_det_le (ZMod N) (v N) * pairing_condition_of_abs_det_le (ZMod N) (u N) = 1 := fun N a => by rw [wed_100, nonsing_inv_mul _ (h.wr N a).1.1]
  refine ⟨d, v, d1, d2, d3, ⟨d1 ▸ c.σ.symm_apply_eq.2 h.fix.symm, fun j => (i _ _ _).1 (h.sec_103 j), conjugate_period_lattice_iff_local.2 (by
    rw [wed_100, conjugate_period_lattice_iff_local.1 h.one, map_one, inv_one]), fun N N' a b => conjugate_period_lattice_iff_local.2 (by
      rw [wed_100, conjugate_period_lattice_iff_local.1 (h.co N N' a b)]
      exact inv_eq_left_inv ((map_mul _ _ _).symm.trans ((exists_prime_le_of_derivative_det_not_mem b ((map_mul _ _ _).trans ((e N' a).trans (map_one _).symm))).trans
        (map_one _)))), fun N a => wed_100 N ▸ (h.wr N a).exi_104, fun N a b => ?_⟩, e⟩
  obtain ⟨A, l1, exists_square_decomposition_of_quartic⟩ := h.transcendence_basis_specialization_step N a b
  have k : ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ β, CanonicalAnticommutationRelations K Y c N (u N) A γ β → CanonicalAnticommutationRelations K Y d N (v N) (A⁻¹.map d.σ) β γ := fun γ m β r =>
    have t : PeriodUniformization K Y d N A β 1 γ := fun j => (i _ _ _).1 (r.2 j)
    ⟨(is_unit_of_product_field_automorphism (h.wr N a).1).mul_right_cancel (by rw [mul_assoc, ← r.1, ← mul_assoc, mul_assoc _ (pairing_condition_of_abs_det_le (ZMod N) (v N)), e N a, one_mul, mul_one]),
      (t.period_uniformization_change_basis cn jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix a b m).2 _ _ t⟩
  exact ⟨_, fun β m => (exists_square_decomposition_of_quartic β m).imp fun γ r => ⟨r.1, k γ r.1 β r.2⟩, fun γ m => (l1 γ m).imp fun β r => ⟨r.1, k γ m β r.2⟩⟩
omit cn it uniform_bound_self_adjoint_integral_matrix in
theorem CompatibleLevelCorrespondences.mul (h : CompatibleLevelCorrespondences K Y ζ c u) (h' : CompatibleLevelCorrespondences K Y ζ d v) (e : d.y = c.y') : ∃ b, b.σ = c.σ.trans d.σ ∧ b.y = c.y ∧ b.y' = d.y' ∧
    CompatibleLevelCorrespondences K Y ζ b fun N => v N * u N := by
  obtain ⟨b, evr_100, blm_100, def_100, -, -, -, i⟩ := (jacobian_matrix_identity D K c).2.2.2.2.2.2.2.1 d e
  refine ⟨b, evr_100, blm_100, def_100, by rw [evr_100, RingEquiv.trans_apply, h.fix, h'.fix], fun j => i _ _ _ _ (h.sec_103 j) (h'.sec_103 j), conjugate_period_lattice_iff_local.2 (by
    rw [map_mul, conjugate_period_lattice_iff_local.1 h.one, conjugate_period_lattice_iff_local.1 h'.one, ← map_mul, mul_one]), fun N N' a b => conjugate_period_lattice_iff_local.2 (by
      rw [map_mul, map_mul, conjugate_period_lattice_iff_local.1 (h.co N N' a b), conjugate_period_lattice_iff_local.1 (h'.co N N' a b)]), fun N a => by
      rw [map_mul]; exact (h'.wr N a).mul (h.wr N a), fun N a n => ?_⟩
  obtain ⟨A, l1, exists_square_decomposition_of_quartic⟩ := h.transcendence_basis_specialization_step N a n
  obtain ⟨A', m1, dot_product_singleton_words⟩ := h'.transcendence_basis_specialization_step N a n
  have k : ∀ γ β δ, CanonicalAnticommutationRelations K Y c N (u N) A γ β → CanonicalAnticommutationRelations K Y d N (v N) A' β δ → CanonicalAnticommutationRelations K Y b N (v N * u N) (A.map d.σ * A') γ δ := fun γ β δ r s =>
    ⟨by rw [map_mul, mul_assoc, r.1, ← mul_assoc, s.1, mul_assoc], fun j => i _ _ _ _ (r.2 j) (by
      have := s.2.mul jacobian_matrix_identity A j
      rwa [mul_one] at this)⟩
  exact ⟨_, fun γ m => (l1 γ m).elim fun β r => (m1 β r.1).imp fun δ s => ⟨s.1, k _ _ _ r.2 s.2⟩,
    fun δ m => (dot_product_singleton_words δ m).elim fun β s => (exists_square_decomposition_of_quartic β s.1).imp fun γ r => ⟨r.1, k _ _ _ r.2 s.2⟩⟩
include complex_of_rooted_direction_system in
theorem mk_one (el : orthogonal_splitting_polynomial_estimate) (c : RationalAndLocalMatrixData D) (h : δ ∈ D.norm_kronecker_eq_mul 3) (hy : y ∈ D.X) (e : ∀ N, 0 < N → ConjugatePeriodLattice N (u N) δ.1) :
    ∃ d : RationalAndLocalMatrixData D, d.σ = .refl ℂ ∧ d.y = y ∧ d.y' = arithmeticAction_1 δ y ∧ CompatibleLevelCorrespondences K Y ζ d u := by
  obtain ⟨d, d1, d2, d3, -, -, analytic_complexity_bound⟩ := ComplexMatrixNorms.tendsto_of_flat_valuation_transfer (K := K) jacobian_matrix_identity c (local_parameter_action_1 (admissible_of_mem_level h)).1 hy ((local_parameter_action_1 (admissible_of_mem_level h)).2.2 y hy)
  have j : ∀ w, ∀ f ∈ D.affine_pullback_mem, ∀ g, (∀ x ∈ D.X, g x = analytic_on_complex_ball.height_estimate_of_quartic_duplication D δ w f x) → K.J d w g f := fun w f m g k =>
    analytic_complexity_bound w f ((it D f).1.1 m.1 _ (matrix_action_mem_of_maps_le (admissible_of_mem_level h) hy)) g (eventually_nhdsWithin_of_forall fun x hx => by
      rw [k x hx, exists_homogeneous_block_restriction, Ab.local_parameter_action K complex_of_rooted_direction_system h hx, analytic_on_complex_ball.height_estimate_of_quartic_duplication])
  have b := (Y.bs 3 three_pos dvd_rfl).2.2.2.1
  refine ⟨d, d1, d2, d3, d1 ▸ rfl, fun i => j _ _ (b i).1 _ fun x m => (exists_level_multiple_for_transform cn (b i) h m).symm,
    conjugate_period_lattice_iff_local.2 ((conjugate_period_lattice_iff_local.1 (e 3 three_pos)).trans ((exists_entry_sub_one_eq_mul h).trans (map_one _).symm)), fun N N' a b => conjugate_period_lattice_iff_local.2
      ((conjugate_period_lattice_iff_local.1 (e N (Nat.pos_of_dvd_of_pos b a))).trans (exists_prime_le_of_derivative_det_not_mem b (conjugate_period_lattice_iff_local.1 (e N' a))).symm),
    fun N a => conjugate_period_lattice_iff_local.1 (e N a) ▸ differential_condition_of_level_mem el h, fun N a n => ?_⟩
  obtain ⟨A, hA⟩ := exists_invertible_matrix_of_embeddings a n (exists_valuation_comparison_family (Y := Y) uniform_bound_self_adjoint_integral_matrix a n (inv_mem h) 1)
  have k : ∀ β ∈ D.norm_kronecker_eq_mul 3, CanonicalAnticommutationRelations K Y d N (u N) A (δ⁻¹ * (β * δ)) β := fun β m => ⟨by
    rw [conjugate_period_lattice_iff_local.1 (e N a), ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel_left, Units.val_mul], fun i =>
      j _ _ (exists_valuation_comparison_family uniform_bound_self_adjoint_integral_matrix a n m A i).1 _ fun x hx => by
        have q := matrix_action_mem_of_maps_le (admissible_of_mem_level (mul_mem m h)) hx
        rw [transform_matrix_coordinate cn h hx, arithmetic_action_weight_formula cn (mul_mem m h) hx, mulVec_smul, funext (hA _ q), ← level_action_eval_eq cn a n (one_mem _) q, ← mulVec_smul,
          ← arithmetic_action_weight_formula cn (mul_mem m h) hx, one_mul]⟩
  refine ⟨A, fun γ m => ⟨_, mul_mem (mul_mem h m) (inv_mem h), ?_⟩, fun β m => ⟨_, mul_mem (inv_mem h) (mul_mem m h), k β m⟩⟩
  have := k _ (mul_mem (mul_mem h m) (inv_mem h))
  rwa [inv_mul_cancel_right, inv_mul_cancel_left] at this

end finite_scale_index.analytic_matrix_data.PolynomialMatrixReduction.ModularMatrixActions_1

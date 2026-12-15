import P.IterateGrowthBounds_M41225
import P.AutomorphyFactorAction_M72960
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.ComplexMatrixNorms
open Matrix Complex Filter Topology finite_scale_index.L PolynomialMatrixEvaluation_1
open analytic_on_complex_ball (differential_height_family_condition)
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} {k w : ℕ} {f f' φ : differential_generation_condition D} {c d : RationalAndLocalMatrixData D} {g : transform_compatible D.n ℝ} {u m : transform_compatible D.n ℂ} {x y z : complex_coordinate_condition D.n ℝ}
  (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (complex_of_rooted_direction_system : theta_relations_field_condition) (jacobian_matrix_identity : analytic_continuity_condition_9)

theorem trdeg_of_surjective_eval_with_relation (h : y ∈ D.X) : N.real_pair_transform_condition D 1 y y := ⟨h, by rw [one_mulVec, sub_self, mulVec_zero]⟩
theorem real_pair_transform_congr {e} (he : admissible_transform D e) (h : u * e.map ofReal = m * e.map ofReal) (hx : x ∈ D.X) (t : N.real_pair_transform_condition D u x y) : N.real_pair_transform_condition D m x y := by
  have : ∀ u : transform_compatible D.n ℂ, u *ᵥ block_mem_lie_algebra_iff x = (u * e.map ofReal) *ᵥ block_mem_lie_algebra_iff x := fun u => by rw [← mulVec_mulVec, ← complexify_mul_vec_1, he.1 x hx]
  rwa [N.real_pair_transform_condition, this, ← h, ← this]
theorem product_automorphism_of_real_matrix (a : differential_height_family_condition D g) : N.ProductFieldAutomorphism D (g.map ofReal) := product_field_automorphism_map_1 ofRealHom a.1
section
include weighted_projectors_mul_inverse
theorem action_iff_mul_action (hx : x ∈ D.X) (a : N.ProductFieldAutomorphism D u) (b : N.ProductFieldAutomorphism D m) (t : N.real_pair_transform_condition D u x y) : N.real_pair_transform_condition D m y z ↔ N.real_pair_transform_condition D (m * u) x z :=
  (((weighted_projectors_mul_inverse D).2.2 x hx).2.2.2 u y a t).2.1 m z b
theorem valuation_transport_cancel (hx : x ∈ D.X) (a : N.ProductFieldAutomorphism D u) (t : N.real_pair_transform_condition D u x y) : N.real_pair_transform_condition D u⁻¹ y x :=
  (action_iff_mul_action weighted_projectors_mul_inverse hx a (inv_action_action_eq_self a) t).2 (by rw [nonsing_inv_mul _ a.1]; exact trdeg_of_surjective_eval_with_relation hx)
include cn complex_of_rooted_direction_system K
theorem block_restriction_mul (hx : x ∈ D.X) (a : N.ProductFieldAutomorphism D u) (b : N.ProductFieldAutomorphism D m) (t : N.real_pair_transform_condition D u x y) (t' : N.real_pair_transform_condition D m y z) :
    exists_homogeneous_block_restriction D u w (exists_homogeneous_block_restriction D m w f) x = exists_homogeneous_block_restriction D (m * u) w f x := by
  rw [exists_homogeneous_block_restriction, exists_homogeneous_block_restriction, exists_homogeneous_block_restriction, (complex_of_rooted_direction_system D K u a x hx y t).1, (complex_of_rooted_direction_system D K m b y t.1 z t').1,
    (complex_of_rooted_direction_system D K _ (matrix_map_action_mul_1 b a) x hx z ((action_iff_mul_action weighted_projectors_mul_inverse hx a b t).1 t')).1, ((cn D).1 u a x hx y t).2.1 m, mul_pow, div_div]
end
section
include cn complex_of_rooted_direction_system K
theorem block_restriction_of_real (a : differential_height_family_condition D g) (hx : x ∈ D.X) : exists_homogeneous_block_restriction D (g.map ofReal) w f x = height_estimate_of_quartic_duplication D g w f x := by
  rw [exists_homogeneous_block_restriction, (complex_of_rooted_direction_system D K _ (product_automorphism_of_real_matrix a) x hx _ (((cn D).2.1 g a).2 x hx)).1, height_estimate_of_quartic_duplication]
theorem exists_congruent_evaluation_in_set (a : differential_height_family_condition D g) {T W} (t : IsCompact T) (exists_nonarchimedean_product_approximation : T ⊆ D.X) (o : NumberFieldGenerationBounds D W) (h : ∀ x ∈ T, g *ᵥ x ∈ W) :
    ∀ᶠ m in 𝓝 (g.map ofReal), N.ProductFieldAutomorphism D m → ∀ x ∈ T, N.real_pair_transform_condition D m x (aeval_preserves_congruence D m x) ∧ aeval_preserves_congruence D m x ∈ W :=
  (t.eventually_forall_of_forall_eventually (P := fun m x => x ∈ D.X → N.ProductFieldAutomorphism D m → N.real_pair_transform_condition D m x (aeval_preserves_congruence D m x) ∧ aeval_preserves_congruence D m x ∈ W)
    fun y hy => by
      have := (complex_of_rooted_direction_system D K _ (product_automorphism_of_real_matrix a) y (exists_nonarchimedean_product_approximation hy) _ (((cn D).2.1 g a).2 y (exists_nonarchimedean_product_approximation hy))).2.1 W (o _ (h y hy)).2
      rw [← nhdsWithin_univ, ← nhdsWithin_prod_eq, eventually_nhdsWithin_iff] at this
      exact this.mono fun _ k b => k ⟨trivial, b⟩).mono fun _ k b x hx => k x hx (exists_nonarchimedean_product_approximation hx) b
end
include complex_of_rooted_direction_system K in
theorem pair_transform_and_property (a : N.ProductFieldAutomorphism D u) (hx : x ∈ D.X) (t : N.real_pair_transform_condition D u x y) {P : complex_coordinate_condition D.n ℝ → Prop} (h : ∀ᶠ z in 𝓝[D.X] y, P z) :
    ∀ᶠ z in 𝓝[D.X] x, N.real_pair_transform_condition D u z (aeval_preserves_congruence D u z) ∧ P (aeval_preserves_congruence D u z) :=
  ((complex_of_rooted_direction_system D K u a x hx y t).2.1 _ h).curry.self_of_nhds.mono fun _ k => k a
include jacobian_matrix_identity
theorem paired_splitting_comparison (h : K.J d k f f') : K.J d k f φ ↔ f' =ᶠ[𝓝[D.X] d.y'] φ := ((jacobian_matrix_identity D K d).2.2.2.1 k f f' h).2.2.2.1 φ
theorem integral_of_derivation_valuation_bounds (h : K.J d k f f') : analytic_at_point D f' d.y' := ((jacobian_matrix_identity D K d).2.2.2.1 k f f' h).2.1
theorem tendsto_of_flat_valuation_transfer (d : RationalAndLocalMatrixData D) (a : N.ProductFieldAutomorphism D u) (hx : x ∈ D.X) (t : N.real_pair_transform_condition D u x y) : ∃ e : RationalAndLocalMatrixData D, e.σ = .refl ℂ ∧ e.y = x ∧ e.y' = y ∧ e.h = u ∧
    K.lam e = 1 ∧ ∀ w f, analytic_at_point D f y → ∀ φ, φ =ᶠ[𝓝[D.X] x] exists_homogeneous_block_restriction D u w f → K.J e w φ f := by
  obtain ⟨e, e1, rfl, rfl, rfl, integral_polynomial_hypothesis_of_aux_conditions⟩ := (jacobian_matrix_identity D K d).2.2.2.2.2.2.2.2.2 u a x hx y t
  exact ⟨e, e1, rfl, rfl, rfl, integral_polynomial_hypothesis_of_aux_conditions, fun w f h φ k => (((jacobian_matrix_identity D K e).2.2.2.2.2.2.2.2.1 e1).2 w φ f).2 ⟨h, by rwa [integral_polynomial_hypothesis_of_aux_conditions, one_pow, one_smul]⟩⟩
theorem post (d : RationalAndLocalMatrixData D) (a : N.ProductFieldAutomorphism D u) (hx : x ∈ D.X) (t : N.real_pair_transform_condition D u x d.y') : ∃ e : RationalAndLocalMatrixData D, e.σ = d.σ ∧ e.y = d.y ∧ e.y' = x ∧
    ∀ w f f', K.J d w f f' → K.J e w f (exists_homogeneous_block_restriction D u w f') := by
  obtain ⟨b, evr_100, blm_100, def_100, -, -, par_102⟩ := tendsto_of_flat_valuation_transfer (K := K) jacobian_matrix_identity d a hx t
  obtain ⟨c, c1, c2, curve_point_vanishing_of_fiber_hypotheses, -, -, integer_ring_criterion_of_saturation⟩ := (jacobian_matrix_identity D K b).2.2.2.2.2.2.1
  obtain ⟨e, e1, e2, spe_100, -, -, -, finite_prime_condition_of_max_valuation_diff⟩ := (jacobian_matrix_identity D K d).2.2.2.2.2.2.2.1 c (c2.trans def_100)
  exact ⟨e, by rw [e1, c1, evr_100]; rfl, e2, spe_100.trans (curve_point_vanishing_of_fiber_hypotheses.trans blm_100), fun w f f' h =>
    finite_prime_condition_of_max_valuation_diff w _ _ _ h ((integer_ring_criterion_of_saturation w _ _).1 (par_102 w f' (integral_of_derivation_valuation_bounds jacobian_matrix_identity h) _ .rfl))⟩
include cn complex_of_rooted_direction_system
theorem pre (d : RationalAndLocalMatrixData D) {a : transform_compatible D.n ℚ} (r : differential_height_family_condition D (exists_positive_trace_ratio a)) (hx : x ∈ D.X) (t : d.y = exists_positive_trace_ratio a *ᵥ x) : ∃ e : RationalAndLocalMatrixData D, e.σ = d.σ ∧ e.y = x ∧
    e.y' = d.y' ∧ e.h = d.h * intermediate_field_of_polynomial_hypotheses D a ∧ K.lam e = K.lam d ∧ ∀ w f f', K.J d w f f' → K.J e w (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a) w f) f' := by
  obtain ⟨b, evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩ := tendsto_of_flat_valuation_transfer (K := K) jacobian_matrix_identity d (product_automorphism_of_real_matrix r) hx (((cn D).2.1 _ r).2 x hx)
  obtain ⟨e, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, -, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq⟩ := (jacobian_matrix_identity D K b).2.2.2.2.2.2.2.1 d (t.trans def_100.symm)
  refine ⟨e, by rw [e1, evr_100]; rfl, e2.trans blm_100, spe_100, ?_, by rw [integral_polynomial_hypothesis_of_aux_conditions, auxiliary_height_bound, map_one, one_mul], fun w f f' h => eval_zero_combination_eq_sq w _ _ _
    (polynomial_matrix_data_1 w f (t ▸ ((jacobian_matrix_identity D K d).2.2.2.1 w f f' h).1) _ (eventually_nhdsWithin_of_forall fun y hy => (block_restriction_of_real (K := K) cn complex_of_rooted_direction_system r hy).symm)) h⟩
  rw [finite_prime_condition_of_max_valuation_diff, par_102]
  exact congrArg _ (Matrix.ext fun i j => (congrArg d.σ (ofReal_ratCast _)).trans ((map_ratCast _ _).trans (ofReal_ratCast _).symm))
theorem exi_200 {a : transform_compatible D.n ℚ} (r : differential_height_family_condition D (exists_positive_trace_ratio a)) (s : d.σ = c.σ) (t : d.y = exists_positive_trace_ratio a *ᵥ c.y) : N.ProductFieldAutomorphism D (d.h * intermediate_field_of_polynomial_hypotheses D a * c.h⁻¹) ∧
    N.real_pair_transform_condition D (d.h * intermediate_field_of_polynomial_hypotheses D a * c.h⁻¹) c.y' d.y' ∧ ∀ w f f' φ, K.lam d ^ w = K.lam c ^ w → K.J d w f f' →
      K.J c w (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a) w f) φ → φ =ᶠ[𝓝[D.X] c.y'] exists_homogeneous_block_restriction D (d.h * intermediate_field_of_polynomial_hypotheses D a * c.h⁻¹) w f' := by
  obtain ⟨b, evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩ := pre (K := K) cn complex_of_rooted_direction_system jacobian_matrix_identity d r c.ok.1 t
  obtain ⟨i, ist_101, ite_101, ite_102, fou_104, iterate_five_apply, iterate_six_apply⟩ := (jacobian_matrix_identity D K c).2.2.2.2.2.2.1
  obtain ⟨e, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, -, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq⟩ := (jacobian_matrix_identity D K i).2.2.2.2.2.2.2.1 b (blm_100.trans ite_102.symm)
  obtain ⟨def_101, ist_100⟩ := (jacobian_matrix_identity D K e).2.2.2.2.2.2.2.2.1 (by rw [e1, ist_101, evr_100, s]; exact c.σ.symm_trans_self)
  have matrix_criterion_of_valuation_reduction := e.ok.2.2.1
  rw [finite_prime_condition_of_max_valuation_diff, par_102, fou_104, evr_100, s, show (c.h⁻¹.map c.σ.symm).map c.σ = c.h⁻¹ from Matrix.ext fun _ _ => c.σ.apply_symm_apply _] at def_101 ist_100 matrix_criterion_of_valuation_reduction
  rw [e2, spe_100, ite_101, def_100] at def_101 ist_100
  refine ⟨matrix_criterion_of_valuation_reduction, def_101, fun w f f' φ l h h' => ?_⟩
  have := ((ist_100 w φ f').1 (eval_zero_combination_eq_sq w _ _ _ ((iterate_six_apply w _ _).1 h') (polynomial_matrix_data_1 w f f' h))).2
  rwa [integral_polynomial_hypothesis_of_aux_conditions, auxiliary_height_bound, evr_100, s, mul_pow, l, ← mul_pow, iterate_five_apply, one_pow, one_smul] at this

include weighted_projectors_mul_inverse
theorem germ_rigidity_of_local_constancy (f670928 : idempotent_component_hom) (real_matrix_estimate_1 : analytic_continuity_condition_6) (el : orthogonal_splitting_polynomial_estimate) (fx : valuation_extension_hypothesis_5) (det_pow_mul_prod_det_eq : analytic_differentiability_condition_5) (rk : etale_solution_power_invariance) (bounded_aeval_int : adjoint_dilate_cover) (blm_100 : analytic_polynomial_hypothesis_8) (sum_vanishes_iff_on_uniqueness_sets : hypersurface_action_compatibility) (ar : eventual_transformed_matrix_identity) : analytic_substitution_condition_2 := by
  intro D K k r θ B p cm
  classical
  obtain ⟨ρ, S, d, n0, T⟩ := sum_vanishes_iff_on_uniqueness_sets D K k r θ B p cm
  obtain ⟨ρ', n1, power_growth_estimate_of_le_pow⟩ := exists_between n0
  obtain ⟨o', m', exists_transformed_matrix_data, cp, -⟩ := blm_100 D p cm.1 ρ'
  obtain ⟨C, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := cp ρ power_growth_estimate_of_le_pow
  have o := (blm_100 D p cm.1 ρ).1
  have monomial_unit := (m' n1).1
  have exists_injective_matrix_extension := c2.trans curve_point_vanishing_of_fiber_hypotheses
  obtain ⟨e, he, complex_linear_part_basis, -, -⟩ := f670928 D
  have bounded_relation_complexity_of_section_coordinate : ∀ {g}, rational_transform_condition_1 D g → differential_height_family_condition D (exists_positive_trace_ratio g) := fun a => ((el D).2.1 _ a).2.1
  have tendsto_inv_pow_at_top_zero : ∀ i, FinitelyGeneratedRelAlgClosedBase D k (θ · i) := fun i => ⟨(B.2.2.1 i).1, (Set.finite_singleton fun y : D.X => θ y i).subset (by
    rintro _ ⟨γ, h, rfl⟩
    refine funext fun y => (congrArg (· / _) ((B.2.2.1 i).2 γ h y y.2)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k ?_))
    have := (analytic_matrix_data.K.automorphy_factor_action cn (analytic_matrix_data.K.lift_satisfies_family_condition cn h) y.2).1
    rwa [show (exists_congruent_lift_of_small_coordinates ℝ γ).map ofReal = analytic_on_complex_ball.local_parameter D γ from Matrix.ext fun _ _ => ofReal_intCast _] at this)⟩
  have derivation_residue_set : ∀ {w f g}, k ∣ w → FinitelyGeneratedRelAlgClosedBase D w f → rational_transform_condition_1 D g → FinitelyGeneratedRelAlgClosedBase D w (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio g) w f) := fun ⟨j, e⟩ h a => by
    subst e; exact ((rk D K k r θ B).1 j _).1 h _ a
  have hl : ∀ {w f}, k ∣ w → FinitelyGeneratedRelAlgClosedBase D w f → ∀ᶠ σ in galois_valuation_estimate, ∀ x ∈ block_diagonal_adjoint D p ρ, analytic_at_point D (S σ w f) x := fun {w f} ⟨j, e⟩ h => by
    subst e
    exact (T.all Unit (fun _ => j) (fun _ => f) fun _ => h).mono fun σ a x hx => (a x hx).elim fun c b => b.1.2.1 ▸ integral_of_derivation_valuation_bounds jacobian_matrix_identity (b.2 ())
  have ty : ∀ q ∈ block_diagonal_adjoint D p ρ', Tendsto (fun σ => (d q σ).y') galois_valuation_estimate (𝓝[D.X] q) := fun q m =>
    tendsto_nhdsWithin_iff.2 ⟨(T.exists_extension_matrix_data q (exists_injective_matrix_extension m)).2.1, .of_forall fun σ => (d q σ).ok.2.1⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : transform_compatible D.n ℚ → complex_coordinate_condition D.n ℝ → (ℂ ≃+* ℂ) → transform_compatible D.n ℂ, ∀ g q σ, (d (exists_positive_trace_ratio g *ᵥ q) σ).h * intermediate_field_of_polynomial_hypotheses D g * (d q σ).h⁻¹ = μ g q σ :=
    ⟨_, fun _ _ _ => rfl⟩
  have t0 : ∀ g, rational_transform_condition_1 D g → ∀ q ∈ block_diagonal_adjoint D p ρ', exists_positive_trace_ratio g *ᵥ q ∈ block_diagonal_adjoint D p ρ' → Tendsto (μ g q) galois_valuation_estimate (𝓝 (intermediate_field_of_polynomial_hypotheses D g)) ∧
      (∀ᶠ σ in galois_valuation_estimate, N.ProductFieldAutomorphism D (μ g q σ) ∧ N.real_pair_transform_condition D (μ g q σ) (d q σ).y' (d (exists_positive_trace_ratio g *ᵥ q) σ).y') ∧ ∀ w f, k ∣ w → FinitelyGeneratedRelAlgClosedBase D w f → ∀ᶠ σ in galois_valuation_estimate,
        S σ w (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio g) w f) =ᶠ[𝓝[D.X] (d q σ).y'] exists_homogeneous_block_restriction D (μ g q σ) w (S σ w f) := fun g a q m m₁ => by
    have A := ((T.exists_extension_matrix_data q (exists_injective_matrix_extension m)).1.and (T.exists_extension_matrix_data _ (exists_injective_matrix_extension m₁)).1).mono fun σ b => And.intro (b.2.2.2.trans b.1.2.2.symm)
      (exi_200 (K := K) cn complex_of_rooted_direction_system jacobian_matrix_identity (bounded_relation_complexity_of_section_coordinate a) (b.2.1.trans b.1.1.symm) (b.2.2.1.trans (congrArg _ b.1.2.1.symm)))
    have := ((T.exists_extension_matrix_data _ (exists_injective_matrix_extension m₁)).2.2.1.mul_const (intermediate_field_of_polynomial_hypotheses D g)).mul (MatrixIdeal_1.tendsto_inv_one (T.exists_extension_matrix_data q (exists_injective_matrix_extension m)).2.2.1)
    simp only [hμ, one_mul, mul_one] at A this
    exact ⟨this, A.mono fun σ b => ⟨b.2.1, b.2.2.1⟩, fun w f shifted_commutator_sandwich_eq_zero mul_106 => (A.and (((T.exists_extension_matrix_data _ (exists_injective_matrix_extension m₁)).2.2.2.1 w f shifted_commutator_sandwich_eq_zero mul_106).and
      ((T.exists_extension_matrix_data q (exists_injective_matrix_extension m)).2.2.2.1 w _ shifted_commutator_sandwich_eq_zero (derivation_residue_set shifted_commutator_sandwich_eq_zero mul_106 a)))).mono fun σ b => b.1.2.2.2 w f _ _ (by
        obtain ⟨j, rfl⟩ := shifted_commutator_sandwich_eq_zero; rw [pow_mul, pow_mul, b.1.1]) b.2.1 b.2.2⟩
  have t1 : ∀ g, rational_transform_condition_1 D g → exists_positive_trace_ratio g *ᵥ p ∈ block_diagonal_adjoint D p ρ' → ∀ O ∈ 𝓝[D.X] (exists_positive_trace_ratio g *ᵥ p), ∀ q ∈ block_diagonal_adjoint D p ρ', exists_positive_trace_ratio g *ᵥ q ∈ block_diagonal_adjoint D p ρ' → ∀ᶠ σ in galois_valuation_estimate,
      ∀ᶠ x in 𝓝[D.X] p, (N.real_pair_transform_condition D (μ g q σ) x (aeval_preserves_congruence D (μ g q σ) x) ∧ aeval_preserves_congruence D (μ g q σ) x ∈ O) ∧
        ∀ i, S σ k (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio g) k (θ · i)) x = exists_homogeneous_block_restriction D (μ g q σ) k (S σ k (θ · i)) x := fun g a mp O hO q m m₁ => by
    have real_imag_entry_realizations := ((cn D).2.1 _ (bounded_relation_complexity_of_section_coordinate a)).1
    have coeff_add_2 : ∀ x, (exists_positive_trace_ratio g)⁻¹ *ᵥ exists_positive_trace_ratio g *ᵥ x = x := fun x => by rw [mulVec_mulVec, nonsing_inv_mul _ (bounded_relation_complexity_of_section_coordinate a).1.1, one_mulVec]
    have le_valuation_subring_of_mem := (blm_100 D _ (real_imag_entry_realizations.2 p cm.1) ρ').1
    have pc := (bounded_aeval_int D p cm.1).2.2.1 _ (real_imag_entry_realizations.2 p cm.1) ρ'
    rw [← exists_transformed_matrix_data _ real_imag_entry_realizations] at le_valuation_subring_of_mem pc
    have h_loc_20377 : NumberFieldGenerationBounds D (block_diagonal_adjoint D p ρ' ∩ (exists_positive_trace_ratio g)⁻¹.mulVec '' block_diagonal_adjoint D p ρ') := fun x b => ⟨(o' x b.1).1, inter_mem (o' x b.1).2 (le_valuation_subring_of_mem x b.2).2⟩
    obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := t0 g a q m m₁
    filter_upwards [mem_subfield_of_algebraic_sequence, eventually_all.2 fun i => triple_sub_one_mul_eq_zero k _ dvd_rfl (tendsto_inv_pow_at_top_zero i), eventually_all.2 fun i => hl dvd_rfl (tendsto_inv_pow_at_top_zero i),
      eventually_all.2 fun i => hl dvd_rfl (derivation_residue_set dvd_rfl (tendsto_inv_pow_at_top_zero i) a), (ty q m).eventually (h_loc_20377 q ⟨m, _, m₁, coeff_add_2 q⟩).2,
      u1.eventually (exists_congruent_evaluation_in_set (K := K) cn complex_of_rooted_direction_system (bounded_relation_complexity_of_section_coordinate a) (c1.image (continuous_const.matrix_mulVec continuous_id (A := fun _ => (exists_positive_trace_ratio g)⁻¹)))
        (by rintro _ ⟨x, b, rfl⟩; exact real_imag_entry_realizations.2 x (curve_point_vanishing_of_fiber_hypotheses b).1) o (by
          rintro _ ⟨x, b, rfl⟩
          show exists_positive_trace_ratio g *ᵥ (exists_positive_trace_ratio g)⁻¹ *ᵥ x ∈ _
          rw [mulVec_mulVec, mul_nonsing_inv _ (bounded_relation_complexity_of_section_coordinate a).1.1, one_mulVec]; exact curve_point_vanishing_of_fiber_hypotheses b)),
      u1.eventually ((complex_of_rooted_direction_system D K _ (product_automorphism_of_real_matrix (bounded_relation_complexity_of_section_coordinate a)) p cm.1 _ (((cn D).2.1 _ (bounded_relation_complexity_of_section_coordinate a)).2 p cm.1)).2.1 O hO).curry] with σ v1 v2 v3 le_mul_pow_succ_of_div_le integer_height_one_prime v6 h_le_5573
    filter_upwards [h_le_5573, (h_loc_20377 p ⟨monomial_unit, _, mp, coeff_add_2 p⟩).2] with x tez_100 twm_100
    refine ⟨tez_100 v1.1, fun i => (det_pow_mul_prod_det_eq D _).2.2 _ _ h_loc_20377 pc (fun y b => ⟨le_mul_pow_succ_of_div_le i y (exists_injective_matrix_extension b.1), ?_⟩) _ integer_height_one_prime (v2 i) twm_100⟩
    have := v6 v1.1 y (Set.image_mono c2 b.2)
    exact ((complex_of_rooted_direction_system D K _ v1.1 y b.1.1 _ this.1).2.2.2 k _ (v3 i _ this.2)).1
  have t2 : ∀ g, rational_transform_condition_1 D g → ∀ q ∈ block_diagonal_adjoint D p ρ', exists_positive_trace_ratio g *ᵥ q ∈ block_diagonal_adjoint D p ρ' → exists_positive_trace_ratio g *ᵥ p ∈ block_diagonal_adjoint D p ρ' → ∀ᶠ σ in galois_valuation_estimate,
      μ g q σ * e.map ofReal = μ g p σ * e.map ofReal := fun g a q m m₁ mp => by
    obtain ⟨O, def_101, ist_100⟩ := (T.exists_extension_matrix_data _ (exists_injective_matrix_extension mp)).2.2.2.2
    filter_upwards [ist_100, t1 g a mp O def_101 q m m₁, t1 g a mp O def_101 p monomial_unit mp, (t0 g a q m m₁).2.1, (t0 g a p monomial_unit mp).2.1] with σ v1 v2 v3 le_mul_pow_succ_of_div_le integer_height_one_prime
    have := ((real_matrix_estimate_1 D e he).2.2.2 p cm.1).2 _ (matrix_map_action_mul_1 (inv_action_action_eq_self integer_height_one_prime.1) le_mul_pow_succ_of_div_le.1) (by
      filter_upwards [v2, v3, self_mem_nhdsWithin] with x tez_100 twm_100 hx
      have derivation_coordinate_eq_sum := pow_ne_zero k ((cn D).1 _ le_mul_pow_succ_of_div_le.1 x hx _ tez_100.1.1).1
      have deriv_eq_sub_base_value := pow_ne_zero k ((cn D).1 _ integer_height_one_prime.1 x hx _ twm_100.1.1).1
      refine (action_iff_mul_action weighted_projectors_mul_inverse hx le_mul_pow_succ_of_div_le.1 (inv_action_action_eq_self integer_height_one_prime.1) tez_100.1.1).1 ?_
      rw [v1 _ tez_100.1.2 _ twm_100.1.2 ⟨_, div_ne_zero deriv_eq_sub_base_value derivation_coordinate_eq_sum, funext fun i => ((div_eq_iff deriv_eq_sub_base_value).1 ((twm_100.2 i).symm.trans (tez_100.2 i))).trans (by
        rw [exists_homogeneous_block_restriction, Pi.smul_apply, smul_eq_mul]; ring)⟩]
      exact valuation_transport_cancel weighted_projectors_mul_inverse hx integer_height_one_prime.1 twm_100.1.1)
    rw [← mul_nonsing_inv_cancel_left (μ g p σ) (_ * _) integer_height_one_prime.1.1, ← mul_assoc (_⁻¹), this]
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := ar D e _ galois_valuation_estimate (fun q σ => (d q σ).h) p he cm _ (o' p monomial_unit).2 (fun _ b => b.1) (fun q m =>
    ⟨(T.exists_extension_matrix_data q (exists_injective_matrix_extension m)).2.2.1, by
      filter_upwards [(T.exists_extension_matrix_data q (exists_injective_matrix_extension m)).1, (mem_inf_of_left (mem_principal_self _) : ∀ᶠ σ in galois_valuation_estimate, ∀ z, IsAlgebraic ℚ z → σ z = z)] with σ a b
      exact ⟨(d q σ).ok.2.2.1, (real_matrix_estimate_1 D e he).2.2.1 _ fun i j => a.1.symm ▸ b _ (complex_linear_part_basis i j).algebraMap⟩⟩) (by simpa only [hμ] using t2)
  simp only [hμ] at triple_sub_one_mul_eq_zero
  have matrix_submodule_bound_combined : ∀ q ∈ block_diagonal_adjoint D p ρ', D.complex_matrix_function_condition q → ∀ᶠ σ in galois_valuation_estimate, N.real_pair_transform_condition D (u σ) q (d q σ).y' := fun q m c => by
    have e0 := (((continuous_id.matrix_mulVec continuous_const).tendsto' 1 p (one_mulVec p)).eventually
      (eventually_nhdsWithin_iff.1 (o' p monomial_unit).2)).eventually_nhds
    obtain ⟨t, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ := (((((continuous_exp_smul_1 (ad D.L ℝ q)).tendsto' 0 1 (by rw [zero_smul, NormedSpace.exp_zero])).eventually
      e0).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT one_pos)).exists
    rw [← ad_smul_of_comm_ring] at integral_base_of_positive_level
    obtain ⟨O, def_101, ist_100⟩ := fx D q c.1 t fun z => by
      have := congrArg Complex.im z
      rw [Complex.exp_ofReal_mul_I_im] at this
      exact (_root_.Real.sin_pos_of_pos_of_le_one valuation_of_lie_reduction_1.1 valuation_of_lie_reduction_1.2).ne' this
    obtain ⟨_, ⟨d1, valuation_bound_of_zero_free_polydisc⟩, δ, ⟨-, -, d2, d3, -⟩, rfl⟩ := mem_closure_iff_nhds.1 (((el D).1 q c).2.2 t) _ ((ist_100 O def_101).and integral_base_of_positive_level)
    obtain ⟨z, -, -, hz⟩ := d1 (bounded_relation_complexity_of_section_coordinate d2).1
    replace valuation_bound_of_zero_free_polydisc := valuation_bound_of_zero_free_polydisc ((bounded_relation_complexity_of_section_coordinate d2).2 p cm.1)
    have k := (t0 δ d2 q m (d3.symm ▸ m)).2.1
    rw [d3] at k
    filter_upwards [mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero δ d2 (o' _ valuation_bound_of_zero_free_polydisc).2, t2 δ d2 q m (d3.symm ▸ m) valuation_bound_of_zero_free_polydisc, k, ((MatrixIdeal_1.tendsto_inv_one u1).prodMk (ty q m)).eventually
      ((complex_of_rooted_direction_system D K 1 ⟨by simp, by simp⟩ q c.1 q (trdeg_of_surjective_eval_with_relation c.1)).2.1 O def_101)] with σ v1 v2 v3 le_mul_pow_succ_of_div_le integer_height_one_prime
    obtain ⟨tez_100, twm_100⟩ := integer_height_one_prime (inv_action_action_eq_self v1.1)
    have analytic_tensor_entry := valuation_transport_cancel weighted_projectors_mul_inverse (d q σ).ok.2.1 (inv_action_action_eq_self v1.1) tez_100
    rw [nonsing_inv_nonsing_inv _ v1.1.1] at analytic_tensor_entry
    have invariant_period_coefficient := (action_iff_mul_action weighted_projectors_mul_inverse tez_100.1 (product_automorphism_of_real_matrix (bounded_relation_complexity_of_section_coordinate d2)) v1.1 (((cn D).2.1 _ (bounded_relation_complexity_of_section_coordinate d2)).2 _ tez_100.1)).2 (real_pair_transform_congr he (by
      rw [mul_assoc, v1.2, ← mul_assoc, v3, mul_assoc, ← v1.2, ← mul_assoc]; exact v2) tez_100.1 ((action_iff_mul_action weighted_projectors_mul_inverse tez_100.1 v1.1 le_mul_pow_succ_of_div_le.1 analytic_tensor_entry).1 le_mul_pow_succ_of_div_le.2))
    have h_le_6298 := (complex_of_rooted_direction_system D K _ (inv_action_action_eq_self v1.1) _ (d q σ).ok.2.1 _ (valuation_transport_cancel weighted_projectors_mul_inverse ((bounded_relation_complexity_of_section_coordinate d2).2 _ tez_100.1) v1.1 invariant_period_coefficient)).1
    rwa [(hz _ twm_100 h_le_6298.symm).trans (hz q (mem_of_mem_nhdsWithin c.1 def_101) d3).symm] at analytic_tensor_entry
  have transform_germ_index : ∀ᶠ σ in galois_valuation_estimate, ∀ x ∈ block_diagonal_adjoint D p ρ', N.real_pair_transform_condition D (u σ) x (aeval_preserves_congruence D (u σ) x) ∧ aeval_preserves_congruence D (u σ) x ∈ block_diagonal_adjoint D p ρ := by
    have := exists_congruent_evaluation_in_set (K := K) (g := 1) cn complex_of_rooted_direction_system ⟨⟨by simp, by simp⟩, by simp⟩ c1 (fun _ b => (curve_point_vanishing_of_fiber_hypotheses b).1) o fun x b => (one_mulVec x).symm ▸ curve_point_vanishing_of_fiber_hypotheses b
    rw [Matrix.map_one _ ofReal_zero ofReal_one] at this
    exact ((u1.eventually this).and mem_subfield_of_algebraic_sequence).mono fun σ b x hx => b.1 b.2.1 x (c2 hx)
  have integral_base_of_positive_level : ∀ g, rational_transform_condition_1 D g → exists_positive_trace_ratio g *ᵥ p ∈ block_diagonal_adjoint D p ρ' → ∀ w f, k ∣ w → FinitelyGeneratedRelAlgClosedBase D w f → ∀ᶠ σ in galois_valuation_estimate, ∀ c : RationalAndLocalMatrixData D, c.y' = p →
      (∀ w f f', K.J (d p σ) w f f' → K.J c w f (exists_homogeneous_block_restriction D (u σ) w f')) →
      K.J c w (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio g) w f) (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio g) w (exists_homogeneous_block_restriction D (u σ) w (S σ w f))) := fun g a m w f shifted_commutator_sandwich_eq_zero mul_106 => by
    filter_upwards [mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero g a (o' _ m).2, transform_germ_index, matrix_submodule_bound_combined p monomial_unit cm, (t0 g a p monomial_unit m).2.1, (t0 g a p monomial_unit m).2.2 w f shifted_commutator_sandwich_eq_zero mul_106,
      (T.exists_extension_matrix_data p (exists_injective_matrix_extension monomial_unit)).2.2.2.1 w _ shifted_commutator_sandwich_eq_zero (derivation_residue_set shifted_commutator_sandwich_eq_zero mul_106 a)] with σ v1 v2 v3 le_mul_pow_succ_of_div_le integer_height_one_prime v6 h_le_5573 c c1 c2
    rw [paired_splitting_comparison jacobian_matrix_identity (c2 _ _ _ h_le_5573), c1]
    filter_upwards [pair_transform_and_property (K := K) complex_of_rooted_direction_system v1.1 cm.1 le_mul_pow_succ_of_div_le (v6.and (pair_transform_and_property (K := K) complex_of_rooted_direction_system integer_height_one_prime.1 le_mul_pow_succ_of_div_le.1 integer_height_one_prime.2 (.of_forall fun _ => trivial))),
      ((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin (bounded_relation_complexity_of_section_coordinate a).2).eventually (o' _ m).2,
      self_mem_nhdsWithin] with x tez_100 twm_100 hx
    have := ((real_matrix_estimate_1 D e he).2.2.2 x hx).1 _ _ v2
    rw [← block_restriction_of_real (K := K) cn complex_of_rooted_direction_system (bounded_relation_complexity_of_section_coordinate a) hx, block_restriction_mul (K := K) cn weighted_projectors_mul_inverse complex_of_rooted_direction_system hx (product_automorphism_of_real_matrix (bounded_relation_complexity_of_section_coordinate a)) v1.1 (((cn D).2.1 _ (bounded_relation_complexity_of_section_coordinate a)).2 x hx) (v3 _ twm_100).1, exists_homogeneous_block_restriction,
      tez_100.2.1, ← exists_homogeneous_block_restriction, block_restriction_mul (K := K) cn weighted_projectors_mul_inverse complex_of_rooted_direction_system hx v1.1 integer_height_one_prime.1 tez_100.1 tez_100.2.2.1, exists_homogeneous_block_restriction, exists_homogeneous_block_restriction, this.1, this.2]
    rfl
  refine ⟨_, (o' p monomial_unit).2, fun ι _ j f 𝒢 hf fg hg Q le_pow_of_exponent_le projective_realization_bound hq => ?_⟩
  have iq : ∀ q ∈ insert p Q, q ∈ block_diagonal_adjoint D p ρ' ∧ D.complex_matrix_function_condition q := Set.forall_mem_insert.2 ⟨⟨monomial_unit, cm⟩, fun q b => ⟨le_pow_of_exponent_le b, hq q b⟩⟩
  filter_upwards [mem_subfield_of_algebraic_sequence, transform_germ_index, T.all ι j f hf, (eventually_all_finite (projective_realization_bound.insert p)).2 fun q b => ((matrix_submodule_bound_combined q (iq q b).1 (iq q b).2).and
      (T.exists_extension_matrix_data q (exists_injective_matrix_extension (iq q b).1)).1).and ((eventually_all.2 fun i => (T.exists_extension_matrix_data q (exists_injective_matrix_extension (iq q b).1)).2.2.2.1 k _ dvd_rfl (tendsto_inv_pow_at_top_zero i)).and
        (eventually_all.2 fun i => (T.exists_extension_matrix_data q (exists_injective_matrix_extension (iq q b).1)).2.2.2.1 _ _ (dvd_mul_right k _) (hf i))),
    (eventually_all_finite fg).2 fun g b => (eventually_all.2 fun i => integral_base_of_positive_level g (hg g b).1 (hg g b).2 k _ dvd_rfl (tendsto_inv_pow_at_top_zero i)).and
      (eventually_all.2 fun i => integral_base_of_positive_level g (hg g b).1 (hg g b).2 _ _ (dvd_mul_right k _) (hf i))] with σ v1 v2 v3 le_mul_pow_succ_of_div_le integer_height_one_prime
  refine ⟨fun y i => exists_homogeneous_block_restriction D (u σ) k (S σ k (θ · i)) y, fun i => exists_homogeneous_block_restriction D (u σ) (k * j i) (S σ (k * j i) (f i)), fun x hx => ?_⟩
  by_cases b : x ∈ insert p Q
  · obtain ⟨⟨tez_100, twm_100, analytic_tensor_entry, -⟩, invariant_period_coefficient, h_le_6298⟩ := le_mul_pow_succ_of_div_le x b
    obtain ⟨c, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := post (K := K) jacobian_matrix_identity (d x σ) v1.1 hx.1 tez_100
    refine ⟨c, ⟨shifted_commutator_sandwich_eq_zero.trans twm_100, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, fun i => scaled_product_le_scaled_sq _ _ _ (invariant_period_coefficient i)⟩, fun _ => mul_106.trans analytic_tensor_entry, fun i => scaled_product_le_scaled_sq _ _ _ (h_le_6298 i), ?_⟩
    rintro rfl g a
    exact ⟨fun i => (integer_height_one_prime g a).1 i c ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq, fun i => (integer_height_one_prime g a).2 i c ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq⟩
  · obtain ⟨a, ⟨a1, a2, a3⟩, le_one_sub_inv_mul⟩ := v3 _ (v2 x hx).2
    obtain ⟨c, c1, -, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := post (K := K) jacobian_matrix_identity a v1.1 hx.1 (a2.symm ▸ (v2 x hx).1)
    exact ⟨c, ⟨c1.trans a1, curve_point_vanishing_of_fiber_hypotheses, fun i => integer_ring_criterion_of_saturation _ _ _ (a3 i)⟩, fun z => absurd (.inr z) b, fun i => integer_ring_criterion_of_saturation _ _ _ (le_one_sub_inv_mul i),
      fun z => absurd (.inl z) b⟩

end finite_scale_index.analytic_matrix_data.ComplexMatrixNorms

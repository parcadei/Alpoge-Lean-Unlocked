import P.PolynomialAtlasHypotheses_M79934
import P.OneMatrixAction_M12715

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
namespace finite_scale_index.valuation_matrix_subring.MatrixValuationEstimates
open Matrix Filter Topology Complex auxiliary_polynomial_data_condition
open analytic_matrix_data (ScaledLaurentMonomialData analytic_at_point exists_homogeneous_block_restriction)
open analytic_on_complex_ball (differential_height_family_condition)
open analytic_on_complex_ball.P (mem_of_eq_on_domain)
variable {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D) (h : IrreducibleChartCriterion) {g : transform_compatible D.n ℝ} {f : complex_coordinate_condition D.n ℝ → ℂ} {y : complex_coordinate_condition D.n ℝ}

theorem product_automorphism_of_real_1 (a : differential_height_family_condition D g) : N.ProductFieldAutomorphism D (g.map ofReal) := ⟨ofRealHom.map_det g ▸ a.1.1.map ofRealHom, fun y => by
  rw [pi_eq_sum_univ' y, mulVec_sum, L.ad_sum_1, L.ad_sum_1, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg ofRealHom.mapMatrix (a.1.2 (Pi.single i 1))
  rw [map_mul, map_mul] at this
  rw [mulVec_smul, L.ad_smul_of_comm_ring, L.ad_smul_of_comm_ring, mul_smul_comm, smul_mul_assoc, show (Pi.single i 1 : complex_coordinate_condition D.n ℂ) = block_mem_lie_algebra_iff (Pi.single i 1) from
    funext fun k => by by_cases c : k = i <;> simp [block_mem_lie_algebra_iff, c], ← L.complexify_mul_vec_1, L.ad_complexification, L.ad_complexification]
  exact congrArg _ this⟩
section
include K h
theorem weight_zero_restriction_apply (a : differential_height_family_condition D g) (f : complex_coordinate_condition D.n ℝ → ℂ) (hy : y ∈ D.X) : exists_homogeneous_block_restriction D (g.map ofReal) 0 f y = f (g *ᵥ y) := by
  rw [exists_homogeneous_block_restriction, pow_zero, div_one, (h.complex_of_rooted_direction_system D K _ (product_automorphism_of_real_1 a) y hy _ (((h.cn D).2.1 g a).2 y hy)).1]
theorem complex_of_rooted_direction_system (a : differential_height_family_condition D g) (m : f ∈ D.affine_pullback_mem) (hy : y ∈ D.X) : analytic_at_point D (exists_homogeneous_block_restriction D (g.map ofReal) 0 f) y ∧
    ∀ x, K.scaled_product_le 0 x (exists_homogeneous_block_restriction D (g.map ofReal) 0 f) y = exists_homogeneous_block_restriction D (g.map ofReal) 0 (K.scaled_product_le 0 (g.map ofReal *ᵥ x) f) y :=
  (h.complex_of_rooted_direction_system D K _ (product_automorphism_of_real_1 a) y hy _ (((h.cn D).2.1 g a).2 y hy)).2.2.2 0 f (integral_of_derivation_valuation_bounds h m (a.2 y hy))
theorem affine_pullback_mem_of_differentiable (a : differential_height_family_condition D g) (m : f ∈ D.affine_pullback_mem) : exists_homogeneous_block_restriction D (g.map ofReal) 0 f ∈ D.affine_pullback_mem := by
  obtain ⟨C, k, b⟩ := m.2
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(h.it D _).1.2 fun y hy => (complex_of_rooted_direction_system K h a m hy).1, |C| * (1 + A) ^ k, k, fun y hy => ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [weight_zero_restriction_apply K h a f hy, mul_assoc, ← mul_pow]
  exact (b _ (a.2 _ hy)).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k)
    (by positivity) (abs_nonneg C))
theorem lift_action_apply (a : differential_height_family_condition D g) (F : R D) (p : D.X) : exists_homogeneous_block_restriction D (g.map ofReal) 0 (lift F) p.1 = F.1 ⟨_, a.2 _ p.2⟩ :=
  (weight_zero_restriction_apply K h a _ p.2).trans (pow_mul_mod_by_monic F ⟨_, a.2 _ p.2⟩)
end
def det_rename_update_eq_update_row (a : differential_height_family_condition D g) : R D →ₐ[ℂ] R D where
  toFun F := ⟨fun p => F.1 ⟨_, a.2 _ p.2⟩, (mem_place_ring_iff D).2 ⟨_, affine_pullback_mem_of_differentiable K h a (lift_differential_mem_of_stable F), funext (lift_action_apply K h a F)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
def valuation_bound_polynomial_eval (a : differential_height_family_condition D g) : R D ≃ₐ[ℂ] R D := .ofAlgHom (det_rename_update_eq_update_row K h a) (det_rename_update_eq_update_row K h ((h.cn D).2.1 g a).1)
  (AlgHom.ext fun F => function_ext fun p => congrArg F.1 (Subtype.ext ((mulVec_mulVec _ _ _).trans (by
    rw [nonsing_inv_mul _ a.1.1, one_mulVec]))))
  (AlgHom.ext fun F => function_ext fun p => congrArg F.1 (Subtype.ext ((mulVec_mulVec _ _ _).trans (by
    rw [mul_nonsing_inv _ a.1.1, one_mulVec]))))
theorem cartan_action_equivariant (a : differential_height_family_condition D g) (x : complex_coordinate_condition D.n ℂ) (F : R D) : cartan_type_d_apply K h x (valuation_bound_polynomial_eval K h a F) = valuation_bound_polynomial_eval K h a (cartan_type_d_apply K h (g.map ofReal *ᵥ x) F) :=
  function_ext fun p => (chart_derivative_eq_fderiv h x _ (affine_pullback_mem_of_differentiable K h a (lift_differential_mem_of_stable F)) (lift_action_apply K h a F) p).trans ((chart_derivative_formula_1 (affine_pullback_mem_of_differentiable K h a (lift_differential_mem_of_stable F)) x p.2).symm.trans
    (((complex_of_rooted_direction_system K h a (lift_differential_mem_of_stable F) p.2).2 x).trans (weight_zero_restriction_apply K h a _ p.2)))
include h in
theorem coordinate_action_basis (w : Fin K.N → ℂ) (y : complex_coordinate_condition D.n ℝ) : W K (K.B *ᵥ w) y = w := congrArg Prod.snd (((h.complex_differentiable_iff_antilinear_zero D K).2.1 (1, K.cd y)).2 w)
def complex_vector_action {A : Type} [CommRing A] [Algebra ℂ A] (x : complex_coordinate_condition D.n ℂ) (v : Fin K.N → A) : Fin K.N → A :=
  K.A.map (algebraMap ℂ A) *ᵥ ((1 - ad D.L A (K.B.map (algebraMap ℂ A) *ᵥ v) +
    algebraMap ℂ A 2⁻¹ • ad D.L A (K.B.map (algebraMap ℂ A) *ᵥ v) ^ 2) *ᵥ (algebraMap ℂ A ∘ x))
theorem map_coordinate_action {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (x : complex_coordinate_condition D.n ℂ) (v : Fin K.N → A) (q) :
    φ (complex_vector_action K x v q) = complex_vector_action K x (φ ∘ v) q := by
  simp only [complex_vector_action, ad, mulVec, dotProduct, pow_two, mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    map_apply, one_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, map_add, map_sub, AlgHom.commutes, map_intCast,
    apply_ite φ, map_one, map_zero]
variable [IsDomain (R D)]
theorem derivation_coordinate_apply (x : complex_coordinate_condition D.n ℂ) (q : Fin K.N) (p : D.X) : (cartan_type_d_apply K h x (coordinate_function_1 K q)).1 p = W K x p.1 q := by
  have e : tendsto_coeff_sum_smul K (fun y => K.cd y q) =ᶠ[𝓝 (K.cd p.1)] fun u => u q :=
    mem_of_superset (K.op.1.mem_nhds (chart_coordinates_mem_domain p.2)) fun u hu => congrFun (K.bij.1 u hu).2 q
  exact (chart_derivative_eq_fderiv h x _ (coordinate_mem_affine K q) (fun _ => rfl) p).trans (by rw [e.fderiv_eq, (hasFDerivAt_apply q _).fderiv]; rfl)
theorem lift_unique_of_jacobian {u v : M D → M D} (π : M D →+* M D) (hu : ∀ a b, u (a * b) = π a * u b + π b * u a)
    (wed_100 : ∀ a b, v (a * b) = π a * v b + π b * v a) (e : ∀ F, u (ι F) = v (ι F)) (a : M D) : u a = v a := by
  obtain ⟨F, G, n, w⟩ := exists_clear_denominator a
  have p := hu a (ι G)
  have q := wed_100 a (ι G)
  rw [w] at p q
  rw [e, e, q] at p
  exact mul_left_cancel₀ ((map_ne_zero π).2 (inclusion_ne_zero n)) (add_left_cancel p).symm
theorem pull (a : differential_height_family_condition D g) : ∃ π : M D ≃ₐ[ℂ] M D, ∀ b, (∀ x, coordinate_derivation K h x (π b) = π (coordinate_derivation K h (g.map ofReal *ᵥ x) b)) ∧
    ∀ y ∈ D.X, (π b ∈ Pol_101 D y ↔ b ∈ Pol_101 D (g *ᵥ y)) ∧ (π b ∈ Pol_101 D y → val y (π b) = val (g *ᵥ y) b) := by
  obtain ⟨π, e⟩ : ∃ π : M D ≃ₐ[ℂ] M D, ∀ F, π (ι F) = ι (valuation_bound_polynomial_eval K h a F) :=
    ⟨IsFractionRing.algEquivOfAlgEquiv (valuation_bound_polynomial_eval K h a), IsFractionRing.algEquivOfAlgEquiv_algebraMap _⟩
  refine ⟨π, fun b => ⟨fun x => lift_unique_of_jacobian (u := fun b => coordinate_derivation K h x (π b)) (v := fun b => π (coordinate_derivation K h _ b)) (π : M D →+* M D)
    (fun a b => by rw [map_mul, Derivation.leibniz]; rfl) (fun a b => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; rfl)
    (fun F => by rw [e, coordinate_derivation_comp_embedding, coordinate_derivation_comp_embedding, e, cartan_action_equivariant]) b, fun y hy => ?_⟩⟩
  have r : ∀ F G, SubmoduleLimitModel y (π b) (valuation_bound_polynomial_eval K h a F) (valuation_bound_polynomial_eval K h a G) ↔ SubmoduleLimitModel (g *ᵥ y) b F G := fun F G =>
    ⟨fun ⟨_, n, w⟩ => ⟨a.2 y hy, n, π.injective (by rw [map_mul, e, e, w])⟩, fun ⟨_, n, w⟩ => ⟨hy, n, by rw [← e, ← e, ← map_mul, w]⟩⟩
  have r' : π b ∈ Pol_101 D y → ∃ F G, SubmoduleLimitModel (g *ᵥ y) b F G := fun m => by
    obtain ⟨F, G, w⟩ := m hy
    obtain ⟨F, rfl⟩ := (valuation_bound_polynomial_eval K h a).surjective F
    obtain ⟨G, rfl⟩ := (valuation_bound_polynomial_eval K h a).surjective G
    exact ⟨F, G, (r F G).1 w⟩
  exact ⟨⟨fun m _ => r' m, fun m => let ⟨F, G, w⟩ := m (a.2 y hy); local_section_valuation_estimate ((r F G).2 w)⟩,
    fun m => let ⟨F, G, w⟩ := r' m; (transfer_of_surjective_reindexing ((r F G).2 w)).trans (transfer_of_surjective_reindexing w).symm⟩
include K h in
theorem exists_homogeneous_of_bounded_polynomial (N k : ℕ) (is_compatible_lie_extension : 0 < N) (integral_block_form : 3 ∣ N) (com_109 : 0 < k) (y : complex_coordinate_condition D.n ℝ) (hy : y ∈ D.X) (a : M D) (m : a ∈ Pol_101 D y)
    (i : ∀ γ ∈ D.norm_kronecker_eq_mul N, ∀ x ∈ D.X, a ∈ Pol_101 D x → a ∈ Pol_101 D (arithmeticAction_1 γ x) → val (arithmeticAction_1 γ x) a = val x a) : ∃ j f g, D.OrthogonalTripotentDecomposition N (k * j) f ∧
      D.OrthogonalTripotentDecomposition N (k * j) g ∧ g y ≠ 0 ∧ ∀ x ∈ D.X, a ∈ Pol_101 D x → val x a * g x = f x := by
  obtain ⟨F, G, r⟩ := m hy
  have period_function_space := ne_zero_of_eval_ne_zero_2 r.2.1
  have inv : ∀ (γ : D.norm_kronecker_eq_mul N) x (hx : x ∈ D.X), lift F (arithmeticAction_1 γ.1 x) * G.1 ⟨x, hx⟩ = F.1 ⟨x, hx⟩ * lift G (arithmeticAction_1 γ.1 x) := fun γ x hx => by
    have c := (h.cn D).2.2.1 γ.1 (((L.canonical_heights D N).1 _).1 γ.2).1
    have := mul_right_cancel₀ (mul_ne_zero period_function_space ((map_ne_zero_iff _ (valuation_bound_polynomial_eval K h c).injective).2 period_function_space)) (a := valuation_bound_polynomial_eval K h c F * G)
      (c := F * valuation_bound_polynomial_eval K h c G) (function_ext fun p => by
        show F.1 ⟨_, c.2 _ p.2⟩ * G.1 p * (G.1 p * G.1 ⟨_, c.2 _ p.2⟩) = F.1 p * G.1 ⟨_, c.2 _ p.2⟩ * (G.1 p * G.1 ⟨_, c.2 _ p.2⟩)
        by_cases z : G.1 p * G.1 ⟨_, c.2 _ p.2⟩ = 0
        · rw [z, mul_zero, mul_zero]
        have r₁ : SubmoduleLimitModel p.1 a F G := ⟨p.2, left_ne_zero_of_mul z, r.2.2⟩
        have r₂ : SubmoduleLimitModel (arithmeticAction_1 γ.1 p.1) a F G := ⟨c.2 _ p.2, right_ne_zero_of_mul z, r.2.2⟩
        exact congrArg (· * _) ((div_eq_div_iff r₂.2.1 r₁.2.1).1 ((transfer_of_surjective_reindexing r₂).symm.trans
          ((i γ.1 γ.2 _ p.2 (local_section_valuation_estimate r₁) (local_section_valuation_estimate r₂)).trans (transfer_of_surjective_reindexing r₁)))))
    rw [pow_mul_mod_by_monic F ⟨arithmeticAction_1 γ.1 x, c.2 _ hx⟩, pow_mul_mod_by_monic G ⟨arithmeticAction_1 γ.1 x, c.2 _ hx⟩]
    exact congrArg (·.1 ⟨x, hx⟩) this
  obtain ⟨u, U, hU, -, zero_free_polydisc_iff_ring_bifiltration⟩ := h.zero_free_polydisc_iff_ring_bifiltration D N is_compatible_lie_extension integral_block_form y hy
  obtain ⟨E, e, -⟩ := zero_free_polydisc_iff_ring_bifiltration _ (lift_differential_mem_of_stable F)
  obtain ⟨E', e', t, -⟩ := zero_free_polydisc_iff_ring_bifiltration _ (lift_differential_mem_of_stable G)
  obtain ⟨j, ⟨p, -, s⟩, ⟨p', -, s'⟩, n⟩ := ((tendsto_id.const_mul_atTop' com_109).eventually (e.and (e'.and
    ((t.tendsto_at (mem_of_mem_nhdsWithin hy hU)).eventually_ne ((pow_mul_mod_by_monic G ⟨y, hy⟩).trans_ne r.2.1))))).exists
  refine ⟨j, _, _, p, p', left_ne_zero_of_mul n, fun x hx m => ?_⟩
  have c : mk _ p.1 * G = F * mk _ p'.1 := function_ext fun q => ((s q.1 q.2).mul_right (G.1 q)).unique ((congrArg (HasSum · _)
    (funext fun γ => (div_mul_eq_mul_div _ _ _).trans ((congrArg (· / _) (inv γ q.1 q.2)).trans (mul_div_assoc _ _ _)))).mpr
      ((s' q.1 q.2).mul_left (F.1 q)))
  obtain ⟨F', G', r'⟩ := m hx
  have := congrArg (map_eval_rename_1 D ⟨x, hx⟩) (product_expansion_of_local_factors r'.2.2 (F' := mk _ p.1) (G' := mk _ p'.1) (mul_right_cancel₀ (inclusion_ne_zero period_function_space) (by
    rw [mul_right_comm, r.2.2, ← map_mul, ← map_mul, c])))
  rw [transfer_of_surjective_reindexing r', div_mul_eq_mul_div, div_eq_iff r'.2.1]
  exact this
theorem aev_100 {a : M D} {F G : R D} (r : SubmoduleLimitModel y a F G) (w : Fin K.N → ℂ) :
    fderiv ℂ (fun u => val (K.pt u) a) (K.cd y) w = val y (coordinate_derivation K h (K.B *ᵥ w) a) := by
  have pri_104 := differentiable_at_chart_extension (K := K) (lift_differential_mem_of_stable F) r.1
  have bounded_relation_complexity_comp := differentiable_at_chart_extension (K := K) (lift_differential_mem_of_stable G) r.1
  have e : ∀ F : R D, tendsto_coeff_sum_smul K (lift F) (K.cd y) = F.1 ⟨y, r.1⟩ := fun F => (reconstruct_at_coordinate r.1).trans (pow_mul_mod_by_monic F ⟨y, r.1⟩)
  have n := (e G).trans_ne r.2.1
  have : (fun u => val (K.pt u) a) =ᶠ[𝓝 (K.cd y)] tendsto_coeff_sum_smul K (lift F) * (·⁻¹) ∘ tendsto_coeff_sum_smul K (lift G) := by
    filter_upwards [bounded_relation_complexity_comp.continuousAt.eventually_ne n, K.op.1.mem_nhds (chart_coordinates_mem_domain r.1)] with u z hu
    have l := fun F : R D => pow_mul_mod_by_monic F ⟨_, (K.bij.1 u hu).1⟩
    exact (transfer_of_surjective_reindexing ⟨(K.bij.1 u hu).1, (l G).symm.trans_ne z, r.2.2⟩).trans (congrArg₂ (· / ·) (l F).symm (l G).symm)
  rw [this.fderiv_eq, (pri_104.hasFDerivAt.mul ((hasDerivAt_inv n).comp_hasFDerivAt _ bounded_relation_complexity_comp.hasFDerivAt)).fderiv, transfer_of_surjective_reindexing (coordinate_derivation_div h _ r)]
  simp only [map_sub, map_mul, map_eval_rename_apply, cartan_derivative_apply, coordinate_action_basis K h, ← e F, ← e G, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Function.comp_apply]
  field_simp
  ring
theorem exi_103 (x : complex_coordinate_condition D.n ℂ) (a : M D) : coordinate_derivation K h x a = ∑ q, coordinate_derivation K h x (ι (coordinate_function_1 K q)) * coordinate_derivation K h (K.Bᵀ q) a :=
  lift_unique_of_jacobian (u := coordinate_derivation K h x) (v := fun a => ∑ q, coordinate_derivation K h x (ι (coordinate_function_1 K q)) * coordinate_derivation K h (K.Bᵀ q) a) (.id _)
    (fun a b => by rw [Derivation.leibniz]; rfl) (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring) (fun F => by
    simp only [coordinate_derivation_comp_embedding, ← map_mul, ← map_sum]
    refine congrArg _ (function_ext fun p => ?_)
    rw [← map_eval_rename_apply p (∑ _, _), map_sum, cartan_derivative_apply, pi_eq_sum_univ' (W K x p.1), map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, map_eval_rename_apply, map_eval_rename_apply, derivation_coordinate_apply, cartan_derivative_apply, show K.Bᵀ q = K.B *ᵥ Pi.single q 1 from (mulVec_single_one _ q).symm, coordinate_action_basis K h,
      map_smul, smul_eq_mul]) a
theorem definable_exists_coordinates (x : complex_coordinate_condition D.n ℂ) (q : Fin K.N) : coordinate_derivation K h x (ι (coordinate_function_1 K q)) = complex_vector_action K x (fun q => ι (coordinate_function_1 K q)) q := by
  rw [coordinate_derivation_comp_embedding, show cartan_type_d_apply K h x (coordinate_function_1 K q) = complex_vector_action K x (coordinate_function_1 K) q from function_ext fun p => (derivation_coordinate_apply K h x q p).trans (Eq.trans (by
    rw [W, IsHypersurfacePresentation.e2, L.ad_neg_2, neg_sq, ← sub_eq_add_neg]; rfl) (map_coordinate_action K (map_eval_rename_1 D p) x (coordinate_function_1 K) q).symm)]
  exact map_coordinate_action K (IsScalarTower.toAlgHom ℂ (R D) (M D)) x (coordinate_function_1 K) q
omit [IsDomain (R D)]
theorem exists_polynomial_data_of_embedding (it : analytic_matrix_data.analytic_differentiability_condition_5) (complex_differentiable_iff_antilinear_zero : analytic_matrix_data.arithmetic_dedekind_domain_condition) (complex_of_rooted_direction_system : analytic_matrix_data.theta_relations_field_condition) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (zero_free_polydisc_iff_ring_bifiltration : analytic_on_complex_ball.ClosedProjectiveEmbedding) : valuation_matrix_subring.auxiliary_polynomial_data_condition := fun D K =>
  have h : IrreducibleChartCriterion := ⟨it, complex_differentiable_iff_antilinear_zero, complex_of_rooted_direction_system, cn, zero_free_polydisc_iff_ring_bifiltration⟩
  have : IsDomain (R D) := auxiliary_polynomial_data_condition.prime_quotient_substitution_relations h
  ⟨{ M := M D, O := Pol_101 D, val := val, ξ := coordinate_derivation K h, v := fun q => ι (coordinate_function_1 K q), exists_integral_commutator_expansion := coordinate_commutator h, ch := exi_103 K h
     definable_exists_coordinates := fun x => funext fun q => (definable_exists_coordinates K h x q).trans (by rw [complex_vector_action, map_inv₀, map_ofNat])
     hom := fun y hy => ⟨⟨ε hy, fun _ => rfl⟩, coordinate_mem_and_val hy, exists_local_denominator_1 hy, fun a m => let ⟨_, _, r⟩ := m hy
       ⟨inv_mem_atlas_of_nonzero_value r, fun x => local_section_valuation_estimate (coordinate_derivation_div h x r), (homogeneous_eval_embedding_comparison K r).mono fun _ ⟨_, e, _⟩ => local_section_valuation_estimate e, analytic_val_of_representation h K r, eq_zero_of_eventually_val_zero h K r, aev_100 K h r⟩⟩
     pull := fun _ => pull K h, valuation_eval_degree_bound := fun f a g b => exists_local_quotient_2 f g a b, exists_homogeneous_of_bounded_polynomial := exists_homogeneous_of_bounded_polynomial K h }⟩
end finite_scale_index.valuation_matrix_subring.MatrixValuationEstimates

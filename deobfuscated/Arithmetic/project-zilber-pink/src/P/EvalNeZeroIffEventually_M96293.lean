import P.ExistsResidueSpecialization_M98960
import P.TendstoOfFlatValuationTransfer_M60517
import P.EventuallyMapNeZero_M51856
import P.MatrixBoundsOfEntrywiseApprox_M26085

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integer_exponent_data.B
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization MvPolynomial finite_scale_index.admissible_weight
open finite_scale_index.exists_large_orbit_image_subset (exists_extension_matrix_data homogeneous_aeval_mul exists_veronese_factorization)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses)
open analytic_on_complex_ball.P (intertwining_condition)
variable {T : CompatibleLevelOperators} {D D' : IsHypersurfacePresentation} {o : ProjectiveRealization T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.LevelIndexedCoordinateFamily} {m : T.PadicComplexRealization} {x x' : T.X} {g : T.G}
  {γ : matrix_transformation_group D'.n} {d M N a : ℕ} {A : Subgroup T.G} {κ : Type}

def is_projective_tensor_power (ξ : (Fin (a + 1) → κ) → ℂ) (θ : κ → ℂ) : Prop := ∃ s ≠ 0, ∀ I, ξ I = s * ∏ l, θ (I l)
theorem is_projective_tensor_power.eval_ne_zero_iff_eventually {ξ : (Fin (a + 1) → κ) → ℂ} {θ} (h : is_projective_tensor_power ξ θ) (i) : ξ (fun _ => i) ≠ 0 ↔ θ i ≠ 0 := by
  obtain ⟨s, n, e⟩ := h; simp [e, n]
theorem is_projective_tensor_power.eq {ξ : (Fin (a + 1) → κ) → ℂ} {θ} (h : is_projective_tensor_power ξ θ) {i} (n : θ i ≠ 0) (I) : ξ I = ξ (fun _ => i) * ∏ l, θ (I l) / θ i := by
  obtain ⟨s, -, e⟩ := h
  rw [e, e, mul_assoc, ← Finset.prod_mul_distrib]; simp only [mul_div_cancel₀ _ n]
theorem projective_tensor_of_product {e : m.κ ≃ (Fin (a + 1) → κ)} {θ : κ → ℂ} (h : ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, θ (e i j)) :
    is_projective_tensor_power (fun I => T.ev x (m.z (e.symm I))) θ :=
  h.imp fun _ q => ⟨fun z => let ⟨i, n⟩ := m.ne_zero_of_order_eq_one x; n (by rw [q, z, zero_mul]), fun I => (q _).trans (by rw [e.apply_symm_apply])⟩
theorem lie_action_mem (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem ratio_map_equivariant (h : α * o.mat g = pairing_condition_of_abs_det_le γ.1 * α) (x : T.X) : field_range_le_of_ratios_generate o α (g • x) = arithmeticAction_1 γ (field_range_le_of_ratios_generate o α x) := (coordinate_smul_equivariant h x).trans (matrix_action_eq_arithmetic_action _ _)
theorem exists_factor_vanishing_on_domain (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) {ι : Type} (s : Finset ι) (f : ι → complex_coordinate_condition D.n ℝ → ℂ) (h : ∀ i, f i ∈ intertwining_condition D) (z : ∀ y ∈ D.X, ∏ i ∈ s, f i y = 0) :
    ∃ i, ∀ y ∈ D.X, f i y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using z _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients
  | insert i s n ih =>
    exact ((fib_100.PolynomialDifferential_1.mem_top_neighborhood D.y₀ ▸ (count_le_succ_height_mul_pi D ⊤ _ (fib_100.PolynomialDifferential_1.normalizer_eq_top_iff_1 analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)).2.2.2.2.2.2.2.1) _ _ (h i).1 (prod_mem fun i (_ : i ∈ s) => h i).1
      fun y k => by rw [← z y k, Finset.prod_insert n, Finset.prod_apply]).elim (⟨i, ·⟩) fun q => ih fun y k => by rw [← q y k, Finset.prod_apply]
theorem vanishes_on_domain_of_analytic_locus (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (hx : RationalBoxApproximation.analytic_differential_condition_7) {f} (h : f ∈ intertwining_condition D) (z : ∀ y, D.complex_matrix_function_condition y → f y = 0) : ∀ y ∈ D.X, f y = 0 := fun y k =>
  isClosed_singleton.closure_subset_iff.2 (Set.forall_mem_image.2 fun _ q => z _ q.2) (((((hx D).2.1 f h.1).1 y k).mono fun _ q =>
    q.2.1).mem_closure_image ((polynomial_continuity_condition_holds_1 D).2.2 ⊤ y ⟨k, fun _ _ _ _ => trivial, L.mem_derivation_residue_set_top⟩))
variable (h : WeightedPullbackData D D' d α)
include h
theorem combined_coordinates_mem_range (x : T.X) : field_range_le_of_ratios_generate o α x ∈ D'.X := h.2.1.2 _ (lie_action_mem x)
theorem exists_projective_preimage (o : ProjectiveRealization T D) {y} (k : y ∈ D'.X) : ∃ x, field_range_le_of_ratios_generate o α x = y := by
  obtain ⟨β, hb, -, b⟩ := exists_inverse_pullback h
  exact (o.im.1.ge (hb.2.1.2 y k)).imp fun x q => (congrArg (trdeg_of_independent_coordinate_polynomials α) q).trans ((action_iff_mul_action α β y).symm.trans (by rw [b, trace_one_ne_zero_of_finite_extension]))
theorem lattice_coordinate_injective (q : field_range_le_of_ratios_generate o α x = field_range_le_of_ratios_generate o α x') : ∃ s : ℂˣ, x' = s • x := by
  obtain ⟨β, -, b, -⟩ := exists_inverse_pullback h
  exact (o.im.2 _ _).1 (by simpa only [field_range_le_of_ratios_generate, ← action_iff_mul_action, b, trace_one_ne_zero_of_finite_extension] using congrArg (trdeg_of_independent_coordinate_polynomials β) q)
theorem lift (o : ProjectiveRealization T D) (k : γ ∈ D'.norm_kronecker_eq_mul M) : ∃ g, α * o.mat g = pairing_condition_of_abs_det_le γ.1 * α := by
  obtain ⟨β, hb, -, b⟩ := exists_inverse_pullback h
  exact ((o.inj.2 _).2 (weighted_pullback_comp (weighted_pullback_comp h (exists_weighted_pullback_2 k).choose_spec).choose_spec hb)).imp fun g q => by
    rw [q, ← Matrix.mul_assoc, b, Matrix.one_mul]
theorem group_eq_of_equal_action {γ' : matrix_transformation_group D'.n} (e : pairing_condition_of_abs_det_le γ.1 * α = pairing_condition_of_abs_det_le γ'.1 * α) : γ = γ' := by
  obtain ⟨β, -, -, b⟩ := exists_inverse_pullback h
  exact Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by simpa only [Matrix.mul_assoc, b, Matrix.mul_one] using congrArg (· * β) e))
theorem mem_op_of_signed_level_set (p : 0 < N) (l : Sig_100 o α N A) : A ∈ T.Op :=
  let ⟨M, a, _, b⟩ := (fib_100.int_102.commute_local_parameter_pow D D' α (ordered_family_iso_of_weighted_pullback h)).2 N p
  (o.op A).2 ⟨M, a, fun g γ k q => (l g).2 ((b γ k).imp fun _ s => ⟨s.1, q ▸ s.2.symm⟩)⟩
theorem exists_cartier_preimage (p : 0 < M) (t : 3 ∣ M) (is : Is o α C M m) {y} (k : y ∈ D'.X) (r : ∀ i j, C.θ M y i / C.θ M y j ∈ Alg_100) :
    ∃ x, field_range_le_of_ratios_generate o α x = y ∧ m.cartier_image_condition Alg_100 x := by
  obtain ⟨x, rfl⟩ := exists_projective_preimage h o k
  obtain ⟨a, e, v, -⟩ := is.exists_veronese_factorization
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C.base M p t).1.model.ne _ k)
  have n' := ((projective_tensor_of_product (v x)).eval_ne_zero_iff_eventually j).2 n
  refine ⟨(Units.mk0 _ n')⁻¹ • x, exists_smul_projective_repr _ _, e.symm.surjective.forall.2 fun I => ?_⟩
  rw [eval_chart_coordinate, (projective_tensor_of_product (v x)).eq n I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ n']
  exact prod_mem fun k _ => r _ _
theorem exists_homogeneous_evaluation_factorization (analytic_pullback_of_unit_mul : polynomial_method_condition_1) (m : T.PadicComplexRealization) (p : 0 < M) (l : Sig_100 o α M A) : ∃ μ : T.X → ℂ, (∀ x, μ x ≠ 0) ∧ ∀ n,
    (∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, T.ideal_tuple_condition n f → ∃ G, D'.OrthogonalTripotentDecomposition M (T.k * n) G ∧ ∀ x, T.ev x f = μ x ^ n * G (field_range_le_of_ratios_generate o α x)) ∧ ∀ G, D'.OrthogonalTripotentDecomposition M (T.k * n) G →
      ∀ Λ : ℂ →ₗ[Alg_100] Alg_100, ∃ f ∈ T.exists_base_coordinates_of_galois_stable_line A, T.ideal_tuple_condition n f ∧ ∀ x, m.cartier_image_condition Alg_100 x → T.ev x f = Λ (μ x ^ n * G (field_range_le_of_ratios_generate o α x)) := by
  obtain ⟨β, hb, evr_100, -⟩ := exists_inverse_pullback h
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, -, coordinate_ratio_bound, h_loc_22924, -⟩ := analytic_pullback_of_unit_mul D D' d α h
  obtain ⟨-, -, -, -, -, h_loc_21479, -⟩ := analytic_pullback_of_unit_mul D' D d β hb
  obtain ⟨N, p', q⟩ := (o.op A).1 (mem_op_of_signed_level_set h p l)
  choose τ e using fun x => (o.im.2 _ x).1 (o.sc _ (lie_action_mem x)).1
  have ev : ∀ {n f}, T.ideal_tuple_condition n f → ∀ x, T.ev x f = (τ x).1 ^ n * T.ev (o.sec (o.pr x)) f := fun k x => (congrArg (T.ev · _) (e x)).trans (k _ _)
  have zc : ∀ {n} (γ : matrix_transformation_group n), intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le γ.1) = γ.1.map Int.cast := fun γ => Matrix.ext fun _ _ => Rat.cast_intCast _
  replace h_loc_22924 := fun g γ (k : γ ∈ D'.norm_kronecker_eq_mul M) => h_loc_22924 (o.mat g) (pairing_condition_of_abs_det_le γ.1) (ordered_family_iso_of_weighted_pullback ((o.inj.2 _).1 ⟨g, rfl⟩).choose_spec) (ordered_family_iso_of_weighted_pullback (exists_weighted_pullback_2 k).choose_spec)
  have mu : ∀ g, ∀ γ ∈ D'.norm_kronecker_eq_mul M, α * o.mat g = pairing_condition_of_abs_det_le γ.1 * α → ∀ x, τ x / j (o.pr x) ^ T.k =
      τ (g • x) / j (o.pr (g • x)) ^ T.k * D'.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map Int.cast) (field_range_le_of_ratios_generate o α x) ^ T.k := fun g γ k r x => by
    obtain ⟨s, s1, s2⟩ := (o.sc _ (lie_action_mem x)).2 g
    have : (τ x)⁻¹ * (τ (g • x) * s) = 1 := scalar_eq_one_of_eval_eq (m := m) (x := g • o.sec (o.pr x)) fun i => by
      rw [mul_smul, mul_smul, ← s1, ← o.eqv, ← e, ← T.adjoint_commutator_estimate, ← eq_inv_smul_iff.2 (e x).symm]
    rw [inv_mul_eq_one.1 this, Units.val_mul, s2, ← zc, field_range_le_of_ratios_generate, eq_div_of_mul_eq (tensor_valuation_bound _ (lie_action_mem x)) (h_loc_22924 g γ k r _ (lie_action_mem x)), ← o.eqv]
    have := tensor_valuation_bound _ (lie_action_mem (o := o) (g • x))
    rw [div_pow, mul_pow]; field_simp
  have n0 : ∀ x, τ x / j (o.pr x) ^ T.k ≠ 0 := fun x => div_ne_zero (τ x).ne_zero (pow_ne_zero _ (tensor_valuation_bound _ (lie_action_mem x)))
  refine ⟨_, n0, fun n => ⟨fun f k dg => ?_, fun G k Λ => ?_⟩⟩
  · have e : ∀ x, T.ev x f = (τ x / j (o.pr x) ^ T.k) ^ n * (T.ev (o.sec (trdeg_of_independent_coordinate_polynomials β (field_range_le_of_ratios_generate o α x))) f * j (trdeg_of_independent_coordinate_polynomials β (field_range_le_of_ratios_generate o α x)) ^ (T.k * n)) := fun x => by
      have := tensor_valuation_bound _ (lie_action_mem (o := o) x)
      rw [field_range_le_of_ratios_generate, ← action_iff_mul_action, evr_100, trace_one_ne_zero_of_finite_extension, ev dg x, div_pow, pow_mul]; field_simp
    refine ⟨_, ⟨h_loc_21479 _ ((intertwining_condition D).mul_mem ((o.exists_valuation_comparison_family N n (fun y => T.ev (o.sec y) f) p').2 ⟨1, fun _ => 1, fun _ => f, fun _ =>
      ⟨dg, fun a γ s t => k a (q a γ s t)⟩, by simp⟩).1 ((intertwining_condition D).pow_mem derivation_coordinate_eq_sum (T.k * n))), fun γ s y t => ?_⟩, e⟩
    obtain ⟨x, rfl⟩ := exists_projective_preimage h o t
    obtain ⟨g, r⟩ := lift h o s
    refine mul_left_cancel₀ (pow_ne_zero n (n0 (g • x))) ?_
    rw [← ratio_map_equivariant r, ← mul_assoc _ (_ ^ _), pow_mul (D'.automorphy_factor_pow_ne_zero_and_continuous _ _), ← mul_pow, ← mu g γ s r]
    exact (e _).symm.trans ((eval_smul_of_invariant k ((l g).2 ⟨γ, s, r⟩) x).trans (e x))
  · obtain ⟨r, c, g, ist_101, ite_101⟩ := (o.exists_valuation_comparison_family N n _ p').1 ⟨(intertwining_condition D).mul_mem (coordinate_ratio_bound G k.1) ((intertwining_condition D).pow_mem deriv_eq_sub_base_value (T.k * n)), fun γ s y t => by
      obtain ⟨g, r⟩ := (o.inj.2 _).2 (exists_weighted_pullback_2 s)
      obtain ⟨γ', s', r'⟩ := (l g).1 (q g γ s r)
      obtain ⟨x, rfl⟩ := o.im.1.ge t
      have a := h_loc_22924 g γ' s' r' _ t
      have b := k.2 γ' s' _ (combined_coordinates_mem_range (o := o) h x)
      have c := tensor_valuation_bound _ (lie_action_mem (o := o) (g • x))
      rw [← ratio_map_equivariant r', ← zc, field_range_le_of_ratios_generate, field_range_le_of_ratios_generate, eq_div_of_mul_eq (tensor_valuation_bound _ t) a] at b
      rw [← zc, ← matrix_action_eq_arithmetic_action, show pairing_condition_of_abs_det_le γ.1 = o.mat g from r.symm, show fib_100.pairing_condition_of_abs_det_le γ.1 = o.mat g from r.symm]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, ← o.eqv, b, div_pow, mul_pow, inv_pow]; field_simp⟩
    have e : ∀ x, (τ x / j (o.pr x) ^ T.k) ^ n * G (field_range_le_of_ratios_generate o α x) = ∑ i, c i * T.ev x (g i) := fun x => by
      simp only [fun i => ev (ist_101 i).1 x, mul_left_comm (c _), ← Finset.mul_sum, ← ite_101 _ (lie_action_mem x), Pi.mul_apply, Pi.pow_apply,
        Pi.inv_apply, field_range_le_of_ratios_generate, pow_mul]; ring
    refine ⟨_, sum_smul_mem_torsion_submodule e (fun a s x => ?_) Λ, ideal_tuple_condition_sum _ fun i => (ist_101 i).1, fun x t => ?_⟩
    · obtain ⟨γ, s, r⟩ := (l a).1 s
      rw [ratio_map_equivariant r, k.2 γ s _ (combined_coordinates_mem_range h x), mu a γ s r x, mul_pow, pow_mul, mul_assoc]
    · rw [e, map_sum, map_sum, AddSubmonoidClass.coe_finset_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, mul_comm (c i)]
      exact (mul_comm _ _).trans (congrArg Subtype.val (Λ.map_smul ⟨_, mem_algebraicClosure_iff.2 (is_algebraic_eval_of_cartier_image t (g i))⟩ (c i))).symm
omit h
theorem analytic_differential_of_pullback (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : F.polynomial_elimination_condition_11) (hx : RationalBoxApproximation.analytic_differential_condition_7) (analytic_pullback_of_unit_mul : polynomial_method_condition_1) : analytic_differential_condition_101 := by
  classical
  rintro T D D' o α C M₀ m M w ⟨d, h⟩ p₀ t₀ is p t wt A l
  obtain ⟨μ, mu_ne_zero, mu⟩ := exists_homogeneous_evaluation_factorization h analytic_pullback_of_unit_mul m p l
  let v : complex_coordinate_condition D'.n ℝ → (Fin T.k → Fin (C.r M)) → ℂ := fun y I => ∏ i, C.θ M y (I i)
  have exists_valuation_comparison_family : ∀ I, D'.OrthogonalTripotentDecomposition M (T.k * w) (v · I) := fun I => mul_comm w _ ▸ (wt.2 _ _).2 ⟨_, prod_vars_is_homogeneous ℂ I, fun y _ => by simp [v]⟩
  have v0 : ∀ y ∈ D'.X, ∃ J, v y J ≠ 0 ∧ (D'.complex_matrix_function_condition y → ∀ I, v y I / v y J ∈ Alg_100) := fun y k =>
    let ⟨i, n⟩ := Function.ne_iff.1 ((C.base M p t).1.model.ne y k)
    ⟨fun _ => i, Finset.prod_ne_zero_iff.2 fun _ _ => n, fun c I => Finset.prod_div_distrib (G := ℂ) _ _ ▸
      prod_mem fun _ _ => fib_100.int_102.theta_ratio_algebraic weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria C p t c _ _⟩
  have definable_coordinate_bounds := fun y (c : D'.complex_matrix_function_condition y) => exists_cartier_preimage h p₀ t₀ is c.1 (fib_100.int_102.theta_ratio_algebraic weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria C p₀ t₀ c)
  obtain ⟨y₀, c₀⟩ : ∃ y, D'.complex_matrix_function_condition y := by_contra fun n =>
    one_ne_zero (vanishes_on_domain_of_analytic_locus polynomial_continuity_condition_holds_1 hx (one_mem (intertwining_condition D')) (fun y c => (n ⟨y, c⟩).elim) _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)
  obtain ⟨x₀, rfl, r₀⟩ := definable_coordinate_bounds y₀ c₀
  obtain ⟨I₀, n₀, -⟩ := v0 _ c₀.1
  obtain ⟨Λ, n₁⟩ := Module.Projective.exists_dual_ne_zero Alg_100 (mul_ne_zero (pow_ne_zero w (mu_ne_zero x₀)) n₀)
  choose b evr_100 blm_100 def_100 using fun I => (mu w).2 _ (exists_valuation_comparison_family I) Λ
  choose G extend_with_witnesses G2 using fun I => (mu w).1 _ (evr_100 I) (blm_100 I)
  have par : ∀ I J, ∀ y ∈ D'.X, G I y * v y J - G J y * v y I = 0 := fun I J => vanishes_on_domain_of_analytic_locus polynomial_continuity_condition_holds_1 hx
    (sub_mem ((intertwining_condition D').mul_mem (extend_with_witnesses I).1 (exists_valuation_comparison_family J).1) ((intertwining_condition D').mul_mem (extend_with_witnesses J).1 (exists_valuation_comparison_family I).1)) fun y c => by
      obtain ⟨x, rfl, r⟩ := definable_coordinate_bounds y c
      obtain ⟨K, n, q⟩ := v0 _ c.1
      have e : ∀ I, μ x ^ w * G I (field_range_le_of_ratios_generate o α x) = v (field_range_le_of_ratios_generate o α x) I / v (field_range_le_of_ratios_generate o α x) K * Λ (μ x ^ w * v (field_range_le_of_ratios_generate o α x) K) := fun I => by
        rw [← G2, def_100 I x r]
        refine (congrArg (fun s => (Λ s).1) ?_).trans (congrArg Subtype.val (Λ.map_smul ⟨_, q c I⟩ _))
        change _ = _ / _ * _
        field_simp
      refine mul_left_cancel₀ (pow_ne_zero w (mu_ne_zero x)) ?_
      simp only [Pi.sub_apply, Pi.mul_apply, mul_sub, ← mul_assoc, e]; ring
  choose a ha using fun I => show ∃ a : _ → ℂ, ∀ y ∈ D'.X, a ⬝ᵥ v y = G I y by
    obtain ⟨P, k, e⟩ := (wt.2 _ _).1 (mul_comm w _ ▸ extend_with_witnesses I)
    obtain ⟨ι, _, c, J, rfl⟩ := exists_extension_matrix_data k
    exact ⟨∑ i, Pi.single (J i) (c i), fun y q => by simp [e y q, sum_dotProduct, v]⟩
  obtain ⟨s, hs⟩ : ∃ s, ∀ I, ∀ y ∈ D'.X, G I y - s * v y I = 0 := by_contra fun n => by
    choose I hI using fun s => not_forall.1 (not_exists.1 n s)
    obtain ⟨s, q⟩ := exists_factor_vanishing_on_domain count_le_succ_height_mul_pi (Module.End.finite_hasEigenvalue (Matrix.of a).mulVecLin).toFinset _ (fun s =>
      sub_mem (extend_with_witnesses (I s)).1 ((intertwining_condition D').smul_mem (exists_valuation_comparison_family (I s)).1 s)) fun y k => by
        obtain ⟨J, n, -⟩ := v0 y k
        have e : ∀ I, G I y = G J y / v y J * v y I := fun I => by rw [div_mul_eq_mul_div, eq_div_iff n, ← sub_eq_zero, par I J y k]
        exact Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2
          (_root_.funext fun I => (ha I y k).trans (e I)), fun z => n (congrFun z J)⟩)) (sub_eq_zero.2 (e _))
    exact hI s q
  have e : ∀ x I, T.ev x (b I) = v (field_range_le_of_ratios_generate o α x) I * (s * μ x ^ w) := fun x I => by
    rw [G2, sub_eq_zero.1 (hs I _ (combined_coordinates_mem_range h x))]; ring
  have s0 : s ≠ 0 := fun z => n₁ (Subtype.ext ((def_100 I₀ x₀ r₀).symm.trans (by simp [e, z])))
  refine ⟨b, fun x => s * μ x ^ w, fun I => ⟨blm_100 I, evr_100 I, fun x => ⟨mul_ne_zero s0 (pow_ne_zero _ (mu_ne_zero x)), (e x I).trans (mul_comm _ _)⟩⟩,
    fun j f k dg => ?_⟩
  obtain ⟨G, g1, g2⟩ := (mu _).1 f k dg
  obtain ⟨P, k, q⟩ := (wt.2 (j * T.k) G).1 (by rwa [← mul_assoc, mul_comm])
  obtain ⟨Q, k', q'⟩ := exists_veronese_factorization k
  have : (T.ev · f) = (s ^ j)⁻¹ • aeval (fun I x => T.ev x (b I)) Q := _root_.funext fun x => by
    simp only [Pi.smul_apply, mv_polynomial_aeval_function_apply, e, homogeneous_aeval_mul k', g2, q _ (combined_coordinates_mem_range h x), v, q', smul_eq_mul, mul_pow, pow_mul, coe_aeval_eq_eval, aeval_eq_eval]
    field_simp
  obtain ⟨ι, _, c, J, rfl⟩ := exists_extension_matrix_data k'
  obtain ⟨P, ist_101, ite_101⟩ := (Submodule.span_eq ((homogeneousSubmodule _ Alg_100 j).map (aeval b).toLinearMap)).le (mem_algebraic_span_of_eval_mem_span (f := f) (by
    rw [this, map_sum]
    refine Submodule.smul_mem _ _ (sum_mem fun i _ => ?_)
    rw [← smul_eq_C_mul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, prod_vars_is_homogeneous Alg_100 (J i), rfl⟩, by ext x; simp⟩)))
  exact ⟨P, ist_101, ite_101.symm⟩

end finite_scale_index.integer_exponent_data.B

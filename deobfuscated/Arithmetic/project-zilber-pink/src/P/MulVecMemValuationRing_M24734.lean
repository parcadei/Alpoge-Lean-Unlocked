import P.PadicComplexValuation_M58129

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.integer_exponent_data.G
open Matrix Complex MvPolynomial finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.valuation_polynomial_data_1
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses pairing_condition_of_abs_det_le)
variable {D D' : IsHypersurfacePresentation} {c : HomogeneousConePresentation D} {Y : IrreducibleChartCriterion} {real_imag_entry_realizations : analytic_integral_condition} {T : CompatibleLevelOperators} (K : (exists_limit_polynomial_system c Y real_imag_entry_realizations).ProjectiveBoxChart T)

theorem frame_pairing_smul (s : ℂˣ) (x : T.X) : (K.pt.symm (s • x)).2 = (K.pt.symm x).2 := by
  obtain ⟨⟨t, y⟩, rfl⟩ := K.pt.surjective x
  rw [K.sc, K.pt.symm_apply_apply, K.pt.symm_apply_apply]
theorem integral_generator_mod_prime (x : T.X) : x = (K.pt.symm x).1 • K.pt (1, (K.pt.symm x).2) := by rw [K.sc, mul_one]; exact (K.pt.apply_symm_apply x).symm
theorem forall_image_iff {M : ℕ} {P : T.G → Prop} : (∀ γ ∈ compatible_presentation_identity.Ari_100 M, P (K.g γ)) ↔ ∀ g, ∀ γ ∈ D.norm_kronecker_eq_mul M, (K.g.symm g).1.1 = pairing_condition_of_abs_det_le γ.1 → P g :=
  ⟨fun h g γ a e => K.g.apply_symm_apply g ▸ h _ (compatible_presentation_identity.pow_mul_mem_of_span_mul_le.2 ⟨γ, a, (one_mul _).trans (e.trans (mul_one _).symm)⟩), fun h g m =>
    let ⟨γ, a, e⟩ := compatible_presentation_identity.pow_mul_mem_of_span_mul_le.1 m; h _ γ a ((congrArg (·.1.1) (K.g.symm_apply_apply g)).trans ((one_mul _).symm.trans (e.trans (mul_one _))))⟩
open scoped Classical in
def trace_zero_matrix_eq_zero (y : complex_coordinate_condition D.n ℝ) : D.X := if h : y ∈ D.X then ⟨y, h⟩ else ⟨_, exists_bounded_polynomial_coefficients⟩
theorem retract_eq_self {y : complex_coordinate_condition D.n ℝ} (h : y ∈ D.X) : trace_zero_matrix_eq_zero y = ⟨y, h⟩ := dif_pos h
def mul_vec_mem_valuation_ring (J : AnalyticAutomorphyFactor (D := D) (D' := D) 1 1) (n : c.N = mollify_support_and_fderiv D.L D.y₀) : ProjectiveRealization T D where
  pr x := (K.pt.symm x).2.1
  mat := (Units.coeHom _).comp ((configuration_permutation_subgroup D).subtype.comp K.g.symm.toMonoidHom)
  im := ⟨(Set.range_subset_iff.2 fun x => (K.pt.symm x).2.2).antisymm fun y h => ⟨K.pt (1, ⟨y, h⟩), congrArg (·.2.1)
    (K.pt.symm_apply_apply _)⟩, fun x x' => ⟨fun e => ⟨(K.pt.symm x').1 * (K.pt.symm x).1⁻¹, by
      rw [mul_smul, inv_smul_eq_iff.2 (integral_generator_mod_prime K x), show (K.pt.symm x).2 = (K.pt.symm x').2 from Subtype.ext e]
      exact integral_generator_mod_prime K x'⟩, fun ⟨s, e⟩ => by rw [e, frame_pairing_smul]⟩⟩
  inj := ⟨Units.val_injective.comp (Subtype.val_injective.comp K.g.symm.injective), fun α => ⟨fun ⟨g, e⟩ => e ▸ (inverse_pair_compatible (K.g.symm g)).exists_congruent_factor,
    fun ⟨_, _, a, β, b, e, e', _⟩ => ⟨K.g ⟨⟨α, β, e', e⟩, a, b⟩, congrArg (·.1.1) (K.g.symm_apply_apply _)⟩⟩⟩
  eqv g x := by
    obtain ⟨s, e, -⟩ := K.act (K.g.symm g) (K.pt.symm x).2
    rw [K.g.apply_symm_apply] at e
    rw [congrArg (g • ·) (integral_generator_mod_prime K x), T.adjoint_commutator_estimate, frame_pairing_smul, ← frame_pairing_smul K s, ← e, K.pt.symm_apply_apply]
    rfl
  op A := (K.op A).trans (exists_congr fun _ => and_congr_right fun _ => forall_image_iff K (P := (· ∈ A)))
  can := ⟨K.can.1, K.can.2.trans n⟩
  sec y := K.pt (1, trace_zero_matrix_eq_zero y)
  sc y h := ⟨by rw [K.pt.symm_apply_apply, retract_eq_self h], fun g => by
    obtain ⟨s, e, k⟩ := K.act (K.g.symm g) ⟨y, h⟩
    rw [K.g.apply_symm_apply] at e
    exact ⟨s, (congrArg (fun z => K.pt (1, z)) (retract_eq_self ((K.g.symm g).2.1.2 y h))).trans (e.trans (by rw [retract_eq_self h])),
      k.trans (congrArg (· ^ _) (automorphy_factor_transform c Y _ _))⟩⟩
  exists_valuation_comparison_family M i f p := by
    have q : ∀ {f} (m : f ∈ D.affine_pullback_mem), (exists_limit_polynomial_system c Y real_imag_entry_realizations).OrthogonalTripotentDecomposition (compatible_presentation_identity.Ari_100 M) (T.k * i) (mk m) ↔ D.OrthogonalTripotentDecomposition M (T.k * i) f := fun m =>
      decomposition_pullback_iff c Y real_imag_entry_realizations compatible_presentation_identity J m fun y => by rw [trace_one_ne_zero_of_finite_extension, Pi.one_apply, inv_one, one_pow, mul_one]; rfl
    refine ⟨fun k => (K.exists_valuation_comparison_family _ ⟨M, p, le_rfl⟩ i _ ((q k.1).2 k)).imp fun l => .imp fun a => .imp fun b e => ⟨fun z => ⟨(e.1 z).1,
      (forall_image_iff K (P := fun g => T.ρ g (b z) = b z)).1 (e.1 z).2⟩, fun y h => by rw [retract_eq_self h]; exact e.2 ⟨y, h⟩⟩, fun ⟨l, a, b, u, e⟩ => ?_⟩
    choose F hF using K.integral_of_derivation_valuation_bounds
    replace e : ∀ y : D.X, f y = ∑ z, a z * T.ev (K.pt (1, y)) (b z) := fun y => (e _ y.2).trans (by rw [retract_eq_self y.2])
    refine (q (mem_of_eq_on_domain (pointwise_sum_mem Finset.univ fun z => (intertwining_condition D).smul_mem (mul_mem_evaluation_subspace_1 (F (b z))) (a z)) fun y h => (e ⟨y, h⟩).trans
      (Finset.sum_congr rfl fun z _ => congrArg (a z * ·) ((extension_apply_of_mem_2 _ h).trans (hF _ _)).symm))).1 fun (g : configuration_permutation_subgroup D) m => (exists_homogeneous_theta_representation c Y real_imag_entry_realizations g).2 fun y =>
        (e (g • y)).trans (.trans ?_ (congrArg _ (e y).symm))
    obtain ⟨s, k, k'⟩ := K.act g y
    rw [Finset.mul_sum, pow_mul, ← k'.trans (congrArg (· ^ _) (automorphy_factor_transform c Y g y))]
    refine Finset.sum_congr rfl fun z _ => (congrArg (a z * T.ev · _) k).trans ?_
    have r := T.eval_smul_transform (K.g g) (b z) (K.pt (1, y))
    rw [show T.ρ (K.g g) (b z) = b z from (forall_image_iff K (P := fun g => T.ρ g (b z) = b z)).2 (u z).2 g m] at r
    exact (congrArg (a z * ·) (((u z).1 s _).trans (congrArg (_ * ·) r))).trans (mul_left_comm _ _ _)
theorem exists_graded_family_model (J₁ n) {α β j} (h : compatible_presentation_maps D D' α β) (J : AnalyticAutomorphyFactor α j) (C : D'.LevelIndexedCoordinateFamily) {M w e : ℕ} (p : 0 < M) (d : 3 ∣ M) (wt : RationalBoxApproximation.DifferentialHeightData D' M (C.θ M) w)
    (k : T.k = w * (e + 1)) : ∃ m, Is (mul_vec_mem_valuation_ring K J₁ n) α C M m ∧ ∃ (ε : m.κ ≃ (Fin (e + 1) → Fin (C.r M))) (s : ℂ), ∀ y ∈ D.X, ∀ i,
      T.ev ((mul_vec_mem_valuation_ring K J₁ n).sec y) (m.z i) = ∏ l, C.θ M (trdeg_of_independent_coordinate_polynomials α y) (ε i l) * (s * (j y)⁻¹ ^ w) := by
  obtain ⟨s, θ, s0, hθ, b⟩ := exists_generators_and_derivations c Y real_imag_entry_realizations h J C p d wt
  obtain ⟨m, ε, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, E, core_condition_22⟩ := K.dyadic_quadratic_valuation_bound _ _ _ _ _ e b k
  replace dot_product_singleton_words := fun y i => (dot_product_singleton_words y i).trans (Finset.prod_congr rfl fun l _ => hθ y (ε i l))
  obtain ⟨ζ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := weight_submonoid.P.exists_primitive_residue_multiple ((E.finite_toSet.image Subtype.val).insert (C.ζ M)) (Set.forall_mem_insert.2
    ⟨(C.base M p d).2, Set.forall_mem_image.2 fun a _ => mem_algebraicClosure_iff.1 a.2⟩)
  refine ⟨m, ⟨fun g => ((congrArg (· ∈ m.Γ) (K.g.apply_symm_apply g)).to_iff.symm.trans (m1 _)).trans h.pow_mul_mem_of_span_mul_le, ⟨e, ε, fun x =>
    ⟨(K.pt.symm x).1 * (s * (j (K.pt.symm x).2.1)⁻¹ ^ w) ^ (e + 1), fun i => (congrArg (T.ev · _) (integral_generator_mod_prime K x)).trans
      ((m.map_zeta_ratio_inv_action i _ _).trans ?_)⟩, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩, ζ, (map_zeta_ratio_inv_action.tower_top (A := ℚ)).isAlgebraic, fun σ y y' u a q r => ?_⟩, ε, s, fun y q i =>
        (congrArg (fun z => T.ev (K.pt (1, z)) _) (retract_eq_self q)).trans (dot_product_singleton_words ⟨y, q⟩ i)⟩
  · beta_reduce
    rw [dot_product_singleton_words, pow_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_assoc, mul_comm (∏ l, _)]
    rfl
  have analytic_at_of_local_condition : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  obtain ⟨Φ, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := core_condition_22 σ _ _ (fun b t => weight_submonoid.P.lift_intertwining_and_commutation (determinant_product_equations_of_fintype _ (.inr ⟨b, t, rfl⟩)) a) (compatible_correspondences_of_level c Y real_imag_entry_realizations h J C p d q)
    (fun N => h.le (dvd_mul_right M N)) fun (y y' : D.X) ⟨v, t, t'⟩ => by
      rw [mul_one] at t'
      have := exists_projective_factor ((C.ex M σ p d (weight_submonoid.P.lift_intertwining_and_commutation (determinant_product_equations_of_fintype _ (.inl rfl)) a)).2 _ _ v t (fib_100.conjugate_period_lattice_trans t' r)).2.2 ((map_ne_zero σ).2 (analytic_at_of_local_condition y)) (analytic_at_of_local_condition y')
      simp only [← map_mul, ← hθ] at this
      exact this
  refine ⟨Φ, f1, f2, fun N A t l x x' v a b => ?_⟩
  have := map_ring_bifiltration_exp_mul_exp N A t (fun γ m => (h.pow_mul_mem_of_span_mul_le.1 (h.le (dvd_mul_left N M) m)).elim fun δ k => l _ δ k.1 ((congrArg (α * ·.1.1)
    (K.g.symm_apply_apply γ)).trans k.2)) _ _ (K.pt.symm x).1 (K.pt.symm x').1 ⟨v, a, b⟩
  rwa [Prod.mk.eta, Prod.mk.eta, K.pt.apply_symm_apply, K.pt.apply_symm_apply] at this

theorem valuation_extension_of_height (Y : IrreducibleChartCriterion) : analytic_integrality_condition_1 := fun exists_ring_maps_with_nilpotent_images real_imag_entry_realizations aeval_mem_span_of_quotient_span => by
  have affine_row_derivative : ∀ {D D' : IsHypersurfacePresentation} {α β}, compatible_presentation_maps D D' α β → ∃ j, AnalyticAutomorphyFactor α j ∧ (D = D' → α ≍ (1 : transform_compatible D.n ℚ) → j = 1) := fun h =>
    h.exists_congruent_factor.elim fun d k => let ⟨j, a, b, c, e, _, f, g⟩ := aeval_mem_span_of_quotient_span _ _ d _ k; ⟨j, ⟨a, b, c, f, g⟩, e⟩
  have J₁ : ∀ D : IsHypersurfacePresentation, AnalyticAutomorphyFactor (D := D) (D' := D) 1 1 := fun D => (affine_row_derivative compatible_presentation_identity).elim fun j k => k.2 rfl .rfl ▸ k.1
  have key : ∀ {D D' : IsHypersurfacePresentation} {α β j}, compatible_presentation_maps D D' α β → AnalyticAutomorphyFactor α j → ∀ (C : D'.LevelIndexedCoordinateFamily) {M w}, 0 < M → 3 ∣ M → RationalBoxApproximation.DifferentialHeightData D' M (C.θ M) w → ∀ e,
      ∃ (c : HomogeneousConePresentation D) (T : CompatibleLevelOperators), c.N = mollify_support_and_fderiv D.L D.y₀ ∧ T.k = w * (e + 1) ∧ Nonempty ((exists_limit_polynomial_system c Y real_imag_entry_realizations).ProjectiveBoxChart T) := fun {D D' α β j} h J C M w p d wt e => by
    obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.matrix_reduction_of_auxiliary_bounds D) (Y.matrix_reduction_of_auxiliary_bounds D')
    obtain ⟨_, θ, -, -, m⟩ := exists_generators_and_derivations c Y real_imag_entry_realizations h J C p d wt
    obtain ⟨T, k⟩ := exists_ring_maps_with_nilpotent_images (exists_limit_polynomial_system c Y real_imag_entry_realizations) _ ⟨⟨_, w, _, e, θ, m.toAnalyticParametrization, rfl⟩, exists_bounded_coeffs_of_mem_span c Y real_imag_entry_realizations h J C⟩
    have := (Y.lie_compatible_arithmetic_action D D' α ⊤ _ h.symplectic_similitude_product_transport analytic_on_complex_ball.complex_intermediate_field_bound.exists_spanning_field_generators).2.2.1
    rw [Submodule.map_top, LinearMap.range_eq_top.2 fun x => ⟨β *ᵥ x, (mulVec_mulVec _ _ _).trans (by rw [h.2.2.2, one_mulVec])⟩,
      show D.dyadic_quadratic_valuation_bound ⊤ D.y₀ = mollify_support_and_fderiv D.L D.y₀ by rw [IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, show derivation_residue_set (⊤ : RootCorootAxioms D.n) = ⊤ from top_unique fun _ _ => L.mem_derivation_residue_set_top, top_inf_eq]; rfl] at this
    exact ⟨c, T, (Nat.succ.inj (J.wr c c').1).symm.trans ((Y.wz D' M _ _ _ p d (C.base M p d).1 c' _ (h.1.2 _ exists_bounded_polynomial_coefficients)).1.trans this), k⟩
  refine ⟨fun D l D' C α M analytic_at_of_local_condition h => ?_, fun D C M p d => ?_⟩
  · choose β v using fun i => (h i).1.elim fun _ ⟨_, a, β, b, e, e', _⟩ => (⟨β, a, b, e, e'⟩ : ∃ β, compatible_presentation_maps D (D' i) (α i) β)
    choose j J _ using fun i => affine_row_derivative (v i)
    choose w wt using fun i => ((C i).base _ (h i).2.1 (h i).2.2).1.full
    choose e he using fun i => Nat.exists_eq_succ_of_ne_zero (Finset.prod_pos (s := Finset.univ.erase i) fun i _ => (wt i).1).ne'
    replace he : ∀ i, ∏ i, w i = w i * (e i + 1) := fun i => (Finset.mul_prod_erase _ w (Finset.mem_univ i)).symm.trans (congrArg _ (he i))
    obtain ⟨c, T, n, k, ⟨K⟩⟩ := key (v ⟨0, analytic_at_of_local_condition⟩) (J _) (C _) (h _).2.1 (h _).2.2 (wt _) (e ⟨0, analytic_at_of_local_condition⟩)
    exact ⟨T, mul_vec_mem_valuation_ring K (J₁ D) n, fun i => (exists_graded_family_model K _ n (v i) (J i) (C i) (h i).2.1 (h i).2.2 (wt i) (k.trans ((he _).symm.trans (he i)))).imp
      fun _ => And.left⟩
  obtain ⟨w, wt⟩ := (C.base M p d).1.full
  obtain ⟨c, T, n, k, ⟨K⟩⟩ := key compatible_presentation_identity (J₁ D) C p d wt 0
  obtain ⟨m, a, ε, s, b⟩ := exists_graded_family_model K (J₁ D) n compatible_presentation_identity (J₁ D) C p d wt k
  exact ⟨T, _, m, a, (k.trans (mul_one w)).symm ▸ wt, ε.trans (Equiv.funUnique (Fin 1) _), s, fun y q i => (b y q i).trans (by
    simp [trace_one_ne_zero_of_finite_extension, mul_comm])⟩

end finite_scale_index.integer_exponent_data.G

import P.ProductCoordinateModel_M39537
import P.ExistsCommonAlgebraicGermScaling_M80438
import P.LocalCongruenceOfIntertwining_M77392
import P.MulVecMemValuationRing_M24734
import P.ExistsPolynomialOfUnitDerivative_M11057

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PolynomialMethods.M.PolynomialCoefficients_4
open finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators PolynomialMethods.K Matrix
variable {R R' N : ℕ} {κ ι α β : Type} [Fintype κ] [Fintype ι] [WeightedAutomorphyFactor ℂ α] [WeightedAutomorphyFactor ℂ β]
theorem arithmetic_projector_data_mono {a : α} {b : β} (h : ArithmeticProjectorData ℂ R a b) (l : R ≤ R') : ArithmeticProjectorData ℂ R' a b :=
  fun j => (h j).imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).up l⟩, p.2⟩
theorem aeval_eq_zero_iff_of_prime_relation {f g : α → ℂ} (h : GeneratedDegreeBound ℂ R fun p : α × ℂ => p.2 * g p.1 - f p.1) (h' : GeneratedDegreeBound ℂ R fun p : α × ℂ => p.2) (a : α) :
    ArithmeticProjectorData ℂ R a (f a / g a) := by
  by_cases z : g a = 0
  · exact projector_data_of_specialized_root h' (div_eq_zero_iff.2 (.inr z)) ⟨1, one_ne_zero⟩
  · exact projector_data_of_specialized_root h (sub_eq_zero.2 (div_mul_cancel₀ _ z)) ⟨f a / g a + 1, show (_ + 1) * g a - f a ≠ 0 by
      rwa [add_mul, div_mul_cancel₀ _ z, one_mul, add_sub_cancel_left]⟩
theorem projective_ratio_power_formula (b : ContainsSpecialLinear_1 R) (n : Fintype.card κ ≤ R) (l : N ≤ R) (x : κ → ℂ) (i j : κ) :
    ArithmeticProjectorData ℂ (A 1 R) x (x i / x j) ∧ ∀ v : ℂ, ArithmeticProjectorData ℂ (A 1 R) (x, v) (x i ^ N * v / x j ^ N) := by
  have : ScaleDominates (det_102 b) (Fintype.card κ) 0 := ⟨n⟩
  have : ScaleDominates (det_102 b) N 0 := ⟨l⟩
  exact ⟨aeval_eq_zero_iff_of_prime_relation (f := fun x : κ → ℂ => x i) (g := fun x : κ → ℂ => x j) (P.mono (exi_101 (det_102 b) 30) (special_linear_bound_aux b 30)) (P.mono (exi_101 (det_102 b) 30) (special_linear_bound_aux b 30)) x,
    fun v => aeval_eq_zero_iff_of_prime_relation (f := fun p : (κ → ℂ) × ℂ => p.1 i ^ N * p.2) (g := fun p : (κ → ℂ) × ℂ => p.1 j ^ N) (P.mono (exi_101 (det_102 b) 30) (special_linear_bound_aux b 30))
      (P.mono (exi_101 (det_102 b) 30) (special_linear_bound_aux b 30)) (x, v)⟩
theorem exists_veronese_factorization (b : ContainsSpecialLinear_1 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card ι ≤ R) (l : N ≤ R) (ε : κ → Fin N → ι)
    {S : (ι → ℂ) × (ι → ℂ) → Prop} (h : bounded_automorphy_condition R S) :
    bounded_automorphy_condition (A 1 R) fun w : κ → ℂ => ∃ u : ι → ℂ, ∃ t : ℂ, S (u, u) ∧ t ≠ 0 ∧ ∀ i, w i = t * ∏ j, u (ε i j) := by
  have : ScaleDominates (det_102 b) (Fintype.card κ) 0 := ⟨n⟩
  have : ScaleDominates (det_102 b) (Fintype.card ι) 0 := ⟨n'⟩
  have : ScaleDominates (det_102 b) N 0 := ⟨l⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 b) h).comp
  exact bounded_relation_estimate b
theorem eval_weighted_homogeneous_scale {F : ℕ → ℕ} (g : GradedFractionGenerators F) (no : subst_hom_valuation_extension F) (de : coordinate_ratio_analyticity_and_matrix_ode F) (un : exists_common_algebraic_germ_scaling F) (definable_coordinate_bounds : parametrization_local_valuation_hypothesis F) {T : CompatibleLevelOperators} (m : T.PadicComplexRealization) (h : integer_exponent_data m R) :
    ∃ c : Alg_100, c ≠ 0 ∧ ∀ I, GermExpressionBound m (F^[5] R) (c • m.J I) := by
  classical
  obtain ⟨ξ, hξ⟩ := (no T m R h).2.1
  have c := g.exi_103 h.1
  obtain ⟨b, h1, -, h2, h3, -⟩ := id h
  have n' := NumberFieldPolynomials_5.ad (j := 0) b h2 (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations (a := 1) b (by decide))
  have n := (NumberFieldPolynomials_5.ad b (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b (NumberFieldPolynomials_5.polynomial_sum_range_bound h3) n') (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations (a := 1) b (by decide))).trans g.image_mem_of_dual_frames
  replace n' := (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic b (NumberFieldPolynomials_5.polynomial_sum_range_bound h1) n').trans g.image_mem_of_dual_frames
  choose t ht using fun (I : Fin (T.n + 1) → m.κ) (a : Fin T.n) => (T.mem_range_iff_exists_quotient _).2 ⟨1, _, _, m.map_zeta_ratio_inv_action (I a.succ), m.map_zeta_ratio_inv_action (I 0), rfl⟩
  obtain ⟨e, he⟩ : ∃ e : T.Ω →+* ℂ, ∀ f, e (T.ι f) = T.ev ξ f := ⟨_, IsFractionRing.lift_algebraMap (g := (T.ev ξ).toRingHom) hξ⟩
  have q := projective_ratio_power_formula (N := T.k * (T.n + 1)) (le_trans b c.2.1 : ContainsSpecialLinear_1 (F R)) (h1.trans c.2.1) (by omega) (smul_mixed_monomial_inl m ξ)
  have a := g.image_mem_of_dual_frames (R := F R) (j := 1)
  have r : ∀ I a, ArithmeticProjectorData ℂ (F (F R)) (smul_mixed_monomial_inl m ξ) (e (T.φ (t I a))) := fun I _ => by
    rw [ht, map_div₀, he, he]; exact arithmetic_projector_data_mono (q _ _).1 a
  refine un T m (F (F (F (F R)))) h.up _ m.J ξ _ (by omega) (by rw [Fintype.card_fun, Fintype.card_fin]; omega) hξ
    (fun I => ⟨m.lift_period_matrix I, IntegralValuations.P.transpose_mul_symplectic_form I, fun I' => ?_⟩) fun x => (m.scalar_eq_zero_of_tangent_relation x).imp fun I k =>
      right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne k.1)
  rw [← he, ← he, m.jac I _ (ht I), m.jac I' _ (ht I'), map_mul, map_mul, map_pow, map_pow, he, he, mul_div_mul_comm, div_mul_eq_mul_div,
    ← map_div₀]
  exact definable_coordinate_bounds _ _ _ (show 65536 ≤ _ by omega) (((Fintype.card_prod _ _).trans (mul_one _)).trans_le (by omega)) (show 1 ≤ _ by omega) _ _ _
    (de T m _ h.up ξ e (t I') (t I) hξ he (by rintro ⟨a, u | u⟩; exacts [r I' a u, r I a u]))
    (arithmetic_projector_data_mono ((q _ _).2 _) (by omega))
theorem diagonal_quadratic_form_bound {D : IsHypersurfacePresentation} {M k r : ℕ} {θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (h : analytic_matrix_data.AnalyticParametrization M k θ) : RationalBoxApproximation.DifferentialHeightData D M θ k := by
  obtain ⟨⟨𝒯, b, -⟩, com_109, f, -, u⟩ := h
  obtain ⟨k', w⟩ := b.full
  refine ⟨com_109, fun j g => ⟨u j g, fun ⟨P, p, e⟩ => ⟨((w.2 j g).2 ⟨P, p, e⟩).1, fun γ m y x => ?_⟩⟩⟩
  rw [e _ (local_approximation_bound.aeval_mem_valuation_subring_2 (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level m) x), e y x, pow_mul, mul_comm]
  exact (congrArg (MvPolynomial.aeval · P) (funext fun i => ((f i).2 γ m y x).trans (mul_comm _ _))).trans (exists_large_orbit_image_subset.homogeneous_aeval_mul p _ _)
theorem map_one_automorphism (D : IsHypersurfacePresentation) : ThetaOrbitSeparation D D 1 0 := ⟨fun x => by simp, ⟨by ext i j; simp [ad, Matrix.mul_apply],
  le_bot_iff.1 (Submodule.span_le.2 (by
    rintro _ ⟨x, -, y, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 ((show D.subobject_of_weighted_submodule 0 ≤ ⊥ from sInf_le ⟨fun x _ z u => by
      rw [(Submodule.mem_bot ℚ).1 u, Matrix.mulVec_zero]; exact zero_mem _, zero_mem _⟩) h), Matrix.mulVec_zero]
    exact zero_mem _))⟩, fun y u => by rwa [exists_positive_trace_ratio, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero]⟩
end PolynomialMethods.M.PolynomialCoefficients_4
namespace finite_scale_index.integer_exponent_data.G
open Matrix Complex MvPolynomial finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.valuation_polynomial_data_1
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses pairing_condition_of_abs_det_le)
open PolynomialMethods (HeightGrowthBounds ExplicitInequalities_1 mem_succ_of_bounded_iteration)
open PolynomialMethods.M (GeneratedFunctionAlgebra GermExpressionBound smul_mixed_monomial_inl dependence_mono)
open W (ProductCoordinateModel)
variable {D D' : IsHypersurfacePresentation} {c : HomogeneousConePresentation D} {Y : IrreducibleChartCriterion} {real_imag_entry_realizations : analytic_integral_condition} {T : CompatibleLevelOperators} (K : (exists_limit_polynomial_system c Y real_imag_entry_realizations).ProjectiveBoxChart T) {F : ℕ → ℕ}
theorem graded_presentation_compatibility (g : PolynomialMethods.GradedFractionGenerators F) (sc : ∀ R (m : T.PadicComplexRealization), PolynomialMethods.M.integer_exponent_data m R → ∃ c : valuation_polynomial_data_1.Alg_100, c ≠ 0 ∧ ∀ I, GermExpressionBound m (F^[5] R) (c • m.J I))
    (mul_106 : W.derivation_cut_out_in_weight_bound K.pt K.g) (J₁ n) {α β j} (h : compatible_presentation_maps D D' α β) (J : AnalyticAutomorphyFactor α j) (C : D'.LevelIndexedCoordinateFamily) {M w e R : ℕ} (s1 : HeightGrowthBounds D R) (s2 : HeightGrowthBounds D' R)
    (lv : PolynomialMethods.Ari_100 M R) (nm : PolynomialMethods.NormalizedWeightCoordinates C M (F R)) (bounded_polynomial_projection : PolynomialMethods.bounded_automorphy_condition (F R) (PolynomialMethods.joint_value_condition D'.X (C.θ M) fun y => C.θ M (exists_positive_trace_ratio (1 : transform_compatible D'.n ℚ) *ᵥ y + 0)))
    (wt : RationalBoxApproximation.DifferentialHeightData D' M (C.θ M) w) (k : T.k = w * (e + 1)) (kl : T.k ≤ F (F R)) : ∃ m, GeneratedFunctionAlgebra (mem_succ_of_bounded_iteration F R) (mul_vec_mem_valuation_ring K J₁ n) α C M m ∧
      ∃ (ε : m.κ ≃ (Fin (e + 1) → Fin (C.r M))) (s s' : ℂ), ∀ y ∈ D.X, ∀ i,
        T.ev ((mul_vec_mem_valuation_ring K J₁ n).sec y) (m.z i) = (∏ l, C.θ M (trdeg_of_independent_coordinate_polynomials α y) (ε i l) * (s * (j y)⁻¹ ^ w)) * s' := by
  obtain ⟨p, d, lm⟩ := lv
  obtain ⟨s, θ, s0, hθ, b⟩ := exists_generators_and_derivations c Y real_imag_entry_realizations h J C p d wt
  have analytic_at_of_local_condition : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have dot_product_singleton_words := fun m ε s' (f : ProductCoordinateModel K.pt K.g (h.Ari_100 M) θ (C.𝒯 M) (e := e) m ε s') (y : D.X) i =>
    (f.ev.2 y i).trans (congrArg (· * s') (Finset.prod_congr rfl fun l _ => hθ y (ε i l)))
  have v : ∀ m ε s', ProductCoordinateModel K.pt K.g (h.Ari_100 M) θ (C.𝒯 M) (e := e) m ε s' → ∀ (t : ℂˣ) (y : D.X) i, T.ev (K.pt (t, y)) (m.z i) =
      t * ((s * (j y)⁻¹ ^ w) ^ (e + 1) * s') * ∏ l, C.θ M (trdeg_of_independent_coordinate_polynomials α y) (ε i l) := fun m ε s' f t y i =>
    (congrArg (T.ev · _) ((K.sc t 1 y).trans (by rw [mul_one])).symm).trans ((m.map_zeta_ratio_inv_action i _ _).trans ((congrArg _ (dot_product_singleton_words m ε s' f y i)).trans (by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]; ring)))
  have ch := g.exi_103 s1.1
  have r1 := nm.r
  have e1 : e + 1 ≤ T.k := k ▸ Nat.le_mul_of_pos_left _ wt.1
  have r2 : C.r M ^ (e + 1) ≤ F (F (F R)) := g.pow _
  have add_le_mul_add_div := (PolynomialMethods.NumberFieldPolynomials_5.ad (j := 0) (le_trans s1.1 ch.2.1) r1 (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations (a := 1) (le_trans s1.1 ch.2.1) (by decide))).trans g.image_mem_of_dual_frames
  have mul_pow_add_sq_le : T.n ≤ R := (K.can.2.trans n).trans_le (le_trans (show Module.finrank ℝ (D.pp D.y₀) / 2 ≤ _ from
    (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))) s1.2.1.1)
  have m0 : ∀ m ε s', ProductCoordinateModel K.pt K.g (h.Ari_100 M) θ (C.𝒯 M) (e := e) m ε s' → PolynomialMethods.M.integer_exponent_data m (F (F (F (F R)))) := fun m ε s' f => by
    have n1 : Fintype.card m.κ = C.r M ^ (e + 1) := (Fintype.card_congr ε).trans (by simp)
    have power_growth_estimate_of_le_pow := f.deg
    have z := fun y => mul_ne_zero (pow_ne_zero (e + 1) (analytic_at_of_local_condition y)) f.ev.1
    rw [Fintype.card_fin] at power_growth_estimate_of_le_pow
    refine ⟨show 65536 ≤ _ by omega, by omega, by omega, by omega, by omega, (congrArg (PolynomialMethods.bounded_automorphy_condition _) (funext fun x => propext ⟨?_, ?_⟩)).mp
      (PolynomialMethods.K.P.expression_bound_condition_mono (PolynomialMethods.M.PolynomialCoefficients_4.exists_veronese_factorization (R := F (F (F R))) (show 65536 ≤ _ by omega) (by omega) ((Fintype.card_fin _).trans_le (by omega))
        (by omega) ε (PolynomialMethods.K.P.expression_bound_condition_mono bounded_polynomial_projection (by omega))) g.image_mem_of_dual_frames)⟩
    · rintro ⟨u, t, ⟨y, o, r, _, tendsto_inv_pow_at_top_zero, -, q⟩, t0, a⟩
      obtain ⟨y, rfl⟩ := lie_bracket_intertwining h o
      obtain rfl : u = _ := congrArg Prod.fst q
      refine ⟨K.pt (.mk0 _ (div_ne_zero (mul_ne_zero t0 (pow_ne_zero (e + 1) tendsto_inv_pow_at_top_zero)) (z y)), y), funext fun i => (v m ε s' f _ y i).trans ?_⟩
      simp only [a, Units.val_mk0, div_mul_cancel₀ _ (z y), Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_fin]
      exact mul_assoc _ _ _
    rintro ⟨x, rfl⟩
    obtain ⟨⟨t, y⟩, rfl⟩ := K.pt.surjective x
    exact ⟨_, _, ⟨_, h.1.2 _ y.2, 1, 1, one_ne_zero, one_ne_zero, by simp only [L.trace_ratio_one, one_mulVec, add_zero, one_smul]; rfl⟩,
      mul_ne_zero t.ne_zero (z y), v m ε s' f t y⟩
  obtain ⟨m, ε, s', f, ad_cube_apply_eq_ad_apply, E, e2, core_condition_22⟩ := mul_106 _ _ _ _ _ e _ b k fun m ε f => sc _ m (m0 m ε _ f)
  have scaled_product_le_constant : F^[5] (F (F (F (F R)))) ≤ mem_succ_of_bounded_iteration F R := g.homogeneous_relation_matrix 9
  have key : ∀ σ y y' u, σ (C.ζ M) = C.ζ M → (∀ c ∈ E, σ c.1 = c.1) → C.GaloisLevelCompatibility σ y y' u → ConjugatePeriodLattice M (u M) 1 → ∃ Φ, T.compatible_automorphisms σ Φ ∧
      (∀ i, Φ (m.z i) = m.z i) ∧ ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.norm_kronecker_eq_mul N, α * (mul_vec_mem_valuation_ring K J₁ n).mat g = pairing_condition_of_abs_det_le γ.1 * α → g ∈ A) →
        ∀ x x' v, C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α ((mul_vec_mem_valuation_ring K J₁ n).pr x)) (trdeg_of_independent_coordinate_polynomials α ((mul_vec_mem_valuation_ring K J₁ n).pr x')) v → ConjugatePeriodLattice (M * N) (v (M * N)) (u (M * N)) →
          ∃ s : ℂˣ, T.orbit_approximation σ Φ A x (s • x') := fun σ y y' u a a' q r => by
    obtain ⟨Φ, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := core_condition_22 σ _ _ a' (compatible_correspondences_of_level c Y real_imag_entry_realizations h J C p d q)
      (fun N => h.le (dvd_mul_right M N)) fun (y y' : D.X) ⟨v, t, t'⟩ => by
        rw [mul_one] at t'
        have := exists_projective_factor ((C.ex M σ p d a).2 _ _ v t (fib_100.conjugate_period_lattice_trans t' r)).2.2 ((map_ne_zero σ).2 (analytic_at_of_local_condition y)) (analytic_at_of_local_condition y')
        simp only [← map_mul, ← hθ] at this
        exact this
    refine ⟨Φ, f1, f2, fun N A t l x x' v a b => ?_⟩
    have := map_ring_bifiltration_exp_mul_exp N A t (fun γ m => (h.pow_mul_mem_of_span_mul_le.1 (h.le (dvd_mul_left N M) m)).elim fun δ k => l _ δ k.1 ((congrArg (α * ·.1.1)
      (K.g.symm_apply_apply γ)).trans k.2)) _ _ (K.pt.symm x).1 (K.pt.symm x').1 ⟨v, a, b⟩
    rwa [Prod.mk.eta, Prod.mk.eta, K.pt.apply_symm_apply, K.pt.apply_symm_apply] at this
  obtain ⟨ζ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := weight_submonoid.P.exists_primitive_residue_multiple ((E.finite_toSet.image Subtype.val).insert (C.ζ M)) (Set.forall_mem_insert.2
    ⟨(C.base M p d).2, Set.forall_mem_image.2 fun a _ => mem_algebraicClosure_iff.1 a.2⟩)
  exact ⟨m, ⟨⟨PolynomialMethods.M.height_growth_bounds_mono_1 s1, PolynomialMethods.M.height_growth_bounds_mono_1 s2, ⟨p, d, by omega⟩, ⟨(m0 m ε _ f).up, fun I => (ad_cube_apply_eq_ad_apply I).up scaled_product_le_constant⟩, h.exists_congruent_factor⟩,
    ⟨fun g => ((congrArg (· ∈ m.Γ) (K.g.apply_symm_apply g)).to_iff.symm.trans (f.norm_kronecker_eq_mul _)).trans h.pow_mul_mem_of_span_mul_le, ⟨e, ε, fun x =>
      ⟨_, fun i => (congrArg (T.ev · _) (K.pt.apply_symm_apply x).symm).trans (v m ε s' f (K.pt.symm x).1 (K.pt.symm x).2 i)⟩,
      fun A _ => A.card_le_univ.trans ((Nat.le_succ _).trans f.deg.ge), f.exists_bounded_eliminant_of_invariant_family⟩, ζ, (map_zeta_ratio_inv_action.tower_top (A := ℚ)).isAlgebraic,
      fun σ y y' u a => key σ y y' u (weight_submonoid.P.lift_intertwining_and_commutation (determinant_product_equations_of_fintype _ (.inl rfl)) a) fun b t => weight_submonoid.P.lift_intertwining_and_commutation (determinant_product_equations_of_fintype _ (.inr ⟨b, t, rfl⟩)) a⟩,
    fun σ y y' u a => key σ y y' u (a _ (dependence_mono nm.ζ)) fun b t => a _ (dependence_mono (PolynomialMethods.K.P.dependent_map (algebraMap valuation_polynomial_data_1.Alg_100 ℂ) (e2 b t)) scaled_product_le_constant)⟩,
    ε, s, s', fun y q i => (congrArg (fun z => T.ev (K.pt (1, z)) _) (retract_eq_self q)).trans (dot_product_singleton_words m ε s' f ⟨y, q⟩ i)⟩
theorem valuation_condition_of_irreducible_chart (Y : IrreducibleChartCriterion) (real_imag_entry_realizations : analytic_integral_condition) (aeval_mem_span_of_quotient_span : polynomial_method_condition_1) {S : DerivationEmbeddingInvariance} (g : PolynomialMethods.GradedFractionGenerators F) (nm : ExplicitInequalities_1 F S) (no : PolynomialMethods.M.subst_hom_valuation_extension F) (de : PolynomialMethods.M.coordinate_ratio_analyticity_and_matrix_ode F)
    (un : PolynomialMethods.M.exists_common_algebraic_germ_scaling F) (definable_coordinate_bounds : PolynomialMethods.M.parametrization_local_valuation_hypothesis F) : PolynomialMethods.M.simultaneous_projective_realization (mem_succ_of_bounded_iteration F) S ∧ PolynomialMethods.M.analytic_integrality_condition (mem_succ_of_bounded_iteration F) S := by
  have sc := fun (T : CompatibleLevelOperators) R (m : T.PadicComplexRealization) => PolynomialMethods.M.PolynomialCoefficients_4.eval_weighted_homogeneous_scale (R := R) g no de un definable_coordinate_bounds m
  have bounded_polynomial_projection := fun D M R (s : HeightGrowthBounds D R) (l : PolynomialMethods.Ari_100 M R) => nm.transfer_invariant_valuation_predicate D D 1 0 M M R s s l l (fun i j => by
    rw [one_apply]; split_ifs; exacts [Int.cast_one (R := ℚ) ▸ PolynomialMethods.M.dependent_of_int_abs_le_one s.1 le_rfl, Int.cast_zero (R := ℚ) ▸ PolynomialMethods.M.dependent_of_int_abs_le_one s.1 zero_le_one])
    (fun _ => show PolynomialMethods.is_dependent_over_set R (0 : ℝ) from Int.cast_zero (R := ℝ) ▸ PolynomialMethods.M.dependent_of_int_abs_le_one s.1 zero_le_one) (PolynomialMethods.M.PolynomialCoefficients_4.map_one_automorphism D)
  have affine_row_derivative : ∀ {D D' : IsHypersurfacePresentation} {α β}, compatible_presentation_maps D D' α β → ∃ j, AnalyticAutomorphyFactor α j ∧ (D = D' → α ≍ (1 : transform_compatible D.n ℚ) → j = 1) := fun h =>
    h.exists_congruent_factor.elim fun d k => let ⟨j, a, b, c, e, _, f, g⟩ := aeval_mem_span_of_quotient_span _ _ d _ k; ⟨j, ⟨a, b, c, f, g⟩, e⟩
  have J₁ : ∀ D : IsHypersurfacePresentation, AnalyticAutomorphyFactor (D := D) (D' := D) 1 1 := fun D => (affine_row_derivative compatible_presentation_identity).elim fun j k => k.2 rfl .rfl ▸ k.1
  have key : ∀ {D D' : IsHypersurfacePresentation} {α β j}, compatible_presentation_maps D D' α β → AnalyticAutomorphyFactor α j → ∀ (C : D'.LevelIndexedCoordinateFamily) {M w}, 0 < M → 3 ∣ M → RationalBoxApproximation.DifferentialHeightData D' M (C.θ M) w → ∀ e,
      ∃ (c : HomogeneousConePresentation D) (T : CompatibleLevelOperators), c.N = mollify_support_and_fderiv D.L D.y₀ ∧ T.k = w * (e + 1) ∧ ∃ K : (exists_limit_polynomial_system c Y real_imag_entry_realizations).ProjectiveBoxChart T, W.derivation_cut_out_in_weight_bound K.pt K.g := fun {D D' α β j} h J C M w p d wt e => by
    obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.matrix_reduction_of_auxiliary_bounds D) (Y.matrix_reduction_of_auxiliary_bounds D')
    obtain ⟨_, θ, -, -, m⟩ := exists_generators_and_derivations c Y real_imag_entry_realizations h J C p d wt
    obtain ⟨T, k⟩ := W.exists_level_operators_of_finite_stabilizer (exists_limit_polynomial_system c Y real_imag_entry_realizations) _ ⟨⟨_, w, _, e, θ, m.toAnalyticParametrization, rfl⟩, exists_bounded_coeffs_of_mem_span c Y real_imag_entry_realizations h J C⟩
    have := (Y.lie_compatible_arithmetic_action D D' α ⊤ _ h.symplectic_similitude_product_transport analytic_on_complex_ball.complex_intermediate_field_bound.exists_spanning_field_generators).2.2.1
    rw [Submodule.map_top, LinearMap.range_eq_top.2 fun x => ⟨β *ᵥ x, (mulVec_mulVec _ _ _).trans (by rw [h.2.2.2, one_mulVec])⟩,
      show D.dyadic_quadratic_valuation_bound ⊤ D.y₀ = mollify_support_and_fderiv D.L D.y₀ by rw [IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, show derivation_residue_set (⊤ : RootCorootAxioms D.n) = ⊤ from top_unique fun _ _ => L.mem_derivation_residue_set_top, top_inf_eq]; rfl] at this
    exact ⟨c, T, (Nat.succ.inj (J.wr c c').1).symm.trans ((Y.wz D' M _ _ _ p d (C.base M p d).1 c' _ (h.1.2 _ exists_bounded_polynomial_coefficients)).1.trans this), k⟩
  refine ⟨fun D R l D' α M analytic_at_of_local_condition lR s h => ?_, fun D M R s l => ?_⟩
  · choose β v using fun i => (h i).1.elim fun _ ⟨_, a, β, b, e, e', _⟩ => (⟨β, a, b, e, e'⟩ : ∃ β, compatible_presentation_maps D (D' i) (α i) β)
    choose j J _ using fun i => affine_row_derivative (v i)
    have N := fun i => nm.nm _ _ R (h i).2.1 (h i).2.2
    choose w wl wt using fun i => (N i).bs
    replace wt := fun i => PolynomialMethods.M.PolynomialCoefficients_4.diagonal_quadratic_form_bound (wt i)
    choose e he using fun i => Nat.exists_eq_succ_of_ne_zero (Finset.prod_pos (s := Finset.univ.erase i) fun i _ => (wt i).1).ne'
    replace he : ∀ i, ∏ i, w i = w i * (e i + 1) := fun i => (Finset.mul_prod_erase _ w (Finset.mem_univ i)).symm.trans (congrArg _ (he i))
    obtain ⟨c, T, n, k, K, mul_106⟩ := key (v ⟨0, analytic_at_of_local_condition⟩) (J _) _ (h _).2.2.1 (h _).2.2.2.1 (wt _) (e ⟨0, analytic_at_of_local_condition⟩)
    have ch := g.exi_103 s.1
    exact ⟨T, mul_vec_mem_valuation_ring K (J₁ D) n, fun i => (graded_presentation_compatibility K g (sc T) mul_106 _ n (v i) (J i) _ s (h i).2.1 (h i).2.2 (N i) (bounded_polynomial_projection _ _ _ (h i).2.1 (h i).2.2)
      (wt i) (k.trans ((he _).symm.trans (he i))) ((k.trans (he _).symm).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ => wl i).trans
        (g.pow _ le_rfl ((Finset.card_fin l).trans_le (by omega)))))).imp fun _ => And.left⟩
  obtain ⟨w, wl, wt⟩ := (nm.nm D M R s l).bs
  replace wt := PolynomialMethods.M.PolynomialCoefficients_4.diagonal_quadratic_form_bound wt
  obtain ⟨c, T, n, k, K, mul_106⟩ := key compatible_presentation_identity (J₁ D) _ l.1 l.2.1 wt 0
  obtain ⟨m, a, ε, t, t', b⟩ := graded_presentation_compatibility K g (sc T) mul_106 (J₁ D) n compatible_presentation_identity (J₁ D) _ s s l (nm.nm D M R s l) (bounded_polynomial_projection D M R s l) wt k
    ((k.trans (mul_one w)).trans_le (wl.trans (g.m768693 _)))
  exact ⟨T, _, m, ⟨a, rfl⟩, (k.trans (mul_one w)).symm ▸ wt, ε.trans (Equiv.funUnique (Fin 1) _), t * t', fun y q i => (b y q i).trans
    ((congrArg (· * t') (by simp [trace_one_ne_zero_of_finite_extension, mul_comm])).trans (mul_right_comm t _ t'))⟩
end finite_scale_index.integer_exponent_data.G

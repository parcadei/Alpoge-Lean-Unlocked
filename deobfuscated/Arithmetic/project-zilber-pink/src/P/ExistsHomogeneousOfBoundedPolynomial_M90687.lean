import P.WeightedIrreducibilityBounds_M35247
import P.ExistsFiniteBihomogeneousRelations_M80259
import P.IntegralFieldRealization_M81082
import P.ExistsUniformValuationBoundOfIsAlgebra_M42333
import P.FinrankAdjoinLeCardOfGaloisLabels_M71608
import P.HolomorphicBoundOfPolynomialMul_M98786
import P.FieldTowerPolynomialCriterion_M77839

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.ContinuousPolynomial_3
open finite_scale_index finite_scale_index.IsHypersurfacePresentation MvPolynomial Matrix finite_scale_index.W.IntegralPolynomials_2 finite_scale_index.polynomial_differential_condition_15.A finite_scale_index.polynomial_differential_condition_15.K finite_scale_index.polynomial_differentiation_condition_1.field_predicate finite_scale_index.analytic_on_complex_ball.P Filter Topology
open W (Int compatible_level_coordinates differential_anticommutes_with_action)
open polynomial_differentiation_condition_1.U (exists_nonzero_specialization_denominator cone_rename_of_weight_one)
theorem intermediate_valuation_condition_holds_2 : intermediate_valuation_condition_3 := by
  intro e Δ A κ _ Y z V minimal_relation_of_independent_eval hd ⟨M, ind⟩ x hx j P hP v
  classical
  have : IsDomain (BoundedProductRing Y 1 z) := bounded_product_ring_is_domain minimal_relation_of_independent_eval (by_contra fun hn => one_ne_zero (ind 0 1 (isHomogeneous_one _ _) fun y hy => absurd ⟨y, hy⟩ hn))
  obtain ⟨a, nn⟩ := K.NormalizedWeightCoordinates.exists_finite_order_perturbation (Y := Y) (z := z) hd
  refine restriction_eq_zero_iff_vanishes.1 ((weighted_matrix_eq_zero_iff hP).2 v) x (by_contra fun n => ?_)
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem
    (s := (nn.exi_113 (weighted_derivative_sequence a x ∘ some)).toFinset.image fun v => LinearMap.ker (dotProductBilin ℂ ℂ (v - x))) fun m => by
      obtain ⟨v, v1, v2⟩ := Finset.mem_image.1 m
      exact n (sub_eq_zero.1 (dotProduct_eq_zero _ fun w => v2.ge (Submodule.mem_top (x := w))) ▸ ((Set.Finite.mem_toFinset _).1 v1).1))
  obtain ⟨-, n, n1, H, local_congruence_of_intertwining, exists_monic_division_degree_bound⟩ := exists_map_of_cone_preserving hd _ ((algebraic_independent_iff_eval_matrix (Y := Y) (u := z) (g := L fun p => M p.1 p.2) (linear_form_is_homogeneous_3 _)).2 (by
    simp only [eval_linear_form_1]; exact ind)) 1 (L (weighted_coloring_bound a b)) (fun o => by rw [extend_one_1]; exact linear_form_is_homogeneous_3 _ o) nn
  have hH := homogeneous_linear_substitution (weighted_coloring_bound a b) (show H.IsHomogeneous n by simpa only [extend_one_1, mul_one, IsHomogeneous] using local_congruence_of_intertwining.hom)
  obtain ⟨w, tez_100, twm_100⟩ := up (L (weighted_coloring_bound a b)) (fun T t s => nn T t fun j => s (some j)) (weighted_derivative_sequence (weighted_coloring_bound a b) x) fun F hF => by
    obtain ⟨G, rfl⟩ := (exists_monic_division_degree_bound F).1 hF
    rw [map_mul, ← eval_aeval_eq_eval_weighted_derivative_sequence, hx n n1 _ hH ((weighted_matrix_eq_zero_iff hH).1 ((exists_monic_division_degree_bound H).2 dvd_rfl)), zero_mul]
  simp only [eval_linear_form_1] at twm_100
  refine hb (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2
    ⟨tez_100, funext fun j => twm_100 (some j)⟩))) (show (w - x) ⬝ᵥ b = 0 from ?_))
  rw [dotProduct_comm, dotProduct_sub]
  exact sub_eq_zero.2 (twm_100 none)

section
variable {A κ : Type} [Fintype κ] {Y : Set A} {k : ℕ} {z : A → κ → ℂ} {f : A → ℂ}
theorem period_growth_of_domain {u : A → Option κ → ℂ} [IsDomain (BoundedProductRing Y (exists_nonarchimedean_approximation k) u)] (all : ∀ T, SubspaceDivisorData T → (∀ i, bilinear_indexed_matrix Y (exists_nonarchimedean_approximation k) u (X (some i)) ∈ T) → ∀ x, x ∈ T)
    (pt : ∀ R, bilinear_indexed_matrix Y (exists_nonarchimedean_approximation k) u (rename some R) ≠ 0 → ∃ x ∈ PeriodGrowthBounds Y (exists_nonarchimedean_approximation k) u, eval x (rename some R) ≠ 0 ∧ ∀ x' ∈ hypersurface_coefficient_family Y (exists_nonarchimedean_approximation k) u,
      x' ∘ some = x ∘ some → x' = x) : ∃ P Q : MvPolynomial κ ℂ, bilinear_indexed_matrix Y (exists_nonarchimedean_approximation k) u (rename some Q) ≠ 0 ∧
        bilinear_indexed_matrix Y (exists_nonarchimedean_approximation k) u (X none) * bilinear_indexed_matrix Y (exists_nonarchimedean_approximation k) u (rename some Q) = bilinear_indexed_matrix Y (exists_nonarchimedean_approximation k) u (rename some P) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = bilinear_indexed_matrix Y (exists_nonarchimedean_approximation k) u := ⟨_, rfl⟩
  have exists_injective_matrix_extension : Function.Surjective Φ.toRingHom := hΦ ▸ bilinear_matrix_surjective
  have pi : ∀ P, Φ P = 0 ↔ ∀ x ∈ PeriodGrowthBounds Y (exists_nonarchimedean_approximation k) u, eval x P = 0 := fun P => hΦ ▸ cayley_transform_eq_iff
  let S := (Φ.comp (rename some)).range
  haveI : Algebra.IsIntegral S (BoundedProductRing Y (exists_nonarchimedean_approximation k) u) := ⟨integral_of_subalgebra_generators _ all S fun i => ⟨⟨_, X i, rfl⟩, hΦ ▸ congrArg Φ (rename_X _ i)⟩⟩
  haveI : Algebra.FiniteType ℂ (BoundedProductRing Y (exists_nonarchimedean_approximation k) u) := .of_surjective Φ exists_injective_matrix_extension
  haveI := Algebra.FiniteType.of_restrictScalars_finiteType ℂ S (BoundedProductRing Y (exists_nonarchimedean_approximation k) u)
  haveI : Module.Finite S (BoundedProductRing Y (exists_nonarchimedean_approximation k) u) := Algebra.IsIntegral.finite
  haveI : CharZero S := charZero_of_injective_algebraMap (algebraMap ℂ S).injective
  obtain ⟨⟨_, R, rfl⟩, tendsto_inv_pow_at_top_zero, H⟩ := exists_nonzero_specialization_denominator S (BoundedProductRing Y (exists_nonarchimedean_approximation k) u)
  obtain ⟨x, x1, deformed_anticommutator, paired_splitting_comparison⟩ := pt R (by rw [← hΦ]; exact fun z => tendsto_inv_pow_at_top_zero (Subtype.ext z))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : BoundedProductRing Y (exists_nonarchimedean_approximation k) u →+* ℂ, ∀ P, ψ (Φ P) = eval x P := ⟨Φ.toRingHom.liftOfSurjective exists_injective_matrix_extension
    ⟨eval x, fun P z => (pi P).1 z x x1⟩, Φ.toRingHom.liftOfRightInverse_comp_apply _ _ _⟩
  obtain ⟨⟨_, P, rfl⟩, ⟨_, Q, rfl⟩, q0, e⟩ := H ψ ((hψ _).trans_ne deformed_anticommutator) (fun ψ' c => by
    have e2 : ∀ Q, ψ' (Φ (rename some Q)) = eval x (rename some Q) := fun Q => (c ⟨_, Q, rfl⟩).trans (hψ _)
    have spe_100 : ∀ P, ψ' (Φ P) = eval (fun o => ψ' (Φ (X o))) P := RingHom.congr_fun (ringHom_ext (f := ψ'.comp Φ.toRingHom)
      (g := eval fun o => ψ' (Φ (X o))) (fun c => by
        have := e2 (C c)
        rw [rename_C, eval_C] at this
        exact this.trans (eval_C c).symm) fun o => (eval_X (f := fun o => ψ' (Φ (X o))) o).symm)
    have := paired_splitting_comparison (fun o => ψ' (Φ (X o))) (fun P z => by rw [← spe_100, (pi P).2 z, map_zero])
      (funext fun i => by
        have := e2 (X i)
        rwa [rename_X, eval_X] at this)
    exact RingHom.ext (exists_injective_matrix_extension.forall.2 fun P => (spe_100 P).trans ((congrArg (eval · P) this).trans (hψ P).symm))) (Φ (X none))
  rw [← hΦ]
  exact ⟨P, Q, fun z => q0 (Subtype.ext z), e⟩
theorem valuation_eval_degree_bound {u : A → Option κ → ℂ} [IsDomain (BoundedProductRing Y (exists_nonarchimedean_approximation k) u)] (all : ∀ T, SubspaceDivisorData T → (∀ i, bilinear_indexed_matrix Y (exists_nonarchimedean_approximation k) u (X (some i)) ∈ T) → ∀ x, x ∈ T)
    (pt : ∀ R, bilinear_indexed_matrix Y (exists_nonarchimedean_approximation k) u (rename some R) ≠ 0 → ∃ x ∈ PeriodGrowthBounds Y (exists_nonarchimedean_approximation k) u, eval x (rename some R) ≠ 0 ∧ ∀ x' ∈ hypersurface_coefficient_family Y (exists_nonarchimedean_approximation k) u,
      x' ∘ some = x ∘ some → x' = x) : ∃ (i : ℕ) (P Q : MvPolynomial κ ℂ), P.IsHomogeneous (i + k) ∧ Q.IsHomogeneous i ∧
        (∃ y ∈ Y, eval (u y ∘ some) Q ≠ 0) ∧ ∀ y ∈ Y, u y none * eval (u y ∘ some) Q = eval (u y ∘ some) P := by
  obtain ⟨P, Q, q0, e⟩ := period_growth_of_domain all pt
  have weighted_product_pos_and_bound := cone_rename_of_weight_one (Y := Y) (w := exists_nonarchimedean_approximation k) (u := u) (ι := some) fun _ => rfl
  rw [← map_mul, ← sub_eq_zero, ← map_sub, eval_germ_of_proportional_coordinates, map_sub, map_mul, sub_eq_zero, weighted_product_pos_and_bound, weighted_product_pos_and_bound] at e
  rw [Ne, eval_germ_of_proportional_coordinates, weighted_product_pos_and_bound] at q0
  obtain ⟨i, -, y, hy⟩ := exists_maximal_cone_degree Y 1 (u · ∘ some) Q q0
  rw [cone_coeff_eq_eval_weighted_component] at hy
  refine ⟨i, weightedHomogeneousComponent 1 (i + k) P, weightedHomogeneousComponent 1 i Q,
    weightedHomogeneousComponent_isWeightedHomogeneous (i + k) P, weightedHomogeneousComponent_isWeightedHomogeneous i Q,
    ⟨y, y.2, hy⟩, fun y m => ?_⟩
  have := congrArg (Polynomial.coeff · (i + k)) (congrFun e ⟨y, m⟩)
  beta_reduce at this
  rwa [Pi.mul_apply, homogeneous_aeval_mul_variable Y (exists_nonarchimedean_approximation k) u (j := k) (isWeightedHomogeneous_X ℂ (exists_nonarchimedean_approximation k) none), eval_X, mul_assoc,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_C_mul, cone_coeff_eq_eval_weighted_component, cone_coeff_eq_eval_weighted_component] at this
omit [Fintype κ] in
theorem exists_expression_of_generated_algebra {σ 𝔄 : Type} [CommRing 𝔄] [IsDomain 𝔄] [Algebra ℂ 𝔄] (Φ : MvPolynomial σ ℂ →ₐ[ℂ] 𝔄) (exists_injective_matrix_extension : Function.Surjective Φ) (ι : κ → σ)
    (al : ∀ T, SubspaceDivisorData T → (∀ i, Φ (X (ι i)) ∈ T) → ∀ x, x ∈ T) {χ} (c : Φ χ ≠ 0) : ∃ h q, Φ (rename ι h) ≠ 0 ∧ Φ (rename ι h - χ * q) = 0 := by
  obtain ⟨⟨_, h, rfl⟩, h0, q, hq⟩ := (integral_of_subalgebra_generators _ al (Φ.comp (rename ι)).range (fun i => ⟨⟨_, X i, rfl⟩, congrArg Φ (rename_X _ i)⟩)
    (Φ χ)).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero c)
  obtain ⟨q, rfl⟩ := exists_injective_matrix_extension q
  exact ⟨h, q, fun e => h0 (Subtype.ext e), by rw [map_sub, map_mul]; exact sub_eq_zero.2 hq⟩
theorem integrable_of_matrix_transform {τ : Type} [Fintype τ] {M : Matrix τ κ ℂ} (h : Int Y Set.univ k f fun y => M *ᵥ z y) : Int Y Set.univ k f z := by
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h
  refine ⟨P.map (aeval (L fun p => M p.1 p.2)).toRingHom, p1.map _, fun m => ⟨?_, fun _ => trivial⟩, fun y m => ?_⟩
  · rw [p1.natDegree_map, Polynomial.coeff_map]
    exact homogeneous_linear_substitution _ (p2 m).1
  · rw [Polynomial.eval₂_map]
    exact (congrArg (P.eval₂ · _) (RingHom.ext (eval_aeval_eq_eval_weighted_derivative_sequence _ _))).trans (projection_eq_of_bracket_eq_zero y m)
theorem exists_norm_le_mul_pow (h : Int Y Set.univ k f z) (n : ∀ y ∈ Y, z y ≠ 0) : ∃ C : ℝ, ∀ y ∈ Y, ‖f y‖ ≤ C * ‖z y‖ ^ k := by
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h
  obtain ⟨C, c⟩ := polynomial_differential_condition_15.V.derivation_coordinate_valuation P p1 0
  obtain ⟨ε, e0, c⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 c
  refine ⟨C / ε ^ k, fun y m => ?_⟩
  have z0 := norm_pos_iff.2 (n y m)
  have l : ‖((ε / ‖z y‖ : ℝ) : ℂ)‖ = ε / ‖z y‖ := Complex.norm_of_nonneg (div_pos e0 z0).le
  have := c (x := ((ε / ‖z y‖ : ℝ) : ℂ) • z y) (by rw [mem_closedBall_zero_iff, norm_smul, l, div_mul_cancel₀ _ z0.ne']) _
    ((W.ValuedFieldIntegration.eval_weighted_homogeneous_smul_1 (RingHom.id ℂ) (fun m => (p2 m).1) _ (f y) (z y)).trans (mul_eq_zero_of_right _ (projection_eq_of_bracket_eq_zero y m)))
  rwa [norm_mul, norm_pow, l, div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos z0 k), ← le_div_iff₀' (pow_pos e0 k),
    ← div_mul_eq_mul_div] at this
omit [Fintype κ] in
theorem integral_of_prime_tests {n : ℕ} {p : Fin n → MvPolynomial κ ℂ} (h : ∀ i, (p i).IsHomogeneous ((n - i) * k))
    (e : ∀ y ∈ Y, f y ^ n + ∑ i, eval (z y) (p i) * f y ^ (i : ℕ) = 0) : Int Y Set.univ k f z := by
  refine is_adjoint_weight_basis.PolynomialRelations_8.hint (Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt p)) fun y m l _ => ?_
  rw [← mul_zero ((l ^ k) ^ n), ← e y m, mul_add, Finset.mul_sum]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, mul_pow]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [ev_algebra_map_mul (h i), mul_comm _ k, pow_mul, ← pow_sub_mul_pow (l ^ k) i.2.le]
  ring
end

variable {D : IsHypersurfacePresentation} {M w r j d δ : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {f g : complex_coordinate_condition D.n ℝ → ℂ} {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} {cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ}
variable (D M w z) in
structure BasePointFreeForms : Prop where
  m0 : 0 < M
  ad_cube_apply_eq_ad_apply : 3 ∣ M
  wei_121 : 0 < w
  exists_valuation_comparison_family : ∀ i, D.OrthogonalTripotentDecomposition M w (z · i)
  ne : ∀ y ∈ D.X, z y ≠ 0
  norm_sq_mul_pow_le_sum_of_squares : ∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k
  sep : ∀ x ∈ D.X, ∀ x' ∈ D.X, SiegelGeometry.HomogeneousEliminationData (z x) (z x') → ∃ γ ∈ D.norm_kronecker_eq_mul M, x' = arithmeticAction_1 γ x
theorem BasePointFreeForms.ev (S : BasePointFreeForms D M w z) {P : MvPolynomial (Fin r) ℂ} (h : P.IsHomogeneous j) : D.OrthogonalTripotentDecomposition M (w * j) fun y => eval (z y) P := by
  exact homogeneous_eval_tripotent_decomposition (wt := 1) (by simpa using S.exists_valuation_comparison_family) h
theorem BasePointFreeForms.auxiliary_polynomial_substitution_1 (S : BasePointFreeForms D M w z) (hf : D.OrthogonalTripotentDecomposition M (w * j) f) : polynomial_differential_condition_15.K.OrthogonalMatrixSplitting M w z (exists_nonarchimedean_approximation j) (fun y o => o.elim (f y) (z y)) some := by
  exact ⟨fun o => by cases o; exacts [hf, by simpa using S.exists_valuation_comparison_family _], fun _ => rfl, fun _ _ => rfl⟩
variable (c : ConvexCoordinateChart D β cd)
include c
theorem le_of_le_off_zero {a b : complex_coordinate_condition D.n ℝ → ℝ} (ha : ContinuousOn a D.X) (hb : ContinuousOn b D.X) (hg : D.DifferentiablePointGerm g) (symmetric_shear_conjugation : ∃ y ∈ D.X, g y ≠ 0)
    (h : ∀ y ∈ D.X, g y ≠ 0 → a y ≤ b y) : ∀ y ∈ D.X, a y ≤ b y := by
  intro y m
  obtain ⟨x, x1, deformed_anticommutator⟩ := symmetric_shear_conjugation
  have o := c.op.mem_nhds (c.inv y m).1
  have t : ∀ a : complex_coordinate_condition D.n ℝ → ℝ, ContinuousOn a D.X → Tendsto (fun v => a (polynomial_differential_condition_15.field_range_le_of_ratios_generate D β v)) (𝓝 (cd y)) (𝓝 (a y)) := fun a ha =>
    ((ha.comp c.cp fun v q => (c.mem v q).1).continuousAt o).tendsto.mono_right (congrArg (fun x => 𝓝 (a x)) (c.inv y m).2).le
  refine le_of_tendsto_of_tendsto_of_frequently (t a ha) (t b hb) fun n => deformed_anticommutator ?_
  rw [← (c.inv x x1).2]
  refine (c.ana_103 hg).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.commuting_span_involution_bound.isPreconnected (c.inv y m).1 ?_ (c.inv x x1).1
  filter_upwards [n, o] with v a q
  exact by_contra fun e => a (h _ (c.mem v q).1 e)
theorem BasePointFreeForms.exists_homogeneous_of_bounded_polynomial (S : BasePointFreeForms D M w z) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (h_loc_2298 : analytic_on_complex_ball.analytic_matrix_hypothesis) (real_imag_entry_realizations : is_adjoint_weight_basis.absolute_value_condition_56) {R 𝒟 : MvPolynomial (Fin r) ℂ} (hR : R.IsHomogeneous (δ + d))
    (h_loc_11149 : 𝒟.IsHomogeneous δ) (d0 : ∃ y ∈ D.X, eval (z y) 𝒟 ≠ 0)
    (h : Int {y ∈ D.X | eval (z y) 𝒟 ≠ 0} Set.univ d (fun y => eval (z y) R / eval (z y) 𝒟) z) :
    ∃ φ, D.OrthogonalTripotentDecomposition M (w * d) φ ∧ ∀ y ∈ D.X, eval (z y) R = φ y * eval (z y) 𝒟 := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_pow h fun y m => S.ne y m.1
  have a := S.ev hR
  have b := S.ev h_loc_11149
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ContinuousOn (fun y => C * ‖z y‖ ^ d) D.X :=
    continuousOn_const.mul ((continuousOn_pi.2 fun i => c.continuous_at_gram_of_coordinates (S.exists_valuation_comparison_family i).1.1).norm.pow d)
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := real_imag_entry_realizations _ _ _ _ c.op c.commuting_span_involution_bound.isPreconnected (c.integral_of_derivation_valuation_bounds.1 a.1.1) (c.integral_of_derivation_valuation_bounds.1 b.1.1)
    (d0.elim fun y m => ⟨_, (c.inv y m.1).1, by rw [(c.inv y m.1).2]; exact m.2⟩) fun v m => ⟨_, by
      filter_upwards [((prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.comp c.cp fun v q => (c.mem v q).1).continuousAt (c.op.mem_nhds m)).eventually_lt continuousAt_const
        (lt_add_one _), c.op.mem_nhds m] with x l o
      exact (le_of_le_off_zero c (c.continuous_at_gram_of_coordinates a.1.1).norm (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.mul (c.continuous_at_gram_of_coordinates b.1.1).norm) b.1.1 d0 (fun y m n => (div_le_iff₀ (norm_pos_iff.2 n)).1
        ((norm_div _ _).ge.trans (hC y ⟨m, n⟩))) _ (c.mem x o).1).trans (mul_le_mul_of_nonneg_right l.le (norm_nonneg _))⟩
  have e : ∀ y ∈ D.X, eval (z y) R = q (cd y) * eval (z y) 𝒟 := fun y m => by simpa only [(c.inv y m).2] using definable_formula_exists_arrays _ (c.inv y m).1
  have ho : D.DifferentiablePointGerm fun y => q (cd y) := c.integral_of_derivation_valuation_bounds.2 (bracket_quadratic_form_le.congr fun v m => by rw [(c.mem v m).2])
  have dyadic_quadratic_valuation_bound : (fun y => q (cd y)) ∈ D.affine_pullback_mem := by
    choose K k hk using fun i => (S.exists_valuation_comparison_family i).1.2
    refine ⟨ho, |C| * (∑ i, |K i|) ^ d, (∑ i, k i) * d, fun y m => (le_of_le_off_zero c (c.continuous_at_gram_of_coordinates ho).norm prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b.1.1 d0 (fun y m n => by
      simpa only [e y m, mul_div_cancel_right₀ _ n] using hC y ⟨m, n⟩) y m).trans ?_⟩
    rw [pow_mul, mul_assoc, ← mul_pow]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (hk i y m).trans (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i))) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Finset.single_le_sum
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity))) d) (by positivity) (abs_nonneg _)
  refine ⟨_, ⟨dyadic_quadratic_valuation_bound, fun γ m y x => ?_⟩, e⟩
  have weighted_projectors_mul_inverse := polynomial_differentiation_condition_1.LevelEliminationConditions.algebraic_adjoin_of_dimension_gap ((is_adjoint_weight_basis.PolynomialRelations_8.field_tower_polynomial_criterion S.m0 S.ad_cube_apply_eq_ad_apply).1 m)
  refine (div_eq_iff (pow_ne_zero _ (valuation_subring_coordinate_criterion cn weighted_projectors_mul_inverse x).1)).1 (sub_eq_zero.1 ((c.det_pow_mul_prod_det_eq ((intertwining_condition D).sub_mem (((h_loc_2298 D).2.2 γ (w * d) _ weighted_projectors_mul_inverse).1 dyadic_quadratic_valuation_bound) dyadic_quadratic_valuation_bound).1
    b.1.1 fun y x => ?_).resolve_right (fun n => d0.elim fun y m => m.2 (n y m.1)) y x)) |>.trans (mul_comm _ _)
  have eventually_eq_of_equal_invariants := (valuation_subring_coordinate_criterion cn weighted_projectors_mul_inverse x).1
  have e1 := e _ (matrix_action_mem_of_maps_le weighted_projectors_mul_inverse x)
  rw [show eval _ R = D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D γ) y ^ _ * eval _ R from a.2 γ m y x, show eval _ 𝒟 = D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D γ) y ^ _ * eval _ 𝒟 from
    b.2 γ m y x, e y x, mul_add, pow_add, mul_assoc, mul_left_comm (q _)] at e1
  simp only [Pi.sub_apply, analytic_on_complex_ball.height_estimate_of_quartic_duplication]
  field_simp
  linear_combination -(mul_left_cancel₀ (pow_ne_zero _ eventually_eq_of_equal_invariants) e1)
omit c in
theorem integrality_of_local_decomposition {r' k : ℕ} {u : _ → Option (Fin r) → ℂ} {θ : _ → Fin r' → ℂ} (auxiliary_polynomial_substitution_1 : polynomial_differential_condition_15.K.OrthogonalMatrixSplitting M w z (exists_nonarchimedean_approximation j) u some) (wei_121 : 0 < w)
    (it : ∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → Int D.X Set.univ k f z) (h_loc_2231 : ∀ i, D.OrthogonalTripotentDecomposition M k (θ · i)) (T) (t : SubspaceDivisorData T)
    (s : ∀ i, bilinear_indexed_matrix D.X (Sum.elim (fun o => w * exists_nonarchimedean_approximation j o) fun _ => k) (fun y => Sum.elim (u y) (θ y)) (X (.inl (some i))) ∈ T) (x) : x ∈ T := by
  have finite_family_1 := isWeightedHomogeneous_X ℂ (Sum.elim (fun o : Option (Fin r) => w * exists_nonarchimedean_approximation j o) fun _ : Fin r' => k)
  have x1 := fun i => finite_family_1 (.inl (some i))
  simp only [Sum.elim_inl, auxiliary_polynomial_substitution_1.one, mul_one] at x1
  refine gen T (fun o => ?_) x
  cases o with
  | inl o =>
    refine weighted_homogeneous_integral_criterion (a := w) (k := exists_nonarchimedean_approximation j o) (g := fun i : Fin r => (X (Sum.inl (some i)) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ))
      x1 ?_ ?_ t s
    · have := finite_family_1 (.inl o)
      rwa [Sum.elim_inl] at this
    · simp only [eval_X, Sum.elim_inl, auxiliary_polynomial_substitution_1.eq]
      exact it _ _ (auxiliary_polynomial_substitution_1.exists_valuation_comparison_family o)
  | inr i =>
    refine closure_inverse_power_eq t wei_121 ?_
    rw [← map_pow (bilinear_indexed_matrix D.X _ _)]
    refine weighted_homogeneous_integral_criterion (a := w) (k := k) (g := fun i : Fin r => (X (Sum.inl (some i)) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ))
      x1 ?_ ?_ t s
    · have := (finite_family_1 (.inr i)).pow w
      rwa [Sum.elim_inr, smul_eq_mul] at this
    · simp only [map_pow, eval_X, Sum.elim_inl, Sum.elim_inr, auxiliary_polynomial_substitution_1.eq]
      exact it _ _ (orthogonal_decomposition_pow (h_loc_2231 i) w)
theorem BasePointFreeForms.exists_common_exceptional_integer (S : BasePointFreeForms D M w z) (bounded_aeval_int : absolute_value_hypothesis) (it : ∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → Int D.X Set.univ k f z) {u : _ → Option (Fin r) → ℂ}
    (auxiliary_polynomial_substitution_1 : polynomial_differential_condition_15.K.OrthogonalMatrixSplitting M w z (exists_nonarchimedean_approximation j) u some) : ∃ h i, (∃ x ∈ PeriodGrowthBounds D.X (exists_nonarchimedean_approximation j) u, eval (x ∘ some) h ≠ 0) ∧ ∀ x ∈ hypersurface_coefficient_family D.X (exists_nonarchimedean_approximation j) u,
      eval (x ∘ some) h ≠ 0 → x ∈ PeriodGrowthBounds D.X (exists_nonarchimedean_approximation j) u ∧ x (some i) ≠ 0 := by
  obtain ⟨r', θ, 𝒯, b⟩ := bounded_aeval_int D M S.m0 S.ad_cube_apply_eq_ad_apply
  obtain ⟨k, com_109, hk⟩ := b.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero com_109.ne'
  have h_loc_2231 : ∀ i, D.OrthogonalTripotentDecomposition M (k + 1) (θ · i) := fun i => by simpa using (hk 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun y _ => (eval_X i).symm⟩
  have := c.prime_quotient_substitution_relations (k := 1) (wt := Sum.elim (fun o => w * exists_nonarchimedean_approximation j o) fun _ => k + 1) (u := fun y => Sum.elim (u y) (θ y)) fun o => by
    rw [one_mul]
    cases o
    exacts [auxiliary_polynomial_substitution_1.exists_valuation_comparison_family _, h_loc_2231 _]
  have al := integrality_of_local_decomposition auxiliary_polynomial_substitution_1 S.wei_121 it h_loc_2231
  obtain ⟨T, t1, t2⟩ := b.model.exists_bounded_eliminant_of_invariant_family _ exists_bounded_polynomial_coefficients
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (b.model.ne _ exists_bounded_polynomial_coefficients)
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.1 (S.ne _ exists_bounded_polynomial_coefficients)
  obtain ⟨h, q, h0, hq⟩ := exists_expression_of_generated_algebra (bilinear_indexed_matrix D.X (Sum.elim (fun o => w * exists_nonarchimedean_approximation j o) fun _ => k + 1) fun y => Sum.elim (u y) (θ y)) bilinear_matrix_surjective
    (fun i => .inl (some i)) al (χ := X (.inl (some i₁)) * (X (.inr i₀) * ∏ i ∈ T, X (.inr i))) fun e => by
      have := cayley_transform_eq_iff.1 e _ ⟨_, exists_bounded_polynomial_coefficients, 1, rfl⟩
      simp only [map_mul, map_prod, eval_X, one_pow, one_mul, Sum.elim_inl, Sum.elim_inr, auxiliary_polynomial_substitution_1.eq] at this
      exact mul_ne_zero hi₁ (mul_ne_zero hi₀ t2) this
  rw [cayley_transform_eq_iff] at hq
  refine ⟨h, i₁, by_contra fun n => h0 (cayley_transform_eq_iff.2 ?_), fun x a e => ?_⟩
  · rintro _ ⟨y, m, l, rfl⟩
    rw [eval_rename]
    refine by_contra fun e => n ⟨_, ⟨y, m, l ^ w, rfl⟩, ?_⟩
    simp only [Function.comp_def, Sum.elim_inl, pow_mul l w] at e ⊢
    exact e
  have := up (Y := D.X) (w := Sum.elim (fun o => w * exists_nonarchimedean_approximation j o) fun _ : Fin r' => k + 1) (u := fun y => Sum.elim (u y) (θ y))
    fun o : Option (Fin r) => (X (Sum.inl o) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ)
  obtain ⟨v, v1, v2⟩ := this (fun T t s => al T t fun i => s (some i)) x fun F hF => a F (by
    rintro _ ⟨y, hy, l, rfl⟩
    obtain ⟨l, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l S.wei_121
    have := cayley_transform_eq_iff.1 hF _ ⟨y, hy, l, rfl⟩
    rw [ev_aeval] at this
    simpa only [eval_X, Sum.elim_inl, pow_mul] using this)
  simp only [eval_X] at v2
  obtain rfl : v ∘ .inl = x := funext v2
  have e2 := v1 _ hq
  rw [map_sub, sub_eq_zero, eval_rename, show (v ∘ fun i => Sum.inl (some i)) = (v ∘ .inl) ∘ some from rfl] at e2
  have spe_100 := e2.symm.trans_ne e
  simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff] at spe_100
  exact ⟨exists_homogeneous_tripotent_polynomial auxiliary_polynomial_substitution_1 b.model (fun j f a => (hk j f).1 a) v1 spe_100.1.1 (Function.ne_iff.2 ⟨i₀, spe_100.1.2.1⟩) ⟨T, t1, spe_100.1.2.2⟩, spe_100.1.1⟩
theorem BasePointFreeForms.exists_polynomial_valuation_approximation (S : BasePointFreeForms D M w z) (bounded_aeval_int : absolute_value_hypothesis) (it : ∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → Int D.X Set.univ k f z) {u : _ → Option (Fin r) → ℂ}
    (auxiliary_polynomial_substitution_1 : polynomial_differential_condition_15.K.OrthogonalMatrixSplitting M w z (exists_nonarchimedean_approximation j) u some) : ∃ (i : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧
      (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧ ∀ y ∈ D.X, u y none * eval (z y) Q = eval (z y) P := by
  simp only [show ∀ y, z y = u y ∘ some from fun y => funext fun i => (auxiliary_polynomial_substitution_1.eq y i).symm]
  obtain ⟨h, i₁, ⟨x, x1, deformed_anticommutator⟩, hh⟩ := S.exists_common_exceptional_integer c bounded_aeval_int it auxiliary_polynomial_substitution_1
  have := c.prime_quotient_substitution_relations auxiliary_polynomial_substitution_1.exists_valuation_comparison_family
  refine valuation_eval_degree_bound (fun T t s => gen T fun o => weighted_homogeneous_integral_criterion (a := 1) (k := exists_nonarchimedean_approximation j o) (g := fun i => X (some i))
    (fun i => isWeightedHomogeneous_X ℂ (exists_nonarchimedean_approximation j) (some i)) (by rw [one_mul]; exact isWeightedHomogeneous_X ℂ (exists_nonarchimedean_approximation j) o)
    (by simpa only [eval_X, auxiliary_polynomial_substitution_1.eq] using it _ _ (auxiliary_polynomial_substitution_1.exists_valuation_comparison_family o)) t s) fun R tendsto_inv_pow_at_top_zero => ?_
  obtain ⟨_, ⟨y, m, l, rfl⟩, e1⟩ : ∃ x ∈ PeriodGrowthBounds D.X (exists_nonarchimedean_approximation j) u, eval x (rename some R * rename some h) ≠ 0 := by
    by_contra! n
    rw [← cayley_transform_eq_iff, map_mul] at n
    exact mul_ne_zero tendsto_inv_pow_at_top_zero (fun e => deformed_anticommutator (by rw [← eval_rename]; exact cayley_transform_eq_iff.1 e x x1)) n
  rw [map_mul, mul_ne_zero_iff] at e1
  refine ⟨_, ⟨y, m, l, rfl⟩, e1.1, fun x' a e => ?_⟩
  obtain ⟨⟨y', m', l', rfl⟩, n1⟩ := hh x' a (by rw [e, ← eval_rename]; exact e1.2)
  have integral_polynomial_hypothesis_of_aux_conditions := congrFun e
  simp only [Function.comp, auxiliary_polynomial_substitution_1.one, auxiliary_polynomial_substitution_1.eq, pow_one] at integral_polynomial_hypothesis_of_aux_conditions n1
  have power_growth_estimate_of_le_pow := mul_ne_zero_iff.1 ((integral_polynomial_hypothesis_of_aux_conditions i₁).symm.trans_ne n1)
  have polynomial_bound_by_sixth_power := left_ne_zero_of_mul n1
  obtain ⟨γ, a1, rfl⟩ := S.sep y m y' m' ⟨l / l', div_ne_zero power_growth_estimate_of_le_pow.1 polynomial_bound_by_sixth_power,
    funext fun i => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← integral_polynomial_hypothesis_of_aux_conditions, mul_div_cancel_left₀ _ polynomial_bound_by_sixth_power]⟩
  have eval_zero_combination_eq_sq := integral_polynomial_hypothesis_of_aux_conditions i₁
  rw [show z _ i₁ = _ * z y i₁ from (S.exists_valuation_comparison_family i₁).2 γ a1 y m, ← mul_assoc, mul_left_inj' power_growth_estimate_of_le_pow.2] at eval_zero_combination_eq_sq
  exact funext fun o => by rw [show u _ o = _ * u y o from (auxiliary_polynomial_substitution_1.exists_valuation_comparison_family o).2 γ a1 y m, ← eval_zero_combination_eq_sq, mul_pow, pow_mul, mul_assoc]
theorem BasePointFreeForms.homogeneous_descent_of_ratio_generation (S : BasePointFreeForms D M w z) (bounded_aeval_int : absolute_value_hypothesis) (it : ∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → Int D.X Set.univ k f z) (hf : D.OrthogonalTripotentDecomposition M (w * j) f) :
    ∃ (i : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y * eval (z y) Q = eval (z y) P := by
  simpa only [Option.elim_none] using S.exists_polynomial_valuation_approximation c bounded_aeval_int it (S.auxiliary_polynomial_substitution_1 hf)

end PolynomialMethods.AdjointGeneratingTriple.ContinuousPolynomial_3

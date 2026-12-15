import P.DifferentialIntegrality_M03930
import P.ExistsUniformResidueBound_M58449
import P.ExistsIntegralAdjointSeparator_M62955

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.Std
open Matrix Complex Filter Topology finite_scale_index.polynomial_differentiation_condition_1
open W (isi_100 bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds ThetaLevelHypotheses SubspaceDivisorData BoundedCentralizerWitness theta_relation_ideal_1 saturated_subfield_valuation_obstruction valuative_differential_condition bounded_presentation_embedding determinant_product_equations GermExpressionBound)
open analytic_on_complex_ball (local_parameter smooth_continuity_condition_2 differential_height_family_condition)
open L (exists_congruent_lift_of_small_coordinates)

theorem quadratic_pairing_invariant_1 {D : IsHypersurfacePresentation} {h : transform_compatible D.n ℝ} (a : N.ProductFieldAutomorphism D h) (y v : complex_coordinate_condition D.n ℝ) : quadratic_forms_eq_sum_embeddings D (h *ᵥ y) (h *ᵥ v) = quadratic_forms_eq_sum_embeddings D y v := by
  rw [quadratic_forms_eq_sum_embeddings, analytic_on_complex_ball.P.form_matrix_transform a, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
    nonsing_inv_mul _ a.1, one_mulVec, quadratic_forms_eq_sum_embeddings]
theorem exists_rescaled_parameter_bounds {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} (h : y ∈ D.X) : ∃ μ S : ℝ, 0 < μ ∧ 0 < S ∧ ∀ v, μ * ‖v‖ ^ 2 ≤ quadratic_forms_eq_sum_embeddings D y v ∧ quadratic_forms_eq_sum_embeddings D y v ≤ S * ‖v‖ ^ 2 := by
  obtain ⟨μ, mu_ne_zero, a⟩ := holds_after_finite_extension.AnalyticMap_3.involution_compression (Q := D.exists_exponential_summability y) (analytic_on_complex_ball.P.field_range_le_of_ratios_generate h).2
  obtain ⟨S, S0, b⟩ := holds_after_finite_extension.AnalyticMap_3.smooth_bilinear_compact_bound (toBilin' (D.exists_exponential_summability y))
  exact ⟨μ, S, mu_ne_zero, S0, fun v => ⟨a v, (toBilin'_apply' _ v v).ge.trans ((le_abs_self _).trans ((b v v).trans_eq (by ring)))⟩⟩
theorem exists_uniform_residue_bound {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} (h : y ∈ D.X) : ∃ c : ℕ, ∀ (A : transform_compatible D.n ℝ) (k : ℝ), 0 < k →
    (∀ v, c * k ^ 2 * quadratic_forms_eq_sum_embeddings D y (A *ᵥ v) ≤ quadratic_forms_eq_sum_embeddings D y v) → ∀ i j, |A i j| ≤ 1 / k := by
  obtain ⟨μ, S, mu_ne_zero, S0, a⟩ := exists_rescaled_parameter_bounds h
  refine ⟨⌈S / μ⌉₊, fun A k com_109 b i j => (le_div_iff₀ com_109).2 (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left ?_ S0) zero_le_one).2⟩
  have shifted_commutator_sandwich_eq_zero := (mul_le_mul (mul_le_mul_of_nonneg_right (Nat.le_ceil (S / μ)) (sq_nonneg k)) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2) mu_ne_zero.le).trans (a _).1) (by positivity) (by positivity)).trans
      ((b (Pi.single j 1)).trans (a _).2)
  rw [Pi.norm_single, norm_one, mulVec_single_one] at shifted_commutator_sandwich_eq_zero
  refine le_of_eq_of_le ?_ shifted_commutator_sandwich_eq_zero
  rw [col_apply, Real.norm_eq_abs]
  field_simp
theorem conjugation_near_identity_bound {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} (h : y ∈ D.X) (t : Fin 2 → transform_compatible D.n ℝ) {η : ℝ} (eta_pos : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ u : transform_compatible D.n ℝ, (∀ i j, |(u - 1) i j| ≤ δ) → ∀ i v, quadratic_forms_eq_sum_embeddings D y ((u * t i * u⁻¹ - t i) *ᵥ v) ≤ η * quadratic_forms_eq_sum_embeddings D y v := by
  obtain ⟨μ, S, mu_ne_zero, S0, a⟩ := exists_rescaled_parameter_bounds h
  have c : ContinuousAt (fun u : Mie_100 D.n => (of u)⁻¹) (1 : transform_compatible D.n ℝ) := continuousAt_matrix_inv (1 : transform_compatible D.n ℝ) (by
    rw [det_one]; exact NormedRing.inverse_continuousAt (1 : ℝˣ))
  have : ∀ᶠ u : Mie_100 D.n in 𝓝 (1 : transform_compatible D.n ℝ), ∀ i p, S * (∑ q, |(of u * t i * (of u)⁻¹ - t i) p q|) ^ 2 < η * μ :=
    eventually_all.2 fun i => eventually_all.2 fun p => ContinuousAt.eventually_lt (continuousAt_const.mul ((tendsto_finset_sum _
      fun q _ => ((continuous_id.matrix_elem p q).continuousAt.comp ((((continuous_id.matrix_mul continuous_const).continuousAt).mul
        c).sub continuousAt_const)).abs).pow 2)) continuousAt_const (by
          rw [show of (1 : transform_compatible D.n ℝ) = 1 from rfl, inv_one, one_mul, mul_one, sub_self]; simpa using mul_pos eta_pos mu_ne_zero)
  obtain ⟨δ, δ0, b⟩ := Metric.eventually_nhds_iff.1 this
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun u m i v => ?_⟩
  replace b : ∀ p, S * (∑ q, |(u * t i * u⁻¹ - t i) p q|) ^ 2 < η * μ := b (y := u) ((dist_pi_lt_iff δ0).2 fun p =>
    (dist_pi_lt_iff δ0).2 fun q => ((m p q).trans (min_le_left _ _)).trans_lt (half_lt_self δ0)) i
  generalize u * t i * u⁻¹ - t i = A at b
  have k : ‖A *ᵥ v‖ ≤ √(η * μ / S) * ‖v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (norm_sum_le_of_le _ fun q _ =>
    (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (norm_le_pi_norm v q) (norm_nonneg _))).trans ((Finset.sum_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le ((le_div_iff₀' S0).2 (b p).le)) (norm_nonneg v)))
  refine (a _).2.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k 2) S0.le).trans (le_of_eq_of_le ?_
    (mul_le_mul_of_nonneg_left (a v).1 eta_pos.le)))
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

section
variable (c : ℕ) (η : ℝ) (D : IsHypersurfacePresentation) (y₀ : complex_coordinate_condition D.n ℝ) (t : Fin 2 → transform_compatible D.n ℝ)
structure EquivariantDomainFamily (k : ℕ) (Γ : Subgroup (matrix_transformation_group D.n)) (Ω : Set (complex_coordinate_condition D.n ℝ)) {ι : Type} [MulAction Γ ι] (s : ι → Fin 2) (l : ι → transform_compatible D.n ℝ)
    (f : ι → complex_coordinate_condition D.n ℝ → ℂ) : Prop where
  cls : ∀ a, ∀ y ∈ ThetaLevelHypotheses D (l a), ∃ h ∈ BoundedCentralizerWitness D, h *ᵥ y₀ = y ∧ l a * h = h * t (s a)
  den : ∀ h ∈ BoundedCentralizerWitness D, h *ᵥ y₀ ∈ Ω → ∀ i, ∃ a, s a = i ∧ ∃ α ∈ BoundedCentralizerWitness D, l a * α = α * t i ∧
    ∀ v, c * k ^ 2 * quadratic_forms_eq_sum_embeddings D (h *ᵥ y₀) ((α - h) *ᵥ v) ≤ quadratic_forms_eq_sum_embeddings D y₀ v
  finite_condition_of_valuation : ∀ h ∈ BoundedCentralizerWitness D, h *ᵥ y₀ ∈ Ω → ∀ a : Fin 2 → ι, (∀ i, s (a i) = i ∧
    ∀ v, quadratic_forms_eq_sum_embeddings D (h *ᵥ y₀) ((l (a i) * h - h * t i) *ᵥ v) ≤ η * quadratic_forms_eq_sum_embeddings D y₀ v) → ∀ x, (∀ i, x ∈ ThetaLevelHypotheses D (l (a i))) → SubspaceDivisorData D 1 x (h *ᵥ y₀) →
      ∃ x', (∀ i, x' ∈ ThetaLevelHypotheses D (l (a i))) ∧ f (a 0) x' = f (a 1) x' ∧ SubspaceDivisorData D (1 / k) x' x
  grp : ∀ γ ∈ Γ, exists_congruent_lift_of_small_coordinates ℝ γ ∈ BoundedCentralizerWitness D ∧ (∀ y ∈ Ω, arithmeticAction_1 γ y ∈ Ω) ∧ ∀ y ∈ D.X, arithmeticAction_1 γ y = y → γ = 1
  fin : ∀ r, {γ ∈ Γ | SubspaceDivisorData D r (arithmeticAction_1 γ y₀) y₀}.Finite
  eqv : ∀ (γ : Γ) a, s (γ • a) = s a ∧ l (γ • a) * exists_congruent_lift_of_small_coordinates ℝ γ.1 = exists_congruent_lift_of_small_coordinates ℝ γ.1 * l a ∧
    ∀ y ∈ ThetaLevelHypotheses D (l a), f (γ • a) (arithmeticAction_1 γ.1 y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1) y ^ k * f a y
  norm_sq_mul_pow_le_sum_of_squares : ∀ a, D.DifferentiablePointGerm (f a) ∧ ∀ y ∈ ThetaLevelHypotheses D (l a), isi_100 D k (f a) y ≤ 1
def right_index_finset : Prop := ∀ k, c ≤ k → ∀ (Γ : Subgroup (matrix_transformation_group D.n)) Ω (ι : Type) [MulAction Γ ι] s l (f : ι → _), EquivariantDomainFamily c η D y₀ t k Γ Ω s l f →
  ∃ u, D.DifferentiablePointGerm u ∧ (∀ y ∈ D.X, isi_100 D k u y ≤ c ∧ ∀ γ ∈ Γ, u (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * u y) ∧
    ∀ a, ∀ y ∈ ThetaLevelHypotheses D (l a), (∀ x, SubspaceDivisorData D 1 x y → x ∈ Ω) → isi_100 D k (u - f a) y ≤ 1 / 2
end

theorem exists_invertible_intertwiner {m n : ℕ} {g : Matrix (Fin m) (Fin n) ℝ} (r : g.rank = n) (e : n = m) : ∃ (Φ : transform_compatible n ℝ ≃+* transform_compatible m ℝ)
    (g' : Matrix (Fin n) (Fin m) ℝ), (∀ h, Φ h * g = g * h) ∧ (∀ v, g' *ᵥ g *ᵥ v = v) ∧ ∀ v, g *ᵥ g' *ᵥ v = v := by
  subst e
  have u : IsUnit g.det := (isUnit_iff_isUnit_det g).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (r.trans (Module.finrank_fin_fun ℝ).symm))))
  have z := u.ne_zero
  exact ⟨⟨⟨fun h => g * h * g⁻¹, fun h => g⁻¹ * h * g, fun h => by simp [mul_assoc, z], fun h => by simp [mul_assoc, z]⟩,
    fun a b => by simp [mul_assoc, z], fun a b => by simp [mul_add, add_mul]⟩, g⁻¹, fun h => nonsing_inv_mul_cancel_right _ _ u,
    fun v => by simp [z], fun v => by simp [z]⟩
theorem differentiable_germ_mul_pow {D : IsHypersurfacePresentation} {f j : complex_coordinate_condition D.n ℝ → ℂ} (a : D.DifferentiablePointGerm f) (b : D.DifferentiablePointGerm j) (k : ℕ) : D.DifferentiablePointGerm fun x => f x * j x ^ k :=
  let ⟨φ, a1, a2⟩ := a; let ⟨ψ, evr_100, blm_100⟩ := b; ⟨fun v => φ v * ψ v ^ k, a1.mul (evr_100.pow k), fun y m => by simp only [a2 y m, blm_100 y m]⟩

theorem exists_uniform_involution_bound (cn : smooth_continuity_condition_2) (tr : monomial_parameter_count_condition) (gp : prime_power_residue_ring) (st : saturated_subfield_valuation_obstruction) (D₁ : IsHypersurfacePresentation) (t₁ : Fin 2 → transform_compatible D₁.n ℝ) {η : ℝ} (eta_pos : 0 < η)
    (a1 : ∀ i, differential_height_family_condition D₁ (t₁ i) ∧ t₁ i * t₁ i = 1 ∧ t₁ i *ᵥ D₁.y₀ = D₁.y₀) (a2 : ∀ v ∈ D₁.pp D₁.y₀, (∀ i, t₁ i *ᵥ v = -v) → v = 0) :
    ∃ c, ∀ D g t, theta_relation_ideal_1 D₁ D g → (∀ i, t i * g = g * t₁ i) → right_index_finset c η D (g *ᵥ D₁.y₀) t := by
  obtain ⟨c₂, e2⟩ := exists_uniform_residue_bound (D := D₁) analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients
  obtain ⟨δ, δ0, h_le_8259, spe_100⟩ := conjugation_near_identity_bound analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients t₁ eta_pos
  obtain ⟨c₁, st⟩ := st D₁ t₁ δ a1 a2 δ0
  refine ⟨c₁ + c₂ + 1, fun D g t r ht k dot_product_ad_eq Γ Ω ι _ s l f w => ?_⟩
  obtain ⟨Φ, g', p1, p2, projection_eq_of_bracket_eq_zero⟩ := exists_invertible_intertwiner r.1 r.2.1
  obtain ⟨T1, adjoint_translation_formula, -, AdjointGeneratingTriple, j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, multivariate_polynomial_condition_29⟩ := tr D₁ D g r
  obtain ⟨-, -, g1, -⟩ := gp D₁
  clear tr gp a1 a2
  have mv : ∀ h v, Φ h *ᵥ g *ᵥ v = g *ᵥ h *ᵥ v := fun h v => by rw [mulVec_mulVec, p1, mulVec_mulVec]
  have inj : ∀ x y, g *ᵥ x = g *ᵥ y ↔ x = y := fun x y => ⟨fun e => by rw [← p2 x, e, p2], congrArg _⟩
  have al : ∀ P : complex_coordinate_condition D.n ℝ → Prop, (∀ x, P (g *ᵥ x)) → ∀ y, P y := fun P h y => projection_eq_of_bracket_eq_zero y ▸ h _
  obtain rfl : t = fun i => Φ (t₁ i) := funext fun i => ext_iff_mulVec.2 (al _ fun v => by rw [mv, mulVec_mulVec, ht, mulVec_mulVec])
  obtain ⟨l, rfl⟩ : ∃ l₁ : ι → transform_compatible D₁.n ℝ, l = fun a => Φ (l₁ a) := ⟨fun a => Φ.symm (l a), by simp⟩
  have homogeneous_relation_matrix : ∀ x, g *ᵥ x ∈ D.X ↔ x ∈ D₁.X := fun x => ⟨fun m => let ⟨_, a, b⟩ := T1.surjOn m; (inj _ _).1 b ▸ a, fun m => T1.mapsTo m⟩
  have fx : ∀ h x, g *ᵥ x ∈ ThetaLevelHypotheses D (Φ h) ↔ x ∈ ThetaLevelHypotheses D₁ h := fun h x => and_congr (homogeneous_relation_matrix x) (by rw [mv, inj])
  have cl : ∀ ρ x y, SubspaceDivisorData D ρ (g *ᵥ x) (g *ᵥ y) ↔ SubspaceDivisorData D₁ ρ x y := fun ρ x y => and_congr (homogeneous_relation_matrix x) (by
    rw [← mulVec_sub, ← quadratic_forms_eq_sum_embeddings, adjoint_translation_formula, quadratic_forms_eq_sum_embeddings])
  have inv_height_bound_iff_mul_mem : ∀ h, Φ h ∈ BoundedCentralizerWitness D ↔ h ∈ BoundedCentralizerWitness D₁ := fun h => (multivariate_polynomial_condition_29 h _ (p1 h)).2.1
  have eventually_eq_of_equal_invariants : ∀ x ∈ D₁.X, j x ≠ 0 := fun x m z => by
    obtain ⟨_, _, b, -⟩ := (cn D₁).2.2.2.2
    exact (b x m).1.ne (by rw [← (tensor_valuation_bound x m).1, z]; simp)
  have galois_valuation_estimate : ∀ (F : complex_coordinate_condition D.n ℝ → ℂ) F₁, ∀ x ∈ D₁.X, F (g *ᵥ x) = F₁ x * j x ^ k → isi_100 D k F (g *ᵥ x) = isi_100 D₁ k F₁ x := fun F F₁ x m e => by
    rw [isi_100, isi_100, e, ← (tensor_valuation_bound x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, mul_assoc]
  have admissible_weight_valuation_bound_1 : ∀ a, ∀ x ∈ D₁.X, f a (g *ᵥ x) = f a (g *ᵥ x) * (j x)⁻¹ ^ k * j x ^ k := fun a x m => by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (eventually_eq_of_equal_invariants x m), one_pow, mul_one]
  obtain ⟨φ, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ : ∃ φ : matrix_transformation_group D.n →* GL (Fin D₁.n) ℝ, Function.Injective φ ∧ ∀ γ, Φ (φ γ).1 = exists_congruent_lift_of_small_coordinates ℝ γ :=
    ⟨Units.map (Φ.symm.toRingHom.comp (Int.castRingHom ℝ).mapMatrix).toMonoidHom, Units.map_injective
      (Φ.symm.injective.comp (Matrix.map_injective Int.cast_injective)), fun γ => Φ.apply_symm_apply _⟩
  have ac : ∀ γ x, g *ᵥ (φ γ).1 *ᵥ x = arithmeticAction_1 γ (g *ᵥ x) := fun γ x => by rw [← mv, definable_formula_exists_arrays]; rfl
  have h_loc_24476 : ∀ γ ∈ Γ, (φ γ).1 ∈ BoundedCentralizerWitness D₁ := fun γ m => (inv_height_bound_iff_mul_mem _).1 (definable_formula_exists_arrays γ ▸ (w.grp γ m).1)
  have sec_103 : ∀ γ ∈ Γ, ∀ x ∈ D₁.X, D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) (g *ᵥ x) * j x = j ((φ γ).1 *ᵥ x) * D₁.automorphy_factor_pow_ne_zero_and_continuous ((φ γ).1.map ofReal) x := fun γ m x n => by
    have := multivariate_polynomial_condition_29 _ _ (p1 (φ γ).1)
    have := this.2.2 (this.1.2 (g1 _ (h_loc_24476 γ m)).1) x n
    rwa [definable_formula_exists_arrays] at this
  have com_109 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  letI : MulAction (Γ.map φ) ι := MulAction.compHom ι (Γ.equivMapOfInjective φ bracket_quadratic_form_le).symm.toMonoidHom
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := st k (by omega) (Γ.map φ) {x | g *ᵥ x ∈ Ω} ι s l
    (fun a b => {x ∈ ThetaLevelHypotheses D₁ (l a) ∩ ThetaLevelHypotheses D₁ (l b) | f a (g *ᵥ x) = f b (g *ᵥ x)}) (fun a x => f a (g *ᵥ x) * (j x)⁻¹ ^ k)
    ⟨fun a y m => by
      obtain ⟨h, evr_100, blm_100, def_100⟩ := w.cls a _ ((fx _ y).2 m)
      obtain ⟨h, rfl⟩ := Φ.surjective h
      exact ⟨h, (inv_height_bound_iff_mul_mem h).1 evr_100, (inj _ _).1 ((mv _ _).symm.trans blm_100), Φ.injective (by rwa [map_mul, map_mul])⟩,
    fun h evr_100 blm_100 i => by
      obtain ⟨a, c1, α, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := w.den _ ((inv_height_bound_iff_mul_mem h).2 evr_100) (by rwa [mv]) i
      obtain ⟨α, rfl⟩ := Φ.surjective α
      have b := g1 h evr_100
      have e : h * (h⁻¹ * α) = α := mul_nonsing_inv_cancel_left _ _ b.1.1.1
      refine ⟨a, c1, h⁻¹ * α, (g1 _ b.2.1).2.2 α ((inv_height_bound_iff_mul_mem α).1 c2), e2 _ k com_109 fun v => ?_, by
        rw [e]; exact Φ.injective (by rwa [map_mul, map_mul])⟩
      have := integer_ring_criterion_of_saturation (g *ᵥ v)
      rw [← map_sub, mv, mv, adjoint_translation_formula, adjoint_translation_formula] at this
      rw [← quadratic_pairing_invariant_1 b.1.1, mulVec_mulVec, mul_sub, e, mul_one]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (sq_nonneg _))
        ((analytic_on_complex_ball.P.field_range_le_of_ratios_generate (b.1.2 _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)).2.posSemidef.dotProduct_mulVec_nonneg _)).trans this,
    fun h evr_100 blm_100 a b s0 s1 n0 n1 x m c => by
      have def_100 := (g1 h evr_100).1.1
      have n : ∀ i a, W.rational_matrix_point_condition D₁ δ h (t₁ i) (l a) → ∀ v, quadratic_forms_eq_sum_embeddings D (Φ h *ᵥ g *ᵥ D₁.y₀) ((Φ (l a) * Φ h - Φ h * Φ (t₁ i)) *ᵥ v) ≤
          η * quadratic_forms_eq_sum_embeddings D (g *ᵥ D₁.y₀) v := fun i a ⟨u, d1, d2, d3⟩ => al _ fun v => by
        rw [← map_mul, ← map_mul, ← map_sub, mv, mv, adjoint_translation_formula, adjoint_translation_formula, show l a * h - h * t₁ i = h * (u * t₁ i * u⁻¹ - t₁ i) by
          rw [mul_sub, ← mul_assoc, ← mul_assoc, ← d3, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (g1 u d1).1.1.1],
          ← mulVec_mulVec, quadratic_pairing_invariant_1 def_100]
        exact spe_100 u d2 i v
      obtain ⟨x', d1, d2, d3⟩ := w.finite_condition_of_valuation _ ((inv_height_bound_iff_mul_mem h).2 evr_100) (by rwa [mv]) ![a, b] (Fin.forall_fin_two.2 ⟨⟨s0, n 0 a n0⟩, s1, n 1 b n1⟩)
        (g *ᵥ x) (Fin.forall_fin_two.2 ⟨(fx _ _).2 m.1, (fx _ _).2 m.2⟩) (by
          rw [mv, cl]; exact ⟨c.1, c.2.trans (pow_le_pow_left₀ δ0.le h_le_8259 2)⟩)
      rw [← projection_eq_of_bracket_eq_zero x'] at d1 d2 d3
      exact ⟨_, ⟨⟨(fx _ _).1 (d1 0), (fx _ _).1 (d1 1)⟩, d2⟩, (cl _ _ _).1 d3⟩,
    fun _ _ _ m => m.1⟩
    (by
      rintro _ ⟨γ, m, rfl⟩
      exact ⟨h_loc_24476 γ m, fun y n => by rw [Set.mem_setOf_eq, ac]; exact (w.grp γ m).2.1 _ n, fun y n e => by
        rw [(w.grp γ m).2.2 _ ((homogeneous_relation_matrix y).2 n) (by rw [← ac, e]), map_one]⟩)
    (fun ρ => ((w.fin ρ).image φ).subset (by
      rintro _ ⟨⟨γ, m, rfl⟩, n⟩
      exact ⟨γ, ⟨m, by rwa [← ac, cl]⟩, rfl⟩))
    (fun γ a => by
      obtain ⟨γ, rfl⟩ := (Γ.equivMapOfInjective φ bracket_quadratic_form_le).surjective γ
      rw [show Γ.equivMapOfInjective φ bracket_quadratic_form_le γ • a = γ • a from congrArg (· • a) (MulEquiv.symm_apply_apply _ γ),
        show (Γ.equivMapOfInjective φ bracket_quadratic_form_le γ).1 = φ γ.1 from rfl]
      obtain ⟨evr_100, blm_100, def_100⟩ := w.eqv γ a
      refine ⟨evr_100, Φ.injective (by rwa [map_mul, map_mul, definable_formula_exists_arrays]), fun y m => ?_⟩
      have z := eventually_eq_of_equal_invariants y m.1
      have z' := eventually_eq_of_equal_invariants _ ((g1 _ (h_loc_24476 _ γ.2)).1.2 y m.1)
      rw [ac, def_100 _ ((fx _ _).2 m), eq_div_of_mul_eq z (sec_103 _ γ.2 y m.1), div_pow, mul_pow, inv_pow, inv_pow]
      field_simp)
    (fun a => ⟨differentiable_germ_mul_pow ((AdjointGeneratingTriple _).1 (w.norm_sq_mul_pow_le_sum_of_squares a).1) deriv_eq_sub_base_value.1 k, fun y m => (galois_valuation_estimate _ _ y m.1 (admissible_weight_valuation_bound_1 a y m.1)).ge.trans ((w.norm_sq_mul_pow_le_sum_of_squares a).2 _ ((fx _ _).2 m))⟩)
    fun a b y m => congrArg (· * _) m.2
  refine ⟨fun y => u (g' *ᵥ y) * j (g' *ᵥ y) ^ k, (AdjointGeneratingTriple _).2 (by simpa only [p2] using differentiable_germ_mul_pow u1 derivation_coordinate_eq_sum.1 k), al _ fun x m => ?_,
    fun a => al _ fun x m o => ?_⟩
  · rw [homogeneous_relation_matrix] at m
    refine ⟨(galois_valuation_estimate _ u x m (by simp only [p2])).trans_le ((mem_subfield_of_algebraic_sequence x m).1.trans (Nat.cast_le.2 (by omega))), fun γ n => ?_⟩
    beta_reduce
    rw [← ac, p2, p2, (mem_subfield_of_algebraic_sequence x m).2 _ ⟨γ, n, rfl⟩, mul_right_comm, ← mul_pow, mul_comm _ (j _), ← sec_103 γ n x m]
    ring
  · rw [fx] at m
    exact (galois_valuation_estimate _ _ x m.1 (by rw [Pi.sub_apply, Pi.sub_apply, p2, sub_mul, ← admissible_weight_valuation_bound_1 a x m.1])).trans_le
      (triple_sub_one_mul_eq_zero a x m fun z n => o _ ((cl _ _ _).2 n))

end finite_scale_index.is_adjoint_weight_basis.Std

import P.ScaleDominatesTraceSumMul_M98129

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.weighted_residue_bound
open Matrix Complex Metric MeasureTheory finite_scale_index finite_scale_index.filtration_degree_additivity Filter
open W (BoundedCentralizerWitness ThetaLevelHypotheses SubspaceDivisorData isi_100)
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings deriv_div_sub_of_eigenvectors ad_intertwine_mul_vec monomial_parameter_count_condition zilber_pink_height_conjecture prime_power_residue_ring lift_residue_array analytic_parameter_condition_1 Mie_100 lie_word_measure_condition)
open analytic_on_complex_ball (sum_100 smooth_continuity_condition_2 differential_height_family_condition local_parameter)
open analytic_on_complex_ball.P (norm_leading_coeff_mul_le rebase_carrier)
open is_adjoint_weight_basis.Std (quadratic_pairing_invariant_1 EquivariantDomainFamily right_index_finset differentiable_germ_mul_pow)
open Real (exp_pos exp_le_exp)

theorem coordinatewise_dependence_pair (x : ℝ) : x ≤ x.exp := by linarith [Real.add_one_le_exp x]
theorem pow_sixteen_le_exp {x : ℝ} (h : 2 ^ 49 ≤ x) : x ^ 16 ≤ x.exp := le_trans (by
  rw [le_div_iff₀ (by positivity), pow_succ x 16]
  exact mul_le_mul_of_nonneg_left (le_trans (by norm_num [Nat.factorial]) h) (by positivity))
    (Real.pow_div_factorial_le_exp x (by linarith) 17)
theorem power_and_exponent_le {R : ℕ} (h : 8192 ≤ R) : (2 + 2 * R : ℝ) ^ (R + 5) ≤ X 2 R ∧ 2 ^ 49 ≤ X 2 R ∧ R ≤ X 2 R := by
  have r : (8192 : ℝ) ≤ R := by exact_mod_cast h
  have a := Real.pow_div_factorial_le_exp (R : ℝ) (by linarith) 3
  rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at a
  have b : (R + 5 : ℝ) * R ≤ Real.exp R := by nlinarith [mul_le_mul_of_nonneg_right r (sq_nonneg (R : ℝ))]
  have c : (2 + 2 * R : ℝ) ^ (R + 5) ≤ X 2 R := (pow_le_pow_left₀ (by positivity) (le_trans (by nlinarith) b) _).trans (by
    rw [← Real.exp_nat_mul]; exact exp_le_exp.2 (by exact_mod_cast b))
  exact ⟨c, le_trans ((pow_le_pow_left₀ two_pos.le (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))) c,
    (coordinatewise_dependence_pair _).trans (coordinatewise_dependence_pair _)⟩
theorem exists_exponential_counting_parameters {C B : ℝ} {e n k : ℕ} (h : 2 ^ 49 ≤ C) (he : e ≤ C) (hn : n ≤ C) (hk : C.exp.exp.exp ≤ k)
    (hB : B = C * (3 * C * C.exp) * (C ^ 4 * 2)) : ∃ σ δ τ V : ℝ, 0 < σ ∧ δ = C ^ 8 * σ * B ∧ C ^ 9 * δ < 1 ∧ 0 < τ ∧ B * τ ≤ σ ^ 2 ∧
      (C * (C * (B + 2 * C)) ^ 2).exp ≤ V ∧ k * τ ^ 2 = 1 ∧ C.exp * (2 * V * C * δ) + (1 + 3 ^ (e * 2 + 1)) *
        ((8 + 8 * (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1)) * (2 * (C ^ 9 * δ))) * V ≤ 1 / 12 := by
  have C1 : 64 ≤ C := by linarith
  have C0 : 0 < C := by linarith
  have a : ∀ i ≤ 15, 64 * C ^ i ≤ C.exp := fun i l => (mul_le_mul_of_nonneg_right C1 (by positivity)).trans
    (((pow_succ' C i).ge.trans (pow_le_pow_right₀ (by linarith) (by omega))).trans (pow_sixteen_le_exp h))
  have a0 := a 0 (by omega)
  have a1 := a 1 (by omega)
  have b := pow_sixteen_le_exp (h.trans (coordinatewise_dependence_pair C))
  have h_le_6819 : C.exp ^ (n ^ 2 + 1) ≤ C.exp.exp := by
    rw [← Real.exp_nat_mul]
    refine exp_le_exp.2 ?_
    push_cast
    linarith [a 3 (by omega), mul_le_mul_of_nonneg_right (pow_le_pow_left₀ n.cast_nonneg hn 2) C0.le]
  have cubic_parameter_bound : 3 ^ (e * 2 + 1) ≤ C.exp.exp := (pow_le_pow_left₀ three_pos.le (show 3 ≤ Real.exp 2 by
    linarith [Real.add_one_le_exp 2]) _).trans (by rw [← Real.exp_nat_mul]; exact exp_le_exp.2 (by push_cast; linarith))
  generalize C.exp = E at *
  have decode_assignment : 64 ≤ E := by linarith
  have inverse_matrix_relations : 0 < E := by linarith
  have spe_100 := exp_le_exp.2 (le_self_pow₀ (show 1 ≤ E by linarith) three_ne_zero)
  have hN := ((pow_le_pow_left₀ (by positivity) (show 4 * (n + 1) * C ^ 9 ≤ E by
    linarith [a 9 (by omega), a 10 (by omega), mul_le_mul_of_nonneg_right hn (pow_pos C0 9).le]) _).trans h_le_6819).trans spe_100
  have is_compatible_lie_extension : 0 ≤ (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1) := by positivity
  have hV : (C * (C * (B + 2 * C)) ^ 2).exp ≤ (E ^ 3).exp := exp_le_exp.2 (le_trans (b := C * (C * (8 * (C ^ 6 * E))) ^ 2) (by
    gcongr
    · rw [hB]; positivity
    · linarith [mul_le_mul (le_self_pow₀ (show 1 ≤ C by linarith) (show 6 ≠ 0 by omega)) (show 1 ≤ E by linarith) zero_le_one (by positivity)])
      (by linarith [mul_le_mul_of_nonneg_right (a 15 le_rfl) (sq_nonneg E)]))
  have eventually_weighted_matrix_condition : (E ^ 3).exp ^ 34 ≤ k := le_trans (by
    rw [← Real.exp_nat_mul]
    exact exp_le_exp.2 (le_trans ((mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)).trans ((pow_succ' E 3).ge.trans
      (pow_le_pow_right₀ (by linarith) (by omega)))) b)) hk
  have constantZero_1 : 0 < B := by rw [hB]; positivity
  have h_loc_14134 : B ≤ (E ^ 3).exp := le_trans (b := E ^ 2) (by linarith [mul_le_mul_of_nonneg_right (a 6 (by omega)) inverse_matrix_relations.le])
    (((pow_le_pow_right₀ (by linarith) (by omega)).trans b).trans spe_100)
  have restricted_exponent_type := (coordinatewise_dependence_pair E).trans spe_100
  replace cubic_parameter_bound := cubic_parameter_bound.trans spe_100
  replace a : ∀ i ≤ 15, C ^ i ≤ (E ^ 3).exp := fun i l => by linarith [a i l, pow_pos C0 i]
  clear h_le_6819 spe_100 hk b hB
  generalize (E ^ 3).exp = V, (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1) = N at *
  have polynomial_differential_condition_18 : 4 ≤ V := by linarith
  have vanish_of_mul_vec_eq_zero : 0 < V := by linarith
  have com_109 : (0 : ℝ) < k := (pow_pos vanish_of_mul_vec_eq_zero _).trans_le eventually_weighted_matrix_condition
  obtain ⟨σ, s0, s1⟩ : ∃ σ > 0, V ^ 10 * σ = 1 * V ^ 2 := ⟨(V ^ 8)⁻¹, by positivity, by field_simp⟩
  replace s1 : V ^ 8 * σ = 1 := mul_right_cancel₀ (pow_pos vanish_of_mul_vec_eq_zero 2).ne' (by linarith)
  obtain ⟨τ, t0, t1⟩ : ∃ τ > 0, (k : ℝ) * τ ^ 2 = 1 :=
    ⟨(√k)⁻¹, by positivity, by rw [inv_pow, Real.sq_sqrt com_109.le, mul_inv_cancel₀ com_109.ne']⟩
  have t2 : V ^ 17 * τ ≤ 1 := (abs_le_of_sq_le_sq' (by linarith [mul_le_mul_of_nonneg_right eventually_weighted_matrix_condition (sq_nonneg τ)]) zero_le_one).2
  have d1 : C ^ 8 * σ * B ≤ V * σ * V := by gcongr; exact a 8 (by omega)
  have d0 : 0 < C ^ 8 * σ * B := by positivity
  refine ⟨σ, _, τ, V, s0, rfl, ?_, t0, le_of_mul_le_mul_left (a := V ^ 16) ?_ (by positivity), hV, t1, ?_⟩
  · linarith [mul_le_mul (a 9 (by omega)) d1 d0.le vanish_of_mul_vec_eq_zero.le, exists_uniform_valuation_bound_of_is_algebraic polynomial_differential_condition_18 s0.le (show 3 < 8 by omega)]
  · linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_loc_14134 t0.le) (pow_pos vanish_of_mul_vec_eq_zero 16).le, congrArg (· ^ 2) s1]
  refine le_trans (b := V * (2 * V * V * (V * σ * V)) + (V + V) * ((8 * V + 8 * V) * (2 * (V * (V * σ * V)))) * V) (by
    have := a 9 (by omega)
    gcongr <;> linarith) ?_
  linarith [exists_uniform_valuation_bound_of_is_algebraic polynomial_differential_condition_18 s0.le (show 5 < 6 by omega), mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (decode_assignment.trans restricted_exponent_type) 2)
    (show 0 ≤ V ^ 6 * σ by positivity)]

variable {D : IsHypersurfacePresentation} {gp : prime_power_residue_ring} {c k R : ℕ} {η : ℝ} {t : Fin 2 → transform_compatible D.n ℝ}
theorem right_index_of_degree_bound (cn : smooth_continuity_condition_2) (tr : monomial_parameter_count_condition) (gp : prime_power_residue_ring) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (H : right_index_finset c η (norm_leading_coeff_mul_le hy) y t) : right_index_finset c η D y t :=
    fun k dot_product_ad_eq Γ Ω ι _ s l f w => by
  have residue_coordinate_1 := rebase_carrier hy
  have h_loc_16674 : BoundedCentralizerWitness (norm_leading_coeff_mul_le hy) = BoundedCentralizerWitness D := by unfold BoundedCentralizerWitness differential_height_family_condition; rw [residue_coordinate_1]; rfl
  have upper_half_plane_twist : ThetaLevelHypotheses (norm_leading_coeff_mul_le hy) = ThetaLevelHypotheses D := by unfold ThetaLevelHypotheses; rw [residue_coordinate_1]
  have assemble_modular_levels : SubspaceDivisorData (norm_leading_coeff_mul_le hy) = SubspaceDivisorData D := by unfold SubspaceDivisorData; rw [residue_coordinate_1]; rfl
  obtain ⟨-, -, -, AdjointGeneratingTriple, j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, multivariate_polynomial_condition_29⟩ := tr (norm_leading_coeff_mul_le hy) D (1 : transform_compatible D.n ℝ)
    ⟨rank_one.trans (Fintype.card_fin _), rfl, fun x => by simp, (one_mulVec y).symm ▸ hy⟩
  simp only [one_mulVec, residue_coordinate_1] at AdjointGeneratingTriple tensor_valuation_bound multivariate_polynomial_condition_29
  have eventually_eq_of_equal_invariants : ∀ x ∈ D.X, j x ≠ 0 := fun x m z => by
    obtain ⟨_, _, b, -⟩ := (cn (norm_leading_coeff_mul_le hy)).2.2.2.2
    exact (b x (residue_coordinate_1.ge m)).1.ne (by rw [← (tensor_valuation_bound x m).1, z]; simp)
  have galois_valuation_estimate : ∀ (F F₁ : complex_coordinate_condition D.n ℝ → ℂ), ∀ x ∈ D.X, F x = F₁ x * j x ^ k → isi_100 D k F x = isi_100 (norm_leading_coeff_mul_le hy) k F₁ x := fun F F₁ x m e => by
    rw [isi_100, isi_100, e, ← (tensor_valuation_bound x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, mul_assoc]
  have admissible_weight_valuation_bound_1 : ∀ a, ∀ x ∈ D.X, f a x = f a x * (j x)⁻¹ ^ k * j x ^ k := fun a x m => by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (eventually_eq_of_equal_invariants x m), one_pow, mul_one]
  have h_loc_271 := fun γ m => ((gp D).2.2.1 _ (w.grp γ m).1).1
  have sec_103 : ∀ γ ∈ Γ, ∀ x ∈ D.X, D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x * j x = j (arithmeticAction_1 γ x) * (norm_leading_coeff_mul_le hy).automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x := fun γ m =>
    (multivariate_polynomial_condition_29 (L.exists_congruent_lift_of_small_coordinates ℝ γ) (L.exists_congruent_lift_of_small_coordinates ℝ γ) ((mul_one _).trans (one_mul _).symm)).2.2 (h_loc_271 γ m)
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := H k dot_product_ad_eq Γ Ω ι s l (fun a x => f a x * (j x)⁻¹ ^ k) ⟨by rw [upper_half_plane_twist, h_loc_16674]; exact w.cls, by rw [h_loc_16674]; exact w.den,
    by rw [upper_half_plane_twist, h_loc_16674, assemble_modular_levels]; exact fun h m o a p x q r => (w.finite_condition_of_valuation h m o a p x q r).imp fun _ b => ⟨b.1, congrArg (· * _) b.2.1, b.2.2⟩,
    by rw [h_loc_16674, residue_coordinate_1]; exact w.grp, by rw [assemble_modular_levels]; exact w.fin, by
      rw [upper_half_plane_twist]
      refine fun γ a => ⟨(w.eqv γ a).1, (w.eqv γ a).2.1, fun x m => mul_right_cancel₀ (pow_ne_zero k (eventually_eq_of_equal_invariants (arithmeticAction_1 γ.1 x)
        ((h_loc_271 _ γ.2).2 x m.1))) ((admissible_weight_valuation_bound_1 _ _ ((h_loc_271 _ γ.2).2 x m.1)).symm.trans (((w.eqv γ a).2.2 x m).trans ?_))⟩
      rw [mul_right_comm, ← mul_pow, mul_comm _ (j _), show local_parameter (norm_leading_coeff_mul_le hy) γ.1 = local_parameter D γ.1 from rfl, ← sec_103 _ γ.2 x m.1, mul_pow, mul_assoc,
        mul_comm (j x ^ k), ← admissible_weight_valuation_bound_1 a x m.1],
    by rw [upper_half_plane_twist]; exact fun a => ⟨differentiable_germ_mul_pow ((AdjointGeneratingTriple _).1 (w.norm_sq_mul_pow_le_sum_of_squares a).1) deriv_eq_sub_base_value.1 k, fun x m => (galois_valuation_estimate _ _ x m.1 (admissible_weight_valuation_bound_1 a x m.1)).ge.trans ((w.norm_sq_mul_pow_le_sum_of_squares a).2 x m)⟩⟩
  rw [residue_coordinate_1] at mem_subfield_of_algebraic_sequence
  rw [upper_half_plane_twist, assemble_modular_levels] at triple_sub_one_mul_eq_zero
  refine ⟨fun x => u x * j x ^ k, (AdjointGeneratingTriple _).2 (differentiable_germ_mul_pow u1 derivation_coordinate_eq_sum.1 k), fun x m => ⟨(galois_valuation_estimate _ _ x m rfl).trans_le (mem_subfield_of_algebraic_sequence x m).1, fun γ n => ?_⟩,
    fun a x m o => (galois_valuation_estimate _ _ x m.1 ?_).trans_le (triple_sub_one_mul_eq_zero a x m o)⟩
  · beta_reduce
    rw [(mem_subfield_of_algebraic_sequence x m).2 γ n, mul_right_comm, ← mul_pow, mul_comm _ (j _), show local_parameter (norm_leading_coeff_mul_le hy) γ = local_parameter D γ from rfl, ← sec_103 γ n x m]
    ring
  · simp only [Pi.sub_apply, sub_mul, ← admissible_weight_valuation_bound_1 a x m.1]

variable {e : ℕ} {d : Fin 2 → ℕ} {S : GermExpressionBound (compatible_transform_monoid gp D) D.X e d} {μ : complex_coordinate_condition D.n ℂ →L[ℂ] (Fin e → ℂ)} {τ : ℝ} (hy : S.y = frame_residual D)
  (hq : ∀ x z, S.q x z = √(deriv_div_sub_of_eigenvectors D x z)) (t2 : k * τ ^ 2 = 1)
include hy hq t2
theorem exists_independent_iterated_preimage {ν : Seminorm ℝ (complex_coordinate_condition D.n ℝ)} (hν : ∀ v, ν v ^ 2 = quadratic_forms_eq_sum_embeddings D D.y₀ v) (h : lift_residue_array D t)
    (hN : ∀ r u, u ∈ S.N r ↔ ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v) (hΛ : ∀ i x, x ∈ S.Λ i ↔ x.1 ∈ ThetaLevelHypotheses D (t i))
    (hl : ∀ f, D.DifferentiablePointGerm f → S.period_action_compatible fun x => f x) {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ r) (r1 : 2 * r ≤ 1) (r2 : (4 * r) ^ 2 ≤ η) (c1 : (1 : ℝ) ≤ c)
    {Γ : Subgroup (matrix_transformation_group D.n)} {Ω} {ι : Type} [MulAction Γ ι] {s l} {f : ι → _} (w : EquivariantDomainFamily c η D D.y₀ t k Γ Ω s l f) :
    S.OrbitChartFamily {x | x.1 ∈ Ω} r (τ ^ 2) s (fun a => {x | x.1 ∈ ThetaLevelHypotheses D (l a)}) (fun a g => l a * g.1 = g.1 * t (s a)) fun a x => f a x := by
  have analytic_jet_coordinates : ∀ g : compatible_transform_monoid gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  have n0 := apply_nonneg ν
  refine ⟨fun a g hg x => (projection_sum_smul_eq_self g hg x).trans (hΛ _ _).symm,
    fun a x hx => let ⟨h, m, e, c⟩ := w.cls a x hx; ⟨⟨h, m⟩, Subtype.ext ((analytic_jet_coordinates _).trans e), c⟩, fun g hh i => ?_,
    fun g hh a b uniform_bound_self_adjoint_integral_matrix exists_subst_hom_preserving_constant u hu v wed_100 fa fb x hx q => ?_, fun a => hl _ (w.norm_sq_mul_pow_le_sum_of_squares a).1⟩
  · obtain ⟨a, rfl, α, m, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := w.den g.1 g.2 (analytic_jet_coordinates g ▸ hh) i
    obtain ⟨u, rfl⟩ : ∃ u : compatible_transform_monoid gp D, α = g.1 * u.1 := ⟨g⁻¹ * ⟨α, m⟩, congrArg Subtype.val (mul_inv_cancel_left g ⟨α, m⟩).symm⟩
    refine ⟨a, rfl, u, (hN _ _).2 fun v => (abs_le_of_sq_le_sq' ?_ (mul_nonneg (sq_nonneg τ) (n0 v))).2, curve_point_vanishing_of_fiber_hypotheses⟩
    have := mul_le_mul_of_nonneg_left (integer_ring_criterion_of_saturation v) (sq_nonneg (τ ^ 2))
    rw [← mul_sub_one, ← mulVec_mulVec, quadratic_pairing_invariant_1 (bounded_relation_complexity_of_section_coordinate g).1, ← hν, ← hν] at this
    linarith [le_mul_of_one_le_left (sq_nonneg (ν ((u.1 - 1) *ᵥ v))) c1, congrArg (· ^ 2 * (c * ν ((u.1 - 1) *ᵥ v) ^ 2)) t2]
  have n : ∀ i a, s a = i → ∀ u ∈ S.N r, l a * (g * u).1 = (g * u).1 * t (s a) → ∀ v,
      quadratic_forms_eq_sum_embeddings D (g.1 *ᵥ D.y₀) ((l a * g.1 - g.1 * t i) *ᵥ v) ≤ η * quadratic_forms_eq_sum_embeddings D D.y₀ v := fun i a e u hu fa v => by
    subst e
    obtain ⟨z, rfl⟩ : ∃ z, v = u.1 *ᵥ z := ⟨u.1⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ (bounded_relation_complexity_of_section_coordinate u).1.1, one_mulVec]⟩
    have is : ∀ v, ν (t (s a) *ᵥ v) = ν v := fun v => (sq_eq_sq₀ (n0 _) (n0 _)).1 (by
      rw [hν, hν, ← quadratic_pairing_invariant_1 (h.1 (s a)).1.1 D.y₀ v, (h.1 _).2.2.1])
    have shifted_commutator_sandwich_eq_zero := (hN _ _).1 hu z
    have mul_106 := (hN _ _).1 hu (t (s a) *ᵥ z)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := map_sub_le_add ν ((u.1 - 1) *ᵥ t (s a) *ᵥ z) (t (s a) *ᵥ (u.1 - 1) *ᵥ z)
    have scaled_product_le_scaled_sq := map_sub_le_add ν (u.1 *ᵥ z) ((u.1 - 1) *ᵥ z)
    rw [is] at mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    rw [← sub_mulVec, sub_sub_cancel, one_mulVec] at scaled_product_le_scaled_sq
    rw [mulVec_mulVec, show (l a * g.1 - g.1 * t (s a)) * u.1 = g.1 * ((u.1 - 1) * t (s a) - t (s a) * (u.1 - 1)) by
      rw [Submonoid.coe_mul] at fa; rw [sub_mul, mul_assoc, fa]; noncomm_ring, ← mulVec_mulVec, quadratic_pairing_invariant_1 (bounded_relation_complexity_of_section_coordinate g).1, sub_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, ← hν, ← hν]
    have connected_invariant_open_comparison : ν z ≤ 2 * ν (u.1 *ᵥ z) := by linarith [mul_le_mul_of_nonneg_right r1 (n0 z)]
    exact (pow_le_pow_left₀ (n0 _) (show _ ≤ 4 * r * ν (u.1 *ᵥ z) by linarith [mul_le_mul_of_nonneg_left connected_invariant_open_comparison tendsto_inv_pow_at_top_zero]) 2).trans
      ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_right r2 (sq_nonneg _)))
  rw [hq, analytic_jet_coordinates] at q
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := w.finite_condition_of_valuation g.1 g.2 (analytic_jet_coordinates g ▸ hh) ![a, b] (Fin.forall_fin_two.2 ⟨⟨uniform_bound_self_adjoint_integral_matrix, n 0 a uniform_bound_self_adjoint_integral_matrix u hu fa⟩, exists_subst_hom_preserving_constant, n 1 b exists_subst_hom_preserving_constant v wed_100 fb⟩)
    x.1 (Fin.forall_fin_two.2 hx) ⟨x.2, (Real.sqrt_le_iff.1 (q.trans (by linarith))).2⟩
  rw [one_div, inv_eq_of_mul_eq_one_right t2] at four_tuple_coordinates
  exact ⟨⟨z, unit_equation_ratio_height_le⟩, ⟨map_zeta_ratio_inv_action 0, map_zeta_ratio_inv_action 1⟩, by rw [hq]; exact Real.sqrt_le_iff.2 ⟨sq_nonneg τ, four_tuple_coordinates⟩, determinant_product_equations_of_fintype⟩
theorem proj_comp_smul_add (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (norm_lt_one_of_trace_bounds : zilber_pink_height_conjecture) (ha : analytic_parameter_condition_1) (ke : field_integral_degree_bound_condition) (not_countable_image_ball : UnitRatioConditions R D.n) (hk : X 2 R ≤ k)
    (hA : ∀ x, S.A x = μ (D.co D.y₀ x)) (J : S.WeightedAutomorphyFactor (fun g x => ad_intertwine_mul_vec D g x) fun x => sum_100 D x) (t0 : 0 < τ) {B : ℝ} (vector_submodule_of_matrix : 1 ≤ B)
    (t1 : S.c * (B * τ) ≤ 1) {Φ : Mie_100 D.n → ℂ} (m : Measurable Φ) (b : ∀ g, ‖Φ g‖ ≤ 1) : ∃ U, D.DifferentiablePointGerm U ∧ ∀ h : compatible_transform_monoid gp D,
      ‖U (h • S.y).1 / ad_intertwine_mul_vec D h S.y ^ k‖ ≤ X 2 R ∧ ((∀ g, Φ (h * g).1 = Φ g.1) → ∀ x : D.X, U (h • x).1 = ad_intertwine_mul_vec D h x ^ k * U x) ∧
      ∀ ψ δ, DifferentiableOn ℂ ψ (ball 0 (3 * (S.c * (B * τ)))) → (∀ g : compatible_transform_monoid gp D, S.q S.y (g • S.y) < B * τ →
        ‖Φ (h * g).1 * ad_intertwine_mul_vec D g S.y ^ k - ψ (S.A (g • S.y))‖ ≤ δ) →
        ‖U (h • S.y).1 / ad_intertwine_mul_vec D h S.y ^ k - ψ 0‖ ≤ δ + X 2 R / B ^ 2 * (1 + ‖ψ 0‖) := by
  obtain ⟨ch, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨ν, hν⟩ := ha gp D
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := ke D ν R hν not_countable_image_ball k hk
  replace scaled_product_le_scaled_sq := scaled_product_le_scaled_sq _ (one_le_pow₀ vector_submodule_of_matrix (n := 2))
  let _ : MeasurableSpace (compatible_transform_monoid gp D) := borel _
  have : BorelSpace (compatible_transform_monoid gp D) := ⟨rfl⟩
  obtain ⟨ν, _, em, rfl⟩ := exists_left_invariant_measure_map (gp := gp) hν
  have c0 := S.annihilate_creation_prod_of_vanish
  have constantZero_1 := one_pos.trans_le vector_submodule_of_matrix
  have mixed_anticommutator_eq_scaled_delta : S.y.1 = D.y₀ := congrArg _ hy
  clear hν
  rw [em.integrable_map_iff] at shifted_commutator_sandwich_eq_zero
  simp only [em.setIntegral_map, em.integral_map] at mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq
  rw [← mixed_anticommutator_eq_scaled_delta] at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := J.proj (optional_place_transition cn norm_lt_one_of_trace_bounds J mixed_anticommutator_eq_scaled_delta) (exists_uniform_theta_exponent em) (isa_101 hA) (exists_uniform_bound_of_bounded_displacement cn hq) (eventually_exists_algebraic_model norm_lt_one_of_trace_bounds hA mixed_anticommutator_eq_scaled_delta) (k := k) (μ := ν)
    (Φ := fun g => Φ g.1) (measurableSet_Iio (a := B * τ)) (by positivity) t1
    (fun s h _ => mul_lt_mul_of_pos_left h c0) (mul_pos constantZero_1 t0) shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection (le_trans (setIntegral_mono_set shifted_commutator_sandwich_eq_zero.integrableOn
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (HasSubset.Subset.eventuallyLE fun g hg => le_of_not_gt fun o =>
        hg ((hq _ _).trans_lt ((triple_iterate_le_of_ack_bound t2 t0 constantZero_1).2 o)))) scaled_product_le_scaled_sq) (m.comp em.measurable) fun _ => b _
  have ex := Subtype.val_injective.extend_apply u 0
  generalize Function.extend Subtype.val u 0 = U at ex
  refine ⟨U, (analytic_on_complex_ball.P.pull_differentiable_germ_iff ch).2 fun v wed_100 => ?_, by simp only [ex]; exact mem_subfield_of_algebraic_sequence⟩
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, K, K1, K2, prime_level_subgroup_1⟩ := analytic_on_complex_ball.P.mab_100 ch wed_100
  obtain ⟨T, hT⟩ := K2.bddAbove_image (f := fun x => √(deriv_div_sub_of_eigenvectors D S.y x)) ((continuous_sub_right _).dotProduct
    (continuous_const.matrix_mulVec (continuous_sub_right _))).sqrt.continuousOn
  have : ∀ a, ∃ x : D.X, a ∈ ball v r → x.1 = ch.pt a := fun a => by
    by_cases ha : a ∈ ball v r
    exacts [⟨⟨_, K1 (prime_level_subgroup_1 ha)⟩, fun _ => rfl⟩, ⟨frame_residual D, fun n => (ha n).elim⟩]
  choose p hp using this
  exact ((u1 _ p v r T tendsto_inv_pow_at_top_zero (fun g => (((analytic_on_complex_ball.P.pull_differentiable_germ_iff ch).1 (analytic_on_complex_ball.P.automorphy_factor_mem cn (g.1.map ofReal)).1).mono r1).congr fun a ha =>
    congrArg (ad_intertwine_mul_vec D g) (hp a ha)) fun a ha => by rw [hq, hp a ha]; exact hT ⟨_, prime_level_subgroup_1 ha, rfl⟩).congr_of_eventuallyEq
    (mem_of_superset (ball_mem_nhds v tendsto_inv_pow_at_top_zero) fun a ha => (congrArg U (hp a ha).symm).trans (ex _))).differentiableWithinAt

omit hy hq t2
theorem smooth_coefficient_estimate (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (tr : monomial_parameter_count_condition) (norm_lt_one_of_trace_bounds : zilber_pink_height_conjecture) (gp : prime_power_residue_ring) (ha : analytic_parameter_condition_1) (ap : polynomial_coefficient_condition_5) (hn : absolute_value_bound_statement) (ke : field_integral_degree_bound_condition) (h : lift_residue_array D t)
    (not_countable_image_ball : UnitRatioConditions R D.n) (am : fin_100 R (1 + t 0 + (1 + t 1))) (hη : 1 ≤ R * η) (hc : X 6 R ≤ c) : right_index_finset c η D D.y₀ t :=
    fun k dot_product_ad_eq Γ Ω ι _ s l f w => by
  obtain ⟨ν, hν, -⟩ := SeparatingCoordinateFamily.exists_scale_matrix_representation (analytic_on_complex_ball.P.field_range_le_of_ratios_generate (frame_residual D).2).2
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := power_and_exponent_le not_countable_image_ball.1
  obtain ⟨e, d, S, μ, hy, hC, hq, hN, hΛ, hA, hl, J, Q⟩ := differential_estimate_of_coefficient_bounds tr norm_lt_one_of_trace_bounds gp cn hn h not_countable_image_ball am n1 hν
  replace hc : (X 2 R).exp.exp.exp ≤ c := (coordinatewise_dependence_pair _).trans hc
  have hk := hc.trans (Nat.cast_le.2 dot_product_ad_eq)
  have P := fun τ t2 => proj_comp_smul_add (τ := τ) hy hq t2 cn matrix_reduction_of_auxiliary_bounds norm_lt_one_of_trace_bounds ha ke not_countable_image_ball ((((coordinatewise_dependence_pair _).trans (coordinatewise_dependence_pair _)).trans (coordinatewise_dependence_pair _)).trans hk) hA J
  rw [← hC] at power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power hc hk Q P
  have c0 := S.annihilate_creation_prod_of_vanish
  have c1 := S.c1
  have inverse_matrix_relations := exp_pos S.c
  have decode_assignment : 16 * S.c ≤ S.c.exp := le_trans (by nlinarith) ((pow_le_pow_right₀ c1 (show 2 ≤ 16 by omega)).trans (pow_sixteen_le_exp power_growth_estimate_of_le_pow))
  have E2 : S.c * (2 * S.c.exp) ≤ c := le_trans (by nlinarith) ((((pow_le_pow_right₀ (by linarith) (show 2 ≤ 16 by omega)).trans
    (pow_sixteen_le_exp (power_growth_estimate_of_le_pow.trans (coordinatewise_dependence_pair _)))).trans (coordinatewise_dependence_pair _)).trans hc)
  obtain ⟨σ, δ, τ, V, s0, hδ, s1, t0, t1, hV, shifted_commutator_sandwich_eq_zero, hε⟩ := exists_exponential_counting_parameters power_growth_estimate_of_le_pow Q.aeval_tower_eq_eval_map ((Nat.cast_le.2 not_countable_image_ball.2.1).trans polynomial_bound_by_sixth_power) hk rfl
  have maximal_valuation_difference : S.c.exp ≤ 3 * S.c * S.c.exp := le_mul_of_one_le_left inverse_matrix_relations.le (by linarith)
  obtain ⟨-, -, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, -⟩ := Q.exists_uniform_integral_span_bound (le_trans (by linarith) maximal_valuation_difference) rfl s0 hδ s1 t0 t1
  have δ0 : 0 < δ := lt_of_lt_of_le (by positivity) a3
  have matrix_submodule_bound_combined : 3 * S.c * S.c.exp * τ ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right a2 t0.le, exists_uniform_valuation_bound_of_is_algebraic Q.integer_ring_criterion_of_saturation s0.le (show 0 < 17 by omega)]
  have eta_pos : 0 < η := lt_of_not_ge fun o => by linarith [mul_nonneg (R.cast_nonneg (α := ℝ)) (neg_nonneg.2 o)]
  have H := Q.fin ap (le_trans (by linarith) maximal_valuation_difference) rfl s0 hδ s1 t0 t1 (exists_independent_iterated_preimage hy hq shifted_commutator_sandwich_eq_zero hν h hN hΛ hl (inv_pos.2 c0).le
    ((div_le_one c0).2 (by linarith)) (by
      rw [← div_eq_mul_inv, div_pow, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right polynomial_bound_by_sixth_power eta_pos.le, mul_pos c0 eta_pos]) (by nlinarith) w) J hV hε shifted_commutator_sandwich_eq_zero fun a x hx => by
      have := pow_le_one₀ (n := 2) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ((w.norm_sq_mul_pow_le_sum_of_squares a).2 x hx)
      rwa [mul_pow, Real.sq_sqrt (pow_nonneg (J.wei_121 x).1.le k)] at this
  clear hε hV a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack s1 t1 hδ hk hc n1 Q
  obtain ⟨B, hB⟩ : ∃ B : ℂ, ‖B‖ = 2 * Real.exp S.c := ⟨(2 * Real.exp S.c : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have constantZero_1 : 0 < ‖B‖ := by linarith
  have vector_submodule_of_matrix := norm_pos_iff.1 constantZero_1
  obtain ⟨Φ, m1, dot_product_singleton_words, abs_sum_le_of_forall_le⟩ := exists_scaled_comparison_maps hy hq J l f k (δ * τ) B
  obtain ⟨u, ⟨u0, u1, h_mem_471⟩, mem_subfield_of_algebraic_sequence⟩ := P τ shifted_commutator_sandwich_eq_zero t0 (B := S.c.exp) (by linarith) (by linarith [mul_pos c0 (mul_pos inverse_matrix_relations t0)]) m1 dot_product_singleton_words
  refine ⟨fun y => u y * B, ⟨_, u1.mul_const B, fun y m => congrArg (· * B) (h_mem_471 y m)⟩, fun y m => ⟨?_, fun γ n => ?_⟩,
    fun a y m h_mem_2487 => ?_⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m⟩
    obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
    refine (J.isi_100 g _ k).trans_le (le_trans ?_ E2)
    rw [mul_div_right_comm, norm_mul, hB]
    exact mul_le_mul_of_nonneg_right (mem_subfield_of_algebraic_sequence g).1 (by positivity)
  · let γ' : compatible_transform_monoid gp D := ⟨L.exists_congruent_lift_of_small_coordinates ℝ γ, (w.grp γ n).1⟩
    have key : ∀ a (g : compatible_transform_monoid gp D) (x : D.X), (((γ' * g) • x).1 ∈ ThetaLevelHypotheses D (l ((⟨γ, n⟩ : Γ) • a)) ↔ (g • x).1 ∈ ThetaLevelHypotheses D (l a)) ∧
        ((g • x).1 ∈ ThetaLevelHypotheses D (l a) → f ((⟨γ, n⟩ : Γ) • a) ((γ' * g) • x).1 / ad_intertwine_mul_vec D (γ' * g).1 x ^ k =
          f a (g • x).1 / ad_intertwine_mul_vec D g x ^ k) := fun a g x => by
      obtain ⟨-, p, q⟩ := w.eqv ⟨γ, n⟩ a
      rw [mul_smul, show ad_intertwine_mul_vec D (γ' * g).1 x = _ from J.mul γ' g x, mul_pow]
      exact ⟨projection_sum_smul_eq_self γ' p _, fun h => (congrArg (· / _) (q _ h)).trans (mul_div_mul_left _ _ (pow_ne_zero k (J.eval_ne_zero_iff_eventually γ' (g • x))))⟩
    have := (mem_subfield_of_algebraic_sequence γ').2.1 (fun g => (abs_sum_le_of_forall_le (γ' * g)).trans ((abs_sum_le_of_forall_le g).trans (congrArg complexity_select_option ?_)).symm) ⟨y, m⟩
    · exact (congrArg (· * B) this).trans (mul_assoc _ _ _)
    · refine Set.ext fun b => ⟨fun ⟨a, x, p, q, r⟩ => ⟨_, x, (key a _ x).1.2 p, q, by rw [(key a _ x).2 p, r]⟩,
        fun ⟨a, x, p, q, r⟩ => ?_⟩
      obtain ⟨a, rfl⟩ : ∃ a', a = (⟨γ, n⟩ : Γ) • a' := ⟨(⟨γ, n⟩ : Γ)⁻¹ • a, by simp⟩
      have p' := (key a _ x).1.1 p
      exact ⟨a, x, p', q, by rw [← (key a _ x).2 p', r]⟩
  obtain ⟨g, e⟩ := S.tr ⟨y, m.1⟩
  obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
  obtain ⟨φ, p1, p2⟩ := H g fun x hx => h_mem_2487 x ⟨x.2, (Real.sqrt_le_iff.1 (hq _ _ ▸ hx)).2⟩
  have exists_subst_hom_preserving_constant : ball 0 (3 * (S.c * (S.c.exp * τ))) ⊆ S.A '' {z | S.q S.y z < 3 * S.c * S.c.exp * τ} := fun a o =>
    have o' : a ∈ ball 0 1 := ball_subset_ball (by linarith) o
    ⟨_, (S.chart_distance_le_norm o').trans_lt ((mem_ball_zero_iff.1 o).trans_eq (by ring)), (S.section_dist_bounds a o').1⟩
  have evr_100 := (mem_subfield_of_algebraic_sequence g).2.2 (fun a => φ a / B) (2 * (1 / 12 / ‖B‖)) (((p1.mono exists_subst_hom_preserving_constant).mul_const B⁻¹).congr fun _ _ =>
      div_eq_mul_inv _ _) fun g' h' => by
    obtain ⟨⟨a, x, bracket_quadratic_form_le, definable_formula_exists_arrays⟩, eva_104⟩ := p2 g' (h'.trans_le (mul_le_mul_of_nonneg_right maximal_valuation_difference t0.le))
    rw [abs_sum_le_of_forall_le (g * g')]
    refine selected_approximation_error_le ⟨_, a, x, bracket_quadratic_form_le, definable_formula_exists_arrays, rfl⟩ (pow_ne_zero k (J.eval_ne_zero_iff_eventually g' S.y)) ?_
    rintro _ ⟨a, x, bracket_quadratic_form_le, definable_formula_exists_arrays, rfl⟩
    obtain ⟨definable_exists_finite_coefficient_data, normal_level_polynomial_bound⟩ := eva_104 a x bracket_quadratic_form_le definable_formula_exists_arrays
    refine ⟨by rw [norm_div, div_le_iff₀ constantZero_1]; linarith, ?_⟩
    rw [div_mul_eq_mul_div, ← sub_div, norm_div]
    exact div_le_div_of_nonneg_right normal_level_polynomial_bound constantZero_1.le
  have blm_100 := ((p2 1 (by rw [one_smul, S.eventually_bounded_family_relation_of_mem_adjoin]; positivity)).2 a S.y (by rwa [mul_one]) (by rw [S.eventually_bounded_family_relation_of_mem_adjoin]; positivity)).2
  have def_100 := (J.isi_100 g (f a (g • S.y).1) k).symm.trans_le ((w.norm_sq_mul_pow_le_sum_of_squares a).2 _ m)
  refine (J.isi_100 g _ k).trans_le ?_
  rw [show ad_intertwine_mul_vec D (1 : compatible_transform_monoid gp D).1 S.y = 1 from J.tendsto_of_flat_valuation_transfer _, one_pow, mul_one, mul_one, one_smul, S.matrix_mul_basepoint_eq_zero] at blm_100
  simp only [Pi.sub_apply]
  beta_reduce at evr_100
  generalize φ 0 = P, ad_intertwine_mul_vec D g.1 S.y.1 ^ k = m, f a _ = F, u _ = U at evr_100 blm_100 def_100 ⊢
  have par_102 : ‖P / B‖ ≤ 1 := by
    rw [norm_div, div_le_one constantZero_1]
    linarith [norm_sub_norm_le P (F / m), norm_sub_rev P (F / m)]
  have polynomial_matrix_data_1 : S.c / S.c.exp ^ 2 ≤ 1 / 8 / ‖B‖ := by
    rw [hB, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right decode_assignment inverse_matrix_relations.le]
  have auxiliary_height_bound : ‖U / m - P / B‖ ≤ 5 / 12 / ‖B‖ := evr_100.trans ((add_le_add le_rfl (mul_le_mul polynomial_matrix_data_1
    (add_le_add le_rfl par_102) (by positivity) (by positivity))).trans (le_of_eq (by ring)))
  rw [le_div_iff₀ constantZero_1, ← norm_mul, sub_mul, div_mul_cancel₀ _ vector_submodule_of_matrix, div_mul_eq_mul_div] at auxiliary_height_bound
  rw [sub_div]
  linarith [norm_sub_le_norm_sub_add_norm_sub (U * B / m) P (F / m), norm_sub_rev P (F / m)]
theorem specializes_of_normalized_monomials : induction_bound_of_local_valuations := fun cn matrix_reduction_of_auxiliary_bounds tr norm_lt_one_of_trace_bounds gp ha ap hn ke D y t η R c not_countable_image_ball i h am hη hc =>
  have e := rebase_carrier (i 0).2.2.2
  right_index_of_degree_bound cn tr gp (i 0).2.2.2 (smooth_coefficient_estimate (D := norm_leading_coeff_mul_le (i 0).2.2.2) cn matrix_reduction_of_auxiliary_bounds tr norm_lt_one_of_trace_bounds gp ha ap hn ke ⟨fun j => ⟨⟨(i j).1.1, fun x m =>
    e.ge ((i j).1.2 x (e.le m))⟩, (i j).2.1, (i j).2.2.1, e.ge (i j).2.2.2⟩, h⟩ not_countable_image_ball am hη hc)
end PolynomialMethods.weighted_residue_bound

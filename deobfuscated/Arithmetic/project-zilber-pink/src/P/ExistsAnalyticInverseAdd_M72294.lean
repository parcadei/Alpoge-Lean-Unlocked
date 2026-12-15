import P.ExistsAlgEquivOfFixedValues_M79296
import P.WeightLtOfBoundaryBound_M52827

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Pad_200 Ari_100 Eqv pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition exists_monic_division_degree_bound)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [hp : Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p}
theorem mem_integral_set_of_level_three {k : transform_compatible D.n (EventuallyRingHom p)} (h : k ∈ exists_subgroup_matrix_decomposition D p 3) : k ∈ e.eventual_transform_set := ⟨1, 1, k, h, orbit_approximation_even_scale, by rw [endpoint_order_one, Matrix.one_mul],
  fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.mul_one, Matrix.one_mul]⟩⟩
omit hp in
theorem cartier_operator_and_inv {k : transform_compatible D.n (EventuallyRingHom p)} (h : k ∈ exists_subgroup_matrix_decomposition D p 3) (q : prime_matrix_type p) : CartierOperator q 1 k ∧ CartierOperator q 1 k⁻¹ :=
  ⟨(valuation_condition_iff_cartier_1.1 h.2.1 q).cartier_of_sub (padic_inv_norm_le_of_dvd q 3) one_out_action_eq_self, by simpa using valuation_condition_iff_cartier_1.1 h.2.2 q⟩
theorem cartier_operator_of_integral_coordinates {n j : ℕ} {β : transform_compatible n ℚ} (h : ∀ i i', (((p ^ j : ℕ) : ℚ) * β i i').den = 1) (q : prime_matrix_type p) : CartierOperator q 1 (skew_adjoint_of_hermitian_contraction p β) := fun i i' => by
  have := congrArg (fun x : ℚ => ‖(x : ℚ_[q.1.1])‖) (Rat.coe_int_num_of_den_eq_one (h i i'))
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast, Nat.cast_pow, Rat.cast_pow, norm_mul, norm_pow, valuation_eq_uniformizer_pow_2 hp.out q,
    one_pow, one_mul] at this
  exact this.ge.trans (IsUltrametricDist.norm_intCast_le_one _ _)
omit hp in
theorem ideal_point_of_weighted_pullback {N : ℕ} {θ : transform_compatible D.n ℚ} (h : integral_matrix_polynomial_bound.WeightedPullbackData D D N θ) : polynomial_ideal_point_set_condition N θ := by
  obtain ⟨h0, -, β, -, h1, -, h2⟩ := h
  refine ⟨h0, right_ne_zero_of_mul (a := β.det) (by rw [← det_mul, h1, det_one]; exact one_ne_zero),
    .of fun i j => (N * θ i j).num, .of fun i j => (N * β i j).num,
    Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h2 i j).1, ?_⟩
  rw [inv_eq_left_inv h1]
  exact Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h2 j i).2
omit hp in
theorem degree_bound_mul_dvd {c k : ℕ} (hk : 0 < k) : exists_monic_division_degree_bound c p * k ∣ exists_monic_division_degree_bound (c * k) p := by
  have h : c ≤ c * k := Nat.le_mul_of_pos_right c hk
  unfold exists_monic_division_degree_bound
  rw [mul_right_comm, mul_right_comm c]
  exact mul_dvd_mul (mul_dvd_mul_left _ (pow_dvd_pow p h)) ((Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ h).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right h)))
def admissible_parameter_pair (e : RationalMatrixAlgebraConditions D C p) (r₀ c c' : ℕ) : Prop := (∀ x 𝔱 (f : ℕ) u, c ∣ f → root_coordinate_condition_2 D 𝔱 x → C.GaloisLevelCompatibility (e.v.σ ^ f) x x u →
  ∃ δ, root_datum_compatible D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ f • δ) ∧ ∀ M, Ari_100 p M → Eqv p M δ (pairing_condition_of_abs_det_le (u M))) ∧
  ∀ x 𝔱 δ' (g : transform_compatible D.n (EventuallyRingHom p)) (f : ℕ), 0 < f → root_coordinate_condition_2 D 𝔱 x → root_datum_compatible D 𝔱 δ' → Lie.ProductFieldAutomorphism D.L g → (∀ a ∈ 𝔱, g *ᵥ isa_101 p a = isa_101 p a) →
    g ^ f = skew_adjoint_of_hermitian_contraction p δ' → ∃ δ, root_datum_compatible D 𝔱 δ ∧ δ ^ f = δ' ^ c' ∧ ∀ q, q.1.1 ∣ r₀ → (skew_adjoint_of_hermitian_contraction p δ).map (· q) = (g ^ c').map (· q)
def rational_matrix_algebra_extension_condition (e : RationalMatrixAlgebraConditions D C p) : Prop := ∀ a ∈ e.eventual_transform_set, Lie.ProductFieldAutomorphism D.L a ∧ a⁻¹ ∈ e.eventual_transform_set ∧ ∀ b ∈ e.eventual_transform_set, a * b ∈ e.eventual_transform_set
theorem rational_matrix_algebra_extension_condition.exi_104 (G : rational_matrix_algebra_extension_condition e) {a} (h : a ∈ e.eventual_transform_set) : a * a⁻¹ = 1 ∧ a⁻¹ * a = 1 :=
  have := (isUnit_iff_isUnit_det a).1 (G a h).1.1
  ⟨mul_nonsing_inv a this, nonsing_inv_mul a this⟩
variable {Y c₀ Λ} {P : WittCoordinateLift e} {b γ ϱ N f h₁ Q Z Δ} {𝔱 : RootCorootAxioms D.n} {r₀ c c' : ℕ}
theorem PermutedRelationCompatibility.exists_equivariant_power_lift (R : admissible_parameter_pair e r₀ c c') (h3 : 3 < p) (zero_free_polydisc_iff_ring_bifiltration : PermutedRelationCompatibility Y c₀ Λ P b γ ϱ N f h₁ Q Z Δ) (m : root_coordinate_condition_2 D 𝔱 Z.y) :
    ∃ δ, root_datum_compatible D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ (f * c) • δ) ∧ skew_adjoint_of_hermitian_contraction p δ * Z.a = Z.a * γ ^ (f * c) := by
  obtain ⟨u, u', h1, h2, h4⟩ := zero_free_polydisc_iff_ring_bifiltration.frob.2.2.2 c
  obtain ⟨δ, i, j, k⟩ := R.1 _ 𝔱 _ u (dvd_mul_left c f) m h1
  refine ⟨δ, i, j, ?_⟩
  rw [← h4, eq_of_all_level_congruences hp.out h3 fun M l => valuation_condition_iff_cartier_1.2 fun q =>
    (valuation_condition_iff_cartier_1.1 (matrix_congruent_of_equiv hp.out (k M l)) q).trans (valuation_condition_iff_cartier_1.1 (h2 M l.1 l.2.2) q)]
theorem PermutedRelationCompatibility.prime_power_move_estimate (R : admissible_parameter_pair e r₀ c c') (G : rational_matrix_algebra_extension_condition e) (h3 : 3 < p) (hc : 0 < c) (hγ : γ ∈ exists_subgroup_matrix_decomposition D p 3)
    (zero_free_polydisc_iff_ring_bifiltration : PermutedRelationCompatibility Y c₀ Λ P b γ ϱ N f h₁ Q Z Δ) (m : root_coordinate_condition_2 D 𝔱 Z.y) (ta : root_coroot_compatibility_3 Z.a 𝔱 γ) {x w' E j} (mv : orbit_approximation (p ^ j) ⟨x, w'⁻¹, E⟩ Z)
    (k : ℕ) : ∃ α β : transform_compatible D.n ℚ, D.Hom D α ∧ D.Hom D β ∧ β * α = 1 ∧ α * β = 1 ∧ polynomial_ideal_point_set_condition (p ^ j) α ∧ Z.a = skew_adjoint_of_hermitian_contraction p α * w'⁻¹ ∧
      w'⁻¹ * w' = 1 ∧ (∀ q, CartierOperator q 1 w'⁻¹) ∧ root_coordinate_condition_2 D (𝔱.map β.mulVecLin) x ∧
      (∀ g, root_coroot_compatibility_3 Z.a 𝔱 g ↔ ∀ z ∈ 𝔱.map β.mulVecLin, g *ᵥ w' *ᵥ isa_101 p z = w' *ᵥ isa_101 p z) ∧
      ∃ δ, root_datum_compatible D (𝔱.map β.mulVecLin) δ ∧ IsIntegral ℤ ((p : ℚ) ^ (c' * k) • δ) ∧
        w' * skew_adjoint_of_hermitian_contraction p (δ ^ (f * c)) = γ ^ (c' * k * (f * c)) * w' ∧
        ∀ q : prime_matrix_type p, q.1.1 ∣ r₀ → (w' * skew_adjoint_of_hermitian_contraction p δ).map (· q) = (γ ^ (c' * k) * w').map (· q) := by
  obtain ⟨α, hα, specialize_coefficients, complex_linear_part_basis, -⟩ := mv
  have dα := ideal_point_of_weighted_pullback hα
  obtain ⟨-, a, β, b', e1, e2, den⟩ := hα
  have hz := mem_integral_set_of_level_three (e := e) zero_free_polydisc_iff_ring_bifiltration.on.1
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := G.exi_104 hz
  have bracket_quadratic_form_le : skew_adjoint_of_hermitian_contraction p β * skew_adjoint_of_hermitian_contraction p α = 1 := by rw [← local_matrix_map_mul, e1, endpoint_order_one]
  have spe_100 : w'⁻¹ = skew_adjoint_of_hermitian_contraction p β * Z.a := by rw [complex_linear_part_basis, ← Matrix.mul_assoc, bracket_quadratic_form_le, Matrix.one_mul]
  have finite_prime_condition_of_max_valuation_diff : w'⁻¹ * (Z.a⁻¹ * skew_adjoint_of_hermitian_contraction p α) = 1 := by rw [spe_100, Matrix.mul_assoc, ← Matrix.mul_assoc Z.a, map_zeta_ratio_inv_action, Matrix.one_mul, bracket_quadratic_form_le]
  have integral_polynomial_hypothesis_of_aux_conditions : w'⁻¹ * w' = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (isUnit_nonsing_inv_iff.1 (IsUnit.of_mul_eq_one _ finite_prime_condition_of_max_valuation_diff)))
  have eval_zero_combination_eq_sq : w' * skew_adjoint_of_hermitian_contraction p β = Z.a⁻¹ := by
    rw [← Matrix.mul_one (w' * _), ← map_zeta_ratio_inv_action, Matrix.mul_assoc, ← Matrix.mul_assoc _ Z.a, ← spe_100, ← Matrix.mul_assoc,
      mul_eq_one_comm.1 integral_polynomial_hypothesis_of_aux_conditions, Matrix.one_mul]
  have h_loc_14860 : Z.a⁻¹ * skew_adjoint_of_hermitian_contraction p α = w' := by rw [← eval_zero_combination_eq_sq, Matrix.mul_assoc, bracket_quadratic_form_le, Matrix.mul_one]
  have hF : 0 < f * c := Nat.mul_pos zero_free_polydisc_iff_ring_bifiltration.frob.1 hc
  obtain ⟨δ', i', j', k'⟩ := zero_free_polydisc_iff_ring_bifiltration.exists_equivariant_power_lift R h3 m
  have hg : ∀ n : ℕ, (Z.a * γ * Z.a⁻¹) ^ n = Z.a * γ ^ n * Z.a⁻¹ := fun n => (map_pow (exists_alg_equiv_of_fixed_values map_zeta_ratio_inv_action determinant_product_equations_of_fintype) γ n).symm
  have hw : ∀ n : ℕ, w' * (skew_adjoint_of_hermitian_contraction p β * (Z.a * γ * Z.a⁻¹) ^ n * skew_adjoint_of_hermitian_contraction p α) = γ ^ n * w' := fun n => by
    rw [hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, eval_zero_combination_eq_sq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, determinant_product_equations_of_fintype, Matrix.one_mul,
      Matrix.mul_assoc, h_loc_14860]
  have mul_106 : (Z.a * γ * Z.a⁻¹) ^ (f * c) = skew_adjoint_of_hermitian_contraction p δ' := by rw [hg, ← k', Matrix.mul_assoc, map_zeta_ratio_inv_action, Matrix.mul_one]
  obtain ⟨δ, i, j₁, j₂⟩ := R.2 _ 𝔱 δ' (Z.a * γ * Z.a⁻¹) _ hF m i'
    (G _ ((G _ ((G _ hz).2.2 _ (mem_integral_set_of_level_three hγ))).2.2 _ (G _ hz).2.1)).1 (fun z h => by rw [← mulVec_mulVec]; exact ta z h) mul_106
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (δ ^ k) ^ (f * c) = δ' ^ (c' * k) := by rw [← pow_mul, mul_comm, pow_mul, j₁, pow_mul]
  refine ⟨α, β, a, b', e1, e2, dα, complex_linear_part_basis, integral_polynomial_hypothesis_of_aux_conditions, fun q => spe_100 ▸ (cartier_operator_of_integral_coordinates (fun i i' => (den i' i).2) q).definable_matrix_mul_eq_one (cartier_operator_and_inv zero_free_polydisc_iff_ring_bifiltration.on.1 q).1, ?_,
    fun g => ⟨?_, fun h z hz => ?_⟩, β * δ ^ k * α, (i.pow k).map a b' e1 e2, ?_, ?_, fun q hq => ?_⟩
  · have := m.map b' e1 e2
    rwa [specialize_coefficients, ← action_iff_mul_action, e1, trace_one_ne_zero_of_finite_extension] at this
  · rintro h _ ⟨z, hz, rfl⟩
    have := congrArg (Z.a⁻¹ *ᵥ ·) (h z hz)
    rw [mulVecLin_apply, ← padic_cast_mul_vec, mulVec_mulVec _ w', eval_zero_combination_eq_sq]
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, determinant_product_equations_of_fintype, Matrix.one_mul] using this
  · have := h _ ⟨z, hz, rfl⟩
    rw [mulVecLin_apply, ← padic_cast_mul_vec, mulVec_mulVec _ w', eval_zero_combination_eq_sq] at this
    rw [← mulVec_mulVec, this, mulVec_mulVec, map_zeta_ratio_inv_action, one_mulVec]
  · have := map_isIntegral_int (exists_alg_equiv_of_fixed_values e1 e2) (is_integral_of_pow hF (z := (p : ℚ) ^ (c' * k) • δ ^ k) (by
      rw [smul_pow, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ← pow_mul, mul_comm, pow_mul, ← smul_pow]; exact j'.pow _))
    rwa [show exists_alg_equiv_of_fixed_values e1 e2 _ = β * _ * α from rfl, Matrix.mul_smul, Matrix.smul_mul] at this
  · rw [← hw, show (β * δ ^ k * α) ^ (f * c) = β * _ * α from (map_pow (exists_alg_equiv_of_fixed_values e1 e2) _ _).symm, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, local_matrix_map_mul, local_matrix_map_mul, padic_map_pow, ← mul_106,
      ← pow_mul, mul_comm (f * c)]
  · let ev := (Pi.evalRingHom (fun q : prime_matrix_type p => ℚ_[q.1.1]) q).mapMatrix (m := Fin D.n)
    show ev (w' * skew_adjoint_of_hermitian_contraction p (β * δ ^ k * α)) = ev (γ ^ (c' * k) * w')
    rw [← hw, local_matrix_map_mul, local_matrix_map_mul, padic_map_pow, pow_mul]
    simp only [map_mul ev, map_pow ev _ k]
    rw [show ev (skew_adjoint_of_hermitian_contraction p δ) = ev ((Z.a * γ * Z.a⁻¹) ^ c') from j₂ q hq]
omit hp in
theorem growth_subalgebra_mono_1 {n l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {R : Type} [CommRing R] {Λ Λ' : growth_subalgebra.IntegralLieBracketBasis l} {A A' : Subring R} (h : Λ ≤ Λ') (h' : A ≤ A') :
    growth_subalgebra.G H Λ A ≤ growth_subalgebra.G H Λ' A' := sup_le_sup (Submonoid.closure_mono fun _ ⟨ν, u, a, b, c⟩ => ⟨ν, u, h' a, h' b, c⟩)
  (Submonoid.closure_mono fun _ ⟨i, a, b, x, c, d⟩ => ⟨i, a, h b, x, h' c, d⟩)
omit hp in
theorem mem_growth_group_and_core {e : Loc p} {Λ b} (h : ∃ k ∈ growth_subalgebra.G e.H Λ e.W.toSubring, b = k * e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ) :
    b ∈ growth_subalgebra.G e.H ⊤ ⊤ ∧ e.SiegelGeometryCoreHypotheses Λ e.μ b 1 := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨mul_mem (growth_subalgebra_mono_1 le_top le_top hk) ((le_sup_left : growth_subalgebra.T _ _ ≤ _) (Submonoid.subset_closure ⟨_, _, trivial, trivial, rfl⟩)),
    one_mem _, k, hk, 1, one_mem _, by rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _)]⟩
theorem exists_pow_bound_entries {n : ℕ} (ν : ℂ → ℝ) (ϱ : transform_compatible n ℂ) : ∃ B : ℕ, ∀ i j, ν (ϱ i j) ≤ p ^ B := by
  obtain ⟨M, h⟩ := (Set.finite_range fun i : Fin n × Fin n => ν (ϱ i.1 i.2)).bddAbove
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt M (Nat.one_lt_cast.2 hp.out.one_lt : (1 : ℝ) < p)
  exact ⟨B, fun i j => (h ⟨(i, j), rfl⟩).trans hB.le⟩
omit hp in
theorem auxiliary_prime_matrix_condition.pow {q η} (h : auxiliary_prime_matrix_condition (p := p) D q η) {m : ℕ} (hm : 0 < m) : auxiliary_prime_matrix_condition D q (η ^ m) := fun k hk => by
  rw [← pow_mul]
  exact h _ (Nat.mul_pos hm hk)
omit hp in
theorem mem_derivation_residue_set_top {n : ℕ} (y : complex_coordinate_condition n ℝ) : y ∈ derivation_residue_set (⊤ : RootCorootAxioms n) := by
  rw [pi_eq_sum_univ' y]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp only [cartier_operator_of_perfect_field, Pi.single_apply]; split_ifs <;> simp⟩)
theorem EtaleSolution.surjective_aeval_of_presentation_equiv {c x h} (a : EtaleSolution P c x h) (u : IsUnit h) : Function.Surjective P.E.mulVec := fun z => by
  obtain ⟨-, -, Q, ⟨d, -, α, ⟨-, -, β, -, -, e2, -⟩, -, -, spe_100⟩, -, E₀, on, finite_prime_condition_of_max_valuation_diff⟩ := a
  obtain ⟨z', hz⟩ : h⁻¹ *ᵥ z ∈ LinearMap.range E₀.mulVecLin := by
    rw [Submodule.eq_top_of_finrank_eq ((c.fr _ _ _ on).2.1.1.trans (Module.finrank_fin_fun ℂ).symm)]
    trivial
  refine ⟨integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses β *ᵥ z', ?_⟩
  rw [← spe_100, finite_prime_condition_of_max_valuation_diff, mulVec_mulVec, Matrix.mul_assoc, show integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses β = integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (α * β) from
    (Matrix.map_mul (f := Rat.castHom ℂ)).symm, e2, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.mul_one,
    ← mulVec_mulVec, show E₀ *ᵥ z' = _ from hz, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u), one_mulVec]
theorem simple_pole_generator_criterion (h : AnalyticParametrization P b γ) : GeneralPosition_1 D ⊤ 0 P.y ∧ witt_lift_compatible ⊤ 0 ⊤ P := by
  obtain ⟨-, ⟨h, -, u, -, -, c, x, a, -⟩, -⟩ := h
  obtain ⟨i, hy, -⟩ := a.2.1.1
  refine ⟨⟨⟨hy, fun _ _ _ _ => trivial, mem_derivation_residue_set_top _⟩, trivial, fun z _ => by simp [ad, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero], fun _ _ h z _ => h z trivial,
    0, trivial, fun _ _ => trivial⟩, Set.ext fun z => ⟨fun _ _ _ => trivial, fun _ => ?_⟩⟩
  obtain ⟨z', rfl⟩ := a.surjective_aeval_of_presentation_equiv (u.map e.K.subtype.mapMatrix) z
  refine ⟨z', ⟨by simp [ad], fun x _ => ?_⟩, rfl⟩
  rw [pi_eq_sum_univ' (D.pm x *ᵥ z')]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, mem_derivation_residue_set_top _, funext fun j => by
    simp only [block_mem_lie_algebra_iff, Pi.single_apply]; split_ifs <;> simp⟩)
omit hp in
theorem ad_mul_vec_eq_zero_of_mem {U : RootCorootAxioms D.n} {t : complex_coordinate_condition D.n ℚ} {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ derivation_residue_set U) (h : ∀ a ∈ U, ad D.L ℚ a *ᵥ t = 0) :
    ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field t = 0 := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    have : ad D.L ℝ (cartier_operator_of_perfect_field a) = (ad D.L ℚ a).map (Rat.castHom ℝ) := Matrix.ext fun i j => by simp [ad, cartier_operator_of_perfect_field, Matrix.sum_apply]
    exact funext fun i => this ▸ (RingHom.map_mulVec (Rat.castHom ℝ) _ t i).symm.trans (by rw [h a ha]; simp)
  | zero => simp [ad]
  | add a b _ _ ha hb => rw [show ad D.L ℝ (a + b) = ad D.L ℝ a + ad D.L ℝ b by simp [ad, add_smul, Finset.sum_add_distrib],
      add_mulVec, ha, hb, add_zero]
  | smul r a _ ha => rw [show ad D.L ℝ (r • a) = r • ad D.L ℝ a by simp [ad, Finset.smul_sum, smul_smul], smul_mulVec, ha, smul_zero]
omit hp in
theorem finite_conjugates_of_integral_tuple {n : ℕ} {θ z : transform_compatible n ℚ} (h : z ∈ Algebra.adjoin ℚ {θ}) : (minpoly ℚ z).natDegree ≤ (minpoly ℚ θ).natDegree := by
  rw [show minpoly ℚ z = minpoly ℚ (⟨z, h⟩ : Algebra.adjoin ℚ {θ}) from
    minpoly.algHom_eq (Algebra.adjoin ℚ {θ}).val Subtype.val_injective ⟨z, h⟩]
  refine (minpoly.natDegree_le _).trans ?_
  rw [← Subalgebra.finrank_toSubmodule, ← Submodule.span_range_natDegree_eq_adjoin (minpoly.monic (Matrix.isIntegral θ))
    (minpoly.aeval ℚ θ)]
  exact (finrank_span_finset_le_card _).trans ((@Finset.card_image_le _ _ _ _ (_)).trans_eq (Finset.card_range _))
omit hp in
theorem exists_algebraic_fixed_generator {ζ ζ' : ℂ} (h : IsAlgebraic ℚ ζ) (h' : IsAlgebraic ℚ ζ') :
    ∃ z : ℂ, IsAlgebraic ℚ z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ ζ = ζ ∧ σ ζ' = ζ' :=
  haveI := IntermediateField.finiteDimensional_adjoin_pair h.isIntegral h'.isIntegral
  let ⟨z, a, b⟩ := exists_automorphism_determining_element (IntermediateField.adjoin ℚ {ζ, ζ'})
  ⟨z, a, fun σ e => ⟨b σ e _ (IntermediateField.subset_adjoin _ _ (.inl rfl)), b σ e _ (IntermediateField.subset_adjoin _ _ (.inr rfl))⟩⟩

omit hp in
theorem ranked_value_field_condition : number_field_extension_condition_39 := by
  rintro S ⟨env, rec, root, adic_matrix_lifting_of_estimates, grp, -, split_frame_polynomial_bound, base, rat, field_condition_of_theta_valuation, matrix_criterion_of_valuation_reduction, tor, pass, exists_nonzero_specialization_factor, theta, germ_bound_of_invertible_intertwiner, den, ord, -, -⟩ hb exists_common_valuation_denominator D complexity_select_option r₀ hr h2
  obtain ⟨g, c1, ζ, map_zeta_ratio_inv_action, env⟩ := env D complexity_select_option
  obtain ⟨nat_matrix_to_real, ζ', hR, determinant_product_equations_of_fintype, rec⟩ := rec D complexity_select_option
  obtain ⟨eq_zero_of_forall_lie_eq_zero, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := exists_algebraic_fixed_generator map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  obtain ⟨weierstrass_coordinate_data, hY, adic_matrix_lifting_of_estimates⟩ := adic_matrix_lifting_of_estimates D _ g complexity_select_option
  obtain ⟨c2, -, grp⟩ := grp D _ g complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, split_frame_polynomial_bound⟩ := split_frame_polynomial_bound D _ g complexity_select_option
  obtain ⟨integer_ring_criterion_of_saturation, -, base⟩ := base D _ g complexity_select_option
  obtain ⟨curve_point_bound_of_auxiliary_bounds, -, rat⟩ := rat D _ g complexity_select_option
  obtain ⟨valuation_extension_of_approximation, -, field_condition_of_theta_valuation⟩ := field_condition_of_theta_valuation D _ g complexity_select_option
  obtain ⟨polynomial_reduction_of_finite_count, -, matrix_criterion_of_valuation_reduction⟩ := matrix_criterion_of_valuation_reduction D _ g complexity_select_option
  obtain ⟨polynomial_criterion_of_valuation_bounds, -, tor⟩ := tor g.toHomogeneousMonomialCircuit
  obtain ⟨coordinate_field_const, hP, pass⟩ := pass D _ g complexity_select_option
  obtain ⟨polynomial_elimination_of_local_criteria, -, exists_nonzero_specialization_factor⟩ := exists_nonzero_specialization_factor D _ g complexity_select_option
  obtain ⟨h_mem_1919, -, ord⟩ := ord D _ g complexity_select_option
  obtain ⟨polynomial_degree_hypothesis_holds, -, hb⟩ := hb D _ g complexity_select_option
  obtain ⟨_, theta⟩ := theta D
  obtain ⟨continuous_dbar_norm_sq_sum, den⟩ := den D
  have h0 : 0 < eq_zero_of_forall_lie_eq_zero * (coordinate_field_const * nat_matrix_to_real) := by positivity
  obtain ⟨tot_100, -, exists_common_valuation_denominator⟩ := exists_common_valuation_denominator r₀ _ hr.out.pos h0 D _ g complexity_select_option
  refine ⟨_, c1 + nat_matrix_to_real + weierstrass_coordinate_data + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation + polynomial_reduction_of_finite_count + polynomial_criterion_of_valuation_bounds + coordinate_field_const + polynomial_elimination_of_local_criteria + h_mem_1919 + polynomial_degree_hypothesis_holds + tot_100 + r₀, z, h0, unit_equation_ratio_height_le,
    fun p v y u cp cont_diff_at_smul_fderiv_apply cg hc hz good mk => ?_⟩
  haveI := Fact.mk v.hp.1
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (four_tuple_coordinates _ hz).1
  have G : rational_matrix_algebra_extension_condition e := fun a h => ⟨((split_frame_polynomial_bound p e eg (by omega)).2 a ((grp p e eg (by omega)).2.1 h)).1,
    (((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : admissible_parameter_pair e (3 * r₀) nat_matrix_to_real eq_zero_of_forall_lie_eq_zero := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (four_tuple_coordinates _ hz).2, root p⟩
  obtain ⟨Y, adic_matrix_lifting_of_estimates⟩ := adic_matrix_lifting_of_estimates p e eg (by omega)
  obtain ⟨E, b, γ, root_system_element, bs⟩ := base p e eg (by omega) y u good mk
  obtain ⟨η, h_le_2666, h_le_4011, h_le_4886, eta_lt_quarter⟩ := (matrix_criterion_of_valuation_reduction p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk root_system_element cont_diff_at_smul_fderiv_apply cg).1
  obtain ⟨j, sj⟩ := (rat p e eg (by omega) _ b γ bs).2.2 η h_le_2666 h_le_4011
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, m, hm, -, pp⟩ := ((rat p e eg (by omega) _ b γ bs).2.1 η j sj).2 h_le_4886
  have wn := bs.2.2.2.2.2
  have is_semisimple_ad_of_commuting := field_condition_of_theta_valuation p e eg (by omega) _ b γ bs
  obtain ⟨ϱ, t1, t2, matrix_submodule_bound_combined⟩ := tor p e.toLoc (congrArg LocalSubgroupData.toHomogeneousMonomialCircuit eg) (by omega) b {j ^ m} (mem_growth_group_and_core wn).1 is_semisimple_ad_of_commuting.1 bs.2.2.1 (by
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨pow_mem derivation_coordinate_eq_sum m, is_semisimple_ad_of_commuting.2 _ _ pp, (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) deriv_eq_sub_base_value), Commute.pow_left tensor_valuation_bound m, trivial,
      pp.2.2⟩)
  obtain ⟨B, hB⟩ := exists_pow_bound_entries (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, zero_free_polydisc_iff_ring_bifiltration⟩ := pass p e eg (by omega) _ Y adic_matrix_lifting_of_estimates ⊤ _ b γ ϱ B bs (mem_growth_group_and_core wn).2 t1 t2 hB
  obtain ⟨c, x, h, a1, a2⟩ := zero_free_polydisc_iff_ring_bifiltration.unit
  obtain ⟨𝔱, -, -, mt, -, -, -, -, -, -, -, ta, -⟩ := exists_nonzero_specialization_factor p e eg (by omega) Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (zero_free_polydisc_iff_ring_bifiltration.fix _ _ pp (matrix_submodule_bound_combined _ (Finset.mem_singleton_self _))) (eta_lt_quarter.pow hm)
  have ta := ta γ (mem_integral_set_of_level_three bs.2.2.2.1) pp.2.1.symm
  obtain ⟨a, ha⟩ := hb p e eg (by omega) (2 * (coordinate_field_const * (B + 1)))
  obtain ⟨x, hx, w, w', E', -, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y ⊤ 0 ⊤ _ b γ ϱ _ f h₁ Q Z Δ a hY hP adic_matrix_lifting_of_estimates (simple_pole_generator_criterion bs).1
    (simple_pole_generator_criterion bs).2 bs wn zero_free_polydisc_iff_ring_bifiltration ha
  obtain ⟨α, β, -, -, -, -, -, -, integral_polynomial_hypothesis_of_aux_conditions, iterate_five_apply, mt', h_loc_5229, δ, d1, d2, d3, analytic_complexity_bound⟩ := zero_free_polydisc_iff_ring_bifiltration.prime_power_move_estimate R G (by omega) hR bs.2.2.2.1 mt ta mv (coordinate_field_const * nat_matrix_to_real)
  obtain ⟨t, ht, sp⟩ := (germ_bound_of_invertible_intertwiner D _ x mt').2
  obtain ⟨θ, N, -, h_le_4518, -, h_loc_18791⟩ := theta x hx.1 t (∑ i, (t i).natAbs) (fun i => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (ad_mul_vec_eq_zero_of_mem mt'.1.2.2 ((mt'.2 _).1 ht))
  have h_loc_8123 := h_loc_18791 1 one_pos
  rw [pow_one] at h_loc_8123
  have i0 : root_datum_compatible D _ θ := ⟨h_le_4518.2.1, (ideal_point_of_weighted_pullback h_le_4518).2.1, fun z hz => (h_loc_8123.2 z).2 ((mt'.2 z).1 hz _ ht)⟩
  have h_exists_141 := sp.trans (Nat.add_le_add_right (Nat.sub_le_sub_right (finite_conjugates_of_integral_tuple h_loc_8123.1) 1) _)
  have exi_145 := fun δ N' i => den _ x θ δ N N' mt' i0 i (ideal_point_of_weighted_pullback h_le_4518) h_exists_141
  have transcendence_basis_specialization_step := graded_family_frobenius_estimate (E := (weierstrass_coordinate_data * coordinate_field_const * (a + 1) * p ^ (coordinate_field_const * (B + 1) + 1)) ^ h_mem_1919 + N + (N + 2) ^ continuous_dbar_norm_sq_sum * p ^ (eq_zero_of_forall_lie_eq_zero * (coordinate_field_const * nat_matrix_to_real)) +
      ((N + 2) ^ continuous_dbar_norm_sq_sum + (eq_zero_of_forall_lie_eq_zero * (coordinate_field_const * nat_matrix_to_real) + 1) * (f * nat_matrix_to_real)))
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ root_system_element lw (G.exi_104 (mem_integral_set_of_level_three bs.2.2.2.1)).1
    (fun q => (cartier_operator_and_inv bs.2.2.2.1 q).2) integral_polynomial_hypothesis_of_aux_conditions iterate_five_apply mt' ((h_loc_5229 γ).1 ta) i0 (ideal_point_of_weighted_pullback h_le_4518) (exi_145 θ 1 i0).2.1 ⟨(exi_145 θ 1 i0).1, h_exists_141⟩
    (fun δ N' i => (exi_145 δ N' i).2.2) d1 d2 (Nat.mul_pos zero_free_polydisc_iff_ring_bifiltration.frob.1 hR) d3 analytic_complexity_bound
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ (by omega)⟩) (by omega) (by omega) (by omega)
  have le : p ^ tot_100 ≤ p ^ (c1 + nat_matrix_to_real + weierstrass_coordinate_data + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation + polynomial_reduction_of_finite_count + polynomial_criterion_of_valuation_bounds + coordinate_field_const + polynomial_elimination_of_local_criteria + h_mem_1919 + polynomial_degree_hypothesis_holds + tot_100 + r₀) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_common_valuation_denominator p e eg (by omega) _ b γ u _ _ x w _ θ δ bs mk root_system_element transcendence_basis_specialization_step
  refine ⟨_, _, x, w, _, θ, δ, transcendence_basis_specialization_step, ?_, fun valuation_subring_coordinate_criterion => ?_, fun N g a b c d => (mul_106 N g a b c d).trans (Nat.cast_le.2 le)⟩
  · rw [mul_comm eq_zero_of_forall_lie_eq_zero]
    exact ((mul_dvd_mul_right zero_free_polydisc_iff_ring_bifiltration.frob.2.2.1 nat_matrix_to_real).trans (degree_bound_mul_dvd hR)).trans ((dvd_mul_right _ _).trans (degree_bound_mul_dvd hT))
  · obtain ⟨η, a, b, c, ⟨N, d, d'⟩, N', f, f'⟩ := shifted_commutator_sandwich_eq_zero valuation_subring_coordinate_criterion
    exact ⟨η, a, b, c, ⟨N, d.trans le, d'⟩, N', f.trans le, f'⟩

end finite_scale_index.RankedValueSpace

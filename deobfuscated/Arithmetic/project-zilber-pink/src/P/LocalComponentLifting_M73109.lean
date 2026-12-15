import P.HomogeneousMemSpanOfDegreeGt_M26097
import P.DistLeOfRareResidueError_M15574
import P.ExistsIntermediateFieldWithIndepGenera_M94854
import P.IntegralMatrixHypotheses_M67818

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.A
open Matrix Finset finite_scale_index.L
open Real (log log_pow log_le_self log_natCast_nonneg log_nonneg)
section
variable {n c c₀ q : ℕ} [Fact q.Prime] {L : IntegralLieBracket n} {h : complex_coordinate_condition n ℚ_[q]} {E : ℤ → transform_compatible n ℚ_[q]} {τ τ' κ κ' : transform_compatible n ℚ_[q]}
abbrev pairing_eq_zero_of_dot_eq_zero (q : ℕ) [Fact q.Prime] : Subring ℚ_[q] := (NormedField.valuation (K := ℚ_[q])).integer
theorem ad_eigenvector_blocks : (q : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
variable (H : ExtendedAuxiliaryPolynomialBounds L c h E)
include H
theorem scaled_mem_lie_algebra (i : ∀ i, GeneratedFunctionAlgebra (pairing_eq_zero_of_dot_eq_zero q) (E i)) {s : ℤ} (hs : |s| ≤ c₀) (t : ∀ i, τ * E i = (q : ℚ_[q]) ^ (s * i) • E i) :
    GeneratedFunctionAlgebra (pairing_eq_zero_of_dot_eq_zero q) (((q ^ (c₀ * c) : ℕ) : ℚ_[q]) • τ) := fun a b => by
  rw [← mul_one τ, ← H.sum, mul_sum, smul_sum, Matrix.sum_apply]
  refine sum_mem fun k m => ?_
  obtain ⟨l, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ((c₀ * c : ℕ) : ℤ) + s * k by
    have := mul_le_mul hs (abs_le.2 (mem_Icc.1 m)) (abs_nonneg _) (Int.natCast_nonneg _)
    rw [← abs_mul] at this
    rw [Nat.cast_mul]
    linarith [neg_abs_le (s * k)])
  rw [t, smul_smul, Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ ad_eigenvector_blocks, e, zpow_natCast]
  exact mul_mem (pow_mem (natCast_mem _ q) l) (i k a b)
theorem parabolic_weight_action (c0 : 0 < c₀) (t : ∀ i, τ * E i = (q : ℚ_[q]) ^ ((c₀ : ℤ) * i) • E i) (u : IsUnit τ) (a : SurjectiveParabolicLieEndomorphism L κ) (e : κ' * κ = 1)
    (i : GeneratedFunctionAlgebra (pairing_eq_zero_of_dot_eq_zero q) κ) (i' : GeneratedFunctionAlgebra (pairing_eq_zero_of_dot_eq_zero q) κ') (z : τ * κ * E 0 = E 0) :
    (∀ m, 0 < m → ∀ a b, (τ * κ) ^ m *ᵥ a = a → (τ * κ) ^ m *ᵥ b = b → ad L _ a *ᵥ b = 0) ∧
      (τ * κ - 1).rank ≤ (minpoly ℚ_[q] (τ * κ)).natDegree - 1 := by
  have z' : κ * E 0 = E 0 := u.mul_left_cancel (by rw [← mul_assoc, z, t, mul_zero, zpow_zero, one_smul])
  obtain ⟨w, wei_121, hw⟩ := H.exists_adjoin_coeffs_of_valuation_cover _ ((a h).trans (by rw [show κ *ᵥ h = h by
    simpa only [← mulVec_mulVec, H.self] using congrArg    (· *ᵥ h) z'])) e i i' z'
  have N : ∀ k : ℤ, ‖w k * (q : ℚ_[q]) ^ ((c₀ : ℤ) * k)‖ = ‖(q : ℚ_[q])‖ ^ ((c₀ : ℤ) * k) := fun k => by
    rw [norm_mul, norm_zpow, show ‖w k‖ = 1 from congrArg NNReal.toReal (hw k).1, one_mul]
  have J := zpow_right_injective₀ (norm_pos_iff.2 (ad_eigenvector_blocks (q := q))) Padic.norm_p_lt_one.ne
  have c1 : (c₀ : ℤ) ≠ 0 := by omega
  refine H.bracket_eq_zero_of_fixed_by_pow (s := fun k => w k * (q : ℚ_[q]) ^ ((c₀ : ℤ) * k)) (fun k => by
    rw [mul_assoc, (hw k).2, mul_smul_comm, t, smul_smul]) (by simp [wei_121]) (fun k l e => mul_left_cancel₀ c1
      (J ((N k).symm.trans ((congrArg norm e).trans (N l))))) fun k com_109 m m0 e => mul_ne_zero c1 com_109 (J ?_)
  have := congrArg norm e
  rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) m0.ne', N] at this
  exact this.trans (zpow_zero _).symm
end
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p N N' : ℕ} {a b g : transform_compatible D.n (EventuallyRingHom p)} {𝔱 : RootCorootAxioms D.n} {π : transform_compatible D.n ℚ}
abbrev ev (q : prime_matrix_type p) : transform_compatible D.n (EventuallyRingHom p) →+* transform_compatible D.n ℚ_[q.1.1] := (Pi.evalRingHom _ q).mapMatrix
theorem eq_of_agree_on_eigenvectors (h : ∀ q, ev q a = ev q b) : a = b := Matrix.ext fun i j => funext fun q => congrFun₂ (h q) i j
theorem evaluation_mem_generated_algebra {q : prime_matrix_type p} (h : CartierOperator q 1 a) : GeneratedFunctionAlgebra (pairing_eq_zero_of_dot_eq_zero q.1.1) (ev q a) := h
theorem matrix_level_mul (h : matrix_level_condition N a) (h' : matrix_level_condition N' b) : matrix_level_condition (N * N') (a * b) := ⟨mul_pos h.1 h'.1, h.2.1.mul h'.2.1,
  valuation_condition_iff_cartier.2 fun q => by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact (valuation_condition_iff_cartier.1 h.2.2.1 q).definable_matrix_mul_eq_one (valuation_condition_iff_cartier.1 h'.2.2.1 q), valuation_condition_iff_cartier.2 fun q => by
    rw [Matrix.mul_inv_rev, mul_comm N, Nat.cast_mul, ← smul_mul_smul_comm]; exact (valuation_condition_iff_cartier.1 h'.2.2.2 q).definable_matrix_mul_eq_one (valuation_condition_iff_cartier.1 h.2.2.2 q)⟩
theorem matrix_level_inv (h : matrix_level_condition N a) : matrix_level_condition N a⁻¹ := ⟨h.1, isUnit_nonsing_inv_iff.2 h.2.1, h.2.2.2, by
  rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h.2.1)]; exact h.2.2.1⟩
theorem matrix_level_of_weighted_pullback {θ : transform_compatible D.n ℚ} (h : integral_matrix_polynomial_bound.WeightedPullbackData D D N θ) : matrix_level_condition N (skew_adjoint_of_hermitian_contraction p θ) := by
  obtain ⟨h0, -, -, -, ⟨A, e⟩, B, e'⟩ := K.weighted_pullback_self_iff.1 h
  exact ⟨h0, .of_mul_eq_one _ (K.matrix_transform_mul_inverse h), valuation_condition_iff_cartier.2 fun q => by rw [← rational_matrix_lift_nat_smul, ← e]; exact cartier_operator_of_integer_matrix A,
    valuation_condition_iff_cartier.2 fun q => by rw [K.inv_skew_adjoint_eq h, ← rational_matrix_lift_nat_smul, ← e']; exact cartier_operator_of_integer_matrix B⟩
theorem conjugate_fixed (j : IsScaledOrthogonalProjection 𝔱 π) (e : a * a⁻¹ = 1) : root_coroot_compatibility_3 a 𝔱 g ↔ g * (a⁻¹ * skew_adjoint_of_hermitian_contraction p π * a) = a⁻¹ * skew_adjoint_of_hermitian_contraction p π * a := by
  refine ⟨fun h => ?_, fun h x m => ?_⟩
  · have : a * g * (a⁻¹ * skew_adjoint_of_hermitian_contraction p π) = skew_adjoint_of_hermitian_contraction p π := Matrix.ext fun i k => by
      have := congrFun (h _ (j.1 (Pi.single k 1))) i
      rwa [mulVec_single_one, mulVec_mulVec, ← mul_assoc] at *
    conv_rhs => rw [← this, ← mul_assoc, ← mul_assoc a⁻¹, mul_eq_one_comm.1 e, one_mul, mul_assoc]
  · have := congrArg (a * · * a⁻¹) h
    simp only [← mul_assoc, e, one_mul] at this
    rw [mul_assoc _ a, mul_assoc _ a, e, mul_one, mul_one] at this
    rw [← j.2.1 x m, ← padic_cast_mul_vec, mulVec_mulVec, mulVec_mulVec, this]
theorem dyadic_degree_bounds (s c₁ c₂ : ℕ) : ∃ K : ℕ, ∀ (Z a l : ℝ) (N p : ℕ), Le Z a 1 → Le Z l 2 → Le Z p 1 → Le Z N 1 →
    (a + (p + ((p ^ s + 1) * ((3 * N * p) ^ c₁ + 1) : ℕ) * l) + 2) ^ c₂ ≤ Z ^ K :=
  ⟨_, fun _ _ _ _ _ a l p N => (((a.add (p.add ((((p.valuation_eq_uniformizer_pow_2 s).nonarchimedean_sum_le_one_mul (Le.c a.1 1)).sum_sq_norm_inner_matrix_mul_vec_eq ((((((Le.c a.1 3).sum_sq_norm_inner_matrix_mul_vec_eq N).sum_sq_norm_inner_matrix_mul_vec_eq p).valuation_eq_uniformizer_pow_2 c₁).nonarchimedean_sum_le_one_mul
    (Le.c a.1 1)))).mul l))).add (Le.c a.1 2)).pow c₂).2.2⟩
variable [Fact p.Prime]
theorem level_one_of_subgroup_mem (h3 : 3 < p) (h : a ∈ exists_subgroup_matrix_decomposition D p 3) : matrix_level_condition 1 a := ⟨one_pos, .of_mul_eq_one _ (K.mul_inv_of_mem_fiber h3 h.1),
  valuation_condition_iff_cartier.2 fun q => by rw [Nat.cast_one, one_smul]; exact K.cartier_operator_and_inv h, by rw [Nat.cast_one, one_smul]; exact h.2.2⟩
theorem local_component_lifting (h3 : 3 < p) {G : Set (transform_compatible D.n (EventuallyRingHom p))} (G2 : G ⊆ fib_100 D p) (weighted_projectors_mul_inverse : ∀ g ∈ fib_100 D p, Lie.ProductFieldAutomorphism D.L g) {c c₀ : ℕ} (c0 : 0 < c₀)
    (q : prime_matrix_type p) (bounded_integral_relation_of_rational : ∀ h, MatrixReduction.IntegralMatrixRealization D q.1.1 h → ∃ τ ∈ G, (∀ q', q' ≠ q → τ.map (· q') = 1) ∧ ∀ (x : complex_coordinate_condition D.n ℚ_[q.1.1]) (i : ℤ),
      ad D.L _ h *ᵥ x = (i : ℚ_[q.1.1]) • x → τ.map (· q) *ᵥ x = (q.1.1 : ℚ_[q.1.1]) ^ (c₀ * i : ℤ) • x)
    (k : a ∈ exists_subgroup_matrix_decomposition D p 3) (j : IsScaledOrthogonalProjection 𝔱 π) (s : WeightFiltrationSplitting D c π q.1.1) : ∃ τ ∈ G, (∀ q', q' ≠ q → ev q' τ = 1 ∧ ev q' τ⁻¹ = 1) ∧ root_coroot_compatibility_3 a 𝔱 τ ∧
      matrix_level_condition (q.1.1 ^ (c₀ * c)) τ ∧ ∀ η, ∀ κ ∈ exists_subgroup_matrix_decomposition D p 3, ev q η = ev q τ * ev q κ → root_coroot_compatibility_3 a 𝔱 η → auxiliary_prime_matrix_condition D q η ∧
        ((η - 1).map (· q)).rank ≤ (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree - 1 := by
  classical
  obtain ⟨_, h, E, H, e0, h_loc_17204⟩ := s
  have r := K.mul_inv_of_mem_fiber h3 k.1
  have hm := fun g (m : g ∈ fib_100 D p) => B.map_ad_intertwining (Pi.evalRingHom _ q) (weighted_projectors_mul_inverse g m).2
  have l : ∀ g ∈ fib_100 D p, ∀ q, ev q g⁻¹ * ev q g = 1 := fun g m q => by rw [← map_mul, K.inv_mul_of_mem_fiber h3 m, map_one]
  have H' := H.conj (g := ev q a⁻¹) (hm _ (K.inv_mem_matrix_set h3 k).1) (mul_eq_one_comm.1 (l a k.1 q))
  have sublattice_degree_inequalities : ∀ i, GeneratedFunctionAlgebra (pairing_eq_zero_of_dot_eq_zero q.1.1) (ev q a⁻¹ * E i * ev q a) := fun i => ((evaluation_mem_generated_algebra (cartier_operator_and_inv k q).2).mul (h_loc_17204 i)).mul (evaluation_mem_generated_algebra (cartier_operator_and_inv k q).1)
  have e1 : ev q a⁻¹ * E 0 * ev q a = ev q (a⁻¹ * skew_adjoint_of_hermitian_contraction p π * a) := by rw [map_mul, map_mul, e0]; rfl
  obtain ⟨τ, m, t1, t2⟩ := bounded_integral_relation_of_rational _ ⟨_, H'.conjugate_matrix_action_bound⟩
  have t : ∀ i, ev q τ * (ev q a⁻¹ * E i * ev q a) = (q.1.1 : ℚ_[q.1.1]) ^ (c₀ * i : ℤ) • _ := fun i =>
    mulVec_injective (funext fun x => by
      rw [← mulVec_mulVec, smul_mulVec]; exact t2 _ i (by rw [mulVec_mulVec, H'.le, smul_mulVec]))
  have matrix_submodule_bound_combined : ∀ q', q' ≠ q → ev q' τ = 1 ∧ ev q' τ⁻¹ = 1 := fun q' z => ⟨t1 q' z, by
    rw [← l τ (G2 m) q', show ev q' τ = 1 from t1 q' z, mul_one]⟩
  have d : ∀ (g : transform_compatible D.n (EventuallyRingHom p)) (N : ℕ), (∀ q', q' ≠ q → ev q' g = 1) → GeneratedFunctionAlgebra (pairing_eq_zero_of_dot_eq_zero q.1.1) ((N : ℚ_[q.1.1]) • ev q g) →
      matrix_congruent_at_level 1 ((N : EventuallyRingHom p) • g) 0 := fun g N o i => valuation_condition_iff_cartier.2 fun q' a b => by
    rcases eq_or_ne q' q with rfl | z
    · exact i a b
    · exact (norm_mul_le (N : ℚ_[q'.1.1]) (g a b q')).trans (mul_le_one₀ (padic_inv_norm_le_of_dvd q' N) (norm_nonneg _)
        ((congrArg norm (congrFun₂ ((o q' z).trans (map_one (ev q')).symm) a b)).trans_le (one_out_action_eq_self a b)))
  refine ⟨τ, m, matrix_submodule_bound_combined, (conjugate_fixed j r).2 (eq_of_agree_on_eigenvectors fun q' => ?_), ⟨pow_pos q.1.2.pos _, (weighted_projectors_mul_inverse τ (G2 m)).1,
    d _ _ t1 (scaled_mem_lie_algebra H' sublattice_degree_inequalities (Nat.abs_cast c₀).le t), d _ _ (fun q' z => (matrix_submodule_bound_combined q' z).2) (scaled_mem_lie_algebra H' sublattice_degree_inequalities (s := -c₀)
      ((abs_neg _).trans (Nat.abs_cast c₀)).le fun i => ?_)⟩, fun η κ k' e ta => ?_⟩
  · rw [map_mul]
    rcases eq_or_ne q' q with rfl | z
    · rw [← e1, t, mul_zero, zpow_zero, one_smul]
    · rw [(matrix_submodule_bound_combined q' z).1, one_mul]
  · rw [neg_mul, _root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ ad_eigenvector_blocks), ← mul_smul_comm, ← t, ← mul_assoc, l τ (G2 m), one_mul]
  have := parabolic_weight_action H' c0 t ((weighted_projectors_mul_inverse τ (G2 m)).1.map (ev q)) (κ := ev q κ) (hm κ k'.1) (l κ k'.1 q) (evaluation_mem_generated_algebra (cartier_operator_and_inv k' q).1)
    (evaluation_mem_generated_algebra (cartier_operator_and_inv k' q).2) (by
    rw [← e, e1, ← map_mul, (conjugate_fixed j r).1 ta])
  rw [← e] at this
  refine ⟨fun m m0 a b u v => this.1 m m0 a b (map_pow (ev q) η m ▸ u) (map_pow (ev q) η m ▸ v), ?_⟩
  rw [show (η - 1).map (· q) = ev q η - 1 from (map_sub (ev q) η 1).trans (by rw [map_one])]
  exact this.2
omit [Fact p.Prime] in
theorem small (grp : even_theta_relations_condition_5) (split_frame_polynomial_bound : differential_integrality_property) (exists_fiber_sum_ge_div : exists_pair_with_linear_pullback) (rat : theta_valuation_condition) (wr : intermediate_field_property_1) (weighted_projectors_mul_inverse : has_prescribed_valuation_exponents.field_extension_polynomial_condition) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (exists_integral_tuple_nonvanishing : SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_property)
    (van_200 : SiegelGeometry.weighted_degree_sequence_condition.scalar_extension_hypothesis) (ch : number_field_extension_condition_17 → E.analytic_matrix_condition_17) : exists_rank_bound_by_minpoly_degree := fun valuation_subring_coordinate_criterion D C g complexity_select_option => by
  obtain ⟨c₀, c0, grp⟩ := grp D C g complexity_select_option
  obtain ⟨c1, -, split_frame_polynomial_bound⟩ := split_frame_polynomial_bound D C g complexity_select_option
  obtain ⟨c2, -, exists_fiber_sum_ge_div⟩ := exists_fiber_sum_ge_div D C g complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, rat⟩ := rat D C g complexity_select_option
  obtain ⟨c, c', exists_uniform_fixed_space_bounds⟩ := exists_uniform_fixed_space_bounds wr weighted_projectors_mul_inverse f1 exists_integral_tuple_nonvanishing van_200 (ch valuation_subring_coordinate_criterion) D
  obtain ⟨K₀, hK⟩ := dyadic_degree_bounds (g.s.N * g.s.N) c2 c'
  refine ⟨c₀ + c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + K₀ + 3 + K₀ * (c₀ * c) * 4, by omega, fun p _ e he hc P b γ θ N a 𝔱 δ N₀ j bs cN hθ θy h_arg_3472
    ⟨mem_level_three_of_related, ⟨x, mt⟩, tg⟩ i f is_compatible_lie_extension compatible_lift_of_unit_eval exi_145 => ?_⟩
  obtain ⟨extend_with_witnesses, G2, assemble_complex_blocks, -, bounded_integral_relation_of_rational⟩ := grp p e he (by omega)
  obtain ⟨finite_of_separating_valuations, r1, r2⟩ := rat p e he (by omega) P b γ bs
  replace split_frame_polynomial_bound := (split_frame_polynomial_bound p e he (by omega)).2
  replace exists_fiber_sum_ge_div := exists_fiber_sum_ge_div p e he (by omega) 3 N γ (skew_adjoint_of_hermitian_contraction p θ)
  subst he
  have h3 : 3 < p := by omega
  have exists_extension_matrix_data := translated_norm_of_decomposition assemble_complex_blocks
  have I := (extend_with_witnesses e.eventual_transform_set (.inl (.inr rfl))).2
  obtain ⟨π, pj, exists_uniform_fixed_space_bounds⟩ := exists_uniform_fixed_space_bounds 𝔱 x δ N₀ j mt i f is_compatible_lie_extension compatible_lift_of_unit_eval exi_145
  have a0 := log_natCast_nonneg N₀
  have map_zeta_ratio_inv_action : (p : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_left p hθ.1
  have determinant_product_equations_of_fintype : (N : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_right N (by omega)
  have unit_equation_ratio_height_le : (K₀ : ℝ) + 3 ≤ p := by exact_mod_cast (by omega : K₀ + 3 ≤ p)
  have four_tuple_coordinates := K₀.cast_nonneg (α := ℝ)
  generalize int_109 : N * p + log N₀ = Z
  have polynomial_identity_property_1 : 2 ≤ Z := by linarith
  have AnalyticPolynomials_1 := one_le_pow₀ (n := K₀) (show 1 ≤ Z by linarith)
  obtain ⟨s, sc, hs⟩ := homogeneous_mem_span_of_degree_gt (fun q ⟨u, _⟩ => u.out.pos) (by omega) a0 AnalyticPolynomials_1 exists_uniform_fixed_space_bounds (hK Z _ _ N p ⟨polynomial_identity_property_1, a0, by linarith⟩
    ⟨polynomial_identity_property_1, log_nonneg AnalyticPolynomials_1, by
      rw [log_pow, pow_two]; exact mul_le_mul (by linarith) (log_le_self (by linarith)) (log_nonneg (by linarith)) (by linarith)⟩
    ⟨polynomial_identity_property_1, by linarith, by linarith⟩ ⟨polynomial_identity_property_1, N.cast_nonneg, by linarith⟩) _ le_rfl
  let ε := finProdFinEquiv.trans (equivFinOfCardEq sc).symm
  obtain ⟨Q, degree_filtration_ideal, hQ⟩ : ∃ Q : _ × _ → prime_matrix_type p, Function.Injective Q ∧ ∀ t, WeightFiltrationSplitting D c π (Q t).1.1 ∧ ((Q t).1.1 : ℝ) ≤ Z ^ K₀ :=
    ⟨fun t => ⟨⟨ε t, (hs _ (ε t).2).1.elim fun u _ => u.out⟩, (hs _ (ε t).2).2.1⟩,
      fun t t' u => ε.injective (Subtype.ext (congrArg (·.1.1) u)), fun t => ⟨(hs _ (ε t).2).1, (hs _ (ε t).2).2.2⟩⟩
  choose τ m t1 ta exi_145 lc using fun t => local_component_lifting h3 G2 (fun g u => (split_frame_polynomial_bound g u).1) c0 (Q t) (bounded_integral_relation_of_rational _) mem_level_three_of_related pj (hQ t).1
  obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -, h_loc_20169, -⟩ := id bs
  have h_loc_15021 : CompatibleValuationFamily P (P.exists_congruent_factor (skew_adjoint_of_hermitian_contraction p θ)) := matrix_reduction_of_height_bounds BoundedThetaHom.exists_root_reflection_matrix (BoundedThetaHom.symm ⟨N, θ, cN, hθ, θy.symm, by
    change P.a * _ = _; rw [a1, one_mul, mul_one]⟩) (a1 ▸ K.one_mem_matrix_set) (local_pair_relation.exists_root_reflection_matrix ok.1)
  have exists_alg_equiv_of_fixed_values : ∀ t z, τ t * z = z * τ t → (τ t)⁻¹ * z * τ t = z := fun t z u => by
    rw [mul_assoc, ← u, ← mul_assoc, K.inv_mul_of_mem_fiber h3 (G2 (m t)), one_mul]
  choose i₁ _ i₂ _ ne κ h_arg_9792 h_le_2666 h_le_4011 h_le_4886 eta_lt_quarter using fun k => exists_fiber_sum_ge_div _ univ (fun _ => P) (fun i => τ (k, i)) ⟨three_pos, dvd_rfl, K.curve_point_vanishing_of_fiber_hypotheses h3⟩
    (by simp) (K.skew_adjoint_mem_fiber hθ) fun i _ => have u := (tg _ (m (k, i))).1.2 (ta _)
      ⟨finite_of_separating_valuations, h_loc_15021, G2 (m _), by rw [exists_alg_equiv_of_fixed_values _ _ u.1]; exact level_one_of_subgroup_mem h3 h_loc_20169, by rw [exists_alg_equiv_of_fixed_values _ _ u.2]; exact matrix_level_of_weighted_pullback hθ⟩
  choose sec_103 st using fun k => r2 _ (h_le_2666 k) (compatible_valuation_family_symm h3 (eta_lt_quarter k))
  have w := fun k => (r1 _ _ (st k)).2 (h_le_4011 k)
  have h_mem_1850 : ∀ g ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring, e.I g := fun g h => growth_subalgebra.matrix_entry_mem_1 (e.exists_rescaled_parameter_bounds (by omega)) h
  obtain ⟨F, hF⟩ := e.exists_multiple_of_eigenvalue_mem e.s.N
  obtain ⟨k₁, k₂, local_test_mul_left, prime_bound_of_valuation_reduction⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k => F (sec_103 k)) (by simp)
  have integral_instance := fun k => matrix_level_mul (matrix_level_mul (exi_145 (k, i₁ k)) (level_one_of_subgroup_mem h3 (h_arg_9792 k))) (matrix_level_inv (exi_145 (k, i₂ k)))
  have exists_homogeneous_polynomial_over_algebra : ev (Q (k₂, i₂ k₂)) ((τ (k₂, i₁ k₂) * κ k₂ * (τ (k₂, i₂ k₂))⁻¹)⁻¹ * (τ (k₁, i₁ k₁) * κ k₁ * (τ (k₁, i₂ k₁))⁻¹)) =
      ev _ (τ (k₂, i₂ k₂)) * ev _ ((κ k₂)⁻¹ * κ k₁) := by
    have o := fun i => t1 (k₁, i) _ (degree_filtration_ideal.ne (a₁ := (k₂, i₂ k₂)) fun u => local_test_mul_left (congrArg Prod.fst u).symm)
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (K.mul_inv_of_mem_fiber h3 (G2 (m (k₂, i₂ k₂))))]
    simp only [map_mul, (o _).1, (o _).2, (t1 (k₂, i₁ k₂) _ (degree_filtration_ideal.ne (a₁ := (k₂, i₂ k₂)) fun u => ne k₂ (congrArg Prod.snd u).symm)).2,
      mul_one, one_mul, mul_assoc]
  have L : ∀ t, Le Z ((Q t).1.1 ^ (c₀ * c) : ℕ) (K₀ * (c₀ * c)) := fun t => Le.valuation_eq_uniformizer_pow_2 ⟨polynomial_identity_property_1, Nat.cast_nonneg _, (hQ t).2⟩ _
  have exists_continuous_polynomial_divided_difference := matrix_level_mul (matrix_level_inv (integral_instance k₂)) (integral_instance k₁)
  obtain ⟨η, hη⟩ : ∃ η : _ → transform_compatible D.n (EventuallyRingHom p), ∀ k, τ (k, i₁ k) * κ k * (τ (k, i₂ k))⁻¹ = η k := ⟨_, fun _ => rfl⟩
  simp only [hη] at h_le_2666 h_le_4011 h_le_4886 eta_lt_quarter st exists_homogeneous_polynomial_over_algebra exists_continuous_polynomial_divided_difference
  have rel_index_eq_map_mul_ker := K.inv_mul_of_mem_fiber h3 (G2 (h_le_2666 k₂))
  have ir := K.mul_inv_of_mem_fiber h3 (G2 (h_le_2666 k₂))
  have g1 := (I _ (h_le_2666 k₂)).2.1
  have g2 := (I _ g1).2.2 _ (h_le_2666 k₁)
  have cm : ∀ z, (∀ k, η k * z = z * η k) → (η k₂)⁻¹ * η k₁ * z = z * ((η k₂)⁻¹ * η k₁) := fun z u => by
    rw [mul_assoc, u, ← one_mul (z * (_ * _)), ← rel_index_eq_map_mul_ker, mul_assoc, ← mul_assoc (η k₂), u, mul_assoc z, ← mul_assoc (η k₂), ir, one_mul]
  have maximal_valuation_difference := compatible_valuation_factors h3 exists_extension_matrix_data (eta_lt_quarter k₂) (G2 g2)
  rw [witt_lift_action_mul, ← mul_assoc, ir, one_mul] at maximal_valuation_difference
  obtain ⟨j', s'⟩ := r2 _ g2 (combine_submodule_power_bounds h3 (compatible_valuation_family_symm h3 (eta_lt_quarter k₁)) maximal_valuation_difference)
  have e1 : sec_103 k₂ * j' = sec_103 k₁ := ((r1 _ _ ((r1 _ _ (st k₂)).1 _ _ s').1).1 _ _ (st k₁)).2.1 (by rw [← mul_assoc, ir, one_mul])
  have gi := inv_mem_and_mul_inv e.hH.1 (w k₂).1
  have cont_diff_at_smul_fderiv_apply := Loc.S.mul (h_mem_1850 _ gi.1) (hF _ _ (h_mem_1850 _ (w k₁).1) (h_mem_1850 _ (w k₂).1) (w k₁).2.1 (w k₂).2.1 prime_bound_of_valuation_reduction)
  rw [← e1, mul_sub, ← mul_assoc, gi.2.2, one_mul] at cont_diff_at_smul_fderiv_apply
  have t' := (tg _ g2).1.1 ⟨cm _ h_le_4011, cm _ h_le_4886⟩
  refine ⟨_, j', _, _, ⟨s', cm _ h_le_4011, fun i => ?_⟩, t', exists_continuous_polynomial_divided_difference, ?_, lc _ _ _ (K.mul_mem_matrix_set (K.inv_mem_matrix_set h3 (h_arg_9792 k₂)) (h_arg_9792 k₁)) exists_homogeneous_polynomial_over_algebra t'⟩
  · rw [← pow_sub_one_mul i.pos.ne']
    exact Loc.S.mul (cont_diff_at_smul_fderiv_apply.i.pow _) cont_diff_at_smul_fderiv_apply i
  · rw [mul_one, mul_one]
    exact (((L _).sum_sq_norm_inner_matrix_mul_vec_eq (L _)).sum_sq_norm_inner_matrix_mul_vec_eq ((L _).sum_sq_norm_inner_matrix_mul_vec_eq (L _))).up (by omega)

end finite_scale_index.RankedValueSpace.A

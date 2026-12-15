import P.DistLeOfRareResidueError_M15574

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.A
open Matrix IsHypersurfacePresentation K
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses GermExpressionBound admissible_real_coordinates AnalyticLocalSection)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p d n M : ℕ} {y y' y'' z z' : complex_coordinate_condition D.n ℝ} {α β : transform_compatible D.n ℚ} {a b u v : transform_compatible D.n (EventuallyRingHom p)}
  {τ τ₂ : ℂ ≃+* ℂ} {w w' : ℕ → transform_compatible D.n ℤ}
theorem level_congruence_iff_reduction_eq {A B : transform_compatible n ℤ} : ConjugatePeriodLattice M A B ↔ (Int.castRingHom (ZMod M)).mapMatrix A = (Int.castRingHom (ZMod M)).mapMatrix B :=
  ⟨fun h => Matrix.ext fun i j => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).2 (h i j)).symm,
    fun h i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 (congrFun₂ h i j).symm⟩
theorem hermitian_contraction_identity {A B : transform_compatible n ℤ} (h : ConjugatePeriodLattice M A B) : matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le A)) (skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le B)) := fun i j q => by
  obtain ⟨z, e⟩ := h i j
  rw [show (skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le A) - skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le B)) i j q = (((A - B) i j : ℤ) : ℚ_[q.1.1]) by simp [skew_adjoint_of_hermitian_contraction, pairing_condition_of_abs_det_le], e, Int.cast_mul, norm_mul,
    Int.cast_natCast]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)
theorem two_point_test_function_mul (h : TwoPointTestFunction w a) (h' : TwoPointTestFunction w' b) : TwoPointTestFunction (fun N => w N * w' N) (a * b) := fun M m c => by
  have := conjugate_period_lattice_trans (valuation_relation_mul_left (fun _ => cartier_operator_of_integer_matrix (w M)) (h' M m c)) (conjugate_period_lattice_of_intertwining (fun _ => h'.int) (h M m c))
  rwa [← local_matrix_map_mul, ← show pairing_condition_of_abs_det_le _ = _ * integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le _ from coordinate_map_mul_vec _ _] at this
theorem tendsto_of_entrywise_difference (h : TwoPointTestFunction w a) (k : ∀ N, 0 < N → ConjugatePeriodLattice N (w' N) (w N)) : TwoPointTestFunction w' a := fun M m c => conjugate_period_lattice_trans (hermitian_contraction_identity (k M m)) (h M m c)
theorem matrix_reduction_smul (c : ℚ) (α : transform_compatible n ℚ) : skew_adjoint_of_hermitian_contraction p (c • α) = exists_ring_realization_of_stabilizer p c • skew_adjoint_of_hermitian_contraction p α := Matrix.ext fun i j => map_mul (exists_ring_realization_of_stabilizer p) c (α i j)
theorem scaled_compatibility_congruence (l : ScaledFiltrationCompatibility w w' α β) (m : C.GaloisLevelCompatibility τ y y' w) (h : ∃ A, pairing_condition_of_abs_det_le A = (d : ℚ) • α) : ∃ B, pairing_condition_of_abs_det_le B = (d : ℚ) • β := by
  obtain ⟨d₀, A, B, d0, e, e', l⟩ := l
  obtain ⟨A', h⟩ := h
  obtain ⟨i, -, hi⟩ := C.inv _ _ _ _ m
  have z : ∀ (k : ℕ) (A : transform_compatible D.n ℤ), pairing_condition_of_abs_det_le (k • A) = (k : ℚ) • pairing_condition_of_abs_det_le A := fun k A =>
    (map_nsmul (Int.castRingHom ℚ).mapMatrix k A).trans (Nat.cast_smul_eq_nsmul ℚ k _).symm
  have s : d • A = d₀ • A' := representation_ext (by rw [z, z, h, show pairing_condition_of_abs_det_le A = _ from e, smul_comm])
  have t := level_congruence_iff_reduction_eq.1 (hi d₀ d0)
  have t' := level_congruence_iff_reduction_eq.1 (l d₀ d0)
  rw [map_mul, map_one, mul_eq_one_comm] at t
  rw [map_mul, map_mul] at t'
  have : ConjugatePeriodLattice d₀ (d • B) 0 := level_congruence_iff_reduction_eq.2 (by
    rw [map_zero, map_nsmul, ← mul_one (RingHom.mapMatrix _ B), ← t, ← mul_assoc, ← t', ← smul_mul_assoc, ← mul_smul_comm, ← map_nsmul, s,
      map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod d₀), ZMod.natCast_self, zero_smul, mul_zero, zero_mul])
  choose Z int_109 using this
  refine ⟨of Z, smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne' : (d₀ : ℚ) ≠ 0) ?_⟩
  change (d₀ : ℚ) • _ = (d₀ : ℚ) • _
  rw [smul_comm, ← e', ← z]
  exact (congrArg pairing_condition_of_abs_det_le (Matrix.ext fun i j => (nsmul_eq_mul _ _).trans ((int_109 i j).symm.trans (sub_zero _)))).trans (z d B)
variable (C τ y y' u) in
def fraction_generator_prime_residue_condition : Prop := u ∈ exists_subgroup_matrix_decomposition D p 3 ∧ ∃ w, C.GaloisLevelCompatibility τ y y' w ∧ TwoPointTestFunction w u
theorem fraction_generator_prime_residue_condition.X (h : fraction_generator_prime_residue_condition C y y' u τ) : y ∈ D.X ∧ y' ∈ D.X := let ⟨_, _, m, _⟩ := h; ⟨(C.wf _ _ _ _ m).1, (C.wf _ _ _ _ m).2.1⟩
variable [Fact p.Prime]
theorem fraction_generator_prime_residue_condition.mul (h : fraction_generator_prime_residue_condition C y y' u τ) (h' : fraction_generator_prime_residue_condition C y' y'' v τ₂) : fraction_generator_prime_residue_condition C y y'' (v * u) (τ.trans τ₂) :=
  let ⟨k, _, m, l⟩ := h; let ⟨k', _, m', l'⟩ := h'; ⟨mul_mem_matrix_set k' k, _, C.mul _ _ _ _ _ _ _ m m', two_point_test_function_mul l' l⟩
theorem fraction_generator_prime_residue_condition.split (mem_level_three_of_related : ∀ y y' w, C.GaloisLevelCompatibility τ₂ y y' w → ∃ u ∈ exists_subgroup_matrix_decomposition D p 3, TwoPointTestFunction w u) (h : fraction_generator_prime_residue_condition C y y' u τ) (m : C.GaloisLevelCompatibility (τ.trans τ₂) y y'' w) :
    ∃ v, fraction_generator_prime_residue_condition C y' y'' v τ₂ ∧ TwoPointTestFunction w (v * u) := by
  obtain ⟨-, w₁, m₁, l⟩ := h
  obtain ⟨i, m768693, hi⟩ := C.inv _ _ _ _ m₁
  have := C.mul _ _ _ _ _ _ _ m768693 m
  rw [show τ.symm.trans (τ.trans τ₂) = τ₂ from RingEquiv.ext fun x => by simp] at this
  obtain ⟨v, k, l'⟩ := mem_level_three_of_related _ _ _ this
  exact ⟨v, ⟨k, _, this, l'⟩, tendsto_of_entrywise_difference (two_point_test_function_mul l' l) fun N h => level_congruence_iff_reduction_eq.2 (by
    rw [mul_assoc, map_mul, level_congruence_iff_reduction_eq.1 (hi N h), map_one, mul_one])⟩
variable (e : RationalMatrixAlgebraConditions D C p)
structure PairedRepresentationBounds (τ : ℂ ≃+* ℂ) (τ' : e.w.V →+* e.w.V) : Prop where
  co : ∀ x, (τ' x : ℂ) = τ x
  nu : ∀ a, e.v.ν (τ a) = e.v.ν a
  symplectic_comparison_of_auxiliary_bounds : τ (C.ζ 3) = C.ζ 3
  mem_level_three_of_related : ∀ y y' w, C.GaloisLevelCompatibility τ y y' w → ∃ u ∈ exists_subgroup_matrix_decomposition D p 3, TwoPointTestFunction w u
  sg : ∀ c ∈ e.𝒜 3, ∀ c' ∈ e.𝒜 3, ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : transform_compatible e.s.N ℂ), WeightedPullbackData D D d α → c.power_series_evaluation_condition x y E →
    c'.power_series_evaluation_condition x₁ (trdeg_of_independent_coordinate_polynomials α y) E₁ → fraction_generator_prime_residue_condition C y y' u τ → fraction_generator_prime_residue_condition C (trdeg_of_independent_coordinate_polynomials α y) (trdeg_of_independent_coordinate_polynomials β y') u₁ τ → skew_adjoint_of_hermitian_contraction p β * u = u₁ * skew_adjoint_of_hermitian_contraction p α → c.power_series_evaluation_condition (τ'.comp x) y' E' →
    c'.power_series_evaluation_condition (τ'.comp x₁) (trdeg_of_independent_coordinate_polynomials β y') E₁' → E₁ * intermediate_field_of_polynomial_hypotheses α = k * E → E₁' * intermediate_field_of_polynomial_hypotheses β = k.map τ * E'
  sp : ∀ M, 0 < M → M.Coprime p → ∀ y y' z z' (u v : transform_compatible D.n (EventuallyRingHom p)), fraction_generator_prime_residue_condition C y y' u τ → fraction_generator_prime_residue_condition C z z' v τ → matrix_congruent_at_level (3 * M) u v →
    GermExpressionBound e.w C (3 * M) 0 y z → GermExpressionBound e.w C (3 * M) 0 y' z'
variable {e} {τ' τ₂' : e.w.V →+* e.w.V}
theorem PairedRepresentationBounds.ex (G : PairedRepresentationBounds e τ τ') (h : y ∈ D.X) : ∃ y', ∃ u : transform_compatible D.n (EventuallyRingHom p), fraction_generator_prime_residue_condition C y y' u τ :=
  let ⟨y', w, m, _⟩ := (C.ex 3 τ three_pos dvd_rfl G.symplectic_comparison_of_auxiliary_bounds).1 y h; let ⟨u, k, l⟩ := G.mem_level_three_of_related _ _ _ m; ⟨y', u, k, w, m, l⟩
theorem PairedRepresentationBounds.on (G : PairedRepresentationBounds e τ τ') {c : AnalyticLocalSection e.w C e.s 3} (m : c ∈ e.𝒜 3) {x E} (o : c.power_series_evaluation_condition x y E) (h : fraction_generator_prime_residue_condition C y y' u τ) :
    ∃ E', c.power_series_evaluation_condition (τ'.comp x) y' E' := by
  obtain ⟨-, w, h, -⟩ := h
  obtain ⟨-, X', s, s0, hs⟩ := (C.ex 3 τ three_pos dvd_rfl G.symplectic_comparison_of_auxiliary_bounds).2 _ _ _ h (C.wf _ _ _ _ h).2.2.1
  obtain ⟨z, F, o'⟩ := e.integral_matrix_bound_data.all c m (τ'.comp x)
  obtain ⟨i, f, co, -⟩ := e.integral_matrix_bound_data.fn 3 c m
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o
  obtain ⟨⟨X, n', -⟩, t'⟩ := co _ _ _ o'
  have n1 := τ.map_ne_zero_iff.2 n
  obtain ⟨γ, g, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y' X' z X).1 ⟨C.θ 3 z i / (τ (C.θ 3 y i) * s),
    div_ne_zero n' (mul_ne_zero n1 s0), funext fun j => by
      have := (t' j).symm.trans ((G.co _).trans (congrArg τ (t j)))
      rw [map_div₀, div_eq_iff n'] at this
      rw [hs, this, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp⟩
  exact ⟨_, evaluation_condition_mul_transform g o'⟩
theorem bounded_independent_presentation_comp (co : ∀ x, (τ' x : ℂ) = τ x) (nu : ∀ a, e.v.ν (τ a) = e.v.ν a) {R : Type} [CommRing R] {x x' : R →+* e.w.V}
    (h : IsBoundedIndependentPresentation x x') : IsBoundedIndependentPresentation (τ'.comp x) (τ'.comp x') := fun f => e.toLoc.weight_lt_of_boundary_bound.2 (by
  rw [RingHom.comp_apply, RingHom.comp_apply, co, co, ← map_sub, nu]; exact e.toLoc.weight_lt_of_boundary_bound.1 (h f))
variable (h3 : 3 < p)
include h3
theorem two_point_test_unique (h : TwoPointTestFunction w a) (h' : TwoPointTestFunction w b) : a = b := eq_of_all_level_congruences prod_vars_is_homogeneous h3 fun M l => conjugate_period_lattice_trans (is_symm_congr (h M l.1 l.2.2)) (h' M l.1 l.2.2)
theorem PairedRepresentationBounds.map_tensor_action_1 (G : PairedRepresentationBounds e τ τ') (m : C.GaloisLevelCompatibility τ y y' w) (l : TwoPointTestFunction w u) : fraction_generator_prime_residue_condition C y y' u τ :=
  let ⟨_, k, l'⟩ := G.mem_level_three_of_related _ _ _ m; ⟨two_point_test_unique h3 l' l ▸ k, w, m, l⟩
theorem PairedRepresentationBounds.polynomial_expression_bound_map_of_monomials (G : PairedRepresentationBounds e τ τ') (m : 0 < M) (c : M.Coprime p) (h : fraction_generator_prime_residue_condition C y y' u τ) (X : z ∈ D.X) :
    ∃ z' v, fraction_generator_prime_residue_condition C z z' v τ ∧ matrix_congruent_at_level (3 * M) v u := by
  obtain ⟨-, w, h, l⟩ := h
  have m' : 0 < 3 * M := by omega
  obtain ⟨_, -, t⟩ := C.lin _ _ _ _ _ m' (Dvd.intro M rfl) h
  obtain ⟨z', w', h', s⟩ := (t z X).1
  obtain ⟨v, k, l'⟩ := G.mem_level_three_of_related _ _ _ h'
  have c' := (curve_point_vanishing_of_fiber_hypotheses h3).mul_left c
  exact ⟨z', v, ⟨k, _, h', l'⟩, conjugate_period_lattice_trans (is_symm_congr (l' _ m' c')) (conjugate_period_lattice_trans (hermitian_contraction_identity s) (l _ m' c'))⟩
theorem exists_residue_intertwining (l : ScaledFiltrationCompatibility w w' α β) (h : TwoPointTestFunction w u) (h' : TwoPointTestFunction w' v) : skew_adjoint_of_hermitian_contraction p β * u = v * skew_adjoint_of_hermitian_contraction p α := by
  obtain ⟨d, A, B, d0, e, e', l⟩ := l
  have k : ∀ A : transform_compatible D.n ℤ, TwoPointTestFunction (fun _ => A) (skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le A)) := fun _ _ _ _ => conjugate_period_lattice_refl
  have := two_point_test_unique h3 (two_point_test_function_mul h' (k A)) (tendsto_of_entrywise_difference (two_point_test_function_mul (k B) h) l)
  have n : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  rw [← inv_smul_smul₀ n α, ← inv_smul_smul₀ n β, ← e, ← e', matrix_reduction_smul, matrix_reduction_smul, smul_mul_assoc, mul_smul_comm]
  exact congrArg (_ • ·) this.symm
variable (fn : galois_level_hom_compatibility)
include fn
theorem residue_intertwining_of_congruence (hk : WeightedPullbackData D D d α) (h : fraction_generator_prime_residue_condition C y y' u τ) (h' : fraction_generator_prime_residue_condition C (trdeg_of_independent_coordinate_polynomials α y) z' v τ) :
    ∃ β, WeightedPullbackData D D d β ∧ z' = trdeg_of_independent_coordinate_polynomials β y' ∧ skew_adjoint_of_hermitian_contraction p β * u = v * skew_adjoint_of_hermitian_contraction p α := by
  obtain ⟨k, w, m, l⟩ := h
  obtain ⟨-, w', m', l'⟩ := h'
  obtain ⟨d0, -, h1, h2, h4, h5⟩ := weighted_pullback_self_iff.1 hk
  obtain ⟨β, g, s, t⟩ := fn D D C C τ α y y' z' w w' h1 m m'
  obtain ⟨β', g', s', -⟩ := fn D D C C τ α⁻¹ _ z' y' w' w h2 m' (by
    rwa [show _ *ᵥ _ = y from (action_iff_mul_action α⁻¹ α y).symm.trans (by rw [inv_mul_of_weighted_pullback hk, trace_one_ne_zero_of_finite_extension])])
  have q := exists_residue_intertwining h3 s l l'
  have i : β' * β = 1 := modulus_inj (mul_right_cancel_of_mem_fiber h3 k.1 (by
    rw [local_matrix_map_mul, mul_assoc, q, ← mul_assoc, exists_residue_intertwining h3 s' l' l, mul_assoc, pullback_factor_inv_mul hk, endpoint_order_one, mul_one, one_mul]))
  obtain rfl := inv_eq_left_inv i
  exact ⟨β, weighted_pullback_self_iff.2 ⟨d0, mul_eq_one_comm.1 i, g, g', scaled_compatibility_congruence s m h4, scaled_compatibility_congruence s' m' h5⟩, t, q⟩
theorem bounded_theta_hom_mul (t : BoundedThetaHom y a z b) (h : fraction_generator_prime_residue_condition C y y' u τ) (h' : fraction_generator_prime_residue_condition C z z' v τ) : BoundedThetaHom y' (u * a) z' (v * b) := by
  obtain ⟨d, α, c, hk, rfl, rfl⟩ := t
  obtain ⟨β, g, s, q⟩ := residue_intertwining_of_congruence h3 fn hk h h'
  exact ⟨d, β, c, g, s, by rw [← mul_assoc, ← q, mul_assoc]⟩
theorem paired_bounds_of_two_point_tests (f : e.w.theta_ratio_frobenius_congruence τ ∨ e.w.preserves_tagged_data τ) (co : ∀ x, (τ' x : ℂ) = τ x) (nu : ∀ a, e.v.ν (τ a) = e.v.ν a)
    (mem_level_three_of_related : ∀ y y' w, C.GaloisLevelCompatibility τ y y' w → ∃ u ∈ exists_subgroup_matrix_decomposition D p 3, TwoPointTestFunction w u) : PairedRepresentationBounds e τ τ' := by
  refine ⟨co, nu, (e.weighted_monomial_mem.fix τ f).1, mem_level_three_of_related, ?_, ?_⟩
  · rintro c m c' m' d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk o o₁ ⟨j, w, h, l⟩ ⟨-, w₁, h₁, l₁⟩ q
    obtain ⟨β', -, s, -⟩ := fn D D C C τ α y y' _ w w₁ hk.2.1 h h₁
    obtain rfl := modulus_inj (mul_right_cancel_of_mem_fiber h3 j.1 ((exists_residue_intertwining h3 s l l₁).trans q.symm))
    exact e.integral_matrix_bound_data.sg τ τ' f co c m c' m' d α _ x x₁ y y' w w₁ E E₁ E' E₁' k hk o o₁ h h₁ s
  rintro M m c y y' z z' u v ⟨-, w, h, l⟩ ⟨-, w', h', l'⟩ q s
  obtain ⟨a, map_tensor_action_1, x, E, o⟩ := e.integral_matrix_bound_data.cover M y c (admissible_of_germ_bound_zero s)
  obtain ⟨x', E', o', n⟩ := exists_independent_evaluation o s
  obtain ⟨b, -, ι, -, -, t⟩ := e.integral_matrix_bound_data.sig τ τ' _ y y' w f co h a map_tensor_action_1
  have m' : 0 < 3 * M := by omega
  have c' := (curve_point_vanishing_of_fiber_hypotheses h3).mul_left c
  obtain ⟨_, r⟩ := t x y E y' w o h (level_congruence_iff_reduction_eq.2 rfl)
  obtain ⟨_, r'⟩ := t x' z E' z' w' o' h' (germ_bound_of_coordinate_lifts m' c' (conjugate_period_lattice_trans (l' _ m' c') (is_symm_congr (conjugate_period_lattice_trans (l _ m' c') q))))
  exact theta_level_comparison r r' fun f => bounded_independent_presentation_comp co nu n _
theorem PairedRepresentationBounds.comp (G : PairedRepresentationBounds e τ τ') (G' : PairedRepresentationBounds e τ₂ τ₂') : PairedRepresentationBounds e (τ.trans τ₂) (τ₂'.comp τ') := by
  have sp : ∀ {y y' y'' : complex_coordinate_condition D.n ℝ} {u v : transform_compatible D.n (EventuallyRingHom p)}, fraction_generator_prime_residue_condition C y y' u τ → fraction_generator_prime_residue_condition C y y'' v (τ.trans τ₂) →
      ∃ v', fraction_generator_prime_residue_condition C y' y'' v' τ₂ ∧ v = v' * u := fun h ⟨_, _, m, l⟩ =>
    let ⟨v', s, t⟩ := h.split G'.mem_level_three_of_related m; ⟨v', s, two_point_test_unique h3 l t⟩
  refine ⟨fun x => (G'.co _).trans (congrArg τ₂ (G.co x)), fun a => (G'.nu _).trans (G.nu a), (congrArg τ₂ G.symplectic_comparison_of_auxiliary_bounds).trans G'.symplectic_comparison_of_auxiliary_bounds,
    fun y y' w m => ?_, fun c m c' m' d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk o o₁ h h₁ q o' h_arg_6607 f => ?_,
    fun M m c y y' z z' u v h h' q s => ?_⟩
  · obtain ⟨_, u, h⟩ := G.ex (C.wf _ _ _ _ m).1
    obtain ⟨v, s, t⟩ := h.split G'.mem_level_three_of_related m
    exact ⟨_, mul_mem_matrix_set s.1 h.1, t⟩
  · obtain ⟨z, a, r⟩ := G.ex h.X.1
    obtain ⟨z₁, a₁, r₁⟩ := G.ex h₁.X.1
    obtain ⟨δ, hk', rfl, q'⟩ := residue_intertwining_of_congruence h3 fn hk r r₁
    obtain ⟨F, s⟩ := G.on m o r
    obtain ⟨F₁, s₁⟩ := G.on m' o₁ r₁
    obtain ⟨b, t, rfl⟩ := sp r h
    obtain ⟨b₁, t₁, rfl⟩ := sp r₁ h₁
    exact G'.sg c m c' m' d δ β _ _ z y' b b₁ F F₁ E' E₁' _ hk' s s₁ t t₁ (mul_right_cancel_of_mem_fiber h3 r.1.1 (by
      rw [mul_assoc, q, mul_assoc, mul_assoc, q'])) o' h_arg_6607 (G.sg c m c' m' d α δ x x₁ y z a a₁ E E₁ F F₁ k hk o o₁ r r₁ q' s s₁ f)
  obtain ⟨z₁, b, r'⟩ := G.ex h'.X.1
  obtain ⟨y₁, a, r, j⟩ := G.polynomial_expression_bound_map_of_monomials h3 m c r' h.X.1
  obtain ⟨u, t, rfl⟩ := sp r h
  obtain ⟨v, t', rfl⟩ := sp r' h'
  refine G'.sp M m c _ _ _ _ u v t t' ?_ (G.sp M m c _ _ _ _ a b r r' j s)
  simpa only [mul_assoc, mul_inv_of_mem_fiber h3 r'.1.1, mul_one] using
    conjugate_period_lattice_of_intertwining (unit_condition_iff_cartier.1 r'.1.2.2) (conjugate_period_lattice_trans (is_symm_congr (valuation_relation_mul_left (fun _ => cartier_operator_and_inv t.1) j)) q)
theorem local_pair_derivative_formula (mem_level_three_of_related : ∀ y y' w, C.GaloisLevelCompatibility e.v.σ y y' w → ∃ u ∈ exists_subgroup_matrix_decomposition D p 3, TwoPointTestFunction w u) :
    (∃ τ', PairedRepresentationBounds e e.v.σ τ') ∧ ∀ f : ℕ, ∃ τ', PairedRepresentationBounds e (e.v.σ ^ f) τ' := by
  have nu := fun a => (e.v.fr a).1
  have G : PairedRepresentationBounds e e.v.σ ((e.v.σ.toRingHom.comp e.w.V.subtype).codRestrict e.w.V fun a =>
      (e.valuation_le_pow_of_mem_pow _).2 ((nu _).trans_le ((e.valuation_le_pow_of_mem_pow _).1 a.2))) :=
    paired_bounds_of_two_point_tests h3 fn (.inl fun x m => e.toLoc.weight_lt_of_boundary_bound.2 ((e.v.fr x).2 ((e.valuation_le_pow_of_mem_pow x).1 m))) (fun _ => rfl) nu mem_level_three_of_related
  refine ⟨⟨_, G⟩, fun f => ?_⟩
  induction f with
  | zero =>
    rw [pow_zero]
    refine ⟨.id _, paired_bounds_of_two_point_tests (τ := .refl ℂ) h3 fn (.inr fun x _ => by simp) (fun _ => rfl) (fun _ => rfl) fun y y' w m => ?_⟩
    obtain ⟨γ, g, -, t⟩ := (C.one y (C.wf _ _ _ _ m).1 y' w).1 m
    exact ⟨_, mem_third_level_of_subspace_divisor h3 (adjoint_mem_divisor_data g), fun M m _ => hermitian_contraction_identity (t M m)⟩
  | succ f ih =>
    rw [pow_succ']
    exact ih.elim fun _ G' => ⟨_, G'.comp h3 fn G⟩

end finite_scale_index.RankedValueSpace.A

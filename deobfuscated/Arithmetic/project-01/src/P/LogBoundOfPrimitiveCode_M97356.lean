import P.ShafarevichOfFieldBounds_M99734
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 ProjectiveVarieties_1.E ProjectiveVarieties_1.B ProjectiveVarieties_1.C ProjectiveVarieties_1.K.GeneralPosition_1

namespace ProjectiveVarieties_1.L

theorem log_bound_of_primitive_code_1 : SharpConductorHypotheses → polynomial_family_degree_of_variable_powers → primality_iff_polynomial_family_condition → primitive_recursive_relation_height_bound → dedekind_norm_hypothesis_1 → arithmetic_divisor_condition → has_primitive_code weighted_norm_bound → arithmetic_ideal_condition := by
  rintro o ⟨cm, pm, hm⟩ ir ⟨E, pE, ch, normalized_coordinate_ratio, hh⟩ ⟨valuation_det_le_of_span, pb, hb⟩ ⟨r1, ce, valuation_bound_polynomial_eval, r2⟩ definable_of_prime_presentations
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.primitive_recursive _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := definable_of_prime_presentations (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, valuation_bound_polynomial_eval.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => valuation_det_le_of_span (s₂ σ) + ch (s₂ σ), ad (pb.comp p2) (normalized_coordinate_ratio.comp p2), ?_⟩
  intro σ N n d s M K _ _ G hσ M0 local_congruence_of_intertwining gt go
  have nN := ((o.exists_bihomogeneous_coordinates N n K _).2 ((o.exists_bihomogeneous_coordinates N n K _).1 d 0 0 local_congruence_of_intertwining).1).2.2 inferInstance
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨e, le, y, rc, self_adjoint_lie_projection_option⟩ := r2 (σ + σ + 1) N _ d (s + 1) M K G (by omega) M0 gt.1.1 go
  have valuation_exponent_laws := (r1 N _ e K ℂ _ φ G).1 _ rc
  rw [exists_uniform_residue_bound, Set.image_insert_eq, map_zero, ← Set.range_comp] at valuation_exponent_laws
  have fa := ((o.gen N K _ G).2.2.2 ℂ φ).2.2.2 n d 0 0 gt.1
  have exists_projective_image_data := ((o.sat N K _).2.2.2.2.2.2 ℂ φ).2.2.2.2 n d 0 0 local_congruence_of_intertwining
  rw [is_locally_admissible.map_lattice_span o] at exists_projective_image_data
  have pr : (exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G))).IsPrime := by
    obtain ⟨P, a, b, -⟩ := local_congruence_of_intertwining.integral ℂ φ
    rwa [← is_locally_admissible.map_lattice_span o, ← show P = exists_nsmul_mem_lattice_span _ from Ideal.ext b]
  have ga : polynomial_family_degree_condition n d (cm σ) e (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) := by
    obtain ⟨pair_eq_code_of_equality, R, _, _, x, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := gt
    obtain ⟨⟨R', _, _, j, euler_derivation_extension⟩, up⟩ := (o.finite_field_condition_10 N d K R _ G x pair_eq_code_of_equality.1 g1).2.2.2 ℂ φ
    obtain ⟨a, -, b⟩ := up R' j lift_compatibility_of_intertwining euler_derivation_extension
    obtain ⟨z, hz⟩ := is_locally_admissible.transcendence_under_algebraic_extension (euler_derivation_extension.2.2.trans g2)
    have := charZero_of_injective_algebraMap (algebraMap ℂ R').injective
    obtain ⟨D, hD⟩ := (o.smooth_hypersurface_condition_1 ℂ R').2.1 n z hz.1
    refine (hm σ).2 N n d ℂ R' _ _ _ z D fa a ⟨(o.finite_field_condition_10 N d ℂ R' _ _ _ fa.1 a).2.1, hz, hD⟩ (by omega) exists_projective_image_data (b.2 level_subgroup_of_matrix_and_polynomial) e fun l => ?_
    obtain ⟨q, -, u⟩ := valuation_exponent_laws.2 l
    exact Ideal.mem_span_range_iff_exists_fun.2 ⟨q, u.symm⟩
  have a0 := e0 σ
  have a1 := e1 σ
  have a2 := e2 σ
  obtain ⟨k, transcendence_basis_specialization_step, h⟩ := hf (s₁ σ) ⟨s, N, n, d, cm σ, 0, e, ce (σ + σ + 1), eval_eq_zero_of_aeval_eq_zero_of_indep φ G, φ ∘ y, 1⟩ ⟨show s + N + n + d + cm σ + 0 + e + ce (σ + σ + 1) ≤ s₁ σ by omega,
    fun j => (fa.1 j).totalDegree_le.trans (show d ≤ s₁ σ by omega)⟩
  obtain ⟨p, lp, τ, c1, c2⟩ := h ⟨(hm σ).1, nN⟩ fa.1 (fun e _ => (o.is_smooth_iff N d ℂ _ _ fa.1 _).1 fa.2.1 e)
    ((ir N d ℂ _ _ fa.1 _ fa.2.1).1 pr k) ga valuation_exponent_laws
  obtain ⟨τ, rfl, curve_point_vanishing_of_fiber_hypotheses⟩ := ((o.transfer _ K ℂ φ _ k p y).2 τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have r1 : 1 ≤ 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  exact is_locally_admissible.up (Nat.pow_le_pow_right r1 (Nat.le_add_right _ _)) (le_of_eq (by rw [pow_add, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ _ (by omega) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast r1)) l1)
      gt c2 (hh (s₂ σ) k p M _ K y τ (by omega) lp M0 curve_point_vanishing_of_fiber_hypotheses self_adjoint_lie_projection_option))

end ProjectiveVarieties_1.L

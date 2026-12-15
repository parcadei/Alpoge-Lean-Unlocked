import P.MatrixBoundsOfEntrywiseApprox_M08021
import P.ExistsIntegralAdjointSeparator_M72570

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.H.PolynomialDifferentiation_1
open MvPolynomial W V K
open PolynomialDifferentials_4 (AnalyticActionHypotheses)
open SiegelGeometry.F (Alg_100)
variable {D : IsHypersurfacePresentation} {M w r Δ : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {y : complex_coordinate_condition D.n ℝ} {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ}
  {cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ} {A : Fin (differential_anticommutes_with_action D + 1) → Fin r → ℂ} {lam d₁ d₂ : ℂ} {i : Fin r}
theorem zero_locus_of_nonzero_pairing (a : ∀ j i, A j i ∈ Alg_100) (h₁ : d₁ ∈ Alg_100) (h₂ : d₂ ∈ Alg_100)
    (h : complex_ideal_zero_locus D.X (fun x (o : Option _) => o.elim (lam * exists_auxiliary_polynomial_degree_bound D β (coordinate_row_pairing z A) x ^ w) (z x)) y) (h0 : coordinate_row_pairing z A y 0 ≠ 0) :
    complex_ideal_zero_locus {x ∈ D.X | coordinate_row_pairing z A x 0 ≠ 0} (smul_aeval_mem_of_integral w z β A lam d₁ d₂ i) y := by
  let l : Fin (differential_anticommutes_with_action D + 1) → MvPolynomial (Option (Fin r)) Alg_100 := fun j => ∑ k, C ⟨A j k, a j k⟩ * X (some k)
  have e : ∀ (G : ℂ) x j, aeval (fun o : Option _ => o.elim G (z x)) (l j) = coordinate_row_pairing z A x j := fun G x j => by
    simp only [l, map_sum, map_mul, aeval_C, aeval_X]; rfl
  refine h.hol_100 (l 0) (fun o => o.elim (C ⟨d₂, h₂⟩ * X none) (·.elim (C ⟨d₁, h₁⟩ * X (some i)) (l ·.succ)))
    (·.elim (w * (differential_anticommutes_with_action D + 1) + 1) fun _ => 1) (by rwa [e]) ⟨h.1, h0⟩ fun x m => ⟨m.1, by rw [e]; exact m.2, ?_⟩
  rintro (_ | _ | j) <;> simp only [Option.elim_none, Option.elim_some, e, map_mul, aeval_C, aeval_X, pow_one] <;> rfl

theorem rational_matrix_bound_of_similitude {τ : Type} [Fintype τ] {x : τ → ℂ} {a : ℂ} {B : ℝ} {Q : ℕ} (h : bounded_transcendence_basis_and_generators B Q a x) :
    ∃ R : Polynomial (MvPolynomial τ Alg_100), R ≠ 0 ∧ R.eval₂ (eval₂Hom Alg_100.subtype x) a = 0 := by
  obtain ⟨P, a, b, -⟩ := h
  let ι : AnalyticActionHypotheses →+* Alg_100 := AnalyticActionHypotheses.subtype.codRestrict Alg_100 action_scalar_algebraic
  refine ⟨_, (a.map (map ι)).ne_zero, ?_⟩
  rw [Polynomial.eval₂_map, ← b]
  exact congrArg (P.eval₂ · _) (ringHom_ext (fun r => by simp [ι]) fun k => by simp)

theorem analytic_comp_along_curve (bs : absolute_value_hypothesis) (exi_145 : field_range_continuous_differential_condition) (pr : polynomial_differentiation_condition_1.minor_vanishing_differential_condition) (ana_103 : analytic_at_of_summable_monomial_majorant) (c : ConvexCoordinateChart D β cd) (E : TaggedMatrixPreservation D M w z Δ) (group_action_of_lie_data : coordinate_expansion_condition z A)
    {𝒰 : Set (Fin (differential_anticommutes_with_action D + 1) → ℂ)} (local_orbit_comparison : IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • coordinate_row_pairing z A p.1) 𝒰)
    (wei_121 : ∀ y ∈ D.X, ∀ l : ℂ, l • coordinate_row_pairing z A y ∈ 𝒰 → exists_auxiliary_polynomial_degree_bound D β (coordinate_row_pairing z A) y ≠ 0) {q : Fin (differential_anticommutes_with_action D) → MvPolynomial (Fin (differential_anticommutes_with_action D)) AnalyticActionHypotheses} {C : ℝ}
    (exists_ring_maps_with_nilpotent_images : ∀ x, (∀ j, specialize_integer_variables x (q j) ≠ 0) → ∃ f, ∃ ψ : (Fin (differential_anticommutes_with_action D) → ℂ) → Fin (differential_anticommutes_with_action D) → ℂ, WeightedUnitaryPair q x f ∧ ψ 0 = x ∧
      DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧ (∀ v ∈ Metric.ball 0 1, Fin.cons 1 (ψ v) ∈ 𝒰) ∧
        ‖∏ j, f j‖ ≤ C * ‖(fderiv ℂ ψ 0).det‖)
    (h : complex_ideal_zero_locus {x ∈ D.X | coordinate_row_pairing z A x 0 ≠ 0} (smul_aeval_mem_of_integral w z β A lam d₁ d₂ i) y) (symmetric_shear_conjugation : smul_aeval_mem_of_integral w z β A lam d₁ d₂ i y none ≠ 0) {B : ℝ} {Q : ℕ}
    (al : ∀ o, bounded_transcendence_basis_and_generators B Q (smul_aeval_mem_of_integral w z β A lam d₁ d₂ i y o) (prepend_two_weights (coordinate_row_pairing z A y))) :
    ∃ m m' : ℕ, ∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ CompatibleTorsionAction (smul_aeval_mem_of_integral w z β A lam d₁ d₂ i y), v none ≠ 0 →
      (∀ k, specialize_integer_variables (v ∘ some ∘ some) (q k) ≠ 0) → ∃ f, WeightedUnitaryPair q (v ∘ some ∘ some) f ∧
        ‖v (some none) / v none * (∏ k, f k) ^ w‖ ^ N * ‖∏ k, f k‖ ^ m ≤ K * ‖v none‖ ^ m' := by
  refine ⟨w * (differential_anticommutes_with_action D + 1) + 1, differential_anticommutes_with_action D + 1, fun N => ⟨N * (differential_anticommutes_with_action D + 1), Nat.le_mul_of_pos_right N (Nat.succ_pos _), ?_⟩⟩
  obtain ⟨K, K0, k⟩ := ana_103 D M w β (coordinate_row_pairing z A) (z · i) 𝒰 N E.pos.2.1 E.pos.2.2.1 c.bs (row_pairing_tripotent_decomposition E A) (E.exists_valuation_comparison_family i) local_orbit_comparison wei_121
  refine ⟨(‖d₁‖ / ‖d₂ * lam‖) ^ (N * (differential_anticommutes_with_action D + 1)) * |C| ^ (w * (N + 1) * (differential_anticommutes_with_action D + 1) + 1) * K / ‖d₂ * lam‖ ^ (differential_anticommutes_with_action D + 1),
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) _)
      (pow_nonneg (abs_nonneg _) _)) K0) (pow_nonneg (norm_nonneg _) _), fun v m v0 q0 => ?_⟩
  have id := c.algebraic_independent_of_adjoin_eq_top (fun j => (row_pairing_tripotent_decomposition E A j).1.1) h.1.1 ((pow_ne_zero_iff E.pos.2.2.2.1.ne').1
    (right_ne_zero_of_mul (right_ne_zero_of_mul (div_ne_zero_iff.1 symmetric_shear_conjugation).1)))
  obtain ⟨x, a, s0, rfl⟩ := polynomial_vanishing_of_nonzero_pairing (lam := lam) (d₁ := d₁) (d₂ := d₂) (i := i) bs exi_145 pr c E group_action_of_lie_data (fun P k => exists_computable_phase_bound.1 (h.algebraic_dependence_over_tower (some ∘ some)
    (fun F k => dehomogenized_polynomial_vanishing id F fun x a b => k x ⟨a, b⟩) (fun o => rational_matrix_bound_of_similitude (al o)) P fun x a => k x a.1 a.2) v m) v0
  obtain ⟨f, ψ, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le, polynomial_comparison⟩ := exists_ring_maps_with_nilpotent_images _ q0
  have b := k x a ψ s0 r2 add_le_mul_add_div mul_pow_add_sq_le
  replace v0 : d₂ * lam * exists_auxiliary_polynomial_degree_bound D β (coordinate_row_pairing z A) x ^ w ≠ 0 := (mul_assoc d₂ lam _).trans_ne (div_ne_zero_iff.1 v0).1
  rw [norm_mul, norm_pow] at b
  refine ⟨f, r1, ?_⟩
  have := exists_exponential_counting_parameters (norm_nonneg _) (norm_pos_iff.2 s0) (norm_pos_iff.2 ((pow_ne_zero_iff E.pos.2.2.2.1.ne').1 (right_ne_zero_of_mul v0)))
    (norm_nonneg _) (norm_nonneg d₁) (norm_pos_iff.2 (left_ne_zero_of_mul v0)) (abs_nonneg C)
    (polynomial_comparison.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))) b
  simpa only [smul_aeval_mem_of_integral, exists_integral_adjoint_separator, Option.elim_none, Option.elim_some, norm_mul, norm_div, norm_pow, mul_assoc] using this

end finite_scale_index.polynomial_differential_condition_15.H.PolynomialDifferentiation_1

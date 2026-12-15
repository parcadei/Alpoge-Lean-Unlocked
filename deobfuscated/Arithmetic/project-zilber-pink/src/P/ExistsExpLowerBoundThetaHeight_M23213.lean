import P.ActionMatrixMulVec_M56142

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.PolynomialDifferentials_2
open Matrix Complex Filter Topology Metric finite_scale_index.L
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition)
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition sum_100)
open finite_scale_index.H
variable {D : IsHypersurfacePresentation}

theorem exists_exp_lower_bound_theta_height (sys : valuative_matrix_condition_2) (analytic_local_factorization : theta_exponential_bounds) {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (hb : D.Base 3 θ 𝒯) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ D.X, Real.exp (-(C * (1 + ‖y‖))) ≤ theta_family_height D θ 𝒯 y := by
  obtain ⟨𝒞, fin, local_orbit_comparison, -⟩ := hb.low
  have k : ∀ᶠ C : ℝ in atTop, ∀ c ∈ 𝒞, ∀ y ∈ D.X, ∀ γ ∈ D.norm_kronecker_eq_mul 3, arithmeticAction_1 γ y ∈ c.set →
      Real.exp (-(C * (1 + ‖y‖))) ≤ theta_family_height D θ 𝒯 y := (eventually_all_finite fin).2 fun c _ => by
    obtain ⟨C₁, h1⟩ := sys D c
    obtain ⟨C₂, p2, h2⟩ := analytic_local_factorization D κ θ 𝒯 hb c
    filter_upwards [eventually_ge_atTop (C₂ * (1 + C₁))] with C hC y hy γ hγ m
    rw [← theta_height_invariant hb hy hγ]
    refine (Real.exp_le_exp.2 (neg_le_neg ?_)).trans (h2 _ m).1
    have a := mul_le_mul_of_nonneg_left (h1 y hy γ (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level hγ) m) p2.le
    have b := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ 1 + ‖y‖)
    linarith [mul_nonneg p2.le (norm_nonneg y)]
  obtain ⟨C, C0, hC⟩ := ((eventually_gt_atTop 0).and k).exists
  exact ⟨C, C0, fun y hy => let ⟨γ, hγ, c, hc, m⟩ := local_orbit_comparison y hy; hC c hc y hy γ hγ m⟩

theorem finite_matrix_field_bound : valuation_degree_condition := fun _ finite_matrix_condition_of_reduction sys analytic_local_factorization D κ _ θ 𝒯 hb m => by
  obtain ⟨𝒞, fin, transfer_invariant_valuation_predicate, local_orbit_comparison⟩ := finite_matrix_condition_of_reduction D
  obtain ⟨C, C0, low⟩ := exists_exp_lower_bound_theta_height sys analytic_local_factorization hb
  have k : ∀ᶠ k : ℕ in atTop, ∀ c ∈ 𝒞, ∃ α, BoundedPolynomialData D k.factorial α ∧ ∀ y ∈ D.X, y ∈ c.set →
      1 / ((k : ℝ) + 1) * theta_family_height D θ 𝒯 y ≤ theta_family_height D θ 𝒯 (aeval_preserves_congruence D α y) ^ m := (eventually_all_finite fin).2 fun c hc => by
    obtain ⟨C₂, p2, h2⟩ := analytic_local_factorization D κ θ 𝒯 hb c
    obtain ⟨α, B, iso, hB⟩ := exists_transform_norm_le (transfer_invariant_valuation_predicate c hc) (ε := ((m + 1) * C * C₂)⁻¹) (by positivity)
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop (α i j).den,
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (ge_mem_nhds (by positivity : 0 < Real.exp (-(m * (C * (1 + B)))) / C₂))] with k shifted_commutator_sandwich_eq_zero mul_106
    refine ⟨α, ⟨iso, fun i j => Nat.dvd_factorial (α i j).den_pos (shifted_commutator_sandwich_eq_zero i j)⟩, fun y hy hs => ?_⟩
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le (low _ (iso.2.2.2 y hy)) m)
    refine (mul_le_mul_of_nonneg_left (h2 y hs).2 (by positivity)).trans ((mul_le_mul_of_nonneg_right mul_106 (by positivity)).trans ?_)
    rw [← mul_assoc, div_mul_cancel₀ _ p2.ne', ← Real.exp_add, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have a := mul_le_mul_of_nonneg_left (hB y hs) (by positivity : 0 ≤ m * C)
    have b : (m + 1) * C * (((m + 1) * C * C₂)⁻¹ * ‖y‖) = ‖y‖ / C₂ := by field_simp
    have d : 0 ≤ C * (((m + 1) * C * C₂)⁻¹ * ‖y‖) := by positivity
    change _ ≤ m * -(C * (1 + ‖aeval_preserves_congruence D α y‖))
    generalize ((m + 1) * C * C₂)⁻¹ * ‖y‖ = w at a b d
    linarith
  obtain ⟨k, hk⟩ := k.exists
  refine ⟨k.factorial, 1 / ((k : ℝ) + 1), k.factorial_pos, by positivity, fun y hy => ?_⟩
  obtain ⟨γ, hγ, c, hc, hs⟩ := local_orbit_comparison y hy
  obtain ⟨α, a, b⟩ := hk c hc
  refine ⟨α * inv_height_bound_iff_mul_mem γ, bounded_polynomial_mul_transform a (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level hγ), ?_⟩
  rw [eval_mul_arithmetic_action, ← theta_height_invariant hb hy hγ]
  exact b _ (holds_after_finite_extension.NaturalScalarFamilyCondition.matrix_action_mem_of_maps_le (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level hγ) hy) hs

end finite_scale_index.Z.PolynomialDifferentials_2

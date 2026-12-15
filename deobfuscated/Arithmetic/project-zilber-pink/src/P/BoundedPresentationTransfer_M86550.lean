import P.AddTwoPowLePow_M78336
import P.ExistsIntegralCommutatorExpansion_M20025
import P.FieldRangeLeOfRatiosGenerate_M36557
set_option autoImplicit false
noncomputable section

namespace finite_scale_index.idempotent_component_hom.Q
open Matrix Complex finite_scale_index.Z.Ari_100
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition)
open W (aeval_eq_zero_iff_of_prime_relation bounded_presentation_embedding valuative_differential_condition BoundedArithmeticTheta BoundedAlgebraicInteger bounded_complex_family Le LieFactorIsomorphism TaggedMatrixPreservation integral_matrix_candidates AnalyticLocalSection differential_anticommutes_with_action)
open polynomial_differentiation_condition_1 (has_valuation_pullback_bounds)
open W.PolynomialDifferentials_4 (polynomial_differentiation_property)
open indexed_polynomial_row (ThetaOrbitSeparation local_test_polynomial_differential_condition)
variable {D₀ D : IsHypersurfacePresentation} {κ κ' : Type} [Fintype κ] [Fintype κ'] {B B' : ℝ}

variable (S : DerivationEmbeddingInvariance) (R : ∀ D : IsHypersurfacePresentation, ℕ → (complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D + 1) → ℂ) → MvPolynomial (Fin (differential_anticommutes_with_action D + 1)) ℂ → Prop)
theorem bounded_presentation_transfer (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (dou_100 : arithmetic_field_condition_2) (cr : has_valuation_pullback_bounds D₀) (al : NaturalScalarFamilyCondition (S.C D₀)) (h : ∀ n, ∃ (c : ℕ) (r : IsHypersurfacePresentation → ℕ → ℕ)
    (z : ∀ D M, complex_coordinate_condition D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X, valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι X X → 3 ≤ X →
    (∃ w, TaggedMatrixPreservation D 3 w (z D 3) ((X + 2) ^ c) ∧ integral_matrix_candidates D 3 w ((S.C D).θ 3) (z D 3) ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X →
      ∃ s 𝔇, AnalyticLocalSection D (z D 3) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ R D w s 𝔇) ∧
    ∀ D' ι' M', valuative_differential_condition D' → bounded_presentation_embedding D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
      ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ BoundedAlgebraicInteger ((X + Real.log N + 2) ^ c) d ∧ ∀ α, bounded_presentation_embedding D' D α N X → (∀ i k, (α i k).den ∣ N) →
        ∃ j, D'.DifferentiablePointGerm j ∧ LieFactorIsomorphism D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D 3 (aeval_eq_zero_iff_of_prime_relation α y)) (z D' M')) (n : ℕ) :
    ∃ c : ℕ, ∀ D ι (X : ℕ), valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι X X →
      ∃ (r w : ℕ) (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ), TaggedMatrixPreservation D 3 w z ((X + 2) ^ c) ∧ integral_matrix_candidates D 3 w ((S.C D).θ 3) z ∧
        (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, AnalyticLocalSection D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ R D w s 𝔇) ∧
        ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, bounded_presentation_embedding D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
          Int_100 ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c) := by
  obtain ⟨c, r, z, h⟩ := h (n + D₀.n)
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ := cr
  obtain ⟨c₀, -⟩ := matrix_reduction_of_auxiliary_bounds D₀
  have exi_122 := identity_presentation_embedding (D := D₀)
  obtain ⟨w₀, e0, z0, -⟩ := (h D₀ 1 _ s0 (by omega) exi_122 (by omega)).1
  obtain ⟨ρ, d₀, k, B₀, family_projection_1, d0, com_109, t0, -⟩ := dou_100 D₀ _ _ _ _ _ al e0 z0
  obtain ⟨b, hb⟩ := exists_nat_ge B₀
  generalize (scaled_mul_mem_filtration D₀.L ℤ).det.natAbs = a at exi_122 e0
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ (X : ℕ) (L : ℝ), 0 ≤ L → ((k + w₀ + b : ℕ) + 1) * ((X + (a + 3) : ℕ) + L + 2) ^ c ≤
      (X + L + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X L l =>
    le_of_eq_of_le (by push_cast; ring) (add_two_pow_le_pow (le_add_of_nonneg_left (by positivity)) (a + 3) _ c)
  have exists_factorial_unit_bound : ∀ X : ℕ, (k + w₀ + b + 1) * (X + (a + 3) + 2) ^ c ≤ (X + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X => by
    have := exists_uniform_valuation_bound_of_is_algebraic X 0 le_rfl
    rw [add_zero, add_zero] at this
    exact_mod_cast this
  refine ⟨k + w₀ + b + (a + 3 + 1) * c, fun D ι X s l eval_eq_zero_of_aeval_eq_zero_of_indep => ?_⟩
  obtain ⟨⟨w, e1, map_zeta_ratio_inv_action, ch⟩, h3⟩ := h D ι (X + (a + 3)) s (by omega) (theta_separation_mono eval_eq_zero_of_aeval_eq_zero_of_indep (by omega) (by omega)) (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D₀ 1 3 s0 (theta_separation_mono exi_122 (by omega) (by omega)) three_pos dvd_rfl (by omega)
  refine ⟨_, w, _, tagged_preservation_mono e1 ((Nat.le_mul_of_pos_left _ (by omega)).trans (exists_factorial_unit_bound X)), map_zeta_ratio_inv_action, fun Ξ q => ?_, w₁ * k, w₂ * w₀,
    le_trans (by nlinarith [Nat.zero_le (w₁ * (w₀ + b + 1)), Nat.zero_le (w₂ * (k + b + 1))])
      ((Nat.mul_le_mul_left _ lw).trans (exists_factorial_unit_bound X)), fun N α h_arg_6921 dα is_compatible_lie_extension => ?_⟩
  · have analytic_at_of_local_condition : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact (ch Ξ q).imp fun _ => .imp fun _ a => ⟨analytic_local_section_mono a.1 ((le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (exists_uniform_valuation_bound_of_is_algebraic X _ analytic_at_of_local_condition)), a.2⟩
  obtain ⟨d, d1, -, h3⟩ := h3 N is_compatible_lie_extension
  obtain ⟨j, hj, t1, t2⟩ := h3 α (theta_separation_mono h_arg_6921 le_rfl (by omega)) dα
  have analytic_at_of_local_condition := Real.log_natCast_nonneg N
  refine ⟨⟨h_arg_6921.2.2.1, h_arg_6921.2.2.2.1⟩, mul_pos p1 com_109, mul_pos p2 z0.1, by positivity,
    fun x => d₀ ^ w₂ * (ρ ^ w₂ * (d * j x ^ w₁)) ^ k, (analytic_on_complex_ball.P.pull_differentiable_germ_iff c₀).2 (((((((analytic_on_complex_ball.P.pull_differentiable_germ_iff c₀).1 hj).pow w₁).const_mul
      d).const_mul _).pow k).const_mul _), fun x q => mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d0.ne'))
        (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ family_projection_1) (mul_ne_zero d1 (pow_ne_zero _ fun e => ?_)))),
    fun i => bounded_arithmetic_theta_mono_congr_1 (weighted_family_bound_of_pos (t1 i) t0 com_109 z0.1) (le_trans ?_ (exists_uniform_valuation_bound_of_is_algebraic X _ analytic_at_of_local_condition)) fun x _ => ?_⟩
  · obtain ⟨i, n⟩ := Function.ne_iff.1 (tagged_coordinates_ne_zero e0 q)
    have := (theta_bound_apply (t2 i) q).2 (.refl ℂ)
    rw [e, zero_smul, show (RingEquiv.refl ℂ) ∘ (0 : Fin (r D 3) → ℂ) = 0 from rfl, norm_zero, zero_pow p1.ne', mul_zero] at this
    exact mul_ne_zero d1 (pow_ne_zero _ n) (norm_le_zero_iff.1 this)
  · have : (w₂ : ℝ) ≤ ((X + (a + 3) : ℕ) + Real.log N + 2) ^ c := le_trans (by exact_mod_cast le_add_self.trans lw)
      (pow_le_pow_left₀ (a := ((X + (a + 3) : ℕ) : ℝ) + 2) (by positivity) (by linarith) c)
    generalize (((X + (a + 3) : ℕ) : ℝ) + Real.log N + 2) ^ c = T at this
    push_cast
    linarith [mul_le_mul_of_nonneg_left hb w₂.cast_nonneg, mul_le_mul_of_nonneg_right this b.cast_nonneg,
      mul_nonneg (by positivity : (0 : ℝ) ≤ w₀ + 1) (w₂.cast_nonneg.trans this)]
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem integral_extension_interpolation (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (dou_100 : arithmetic_field_condition_2) (h : polynomial_differential_condition_15.even_theta_size_condition S) : IntegralFieldExtensions_4.bounded_integral_lie_matrix_realization S := fun D₀ cr al n =>
  (bounded_presentation_transfer S (fun D w s 𝔇 => ∃ β h, IntegralFieldExtensions_4.directional_polynomial_function_condition D 3 w s 𝔇 β h) matrix_reduction_of_auxiliary_bounds dou_100 cr al (fun n => (h D₀ cr n).imp fun _ => .imp fun _ => .imp
    fun _ h D ι X a b c d => (h D ι X 3 a b c three_pos dvd_rfl d).imp_left (.imp fun _ e => ⟨e.1, e.2.1, fun Ξ q =>
      let ⟨s, 𝔇, β, g, u, v⟩ := e.2.2 Ξ q; ⟨s, 𝔇, u, β, g, v⟩⟩)) n).imp fun _ h D ι X a b c =>
    let ⟨r, w, z, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := h D ι X a b c
    ⟨r, w, z, e1, e2, fun Ξ q => let ⟨s, 𝔇, u, β, g, v⟩ := spe_100 Ξ q; ⟨s, 𝔇, β, g, u, v⟩, finite_prime_condition_of_max_valuation_diff⟩

theorem analytic_prime_of_continuity (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) : analytic_prime_condition S := fun _ dou_100 pl h => by
  have theta_valuation_criterion : bounded_integral_lie_matrix_realization S := fun D₀ cr al n => (bounded_presentation_transfer S (fun _ _ _ _ => True) matrix_reduction_of_auxiliary_bounds dou_100 cr al (fun n => (h D₀ cr n).imp fun _ => .imp
    fun _ => .imp fun _ h D ι X a b c d => let ⟨⟨w, e1, e2⟩, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := h D ι X 3 a b c three_pos dvd_rfl d
      ⟨⟨w, e1, e2, fun Ξ q => (spe_100 Ξ q).imp fun _ => .imp fun _ u => ⟨u, trivial⟩⟩, finite_prime_condition_of_max_valuation_diff⟩) n).imp fun _ h D ι X a b c =>
    let ⟨r, w, z, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := h D ι X a b c
    ⟨r, w, z, e1, e2, fun Ξ q => (spe_100 Ξ q).imp fun _ => .imp fun _ u => u.1, finite_prime_condition_of_max_valuation_diff⟩
  refine ⟨theta_valuation_criterion, fun D cr => ?_⟩
  by_cases al : NaturalScalarFamilyCondition (S.C D)
  swap
  · exact ⟨0, fun y q η _ _ _ p => (al ⟨y, q, η, p⟩).elim⟩
  obtain ⟨c, h⟩ := theta_valuation_criterion D cr al D.n
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ := cr
  obtain ⟨r, w, z, e0, z0, -, w₁, w₂, -, h⟩ := h D 1 _ s0 le_rfl identity_presentation_embedding
  obtain ⟨ρ, d, k, B₀, family_projection_1, d0, com_109, -, t0⟩ := dou_100 D _ _ _ _ _ al e0 z0
  obtain ⟨b, hb⟩ := exists_nat_ge B₀
  refine ⟨b + k + k * w₂ + ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3 + 1) * (c + 1), fun y q η α N eta_pos p hm exi_145 => ?_⟩
  have dα := denominator_dvd_of_integral_smul exi_145.1 (ideal_point_iff_norm_bounds.1 exi_145).2.2.1
  have m := hm.2 y q
  obtain ⟨-, s, s0, hs⟩ := (pl _ _ _ _ _ _ _ _ _ _ (h N α (bounded_embedding_of_den_dvd (ideal_bound_of_field_conditions hm exi_145.2.1) exi_145.1 dα) dα exi_145.1)).1 y q η eta_pos (tagged_coordinates_ne_zero e0 m) p
  obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq ((s / ρ) ^ k * d) z0.1
  have analytic_at_of_local_condition := Real.log_natCast_nonneg N
  refine ⟨(def_100 _).model.ne _ m, t, ne_zero_pow z0.1.ne' (e.trans_ne (mul_ne_zero (pow_ne_zero _ (div_ne_zero s0 family_projection_1))
    (Nat.cast_ne_zero.2 d0.ne'))), fun i => scaled_correction_lift z0.1 (by positivity) ?_⟩
  rw [mul_pow, e, mul_assoc]
  refine W.IntegralLinearIndependence.mono (scaled_algebraic_integer_bound (theta_bound_apply (t0 i) m) fun i => by
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ family_projection_1]; exact hs i) (le_trans ?_ (add_two_pow_le_pow (by linarith) _ _ _))
  generalize (scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3 = a
  have a0 : (0 : ℝ) ≤ a := a.cast_nonneg
  have u1 : 1 ≤ η + Real.log N + 2 + a := by linarith
  have mem_subfield_of_algebraic_sequence := (pow_le_pow_left₀ (by positivity) (show a + Real.log N + 2 ≤ η + Real.log N + 2 + a by linarith) c).trans
    (pow_le_pow_right₀ u1 c.le_succ)
  have triple_sub_one_mul_eq_zero := le_self_pow₀ u1 c.succ_ne_zero
  generalize (η + Real.log N + 2 + a) ^ (c + 1) = T at mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero ⊢
  push_cast
  linarith [mul_le_mul_of_nonneg_left mem_subfield_of_algebraic_sequence k.cast_nonneg, le_mul_of_one_le_right b.cast_nonneg (u1.trans triple_sub_one_mul_eq_zero),
    mul_le_mul_of_nonneg_left (show η ≤ T by linarith) (by positivity : (0 : ℝ) ≤ k * w₂)]

end finite_scale_index.idempotent_component_hom.Q

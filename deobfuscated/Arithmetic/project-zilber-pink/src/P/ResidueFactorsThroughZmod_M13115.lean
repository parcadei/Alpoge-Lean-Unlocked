import P.PrimeQuotientSubstitutionRelations_M34951
import P.ExistsWitnessOfEquivPullbacks_M12435
import P.PrimeFactorsAtChart_M46740
import P.MapExpSubOfIntertwines_M53171

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.AnalyticMatrixFamilies
open Matrix NumberField finite_scale_index.L finite_scale_index.E.ArithmeticCoordinates_2
open W (valuative_differential_condition matrix_sequence_congruence)
open NormedSpace (exp)
variable {D : IsHypersurfacePresentation}

theorem exists_common_positive_denominator_2 {ι : Type} [Fintype ι] (f : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = d * f i :=
  ⟨∏ i, (f i).den, Finset.prod_pos fun i _ => (f i).den_pos, fun i => by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (f i).den) (Finset.mem_univ i)
    exact ⟨(f i).num * k, by rw [hk, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]⟩⟩
theorem residue_factors_through_zmod {R : Type} [CommRing R] {q : R} {ε : Rˣ} (h : q ∣ ε - 1) (k : ℤ) : q ∣ (ε ^ k : Rˣ) - 1 := by
  have e : Units.map (Ideal.Quotient.mk (Ideal.span {q})).toMonoidHom ε = 1 :=
    Units.ext (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h))
  have e2 := congrArg Units.val ((map_zpow _ ε k).trans ((congrArg (· ^ k) e).trans (one_zpow k)))
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e2)
theorem weighted_projector_decomposition {π : Fin 5 → transform_compatible D.n ℝ} {h : complex_coordinate_condition D.n ℝ} (s : ∑ a, π a = 1)
    (p : ∀ a, ad D.L ℝ h * π a = wt a • π a ∧ π a * ad D.L ℝ h = wt a • π a) {T T' : transform_compatible D.n ℝ} (m : T ∈ eval_two_relation_of_algebraic_coefficients D.L ℝ) (i : T' * T = 1) :
    analytic_on_complex_ball.differential_height_family_condition D (∑ a, π a * (T ^ 2) ^ wt a) := by
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def D.mem) (commutes_with_base_operator m)
  have l1 : c.F (fun t => Real.log (t * t)) ∈ eval_two_relation_of_algebraic_coefficients D.L ℝ := chain_matrix_conditions_iff_descends.2 fun x => c.exists_ring_maps_with_nilpotent_images c (φ := id) (fun a _ v e => by
    rw [mulVec_mulVec, chain_matrix_conditions_iff_descends.1 m, ← mulVec_mulVec, e, mulVec_smul, id]) _
  have exists_square_decomposition_of_quartic : exp (c.F fun t => Real.log (t * t)) = T ^ 2 := (c.exp _).trans ((c.ext (Real.exp ∘ fun t => Real.log (t * t)) (id * id) fun a ha => by exact Real.exp_log (x := a * a) (mul_self_pos.2
    fun z => by
      obtain ⟨v, v0, e⟩ := c.isolate_weight_component a ha
      exact v0 (by rw [← one_mulVec v, ← i, ← mulVec_mulVec, e, z, zero_smul, mulVec_zero]))).trans (by rw [map_mul, c.id, sq]))
  generalize c.F (fun t => Real.log (t * t)) = l at l1 exists_square_decomposition_of_quartic
  have k : ∀ a, π a * (T ^ 2) ^ wt a = exp (l * ad D.L ℝ h) * π a := fun a => ext_iff_mulVec.2 fun y => by
    have e : ∀ v, π a *ᵥ (wt a • l) *ᵥ v = (l * ad D.L ℝ h) *ᵥ π a *ᵥ v := fun v => by
      rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, (p a).1, mul_smul_comm, mul_smul_comm, spectral_projection_commute s p (chain_matrix_conditions_iff_descends.1 l1 h)]
    have := fib_100.MatrixNorm_1.map_exp_sub_of_intertwines (V := ⊤) (A := wt a • l) (y := y) (fun _ _ => trivial) trivial (fun v _ => e v) (e y)
    rwa [mulVec_sub, sub_left_inj, Matrix.exp_zsmul, exists_square_decomposition_of_quartic, mulVec_mulVec, mulVec_mulVec] at this
  simp only [k]
  rw [← Finset.mul_sum, s, mul_one, ← ad_rat_cast l1]
  exact exp_ad_preserves_locus D _

theorem residue_polynomial_specialization (s : valuative_differential_condition D) (b : ContainsSpecialLinear_1 D) {a : D.CompactDomainData} (g : H.GradedWittAction a) {P : ℕ} (P0 : 0 < P) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (γ : ι → matrix_transformation_group D.n) (η : ι → transform_compatible D.n ℚ) (c : ι → ℚ), (∀ i, γ i ∈ D.norm_kronecker_eq_mul 3 ∧ 0 ≤ c i ∧ η i ∈ matrix_sequence_congruence D ∧
      ∀ j, inv_height_bound_iff_mul_mem (γ i ^ P) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j) = η i *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j)) ∧ ∑ i, (c i : ℝ) ≤ δ ∧ ∑ i, c i • η i = 1 ∧
        ∀ ω ∈ matrix_sequence_congruence D, ∃ r : ι → ℚ, ∑ i, r i • η i = ω := by
  obtain ⟨K, _, _, _, ρ, h1, hρ⟩ := exists_field_representation_of_commutant s b
  obtain ⟨π, h, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := prime_factors_at_chart g
  have cm : ∀ x a, π a * ρ x = ρ x * π a := fun x => spectral_projection_commute p2 transpose_mul_form_eq_form_mul ((hρ _).2 ⟨x, rfl⟩ h)
  obtain ⟨G, hG⟩ : ∃ G : K → transform_compatible D.n ℚ, ∀ x, G x = ∑ a, π a * ρ ((x ^ 2) ^ wt a) := ⟨_, fun _ => rfl⟩
  have g1 : ∀ x b y, G x * (π b * ρ y) = π b * ρ ((x ^ 2) ^ wt b * y) := fun x b y => by
    rw [hG, Finset.sum_mul, Finset.sum_eq_single b (fun a _ n => by rw [cm, mul_assoc, ← mul_assoc (π a), projection_eq_of_bracket_eq_zero, if_neg n, zero_mul, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), cm, mul_assoc, ← mul_assoc (π b), projection_eq_of_bracket_eq_zero, if_pos rfl, ← mul_assoc, ← cm, mul_assoc, map_mul]
  have g2 : ∀ x, x ≠ 0 → G x * G x⁻¹ = 1 := fun x n => by
    rw [hG x⁻¹, Finset.mul_sum, ← p2]
    exact Finset.sum_congr rfl fun a _ => by rw [g1, ← mul_zpow, ← mul_pow, mul_inv_cancel₀ n, one_pow, _root_.one_zpow, map_one, mul_one]
  have lift_compatibility_of_intertwining : ∀ x (k : ℕ), G x ^ k * π 4 = π 4 * ρ ((x ^ 2) ^ (2 * k)) := fun x k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, ih, g1, show wt 4 = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_add, mul_add_one, add_comm]
  let φ : transform_compatible D.n ℚ →+* transform_compatible D.n ℝ := (Rat.castHom ℝ).mapMatrix
  have level_subgroup_of_matrix_and_polynomial : ∀ x, x ≠ 0 → analytic_on_complex_ball.differential_height_family_condition D (φ (G x)) := fun x n => by
    have exists_uniform_adjoint_residual_bound : ∀ y, (φ.comp ρ) y⁻¹ = ((φ.comp ρ) y)⁻¹ := fun y => by
      rcases eq_or_ne y 0 with rfl | n
      · rw [_root_.inv_zero, map_zero, Matrix.inv_zero]
      · exact (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel₀ n, map_one])).symm
    have := weighted_projector_decomposition (π := fun a => φ (π a)) (h := cartier_operator_of_perfect_field h) (T := (φ.comp ρ) x) (T' := (φ.comp ρ) x⁻¹) (by rw [← map_sum, p2, map_one])
      (fun a => by
        rw [show ad D.L ℝ (cartier_operator_of_perfect_field h) = φ (ad D.L ℚ h) from ad_rat_cast_2 h, ← map_mul, ← map_mul, (transpose_mul_form_eq_form_mul a).1, (transpose_mul_form_eq_form_mul a).2, map_zsmul]
        exact ⟨rfl, rfl⟩) (special_dimension_map_mem (chain_matrix_conditions_iff_descends.2 ((hρ _).2 ⟨x, rfl⟩))) (by rw [← map_mul, inv_mul_cancel₀ n, map_one])
    simp only [← map_pow, ← map_zpow' _ exists_uniform_adjoint_residual_bound] at this
    simp only [hG, map_sum, map_mul]
    exact this
  let ψ : transform_compatible D.n ℤ →+* transform_compatible D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  obtain ⟨d, d0, hd⟩ := exists_common_positive_denominator_2 fun p : (Fin 5 × _) × Fin D.n × Fin D.n => (π p.1.1 * ρ (RingOfIntegers.basis K p.1.2)) p.2.1 p.2.2
  have ist_101 : ∀ a (z : 𝓞 K), d • (π a * ρ z) ∈ ψ.range := fun a z => by
    rw [← (RingOfIntegers.basis K).sum_repr z, RingOfIntegers.coe_eq_algebraMap, map_sum, map_sum, Finset.mul_sum, Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [map_zsmul, map_zsmul, mul_smul_comm, smul_comm]
    choose A hA using fun p q => hd ((a, i), p, q)
    exact zsmul_mem (RingHom.mem_range.2 ⟨of A, Matrix.ext fun p q => (hA p q).trans (nsmul_eq_mul _ _).symm⟩) _
  have ite_101 : ∀ ε : (𝓞 K)ˣ, ((3 * d : ℕ) : 𝓞 K) ∣ ε - 1 → ∃ B, ψ (1 + (3 : ℤ) • B) = G ε := fun ε e => by
    choose z hz using fun a => residue_factors_through_zmod e (2 * wt a)
    obtain ⟨B, hB⟩ := sum_mem fun a (_ : a ∈ Finset.univ) => ist_101 a (z a)
    refine ⟨B, ?_⟩
    rw [map_add, map_one, map_zsmul, hB, hG, ← p2, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e1 : ((ε : K) ^ 2) ^ wt a = 1 + (3 : ℤ) • d • (z a : K) := by
      have := congrArg (algebraMap (𝓞 K) K) (hz a)
      rw [map_sub, map_mul, map_one, map_natCast, sub_eq_iff_eq_add'] at this
      rw [← zpow_ofNat, ← _root_.zpow_mul, ← Units.coe_zpow]
      exact this.trans (by rw [zsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]; push_cast; rfl)
    rw [e1, map_add, map_one, map_zsmul, map_nsmul, mul_add, mul_one, mul_smul_comm, mul_smul_comm]
  have ite_102 : ∀ ε : (𝓞 K)ˣ, ((3 * d : ℕ) : 𝓞 K) ∣ ε - 1 → ∃ γ ∈ D.norm_kronecker_eq_mul 3, inv_height_bound_iff_mul_mem γ = G ε := fun ε e => by
    have inj : Function.Injective ψ := Matrix.map_injective Int.cast_injective
    obtain ⟨B, hB⟩ := ite_101 ε e
    obtain ⟨B', hB'⟩ := ite_101 _ (residue_factors_through_zmod e (-1))
    rw [Units.coe_zpow, _root_.zpow_neg_one] at hB'
    have r := level_subgroup_of_matrix_and_polynomial _ (Units.coe_ne_zero ε)
    rw [← hB, show φ (ψ (1 + (3 : ℤ) • B)) = (1 + (3 : ℤ) • B).map (Int.cast : ℤ → ℝ) from
      Matrix.ext fun _ _ => Rat.cast_intCast _] at r
    obtain ⟨γ, m, e⟩ := exists_witness_of_equiv_pullbacks (A' := 1 + (3 : ℤ) • B') (inj (by
      rw [map_mul, hB, hB', map_one, g2 _ (Units.coe_ne_zero ε)])) r
    exact ⟨γ, m, (congrArg ψ e).trans hB⟩
  obtain ⟨ε, c, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := valuation_comparison_of_transcendental h1 (mul_pos three_pos d0) (mul_pos two_pos P0) δ0
  choose γ m e using fun w => ite_102 (ε w) (c1 w).1
  have separating_coordinates_smul : ∀ r : InfinitePlace K → ℚ, ∑ w, r w • ρ (((ε w : K) ^ 2) ^ (2 * P)) = ρ (∑ w, r w • ((ε w : K) ^ 2) ^ (2 * P)) := fun r => by
    simp only [map_sum, map_rat_smul]
  refine ⟨_, inferInstance, γ, fun w => ρ (((ε w : K) ^ 2) ^ (2 * P)), c, fun w => ⟨m w, (c1 w).2, (hρ _).2 ⟨_, rfl⟩, fun j => ?_⟩, c2,
    by rw [separating_coordinates_smul, curve_point_vanishing_of_fiber_hypotheses, map_one], fun ω o => ?_⟩
  · have : inv_height_bound_iff_mul_mem (γ w ^ P) = G (ε w) ^ P := by rw [← e]; exact (congrArg ψ (Units.val_pow_eq_pow_val _ _)).trans (map_pow ψ _ _)
    rw [this, ← p1, mulVec_mulVec, mulVec_mulVec, lift_compatibility_of_intertwining, cm]
  obtain ⟨x, rfl⟩ := (hρ ω).1 o
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (integer_ring_criterion_of_saturation.ge (Submodule.mem_top : x ∈ _))
  exact ⟨r, by rw [separating_coordinates_smul, hr]⟩

end finite_scale_index.polynomial_differentiation_condition_1.AnalyticMatrixFamilies

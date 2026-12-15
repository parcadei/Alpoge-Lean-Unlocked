import P.BihomogeneousAtlasHypotheses_M32477
import P.ExistsIntermediateFieldWithIndepGenera_M72272
import P.IsIntegralOfPrimeLocalTests_M26928
import P.ValuationPolynomialOfDehomogenization_M82185
import P.ValuationExtensionOfDehomogenization_M50604
set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.D
open MvPolynomial IntermediateField Set Matrix SmoothHypersurfaces_1 ProjectiveVarieties_1.B ProjectiveVarieties_1.B.prime_local_pairing_lower_bounds BirationalCase_1
namespace finite_prime_condition
variable {K Ω R : Type} [Field K] [Field Ω] [Field R] [Algebra K Ω] [Algebra Ω R] {N n d : ℕ}
theorem transcendence_under_algebraic_extension (h : Algebra.trdeg Ω R = n) : ∃ w : Fin n → R, IsTranscendenceBasis Ω w := by
  obtain ⟨s, b⟩ := exists_isTranscendenceBasis Ω R
  obtain ⟨e⟩ : Nonempty (Fin n ≃ s) := Cardinal.eq.1 ((Cardinal.mk_fin n).trans (b.cardinalMk_eq_trdeg.trans h).symm)
  exact ⟨_, (isTranscendenceBasis_equiv e).2 b⟩
theorem homogeneous_dehomogenization_bound (combine_algebra_blocks : polynomial_analytic_condition_1) (com_124 : integral_projective_family_move_1) (lw : W.EquivariantRadialContraction) {T : Finset K} {I : Ideal (is_polynomial_map N K)} (g_of_lefschetz_and_symmetric_operators : IntermediateFieldValuations_4.PointTransferHypotheses n d T I) {O : ValuationSubring K} (hT : ∀ t ∈ T, t ∈ O)
    {x : Fin N → R} (f : IsFunctionField_1 (I.map (MvPolynomial.map (algebraMap K Ω))) x)
    {α : R ≃+* R} (h : ∀ c, α (algebraMap Ω R (algebraMap K Ω c)) = algebraMap Ω R (algebraMap K Ω c)) (k : ∀ i j, α (x i / x j) = x i / x j) :
    ∃ (J : Ideal (is_polynomial_map N K)) (z : Fin N → R) (l : Fin N), IntegralProjectiveFamily n d 0 0 J ∧ ShafarevichVarieties_2.FiberwisePrimePresentation n (J.comap (MvPolynomial.map O.subtype)) ∧
      (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField_1 J x → GT.GeneralType_1 K R) ∧ z l = 1 ∧ (∀ i, α (z i) = z i) ∧ adjoin Ω (range z) = ⊤ ∧
        ∀ f m, f.IsHomogeneous m → (f ∈ J.map (MvPolynomial.map (algebraMap K Ω)) ↔ aeval z f = 0) := by
  obtain ⟨g, cont_diff_at_smul_fderiv_apply⟩ := g_of_lefschetz_and_symmetric_operators.2.2.2 O hT
  have m := (com_124 N n 0 0 K I g).2 d ⟨g_of_lefschetz_and_symmetric_operators.2.1, g_of_lefschetz_and_symmetric_operators.1.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (g_of_lefschetz_and_symmetric_operators.1.smooth k φ x a b).imp fun w c => ⟨1, c.1, c.2, one_ne_zero, by simp⟩⟩
  rw [← (combine_algebra_blocks N K I g).1, ← mul_inv_cancel g, ← (combine_algebra_blocks N K I g).2.2.1, (combine_algebra_blocks N K _ g⁻¹).2.2.2.2.2.1] at f
  replace f := aeval_preserves_congruence combine_algebra_blocks f
  replace k := exists_intermediate_field_with_indep_generators (RingHom.eqLocusField (α : R →+* R) (RingHom.id R)) (M := (GeneralLinearGroup.map (algebraMap K Ω) g⁻¹).val.map (algebraMap Ω R)) (fun i j => h _) k
  generalize _ *ᵥ x = y at f k
  have l : Fin N := ⟨0, (Nat.succ_pos n).trans_le (((lw N n K I).2 g_of_lefschetz_and_symmetric_operators.1).2.2 inferInstance)⟩
  have frame_residual : y l ≠ 0 := fun z => by
    obtain ⟨P, -, a, b⟩ := m.integral Ω (algebraMap K Ω)
    exact X_ne_zero l (b _ ((a _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ ((f.1 _ 1 (isHomogeneous_X _ l)).2 ((aeval_X _ _).trans z))⟩) (isHomogeneous_X _ l))
  have e : ∀ i, ((y l)⁻¹ • y) i = y i / y l := fun i => (div_eq_inv_mul _ _).symm
  refine ⟨_, (y l)⁻¹ • y, l, m, cont_diff_at_smul_fderiv_apply, fun R _ _ x f => g_of_lefschetz_and_symmetric_operators.2.2.1 R _ (aeval_preserves_congruence combine_algebra_blocks f), inv_mul_cancel₀ frame_residual, fun i => e i ▸ k i l, top_unique (f.2.ge.trans (adjoin_le_iff.2 ?_)),
    fun p r hp => (f.1 p r hp).trans (by rw [special_linear_polynomial_differential_condition.scalar_of_preserves_annihilator hp, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero frame_residual))])⟩
  rintro _ ⟨i, j, rfl⟩
  rw [← div_div_div_cancel_right₀ frame_residual]
  exact div_mem (subset_adjoin Ω _ ⟨i, e i⟩) (subset_adjoin Ω _ ⟨j, e j⟩)
theorem pow_dvd_of_mem_sup_span {O : ValuationSubring Ω} {J : Ideal (is_polynomial_map N O)} {y : Fin N → R} {V : ValuationSubring R} (g : valuation_ideal_point_condition J y V) {l : Fin N} (one : y l = 1)
    {σ : Ω → Ω} (i : preserves_valuation_subring O σ) {α : R ≃+* R} (hy : ∀ i, α (y i) = y i) (h : ∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c)) :
    (∀ w, ∃ c, V.valuation w = V.valuation (algebraMap Ω R c)) ∧ ∀ w ∈ V, V.valuation (α w - w) < 1 := by
  obtain ⟨e, a, b⟩ := g
  have m : ∀ c, algebraMap Ω R c ∈ V ↔ c ∈ O := fun c => by rw [← e]; rfl
  replace a := fun f r hf => a f r l hf
  simp only [one, one_pow, div_one] at a
  have u : ∀ (f : is_polynomial_map N O) r, f.IsHomogeneous r → f ∉ exi_118 J → V.valuation (aeval y (MvPolynomial.map O.subtype f)) = 1 := fun f r p q =>
    ((V.valuation_le_one_iff _).2 (a f r p).1).eq_of_not_lt fun s => q ((a f r p).2.1 s)
  refine ⟨fun w => ?_, valuation_congruence_of_fixed_coordinates hy (fun c hc => ?_) a fun w hw => ?_⟩
  · obtain ⟨c, f, g, r, p, q, p', q', rfl⟩ := b w
    exact ⟨c, by rw [map_mul, map_div₀, u f r p p', u g r q q', div_one, mul_one]⟩
  · have s := i c hc
    rw [h, ← map_sub]
    refine ((V.valuation_le_one_iff _).2 ((m _).2 ((O.valuation_le_one_iff _).1 s.le))).lt_of_ne fun z => s.ne ?_
    obtain ⟨z0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (exists_adjoin_coeffs_of_valuation_cover V).1 z
    rw [← map_inv₀] at determinant_product_equations_of_fintype
    exact (exists_adjoin_coeffs_of_valuation_cover O).2 ⟨fun t => z0 (by rw [t, map_zero]), (m _).1 map_zeta_ratio_inv_action, (m _).1 determinant_product_equations_of_fintype⟩
  obtain ⟨c, f, g, r, p, q, p', q', rfl⟩ := b w
  rw [← V.valuation_le_one_iff, map_mul, map_div₀, u f r p p', u g r q q', div_one, mul_one, V.valuation_le_one_iff, m] at hw
  refine ⟨C ⟨c, hw⟩ * f, g, r, p.C_mul _, q, q', ?_⟩
  rw [map_mul, map_mul, map_C, aeval_C, mul_div_assoc]
  rfl
end finite_prime_condition
open finite_prime_condition in
theorem valuation_ideal_of_field_conditions : DedekindValuationHypotheses → function_field_valuation_existence → valuation_derivation_transfer → valuation_extension_uniqueness → tame_valuation_automorphism_rigidity → automorphism_uniqueness_of_fixed_ratios := by
  intro o ga coeff_add_2 transform_germ_index tt N n d K Ω R _ _ _ _ _ _ _ _ T I I' x x' O σ α β g_of_lefschetz_and_symmetric_operators valuation_derivation_estimate_1 f f' hT u i h k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨J, z, l, m, cont_diff_at_smul_fderiv_apply, h_arg_985, one, fx, t, hz⟩ := homogeneous_dehomogenization_bound o.move o.ideal_field_of_smooth_hypersurface o.exists_bihomogeneous_coordinates g_of_lefschetz_and_symmetric_operators (O := O.comap (algebraMap K Ω)) hT f (α := α)
    (fun c => (h _).1.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).1
  obtain ⟨J', z', l', m', exists_bounded_lie_data_of_finite_index, -, one', fx', t', hz'⟩ := homogeneous_dehomogenization_bound o.move o.ideal_field_of_smooth_hypersurface o.exists_bihomogeneous_coordinates valuation_derivation_estimate_1 (O := O.comap (algebraMap K Ω)) hT f' (α := β)
    (fun c => (h _).2.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).2
  obtain ⟨a1, a2, a3⟩ := exists_prime_le_of_derivative_det_not_mem (L := Ω) (Ω := Ω) (j := RingHom.id R) o.sat o.field o.closure o.exists_bihomogeneous_coordinates (fun _ => rfl) O m cont_diff_at_smul_fderiv_apply one t hz
  obtain ⟨evr_100, blm_100, def_100⟩ := exists_prime_le_of_derivative_det_not_mem (L := Ω) (Ω := Ω) (j := RingHom.id R) o.sat o.field o.closure o.exists_bihomogeneous_coordinates (fun _ => rfl) O m' exists_bounded_lie_data_of_finite_index one' t' hz'
  rw [show O.comap (algebraMap Ω Ω) = O from ValuationSubring.ext _ _ fun _ => Iff.rfl] at a2 blm_100
  obtain ⟨total_degree_aeval_le_sq, h_arg_5388⟩ := prime_local_pairing_lower_bounds.differential_dependence_of_paired_bounds o.gen o.field (valuation_polynomial_of_dehomogenization o.toReductionAndAtlasHypotheses o.toUniformDehomogenizationBounds o.finite_ring_of_reduction) (valuation_extension_of_dehomogenization o.toReductionAndAtlasHypotheses o.toUniformDehomogenizationBounds) o.finite_field_condition_10 m h_arg_985
    (Function.ne_iff.2 ⟨l, one.trans_ne one_ne_zero⟩) a3
  obtain ⟨w, hw⟩ := transcendence_under_algebraic_extension total_degree_aeval_le_sq
  obtain ⟨D, hD⟩ := (o.exists_homogeneous_of_bounded_polynomial Ω R (special_linear_polynomial_differential_condition.fg_of_adjoin_ratios_eq_top a3.2) (Fin n) w hw).1.exists
  obtain ⟨V, g⟩ := ga N n d 0 0 Ω O _ a1 a2 R z a3
  obtain ⟨V', g'⟩ := ga N n d 0 0 Ω O _ evr_100 blm_100 R z' def_100
  obtain ⟨v, iA⟩ := pow_dvd_of_mem_sup_span g one i fx fun c => (h c).1
  obtain ⟨v', mem_period_index_set⟩ := pow_dvd_of_mem_sup_span g' one' i fx' fun c => (h c).2
  obtain rfl : V = V' := transform_germ_index n Ω R O (fun b => cond b V V') w D hD h_arg_5388 fun b => by
    cases b
    exacts [⟨g'.1, coeff_add_2 N n d 0 0 Ω O _ evr_100 blm_100 R z' V' w D def_100 g' hD, v'⟩, ⟨g.1, coeff_add_2 N n d 0 0 Ω O _ a1 a2 R z V w D a3 g hD, v⟩]
  obtain ⟨u0, -, mem_subfield_of_algebraic_sequence⟩ := (exists_adjoin_coeffs_of_valuation_cover O).1 u
  have e := tt Ω R V (AlgEquiv.ofRingEquiv (f := β.trans α.symm) fun c => α.symm_apply_eq.2 ((h c).2.trans (h c).1.symm)) _ v (valuation_eval_degree_bound iA mem_period_index_set) pow_card_eq_one' (by
    rw [← map_natCast (algebraMap Ω R)]
    refine (exists_adjoin_coeffs_of_valuation_cover V).2 ⟨(map_ne_zero _).2 u0, by rw [map_natCast]; exact natCast_mem _ _, ?_⟩
    rw [← map_inv₀]
    exact g.1.ge mem_subfield_of_algebraic_sequence)
  exact RingEquiv.ext fun a => (α.symm_apply_eq.1 (AlgEquiv.congr_fun e a)).symm
end ProjectiveVarieties_1.D

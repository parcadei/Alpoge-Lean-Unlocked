import P.NaturalScalarFamilyCondition_M65086
import P.ExistsColumnChoiceForDetProduct_M25467
import P.ExistsQuarticDuplicationMatrix_M53412
import P.ExistsUniversalSupportPolynomial_M81649

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.SelfAdjointLieProjection
open Matrix Filter finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l m p : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  {t : Fin m → R} {η : R →+* S} {h : R} {M N : transform_compatible n A}

theorem BoundedProductRing.exists_unique_adic_variable_lift (r : BoundedProductRing p t) : SplitInvariantFrame p t := fun B _ I c differential_lie_comparison_reindex x τ s =>
  by simpa only [RingHom.ext_iff, RingHom.comp_apply, Ideal.Quotient.eq] using
    PolynomialSpecialization_13.exists_polynomial_split_frame p m R t r.1 r.2.2 B I c differential_lie_comparison_reindex ((Ideal.Quotient.mk I).comp x) τ fun i => Ideal.Quotient.eq.2 (s i)
theorem BoundedProductRing.pol_102 (r : BoundedProductRing p t) : Prime (p : R) :=
  have := r.2.1
  have := (Ideal.Quotient.mk (Ideal.span {(p : R)})).domain_nontrivial
  (Ideal.span_singleton_prime r.1.1.ne_zero).1 ((Ideal.Quotient.isDomain_iff_prime _).1 r.2.1)
theorem BoundedProductRing.quotient_prime_char (r : BoundedProductRing p t) (hp : p.Prime) : CharP (R ⧸ Ideal.span {(p : R)}) p :=
  have := r.2.1
  (CharP.charP_iff_prime_eq_zero hp).2 ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 dvd_rfl)
theorem CompatibleTorsionAction.eval_ne_zero_iff_eventually (P : Prime (p : R)) (c : CompatibleTorsionAction p η h) : ¬ (p : R) ∣ h := fun d => P.not_dvd_one (c.2.2.1 1
  ((map_natCast η p ▸ map_dvd η d).trans c.2.1.dvd))
theorem integral_ideal_criterion_1 : bounded_product_ring_adic_lifting_condition := fun p m R _ t hp r => by
  have := Fact.mk hp
  have := r.quotient_prime_char hp
  obtain ⟨pa, _, f, gradient_eq_fderiv_sum, exists_common_period_mod_ideal⟩ := id r
  obtain ⟨_, _, -⟩ := quotient_is_noetherian_of_generators gradient_eq_fderiv_sum exists_common_period_mod_ideal
  have := pa.2
  obtain ⟨φ, ⟨e, -⟩, -⟩ := PolynomialSpecialization_13.exists_polynomial_split_frame p m R t pa r.2.2 R _ this (Ideal.mem_span_singleton_self _)
    ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => t i ^ p) fun i => rfl
  refine ⟨r.pol_102, (normal_domain_of_normal_quotient r.pol_102 pa.1).1, (normal_domain_of_normal_quotient r.pol_102 pa.1).2, r.exists_unique_adic_variable_lift, ⟨φ, fun f => Ideal.Quotient.eq.1
    (DFunLike.congr_fun e f)⟩, fun S _ η h c => ?_⟩
  obtain ⟨ist_101, ite_101⟩ := quotient_map_injective_of_approximation c.2.1 c.2.2.1 c.2.2.2
  let _ := (Ideal.quotientMap _ η (span_prime_le_comap (p := p) η)).toAlgebra
  have r' : BoundedProductRing p (η ∘ t) := ⟨c.1, IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors
    (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (c.eval_ne_zero_iff_eventually r.pol_102))), _, RingHom.Etale.stableUnderComposition _ _ gradient_eq_fderiv_sum
      (Algebra.Etale.of_isLocalizationAway (Ideal.Quotient.mk _ h)), fun i => congrArg (Ideal.quotientMap _ η (span_prime_le_comap η)) (exists_common_period_mod_ideal i)⟩
  refine ⟨r', (injective_iff_map_eq_zero _).2 fun z e => (prime_power_separation (π := (p : R))).1 z fun k =>
    mem_ideal_power_of_constant_mul_mem c.1.1 c.2.2.1 k z (e ▸ dvd_zero _), fun A _ I x _ differential_lie_comparison_reindex u => existsUnique_of_exists_of_unique ?_ fun y y' a b => ?_⟩
  · have u' : IsUnit (Ideal.quotientMap (I := .span {(p : R)}) I x ((Ideal.span_singleton_le_iff_mem _).2 (by simpa))
      (Ideal.Quotient.mk _ h)) := u.map (Ideal.Quotient.mk I)
    have k := fun z => IsLocalization.Away.lift_eq (S := S ⧸ Ideal.span {(p : S)}) _ u' (Ideal.Quotient.mk _ z)
    obtain ⟨y, ⟨mixed_anticommutator_eq_scaled_delta, y2⟩, -⟩ := PolynomialSpecialization_13.exists_polynomial_split_frame p m S _ c.1 r'.2.2 A I ‹_› differential_lie_comparison_reindex ((IsLocalization.Away.lift _ u').comp
      (Ideal.Quotient.mk (.span {(p : S)}))) (fun i => x (t i)) fun i => (k _).symm
    exact ⟨y, r.exists_unique_adic_variable_lift.ext differential_lie_comparison_reindex (fun z => Ideal.Quotient.eq.1 ((DFunLike.congr_fun mixed_anticommutator_eq_scaled_delta _).trans (k z))) y2⟩
  · have a : ∀ z, y (η z) = x z := DFunLike.congr_fun a
    have b : ∀ z, y' (η z) = x z := DFunLike.congr_fun b
    refine r'.exists_unique_adic_variable_lift.ext differential_lie_comparison_reindex (fun s => ?_) fun i => (a _).trans (b _).symm
    obtain ⟨k, z, w, e⟩ := c.2.2.2 s
    have e1 := congrArg y e
    have e2 := congrArg y' e
    simp only [map_sub, map_mul, map_pow, map_natCast, a, b] at e1 e2
    rw [← I.unit_mul_mem_iff_mem (u.pow k), show x h ^ k * (y s - y' s) = p * (y w - y' w) by linear_combination e1 - e2]
    exact I.mul_mem_right _ differential_lie_comparison_reindex
theorem exists_compatible_lift (hp : p.Prime) {t' : Fin m → S} (r : BoundedProductRing p t') (e : SplitInvariantFrame p t) (e' : SplitInvariantFrame p (η ∘ t)) {φ : R →+* R} (c : Lift p φ) :
    ∃ φ', Lift p φ' ∧ φ'.comp η = η.comp φ := by
  obtain ⟨ψ, k⟩ := (integral_ideal_criterion_1 p m S t' hp r).2.2.2.2.1
  have := r.1.2
  obtain ⟨φ', ⟨a, b⟩, -⟩ := e' S _ this (Ideal.mem_span_singleton_self _) ψ (fun i => η (φ (t i))) fun i => by
    simpa using neg_mem (frobenius_lifts_congruent (x := η) k c (t i))
  have k' : Lift p φ' := fun f => by simpa using add_mem (a f) (k f)
  exact ⟨φ', k', e.ext (Ideal.mem_span_singleton_self _) (frobenius_lifts_congruent k' c) b⟩
theorem ring_bifiltration_map (d : DualDerivationBasis A) (a : RingBifiltration H μ M) : RingBifiltration H μ (M.map d) := fun i j c => (congrArg d (a i j c)).trans (map_zero d)
theorem ideal_ring_compatibility : integral_valuation_hypothesis := fun _ _ H s => (lie_word_functional_of_index_bounds s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R S _ _ a b η o _ r k o' ⟨e, he⟩ r' weighted_projectors_mul_inverse group_action_of_lie_data fl => by
  have := o'.pad.2
  have := Fact.mk hp
  have G := (g.2 p μ hp l w).2 S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have J : IsUnit (of fun i j => b.d i (η (a.t j))).det := by
    refine isUnit_of_mul_isUnit_left (y := (of fun i j => (k⁻¹ *ᵥ fun c => η (a.A i c)) (e j).1).det) ?_
    rw [← det_mul]
    convert he using 2
    ext i j
    have q : ∀ v, (lie_coordinate_transform H μ S *ᵥ ad H.L S v *ᵥ G.h) (e j).1 = v (e j).1 := fun v => by
      rw [L.ad_mul_vec_eq_neg_swap _ G.h, G.adjoint_eq_canonical_transform]; simp [lie_coordinate_transform, canonical_transform, mulVec_diagonal, (e j).2.1]
    have := congrArg (fun M => (lie_coordinate_transform H μ S *ᵥ (k⁻¹ * M) *ᵥ G.h) (e j).1) (fl i)
    simp only [mul_add, nonsing_inv_mul_cancel_left _ _ (analytic_at_det_of_entries weighted_projectors_mul_inverse), ← mul_assoc k⁻¹ _ k, (eval_fixed_of_mem weighted_projectors_mul_inverse).1.2,
      nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries weighted_projectors_mul_inverse), add_mulVec, mulVec_add, G.lie_transform_mul_vec_eq_zero_1 (exists_leibniz_correction (exists_nonzero_product_inv_mem group_action_of_lie_data (analytic_at_det_of_entries weighted_projectors_mul_inverse)) (ring_bifiltration_map _ group_action_of_lie_data)),
      zero_add, q] at this
    simpa [o'.dt, mulVec_sum, mulVec_smul, mul_apply, ite_apply] using this.symm
  have e' : SplitInvariantFrame p (η ∘ a.t) := o'.exists_unique_adic_variable_lift.homogeneous_relations_change_basis o'.dt J
  obtain ⟨-, _, f, gradient_eq_fderiv_sum, exists_common_period_mod_ideal⟩ := id r
  obtain ⟨-, _, f', h_loc_5184, ft'⟩ := id r'
  have := r'.quotient_prime_char hp
  refine ⟨J, fun z d => by_contra fun c => ?_, fun φ => exists_compatible_lift hp r' o.exists_unique_adic_variable_lift e', fun V _ _ x x' _ u v =>
    (quotient_is_noetherian_of_generators h_loc_5184 ft').2.2.1.elim fun _ y => e'.exists_column_choice_for_det_product y u fun i => DFunLike.congr_fun v _⟩
  obtain ⟨Q, q, y⟩ := (quotient_is_noetherian_of_generators gradient_eq_fderiv_sum exists_common_period_mod_ideal).2.2.2 z c
  obtain ⟨u, v, y⟩ := Ideal.mem_span_pair.1 y
  refine e'.alg_100 (Ideal.Quotient.mk (.span {(p : S)})) q ?_
  rw [show MvPolynomial.aeval (η ∘ a.t) Q = η (MvPolynomial.aeval a.t Q) from
    ((MvPolynomial.map_aeval _ η Q).trans (MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl)).symm, ← y, map_add, map_mul, map_mul, map_natCast]
  exact dvd_add (d.mul_left _) (dvd_mul_left _ _)⟩

theorem map_ranked_value (τ : A →+* S) : τ (RankedValueSpace.exists_open_root_multiplicity_bound H μ M) = RankedValueSpace.exists_open_root_multiplicity_bound H μ (M.map τ) := τ.map_det _
theorem mul_mem_finite_place_sum (c : ∀ i j k, H.wt i ⬝ᵥ μ = 1 → H.wt j ⬝ᵥ μ = 1 → H.wt k ⬝ᵥ μ ≠ 1 → M i k * N k j = 0) :
    RankedValueSpace.exists_open_root_multiplicity_bound H μ (M * N) = RankedValueSpace.exists_open_root_multiplicity_bound H μ M * RankedValueSpace.exists_open_root_multiplicity_bound H μ N := (congrArg det (Matrix.ext fun i j => by
  rw [submatrix_apply, mul_apply, ← Fintype.sum_subtype_add_sum_subtype (H.wt · ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := .univ) fun (k : {k // ¬ H.wt k ⬝ᵥ μ = 1}) _ => c _ _ _ i.2 j.2 k.2, add_zero]; rfl)).trans (det_mul _ _)
theorem multiplicity_bound_product (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (f : RingBifiltration H μ N) : RankedValueSpace.exists_open_root_multiplicity_bound H μ (M * N) = RankedValueSpace.exists_open_root_multiplicity_bound H μ M * RankedValueSpace.exists_open_root_multiplicity_bound H μ N :=
  mul_mem_finite_place_sum fun _ j k _ a b => mul_eq_zero_of_right _ (f k j (by have := abs_le.1 (w k); omega))
theorem is_unit_of_bifiltration (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (a : valuation_transform_condition H Λ M) (f : RingBifiltration H μ M) : IsUnit (RankedValueSpace.exists_open_root_multiplicity_bound H μ M) :=
  isUnit_of_mul_isUnit_right (x := RankedValueSpace.exists_open_root_multiplicity_bound H μ M⁻¹) (by
    rw [← multiplicity_bound_product w f, nonsing_inv_mul _ (analytic_at_det_of_entries a), RankedValueSpace.exists_open_root_multiplicity_bound, submatrix_one _ Subtype.val_injective, det_one]; exact isUnit_one)
theorem self_adjoint_projection_refl_1 {a : ScaledLaurentMonomialData n m R} {I : Ideal A} {x : R →+* A} : SelfAdjointLieProjection H a I x x 1 := by
  refine ⟨fun _ => by simp, fun J => if J = 0 then 1 else 0, fun J => ?_, fun j => (eventually_gt_atTop 0).mono fun N z r c => ?_⟩
  · by_cases c : J = 0
    · simp [c]
    · simp only [if_neg c, sub_self, smul_zero]; exact (InseparableResidueComparison.zero_monomial_of_ne_zero c).symm
  · rw [Finset.sum_eq_single_of_mem 0 (by simpa using fun _ => z) fun J _ c => by simp only [if_neg c, zero_smul],
      show ((List.finRange m).flatMap fun i => List.replicate ((0 : Fin m → ℕ) i) i) = [] from
        List.flatMap_eq_nil_iff.2 fun _ _ => rfl]
    simp [RankedValueSpace.exists_glued_residue_data]
theorem analytic_growth_of_local_bounds : small_integral_dedekind_field_condition := fun _ _ H s => (lie_word_functional_of_index_bounds s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ => by
  have o := local_condition_of_mem_1 ok
  have p2 : p ≠ 2 := by have := (g.2 p μ hp l w).1; omega
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := ok.wn
  refine ⟨?_, fun φ x e => ⟨1, e ▸ self_adjoint_projection_refl_1, (one_mul _).symm⟩, ?_, fun f => ?_, fun u => ?_⟩
  · rintro m' b η k _ permuted_coordinate_valuation_gap fl ⟨Y₀, t₀, rfl⟩ cm B _ ψ x _ _ pa affine_lie_morphism_of_torsion_fixed ⟨Y₁, t₁, rfl⟩ ⟨Y₂, t₂, rfl⟩
    have h := bounded_matrix_comparison_of_odd_prime hp p2 pa
    obtain ⟨Y₃, t₃, -⟩ := o.exists_unique_self_adjoint_projection hp h (x := (x.comp b.φ).comp η) (x' := (ψ.comp x).comp η) fun f => t₁.1 (η f)
    have z := self_adjoint_lie_projection_map_1 x (witt_lift_of_coordinate_congruence x) t₀
    rw [com_120, (o.exists_unique_self_adjoint_projection hp h t₂.1).unique t₂ (o.lie_projection_comp hp h z.1 z t₃.1 t₃), show a.G.map (x.comp η) = (a.G.map η).map x from rfl,
      mul_assoc Y₃, mul_assoc Y₃, ← Matrix.map_mul, ← Matrix.map_mul, cm, Matrix.map_mul, ← mul_assoc, ← mul_assoc]
    exact congrArg (· * _) ((local_condition_of_mem_1 permuted_coordinate_valuation_gap).projection_intertwines_base_change hp h t₁.1 t₁ o fl t₃)
  · rintro φ x _ _ f pa affine_lie_morphism_of_torsion_fixed ⟨Y, y, rfl⟩ ⟨k', -, rfl⟩ weighted_projectors_mul_inverse group_action_of_lie_data cm
    have a' := map_aeval_matrix weighted_projectors_mul_inverse φ
    refine ⟨⟨fun z => by
      simpa only [cm.trans rfl, nonsing_inv_mul_cancel_left _ _ (analytic_at_det_of_entries a')] using exists_leibniz_correction (exists_nonzero_product_inv_mem (induced_homology_map group_action_of_lie_data φ) (analytic_at_det_of_entries a')) (exists_leibniz_correction z group_action_of_lie_data),
      fun z => ring_bifiltration_of_mul_right group_action_of_lie_data (analytic_at_det_of_entries weighted_projectors_mul_inverse).isRegular (cm.symm ▸ exists_leibniz_correction (induced_homology_map group_action_of_lie_data φ) z)⟩, ?_⟩
    obtain ⟨u, hu⟩ := is_unit_of_bifiltration w a' (induced_homology_map group_action_of_lie_data φ)
    obtain ⟨v, wed_100⟩ := is_unit_of_bifiltration w weighted_projectors_mul_inverse group_action_of_lie_data
    refine ⟨u⁻¹ * v, u.isUnit.dvd_mul_left.1 ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 ?_)⟩
    have := congrArg (fun M => Ideal.Quotient.mk (.span {(p : A)}) (RankedValueSpace.exists_open_root_multiplicity_bound H μ M)) cm
    beta_reduce at this
    rw [multiplicity_bound_product w group_action_of_lie_data, map_mul, map_ranked_value, map_ranked_value (M := _ * _), Matrix.map_mul, 
      show Y.map (Ideal.Quotient.mk (.span {(p : A)})) = (1 : transform_compatible _ A).map (Ideal.Quotient.mk _) from
      Matrix.ext fun i j => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((o.projection_congruent_one hp (bounded_matrix_comparison_of_odd_prime hp p2 pa) y.1 y).2 i j)),
      ← Matrix.map_mul, one_mul, Matrix.map_mul, mul_mem_finite_place_sum (N := (bounded_bilinear_relation_complexity p H μ A * k').map (Ideal.Quotient.mk (.span {(p : A)}))) fun i j r _ _ z => mul_eq_zero_of_right _
        ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 (by
          rw [bounded_bilinear_relation_complexity, diagonal_mul]; exact (dvd_pow_self _ (by have := abs_le.1 (w r); omega)).mul_right _))] at this
    simp only [← map_ranked_value] at this hu
    rw [← hu, ← wed_100] at this
    rw [mul_sub, Units.val_mul, mul_assoc, u.mul_inv_cancel_left, map_sub, map_mul, map_mul, ← this, mul_comm, sub_self]
  · rw [mul_106, show RankedValueSpace.exists_open_root_multiplicity_bound H μ (bounded_bilinear_relation_complexity p H μ R * k) = RankedValueSpace.exists_open_root_multiplicity_bound H μ k from congrArg det (Matrix.ext fun i j => by simp [bounded_bilinear_relation_complexity, i.2])]
    exact is_unit_of_bifiltration w shifted_commutator_sandwich_eq_zero fun i j c => (o.pad.1.pow _).1 ((diagonal_mul _ k i j).symm.trans
      ((congrFun₂ mul_106 i j).symm.trans ((f i j c).trans (mul_zero _).symm)))
  have G := (g.2 p μ hp l w).2 R _ o.pad.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨Z, ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, -⟩ := G.exi_138 (eval_fixed_of_mem shifted_commutator_sandwich_eq_zero) (G.is_unit_inverse_weight_transform shifted_commutator_sandwich_eq_zero (by rwa [mul_106, det_transformed_eq_det_neg_weight] at u))
  have y : a.G * (k⁻¹ * ex H Z) = ex H ((p : R) • Z) * bounded_bilinear_relation_complexity p H μ R := by
    rw [mul_106, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries shifted_commutator_sandwich_eq_zero), G.scaling_intertwines_exponential map_zeta_ratio_inv_action]
  have d : RingBifiltration H μ (bounded_bilinear_relation_complexity p H μ R) := fun i j c => diagonal_apply_ne _ (ne_of_apply_ne (H.wt · ⬝ᵥ μ) c.ne)
  have q : ∀ Y, RingBifiltration H μ (Y * ex H ((p : R) • Z)) ↔ RingBifiltration H μ (Y * a.G) := fun Y =>
    ⟨fun z => ring_bifiltration_of_mul_right determinant_product_equations_of_fintype (analytic_at_det_of_entries (siegel_arithmetic_action_mul (eval_fixed_of_mem shifted_commutator_sandwich_eq_zero) (G.extension_condition_of_polynomial_subspace map_zeta_ratio_inv_action))).isRegular (by rw [mul_assoc, y, ← mul_assoc]; exact exists_leibniz_correction z d),
      fun z => ring_bifiltration_of_mul_right d (by rw [bounded_bilinear_relation_complexity, det_diagonal, Finset.prod_pow_eq_pow_sum]; exact o.pad.1.pow _)
        (by rw [mul_assoc, ← y, ← mul_assoc]; exact exists_leibniz_correction z determinant_product_equations_of_fintype)⟩
  obtain ⟨e, he⟩ := ok.translated_coordinate_estimate
  exact (existsUnique_congr fun φ => ⟨fun ⟨b, Y, c, d⟩ => ⟨fun f => by simpa using add_mem (b f) (ok.pad.2 f), _, ⟨Y, c, rfl⟩,
    (q Y).1 d⟩, fun ⟨_, _, ⟨Y, c, e⟩, d⟩ => ⟨c.1, Y, c, (q Y).2 (e ▸ d :)⟩⟩).1 (o.split_frame_matrix_comparison hp (bounded_matrix_comparison_of_odd_prime hp p2 o.pad) G e he a.φ Z map_zeta_ratio_inv_action)⟩

end finite_scale_index.SelfAdjointLieProjection

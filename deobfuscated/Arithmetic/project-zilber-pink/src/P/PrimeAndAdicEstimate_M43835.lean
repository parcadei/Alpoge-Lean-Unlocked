import P.FieldRangeLeOfRatiosGenerate_M97992
import P.ExplicitInequalities_M50284
import P.ExistsFactorialUnitThreshold_M26471
import P.ValuationBoundOfDerivationStability_M97140
import P.TendstoOfFlatValuationTransfer_M00576
import P.AlgebraicIndependentOfAdjoinEqTop_M20594

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
variable {n l p : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : transform_compatible n A} {x y Z Z' : complex_coordinate_condition n A} {S T U : Set (Fin l → ℤ)}
def _root_.PolynomialMethods.M.indexed_box_principle {P : ∀ {n l : ℕ}, WeightedLieBasis n l → ℕ → growth_subalgebra.IntegralLieBracketBasis l → Prop} (k : ℕ) (X : Prop) (_ : X = growth_subalgebra.box_parametrization_principle P) : Prop :=
  ∀ n l (H : WeightedLieBasis n l), growth_subalgebra.Std H → ∃ c ≤ k * ((scaled_mul_mem_filtration H.L ℤ).det.natAbs + 6), 0 < c ∧ ∀ Λ, P H c Λ
theorem prime_and_adic_estimate (s : growth_subalgebra.Std H) : ∃ c ≤ 1 * ((scaled_mul_mem_filtration H.L ℤ).det.natAbs + 6), 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p →
    (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → 3 < p ∧ ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → PairedRepresentationBounds H μ A := by
  refine ⟨(scaled_mul_mem_filtration H.L ℤ).det.natAbs + 6, by omega, by omega, fun p μ hp c w => ⟨by omega, fun A _ I _ m => ?_⟩⟩
  have u : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → IsUnit (z : A) := fun z z0 h => by
    obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d =>
      z0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d h)
    have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I m) (-a)
    have e' : (a * p + b * z : A) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) e
    exact isUnit_of_mul_isUnit_right (x := (b : A)) (by convert this using 1; linear_combination e')
  have d : ∀ (A : Type) [CommRing A], (scaled_mul_mem_filtration H.L A).det = (scaled_mul_mem_filtration H.L ℤ).det := fun A _ =>
    (((Int.castRingHom A).map_det _).trans (congrArg det (map_scaled_matrix _))).symm
  exact ⟨d A ▸ u _ (fun z => s.scaled_mul_mem_filtration (by rw [d, z, Int.cast_zero])) (by omega), by simpa using u 6 (by norm_num) (by omega), w⟩
end finite_scale_index.RankedValueSpace.BoundedLieFiltration
namespace finite_scale_index.SelfAdjointLieProjection
open Matrix Filter finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l m m' m'' p : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ Λ' : growth_subalgebra.IntegralLieBracketBasis l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : ScaledLaurentMonomialData n m R} {b : ScaledLaurentMonomialData n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : transform_compatible n A} {u : Fin m → A}
theorem indexed_box_interfield : PolynomialMethods.M.indexed_box_principle 1 ranked_value_intermediate_field_condition rfl := fun _ _ H s => (prime_and_adic_estimate s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h dyadic_quadratic_valuation_bound => by
  have o := local_condition_of_mem_1 ok
  refine ⟨o.exists_unique_self_adjoint_projection hp h dyadic_quadratic_valuation_bound, fun Y t => ?_⟩
  obtain ⟨evr_100, blm_100⟩ := o.projection_congruent_one hp h dyadic_quadratic_valuation_bound t
  have := h.2.2.1
  exact ⟨evr_100, fun i j => Ideal.mem_span_singleton.2 (blm_100 i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).exists_weighted_intertwiner h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) evr_100 (low (e ▸ blm_100)), fun _ _ => o.lie_projection_comp hp h dyadic_quadratic_valuation_bound t⟩⟩
theorem indexed_box_absolute_value : PolynomialMethods.M.indexed_box_principle 1 padic_intertwiner_criterion rfl := fun _ _ _ _ => ⟨1, by omega, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ h_loc_15063 fl _ _ _ _ _ _ h dyadic_quadratic_valuation_bound t =>
  (local_condition_of_mem_1 ok).projection_intertwines_base_change hp h dyadic_quadratic_valuation_bound t (local_condition_of_mem_1 h_loc_15063) fl⟩
theorem indexed_box_principle_one : PolynomialMethods.M.indexed_box_principle 1 ComplexMatrixHypotheses rfl := fun _ _ H s => (prime_and_adic_estimate s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa affine_lie_morphism_of_torsion_fixed => by
  have o := local_condition_of_mem_1 ok
  have h := bounded_matrix_comparison_of_odd_prime hp (by have := (g.2 p μ hp l w).1; omega) pa
  have dyadic_quadratic_valuation_bound := fun x : R →+* A => frobenius_lifts_congruent (x := x) affine_lie_morphism_of_torsion_fixed ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.exists_unique_self_adjoint_projection hp h (dyadic_quadratic_valuation_bound x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨evr_100, blm_100⟩ := o.projection_congruent_one hp h (dyadic_quadratic_valuation_bound x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).exists_weighted_intertwiner h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) evr_100 (low blm_100)
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := ok.wn
  refine ⟨⟨_, siegel_arithmetic_action_mul c1 (map_aeval_matrix shifted_commutator_sandwich_eq_zero x), by rw [mul_106, Matrix.map_mul, map_canonical_polynomial, ← mul_assoc, c2, mul_assoc]⟩, fun d => differential_transition_mul
    (o.derivation_compatibility_of_basis h.2.2.2.1 (differential_transform_identity ok) d) (o.differential_compatible_of_preserves_powers hp h (dyadic_quadratic_valuation_bound x) t (d.map_natCast p) (derivation_mem_prime_span_pow d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have dot_product_singleton_words : dist_le_of_observable_family_close _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.exists_unique_self_adjoint_projection hp h dot_product_singleton_words
  have z' := self_adjoint_lie_projection_map_1 φ (witt_lift_of_coordinate_congruence φ) z
  have t₃ := o.lie_projection_comp hp h dot_product_singleton_words t₂ (dyadic_quadratic_valuation_bound x') t₁
  rw [com_120, mul_assoc, ← o.projection_intertwines_base_change hp h z.1 z o (differential_transform_identity ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.exists_unique_self_adjoint_projection hp h t₃.1).unique t₃ (o.lie_projection_comp hp h (dyadic_quadratic_valuation_bound x) t z'.1 z')]⟩
theorem indexed_box_selector : PolynomialMethods.M.indexed_box_principle 1 is_admissible_selector rfl := fun _ _ H s => (prime_and_adic_estimate s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.translated_coordinate_estimate.elim fun e he => (local_condition_of_mem_1 ok).split_frame_matrix_comparison hp h G e he x, fun _ => G.exists_unique_bifiltration_parameter h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩
end finite_scale_index.SelfAdjointLieProjection
namespace finite_scale_index.SelfAdjointLieProjection
open Matrix Filter finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l m p : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  {t : Fin m → R} {η : R →+* S} {h : R} {M N : transform_compatible n A}
theorem ideal_ring_box_principle : PolynomialMethods.M.indexed_box_principle 1 integral_valuation_hypothesis rfl := fun _ _ H s => (prime_and_adic_estimate s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R S _ _ a b η o _ r k o' ⟨e, he⟩ r' weighted_projectors_mul_inverse group_action_of_lie_data fl => by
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
theorem dedekind_field_box_principle : PolynomialMethods.M.indexed_box_principle 1 small_integral_dedekind_field_condition rfl := fun _ _ H s => (prime_and_adic_estimate s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ => by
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
namespace finite_scale_index.SelfAdjointLieProjection
open Matrix Filter finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l m p : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {R S : Type} [CommRing R] [CommRing S] {η : R →+* S}
theorem exists_bounded_commuting_matrix_1 : PolynomialMethods.M.indexed_box_principle 2 intermediate_field_matrix_condition_4 rfl := fun _ _ H s => by
  obtain ⟨c, _, c0, g⟩ := prime_and_adic_estimate s
  obtain ⟨c', _, -, g'⟩ := indexed_box_principle_one _ _ H s
  refine ⟨c + c', by omega, by omega, fun Λ p μ hp l w m R S _ _ a b η o translated_coordinate_estimate r h permuted_coordinate_valuation_gap lc e => ?_⟩
  have o' := local_condition_of_mem_1 permuted_coordinate_valuation_gap
  have := o.pad.2
  have := o'.pad.2
  have := Fact.mk hp
  obtain ⟨projection_eq_of_bracket_eq_zero, G⟩ := g p μ hp (by omega) w
  replace G := G S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have p2 : p ≠ 2 := by omega
  have T := theta_law_of_regular_odd_prime hp p2 o.pad.1
  have T' := theta_law_of_regular_odd_prime hp p2 o'.pad.1
  obtain ⟨P, -, -, -, -, galois_valuation_estimate⟩ := integral_ideal_criterion_1 p m R a.t hp r
  obtain ⟨r', inj, -⟩ := galois_valuation_estimate S η h lc
  have pS := Ideal.mem_span_singleton_self (p : S)
  have hd : ∀ i f, b.d i (η f) = η (a.d i f) := fun i f => (o.value_direct_sum_ge_log_card pS (b.d i) f).trans (by simp [(e _).1, o'.dt])
  have hB : ∀ i, ad H.L S (b.A i) = (ad H.L R (a.A i)).map η := fun i => (congrArg _ (funext (e i).2).symm).trans (map_matrix_ad η _)
  have hj : ∀ u, o'.common_zero_iff_of_span_eq.exists_glued_residue_data u = (o.common_zero_iff_of_span_eq.exists_glued_residue_data u).map η := fun u => by
    induction u with
    | nil => exact (Matrix.map_one _ (map_zero η) (map_one η)).symm
    | cons i u ih =>
      rw [PeriodGrowthBounds.exists_glued_residue_data, PeriodGrowthBounds.exists_glued_residue_data, ih, Matrix.map_add _ (map_add η), Matrix.map_mul]
      exact congrArg₂ _ (Matrix.ext fun _ _ => hd _ _) (congrArg _ (hB i))
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := permuted_coordinate_valuation_gap.wn
  have pow_100 : ∀ E, 0 < E → ∀ j, o.common_zero_iff_of_span_eq.recursive_degree_bound_1 p j (8 * E + j / E) := fun E inverse_matrix_relations j I y u v =>
    (inv_product_pos_and_le_inv_mul_pow T' o'.common_zero_iff_of_span_eq o'.exists_unique_adic_variable_lift o'.dt (fun f => Ideal.mem_span_singleton.1 (permuted_coordinate_valuation_gap.pad.2 f)) (fun i => o'.value_direct_sum_ge_log_card pS (b.d i))
      (fun i => (permuted_coordinate_valuation_gap.flat i).trans (congrArg (· * b.G) (ad_linear_combination_map _))) (G' := k⁻¹ * bounded_bilinear_relation_complexity p H (-μ) S) (by
        have := G.exi_106.opposite_weight_product_eq_prime_sq_smul (p := p)
        rw [neg_neg] at this
        rw [mul_106, mul_assoc, ← mul_assoc _ _ k, this, smul_mul_assoc, one_mul, mul_smul_comm, nonsing_inv_mul _ (analytic_at_det_of_entries shifted_commutator_sandwich_eq_zero),
          ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]) E inverse_matrix_relations j I y u v).elim fun Q q => bounded_generated_family_transfer hp o'.pad.1 lc.2.2.1
      (Finset.prod_ne_zero_iff.2 fun i _ => (I i).factorial_ne_zero) (by rw [← q, hj, map_nsmul]; rfl)
  refine ⟨fun E inverse_matrix_relations => ⟨8 * E, fun I => ?_⟩, fun a1 a2 φ affine_lie_morphism_of_torsion_fixed => ?_⟩
  · choose Q q using pow_100 E inverse_matrix_relations _ I rfl
    exact ⟨of Q, o.residue_coordinate_eq _ ▸ Matrix.ext q⟩
  obtain ⟨φ', h_loc_24047, cm⟩ := exists_compatible_lift hp r' o.exists_unique_adic_variable_lift r'.exists_unique_adic_variable_lift affine_lie_morphism_of_torsion_fixed
  have valuation_le_of_map_le : ∀ f, φ' (η f) = η (φ f) := DFunLike.congr_fun cm
  obtain ⟨⟨G', h_loc_14024, -⟩, f2⟩ := g' Λ p μ hp (by omega) w m S b permuted_coordinate_valuation_gap S φ' (.id S) o'.pad h_loc_24047
  obtain ⟨wn, fl, -⟩ := f2 G' h_loc_14024
  replace fl : ∀ i, G'.map (b.d i) + G' * ad H.L S (b.A i) =
      ad H.L S (∑ j, b.d i (η (φ (a.t j))) • fun c => η.comp φ (a.A j c)) * G' := fun i => by
    have := fl (b.d i)
    simp only [differential_transform_compatible, RingHom.id_apply, o'.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    simpa only [RingHom.comp_apply, RingHom.id_apply, ← valuation_le_of_map_le, (e _).1, (e _).2] using this
  have : IsAddTorsionFree R := ⟨fun k z x y t => (T.aeval_mem_span_of_quotient_span k z).1 (by simpa only [nsmul_eq_mul] using t)⟩
  have option_equiv_left_rename_some : ∀ y, NaturalScalarFamilyCondition η y → algebraic_valuation_subring p η y := fun y ⟨_, q0, q⟩ =>
    valuation_denominator_estimate P o'.pad.1 lc.2.2.1 inj prime_power_separation.1 (lc.eval_ne_zero_iff_eventually P) lc.2.1 lc.2.2.2 q0 q
  have pd := bounded_matrix_comparison_of_odd_prime hp p2 o'.pad
  obtain ⟨-, _, f, gradient_eq_fderiv_sum, exists_common_period_mod_ideal⟩ := id r
  obtain ⟨_, _, -, al⟩ := quotient_is_noetherian_of_generators gradient_eq_fderiv_sum exists_common_period_mod_ideal
  have mem_of_compatible_ring_lift : ∀ i j, algebraic_valuation_subring p η (G' i j) := by
    obtain ⟨Y, y, rfl⟩ := h_loc_14024
    obtain ⟨v, evr_100, blm_100, -⟩ := o.commutator_of_weight_vector hp pd (x := η.comp φ) (x' := b.φ.comp η) (frobenius_lifts_congruent permuted_coordinate_valuation_gap.pad.2 affine_lie_morphism_of_torsion_fixed)
    simp only [RingHom.comp_apply, (e _).1] at evr_100
    rw [((o'.addition_formula_derivatives hp pd y.1 (u := -v) fun i => show φ' (b.t i) = b.φ (b.t i) + p * -v i by
      rw [evr_100, ← (e i).1, valuation_le_of_map_le]; ring).2 _).1 y, ← (exists_residue_specialization o.common_zero_iff_of_span_eq o'.common_zero_iff_of_span_eq o.dt hd hB _ _ _).2,
      show ((RingHom.id S).comp b.φ).comp η = _ from blm_100.symm]
    exact odd_prime_matrix_lift hp p2 P (bounded_comparison_of_total_degree hp pd) rfl (fun _ _ => mem_pp_iff.1) o.common_zero_iff_of_span_eq φ (fun i => algebraic_valuation_subring.hol_100 P o'.pad.1 lc.2.2.1 (evr_100 i ▸ option_equiv_left_rename_some _ (a1 i)))
      fun i j => option_equiv_left_rename_some _ (a2 i j)
  choose G₀ hG using exists_ring_hom_extension_of_integral_2 hp o'.pad.1 lc.2.2.1 P dist_le_of_observable_family_close.T.mem_base_of_mem_dvr_localizations al (lc.eval_ne_zero_iff_eventually P) lc.2.1 lc.2.2.2 mem_of_compatible_ring_lift (exists_open_root_multiplicity_bound T T' o.common_zero_iff_of_span_eq o'.common_zero_iff_of_span_eq o.exists_unique_adic_variable_lift r'.exists_unique_adic_variable_lift o.dt
    hd hB (fun f => Ideal.mem_span_singleton.1 (affine_lie_morphism_of_torsion_fixed f)) (fun i => o.value_direct_sum_ge_log_card (Ideal.mem_span_singleton_self _) (a.d i))
    (fun i => (fl i).trans (congrArg (· * G') (ad_linear_combination_map _))) pow_100)
  obtain rfl : (of G₀).map η = G' := Matrix.ext hG
  refine ⟨of G₀, φ', ⟨⟨o.pad, affine_lie_morphism_of_torsion_fixed⟩, o.exists_unique_adic_variable_lift, o.dt, o.sub, o.is_algebraic_of_forall_valuation_subrings, translated_coordinate_estimate, fun i => Matrix.map_injective inj ?_,
    differential_family_bound_of_map G o'.pad.1 lc.2.2.1 inj wn⟩, h_loc_24047, cm, h_loc_14024⟩
  beta_reduce
  rw [Matrix.map_add _ (map_add η), Matrix.map_mul, Matrix.map_mul, ← hB, ← map_matrix_ad]
  refine Eq.trans (congrArg (· + _) (Matrix.ext fun _ _ => (hd _ _).symm)) ((fl i).trans ?_)
  congr 2; ext; simp [hd]
end finite_scale_index.SelfAdjointLieProjection
namespace finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
open Matrix BoundedLieFiltration Filter
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l m m' p : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : ScaledLaurentMonomialData n m R} {a' : ScaledLaurentMonomialData n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : transform_compatible n A} {π : A}
theorem uniform_adic_lifting : PolynomialMethods.M.indexed_box_principle 4 (uniform_paired_coordinate_condition fun p _ _ H μ Λ _ => PrimeAdicLiftingHypotheses p H μ Λ) rfl := fun n l H s => by
  obtain ⟨c0, _, p0, h0⟩ := prime_and_adic_estimate s
  obtain ⟨c1, _, -, h1⟩ := SelfAdjointLieProjection.indexed_box_interfield n l H s
  obtain ⟨c2, _, -, h2⟩ := SelfAdjointLieProjection.indexed_box_absolute_value n l H s
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, _, -, h3⟩ := SelfAdjointLieProjection.indexed_box_selector n l H s
  exact ⟨c0 + c1 + c2 + curve_point_vanishing_of_fiber_hypotheses, by omega, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩
end finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
namespace finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
open Matrix BoundedLieFiltration IsLocalRing
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
theorem exists_bounded_analytic_chart {ℱ : ℕ → ℕ} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) {n l R₀ : ℕ} {H : WeightedLieBasis n l} (σ : growth_subalgebra.Std H) (B : PolynomialMethods.ContainsSpecialLinear_1 R₀) (s₀ : PolynomialMethods.growth_subalgebra.Sc R₀ H.L) :
    ∃ c ≤ 2 * ℱ R₀, BoundedAnalyticChart H c := by
  obtain ⟨c, _, -, h⟩ := PolynomialMethods.growth_subalgebra.exists_factorial_unit_threshold (σ := σ) (s := s₀) (h := PolynomialMethods.growth_subalgebra.lower_bound_of_contains_special_linear B)
  have := PolynomialMethods.growth_subalgebra.graded_bound_of_small_index (k := 3) pol_113 B
  obtain ⟨c', _, -, h'⟩ := (PolynomialMethods.growth_subalgebra.uniform_bound_of_galois_measure pol_113).aut n l H σ R₀ B s₀
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have transform_polynomial_pair : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → growth_subalgebra.AffineRelationSystem c' (⊤ : Subring R) := fun u =>
    (transform_polynomial_pair u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : transform_compatible n R}, IsUnit ((c + c').factorial : R) → g ∈ growth_subalgebra.G H Λ ⊤ →
      valuation_transform_condition H Λ g ∧ g⁻¹ ∈ growth_subalgebra.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.product_automorphism_of_fixed_vectors m, fun i j z => by_contra fun k => z (growth_subalgebra.binary_lie_comparison_property.mem_homogeneous_monomial_circuit_1 m i j k)⟩,
    ((h _ u).1.exists_right_inverse_mem m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', by omega, fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (analytic_at_det_of_entries a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((eval_fixed_of_mem a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (map_aeval_matrix a τ).1
  rw [growth_subalgebra.canonical_order_change_frame (h _ u').1.two] at q'
  rw [growth_subalgebra.canonical_order_change_frame t] at q
  obtain ⟨δ, ⟨d1, k, shifted_commutator_sandwich_eq_zero, mul_106⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩, -⟩ := (q 1).1 (one_action_witt_lift (Λ := ⊤)).1
  have mp : ∀ {δ : transform_compatible n ℤ} {g k : transform_compatible n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, growth_subalgebra.map_matrix_mem_top τ t shifted_commutator_sandwich_eq_zero, mp mul_106⟩ ⟨d2, _, mul_mem (growth_subalgebra.map_matrix_mem_top τ t ad_mul_vec_eq_inclusion_mul_ad_mul_projection) m, by
    rw [← mul_assoc, ← mp scaled_product_le_scaled_sq, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from smul_cancel_of_regular (transform_polynomial_pair u).isRegular (by
    rw [mul_106, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, scaled_product_le_scaled_sq, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (a1 u ad_mul_vec_eq_inclusion_mul_ad_mul_projection).1)])]
  exact mul_mem (a1 u ad_mul_vec_eq_inclusion_mul_ad_mul_projection).2 shifted_commutator_sandwich_eq_zero
end finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
namespace finite_scale_index.observable_filtration_of_binary_height_bound
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.RankedValueSpace.K finite_scale_index.RankedValueSpace.A finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p d : ℕ} {α β : transform_compatible D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' : complex_coordinate_condition D.n ℝ} {u : ℕ → transform_compatible D.n ℤ}
theorem nondegenerate_evaluation_frame {ℱ : ℕ → ℕ} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) : PolynomialMethods.growth_subalgebra.Non_101 (fun R => 2 * ℱ R + 1) growth_group_specialization_invariance rfl := fun _ _ H s R₀ B s₀ =>
  (exists_bounded_analytic_chart pol_113 s B s₀).elim fun c ⟨b₀, g⟩ => ⟨c + 1, Nat.succ_le_succ b₀, c.succ_pos, fun _ R k k' _ _ _ _ x x' a u h => by
  replace u : IsUnit (c.factorial : R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial c.le_succ)) u
  have key : ∀ (k : Type) [Field k] (x : R →+* k), a.map x ∈ growth_subalgebra.G H ⊤ ⊤ ↔ a.map (algebraMap R (FractionRing R)) ∈ growth_subalgebra.G H ⊤ ⊤ :=
    fun k _ x => by
      have := RingHom.ker_isPrime x
      let L := Localization.AtPrime (RingHom.ker x)
      have u' : IsUnit (c.factorial : L) := map_natCast (algebraMap R L) _ ▸ u.map _
      have t : ∀ (k : Type) [Field k] (z : R →+* k), (∀ s : (RingHom.ker x).primeCompl, IsUnit (z s)) →
          (a.map z ∈ growth_subalgebra.G H ⊤ ⊤ ↔ a.map (algebraMap R L) ∈ growth_subalgebra.G H ⊤ ⊤) := fun k _ z i => by
        rw [← IsLocalization.lift_comp (S := L) i]
        exact ⟨g.desc (IsLocalization.lift i) u' (map_aeval_matrix (Λ := ⊤) ⟨h, fun _ _ _ => trivial⟩ (algebraMap R L)),
          growth_subalgebra.map_matrix_mem_top (IsLocalization.lift i) (g.two u')⟩
      exact (t k x fun s => Ne.isUnit s.2).trans (t _ _ fun s => Ne.isUnit ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2
        (ne_zero_of_map (f := x) s.2))).symm
  exact fun m => (key k' x').2 ((key k x).1 m)⟩
end finite_scale_index.observable_filtration_of_binary_height_bound

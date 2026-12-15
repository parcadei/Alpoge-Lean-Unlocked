import P.AlgebraicIndependentOfAdjoinEqTop_M14407
import P.SingletonHeightPrimeSetCondition_M13236

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
open Matrix BoundedLieFiltration K A MvPowerSeries
open integral_matrix_polynomial_bound (AnalyticLocalSection)
section
variable {n l p : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {G G' G'' k k' : transform_compatible n A}
theorem comparison_trans (h : com_120 φ G G' k) (h' : com_120 φ G' G'' k') : com_120 φ G G'' (k' * k) := by
  rw [com_120, ← mul_assoc, h', mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem relation_inv (h : com_120 φ G G' k) (u : IsUnit k.det) : com_120 φ G' G k⁻¹ := by
  rw [com_120, ← mul_nonsing_inv_cancel_right _ G' u, h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u,
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem adjoin_range_comp_eq_top {Λ} {S : Subring A} (h : k ∈ growth_subalgebra.G H Λ S) : k ∈ growth_subalgebra.G H ⊤ ⊤ := (sup_le (growth_subalgebra.cubic_splitting_bound fun ν _ _ _ => growth_subalgebra.mem_group_of_mem_torus
  (growth_subalgebra.unit_image_mem ν trivial trivial)) (growth_subalgebra.root_submonoid_le fun _ a _ _ _ => growth_subalgebra.root_element_mem_1 (Λ := ⊤) (A := ⊤) a trivial trivial) : growth_subalgebra.T H S ⊔ growth_subalgebra.U H S Λ ≤ growth_subalgebra.G H ⊤ ⊤) h
theorem bilinear_complexity_mul_eq_prime_smul (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {ϖ : Aˣ} (h : ϖ.1 = p) : H.exists_uniform_valuation_bound_of_is_algebraic μ ϖ * bounded_bilinear_relation_complexity p H μ A = (p : A) • 1 ∧
    bounded_bilinear_relation_complexity p H μ A * H.exists_uniform_valuation_bound_of_is_algebraic μ ϖ = (p : A) • 1 := by
  rw [bounded_bilinear_relation_complexity, multivariate_polynomial_analytic_hypothesis.WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, (commute_diagonal _ _).eq, and_self, diagonal_mul_diagonal, smul_one_eq_diagonal]
  refine congrArg _ (funext fun i => ?_)
  rw [← h, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add,
    Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (w i)).2), sub_add_cancel, _root_.zpow_one]
theorem bounded_polynomial_projection {R : Type} [CommRing R] (h : comm_ring_condition p R) (f : Lift p φ) (s : Function.Surjective φ) (ι : A →+* R) (d : DualDerivationBasis R) (x : A) :
    d (ι x) = 0 := eq_zero_of_forall_pow_dvd h.2 fun k => by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    obtain ⟨x, rfl⟩ := s x
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (f x)
    rw [eq_add_of_sub_eq hy, map_add, map_mul, map_pow, map_natCast, map_add, ← nsmul_eq_mul, map_nsmul, Derivation.leibniz_pow,
      ← nsmul_add, nsmul_eq_mul, pow_succ']
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (add_mem (ih y) (Ideal.mul_mem_left _ _ (ih x)))
theorem adjoin_eq_top_of_cover {Λ} (h : valuation_transform_condition H Λ k) : valuation_transform_condition H ⊤ k := ⟨h.1, fun _ _ _ => trivial⟩
end
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {P Q : WittCoordinateLift e} {η : transform_compatible D.n (EventuallyRingHom p)} {Λ : growth_subalgebra.IntegralLieBracketBasis e.l}
  {c c' : AnalyticLocalSection e.w C e.s 3} {h h' b b' g : transform_compatible e.s.N e.K} {k k' : transform_compatible e.s.N ℂ} {G G' j : transform_compatible e.s.N e.W} {Y : transform_compatible e.s.N e.w.V}
variable (e) in
abbrev arithmetic_analytic_parametrization_base_change : transform_compatible e.s.N e.K →+* transform_compatible e.s.N ℂ := e.K.subtype.mapMatrix
variable (e) in
abbrev bounded_weighted_family_estimate : transform_compatible e.s.N e.W →+* transform_compatible e.s.N e.K := e.W.subtype.mapMatrix
variable (e) in
abbrev is_term_fintype_sum : transform_compatible e.s.N e.K →+* transform_compatible e.s.N e.K := (e.σ : e.K →+* e.K).mapMatrix
theorem matrix_base_change_injective : Function.Injective (arithmetic_analytic_parametrization_base_change e) := Matrix.map_injective Subtype.val_injective
theorem rational_matrix_condition_of_etale_solutions {x x'} (r : CompatibleValuationFamily P Q) (u : EtaleSolution P c x (k * commuting_span_involution_bound e Y)) (v : EtaleSolution Q c x' k) (t : T e.toLoc (exi_103 c) x x' Y) : rational_matrix_point_condition P Q :=
  let ⟨π, s, y⟩ := t; ⟨r, c, x, x', k, _, π, Y, u, v, s, y⟩
theorem exists_compatible_etale_solution (n : rational_matrix_point_condition P Q) : ∃ c x x' k Y, EtaleSolution P c x (k * commuting_span_involution_bound e Y) ∧ EtaleSolution Q c x' k ∧ T e.toLoc (exi_103 c) x x' Y :=
  let ⟨_, c, x, x', k, _, π, Y, u, v, s, y⟩ := n; ⟨c, x, x', k, Y, u, v, π, s, self_adjoint_projection_replace y _ _⟩
theorem etale_solution_mul {x} (u : EtaleSolution P c x k) (g) : EtaleSolution (P.exists_fraction_of_adjoin_eq g) c x (arithmetic_analytic_parametrization_base_change e g * k) :=
  let ⟨_, _, _, w, k, o⟩ := exists_data_of_etale_solution u; etale_solution_of_power_series u.1 (by rw [Matrix.mul_assoc]; exact monic_plane_model_of_generators w g) k o
theorem exists_proportional_evaluation_1 (r : CompatibleValuationFamily P Q) (g) : CompatibleValuationFamily P (Q.exists_fraction_of_adjoin_eq g) ∧ CompatibleValuationFamily (P.exists_fraction_of_adjoin_eq g) (Q.exists_fraction_of_adjoin_eq g) :=
  let ⟨P', Q', u, v, w⟩ := r; ⟨⟨P', Q'.exists_fraction_of_adjoin_eq g, u, monic_plane_model_of_generators v g, w⟩, P'.exists_fraction_of_adjoin_eq g, Q'.exists_fraction_of_adjoin_eq g, monic_plane_model_of_generators u g, monic_plane_model_of_generators v g, w⟩
theorem residue_map_eq_of_prime {S : WittCoordinateLift e} (r : CompatibleValuationFamily P Q) (u : Eq Q S) : CompatibleValuationFamily P S := let ⟨P', Q', s, v, w⟩ := r; ⟨P', Q', s, eq_trans_1 (equivalence_symm u) v, w⟩
theorem rational_point_congr {S : WittCoordinateLift e} (n : rational_matrix_point_condition P Q) (u : Eq Q S) : rational_matrix_point_condition P S :=
  let ⟨_, _, _, _, _, a, b, t⟩ := exists_compatible_etale_solution n; rational_matrix_condition_of_etale_solutions (residue_map_eq_of_prime n.1 u) a (etale_solution_reindex_iff b u) t
theorem homogeneous_relations_change_basis (q : b * is_term_fintype_sum e h * bounded_weighted_family_estimate e G = (p : e.K) • h) (u : com_120 e.valuation_ring_endomorphism G' G j) :
    b * is_term_fintype_sum e (h * bounded_weighted_family_estimate e j) * bounded_weighted_family_estimate e G' = (p : e.K) • (h * bounded_weighted_family_estimate e j) := by
  rw [map_mul, ← smul_mul_assoc, ← q, mul_assoc _ (bounded_weighted_family_estimate e G), ← map_mul (bounded_weighted_family_estimate e), u, map_mul, ← mul_assoc, ← mul_assoc]
  rfl
theorem is_regular_prime_cast : IsRegular (p : e.K) := e.hϖ ▸ e.ϖ.isUnit.isRegular
variable (P h b c G) in
def coordinate_product_multilinear (x : c.R →+* e.W) : Prop := h ∈ growth_subalgebra.G e.H ⊤ ⊤ ∧ EtaleSolution P c (e.ι.comp x) (arithmetic_analytic_parametrization_base_change e h) ∧ ControlledFiberMap p e.H (exi_103 c) e.valuation_ring_endomorphism x G ∧
  b * is_term_fintype_sum e h * bounded_weighted_family_estimate e G = (p : e.K) • h
theorem coordinate_product_multilinear.mk {x} (m : coordinate_product_multilinear P c h b G x) : CompatibleLevelCorrespondences P h b := ⟨m.1, c, x, m.2.1, _, G, affine_lie_morphism_of_torsion_fixed m.2.1.1, m.2.2⟩

variable (E : AdicFiberLiftingHypotheses e)
include E
theorem AdicFiberLiftingHypotheses.monodromy_sup (m : CompatibleLevelCorrespondences P h b) : ∃ c G x, coordinate_product_multilinear P c h b G x :=
  let ⟨u, c, x, a, _, G, f, v, w⟩ := m; ⟨c, G, x, u, a, (E.algebraic_independent_of_adjoin_eq_top a.1 f).1 v, w⟩
theorem AdicFiberLiftingHypotheses.algebraic_adjoin_of_dimension_gap {R : Type} [CommRing R] (τ : e.W →+* R) {g : transform_compatible e.s.N R} (m : g ∈ growth_subalgebra.G e.H Λ ⊤) : valuation_transform_condition e.H Λ g ∧ g⁻¹ ∈ growth_subalgebra.G e.H Λ ⊤ ∧
    ∀ {S : Type} [CommRing S] (φ : R →+* S), φ.mapMatrix g ∈ growth_subalgebra.G e.H Λ ⊤ :=
  let ⟨_, a, u⟩ := E.G; have u := map_natCast τ _ ▸ u.map τ
  ⟨(a.aut u m).1, (a.aut u m).2, fun φ => growth_subalgebra.map_matrix_mem_top φ (a.two u) m⟩
theorem AdicFiberLiftingHypotheses.exists_simultaneous_valuation_decomposition : g ∈ growth_subalgebra.G e.H Λ e.W.toSubring ↔ ∃ j ∈ growth_subalgebra.G e.H Λ ⊤, bounded_weighted_family_estimate e j = g :=
  let ⟨_, a, u⟩ := E.G; (growth_subalgebra.exists_unit_lifting_transform (H := e.H) e.W.toSubring (a.two (R := e.W) u) Λ).symm ▸ Iff.rfl
theorem AdicFiberLiftingHypotheses.bounded_generated_family_transfer (a : valuation_transform_condition e.H ⊤ j) (m : arithmetic_analytic_parametrization_base_change e (bounded_weighted_family_estimate e j) ∈ growth_subalgebra.G e.H ⊤ ⊤) : j ∈ growth_subalgebra.G e.H ⊤ ⊤ :=
  let ⟨_, b, u⟩ := E.G; b.desc (e.K.subtype.comp e.W.subtype) u a m
theorem AdicFiberLiftingHypotheses.mab_100 {x x' : c.R →+* e.W} (m : c ∈ e.𝒜 3) (y : SelfAdjointLieProjection e.H (exi_103 c) (Ideal.span {(p : e.W)}) x x' j) : j ∈ growth_subalgebra.G e.H ⊤ ⊤ :=
  let ⟨_, b, u⟩ := E.G; let ⟨s, t, _⟩ := ((E.K ⊤).ty _ _ _ (projective_chart_valuation_estimate m) _ _ _ _ _ E.deriv_eval_eq_sum_linear_coeff_mul_deriv y.1).2 j y; b.mab_100 u s (E.homogeneous_relation_matrix ▸ t)
theorem AdicFiberLiftingHypotheses.commuting_span_inverse_identity {R : Type} [CommRing R] {m} {a : ScaledLaurentMonomialData e.s.N m R} (o : a.AffineRelationSystem p e.H e.μ Λ) {x x'} (t : T e.toLoc a x x' Y) :
    k * commuting_span_involution_bound e Y⁻¹ * commuting_span_involution_bound e Y = k ∧ k * commuting_span_involution_bound e Y * commuting_span_involution_bound e Y⁻¹ = k := by
  have u := analytic_at_det_of_entries (t.algebraic_adjoin_of_dimension_gap E.v (E.K Λ) o).1
  simp only [mul_assoc, ← map_mul, nonsing_inv_mul _ u, mul_nonsing_inv _ u, map_one, mul_one, and_self]
theorem AdicFiberLiftingHypotheses.aeval_preserves_congruence {u} (n : rational_matrix_point_condition P Q) (v : EtaleSolution (Q.exists_congruent_factor η) c' u k) : ∃ u' Y, EtaleSolution (P.exists_congruent_factor η) c' u' (k * commuting_span_involution_bound e Y) ∧ T e.toLoc (exi_103 c') u' u Y := by
  obtain ⟨c, x, x', h, Y, a, a', t⟩ := exists_compatible_etale_solution n
  obtain ⟨M, f, m, z, φ, φ', Γ, Γ', α, o, o', rfl, rfl, q, r⟩ := E.exists_integral_commutator_expansion a' v
  obtain ⟨z', Z, rfl, s, bracket_quadratic_form_le⟩ := t.up E.v (E.K ⊤) (projective_chart_valuation_estimate m) o.nonarchimedean_sum_le_one_mul o.ul
  obtain ⟨Y', s', definable_formula_exists_arrays⟩ := s.exists_prime_le_of_derivative_det_not_mem E.v (E.K ⊤) (projective_chart_valuation_estimate v.1) o'.nonarchimedean_sum_le_one_mul
  exact ⟨_, Y', r P z' _ _ n.1 ((valuation_sub_lt_one_iff.1 s.weight_lt_of_boundary_bound).bounded_correspondence_of_common_source IsBoundedIndependentPresentation.exists_root_reflection_matrix) a (by
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, bracket_quadratic_form_le, definable_formula_exists_arrays, map_mul, map_mul, ← mul_assoc, q, mul_assoc]), s'⟩
theorem AdicFiberLiftingHypotheses.exists_uniform_rank_threshold {u} (n : rational_matrix_point_condition P Q) (v : EtaleSolution Q c' u k) : ∃ u' Y, EtaleSolution P c' u' (k * commuting_span_involution_bound e Y) ∧ T e.toLoc (exi_103 c') u' u Y :=
  val_151 P ▸ E.aeval_preserves_congruence n ((val_151 Q).symm ▸ v)
theorem AdicFiberLiftingHypotheses.trans {S : WittCoordinateLift e} (n : rational_matrix_point_condition P Q) (n' : rational_matrix_point_condition Q S) : rational_matrix_point_condition P S :=
  let ⟨_, _, _, _, _, a, b, t⟩ := exists_compatible_etale_solution n'; let ⟨_, _, a', t'⟩ := E.exists_uniform_rank_threshold n a
  rational_matrix_condition_of_etale_solutions (combine_submodule_power_bounds E.binary_cubic_covariant_holds n.1 n'.1) (by rwa [map_mul, ← mul_assoc]) b (t'.trans E.v (E.K ⊤) (projective_chart_valuation_estimate a.1) t)
theorem AdicFiberLiftingHypotheses.etale_multiplicity_eq_mul {x x'} (n : rational_matrix_point_condition P Q) (u : EtaleSolution P c x k) (v : EtaleSolution Q c x' k') (t : T e.toLoc (exi_103 c) x x' Y) : k = k' * commuting_span_involution_bound e Y := by
  obtain ⟨z, Z, a, s⟩ := E.exists_uniform_rank_threshold n v
  obtain ⟨rfl, rfl⟩ := E.etale_solution_reindex_iff u a (((valuation_sub_lt_one_iff.1 t.weight_lt_of_boundary_bound).bounded_correspondence_of_common_source IsBoundedIndependentPresentation.exists_root_reflection_matrix).bounded_correspondence_of_common_source ((valuation_sub_lt_one_iff.1 s.weight_lt_of_boundary_bound).bounded_correspondence_of_common_source IsBoundedIndependentPresentation.exists_root_reflection_matrix))
  rw [s.lift_unique_of_jacobian E.v (E.K ⊤) (projective_chart_valuation_estimate v.1) t]
theorem AdicFiberLiftingHypotheses.multilinear_product_transform {x u} (m : coordinate_product_multilinear P c h b G x) (i : η ∈ e.eventual_transform_set) (v : EtaleSolution (P.exists_congruent_factor η) c' u k) :
    ∃ x' j G', u = e.ι.comp x' ∧ j ∈ growth_subalgebra.G e.H ⊤ ⊤ ∧ coordinate_product_multilinear (P.exists_congruent_factor η) c' (h * bounded_weighted_family_estimate e j) b G' x' := by
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := m
  obtain ⟨k₁, shifted_commutator_sandwich_eq_zero, -, mul_106⟩ := (E.hk P c _ _ dot_product_singleton_words η i).2 _ _ _ v
  obtain ⟨M, f, m, z, φ, φ', Γ, Γ', α, o, o', s, rfl, q, -⟩ := E.exists_integral_commutator_expansion dot_product_singleton_words v
  obtain ⟨w, rfl, rfl⟩ := E.exists_lift_of_comp m dot_product_singleton_words.1 o s
  obtain ⟨F, f1, -⟩ := (E.fb _ f m w).1
  obtain ⟨G', f2, -⟩ := (E.fb _ c' v.1 (w.comp φ')).1
  have a := map_aeval_matrix o'.aut w
  obtain rfl : k = arithmetic_analytic_parametrization_base_change e (h * bounded_weighted_family_estimate e (Γ.map w * (Γ'.map w)⁻¹)) := by
    rw [map_mul, map_mul, map_mul, ← mul_assoc, show arithmetic_analytic_parametrization_base_change e h * arithmetic_analytic_parametrization_base_change e (bounded_weighted_family_estimate e (Γ.map w)) = k * arithmetic_analytic_parametrization_base_change e (bounded_weighted_family_estimate e (Γ'.map w)) from q, mul_assoc,
      ← map_mul, ← map_mul, mul_nonsing_inv _ (analytic_at_det_of_entries a), map_one, map_one, mul_one]
  rw [map_mul, mul_assoc] at mul_106
  have j := E.bounded_generated_family_transfer (siegel_arithmetic_action_mul (map_aeval_matrix o.aut w) (eval_fixed_of_mem a)) (inv_eq_left_inv (((E.algebraic_adjoin_of_dimension_gap e.W.subtype m1).1.1.1.map (arithmetic_analytic_parametrization_base_change e)).mul_left_cancel
    (mul_106.symm.trans (mul_one _).symm)) ▸ (E.algebraic_adjoin_of_dimension_gap (e.K.subtype.comp e.W.subtype) (adjoin_range_comp_eq_top shifted_commutator_sandwich_eq_zero)).2.1)
  exact ⟨_, _, G', rfl, j, mul_mem m1 ((E.algebraic_adjoin_of_dimension_gap (.id _) j).2.2 _), v, f2,
    homogeneous_relations_change_basis number_field_polynomial_data_2 (comparison_trans (relation_inv (o'.fb w F G' f1 f2) (analytic_at_det_of_entries a)) (o.fb w F G f1 ad_cube_apply_eq_ad_apply))⟩
theorem AdicFiberLiftingHypotheses.exists_group_factorization {x} (m : coordinate_product_multilinear P c h b G x) : ∃ j ∈ growth_subalgebra.G e.H ⊤ ⊤, h⁻¹ * b * is_term_fintype_sum e h = bounded_weighted_family_estimate e j * e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ := by
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := m
  obtain ⟨g, a, q⟩ := ((E.fb _ c dot_product_singleton_words.1 x).2 G ad_cube_apply_eq_ad_apply).1
  obtain ⟨Y, y, q'⟩ := ad_cube_apply_eq_ad_apply
  obtain ⟨g₀, g1, g2⟩ := e.integral_matrix_bound_data.inr 3 c dot_product_singleton_words.1 _ (e.ι.comp x) (affine_lie_morphism_of_torsion_fixed dot_product_singleton_words.1)
  obtain ⟨d1, d2⟩ := bilinear_complexity_mul_eq_prime_smul (finsupp_weight_bound e.toHomogeneousMonomialCircuit) e.hϖ
  have bracket_quadratic_form_le : bounded_weighted_family_estimate e G = bounded_bilinear_relation_complexity p e.H e.μ e.K * bounded_weighted_family_estimate e g := by rw [q, map_mul, ← map_canonical_polynomial e.W.subtype]; rfl
  have : arithmetic_analytic_parametrization_base_change e (bounded_weighted_family_estimate e g) = arithmetic_analytic_parametrization_base_change e (e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ * bounded_weighted_family_estimate e Y) * g₀ := smul_cancel_of_regular (.of_ne_zero (Nat.cast_ne_zero.2 (prod_vars_is_homogeneous (p := p)).ne_zero)) (by
    rw [← mul_smul_comm, ← g2, show (p : ℂ) • arithmetic_analytic_parametrization_base_change e (bounded_weighted_family_estimate e g) = arithmetic_analytic_parametrization_base_change e ((p : e.K) • bounded_weighted_family_estimate e g) from rfl, ← smul_one_mul, ← d1, mul_assoc,
      ← bracket_quadratic_form_le, q', map_mul (bounded_weighted_family_estimate e), ← mul_assoc, map_mul]
    rfl)
  have j := E.bounded_generated_family_transfer a (this ▸ mul_mem ((E.algebraic_adjoin_of_dimension_gap e.W.subtype (mul_mem (growth_subalgebra.mem_group_of_mem_torus (growth_subalgebra.unit_image_mem _ trivial trivial))
    ((E.algebraic_adjoin_of_dimension_gap (.id _) (E.mab_100 dot_product_singleton_words.1 y)).2.2 _))).2.2 _) g1)
  refine ⟨_, (E.algebraic_adjoin_of_dimension_gap (.id _) j).2.1, smul_cancel_of_regular is_regular_prime_cast ?_⟩
  rw [← mul_smul_one, ← d2, ← mul_one (bounded_bilinear_relation_complexity _ _ _ _), ← map_one (bounded_weighted_family_estimate e), ← mul_nonsing_inv _ (analytic_at_det_of_entries a), map_mul, ← mul_assoc (bounded_bilinear_relation_complexity _ _ _ _),
    ← bracket_quadratic_form_le, mul_assoc (bounded_weighted_family_estimate e G), ← mul_assoc, mul_assoc h⁻¹, mul_assoc h⁻¹, number_field_polynomial_data_2, mul_smul_comm,
    nonsing_inv_mul _ (analytic_at_det_of_entries (E.algebraic_adjoin_of_dimension_gap e.W.subtype m1).1), smul_one_mul]
theorem AdicFiberLiftingHypotheses.adjoint_commutator_estimate {x x'} (m : coordinate_product_multilinear P c h b G x) (m' : coordinate_product_multilinear Q c' h' b' G' x') (r : CompatibleValuationFamily P Q) : ∃ z, ∃ j ∈ growth_subalgebra.G e.H ⊤ ⊤, ∃ F, ∃ Y ∈ growth_subalgebra.G e.H ⊤ ⊤,
    coordinate_product_multilinear Q c (h' * bounded_weighted_family_estimate e j) b' F z ∧ T e.toLoc (exi_103 c) (e.ι.comp x) (e.ι.comp z) (Y.map e.ι) ∧ com_120 e.valuation_ring_endomorphism G F Y := by
  obtain ⟨u, k, v, n⟩ := exists_independent_etale_solution E.binary_cubic_covariant_holds m.2.1 r m'.2.1
  obtain ⟨z, j, F, rfl, derivation_coordinate_eq_sum, w⟩ := E.multilinear_product_transform m' one_mem_eventual_transform_1 ((val_151 Q).symm ▸ v)
  obtain ⟨Y, y, -⟩ := ((E.K ⊤).ty _ _ _ (projective_chart_valuation_estimate v.1) _ _ _ _ _ E.deriv_eval_eq_sum_linear_coeff_mul_deriv (E.is_integral_quotient_of_prime_tests n)).1
  exact ⟨z, j, derivation_coordinate_eq_sum, F, Y, E.mab_100 v.1 y, val_151 Q ▸ w, E.t y, ((E.fb _ c v.1 x).2 G m.2.2.1).2 z F Y w.2.2.1 y⟩
theorem AdicFiberLiftingHypotheses.analytic_growth_of_local_bounds (m : h ∈ growth_subalgebra.G e.H ⊤ ⊤) (q : b * g = (p : e.K) • h) : IsUnit b ∧ IsUnit g :=
  have := (isUnit_iff_isUnit_det _).1 (q ▸ e.hϖ ▸ (E.algebraic_adjoin_of_dimension_gap e.W.subtype m).1.1.1.smul e.ϖ : IsUnit (b * g))
  by rwa [det_mul, IsUnit.mul_iff, ← isUnit_iff_isUnit_det, ← isUnit_iff_isUnit_det] at this

omit E
variable (ty : ranked_value_intermediate_field_condition) (nat : padic_intertwiner_criterion) (exists_congruent_lift_of_small_coordinates : is_admissible_selector) (fb : ComplexMatrixHypotheses) (weighted_projectors_mul_inverse : growth_subalgebra.zilber_pink_height_bound_13) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (red : valuation_reduction_principle)
include ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red
theorem integral_prime_property_1 : box_prime_integrality_condition := fun D C g s => (prime_bound_of_valuation_reduction ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red D C g s).imp fun _ h => ⟨h.1, fun p _ e q l => by
  have E := h.2 p e q l
  have K := E.K ⊤
  refine ⟨fun P Q n => ?_, fun P h b m => ?_⟩
  · obtain ⟨c, x, x', k, Y, u, v, t⟩ := exists_compatible_etale_solution n
    refine ⟨rational_matrix_condition_of_etale_solutions (compatible_valuation_family_symm E.binary_cubic_covariant_holds n.1) ((E.commuting_span_inverse_identity (projective_chart_valuation_estimate u.1) t).2.symm ▸ v) u (t.symm E.v K (projective_chart_valuation_estimate u.1)), fun S w => w.elim (E.trans n) (rational_point_congr n),
      fun η i => ?_, fun g => rational_matrix_condition_of_etale_solutions (exists_proportional_evaluation_1 n.1 g).2 (by rw [mul_assoc]; exact etale_solution_mul u g) (etale_solution_mul v g) t, fun c x h c' x' h' a a' i f => ?_⟩
    · obtain ⟨c', z, k', w⟩ := (E.hk Q c _ _ v η i).1
      obtain ⟨z', Z, w', t'⟩ := E.aeval_preserves_congruence n w
      exact rational_matrix_condition_of_etale_solutions (E.exists_residue_hom P Q n.1 η (eventual_transform_mem_fiber i)) w' w t'
    obtain ⟨z, Z, w, t'⟩ := E.exists_uniform_rank_threshold n a'
    obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := (E.hk P c _ _ a 1 one_mem_eventual_transform_1).2 _ _ _ ((val_151 P).symm ▸ w)
    have r : h⁻¹ * h' * (commuting_span_involution_bound e Z * j) = 1 := by
      rw [mul_assoc, ← mul_assoc h', ← tensor_valuation_bound, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 i)]
    have := ring_bifiltration_of_mul_right deriv_eq_sub_base_value (analytic_at_det_of_entries (E.algebraic_adjoin_of_dimension_gap (e.K.subtype.comp e.W.subtype) (adjoin_range_comp_eq_top derivation_coordinate_eq_sum)).1).isRegular
      (inv_eq_right_inv r ▸ exists_nonzero_product_inv_mem f (isUnit_det_of_right_inverse r))
    obtain ⟨rfl, rfl⟩ := t'.eq_of_coefficient_map_eq E.v K (projective_chart_valuation_estimate w.1) fun i j o => Subtype.ext (this i j o)
    rw [map_one, mul_one] at w
    exact eq_of_common_etale_solution E.binary_cubic_covariant_holds w n.1 a'
  obtain ⟨c, G, x, m⟩ := E.monodromy_sup m
  have u := m.2.1
  have o := projective_chart_valuation_estimate u.1
  have d := fun {g} (m : g ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring e.K)) => analytic_at_det_of_entries (E.algebraic_adjoin_of_dimension_gap e.W.subtype m).1
  refine ⟨rational_matrix_condition_of_etale_solutions ?_ (by rwa [map_one, mul_one]) u (.exists_root_reflection_matrix E.v K o _), (E.exists_group_factorization m).elim fun j w => ⟨_, E.exists_simultaneous_valuation_decomposition.2 ⟨j, w.1, rfl⟩, w.2⟩,
    fun η i => ?_, fun g i => coordinate_product_multilinear.mk (G := G) (x := x) ⟨mul_mem i m.1, by rw [map_mul]; exact etale_solution_mul u g, m.2.2.1, ?_⟩,
    fun Q h' b' m' => ?_, fun Z z n => ?_⟩
  · obtain ⟨y, a, F, w, k, o⟩ := exists_data_of_etale_solution u
    exact matrix_reduction_of_height_bounds (matrix_relation_of_eq w) (matrix_relation_of_eq w) k (local_pair_relation.exists_root_reflection_matrix (integral_condition_of_series_eval o))
  · obtain ⟨c', z, k', w⟩ := (E.hk P c _ _ u η i).1
    obtain ⟨z, j, F, -, derivation_coordinate_eq_sum, w⟩ := E.multilinear_product_transform m i w
    exact ⟨_, w.mk, _, E.exists_simultaneous_valuation_decomposition.2 ⟨j, derivation_coordinate_eq_sum, rfl⟩, rfl⟩
  · rw [map_mul, ← mul_assoc, show g.map e.σ = is_term_fintype_sum e g from rfl, nonsing_inv_mul_cancel_right _ _ (d ((E.algebraic_adjoin_of_dimension_gap e.W.subtype i).2.2 _)),
      mul_assoc g, mul_assoc g, m.2.2.2, mul_smul_comm]
  · obtain ⟨c', G', x', m'⟩ := E.monodromy_sup m'
    refine ⟨fun n => ?_, fun r => ?_⟩
    · obtain ⟨z, j, derivation_coordinate_eq_sum, F, Y, mixed_anticommutator_eq_scaled_delta, w, t, q⟩ := E.adjoint_commutator_estimate m m' n.1
      obtain rfl : h = h' * bounded_weighted_family_estimate e j * bounded_weighted_family_estimate e Y := matrix_base_change_injective ((E.etale_multiplicity_eq_mul n u w.2.1 t).trans (map_mul (arithmetic_analytic_parametrization_base_change e) _ (bounded_weighted_family_estimate e Y)).symm)
      have s := homogeneous_relations_change_basis w.2.2.2 q
      rw [mul_assoc b'] at s
      have i := E.algebraic_adjoin_of_dimension_gap (.id _) (mul_mem derivation_coordinate_eq_sum mixed_anticommutator_eq_scaled_delta)
      exact ⟨(E.analytic_growth_of_local_bounds m.1 s).2.mul_right_cancel ((mul_assoc _ _ _).symm.trans (m.2.2.2.trans s.symm)), _, E.exists_simultaneous_valuation_decomposition.2 ⟨_, i.2.1, rfl⟩, by
        rw [mul_assoc h', ← map_mul, mul_assoc, ← map_mul, mul_nonsing_inv _ (analytic_at_det_of_entries i.1), map_one, mul_one]⟩
    obtain ⟨z, j, derivation_coordinate_eq_sum, F, Y, mixed_anticommutator_eq_scaled_delta, w, t, -⟩ := E.adjoint_commutator_estimate m m' r
    have i := mul_mem w.1 ((E.algebraic_adjoin_of_dimension_gap (.id _) mixed_anticommutator_eq_scaled_delta).2.2 e.W.subtype)
    have s : ∀ g, arithmetic_analytic_parametrization_base_change e g * arithmetic_analytic_parametrization_base_change e (h' * bounded_weighted_family_estimate e j) * commuting_span_involution_bound e (Y.map e.ι) = arithmetic_analytic_parametrization_base_change e (g * (h' * bounded_weighted_family_estimate e j * bounded_weighted_family_estimate e Y)) := fun g => by
      rw [map_mul _ g, map_mul _ _ (bounded_weighted_family_estimate e Y), mul_assoc]; rfl
    exact ⟨_, ⟨mul_mem m.1 (E.algebraic_adjoin_of_dimension_gap e.W.subtype i).2.1, rational_matrix_condition_of_etale_solutions (exists_proportional_evaluation_1 r _).1 (by
      rwa [s, nonsing_inv_mul_cancel_right _ _ (d i)]) (etale_solution_mul w.2.1 _) t⟩, fun g n => by
        rw [matrix_base_change_injective ((E.etale_multiplicity_eq_mul n.2 u (etale_solution_mul w.2.1 g) t).trans (s g)), mul_nonsing_inv_cancel_right _ _ (d i)]⟩
  obtain ⟨x', Y, -, -, -, -, -, t, f⟩ := T.exists_congruent_lift_of_small_coordinates E.v K o (e.ι.comp x) z n
  obtain ⟨Q, r, v⟩ := exists_compatible_etale_solution_1 E.binary_cubic_covariant_holds u (valuation_sub_lt_one_iff.1 t.weight_lt_of_boundary_bound) (arithmetic_analytic_parametrization_base_change e h * commuting_span_involution_bound e Y⁻¹)
  refine ⟨Q, c, x', _, rational_matrix_condition_of_etale_solutions r ((E.commuting_span_inverse_identity o t).1.symm ▸ u) v t, v, ?_⟩
  rwa [show e.C h = arithmetic_analytic_parametrization_base_change e h * commuting_span_involution_bound e Y⁻¹ * commuting_span_involution_bound e Y from (E.commuting_span_inverse_identity o t).1.symm, mul_assoc _ (commuting_span_involution_bound e Y), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 (((E.algebraic_adjoin_of_dimension_gap e.W.subtype m.1).1.1.1.map (arithmetic_analytic_parametrization_base_change e)).mul ((eval_fixed_of_mem (t.algebraic_adjoin_of_dimension_gap E.v K o).1).1.1.map (commuting_span_involution_bound e))))]⟩

theorem scaled_ball_mean_le_integral (matrix_ideal_condition_holds_1 : paired_coordinate_frobenius_lift) (ideal_bound_of_congruent_lifts : matrix_ideal_hypothesis) : eliminant_differential_continuity_condition := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := prime_bound_of_valuation_reduction ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red D C g s
  obtain ⟨c2, -, h2⟩ := matrix_ideal_condition_holds_1 _ _ g.H g.hH.1
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, h3⟩ := ideal_bound_of_congruent_lifts _ _ g.H g.hH.1
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses, by omega, ?_⟩
  rintro p _ e rfl l Λ P h b _ m ⟨k, com_109, rfl⟩ i ⟨j, eventually_eq_of_equal_invariants, q⟩
  have E := h1 p e rfl (by omega)
  obtain ⟨c, G, x, m1, u, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := E.monodromy_sup m
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, rfl⟩ := E.exists_simultaneous_valuation_decomposition.1 com_109
  obtain ⟨j, derivation_coordinate_eq_sum, rfl⟩ := E.exists_simultaneous_valuation_decomposition.1 eventually_eq_of_equal_invariants
  have w := exists_bounded_degree_coefficients.2 p e.toLoc
  have ack_lower_bounds := (E.algebraic_adjoin_of_dimension_gap (.id _) shifted_commutator_sandwich_eq_zero).1
  have eval_tensor_polynomial := (E.algebraic_adjoin_of_dimension_gap (.id _) derivation_coordinate_eq_sum).1
  obtain ⟨n, a, o, exists_uniform_valuation_bound_of_is_algebraic, is_term_eval_section, symmetric_shear_conjugation⟩ := h2 Λ p _ prod_vars_is_homogeneous (by omega) (finsupp_weight_bound e.toHomogeneousMonomialCircuit) _ e.valuation_ring_endomorphism _ w.2.1 w.2.2.2.1 w.2.2.2.2.1 ⟨_, eval_fixed_of_mem eval_tensor_polynomial, rfl⟩
  have cm : com_120 e.valuation_ring_endomorphism (a.G.map constantCoeff) G k := Matrix.map_injective (f := e.W.subtype) Subtype.val_injective
    ((E.analytic_growth_of_local_bounds m1 number_field_polynomial_data_2).1.mul_left_cancel (show _ * bounded_weighted_family_estimate e _ = _ * bounded_weighted_family_estimate e _ by
      rw [symmetric_shear_conjugation, map_mul, ← mul_assoc, number_field_polynomial_data_2, map_mul, show bounded_weighted_family_estimate e (k.map e.valuation_ring_endomorphism) = is_term_fintype_sum e (bounded_weighted_family_estimate e k) from rfl, ← mul_assoc, mul_assoc b, ← map_mul,
        ← mul_nonsing_inv_cancel_left _ b (analytic_at_det_of_entries (E.algebraic_adjoin_of_dimension_gap e.W.subtype i).1), mul_assoc (h * bounded_weighted_family_estimate e k),
        show (h * bounded_weighted_family_estimate e k)⁻¹ * b * is_term_fintype_sum e (h * bounded_weighted_family_estimate e k) = _ from q, map_mul, show bounded_weighted_family_estimate e (bounded_bilinear_relation_complexity p e.H e.μ e.W) = _ from map_canonical_polynomial _,
        mul_assoc (h * bounded_weighted_family_estimate e k), mul_assoc (bounded_weighted_family_estimate e j), ← mul_assoc (e.H.exists_uniform_valuation_bound_of_is_algebraic _ _), (bilinear_complexity_mul_eq_prime_smul (finsupp_weight_bound e.toHomogeneousMonomialCircuit) e.hϖ).1, smul_one_mul, mul_smul_comm,
        ← map_mul, mul_nonsing_inv _ (analytic_at_det_of_entries eval_tensor_polynomial), map_one, mul_smul_one, smul_mul_assoc]))
  obtain ⟨⟨F, κ⟩, ⟨f1, f2, ⟨G₁, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩, Y, y, bracket_eq_zero_of_fixed⟩, -⟩ := h3 ⊤ p _ prod_vars_is_homogeneous (by omega) (finsupp_weight_bound e.toHomogeneousMonomialCircuit) _ _ _ (projective_chart_valuation_estimate u.1) _ n e.valuation_ring_endomorphism a.φ x G a.G k⁻¹ exists_uniform_valuation_bound_of_is_algebraic
    (E.homogeneous_relation_matrix ▸ inferInstance) ad_cube_apply_eq_ad_apply (o.wn.imp fun _ t => ⟨adjoin_eq_top_of_cover t.1, t.2⟩) (eval_fixed_of_mem ack_lower_bounds) (relation_inv cm (analytic_at_det_of_entries ack_lower_bounds))
  obtain ⟨Q, r, v⟩ := exists_compatible_etale_solution_1 E.binary_cubic_covariant_holds u (valuation_sub_lt_one_iff.1 (E.t y).weight_lt_of_boundary_bound) (arithmetic_analytic_parametrization_base_change e (h * bounded_weighted_family_estimate e k) * arithmetic_analytic_parametrization_base_change e (bounded_weighted_family_estimate e (κ.map constantCoeff)))
  exact ⟨⟨n, a, ⟨o, fun i => ⟨(is_term_eval_section i).1, exists_uniform_valuation_bound_of_is_algebraic.2.2.1 i⟩, exists_uniform_valuation_bound_of_is_algebraic.2.2.2⟩, c, F, κ, ⟨f1.1, f2, _, G₁, affine_lie_morphism_of_torsion_fixed u.1, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩, _, i, Q, rational_matrix_condition_of_etale_solutions r (by
    rwa [show commuting_span_involution_bound e (Y.map e.ι) = arithmetic_analytic_parametrization_base_change e (bounded_weighted_family_estimate e Y) from rfl, mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      show κ.map constantCoeff * Y = k⁻¹ from bracket_eq_zero_of_fixed, mul_assoc, ← map_mul, mul_nonsing_inv _ (analytic_at_det_of_entries ack_lower_bounds), map_one, mul_one]) v (E.t y), v⟩, rfl⟩

theorem matrix_condition_of_ring_condition (derivation_triple : ideal_condition_6) : frobenius_lift_bifiltration_condition := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := prime_bound_of_valuation_reduction ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red D C g s
  obtain ⟨c2, -, h2⟩ := derivation_triple _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ Q ⟨n, a, ⟨o, is_term_eval_section, pc⟩, c, F, κ, ⟨f1, f2, φ, G, f, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩, h, i, P, galois_valuation_estimate, u⟩ Z ρ z projective_line_zero_count r1 r2
  have E := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := exists_bounded_degree_coefficients.2 p e.toLoc
  have ack_lower_bounds : valuation_transform_condition e.H ⊤ κ := ⟨f1, fun _ _ _ => trivial⟩
  obtain ⟨ev, Y, π, I, st, valuation_bound_polynomial_eval, dyadic_quadratic_valuation_bound, t, fl⟩ := T.exists_congruent_lift_of_small_coordinates E.v K o (e.ι.comp constantCoeff) z fun i =>
    (pow_le_pow_left₀ (e.v.ν.nonneg _) (projective_line_zero_count i) _).trans_lt r2
  obtain ⟨Y', t', q⟩ := t.exists_prime_le_of_derivative_det_not_mem E.v (E.K ⊤) (projective_chart_valuation_estimate u.1) (η := F) (Γ := κ⁻¹) fun A _ => K.nat _ _ a o A _ _ _ ⊤ F _ (projective_chart_valuation_estimate u.1) fun i =>
    h2 Λ p _ prod_vars_is_homogeneous (by omega) (finsupp_weight_bound e.toHomogeneousMonomialCircuit) _ _ a o _ _ _ _ ⊤ n e.valuation_ring_endomorphism a.φ (.id _) F a.G G _ (affine_relations_of_lift e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (is_term_eval_section i).2, pc⟩ ⟨1, K.tendsto_of_flat_valuation_transfer o (exists_adic_divided_powers prod_vars_is_homogeneous E.binary_cubic_covariant_holds o.pad.1) a.φ, (one_mul _).symm⟩ map_ring_bifiltration_exp_mul_exp
      (relation_inv lie_bracket_matrix_intertwine (analytic_at_det_of_entries ack_lower_bounds)) _ (bounded_polynomial_projection o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 _ (a.d i))
  obtain ⟨U, r, v⟩ := exists_compatible_etale_solution_1 E.binary_cubic_covariant_holds u (valuation_sub_lt_one_iff.1 t'.weight_lt_of_boundary_bound) (arithmetic_analytic_parametrization_base_change e h * commuting_span_involution_bound e Y⁻¹ * commuting_span_involution_bound e (κ.map ev))
  have n' : rational_matrix_point_condition Q U := E.trans galois_valuation_estimate (rational_matrix_condition_of_etale_solutions r (by
    rw [map_weighted_eval_sum_iff (analytic_at_det_of_entries ack_lower_bounds), map_weighted_eval_sum_iff (analytic_at_det_of_entries ack_lower_bounds)] at q
    rwa [mul_assoc, ← map_mul, ← nonsing_inv_mul_cancel_right _ Y' (analytic_at_det_of_entries (map_aeval_matrix ack_lower_bounds (e.ι.comp constantCoeff))), q, ← mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix ack_lower_bounds ev)), map_mul, ← mul_assoc, (E.commuting_span_inverse_identity o t).1]) v t')
  obtain ⟨y, b, F', s, analytic_growth_bound_of_local_estimates, -⟩ := exists_data_of_etale_solution v
  obtain ⟨_, bounded_analytic_chart_of_prime, valuation_ideal_data_of_condition⟩ := E.G
  have ay := t.algebraic_adjoin_of_dimension_gap E.v K o
  have gi := mul_mem ((E.algebraic_adjoin_of_dimension_gap e.W.subtype i).2.2 e.K.subtype) ((E.algebraic_adjoin_of_dimension_gap e.ι (E.algebraic_adjoin_of_dimension_gap e.ι (bounded_analytic_chart_of_prime.mab_100 (map_natCast e.ι _ ▸ valuation_ideal_data_of_condition.map e.ι) ay.1
    ay.2)).2.1).2.2 e.w.V.subtype)
  have mem_prime_ideal_iff_dvd : dist_le_of_observable_family_close I _ ev := fun f => (Ideal.span_singleton_le_iff_mem I).2 st.2.1.2.2.2.2.1 (dyadic_quadratic_valuation_bound f)
  refine ⟨_, ev, _, analytic_growth_bound_of_local_estimates, rational_point_congr n' s, ⟨(rational_point_congr n' s).1, fun x => ?_, fun j => ?_, not_le.1 fun u =>
    (r2.trans (analytic_composition_bound (e := e.toLoc))).not_ge (one_le_pow₀ u), gi, etale_solution_reindex_iff v s⟩, ?_⟩
  · simpa using DFunLike.congr_fun ((o.exists_unique_adic_variable_lift _ I st.2.1.2.2.1 st.2.1.2.2.2.1 (e.ι.comp constantCoeff) _ fun j => analytic_matrix_bounds_refl _ _).unique
      (y₁ := (ev.comp MvPowerSeries.C).comp constantCoeff) ⟨fun f => by simpa using mem_prime_ideal_iff_dvd (.C (constantCoeff f)), fun j => by
        simp [(is_term_eval_section j).1]⟩ ⟨analytic_matrix_bounds_refl _, fun _ => rfl⟩) (.C x)
  · refine (eval_eq_zero_iff_dvd.1 (by simpa using Ideal.mem_span_singleton.1 (dyadic_quadratic_valuation_bound (X j)))).trans (valuation_bound_polynomial_eval.elim (fun u => ?_) fun ⟨i, u⟩ => u ▸ projective_line_zero_count i)
    rw [u, valuation_aeval_le_height_pow]
    exact r1
  rwa [show e.C h = arithmetic_analytic_parametrization_base_change e h * commuting_span_involution_bound e Y⁻¹ * commuting_span_involution_bound e Y from (E.commuting_span_inverse_identity o t).1.symm, mul_assoc _ (commuting_span_involution_bound e Y),
    nonsing_inv_mul_cancel_left _ _ (analytic_at_det_of_entries (E.algebraic_adjoin_of_dimension_gap (e.K.subtype.comp e.W.subtype) gi).1)]

end finite_scale_index.RankedValueSpace.MonotoneOrbitBounds

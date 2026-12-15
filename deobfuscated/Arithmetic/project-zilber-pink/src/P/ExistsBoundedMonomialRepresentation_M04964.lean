import P.DetScaledEvaluationsEqSmul_M44086
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.ExistsSmallKernelVector_M30844

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M.IntegralPolynomialRelations_1
open MvPolynomial PolynomialMethods.K AckermannBounds_1 finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.ValuationLinearAlgebra PolynomialMethods.NumberFieldPolynomials_5
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext
open finite_scale_index.integer_exponent_data.B (aeval_conjugate_diagonal lie_action_mem)
variable {T T' : CompatibleLevelOperators} {m : T.PadicComplexRealization} {m' : T'.PadicComplexRealization} {R R' : ℕ} {F : ℕ → ℕ}
theorem zero_free_polydisc_rename_2 {σ τ K : Type} [CommRing K] (e : σ ≃ τ) {P : MvPolynomial σ K} (h : ZeroFreePolydisc R P) : ZeroFreePolydisc R (rename e P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun μ => by
    obtain ⟨d, rfl⟩ := Finsupp.mapDomain_surjective e.surjective μ
    rw [coeff_rename_mapDomain _ e.injective]; exact h.2 d⟩
theorem integer_exponent_data_mono (h : integer_exponent_data m R) (l : R ≤ R') : integer_exponent_data m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, P.expression_bound_condition_mono h.2.2.2.2.2 l⟩
theorem lowering_condition_mono {f} (h : lowering_eq_inv_smul_raising m R f) (l : R ≤ R') : lowering_eq_inv_smul_raising m R' f :=
  h.imp fun _ q => ⟨q.1, q.2.1.trans l, fun i => (q.2.2.1 i).imp fun _ => And.imp_left (closed_projective_embedding_mono · l), q.2.2.2⟩
theorem mixed_monomial_equiv_apply (e : Ext m m') (y i) : smul_mixed_monomial_inl m' y i = smul_mixed_monomial_inl m (e.x y) (e.κ i) := (congrArg _ (e.dyadic_quadratic_valuation_bound.1 i)).trans ((e.act y).2.2 _)
theorem period_matrix_condition_ext (e : Ext m m') (h : entrywise_finite_place_sum m R) : entrywise_finite_place_sum m' R := by
  obtain ⟨⟨h1, h2, h3, h4, h5, abv_100⟩, h7⟩ := h
  obtain ⟨x, -⟩ := not_forall.1 (mt hypersurface_adjoint_relation T'.denominator_ne_zero_and_spec.1)
  obtain ⟨c, k, -⟩ := ((m'.homogeneous_system_of_integral_extension _).1 ⟨x, rfl⟩).1
  obtain ⟨I, n, -⟩ := m'.scalar_eq_zero_of_tangent_relation x
  have j := aeval_conjugate_diagonal (IntegralValuations.P.transpose_mul_symplectic_form I) (.mk0 2 two_ne_zero) x
  rw [map_mul] at n
  nth_rw 1 [e.dyadic_quadratic_valuation_bound.2.2.2] at j
  rw [(e.act _).2.2, (e.act x).1, aeval_conjugate_diagonal (IntegralValuations.P.transpose_mul_symplectic_form _), ← (e.act x).2.2, ← e.dyadic_quadratic_valuation_bound.2.2.2, mul_left_inj' (right_ne_zero_of_mul n), e.n] at j
  replace j := Nat.pow_right_injective (le_refl 2) (Nat.cast_injective (R := ℂ) ((Nat.cast_pow _ _).trans (j.trans (Nat.cast_pow 2 _).symm)))
  refine ⟨⟨h1, (Fintype.card_congr e.κ).trans_le h2, le_trans (ge_of_eq ((m.common_positive_degree.2 _ ((e.dyadic_quadratic_valuation_bound.2.2.1 c).1 k)).symm.trans (Eq.trans
    (Finsupp.sum_mapDomain_index (h := fun _ n => n) (fun _ => rfl) fun _ _ _ => rfl) (m'.common_positive_degree.2 c k)))) h3, e.n.trans_le h4,
    (Nat.eq_of_mul_eq_mul_right T.n.succ_pos (Nat.succ_injective j)).ge.trans h5, ?_⟩, fun I => ?_⟩
  · rintro _ _ _ b q ⟨y, rfl⟩
    obtain ⟨y', z⟩ := abv_100 () (smul_mixed_monomial_inl m' y ∘ e.κ.symm) () (b ∘ e.κ.symm) (fun P Q p p' => by
      have := q _ _ (zero_free_polydisc_rename_2 (e.κ.symm.prodCongr (.refl _)) p) (zero_free_polydisc_rename_2 (e.κ.symm.prodCongr (.refl _)) p')
      simp only [PolynomialMethods.ev, eval_rename] at this
      exact this)
      ⟨e.x y, _root_.funext fun i => by simp [mixed_monomial_equiv_apply e]⟩
    exact ⟨e.x.symm y', _root_.funext fun i => by simp [mixed_monomial_equiv_apply e, z]⟩
  · obtain ⟨P, p, q⟩ := h7 fun b => e.κ (I (b.cast (congrArg (· + 1) e.n.symm)))
    refine ⟨_, zero_free_polydisc_rename_2 e.κ.symm p, ?_⟩
    rw [e.dyadic_quadratic_valuation_bound.2.2.2, q, comp_aeval_apply, aeval_rename]
    exact congrArg (aeval · P) (_root_.funext fun i => by simp [e.dyadic_quadratic_valuation_bound.1])
theorem exists_bounded_monomial_representation {D : IsHypersurfacePresentation} {o : ProjectiveRealization T D} {C : D.LevelIndexedCoordinateFamily} {M} (h : Is o 1 C M m) (c : Fintype.card m.κ ≤ R) : C.r M ≤ R ∧ ∃ a ≤ R,
    ∃ f : m.κ → Fin a → Fin (C.r M), ∀ x, ∃ s ≠ 0, ∀ i, smul_mixed_monomial_inl m x i = s * ∏ k, C.θ M (o.pr x) (f i k) := by
  obtain ⟨a, e, v, -⟩ := h.exists_veronese_factorization
  have k : Fintype.card m.κ = C.r M ^ (a + 1) := by simpa using Fintype.card_congr e
  refine ⟨(Nat.le_self_pow a.succ_ne_zero _).trans (k ▸ c), (le_or_gt (C.r M) 1).elim (fun l => ⟨0, R.zero_le, fun _ => Fin.elim0, fun x => ?_⟩)
    fun l => ⟨_, (Nat.lt_pow_self l).le.trans (k ▸ c), e, fun x => (v x).imp fun s q => ?_⟩⟩
  · obtain ⟨j, n⟩ := m.ne_zero_of_order_eq_one x
    exact ⟨_, n, fun i => by rw [Fintype.card_le_one_iff.1 (k.trans_le (pow_le_one' l _)) i j, Fin.prod_univ_zero, mul_one]; rfl⟩
  · rw [admissible_weight.trace_one_ne_zero_of_finite_extension] at q
    exact ⟨fun z => let ⟨i, n⟩ := m.ne_zero_of_order_eq_one x; n (by rw [q, z, zero_mul]), q⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem parametrization_of_extension (B : ContainsSpecialLinear_1 R) (L : SeparatingLevelCoordinates T T') {e : m.κ → ℕ} {Y : Type} {U : Set Y} {r r' a a' : ℕ} {θ : Y → Fin r → ℂ} {θ' : Y → Fin r' → ℂ}
    {f : m.κ → Fin a → Fin r} {f' : m'.κ → Fin a' → Fin r'} {π : T'.X → Y} (p : ∀ x, π x ∈ U) (exists_injective_matrix_extension : ∀ y ∈ U, ∃ x, ∀ u : ℂˣ, π (u • x) = y)
    (v : ∀ x, ∃ s ≠ 0, ∀ i, smul_mixed_monomial_inl m (L.l x) i = s * ∏ k, θ (π x) (f i k)) (v' : ∀ x, ∃ s ≠ 0, ∀ i, smul_mixed_monomial_inl m' x i = s * ∏ k, θ' (π x) (f' i k))
    (g : bounded_automorphy_condition R (joint_value_condition U θ' θ)) (l : r ≤ R ∧ r' ≤ R ∧ a ≤ R ∧ a' ≤ R ∧ Fintype.card m.κ ≤ R ∧ Fintype.card m'.κ ≤ R ∧ ∀ i, e i ≤ R) :
    bounded_automorphy_condition (A 1 R) fun u : Unit × _ => u.2 ∈ evaluation_pair_mem_relation m m' L e := by
  have k : ∀ x t (s : ℂ), s ≠ 0 → ((complex_coordinate_components e (smul_mixed_monomial_inl m (L.l x))).eval t = 0 ↔ ∑ i, (∏ k, (s • θ (π x)) (f i k)) * t ^ e i = 0) := fun x t s n => by
    obtain ⟨c, c0, q⟩ := v x
    simp [complex_coordinate_components, Polynomial.eval_finset_sum, q, Finset.prod_mul_distrib, mul_assoc, ← Finset.mul_sum, c0, n]
  rw [show (fun u : Unit × _ => u.2 ∈ evaluation_pair_mem_relation m m' L e) = fun u => ∃ p q s, joint_value_condition U θ' θ (p, q) ∧ ¬ s = 0 ∧ (∀ i, u.2 (.inl i) = s * ∏ k, p (f' i k)) ∧
      ∑ i, (∏ k, q (f i k)) * u.2 (.inr ()) ^ e i = 0 from _root_.funext fun u => propext ⟨?_, ?_⟩]
  · generalize joint_value_condition U θ' θ = G at g
    have : ScaleDominates (det_102 B) r 0 := ⟨l.1⟩
    have : ScaleDominates (det_102 B) r' 0 := ⟨l.2.1⟩
    have : ScaleDominates (det_102 B) a 0 := ⟨l.2.2.1⟩
    have : ScaleDominates (det_102 B) a' 0 := ⟨l.2.2.2.1⟩
    have : ScaleDominates (det_102 B) (Fintype.card m.κ) 0 := ⟨l.2.2.2.2.1⟩
    have : ScaleDominates (det_102 B) (Fintype.card m'.κ) 0 := ⟨l.2.2.2.2.2.1⟩
    have : ∀ i, ScaleDominates (det_102 B) (e i) 0 := fun i => ⟨l.2.2.2.2.2.2 i⟩
    have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 B) g).comp
    exact bounded_relation_estimate B
  · rintro ⟨x, q, z⟩
    obtain ⟨s, n, w⟩ := v' x
    exact ⟨_, _, s, ⟨_, p x, 1, 1, one_ne_zero, one_ne_zero, rfl⟩, n, fun i => (congrFun q i).trans (by rw [w, one_smul]), (k x _ 1 one_ne_zero).1 z⟩
  · rintro ⟨_, _, s, ⟨y, b, t', t, n', n, ⟨⟩⟩, s0, q, z⟩
    obtain ⟨x, w⟩ := exists_injective_matrix_extension y b
    obtain ⟨c, c0, w'⟩ := v' x
    refine ⟨Units.mk0 _ (div_ne_zero (mul_ne_zero s0 (pow_ne_zero a' n')) c0) • x, _root_.funext fun i => (q i).trans (Eq.trans ?_ (eval_chart_coordinate _ x i).symm),
      (k _ _ t n).2 (by rwa [w])⟩
    rw [show T'.ev x _ = _ from w' i, ← one_smul ℂˣ x, w, ← mul_assoc, Units.val_mk0, div_mul_cancel₀ _ c0]
    simp [Finset.prod_mul_distrib, mul_assoc]
theorem bounded_separating_coordinates (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds) (g : GradedFractionGenerators F) (exists_injective_aeval_in_adjoin : subst_hom_valuation_extension F) (exists_uniform_residue_bound : local_field_valuation_condition_2 F) (L : SeparatingLevelCoordinates T T') (h : integer_exponent_data m' R) (c : Fintype.card m.κ ≤ R)
    (c' : Fintype.card (m'.κ ⊕ Unit) ≤ R) (d : bounded_automorphy_condition R fun u : Unit × _ => u.2 ∈ evaluation_pair_mem_relation m m' L fun i => Fintype.equivFin m.κ i) :
    ∃ L' : SeparatingLevelCoordinates T T', L'.l = L.l ∧ L'.b ≤ A 2 (A 9 R) ∧ iterated_ratio_closure m' (F (A 2 (A 1 (A 1 (A 9 R))))) m L' := by
  obtain ⟨ξ, exists_uniform_factorial_threshold⟩ := (exists_injective_aeval_in_adjoin T' m' R h).2.1
  have B := exi_138 (j := 9) h.1
  have commuting_span_involution_bound := local_orbit_comparison m m' L (Fin.val_injective.comp (Fintype.equivFin m.κ).injective) exists_uniform_factorial_threshold (fun i => (Fin.is_lt _).le) (polynomial_sum_range_bound c) (polynomial_sum_range_bound c') (D := A 1 (A 9 R))
    (by rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
        exact (transform_le_transform_iff.iterate 24 ((Nat.le_mul_self _).trans (reduced_gram_coordinate_bound _))).trans (special_linear_small_rank B (k := 25)))
    (((eval_eq_zero_of_mapped_theta_vanishing Unit _ R _ () h.1 (P.exists_rescaled_parameter_bounds h.1 (k := 0)) c' d).2 _ (Set.mem_insert _ _)).2 (·.elim)).le
  have wt := fun z (q : absolute_value_profile_condition (A 1 (A 9 R)) (smul_mixed_monomial_inl m' ξ, z)) => (box_parametrization_principle.polynomial_methods_valuation_extension_principle (m'.κ → ℂ) ℂ _ (exi_138 (exi_138 B)) (polynomial_sum_range_bound (polynomial_sum_range_bound (polynomial_sum_range_bound (by simpa [smooth_transition_chain_rule, WeightedAutomorphyFactor.ι] using h.2.1))))
    (P.exists_rescaled_parameter_bounds (exi_138 (exi_138 B)) (k := 1)) _ (bounded_automorphy_absolute_value_profile (exi_138 B) (polynomial_sum_range_bound (polynomial_sum_range_bound h.2.1))) () _ _ q).2 (finite_absolute_value_profile_fiber _).countable
  haveI := (finite_absolute_value_profile_fiber (R := A 1 (A 9 R)) (smul_mixed_monomial_inl m' ξ)).to_subtype
  obtain ⟨N, W, e⟩ := (Set.Finite.of_injOn (f := fun (W : m.κ → T'.R) i => T'.ev ξ (W i))
    (t := {u | ∀ i, u i ∈ {c | absolute_value_profile_condition (A 1 (A 9 R)) (smul_mixed_monomial_inl m' ξ, c)}}) (s := {W | ∃ s, ∀ i, T'.ideal_tuple_condition ((A 9 R + 1) * Fintype.card m.κ) (W i) ∧
    T'.ev ξ (W i) = s * smul_mixed_monomial_inl m (L.l ξ) i ∧ absolute_value_profile_condition (A 1 (A 9 R)) (smul_mixed_monomial_inl m' ξ, T'.ev ξ (W i))}) (fun _ ⟨_, q⟩ i => (q i).2.2)
    (fun _ _ _ _ q => _root_.funext fun i => exists_uniform_factorial_threshold (congrFun q i)) (Set.Finite.pi' fun _ => finite_absolute_value_profile_fiber _)).fin_embedding
  choose s w using fun a => e.le ⟨a, rfl⟩
  obtain ⟨_, ⟨i, -⟩, _, q⟩ := commuting_span_involution_bound ξ
  obtain ⟨L', l1, analytic_at_of_local_condition, exists_square_decomposition_of_quartic, exi_119⟩ := mk m L exists_uniform_factorial_threshold (Nat.mul_pos (Nat.succ_pos _) (Fintype.card_pos_iff.2 ⟨i⟩)) W (fun a => ⟨s a, fun i => ⟨(w a i).1, (w a i).2.1⟩⟩)
    fun y => let ⟨_, n, q⟩ := commuting_span_involution_bound y; let ⟨a, z⟩ := e.ge q; ⟨a, by rwa [z]⟩
  refine ⟨L', l1, analytic_at_of_local_condition.trans_le (exists_bounded_conjugate_cocharacter B (ad (j := 0) B le_rfl (P.exists_rescaled_parameter_bounds B (k := 1))) (polynomial_sum_range_bound (polynomial_sum_range_bound c))), exists_square_decomposition_of_quartic.trans_le (le_trans ?_ ((exists_uniform_valuation_bound_of_is_algebraic (j := 0) (exi_138 (exi_138 (exi_138 B))) (wt _ (q i).2.2).2 (polynomial_sum_range_bound (polynomial_sum_range_bound (polynomial_sum_range_bound (polynomial_sum_range_bound (polynomial_sum_range_bound c)))))).trans
    ((level_bound_mono (by omega)).trans (g.le _)))), fun a i => (exi_119 a i).elim fun b z => z ▸ (exists_uniform_residue_bound T' m' _ (integer_exponent_data_mono h (polynomial_sum_range_bound (polynomial_sum_range_bound (polynomial_sum_range_bound (polynomial_sum_range_bound le_rfl))))) _).1 ξ exists_uniform_factorial_threshold
      (wt _ (w b i).2.2).1⟩
  have := Nat.card_le_card_of_injective (fun a i => (⟨_, (w a i).2.2⟩ : {c | absolute_value_profile_condition (A 1 (A 9 R)) (smul_mixed_monomial_inl m' ξ, c)}))
    fun a b z => W.injective (_root_.funext fun i => exists_uniform_factorial_threshold (congrArg Subtype.val (congrFun z i)))
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := m.κ), Nat.card_eq_fintype_card (α := Fin N), Fintype.card_fin] at this
  exact this
theorem polynomial_valuation_of_iteration_1 (padic_complex_valuation_partial_deriv : ValuationLinearAlgebra.parametrization_local_valuation_condition) (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds) (g : GradedFractionGenerators F) {S : DerivationEmbeddingInvariance} (nm : ExplicitInequalities_1 F S) (exists_injective_aeval_in_adjoin : subst_hom_valuation_extension F) (exists_uniform_residue_bound : local_field_valuation_condition_2 F) : affine_projective_realization_transport (mem_succ_of_bounded_iteration F) S := by
  rintro D _ M T o m R ⟨I, rfl⟩ D₁ _ M₁ T₁ o₁ m₁ α z ⟨I₁, rfl⟩ s1 s2 affine_lie_morphism_of_torsion_fixed
  obtain ⟨⟨B, -, ⟨p, t, l⟩, ms, -⟩, B₁, -, ⟨p₁, t₁, l₁⟩, ms₁, -⟩ := And.intro I.sz I₁.sz
  obtain ⟨T', m', e, L, can, pr, integral_of_derivation_valuation_bounds⟩ := padic_complex_valuation_partial_deriv D _ M T o m p t I.is D₁ _ M₁ T₁ o₁ m₁ p₁ t₁ I₁.is α z affine_lie_morphism_of_torsion_fixed
  have u : ∀ R, R ≤ F R := fun R => (polynomial_sum_range_bound le_rfl).trans (g.le R)
  have ms' := period_matrix_condition_ext e ms₁
  obtain ⟨⟨r1, a, a1, f, v⟩, r2, a', a2, f', v'⟩ := And.intro (exists_bounded_monomial_representation I.is (ms.1.2.1.trans (u R))) (exists_bounded_monomial_representation I₁.is (ms₁.1.2.1.trans (u R)))
  obtain ⟨L', l1, analytic_at_of_local_condition, exists_square_decomposition_of_quartic, exi_119⟩ := bounded_separating_coordinates eval_eq_zero_of_mapped_theta_vanishing g exists_injective_aeval_in_adjoin exists_uniform_residue_bound L (integer_exponent_data_mono ms'.1 (polynomial_sum_range_bound (u R))) (polynomial_sum_range_bound (ms.1.2.1.trans (u R))) (Fintype.card_sum.trans_le
    (ad (j := 0) (B.1.trans (u R)) (ms'.1.2.1.trans (u R)) (P.exists_rescaled_parameter_bounds (B.1.trans (u R)) (k := 1)))) (parametrization_of_extension (B.1.trans (u R)) L (π := fun x => o₁.pr (e.x x))
      (f' := fun i => f' (e.κ i)) (fun _ => lie_action_mem _) (fun y k => ⟨e.x.symm (o₁.sec y), fun u => by
        rw [(e.act _).1, e.x.apply_symm_apply]; exact ((o₁.im.2 _ _).2 ⟨u, rfl⟩).symm.trans (o₁.sc y k).1⟩) (fun x => by simpa only [pr] using v (L.l x))
      (fun x => (v' (e.x x)).imp fun _ => And.imp_right fun q i => (mixed_monomial_equiv_apply e x i).trans (q _)) (nm.transfer_invariant_valuation_predicate _ _ α z _ _ R B₁ B ⟨p₁, t₁, l₁⟩ ⟨p, t, l⟩ s1 s2 ⟨affine_lie_morphism_of_torsion_fixed.lie, affine_lie_morphism_of_torsion_fixed.exists_common_valuation_denominator, affine_lie_morphism_of_torsion_fixed.mem⟩)
      ⟨r1, r2, a1, a2, ms.1.2.1.trans (u R), ms'.1.2.1.trans (u R), fun i => (Fin.is_lt _).le.trans (ms.1.2.1.trans (u R))⟩)
  have k : F (A 2 (A 1 (A 1 (A 9 (A 1 (F R)))))) ≤ mem_succ_of_bounded_iteration F R := by
    rw [iterate_bound_add, iterate_bound_add, iterate_bound_add, iterate_bound_add]
    exact (g.mono (generated_subring_le g (n := 2) (by omega) _)).trans (Function.monotone_iterate_of_id_le u (show 4 ≤ 99 by omega) R)
  exact ⟨T', m', e, L', can, ms', ⟨exists_square_decomposition_of_quartic.trans k, fun a i => lowering_condition_mono (exi_119 a i) k⟩, analytic_at_of_local_condition.trans (by rw [iterate_bound_add, iterate_bound_add]; exact auxiliary_value_le_iteration_bound g (by omega)), l1 ▸ pr, integral_of_derivation_valuation_bounds⟩
theorem chart_criterion_of_matrix_extension {S : DerivationEmbeddingInvariance} (h : affine_projective_realization_transport F S) : M.parametrization_local_valuation_condition F S := fun D M T o m R I D₁ M₁ T₁ o₁ m₁ α z I₁ s1 s2 affine_lie_morphism_of_torsion_fixed _ =>
  let ⟨T', m', e, L, a, b, c, _, d⟩ := h D _ M T o m R ⟨I, rfl⟩ D₁ _ M₁ T₁ o₁ m₁ α z ⟨I₁, rfl⟩ s1 s2 affine_lie_morphism_of_torsion_fixed; ⟨T', m', e, L, a, b, c, d⟩
end PolynomialMethods.M.IntegralPolynomialRelations_1

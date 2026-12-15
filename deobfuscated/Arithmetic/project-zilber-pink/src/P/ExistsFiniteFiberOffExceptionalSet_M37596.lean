import P.ExistsCommonAlgebraicGermScaling_M80438
import P.FieldRangeLeOfRatiosGenerate_M36602
import P.ExistsMonicDivisionDegreeBound_M25418
import P.LeExpandedBoundOfLevelLe_M09462
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.M.ValuedFieldExtension
open MvPolynomial Finset PolynomialMethods.K finite_scale_index finite_scale_index.valuation_polynomial_data_1

variable {κ ι μ : Type} [Fintype κ] [Fintype ι] [Fintype μ] {R : ℕ}
def E (e : μ → κ →₀ ℕ) (v : μ → ℂ) (w : κ → ℂ) : ℂ := ∑ m, v m * ∏ i, w i ^ e m i
theorem eval_sum_monomials (e : μ → κ →₀ ℕ) (v : μ → ℂ) (w : κ → ℂ) : eval w (∑ m, monomial (e m) (v m)) = E e v w := by
  simp only [E, map_sum, eval_monomial, Finsupp.prod_pow]
variable {Y : (κ → ℂ) → Prop} {P : ι → ι → MvPolynomial (WeightedAutomorphyFactor.ι ℂ ((κ → ℂ) × ℂ)) ℂ}
variable (Y P) in
def PeriodIsogenyData (e : μ → κ →₀ ℕ) (y : κ → ℂ) (l : ι) (v : ι → μ → ℂ) : Prop := (∀ w, Y w → (∃ i, ¬E e (v i) w = 0) ∧
  ∀ i (s : ℂ), s * E e (v l) w = E e (v i) w → E e (v l) w = 0 ∨ ev (w, s) (P i l) = 0) ∧ E e (v l) y = 1
section
variable (finite_closure_of_mul_sub_mul : number_field_valuation_condition_21) (b : ContainsSpecialLinear_1 R) (n : Fintype.card κ ≤ R) (d : bounded_automorphy_condition R Y) (p : ∀ i l, ZeroFreePolydisc R (P i l))
include finite_closure_of_mul_sub_mul b n d p
theorem is_term_conditional_prod : bounded_automorphy_condition (A 9 R) fun a : Unit × (κ → ℂ) => Y a.2 ∧ ∀ i l, ∃ t : ℂ, ¬ev (a.2, t) (P i l) = 0 := by
  have := automorphic_norm_condition.coordinate_row_pairing finite_closure_of_mul_sub_mul b
  have : ScaleDominates (coordinate_row_pairing b) (Fintype.card κ) 0 := ⟨n⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing b) d).comp
  have := fun i l => (PadicComplexValuation.reindex_bounded_family (K := ℂ) (s := coordinate_row_pairing b) (f := fun a : (κ → ℂ) × ℂ => ev a (P i l)) fun _ => ⟨_, p i l, fun _ => rfl⟩).comp
  exact quotient_mem_of_not_exceptional (coordinate_row_pairing b) 9
theorem valuation_bound_mapped_linear_sum (n' : Fintype.card ι ≤ R) (n'' : Fintype.card μ ≤ A 1 R) {e : μ → κ →₀ ℕ} (he : ∀ m i, e m i ≤ R) {y : κ → ℂ} (hy : dependent_automorphy_entries ℂ (A 12 R) y)
    (l i : ι) : bounded_automorphy_condition (A 40 R) fun a : (κ → ℂ) × ℂ => ∃ v, PeriodIsogenyData Y P e y l v ∧ a.2 = E e (v i) a.1 := by
  have := automorphic_norm_condition.coordinate_row_pairing finite_closure_of_mul_sub_mul b
  have : ScaleDominates (coordinate_row_pairing b) (Fintype.card κ) 0 := ⟨n⟩
  have : ScaleDominates (coordinate_row_pairing b) (Fintype.card ι) 0 := ⟨n'⟩
  have : ScaleDominates (coordinate_row_pairing b) (Fintype.card μ) 1 := ⟨n''⟩
  have : ∀ m i, ScaleDominates (coordinate_row_pairing b) (e m i) 0 := fun m i => ⟨he m i⟩
  have : BoundedProjectionData ℂ (coordinate_row_pairing b) y 12 := ⟨hy⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing b) d).comp
  have := fun i l => (PadicComplexValuation.reindex_bounded_family (K := ℂ) (s := coordinate_row_pairing b) (f := fun a : (κ → ℂ) × ℂ => ev a (P i l)) fun _ => ⟨_, p i l, fun _ => rfl⟩).comp
  have := PadicComplexValuation.comp₂ (g := E e) (inferInstance : PadicComplexValuation ℂ (coordinate_row_pairing b) (fun a : (μ → ℂ) × (κ → ℂ) => ∑ m, a.1 m * ∏ i, a.2 i ^ e m i) _)
  unfold PeriodIsogenyData
  exact quotient_mem_of_not_exceptional (coordinate_row_pairing b) 40
end
theorem mem_field_of_dependent {z : ℂ} (h : is_dependent_over_set R z) : z ∈ Q := mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective
  (h.imp fun _ h => ⟨h.1, h.2.2.2⟩))
theorem lift {P : MvPolynomial (WeightedAutomorphyFactor.ι ℂ ((κ → ℂ) × ℂ)) ℂ} (h : ZeroFreePolydisc R P) :
    ∃ P₀ : MvPolynomial ((κ × Unit) ⊕ Unit) Q, ∀ w t, ev (w, t) P = aeval (field_range_le_of_ratios_generate w t) P₀ :=
  (affine_lie_morphism_of_torsion_fixed (κ := (κ × Unit) ⊕ Unit) (P := P) fun m => mem_field_of_dependent (h.2 m)).imp fun _ e w t => .trans (congrArg (eval · P) (funext fun i => by
    cases i <;> rfl)) (e (field_range_le_of_ratios_generate w t))
theorem exi_113 {ξ y w : κ → ℂ} {χ : Finset (κ →₀ ℕ)} {e : μ → κ →₀ ℕ} {l : ι} (p : ∀ i l, ZeroFreePolydisc R (P i l))
    (exists_specialization_aeval_ne_zero : ∀ w, Y w ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧ ∀ P : MvPolynomial κ Q, aeval ξ P = 0 → aeval w P = 0)
    (a : Y y) (ay : ∀ i, y i ∈ Q) (h : ∀ i, ∃ t : ℂ, ¬ev (y, t) (P i l) = 0) (c : Y w) (i : ι) :
    {t | ∃ v, PeriodIsogenyData Y P e y l v ∧ t = E e (v i) w}.Countable := by
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := lie_102 w
  choose P₀ hP using fun i => lift (p i l)
  choose t ht using h
  have D : ∀ x i, eval x (aeval (Sum.elim (X ·.1) fun _ => C (t i)) (map (algebraMap Q ℂ) (P₀ i))) = aeval (field_range_le_of_ratios_generate x (t i)) (P₀ i) := fun x i =>
    (comp_aeval_apply _ (aeval x) _).trans ((aeval_map_algebraMap ℂ _ _).trans (congrArg (aeval · _) (funext fun i => by cases i <;> simp [field_range_le_of_ratios_generate])))
  refine ad_mul_vec_eq_inclusion_mul_ad_mul_projection.mono ?_
  rintro s ⟨v, ⟨u, u1⟩, hs⟩ V eventually_weighted_matrix_condition
  rw [hs, ← eval_sum_monomials]
  refine eval_ratio_field_descent exists_specialization_aeval_ne_zero (v := fun i => ∑ m, monomial (e m) (v i m)) (P := ∏ i, aeval (Sum.elim (X ·.1) fun _ => C (t i)) (map (algebraMap Q ℂ) (P₀ i)))
    (l := l) (fun w a => by simpa only [eval_sum_monomials] using (u w a).1) (fun x a b z i => ?_) a ay ((eval_sum_monomials ..).trans u1) (by
      rw [map_prod]; exact prod_ne_zero_iff.2 fun i _ => by rw [D, ← hP]; exact ht i) c shifted_commutator_sandwich_eq_zero mul_106 V eventually_weighted_matrix_condition i
  rw [map_mul, map_prod, eval_sum_monomials] at z
  rw [eval_sum_monomials, eval_sum_monomials]
  exact hypersurface_bound_of_jacobian b ((hP i _ _).symm.trans (((u x a).2 i _ (div_mul_cancel₀ _ (right_ne_zero_of_mul z))).resolve_left (right_ne_zero_of_mul z)))
    (D x i ▸ prod_ne_zero_iff.1 (left_ne_zero_of_mul z) i (mem_univ i))

theorem finite_criterion_of_number_field (finite_closure_of_mul_sub_mul : number_field_valuation_condition_21) (exists_bounded_analytic_order : power_series_valuation_extension_principle) (definable_coordinate_bounds : local_valuation_condition_9) {F : ℕ → ℕ} (g : GradedFractionGenerators F) (en : local_field_valuation_condition_2 F) : exists_common_algebraic_germ_scaling (mem_succ_of_bounded_iteration F) := fun T m R m0 ι _ u ξ j differential_matrix_identity_1 n' h_arg_8506 hu nz => by
  classical
  have up : ∀ {R'}, R ≤ R' → integer_exponent_data m R' := fun l => ⟨m0.1.trans l, m0.2.1.trans l, m0.2.2.1.trans l, m0.2.2.2.1.trans l, m0.2.2.2.2.1.trans l,
    P.expression_bound_condition_mono m0.2.2.2.2.2 l⟩
  obtain ⟨b, n, -, -, -, d⟩ := m0
  have extend_rational_matrix_algebra := fun k => b.trans (AckermannBounds_1.le_expanded_bound_of_level_le k R)
  have c1 : ∀ k, smooth_transition_chain_rule ℂ (m.κ → ℂ) ≤ A k R := fun k => (Fintype.card_congr (Equiv.prodPUnit _)).trans_le (n.trans (AckermannBounds_1.le_expanded_bound_of_level_le k R))
  have specialize_integer_variables : ∀ x (P : MvPolynomial m.κ Alg_100), T.ev x (aeval m.z P) = aeval (smul_mixed_monomial_inl m x) P := fun x => comp_aeval_apply _ _
  have exists_specialization_aeval_ne_zero : ∀ w, w ∈ Set.range (smul_mixed_monomial_inl m) ↔ (∃ c ∈ m.χ, ∀ i ∈ c.support, w i ≠ 0) ∧
      ∀ P : MvPolynomial m.κ Q, aeval (smul_mixed_monomial_inl m ξ) P = 0 → aeval w P = 0 := fun w =>
    ((exists_congr fun _ => eq_comm).trans (m.homogeneous_system_of_integral_extension w)).trans (and_congr_right' (forall_congr' fun P => by rw [← specialize_integer_variables, map_eq_zero_iff _ h_arg_8506]))
  choose P p1 p2 projection_eq_of_bracket_eq_zero using fun i l => (hu i).2.2 l ()
  choose U hU using fun i => (Algebra.adjoin_range_eq_range_aeval Alg_100 m.z).le ((m.full _).1 (hu i).1)
  replace hU : ∀ x i, T.ev x (u i) = aeval (smul_mixed_monomial_inl m x) (U i) := fun x i => (congrArg _ (hU i).symm).trans (specialize_integer_variables x _)
  obtain ⟨_, ⟨⟨x₀, rfl⟩, y2⟩, h_le_4472⟩ := (exists_bounded_analytic_order Unit (m.κ → ℂ) _ (extend_rational_matrix_algebra 9) (Nat.zero_le _) (c1 9) _ (is_term_conditional_prod finite_closure_of_mul_sub_mul b n d p1) () () _ ⟨⟨ξ, rfl⟩, projection_eq_of_bracket_eq_zero⟩).1
  rw [AckermannBounds_1.iterate_bound_add] at h_le_4472
  have distinguished_value_2 := definable_coordinate_bounds.1 Unit (m.κ → ℂ) _ (extend_rational_matrix_algebra _) (Nat.zero_le _) (c1 _) () _ (fun i => Empty.elim i) h_le_4472
  rw [AckermannBounds_1.iterate_bound_add] at distinguished_value_2
  have h_loc_9460 : ∀ i, smul_mixed_monomial_inl m x₀ i ∈ Q := fun i => mem_field_of_dependent (distinguished_value_2 (i, ()))
  obtain ⟨l, analytic_at_of_local_condition⟩ := nz x₀
  obtain ⟨c, hc⟩ : ∃ c : Alg_100, (c : ℂ) * T.ev x₀ (u l) = 1 := ⟨⟨_, inv_mem (by
    rw [hU]; exact (aeval_algebraMap_apply ℂ (fun i => (⟨_, h_loc_9460 i⟩ : Q)) (U l)).symm ▸ Subtype.property _)⟩, inv_mul_cancel₀ analytic_at_of_local_condition⟩
  have c0 := left_ne_zero_of_mul_eq_one hc
  have wed_100 : ∀ x i, E Subtype.val (fun a : finsuppAntidiag univ j => c * (map (algebraMap Alg_100 ℂ) (U i)).coeff a) (smul_mixed_monomial_inl m x) = c * T.ev x (u i) := fun x i => by
    rw [hom (P := map (algebraMap Alg_100 ℂ) (U i)) (w := smul_mixed_monomial_inl m x) (c := T.ev x (u i)) (j := j) fun s s0 => by
      rw [eval_map, ← aeval_def, show (fun i => s * smul_mixed_monomial_inl m x i) = smul_mixed_monomial_inl m (Units.mk0 s s0 • x) from
        funext fun i => ((m.map_zeta_ratio_inv_action i _ x).trans (congrArg (· * _) (pow_one s))).symm, ← hU]
      exact (hu i).2.1 _ x, mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  have un : PeriodIsogenyData (· ∈ Set.range (smul_mixed_monomial_inl m)) P Subtype.val (smul_mixed_monomial_inl m x₀) l
      fun i (a : finsuppAntidiag univ j) => c * (map (algebraMap Alg_100 ℂ) (U i)).coeff a := by
    refine ⟨?_, (wed_100 _ _).trans hc⟩
    rintro _ ⟨x, rfl⟩
    simp only [wed_100]
    refine ⟨(nz x).imp fun _ => mul_ne_zero c0, fun i s e => or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨P₀, hP⟩ := lift (p1 i l)
    obtain ⟨N, H, h⟩ := spec m.z (u i) (u l) P₀
    have z' := right_ne_zero_of_mul z
    have := h _ z'
    rw [(map_eq_zero_iff _ h_arg_8506).1 ((h _ ((map_ne_zero_iff _ h_arg_8506).2 fun e => z' (by rw [e, map_zero]))).trans
      (mul_eq_zero_of_right _ ((hP _ _).symm.trans (p2 i l)))), map_zero] at this
    rw [hP, eq_div_of_mul_eq z e, mul_div_mul_left _ _ c0]
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ z')
  refine ⟨c, fun e => c0 (congrArg Subtype.val e), fun i => ?_⟩
  have r := ((exists_bounded_analytic_order (m.κ → ℂ) ℂ _ (extend_rational_matrix_algebra 40) (c1 40) (K.P.exists_rescaled_parameter_bounds (extend_rational_matrix_algebra 40) (k := 1)) _ (valuation_bound_mapped_linear_sum finite_closure_of_mul_sub_mul b n d p1 n' ((box j).2.trans ((AckermannBounds_1.pow_le_span_bounded_monomials (by omega) (by omega)).trans
    (AckermannBounds_1.special_linear_small_rank (k := 1) b))) (fun a i => ((box j).1 a i).trans differential_matrix_identity_1) distinguished_value_2 l i) () _ _ ⟨_, un, (wed_100 ξ i).symm⟩).2
      (exi_113 p1 exists_specialization_aeval_ne_zero ⟨x₀, rfl⟩ h_loc_9460 (y2 · l) ⟨ξ, rfl⟩ i)).1
  rw [AckermannBounds_1.iterate_bound_add] at r
  have f : ∀ x, x ≤ F x := fun x => (AckermannBounds_1.le_expanded_bound_of_level_le 9 x).trans (g.le x)
  have l1 := (AckermannBounds_1.le_expanded_bound_of_level_le (2 + 40) R).trans (f _)
  obtain ⟨S, s1, s2⟩ := ((en T m _ (up l1) (c • u i)).2 ((en T m _ (up (AckermannBounds_1.le_expanded_bound_of_level_le _ R)) _).1 ξ h_arg_8506 (by rw [map_smul]; exact r))).2.2.1 j (differential_matrix_identity_1.trans l1)
    (fun s x => by
      show T.ev _ _ = _ * T.ev _ _
      rw [map_smul, map_smul, mul_smul_comm]; exact congrArg _ ((hu i).2.1 s x)) fun γ a => by rw [map_smul, (hu i).1 γ a]
  refine ⟨S, AckermannBounds_1.closed_projective_embedding_mono s1 (((g.mono.iterate 2 (generated_subring_le g (n := 5) (by omega) R)).trans_eq (Function.iterate_add_apply F 2 5 R).symm).trans
    (Function.monotone_iterate_of_id_le f (by omega : 2 + 5 ≤ 99) R)), s2⟩
end PolynomialMethods.M.ValuedFieldExtension

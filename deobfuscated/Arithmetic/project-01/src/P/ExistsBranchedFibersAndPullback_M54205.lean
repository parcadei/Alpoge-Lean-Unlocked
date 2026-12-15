import P.ContDiffAtComplexLinearApply_M70985
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.W
open MvPolynomial IntermediateField E291425 AlgebraicCoordinates_1.admissible_local_sections
open ValuedFieldExtensions_6 (exists_intermediate_field_with_indep_generators trdeg_of_independent_coordinate_polynomials eval_eq_zero_of_mapped_theta_vanishing)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
variable {x y : Fin 3 → Ω} {f : DifferentialLieComparison κ 2} {q q' A : GeneratedDegreeBound Ω 2} {b : ℕ} {s : Set Ω} {u : Ω}

theorem eq_zero_of_pairing_vanishes {G G' : GeneratedDegreeBound Ω 2} (d : G ∣ G') (e : eval y G = 0) : eval y G' = 0 := zero_dvd_iff.1 (e ▸ _root_.map_dvd (eval y) d)
theorem finite_prime_indices_dvd {G : GeneratedDegreeBound Ω 2} (h : G ≠ 0) : {a : Associates (GeneratedDegreeBound Ω 2) | a ∣ Associates.mk G}.Finite := by
  haveI := UniqueFactorizationMonoid.fintypeSubtypeDvd _ (Associates.mk_ne_zero.2 h)
  exact Finite.of_fintype {a // a ∣ Associates.mk G}
theorem cone_action_mul (σ τ : Ω →ₐ[κ] Ω) (q : GeneratedDegreeBound Ω 2) : exists_map_of_cone_preserving σ (exists_map_of_cone_preserving τ q) = exists_map_of_cone_preserving (σ * τ) q := MvPolynomial.map_map _ _ _
theorem coeff_ratio_map (σ : Ω →ₐ[κ] Ω) (q : GeneratedDegreeBound Ω 2) (α β) : (exists_map_of_cone_preserving σ q).coeff α / (exists_map_of_cone_preserving σ q).coeff β = σ (q.coeff α / q.coeff β) := by
  rw [coeff_map, coeff_map, map_div₀]; rfl
theorem HasBoundedRelationComplexity.galois_prime_set_estimate (h : HasBoundedRelationComplexity κ s A) (σ : Ω →ₐ[κ] Ω) (e : ∀ a ∈ s, σ a = a) : Associated (exists_map_of_cone_preserving σ A) A := by
  obtain ⟨c, c0, d⟩ := h σ e
  exact d ▸ associated_unit_mul_left _ _ (c0.isUnit.map C)
theorem HasBoundedRelationComplexity.up (h : HasBoundedRelationComplexity κ s A) (f : DifferentialLieComparison κ 2) : HasBoundedRelationComplexity κ s (up Ω f A) := fun σ e => (h σ e).imp fun c h =>
  ⟨h.1, by rw [cone_map_up, h.2, map_mul, algHom_C, algebraMap_eq]⟩
theorem relation_map_eq_comp (s : Set Ω) (A : GeneratedDegreeBound κ 2) : HasBoundedRelationComplexity κ s (MvPolynomial.map (algebraMap κ Ω) A) := fun σ _ =>
  ⟨1, one_ne_zero, by rw [MvPolynomial.map_map, AlgHom.comp_algebraMap, map_one, one_mul]⟩
theorem map_polynomial_action (σ : Ω →ₐ[κ] Ω) (f : DifferentialLieComparison κ 2) (y : Fin 3 → Ω) : σ ∘ f.cont_diff_at_complex_linear_apply y = f.cont_diff_at_complex_linear_apply (σ ∘ y) :=
  funext fun _ => comp_aeval_apply _ _ _
theorem int_matrix_cast_lift (σ : Ω →ₐ[κ] Ω) {a : Ω} (h : a ∈ is_algebraic_of_mem_adjoin_1 κ {u}) : σ a ∈ is_algebraic_of_mem_adjoin_1 κ {σ u} := by
  rw [mem_closure_iff_is_algebraic, ← Set.image_singleton, ← adjoin_map]
  exact (mem_closure_iff_is_algebraic.1 h).ringHom_of_comp_eq (equivMap _ σ) σ (equivMap _ σ).injective (by ext; rfl)
theorem special_dimension_image_subset (σ : Ω →ₐ[κ] Ω) (h : eval_two_relation_of_algebraic_coefficients q ⊆ is_algebraic_of_mem_adjoin_1 κ {u}) : eval_two_relation_of_algebraic_coefficients (exists_map_of_cone_preserving σ q) ⊆ is_algebraic_of_mem_adjoin_1 κ {σ u} := by
  rintro _ ⟨α, β, rfl⟩
  rw [coeff_ratio_map]
  exact int_matrix_cast_lift σ (h ⟨α, β, rfl⟩)
theorem finite_special_locus (q : GeneratedDegreeBound Ω 2) : (eval_two_relation_of_algebraic_coefficients q).Finite := by
  classical
  have h : ∀ α, q.coeff α ∈ insert 0 (q.coeffs : Set Ω) := fun α => (em _).imp_right (coeff_mem_coeffs α)
  exact ((q.coeffs.finite_toSet.insert 0).image2 (· / ·) (q.coeffs.finite_toSet.insert 0)).subset
    fun _ ⟨α, β, e⟩ => ⟨_, h α, _, h β, e.symm⟩
theorem head_not_mem_of_algebraic_independent (h : AlgebraicIndependent κ x) : x 0 ∉ is_algebraic_of_mem_adjoin_1 κ (exists_intermediate_field_with_indep_generators x) := fun c => by
  have n := (SignedConeAction.independent_restrictions_of_family h).eval_ne_zero_iff_eventually 0
  have := (Matroid.Indep.encard_le_eRk_of_subset (M := AlgebraicIndependent.matroid κ Ω) h.to_subtype_range (by
    rintro _ ⟨i, rfl⟩
    exact quadratic_form_sub_le (frame_subset_closure_ratios n) (mul_div_cancel₀ (x i) n ▸ mem_closure_iff_is_algebraic.2 ((mem_closure_iff_is_algebraic.1 c).mul (mem_closure_iff_is_algebraic.1 (mem_period_sub_iff _ ⟨i, 0, rfl⟩)))))).trans
    ((Matroid.eRk_closure_eq _ _).trans_le ((Matroid.eRk_le_encard _ _).trans (Set.encard_insert_le _ _)))
  rw [h.injective.encard_range, Set.encard_singleton, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact absurd this (by decide)
theorem commuting_nilpotent_derivation_reduction {M : Type} [Field M] [Algebra M Ω] {t : Ω} (ht : Transcendental M t) (y : Fin 3 → M) (P : GeneratedDegreeBound M 2)
    (h : aeval (t • algebraMap M Ω ∘ y) P = 0) (n : ℕ) : eval y (homogeneousComponent n P) = 0 := by
  rw [← coeff_eq_homogeneous_component, ← Polynomial.coeff_map, _root_.transcendental_iff.1 ht ((polynomial_expansion_hom P).map (eval y)), Polynomial.coeff_zero]
  rw [← h]
  clear h
  induction P using MvPolynomial.induction_on with
  | C a => simp [polynomial_expansion_hom]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, Polynomial.map_mul, hp]; simp [polynomial_expansion_hom]; exact .inl (mul_comm _ _)
theorem exists_preimage_of_color_reflection {H T : Type} (c : H → T) (fin : (Set.range c).Finite) (θ : H → H) (h : ∀ a b, c (θ a) = c (θ b) → c a = c b)
    (b : H) : ∃ a, c (θ a) = c b := by
  haveI := fin.to_subtype
  obtain ⟨a, e⟩ := Finite.surjective_of_injective (f := fun t : Set.range c => ⟨c (θ t.2.choose), _, rfl⟩) (fun t t' e =>
    Subtype.ext (t.2.choose_spec.symm.trans ((h _ _ (congrArg Subtype.val e)).trans t'.2.choose_spec))) ⟨_, b, rfl⟩
  exact ⟨_, congrArg Subtype.val e⟩

variable [CharZero κ] [IsAlgClosed Ω]
theorem factorial_mem_prime_of_log_norm_bound {G : GeneratedDegreeBound Ω 2} (h : G ≠ 0) (d : ∀ σ : Ω →ₐ[κ] Ω, Function.Bijective σ → (∀ a ∈ s, σ a = a) → exists_map_of_cone_preserving σ q ∣ G) :
    eval_two_relation_of_algebraic_coefficients q ⊆ is_algebraic_of_mem_adjoin_1 κ s := by
  rintro _ ⟨α, β, rfl⟩
  refine mem_closure_iff_is_algebraic.2 (is_algebraic_of_finite_orbit (((finite_prime_indices_dvd h).image fun a => (Quot.out a).coeff α / (Quot.out a).coeff β).subset ?_))
  rintro _ ⟨σ, rfl⟩
  exact ⟨_, Associates.mk_dvd_mk.2 (d (σ.restrictScalars κ).toAlgHom σ.bijective fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩),
    (linear_projection_smul_map (Associates.mk_eq_mk_iff_associated.1 (Quot.out_eq _).symm) α β).trans (coeff_ratio_map _ q α β)⟩
theorem dvd_of_common_eval_zero (hq : Prime q) (h : CommonFormallyEtaleHypersurfaceChart q) (hA : CommonFormallyEtaleHypersurfaceChart A) (hs : HasBoundedRelationComplexity κ s q) (hs' : HasBoundedRelationComplexity κ s A) (e : eval y q = 0) (e' : eval y A = 0)
    (n : ¬ exists_intermediate_field_with_indep_generators y ⊆ is_algebraic_of_mem_adjoin_1 κ s) : q ∣ A := by_contra fun c => n (adjoint_commutator_estimate s h hA (hq.irreducible.isRelPrime_iff_not_dvd.2 c) hs hs' e e')
omit [CharZero κ] in
theorem exists_branched_fibers_and_pullback (hq : Prime q) (h : CommonFormallyEtaleHypersurfaceChart q) {t : Ω} (ht : t ∉ is_algebraic_of_mem_adjoin_1 κ s) : ∃ y, eval y q = 0 ∧ ¬ exists_intermediate_field_with_indep_generators y ⊆ is_algebraic_of_mem_adjoin_1 κ s := by
  have d : 0 < q.totalDegree := Nat.pos_of_ne_zero fun e => hq.not_unit (by
    rw [totalDegree_eq_zero_iff_eq_C.1 e] at hq ⊢
    exact (Ne.isUnit fun c => hq.ne_zero (by rw [c, map_zero])).map C)
  have l : ((∑ i : Fin 3, C (t ^ i.1) * X i : GeneratedDegreeBound Ω 2) ^ q.totalDegree).IsHomogeneous q.totalDegree := by
    simpa only [one_mul] using (IsHomogeneous.sum Finset.univ _ _ fun (i : Fin 3) _ => (isHomogeneous_X Ω i).C_mul (t ^ i.1)).pow q.totalDegree
  by_contra! c
  generalize hp : (∑ i : Fin 3, C (t ^ i.1) * X i : GeneratedDegreeBound Ω 2) ^ q.totalDegree = p at l
  refine absurd (X_injective (DifferentialLieComparison.pull_injective ⟨![q, p, p], _, d, fun i => by fin_cases i; exacts [h.2, l, l], fun y e =>
    funext fun j => by_contra fun n => ht (quadratic_form_sub_le (c y (e 0)) (mem_closure_iff_is_algebraic.2 ⟨∑ i : Fin 3, Polynomial.monomial i.1
      ⟨y i / y j, subset_adjoin _ _ ⟨i, j, rfl⟩⟩, fun z => n ?_, ?_⟩))⟩
    ((bind₁_X_right ![q, p, p] 1).trans (bind₁_X_right ![q, p, p] 2).symm))) (show (1 : Fin 3) ≠ 2 by decide)
  · simpa [Polynomial.coeff_monomial, Fin.val_inj, Subtype.ext_iff] using congrArg (·.coeff j.1) z
  · have := pow_eq_zero_iff d.ne' |>.1 ((map_pow _ _ _).symm.trans ((congrArg (eval y) hp).trans (e 1)))
    simp only [map_sum, map_mul, eval_C, eval_X, Polynomial.aeval_monomial] at this ⊢
    rw [← zero_div (y j), ← this, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (mul_div_assoc _ _ _).symm
variable [IsAlgClosed κ]
omit [CharZero κ] [IsAlgClosed Ω] in
theorem const (h : CommonFormallyEtaleHypersurfaceChart q) (c : eval_two_relation_of_algebraic_coefficients q ⊆ is_algebraic_of_mem_adjoin_1 κ ∅) : ∃ A : GeneratedDegreeBound κ 2, CommonFormallyEtaleHypersurfaceChart A ∧ Associated (MvPolynomial.map (algebraMap κ Ω) A) q := by
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 h.1
  obtain ⟨A, e⟩ : C (q.coeff β)⁻¹ * q ∈ Set.range (MvPolynomial.map (algebraMap κ Ω)) := mem_range_map_iff_coeffs_subset.2 fun a ha => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
    rw [coeff_C_mul, ← div_eq_inv_mul]
    exact minpoly.mem_range_of_degree_eq_one κ _ (IsAlgClosed.degree_eq_one_of_irreducible κ
      (minpoly.irreducible (mem_closure_empty_iff_algebraic.1 (c ⟨α, β, rfl⟩)).isIntegral))
  have a : Associated (MvPolynomial.map (algebraMap κ Ω) A) q := e ▸ associated_unit_mul_left _ _ ((inv_ne_zero hβ).isUnit.map C)
  exact ⟨A, (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (.of_map (algebraMap κ Ω).injective (h.integral_condition_of_dvd a.dvd).2) fun z =>
    a.ne_zero_iff.2 h.1 (by rw [z, map_zero])).1, a⟩
omit [IsAlgClosed κ] in
theorem signed_cone_action_of_subset (hq : Prime q) (h : CommonFormallyEtaleHypersurfaceChart q) (c : ¬ eval_two_relation_of_algebraic_coefficients q ⊆ is_algebraic_of_mem_adjoin_1 κ ∅) (e : eval y q = 0) (n : ¬ exists_intermediate_field_with_indep_generators y ⊆ is_algebraic_of_mem_adjoin_1 κ (eval_two_relation_of_algebraic_coefficients q)) : SignedConeAction κ y :=
  fun A a z => c (factorial_mem_prime_of_log_norm_bound (base_change_of_compatible_maps _ a).1.1 fun σ _ k => (_root_.map_dvd (exists_map_of_cone_preserving σ) (dvd_of_common_eval_zero hq h (base_change_of_compatible_maps _ a).1 (bounded_complexity_of_subset h.1 subset_rfl)
    (relation_map_eq_comp _ A) e ((eval_map _ _ _).trans z) n)).trans ((relation_map_eq_comp ∅ A).galois_prime_set_estimate σ k).dvd)
theorem prime_factors_at_chart (h : SignedConeAction κ x) {p p' : GeneratedDegreeBound Ω 2} (hp : Prime p) (hp' : Prime p') (e : eval x p = 0) (e' : eval x p' = 0) (hq : Prime q)
    (projective_realization_bound : CommonFormallyEtaleHypersurfaceChart q) (hu : eval_two_relation_of_algebraic_coefficients q ⊆ is_algebraic_of_mem_adjoin_1 κ {u}) (d : p ∣ up Ω f q) (d' : p' ∣ up Ω f q) : Associated p p' := by_contra fun n => by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  obtain ⟨r, hr⟩ := (hp.irreducible.isRelPrime_iff_not_dvd.2 fun c => n (hp.associated_of_dvd hp' c)).mul_dvd d d'
  obtain ⟨c, hc⟩ := not_dvd_partial_derivative hq hq.squarefree dvd_rfl
  have j := h.exists_section_derivative_matrix f
  rw [DifferentialLieComparison.exists_section_derivative_matrix, RingHom.map_det] at j
  have g := Matrix.eq_zero_of_vecMul_eq_zero j (v := fun i => eval (f.cont_diff_at_complex_linear_apply x) (pderiv i q)) (funext fun i => by
    have := congrArg (eval x) ((eval_eq_zero_of_aeval_eq_zero_of_indep Ω f).pderiv_pull q i)
    rw [show (eval_eq_zero_of_aeval_eq_zero_of_indep Ω f).pull = up Ω f from rfl, hr] at this
    simpa [e, e', aeval_map_subtype_rename, Matrix.vecMul, dotProduct, Derivation.leibniz] using this.symm)
  exact hc (dvd_of_common_eval_zero (s := eval_two_relation_of_algebraic_coefficients q) hq projective_realization_bound (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous projective_realization_bound.2.pderiv fun z => hc (z ▸ dvd_zero q)).1 (bounded_complexity_of_subset projective_realization_bound.1 subset_rfl)
    (fun σ k => (exists_scalar_multiple_of_fixed σ projective_realization_bound.1 k).imp fun c h => ⟨h.1, by rw [← pderiv_map, h.2, pderiv_C_mul]⟩)
    (aeval_map_subtype_rename f x q ▸ eq_zero_of_pairing_vanishes d e) (congrFun g c) fun k => (h.cont_diff_at_complex_linear_apply f).not_subset_singleton_lift u (k.trans (quadratic_form_sub_le hu)))

theorem signed_cone_intertwining (d2 : 2 ≤ f.d) (h : SignedConeAction κ x) (m : point_lies_in_open f b q) (e : eval x q = 0) : eval_two_relation_of_algebraic_coefficients q ⊆ is_algebraic_of_mem_adjoin_1 κ (exists_intermediate_field_with_indep_generators x) := by
  obtain ⟨G, symmetric_shear_conjugation, g⟩ := exists_common_multiple_of_cone_action d2 b (h.smul (inv_ne_zero (h.eval_ne_zero_iff_eventually 0)))
  refine factorial_mem_prime_of_log_norm_bound symmetric_shear_conjugation fun σ a k => g _ (mem_open_of_bijective_reindex a m) ?_
  rw [show (x 0)⁻¹ • x = σ ∘ ((x 0)⁻¹ • x) from funext fun i => (k _ ⟨i, 0, (div_eq_inv_mul _ _).symm⟩).symm, eval_map_generated,
    show eval ((x 0)⁻¹ • x) q = 0 from (aeval_smul_of_homogeneous_3 m.2.1.2 _ _).trans (mul_eq_zero_of_right _ e), map_zero]
omit [CharZero κ] [IsAlgClosed Ω] in
theorem not_mem_range_of_order_neg (h : SignedConeAction κ x) (projective_realization_bound : CommonFormallyEtaleHypersurfaceChart q) (e : eval x q = 0) : ¬ eval_two_relation_of_algebraic_coefficients q ⊆ is_algebraic_of_mem_adjoin_1 κ ∅ := fun c =>
  (const projective_realization_bound c).elim fun A a => h A a.1 ((eval_map _ _ _).symm.trans (eq_zero_of_pairing_vanishes a.2.symm.dvd e))
theorem special_locus_singleton_extension (d2 : 2 ≤ f.d) (h : AlgebraicIndependent κ x) (m : point_lies_in_open f b q) (e : eval x q = 0) :
    ∃ u ∈ eval_two_relation_of_algebraic_coefficients q, u ∉ is_algebraic_of_mem_adjoin_1 κ ∅ ∧ eval_two_relation_of_algebraic_coefficients q ⊆ is_algebraic_of_mem_adjoin_1 κ {u} := by
  have n := not_mem_range_of_order_neg (.independent_restrictions_of_family h) m.2.1 e
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := Set.not_subset.1 n
  refine ⟨u, u1, mem_subfield_of_algebraic_sequence, fun d hd => by_contra fun c => ?_⟩
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := exists_branched_fibers_and_pullback m.1 m.2.1 fun k => head_not_mem_of_algebraic_independent h (quadratic_form_sub_le (signed_cone_intertwining d2 (.independent_restrictions_of_family h) m e) k)
  have p := signed_cone_action_of_subset m.1 m.2.1 n mixed_anticommutator_eq_scaled_delta y2
  have w := (signed_cone_intertwining d2 p m mixed_anticommutator_eq_scaled_delta).trans (quadratic_form_sub_le (frame_subset_closure_ratios (p.eval_ne_zero_iff_eventually 0)))
  exact y2 fun a ha => quadratic_form_sub_le (Set.pair_subset (mem_period_sub_iff _ hd) (mem_period_sub_iff _ u1))
    (exists_rescaled_parameter_bounds mem_subfield_of_algebraic_sequence c (Set.insert_subset (frame_subset_closure_ratios (p.eval_ne_zero_iff_eventually 0) ha) (Set.pair_subset (w hd) (w u1))))
theorem completion_limit_of_lie_relations (arithmetic_analytic_parametrization_base_change : polynomial_field_relation_condition_1) (hq : Prime q) (hq' : Prime q') (d : q ∣ up Ω f q') : eval_two_relation_of_algebraic_coefficients q' ⊆ adjoin κ (eval_two_relation_of_algebraic_coefficients q) := by
  rintro _ ⟨α, β, rfl⟩
  obtain ⟨p, p1, -, p2⟩ := (arithmetic_analytic_parametrization_base_change.1 Ω 2 (eval_eq_zero_of_aeval_eq_zero_of_indep Ω f)).1 q hq
  obtain ⟨c, hc⟩ := exists_base_coordinates_of_galois_stable_line (κ := adjoin κ (eval_two_relation_of_algebraic_coefficients q)) (a := q'.coeff α / q'.coeff β) fun σ =>
    (coeff_ratio_map (σ.restrictScalars κ).toAlgHom q' α β).symm.trans (linear_projection_smul_map ((p1.associated_of_dvd hq' ((p2 _).1 d)).symm.trans
      (p1.associated_of_dvd (prime_map_of_bijective σ.bijective hq') ((p2 _).1 (((bounded_complexity_of_subset hq.ne_zero subset_rfl).galois_prime_set_estimate _ fun c hc =>
        σ.commutes ⟨c, subset_adjoin _ _ hc⟩).symm.dvd.trans ((_root_.map_dvd _ d).trans (cone_map_up _ f q').dvd))))) α β)
  exact hc ▸ c.2

theorem exists_iterate_divisible_on_open (arithmetic_analytic_parametrization_base_change : polynomial_field_relation_condition_1) (d2 : 2 ≤ f.d) (b : ℕ) (h : AlgebraicIndependent κ x) {φ : Ω →ₐ[κ] Ω} (hφ : φ ∘ x = f.cont_diff_at_complex_linear_apply x)
    (bi : Function.Bijective φ) : ∃ l, 0 < l ∧ ∀ q, point_lies_in_open f b q → eval x q = 0 → q ∣ up Ω (f.pow l) (exists_map_of_cone_preserving (φ ^ l) q) := by
  obtain ⟨G, symmetric_shear_conjugation, g⟩ := exists_common_multiple_of_cone_action d2 b (.independent_restrictions_of_family h)
  have ex : ∀ q, point_lies_in_open f b q → eval x q = 0 → ∃ q', (point_lies_in_open f b q' ∧ eval x q' = 0) ∧ q ∣ up Ω f (exists_map_of_cone_preserving φ q') := fun q m e => by
    obtain ⟨p, p1, projection_eq_of_bracket_eq_zero, p2⟩ := (arithmetic_analytic_parametrization_base_change.1 Ω 2 (eval_eq_zero_of_aeval_eq_zero_of_indep Ω f)).1 q m.1
    have k : exists_map_of_cone_preserving φ (exists_map_of_cone_preserving (AlgEquiv.ofBijective φ bi).symm.toAlgHom p) = p :=
      MvPolynomial.ext _ _ fun α => by rw [coeff_map, coeff_map]; exact (AlgEquiv.ofBijective φ bi).apply_symm_apply _
    have d : q ∣ up Ω f p := (p2 p).2 dvd_rfl
    refine ⟨_, ⟨mem_open_of_bijective_reindex (AlgEquiv.ofBijective φ bi).symm.bijective ⟨p1, projection_eq_of_bracket_eq_zero m.2.1, fun i => (m.2.2 (1 + i)).imp fun r a =>
      ⟨a.1, a.2.1, (p2 _).1 (a.2.2.trans (by rw [DifferentialLieComparison.iterate_add_1, up_comp, DifferentialLieComparison.pow_one_1]; exact dvd_rfl))⟩⟩, bi.1 ?_⟩, k.symm ▸ d⟩
    rw [← eval_map_generated, k, hφ, ← aeval_map_subtype_rename, eq_zero_of_pairing_vanishes d e, map_zero]
  let S := {a : Associates (GeneratedDegreeBound Ω 2) // ∃ q, (point_lies_in_open f b q ∧ eval x q = 0) ∧ Associates.mk q = a}
  haveI : Finite S := (finite_prime_indices_dvd symmetric_shear_conjugation).subset (by rintro _ ⟨q, m, rfl⟩; exact Associates.mk_dvd_mk.2 (g q m.1 m.2))
  choose r r1 r2 using fun a : S => a.2
  have T : ∀ a : S, ∃ a' : S, r a ∣ up Ω f (exists_map_of_cone_preserving φ (r a')) := fun a => (ex _ (r1 a).1 (r1 a).2).elim fun q' k =>
    ⟨⟨_, q', k.1, rfl⟩, k.2.trans (_root_.map_dvd _ (_root_.map_dvd _ (Associates.mk_eq_mk_iff_associated.1 (r2 ⟨_, q', k.1, rfl⟩).symm).dvd))⟩
  choose T hT using T
  have inj : Function.Injective T := fun a a' e => by
    have m := mem_open_of_bijective_reindex bi (r1 (T a)).1
    obtain ⟨u, -, -, hu⟩ := special_locus_singleton_extension d2 (h.map' bi.1) m (by rw [eval_map_generated, (r1 _).2, map_zero])
    exact Subtype.ext ((r2 a).symm.trans ((Associates.mk_eq_mk_iff_associated.2 (prime_factors_at_chart (.independent_restrictions_of_family h) (r1 a).1.1 (r1 a').1.1
      (r1 a).2 (r1 a').2 m.1 m.2.1 hu (hT a) (e ▸ hT a'))).trans (r2 a')))
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm S, ∀ a, e a = T a := ⟨.ofBijective T (Finite.injective_iff_bijective.1 inj), fun _ => rfl⟩
  have it : ∀ n a, r a ∣ up Ω (f.pow n) (exists_map_of_cone_preserving (φ ^ n) (r ((e ^ n) a))) := fun n a => by
    induction n with
    | zero => rw [up_zero, pow_zero, pow_zero]; exact (MvPolynomial.map_id _).symm.dvd
    | succ n ih =>
      rw [DifferentialLieComparison.pow, up_comp, pow_succ, ← cone_action_mul, ← cone_map_up, pow_succ', Equiv.Perm.mul_apply, he]
      exact ih.trans (_root_.map_dvd _ (_root_.map_dvd _ (hT _)))
  refine ⟨orderOf e, orderOf_pos e, fun q m z => ?_⟩
  have a := Associates.mk_eq_mk_iff_associated.1 (r2 ⟨_, q, ⟨m, z⟩, rfl⟩)
  have := it (orderOf e) ⟨_, q, ⟨m, z⟩, rfl⟩
  rw [pow_orderOf_eq_one] at this
  exact a.symm.dvd.trans (this.trans (_root_.map_dvd _ (_root_.map_dvd _ a.dvd)))
omit [IsAlgClosed κ] [CharZero κ] [IsAlgClosed Ω] in
theorem bijective_pow_of_bijective {φ : Ω →ₐ[κ] Ω} (bi : Function.Bijective φ) (l : ℕ) : Function.Bijective (φ ^ l : Ω →ₐ[κ] Ω) :=
  AlgHom.coe_pow φ l ▸ bi.iterate l

theorem pull (h : AlgebraicIndependent κ x) {φ : Ω →ₐ[κ] Ω} (hφ : φ ∘ x = f.cont_diff_at_complex_linear_apply x) (bi : Function.Bijective φ) (hq : Prime q)
    (projective_realization_bound : CommonFormallyEtaleHypersurfaceChart q) (e : eval x q = 0) (hu : eval_two_relation_of_algebraic_coefficients q ⊆ is_algebraic_of_mem_adjoin_1 κ {u}) (al : eval_two_relation_of_algebraic_coefficients q ⊆ is_algebraic_of_mem_adjoin_1 κ (Set.range x)) (d : q ∣ up Ω f (exists_map_of_cone_preserving φ q))
    (hy : f.cont_diff_at_complex_linear_apply y = f.cont_diff_at_complex_linear_apply x) : ∃ σ : Ω ≃ₐ[κ] Ω, σ ∘ x = y ∧ ∀ c ∈ eval_two_relation_of_algebraic_coefficients q, σ (φ c) = φ c := by
  obtain ⟨Φ, rfl⟩ : ∃ Φ : Ω ≃ₐ[κ] Ω, φ = Φ.toAlgHom := ⟨.ofBijective φ bi, rfl⟩
  obtain ⟨τ, hτ⟩ := ValuedFieldExtensions_6.D.algebraic_adjoin_of_dimension_gap (k := κ) (y := x) (y' := y) (((RingHom.injective_iff_ker_eq_bot _).1 h).trans
    (eq_bot_iff.2 fun P hP => by_contra fun n => by
      obtain ⟨p, p1, p2⟩ := f.pull_is_integral P
      refine Ideal.comap_ne_bot_of_root_mem n hP p1.ne_zero p2 (eq_bot_iff.2 fun A a => ?_)
      exact (map_eq_zero_iff _ (h.map' bi.1)).1 (by rw [hφ, ← hy, ← f.aeval_pull]; exact a)).symm)
  haveI := (finite_special_locus q).to_subtype
  obtain ⟨σ, hσ⟩ := exists_preimage_of_color_reflection (H := {σ : Ω ≃ₐ[κ] Ω // σ ∘ x = x}) (fun σ (c : eval_two_relation_of_algebraic_coefficients q) => σ.1 c)
    ((Set.Finite.pi' fun c : eval_two_relation_of_algebraic_coefficients q => Polynomial.rootSet_finite (minpoly (adjoin κ (Set.range x)) c.1) Ω).subset (by
      rintro _ ⟨σ, rfl⟩ c
      refine (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (mem_closure_iff_is_algebraic.1 (al c.2)).isIntegral)).2 ?_
      exact (Polynomial.aeval_algHom_apply (⟨σ.1.toAlgHom.toRingHom, fun a => (adjoin_le_iff (T := fixedField (MulAction.stabilizer _ x))).2
        (by rintro _ ⟨i, rfl⟩ g; exact congrFun g.2 i) a.2 ⟨σ.1, σ.2⟩⟩ : Ω →ₐ[adjoin κ (Set.range x)] Ω) c.1 _).trans
        (by rw [minpoly.aeval, map_zero])))
    (fun σ => ⟨Φ⁻¹ * (τ * (σ.1 * Φ)), funext fun i => Φ.symm_apply_eq.2 (by
      have := map_polynomial_action (τ * σ.1).toAlgHom f x
      rw [show (τ * σ.1).toAlgHom ∘ x = y from (congrArg (τ ∘ ·) σ.2).trans hτ, hy, ← hφ] at this
      exact congrFun this i)⟩) (fun a b k => funext fun ⟨_, α, β, rfl⟩ => by
      have shifted_commutator_sandwich_eq_zero : ∀ c ∈ eval_two_relation_of_algebraic_coefficients (exists_map_of_cone_preserving Φ.toAlgHom q), (a.1⁻¹ * b.1).toAlgHom c = c := by
        rintro _ ⟨α, β, rfl⟩
        rw [coeff_ratio_map]
        exact a.1.symm_apply_eq.2 (τ.injective (Φ⁻¹.injective (congrFun k ⟨_, α, β, rfl⟩))).symm
      have mul_106 : (a.1⁻¹ * b.1).toAlgHom ∘ x = x := funext fun i => a.1.symm_apply_eq.2 ((congrFun b.2 i).trans (congrFun a.2 i).symm)
      have p := prime_map_of_bijective bi hq
      have := linear_projection_smul_map (prime_factors_at_chart (u := Φ u) (.independent_restrictions_of_family h) hq (prime_map_of_bijective (σ := (a.1⁻¹ * b.1).toAlgHom) (a.1⁻¹ * b.1).bijective hq) e
        (by have := eval_map_generated (a.1⁻¹ * b.1).toAlgHom x q; rwa [mul_106, e, map_zero] at this) p (base_change_of_compatible_maps _ projective_realization_bound).1
        (special_dimension_image_subset Φ.toAlgHom hu) d
        ((_root_.map_dvd _ d).trans (((bounded_complexity_of_subset p.ne_zero subset_rfl).up f).galois_prime_set_estimate _ shifted_commutator_sandwich_eq_zero).dvd)) α β
      rw [coeff_ratio_map] at this
      exact (a.1.symm_apply_eq.1 this).symm) ⟨1, rfl⟩
  exact ⟨τ * σ.1, (congrArg (τ ∘ ·) σ.2).trans hτ, fun c hc => Φ.symm_apply_eq.1 (congrFun hσ ⟨c, hc⟩)⟩

omit [CharZero κ] in
theorem marked_frame_lift_bijective {φ : Ω →ₐ[κ] Ω} (h : MarkedFrame.Lift f.F x φ) : Function.Bijective φ := ⟨φ.injective, fun a => by
  haveI : IsAlgClosed φ.fieldRange := .of_ringEquiv Ω _ (AlgEquiv.ofInjectiveField φ).toRingEquiv
  have k : a ∈ is_algebraic_of_mem_adjoin_1 κ φ.fieldRange := quadratic_form_sub_le (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, p1, p2⟩ := f.pull_is_integral (X i)
    refine mem_closure_iff_is_algebraic.2 (IsIntegral.isAlgebraic ⟨p.map (aeval fun j => (⟨φ (x j), subset_adjoin _ _ ⟨_, rfl⟩⟩ :
      adjoin κ (φ.fieldRange : Set Ω))).toRingHom, p1.map _, ?_⟩)
    have := congrArg (aeval x).toRingHom p2
    rw [Polynomial.hom_eval₂, map_zero] at this
    rw [Polynomial.eval₂_map, ← this]
    congr 1
    · refine ringHom_ext (fun c => ?_) fun j => ?_
      · exact (congrArg (algebraMap (adjoin κ (φ.fieldRange : Set Ω)) Ω) (aeval_C _ c)).trans (((aeval x).comp f.pull).commutes c).symm
      · exact (congrArg (algebraMap (adjoin κ (φ.fieldRange : Set Ω)) Ω) (aeval_X _ j)).trans ((h.app j).trans (congrArg (aeval x) (bind₁_X_right _ j)).symm)
    · exact (aeval_X _ _).symm) (mem_closure_iff_is_algebraic.2 (h.alg a))
  rw [mem_closure_iff_is_algebraic, adjoin_self] at k
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ _
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible k.isIntegral))
  exact c.2⟩

theorem intermediate_field_polynomial_criterion_8 : interfield_polynomial_condition := fun arithmetic_analytic_parametrization_base_change _ _ _ _ _ _ _ _ _ _ d b _ h => ⟨fun _ m e => ⟨fun _ c => mem_closure_iff_is_algebraic.1 (signed_cone_intertwining d (.independent_restrictions_of_family h) m e c),
  trace_one_ne_zero_of_finite_extension.2 ((special_locus_singleton_extension d h m e).imp fun _ k => ⟨subset_adjoin _ _ k.1, mt mem_closure_empty_iff_algebraic.2 k.2.1, k.2.2⟩)⟩,
  fun _ a bi => (exists_iterate_divisible_on_open arithmetic_analytic_parametrization_base_change d b h (funext a) bi).imp fun l k => ⟨k.1, fun q m e => ⟨k.2 q m e, fun _ ⟨α, β, c⟩ =>
    completion_limit_of_lie_relations arithmetic_analytic_parametrization_base_change m.1 (prime_map_of_bijective (bijective_pow_of_bijective bi l) m.1) (k.2 q m e) ⟨α, β, c ▸ (coeff_ratio_map _ q α β).symm⟩⟩⟩⟩
theorem analytic_continuation_condition_holds : annihilator_analytic_continuation := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h hq projective_realization_bound e t d _ hy => (trace_one_ne_zero_of_finite_extension.1 t).elim fun _ k =>
  pull h.ind (funext h.app) (marked_frame_lift_bijective h) hq projective_realization_bound e k.2.2 (fun c _ => mem_closure_iff_is_algebraic.2 (h.alg c)) d hy

end
end AlgebraicCoordinates_1.W

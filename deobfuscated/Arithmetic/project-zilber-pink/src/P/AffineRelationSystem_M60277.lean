import P.AevalPderivPolynomialAeval_M89825

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.polynomial_ideal_degree_condition
open Matrix MvPolynomial Function Filter Topology
open SiegelGeometry.F (Alg_100 polynomial_relation_ideal)
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} {w : Fin s → K} {n : ℕ}

lemma coefficient_property_of_finite_expansion {q : K} (h : AlgebraicIndependent ℚ w) (d : ¬ AlgebraicIndependent ℚ fun o : Option (Fin s) => o.elim q w) :
    ∃ Q : MvPolynomial (Option (Fin s)) ℚ, aeval (fun o : Option _ => o.elim q w) Q = 0 ∧
      aeval (fun o : Option _ => o.elim q w) (pderiv none Q) ≠ 0 := by
  have e : ∀ i : (Finset.univ.erase none : Finset (Option (Fin s))), ∃ a, i.1 = some a := fun i =>
    Option.ne_none_iff_exists'.1 (Finset.ne_of_mem_erase i.2)
  choose g hg using e
  obtain ⟨G, -, b⟩ := is_admissible_matrix.K.exists_polynomial_of_not_independent (k := ℚ) (x := fun o : Option (Fin s) => o.elim q w) (I := Finset.univ.erase none) (j := none)
    (by convert h.comp g fun a b c => Subtype.ext (by rw [hg, hg, c]) using 2 with i; rw [hg]; rfl) (by simp)
    fun c => d (c.comp (fun o => ⟨o, by simp⟩) fun a b c => congrArg Subtype.val c)
  exact ⟨G, b⟩
lemma exists_monic_relation_of_integral {σ : Type} {a : σ → K} {z : K} (h : IsIntegral (Algebra.adjoin ℚ (Set.range a)) z) :
    ∃ Q : Polynomial (MvPolynomial σ ℚ), Q.Monic ∧ Q.eval₂ (aeval a : _ →ₐ[ℚ] K) z = 0 := by
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨P, m, e⟩ := h
  obtain ⟨Q, rfl, -, m'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := ((aeval a).rangeRestrict : _ →ₐ[ℚ] _).toRingHom)
    (Polynomial.map_surjective _ (aeval a).rangeRestrict_surjective P) m
  rw [Polynomial.eval₂_map] at e
  exact ⟨Q, m', e⟩
variable (δ L₀ n) in
structure AffineRelationSystem (R : Set K) (x x₁ : Fin s → K) : Prop where
  sg : ∀ q ∈ iterated_ratio_closure δ L₀ n, q ∉ R → q⁻¹ ∈ R
  m : ∀ a, x a ∈ iterated_ratio_closure δ L₀ n ∧ x₁ a ∈ L₀ ∧ x₁ a ∈ R
  homogeneous_relation_matrix : ∀ x' : Fin s → K, (∀ a, x' a ∈ iterated_ratio_closure δ L₀ n ∧ x' a ∈ R) → transform_bivariate δ x' / transform_bivariate δ x ∈ R
lemma specialize_of_kernel_inclusion (j : K →+* ℂ) {y : L → ℂ} (h : y ∈ upper_half_plane_quadruple fun a : L => j a) : WittCoordinateLift y := fun P e =>
  aeval_eq_zero_of_specialization_2 h P ((is_admissible_matrix.galois_equivariant_correspondence_growth.polynomial_intertwine_of_linear j.toRatAlgHom _ P).trans (by rw [e, map_zero]))
lemma evaluation_eq_embedding (j : K →+* ℂ) {a : K} (m : a ∈ BoundedProductRing L) : ev (fun a : L => j a) a = j a :=
  (is_admissible_matrix.galois_equivariant_correspondence_growth.polynomial_intertwine_of_linear j.toRatAlgHom _ _).trans (congrArg j (aeval_representative_eq_self m))
lemma eval_frobenius_scaling (y : L → ℂ) (a : K) : eval y (MvPolynomial.map (algebraMap ℚ ℂ) (cont_diff_and_polynomial_of_linear_generators L a)) = ev y a := eval_map _ _ _

variable [Fintype L] {κ ι : Type} [Fintype κ] [Fintype ι] (j : K →+* ℂ) (π : κ → L) {I : Fin s → κ} {J : ι → κ}
lemma differentiable_at_of_commutes_with_i (sec : polynomial_atlas_analytic_regularity) (S : RationalBoxApproximation δ L₀ fun a => π (I a)) {m i e k : ℕ} (hL : iterated_ratio_closure δ L₀ (k * i + 1) ⊆ L) (p0 : ∀ c, (π c).1 ∈ L₀)
    (bas : GaloisRigidEquations (fun a : L => j a) (π ∘ I)) {h : MvPolynomial κ ℂ} {Ξ : (BoundedProjectionData s → κ → ℂ) → BoundedProjectionData s → ℂ} {C : ℝ} {η : κ → ℂ}
    (hη : η = (fun a : L => j a) ∘ π) (h0 : eval η h ≠ 0)
    (H : ∀ β w, FilteredRationalSection η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → projection_growth_bound A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e)
    (H0 : ∀ β, FilteredRationalSection η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0) :
    ∃ (g : MvPolynomial L ℂ) (f : (L → ℂ) → ℂ), eval (fun a : L => j a) g ≠ 0 ∧
      (∀ b ∉ polynomial_relation_ideal Alg_100 fun a : L => j a, ∃ y ∈ upper_half_plane_quadruple fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0) ∧
      ∀ y ∈ upper_half_plane_quadruple fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ upper_half_plane_quadruple (fun a : L => j a) → f y' = F y') ∧
        ∃ x, Top δ L₀ (elliptic_quotient_parameter y) (k * i) x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ elliptic_quotient_parameter y (x₁ a) ≤ B) →
          ‖f y‖ * elliptic_quotient_parameter y (π (J c)) ^ k * elliptic_quotient_parameter y (transform_bivariate δ x₁) ^ (3 ^ i * e) ≤
            |C| ^ k * B ^ (2 * s * (3 ^ i * e)) * elliptic_quotient_parameter y (transform_bivariate δ x) ^ (m * k + 3 ^ i * e) := by
  subst hη
  obtain ⟨g, symmetric_shear_conjugation, hg⟩ := sec s L _ _ bas
  choose! β evr_100 blm_100 def_100 using hg
  have exi_122 : ∀ y ∈ upper_half_plane_quadruple fun a : L => j a, eval y g ≠ 0 → β y (y ∘ π ∘ I) = y := fun y a b => ((blm_100 y a b).self_of_nhds a).symm
  have sp : ∀ q : L, ∃ Q : MvPolynomial (Option (Fin s)) ℚ, aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1) Q = 0 ∧
      aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1) (pderiv none Q) ≠ 0 := fun q =>
    coefficient_property_of_finite_expansion (bas.1.of_comp j.toRatAlgHom) fun c => (AlgebraicIndependent.option_iff.1 (by
      convert c.map' (f := j.toRatAlgHom) j.injective using 2 with o; cases o <;> rfl)).2 (bas.2 q)
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays using sp
  have eva_104 := fun q : L => aeval_mem_bounded_product_ring (L := L) (u := fun o : Option _ => o.elim q.1 fun a => (π (I a)).1)
    (Option.rec (mem_generated_algebra_iff_aeval q.2) fun a => mem_generated_algebra_iff_aeval (π (I a)).2) (pderiv none (Q q))
  have pre_100 : ∀ y : L → ℂ, AnalyticAt ℂ (fun y : L → ℂ => y ∘ π ∘ I) y := fun y =>
    analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.1 analyticAt_id _
  have ce : ∀ (P : MvPolynomial L ℂ) y, eval y P ≠ 0 → ∀ᶠ y' in 𝓝 y, eval y' P ≠ 0 := fun P y =>
    (continuous_eval P).continuousAt.eventually_ne
  have loc : ∀ y ∈ upper_half_plane_quadruple fun a : L => j a, eval y g ≠ 0 → eval y (rename π h) ≠ 0 → ∀ᶠ y' in 𝓝 y, y' ∈ upper_half_plane_quadruple (fun a : L => j a) →
      Ξ (fun z => β y' z ∘ π) (y' ∘ π ∘ I) = Ξ (fun z => β y z ∘ π) (y' ∘ π ∘ I) := fun y a b c => by
    filter_upwards [ce _ y b, ce _ y c, blm_100 y a b, (pre_100 y).continuousAt.eventually (evr_100 y a b).ev] with y' b' c' d1 d2 a'
    rw [eval_rename] at c'
    exact (H _ _ (d2.comp π) (by rwa [← d1 a'])).1 _ ((d2.lift_unique_of_jacobian (by rw [← d1 a']; exact blm_100 y' a' b')).fun_comp (· ∘ π))
  refine ⟨g * rename π h * ∏ q, MvPolynomial.map (algebraMap ℚ ℂ) (cont_diff_and_polynomial_of_linear_generators L (aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1)
    (pderiv none (Q q)))), fun y => Ξ (fun z => β y z ∘ π) (y ∘ π ∘ I) ^ k, ?_, fun b hb => ?_, fun y hy g1 => ?_⟩
  · simp only [map_mul, map_prod, eval_frobenius_scaling, eval_rename, evaluation_eq_embedding j (eva_104 _)]
    exact mul_ne_zero (mul_ne_zero symmetric_shear_conjugation h0) (Finset.prod_ne_zero_iff.2 fun q _ => (map_ne_zero j).2 (definable_formula_exists_arrays q))
  · have s1 := evr_100 _ constraint_entry_diag symmetric_shear_conjugation
    have e0 := exi_122 _ constraint_entry_diag symmetric_shear_conjugation
    have t := s1.1.continuousAt.tendsto
    rw [e0] at t
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := ((not_eventually.1 fun c => hb (def_100 _ constraint_entry_diag symmetric_shear_conjugation b c)).and_eventually (s1.2.and
      ((t.eventually (loc _ constraint_entry_diag symmetric_shear_conjugation (by rwa [eval_rename]))).and ((H _ _ (s1.comp π) (by rwa [e0])).2.1.continuousAt.eventually_ne
        (H0 _ (s1.comp π) (congrArg (· ∘ π) e0)))))).exists
    refine ⟨_, determinant_product_equations_of_fintype.1, map_zeta_ratio_inv_action, pow_ne_zero _ ?_⟩
    rwa [unit_equation_ratio_height_le determinant_product_equations_of_fintype.1, determinant_product_equations_of_fintype.2]
  simp only [map_mul, map_prod, eval_frobenius_scaling, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at g1
  obtain ⟨⟨g1, g2⟩, lift_compatibility_of_intertwining⟩ := g1
  have s1 := evr_100 y hy g1
  have e0 := exi_122 y hy g1
  obtain ⟨-, ana_103, norm_sq_mul_pow_le_sum_of_squares⟩ := H _ _ (s1.comp π) (by rwa [e0, ← eval_rename])
  refine ⟨⟨fun y' => Ξ (fun z => β y z ∘ π) (y' ∘ π ∘ I) ^ k, (ana_103.comp_of_eq (pre_100 y) rfl).pow k,
    (loc y hy g1 g2).mono fun y' a b => congrArg (· ^ k) (a b)⟩, ?_⟩
  have G : PairedRepresentationBounds δ L₀ (β y) (y ∘ π ∘ I) (k * i) := by
    have level_subgroup_of_matrix_and_polynomial : ∀ a, ev y a ≠ 0 → ∀ᶠ z in 𝓝 (y ∘ π ∘ I), ev (β y z) a ≠ 0 := fun a n =>
      (analytic_at_eval_two_witt_period s1.1 a).continuousAt.eventually_ne (show ev (β y (y ∘ π ∘ I)) a ≠ 0 by rw [e0]; exact n)
    filter_upwards [s1.ev, eventually_all.2 fun q => level_subgroup_of_matrix_and_polynomial _ (lift_compatibility_of_intertwining q (Finset.mem_univ q))] with z a b
    exact ⟨a.1, specialize_of_kernel_inclusion j a.2.self_of_nhds.1, fun q hq => S.aev_100 hL a.1 (a.2.mono fun z c => ⟨specialize_of_kernel_inclusion j c.1, fun a =>
      ((specialize_of_kernel_inclusion j c.1).val (π (I a))).trans (congrFun c.2 a)⟩) hq (bracket_quadratic_form_le ⟨q, hL (.inl hq)⟩) (b ⟨q, hL (.inl hq)⟩)⟩
  have V := (specialize_of_kernel_inclusion j hy).eigenvalue_valuation_eq_of_integral_left_mul (NormedField.toAbsoluteValue ℂ)
  obtain ⟨x, t⟩ := S.top V fun a c => mem_generated_algebra_iff_aeval (hL c)
  obtain ⟨x₀, t₀⟩ := S.top V (n := 0) fun a c => mem_generated_algebra_iff_aeval (hL (mono (by omega) c))
  refine ⟨x, t, fun c x₁ B vector_submodule_of_matrix hB => ?_⟩
  have b := S.bound hL G (T := ‖Ξ (fun z => β y z ∘ π) (y ∘ π ∘ I)‖ * elliptic_quotient_parameter y (π (J c))) (m := m) (i := i) (e := e)
    (mul_nonneg (norm_nonneg _) (V.nn _)) (abs_nonneg C) (fun A x a x1 analytic_bound_of_sum => by
      have := norm_sq_mul_pow_le_sum_of_squares A x a x1 (fun c c1 => (analytic_bound_of_sum _ (p0 c) ((congrArg norm (G.self_of_nhds.2.1.val (π c))).trans_le c1)).congr
        (G.mono fun z d => d.2.1.val _)) c
      rw [norm_mul, norm_mul, norm_pow, mul_assoc, e0, Function.comp_apply, ← (specialize_of_kernel_inclusion j hy).val] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) (x₀ := x₀) (x' := x) (by rw [e0]; exact t₀)
    (by rw [e0]; exact t) k le_rfl x (by rw [e0]; exact t)
  rw [e0] at b
  have d := pow_le_pow_left₀ (V.nn _) ((t₀.2 x₁ fun a => (hB a).1).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (g := fun _ => B ^ 2) (fun a _ => by positivity) fun a _ => pow_le_pow_left₀ (by positivity) (max_le vector_submodule_of_matrix (hB a).2) 2) (V.nn _))) (3 ^ i * e)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc] at d
  rw [norm_pow, ← mul_pow]
  refine (mul_le_mul_of_nonneg_left d (pow_nonneg (mul_nonneg (norm_nonneg _) (V.nn _)) k)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by ring)

lemma is_algebraic_of_forall_valuation_subrings (p1 : SiegelGeometry.F.scaled_corrections_mem_valuation_subring) (bounded_relation_complexity_of_section_coordinate : global_valuation_condition_4) (ib : number_field_valuation_hypothesis_1) (derivative_transformed_section : scalar_extension_hypothesis) (S : RationalBoxApproximation δ L₀ w) (hL : iterated_ratio_closure δ L₀ (n + 1) ⊆ L) (u : ι → L) {c₀ : ι}
    (u0 : (u c₀).1 = 1) {g : MvPolynomial L ℂ} {f : (L → ℂ) → ℂ} {C : ℝ} {k e e' a : ℕ} (C0 : 0 ≤ C) (symmetric_shear_conjugation : eval (fun a : L => j a) g ≠ 0)
    (nz : ∀ b ∉ polynomial_relation_ideal Alg_100 fun a : L => j a, ∃ y ∈ upper_half_plane_quadruple fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0)
    (H : ∀ y ∈ upper_half_plane_quadruple fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ upper_half_plane_quadruple (fun a : L => j a) → f y' = F y') ∧
      ∃ x, Top δ L₀ (elliptic_quotient_parameter y) n x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ elliptic_quotient_parameter y (x₁ a) ≤ B) →
        ‖f y‖ * elliptic_quotient_parameter y (u c) ^ k * elliptic_quotient_parameter y (transform_bivariate δ x₁) ^ e ≤ C * B ^ e' * elliptic_quotient_parameter y (transform_bivariate δ x) ^ a) :
    ∃ (z : K) (r : ℕ), z ≠ 0 ∧ 0 < r ∧ ∀ (R : Set L) (x x₁ : Fin s → L) c, AffineRelationSystem δ L₀ n (Subtype.val '' R) (x ·) (x₁ ·) →
      ∃ Q : Polynomial (MvPolynomial R ℚ), Q.Monic ∧ Q.eval₂ (aeval fun r : R => r.1.1 : _ →ₐ[ℚ] K)
        (z * (u c ^ k * transform_bivariate δ (x₁ ·) ^ e * (transform_bivariate δ (x ·))⁻¹ ^ a) ^ r) = 0 := by
  classical
  have pr := (p1 L Alg_100 fun a => j a).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have r1 : ∀ q ∈ iterated_ratio_closure δ L₀ (n + 1), q ∈ BoundedProductRing L := fun q c => mem_generated_algebra_iff_aeval (hL c)
  have le : ∀ y ∈ upper_half_plane_quadruple fun a : L => j a, ∀ q ∈ L, elliptic_quotient_parameter y q ≤ 1 + ‖y‖ := fun y hy q hq =>
    (congrArg norm ((specialize_of_kernel_inclusion j hy).val ⟨q, hq⟩)).trans_le ((norm_le_pi_norm y _).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨A, b, exi_122, hb⟩ := bounded_relation_complexity_of_section_coordinate L _ g f (e' + a) C pr (not_mem_relation_ideal_of_eval_ne_zero constraint_entry_diag symmetric_shear_conjugation) fun y hy g1 => ⟨by
    obtain ⟨x, t, norm_sq_mul_pow_le_sum_of_squares⟩ := (H y hy g1).2
    have V := (specialize_of_kernel_inclusion j hy).eigenvalue_valuation_eq_of_integral_left_mul (NormedField.toAbsoluteValue ℂ)
    have := norm_sq_mul_pow_le_sum_of_squares c₀ w _ (le_add_of_nonneg_right (norm_nonneg y)) fun a => ⟨S.mem a, le y hy _ (hL (S.mem' _ a))⟩
    rw [u0, S.tendsto_of_flat_valuation_transfer, show elliptic_quotient_parameter y 1 = 1 from V.one, one_pow, one_pow, mul_one, mul_one] at this
    rw [pow_add, ← mul_assoc]
    exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (V.nn _) (le y hy _ (hL (S.derivation_of_witt_relations fun a => (t.1 a).1))) a)
      (by positivity)), (H y hy g1).1⟩
  let τ := {t : Set L × (Fin s → L) × (Fin s → L) × ι // AffineRelationSystem δ L₀ n (Subtype.val '' t.1) (t.2.1 ·) (t.2.2.1 ·)}
  let G : τ → K := fun t => u t.1.2.2.2 ^ k * transform_bivariate δ (t.1.2.2.1 ·) ^ e * (transform_bivariate δ (t.1.2.1 ·))⁻¹ ^ a
  have m1 := fun t : τ => r1 _ (S.derivation_of_witt_relations fun a => mono n.zero_le (t.2.m a).2.1)
  have dot_product_singleton_words := fun t : τ => S.derivation_of_witt_relations fun a => (t.2.m a).1
  have ad_cube_apply_eq_ad_apply := fun t : τ => r1 _ (S.inv' _ _ (dot_product_singleton_words t))
  have number_field_polynomial_data_2 := fun t : τ => mul_mem (pow_mem (mem_generated_algebra_iff_aeval (u t.1.2.2.2).2) k) (pow_mem (m1 t) e)
  obtain ⟨z, map_zeta_ratio_inv_action, z0, r, tendsto_inv_pow_at_top_zero, hz⟩ := derivative_transformed_section L τ (fun a => j a) A b (fun t => cont_diff_and_polynomial_of_linear_generators L (G t)) (fun t => t.1.1) (by
    obtain ⟨y, hy, evr_100, f1⟩ := nz b exi_122
    exact not_mem_relation_ideal_of_eval_ne_zero hy fun c => f1 (by rw [(hb y hy evr_100).2, c, zero_div])) exi_122 fun t => by
      obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := ib L _ (A * MvPolynomial.map (algebraMap ℚ ℂ) (cont_diff_and_polynomial_of_linear_generators L (G t))) b t.1.1 pr exi_122 fun B =>
        ⟨C * max 1 B ^ e' * max 1 B ^ a, fun y hy evr_100 hB => by
          obtain ⟨x, exists_nonarchimedean_product_approximation, norm_sq_mul_pow_le_sum_of_squares⟩ := (H y hy (hb y hy evr_100).1).2
          have V := (specialize_of_kernel_inclusion j hy).eigenvalue_valuation_eq_of_integral_left_mul (NormedField.toAbsoluteValue ℂ)
          have hB' : ∀ q ∈ Subtype.val '' t.1.1, elliptic_quotient_parameter y q ≤ max 1 B := by
            rintro _ ⟨q, hq, rfl⟩
            exact (congrArg norm ((specialize_of_kernel_inclusion j hy).val q)).trans_le ((hB q hq).trans (le_max_right _ _))
          obtain ⟨f1, f2⟩ := S.valuation_transform_split V r1 (fun a => x a ∉ Subtype.val '' t.1.1) fun a => (exists_nonarchimedean_product_approximation.1 a).1
          have map_ring_bifiltration_exp_mul_exp := hB' _ (t.2.homogeneous_relation_matrix _ fun a => ⟨f1 a, by split_ifs with c; exacts [c, t.2.sg _ (exists_nonarchimedean_product_approximation.1 a).1 c]⟩)
          rw [div_eq_mul_inv, show elliptic_quotient_parameter y _ = _ from V.mul _ (r1 _ (S.derivation_of_witt_relations f1)) _ (ad_cube_apply_eq_ad_apply t)] at map_ring_bifiltration_exp_mul_exp
          have lie_bracket_matrix_intertwine := (mul_le_mul_of_nonneg_right (f2.trans_le (mul_le_of_le_one_left (V.nn _) (Finset.prod_le_one₀
            (fun a _ => by split_ifs <;> positivity) fun a _ => by
              split_ifs; exacts [le_rfl, pow_le_one₀ (V.nn _) (exists_nonarchimedean_product_approximation.1 a).2]))) (V.nn _)).trans map_ring_bifiltration_exp_mul_exp
          rw [map_mul, eval_frobenius_scaling, mul_div_right_comm, ← (hb y hy evr_100).2, norm_mul, show ‖ev y (G t)‖ = _ from
            V.mul _ (number_field_polynomial_data_2 t) _ (pow_mem (ad_cube_apply_eq_ad_apply t) a), V.mul _ (pow_mem (mem_generated_algebra_iff_aeval (u _).2) k) _ (pow_mem (m1 t) e), V.pow (mem_generated_algebra_iff_aeval (u _).2),
            V.pow (m1 t), V.pow (ad_cube_apply_eq_ad_apply t), ← mul_assoc, ← mul_assoc]
          refine (mul_le_mul_of_nonneg_right (norm_sq_mul_pow_le_sum_of_squares _ _ _ (le_max_left 1 B) fun a => ⟨(t.2.m a).2.1, hB' _ (t.2.m a).2.2⟩)
            (pow_nonneg (V.nn _) a)).trans ?_
          rw [mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (V.nn _) (V.nn _)) lie_bracket_matrix_intertwine a) (by positivity)⟩
      exact ⟨Q, bracket_quadratic_form_le, fun y hy evr_100 => by have := definable_formula_exists_arrays y hy evr_100; rwa [map_mul, eval_frobenius_scaling] at this⟩
  obtain ⟨z, rfl⟩ : z ∈ j.fieldRange := (Subfield.closure_le.2 (by rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩)) map_zeta_ratio_inv_action
  refine ⟨z, r, fun c => z0 (by rw [c, map_zero]), tendsto_inv_pow_at_top_zero, fun R x x₁ c o => ?_⟩
  have := hz ⟨(R, x, x₁, c), o⟩
  rw [Set.image_eq_range] at this
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_monic_relation_of_integral this
  refine ⟨Q, bracket_quadratic_form_le, j.injective ?_⟩
  rw [Polynomial.hom_eval₂, map_zero, map_mul, map_pow, ← definable_formula_exists_arrays]
  congr 1
  exacts [RingHom.ext fun P => (is_admissible_matrix.galois_equivariant_correspondence_growth.polynomial_intertwine_of_linear j.toRatAlgHom _ P).symm,
    congrArg (j z * · ^ r) (evaluation_eq_embedding j (mul_mem (number_field_polynomial_data_2 ⟨(R, x, x₁, c), o⟩) (pow_mem (ad_cube_apply_eq_ad_apply ⟨(R, x, x₁, c), o⟩) a))).symm]

end finite_scale_index.Z.polynomial_ideal_degree_condition

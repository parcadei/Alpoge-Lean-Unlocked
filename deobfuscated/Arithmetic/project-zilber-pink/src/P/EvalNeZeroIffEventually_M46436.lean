import P.ContDiffClmApplyOfContDiff_M31260

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ}
theorem cartier_image_smul (θ : A → κ → ℂ) (c₀ : κ) (a : A) : F.exists_intermediate_field_with_indep_generators θ c₀ a = (θ a c₀)⁻¹ • θ a := by
  ext c; simp [F.exists_intermediate_field_with_indep_generators, div_eq_inv_mul]
theorem homogeneous_relation_of_projective_image {𝒯 : Finset (Finset κ)} (hm : F.ProjectiveImageCriterion X θ 𝒯) (hd : F.ideal_locus_condition θ F.Alg_100 X) {x : κ → ℂ} {c₀ : κ}
    (h1 : x c₀ = 1) (hT : ∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) (hr : ∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
      Over F.Alg_100 P → (∀ τ ∈ X, eval (θ τ) P = 0) → eval x P = 0) : ∃ q ∈ X, θ q c₀ ≠ 0 ∧ F.exists_intermediate_field_with_indep_generators θ c₀ q = x := by
  obtain ⟨q, hq, s, hs, e⟩ := hm.image x (fun h => by simp [h] at h1) hT fun k P hP h0 => by
    refine Submodule.span_induction (p := fun Q _ => eval x Q = 0) (fun Q h => hr k Q h.1 h.2.1 h.2.2) (map_zero _)
      (fun _ _ _ _ a b => by rw [map_add, a, b, add_zero]) (fun c _ _ a => by rw [smul_eval, a, mul_zero]) (hd k P hP h0)
  have h2 : s * θ q c₀ = 1 := by rw [← h1, e]; rfl
  refine ⟨q, hq, right_ne_zero_of_mul_eq_one h2, ?_⟩
  rw [cartier_image_smul, e, (eq_inv_of_mul_eq_one_left h2)]
theorem over_finset_prod {σ : Type} (K : Subfield ℂ) (T : Finset σ) : Over K (∏ i ∈ T, MvPolynomial.X i : MvPolynomial σ ℂ) :=
  spec_stalk_over_iff.2 ⟨∏ i ∈ T, MvPolynomial.X i, by simp⟩
theorem ultrafilter_limit_condition.eval_ne_zero_iff_eventually {x : ℕ → κ → ℂ} {ξ : κ → ℂ} (h : ultrafilter_limit_condition K 𝒰 x ξ) {P : MvPolynomial κ ℂ} (hP : Over K P) :
    eval ξ P ≠ 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), eval (x m) P ≠ 0 := by
  rw [Ne, h P hP]; exact Ultrafilter.eventually_not.symm
theorem theta_specialization_of_eventually_ne_zero {𝒯 : Finset (Finset κ)} (hm : F.ProjectiveImageCriterion X θ 𝒯) (hd : F.ideal_locus_condition θ F.Alg_100 X) (hK : F.Alg_100 ≤ K) {p : ℕ → A}
    (hp : ∀ m, p m ∈ X) {c₀ : κ} {T : Finset κ} (hT : T ∈ 𝒯)
    (ev : ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 ∧ ∏ i ∈ T, θ (p m) i ≠ 0) {ξ : κ → ℂ}
    (h : ultrafilter_limit_condition K 𝒰 (fun m => F.exists_intermediate_field_with_indep_generators θ c₀ (p m)) ξ) : ∃ q ∈ X, θ q c₀ ≠ 0 ∧ F.exists_intermediate_field_with_indep_generators θ c₀ q = ξ := by
  refine homogeneous_relation_of_projective_image hm hd ?_ ⟨T, hT, ?_⟩ fun k P a b c => (h P fun m => hK (b m)).2 (Eventually.of_forall fun m => ?_)
  · have := (h (MvPolynomial.X c₀ - 1) (spec_stalk_over_iff.2 ⟨MvPolynomial.X c₀ - 1, by simp⟩)).2
      (ev.mono fun m y => by simp [F.exists_intermediate_field_with_indep_generators, y.1])
    simpa [sub_eq_zero] using this
  · have := (h.eval_ne_zero_iff_eventually (over_finset_prod K T)).2 (ev.mono fun m y => by
      simp only [map_prod, eval_X, F.exists_intermediate_field_with_indep_generators]
      exact Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 y.2 i hi) y.1)
    simpa only [map_prod, eval_X] using this
  · simp only [cartier_image_smul, homogeneous_ideal_vanishes_smul a, c _ (hp m), mul_zero]
theorem exists_eventually_nonzero_theta_product [Fintype κ] {𝒯 : Finset (Finset κ)} (hm : F.ProjectiveImageCriterion X θ 𝒯) (𝒰 : Ultrafilter ℕ) {p : ℕ → A} (hp : ∀ m, p m ∈ X) :
    ∃ c₀, ∃ T ∈ 𝒯, ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 ∧ ∏ i ∈ T, θ (p m) i ≠ 0 := by
  obtain ⟨c₀, -, h1⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun c m => θ (p m) c ≠ 0)
    Set.finite_univ).1 (Eventually.of_forall fun m => (Function.ne_iff.1 (hm.ne _ (hp m))).imp fun _ h => ⟨trivial, h⟩)
  obtain ⟨T, hT, h2⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun T m => ∏ i ∈ T, θ (p m) i ≠ 0)
    𝒯.finite_toSet).1 (Eventually.of_forall fun m => hm.exists_bounded_eliminant_of_invariant_family _ (hp m))
  exact ⟨c₀, T, hT, h1.and h2⟩
theorem homogeneous_eval_over_field {κ' : Type} {p : ℕ → A} {q : A} {c₀ : κ} (h : ultrafilter_limit_condition K 𝒰 (fun m => F.exists_intermediate_field_with_indep_generators θ c₀ (p m)) (F.exists_intermediate_field_with_indep_generators θ c₀ q))
    (h0 : θ q c₀ ≠ 0) {P : MvPolynomial κ' ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (o : Over K P) (π : κ' → κ)
    {t : κ' → ℂ} (ht : ∀ i, t i ∈ K) : eval (fun i => θ q (π i) * t i) P = 0 ↔
      ∀ᶠ m in (𝒰 : Filter ℕ), eval (fun i => θ (p m) (π i) * t i) P = 0 := by
  have e : ∀ a, θ a c₀ ≠ 0 → (eval (fun i => F.exists_intermediate_field_with_indep_generators θ c₀ a (π i) * t i) P = 0 ↔ eval (fun i => θ a (π i) * t i) P = 0) :=
    fun a ha => by
      have : (fun i => F.exists_intermediate_field_with_indep_generators θ c₀ a (π i) * t i) = (θ a c₀)⁻¹ • fun i => θ a (π i) * t i := by
        ext i; simp only [F.exists_intermediate_field_with_indep_generators, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, homogeneous_ideal_vanishes_smul hP, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero ha))]
  have ev : ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 :=
    ((h.eval_ne_zero_iff_eventually (variable_over_subfield K c₀)).1 (by simp [F.exists_intermediate_field_with_indep_generators, h0])).mono fun m y z => by simp [F.exists_intermediate_field_with_indep_generators, z] at y
  have := h.is_homogeneous_bind_bihomogeneous (fun i => MvPolynomial.X (π i) * C (t i)) (fun i => (variable_over_subfield K _).mul (constant_over_subfield (ht i))) P o
  simp only [map_mul, eval_X, eval_C] at this
  rw [← e q h0, this]
  exact eventually_congr (ev.mono fun m y => e _ y)
theorem exists_finite_vanishing_test_1 {𝓕 : Set (A → ℂ)} (hN : F.NoetherianHeightHypotheses X 𝓕) {T : Set (A → ℂ)} (hT : T ⊆ 𝓕) :
    ∃ s ⊆ T, s.Finite ∧ ∀ τ ∈ X, (∀ f ∈ s, f τ = 0) → ∀ f ∈ T, f τ = 0 := by
  obtain ⟨Y, ⟨s, hs, hf, rfl⟩, hm⟩ := hN.wf {Y | ∃ s ⊆ T, s.Finite ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, Set.empty_subset _, Set.finite_empty, rfl⟩ (by rintro _ ⟨s, hs, -, rfl⟩; exact ⟨s, hs.trans hT, rfl⟩)
  refine ⟨s, hs, hf, fun τ h h' f hf' => ?_⟩
  have := hm (y := {τ ∈ X | ∀ f' ∈ insert f s, f' τ = 0}) ⟨_, Set.insert_subset hf' hs, hf.insert f, rfl⟩
    fun τ h => ⟨h.1, fun f' h' => h.2 f' (Or.inr h')⟩
  exact (this ⟨h, h'⟩).2 f (Or.inl rfl)
end

theorem analytic_condition_of_matrix_hypotheses (G : ValuationGrowthHypotheses) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) : analytic_coordinate_differentiability_condition := by
  intro g r M c 𝒯 hg K 𝒰 p hK hQ hp
  obtain ⟨⟨h_arg_14064, hm⟩, hd⟩ := b.finite_index_condition_24 g r M c 𝒯 hg
  refine ⟨fun p' hp' => ?_, fun 𝔲 D => ⟨fun q hq c₀ h0 h => ⟨hq, fun f hf => ?_⟩, fun q h => ⟨?_, fun q' h' => h.sign_product_identity h'⟩⟩⟩
  · obtain ⟨c₀, T, hT, ev⟩ := exists_eventually_nonzero_theta_product hm 𝒰 hp
    obtain ⟨h_loc_21981, T', hT', eval_sum_eq_zero_map⟩ := exists_eventually_nonzero_theta_product hm 𝒰 hp'
    obtain ⟨ξ, hξ⟩ := (k.differential_data _ K 𝒰 (fun m => Sum.elim (F.exists_intermediate_field_with_indep_generators (co M) c₀ (p m)) (F.exists_intermediate_field_with_indep_generators (co M) h_loc_21981 (p' m))) hK).1
    obtain ⟨q, a1, a2, a3⟩ := theta_specialization_of_eventually_ne_zero hm hd hQ hp hT ev (hξ.comp Sum.inl)
    obtain ⟨q', evr_100, blm_100, def_100⟩ := theta_specialization_of_eventually_ne_zero hm hd hQ hp' hT' eval_sum_eq_zero_map (hξ.comp Sum.inr)
    refine ⟨q, a1, q', evr_100, c₀, h_loc_21981, a2, blm_100, ?_⟩
    rw [a3, def_100]
    convert hξ using 1
    ext (_ | _) <;> rfl
  · obtain ⟨e, P, h1, h2, rfl⟩ := ((b.group_admissibility g r M c 𝒯 hg 𝔲 D).2.1 K).1 hf
    simpa using homogeneous_eval_over_field h h0 h1 h2 id (t := fun _ => 1) fun _ => K.one_mem
  · obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_finite_vanishing_test_1 (D.algebra_tower_comparison G) (T := {f ∈ F.complex_point_set D.θ K | f q = 0})
      fun f hf => complex_point_set_mono_3 _ (Set.subset_univ _) hf.1
    exact ((eventually_all_finite s2).2 fun f hf => (h.2 f (s1 hf).1).1 (s1 hf).2).mono fun m y =>
      ⟨hp m, fun f hf h0 => mul_vec_eq_zero_of_det_ne_zero _ (hp m) y f ⟨hf, h0⟩⟩

theorem exists_countable_alg_closed_superset_finite_basis (s : Finset ℂ) : ∃ (n : ℕ) (κ : Fin n → ℂ) (K : Subfield ℂ), AlgebraicIndependent ℚ κ ∧
    IsAlgClosed K ∧ Countable K ∧ (∀ j, κ j ∈ K) ∧ (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) ∧
    (s : Set ℂ) ⊆ K := by
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid ℚ ℂ).exists_isBasis (s : Set ℂ) (Set.subset_univ _)
  obtain ⟨h1, h2, h3⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hI
  have := (s.finite_toSet.subset h2).fintype
  let e := (Fintype.equivFin I).symm
  have hr : Set.range (fun j => (e j : ℂ)) = I := by
    rw [show (fun j => (e j : ℂ)) = Subtype.val ∘ e from rfl, Set.range_comp, e.range_eq_univ]; simp
  have hc : Countable (Subfield.closure I) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max I).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  have hs : ∀ x ∈ Algebra.adjoin ℚ I, x ∈ Subfield.closure I := fun x hx =>
    Algebra.adjoin_induction (fun x h => Subfield.subset_closure h) (fun q => SubfieldClass.ratCast_mem _ q)
      (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) hx
  refine ⟨_, fun j => e j, (algebraicClosure (Subfield.closure I) ℂ).toSubfield, h1.comp e e.injective,
    (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed,
    ((Algebraic.countable (Subfield.closure I) ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype,
    fun j => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨_, Subfield.subset_closure (e j).2⟩ : Subfield.closure I)),
    fun t ht => by rw [hr]; exact mem_algebraicClosure_iff.1 ht, fun t ht => mem_algebraicClosure_iff.2 ?_⟩
  obtain ⟨P, hP, h⟩ := h3 t ht
  let f : Algebra.adjoin ℚ I →+* Subfield.closure I := (Algebra.adjoin ℚ I).val.toRingHom.codRestrict _ fun x => hs x x.2
  have hf : Function.Injective f := fun a b e => Subtype.ext (congrArg Subtype.val e :)
  exact ⟨P.map f, (Polynomial.map_ne_zero_iff hf).2 hP, by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h⟩

theorem analytic_bound_of_valuation_extension (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (b : ComplexMatrixHypotheses) (tendsto_inv_prime_pow_zero : analytic_coordinate_differentiability_condition) (em : valuation_extension_assumption) : analytic_coordinate_field_condition := by
  intro cls st homogeneous_coeff_of_weighted_homogeneous g
  refine ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (b.analytic_number_field_condition g) (ThresholdIndexedPath.eve_100 (b.admissible_submodule_condition_1 g) (ThresholdIndexedPath.eve_100 (b.module_compatibility g) (ThresholdIndexedPath.eve_100 (em g) (homogeneous_coeff_of_weighted_homogeneous g))))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, mu, al, em, core⟩ r 𝔲 D V hV hc
  by_contra hinf
  have hs : D.Spec := (al r 𝔲 D).1
  obtain ⟨s, norm_dot_product_sq_le⟩ := ((G.f.level_subgroup_1 _ _ (theta_coordinate_value_pow_four_transform g r) D.θ).1 V hV.1).1
  obtain ⟨n, κ, K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le⟩ := exists_countable_alg_closed_superset_finite_basis s
  have is_adic_complete_span_singleton : F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.complex_point_set D.θ K) V := closed_mono_coefficients (Subfield.closure_le.2 card_orthogonal_set_le) norm_dot_product_sq_le
  have VX : V ⊆ theta_coordinate_value_pow_four_transform g r := by obtain ⟨T, -, rfl⟩ := is_adic_complete_span_singleton; exact fun _ h => h.1
  have BinaryPolynomial_1 := G.f.binary_polynomial_1 _ _ _ D.θ D.𝒯 D.model
  have period_lattice_transform := b.group_admissibility g r M c 𝒯 hg
  have sub : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, F.matrix_domain_condition (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family (D.exists_column_choice_for_det_product K T) := fun T hT => (BinaryPolynomial_1.2 (period_lattice_transform 𝔲 D).1 K mul_106 T hT).1
  let W := Set.Infinite.natEmbedding _ hinf
  have opt : ∀ m, ∀ T ∈ V, (W m).1 ⊆ D.exists_column_choice_for_det_product K T → D.laurent_linear_map (D.exists_column_choice_for_det_product K T) ≤ D.laurent_linear_map (W m).1 → (W m).1 = D.exists_column_choice_for_det_product K T :=
    fun m T hT h1 h2 => by
      by_contra eva_108
      exact absurd ((W m).2.2.2 _ (sub T (VX hT)) (h1.ssubset_of_ne eva_108) (point_closure_subset_closed is_adic_complete_span_singleton hT)) (not_lt.2 h2)
  choose p p1 p2 using fun m => BinaryPolynomial_1.1 (W m).1 K (W m).2.1 (Set.countable_coe_iff.1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
  have coordinate_condition_comp : ∀ m, p m ∈ V := fun m => (W m).2.2.1 (p1 m)
  have hp : ∀ m, p m ∈ theta_coordinate_value_pow_four_transform g r := fun m => VX (coordinate_condition_comp m)
  have hlo_145 : ∀ m, (W m).1 = D.exists_column_choice_for_det_product K (p m) := fun m => opt m _ (coordinate_condition_comp m) (p2 m) (by
    have e1 : D.laurent_linear_map (W m).1 = D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le (p m)) - D.mollify_support_and_fderiv (W m).1 :=
      ((G.f.finite_place_chordal_laws _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs).2.1 K mul_106 _ (hp m)).2 _ (p1 m) (p2 m)
    have e2 : D.mollify_support_and_fderiv (W m).1 ≤ D.mollify_support_and_fderiv (D.exists_column_choice_for_det_product K (p m)) := D.support_bound_mono G (p2 m)
    rw [e1, dist_le_of_observable_family_close.chart_difference_formula G hs K (hp m)]
    omega)
  have pl := tendsto_inv_prime_pow_zero g r M c 𝒯 hg K (hyperfilter ℕ) p ad_mul_vec_eq_inclusion_mul_ad_mul_projection (algebraic_closure_le_factor_field K) hp
  obtain ⟨q₀, hq₀, h_arg_12856, -, c₀, h_le_2325, n0, -, h_arg_13944⟩ := pl.1 p hp
  have graded_fraction_index_bound : ultrafilter_limit_condition K (hyperfilter ℕ) (fun m => F.exists_intermediate_field_with_indep_generators (co M) c₀ (p m)) (F.exists_intermediate_field_with_indep_generators (co M) c₀ q₀) := h_arg_13944.comp Sum.inl
  have h_loc_4383 := ((pl.2 𝔲 D).1 q₀ hq₀ c₀ n0 graded_fraction_index_bound).pow_mul_mem_of_span_mul_le is_adic_complete_span_singleton (Eventually.of_forall coordinate_condition_comp)
  let φ : IteratedIdealBounds r ℚ →ₗ[ℚ] IteratedIdealBounds (r + n) ℚ :=
    { toFun := fun S => (adjoin_right_coordinate_eq_one r n)ᵀ * S * adjoin_right_coordinate_eq_one r n
      map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp }
  have hu : ∀ S', S' ∈ 𝔲.map φ ↔ ∃ S ∈ 𝔲, S' = (adjoin_right_coordinate_eq_one r n)ᵀ * S * adjoin_right_coordinate_eq_one r n := fun S' =>
    ⟨fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩, fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩⟩
  obtain ⟨𝔮, T₀, a1, a2, a3, le_one_sub_inv_mul⟩ := (st _ _ _ _ _ hc D.symm).2.2.2 n _ hu
  obtain ⟨D'⟩ := mu (r + n) _ (is_symm_of_rational_block l a2 a1.2.1)
  obtain ⟨γ, hγ, matrix_relation_of_mem⟩ := le_one_sub_inv_mul q₀ ⟨h_loc_4383, hq₀⟩
  have hq := matrix_action_mem_of_maps_le G l (germ_computable_of_mem l hγ) hq₀
  obtain ⟨t, t0, exists_unique_adic_variable_lift⟩ := (((b.adm_100 g r M c 𝒯 hg).mem γ).1 hγ).2 q₀ hq₀
  generalize arithmeticAction_1 γ.1 q₀ = q at matrix_relation_of_mem hq exists_unique_adic_variable_lift
  have n1 : co M q c₀ ≠ 0 := by rw [exists_unique_adic_variable_lift]; exact mul_ne_zero t0 n0
  have eval_append_rename_right : F.exists_intermediate_field_with_indep_generators (co M) c₀ q₀ = F.exists_intermediate_field_with_indep_generators (co M) c₀ q := by
    ext i; simp only [F.exists_intermediate_field_with_indep_generators, exists_unique_adic_variable_lift, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  rw [eval_append_rename_right] at graded_fraction_index_bound
  have lim := (pl.2 𝔲 D).1 q hq c₀ n1 graded_fraction_index_bound
  have hw : ∀ (k : ℕ) j, ∃ w, ex (w / 2) = κ j + k := fun k j => by
    have h0 : κ j + k ≠ 0 := fun h => shifted_commutator_sandwich_eq_zero.transcendental j (by
      rw [eq_neg_of_add_eq_zero_left h]; exact (isAlgebraic_nat k).neg)
    refine ⟨Complex.log (κ j + k) / (Real.pi * I), ?_⟩
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [ex, ← Complex.exp_log h0, Complex.exp_log h0]
    convert Complex.exp_log h0 using 2
    field_simp
  choose w hw using hw
  obtain ⟨e1, e2⟩ := em r 𝔲 D n _ D' κ hu shifted_commutator_sandwich_eq_zero K w mul_106 scaled_product_le_scaled_sq connected_invariant_open_comparison hw
  obtain ⟨k, hk⟩ := (e2 q hq).2
  obtain ⟨π, τ, h_loc_19901, h_loc_1502⟩ := e1 k
  have lim' : D'.TwoPointTestFunction F.Alg_100 (hyperfilter ℕ) (fun m => exists_map_of_aeval_eq_zero_iff (p m) (w k)) (exists_map_of_aeval_eq_zero_iff q (w k)) := ⟨(h_loc_1502 q hq).1, fun f hf => by
    obtain ⟨e, P, h1, h2, rfl⟩ := ((b.group_admissibility g (r + n) M c 𝒯 hg _ D').2.1 F.Alg_100).1 hf
    have x := homogeneous_eval_over_field graded_fraction_index_bound n1 h1 (fun m => algebraic_closure_le_factor_field K (h2 m)) π h_loc_19901
    simp only [funext (h_loc_1502 q hq).2, fun m => funext (h_loc_1502 _ (hp m)).2]
    exact x⟩
  have cS := dist_le_of_observable_family_close.orbit_image_closed G (al _ _ D').1 (⟨𝔮, T₀, a1, a2, rfl⟩ : D'.is_subalgebra_orbit_image _)
  have key := core _ _ D' _ _ _ (fun m => (h_loc_1502 _ (hp m)).1) lim'
    ((st _ _ _ _ _ a3 D'.symm).1 _ (point_closure_subset_closed cS (mem_orbit_closure_of_mem _ (a1.mem_auxiliary_sequence_of_small_range.2 (matrix_relation_of_mem _)))))
  have bounded_complexity_of_uniform_implication : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, D.mollify_support_and_fderiv (D.exists_column_choice_for_det_product K T) = exi_111 K (D.θ T) := fun T hT => (((period_lattice_transform 𝔲 D).2.1 K).2.2 T hT).2.2.1 mul_106
  have fin : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (W m).1 = D.exists_column_choice_for_det_product K q := by
    filter_upwards [key, ((pl.2 𝔲 D).2 q lim).1] with m x y
    refine opt m q (lim.pow_mul_mem_of_span_mul_le is_adic_complete_span_singleton (Eventually.of_forall coordinate_condition_comp)) (by rw [hlo_145]; exact point_closure_subset_closed (coordinate_constraint_closed _ _ _ _) y) ?_
    rw [dimension_difference_eq_rank_sub_finrank G l (al _ _ D') (h_loc_1502 q hq).1, dimension_difference_eq_rank_sub_finrank G l (al _ _ D') (h_loc_1502 _ (hp m)).1] at x
    obtain ⟨mixed_anticommutator_eq_scaled_delta, -⟩ := (e2 q hq).1 k
    obtain ⟨y2, h_le_4472⟩ := (e2 _ (hp m)).1 k
    have distinguished_value_2 := dist_le_of_observable_family_close.finrank_eq_lift_bound l (al r 𝔲 D) hq
    have h_loc_9460 := dist_le_of_observable_family_close.finrank_eq_lift_bound l (al r 𝔲 D) (hp m)
    rw [hlo_145, dist_le_of_observable_family_close.chart_difference_formula G hs K hq, dist_le_of_observable_family_close.chart_difference_formula G hs K (hp m), bounded_complexity_of_uniform_implication q hq, bounded_complexity_of_uniform_implication _ (hp m)]
    omega
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m hm m' hm' => ?_) fin
  exact W.injective (Subtype.ext (hm.trans hm'.symm))
end is_admissible_matrix

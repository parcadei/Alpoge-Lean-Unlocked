module
public import P.ChartDenPowMemSpanMinors_M19866
public import P.PolynomialConditionOfDivisorSpaces_M11396

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open MvPolynomial w_arith.number_field_valuation_condition_1 TensorProduct valuation_level_condition

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ProjectiveChartData R K g}
  {k : Type} [Field k] (ρ : F.ResidueFieldSpecialization k)

structure LocalizedReductionModel (h : R) (T : Type) [CommRing T] [Algebra ρ.Red T] where
  [algebra : Algebra (localization_relation_of_weighted_sum_eq_zero K h) T]
  algebraMap_eq : ∀ r, algebraMap (localization_relation_of_weighted_sum_eq_zero K h) T (algebraMap R _ r) = algebraMap ρ.Red T (ρ.red r)
  patch : CompatibleCoordinateModel F (localization_relation_of_weighted_sum_eq_zero K h)
  approximate_translations_of_small_range : approximate_root_translation_type F (localization_relation_of_weighted_sum_eq_zero K h) T
  binary_polynomial_map_1 : polynomial_index_translation_test_family approximate_translations_of_small_range
  good : filtration_condition F (localization_relation_of_weighted_sum_eq_zero K h) T
  standard : patch.LargeParameterHypotheses approximate_translations_of_small_range
  patch_polynomial_condition : patch.admissible_index_measure binary_polynomial_map_1
  one_condition_of_char_two : binary_polynomial_map_1.root_translation_condition F.rank

variable {ρ}

abbrev LocalizedReductionModel.lifted_constraint_subspace {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T] [Algebra k T]
    [IsScalarTower k ρ.Red T] (P : LocalizedReductionModel ρ h T) : ProjectiveImageCriterion (F.nonzero_of_avoids_subgroup ρ) T :=
  letI := P.algebra
  { polynomial_ring_eq := localization_relation_of_weighted_sum_eq_zero K h
    Lift := witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord
    Total := T ⊗[localization_relation_of_weighted_sum_eq_zero K h] witt_transform_of_linear_independent (localization_relation_of_weighted_sum_eq_zero K h) F.coord
    ring_of_integers_algebra := inferInstanceAs (Algebra R (localization_relation_of_weighted_sum_eq_zero K h))
    approximate_translations_of_small_range := P.approximate_translations_of_small_range
    coord := IsScalarTower.toAlgHom k ρ.Red T
    base_eq_coord_red := fun r => (congrArg (fun f : localization_relation_of_weighted_sum_eq_zero K h →+* T => f (algebraMap R _ r))
      P.standard.1).trans (P.algebraMap_eq r)
    smooth := P.patch.localization_comp_eq
    polynomial_instance := P.patch.polynomial_instance
    univariate_coordinate_grading := P.patch.univariate_coordinate_grading
    binary_polynomial_map_1 := P.binary_polynomial_map_1
    one_condition_of_char_two := P.one_condition_of_char_two }

def exists_specialization_data_of_is_unit : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g)
    (k : Type) [Field k] (ρ : F.ResidueFieldSpecialization k) (i : F.Open) (E : Fin g → F.rank_condition_eq) (h : R)
    (T : Type) [CommRing T] [Algebra ρ.Red T] (j : T →ₐ[ρ.Red] FractionRing ρ.Red),
    Function.Injective j → F.den i * F.minor E ∣ h → IsUnit (algebraMap ρ.Red T (ρ.red h)) →
      Nonempty (LocalizedReductionModel ρ h T)

theorem specialization_data_of_unit_1 (h₁ : polynomial_bound_substitution_condition) (h₂ : polynomial_transfer_condition_2) (h₃ : polynomial_point_of_reduction_compatibility)
    (h₄ : point_transfer_of_evaluation_ideal_degree) (h₅ : large_parameter_data_of_filtration) (h₆ : admissible_index_measure_of_large_parameters) (h₇ : root_translation_of_admissible_measure) :
    exists_specialization_data_of_is_unit := by
  intro R K _ _ _ g F k _ ρ i E h T _ _ j hj hd hu
  have h0 : h ≠ 0 := by
    rintro rfl
    simpa using hu.map j
  have := (h₁ R K F.injective h h0).1
  let φ : localization_relation_of_weighted_sum_eq_zero K h →+* T := IsLocalization.Away.lift (g := (algebraMap ρ.Red T).comp ρ.red) h hu
  have hφ : ∀ r, φ (algebraMap R _ r) = algebraMap ρ.Red T (ρ.red r) :=
    fun r => IsLocalization.Away.lift_eq h hu r
  let := φ.toAlgebra
  let := ((j : T →+* FractionRing ρ.Red).comp φ).toAlgebra
  obtain ⟨π, -⟩ := h₂ R K g F i E h h0 hd
  obtain ⟨e, he⟩ := π.exists_point (FractionRing ρ.Red) (algebraMap _ _)
  have hr := h₃ R K g F k ρ i h (FractionRing ρ.Red) h0 ((dvd_mul_right _ _).trans hd) fun r =>
    (congrArg j (hφ r)).trans (j.commutes _)
  have hg : filtration_condition F (localization_relation_of_weighted_sum_eq_zero K h) T := h₄ _ K _ T (FractionRing ρ.Red) F.coord F.selected_coordinate_ne_zero_of_minor_ne_zero
    F.origin F.order ⟨j, fun _ => rfl⟩ e hj he π.eventually_filtration_succ_eq
    (fun c => have := π.smooth c; inferInstance) hr (π.frobenius_lift_approximation T)
  obtain ⟨𝒟, h_loc_11149⟩ := h₅ R K g F _ T π hg
  obtain ⟨μ, hμ⟩ := h₆ R K g F _ T π 𝒟 hg h_loc_11149
  exact ⟨⟨hφ, π, 𝒟, μ, hg, h_loc_11149, hμ, h₇ R K g F _ T π 𝒟 μ hg h_loc_11149 hμ⟩⟩

theorem polynomial_reduction_of_ring_conditions (h₁ : polynomial_bound_substitution_condition) (h₂ : exists_compatible_root_translation_morphism_1)
    (h₃ : derivation_compatible_of_root_translation) (h₄ : polynomial_translation_property) (hg : 0 < g) {h h' : R} {T T' : Type}
    [CommRing T] [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] [CommRing T']
    [Algebra ρ.Red T'] [Algebra k T'] [IsScalarTower k ρ.Red T'] (P : LocalizedReductionModel ρ h T)
    (P' : LocalizedReductionModel ρ h' T') (j : T →ₐ[ρ.Red] T') (hj : Function.Injective j) (h0 : h' ≠ 0)
    (hd : h ∣ h') : ∃ φ : P.lifted_constraint_subspace.ProjectivePresentationMap P'.lifted_constraint_subspace, ∀ w, φ.map_additive_coeffs w = j w := by
  let := P.algebra
  let := P'.algebra
  have := (h₁ R K F.injective h (ne_zero_of_dvd_ne_zero h0 hd)).1
  let β := Subalgebra.inclusion ((h₁ R K F.injective h' h0).2 h hd)
  have hβ : (j : T →+* T').comp (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) T) =
      (algebraMap (localization_relation_of_weighted_sum_eq_zero K h') T').comp (β : localization_relation_of_weighted_sum_eq_zero K h →+* localization_relation_of_weighted_sum_eq_zero K h') :=
    IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun r => by
      simp [P.algebraMap_eq, P'.algebraMap_eq])
  obtain ⟨φ, e₁, e₂, hφ⟩ := h₂ R K g F _ T P.patch _ T' P'.patch P.approximate_translations_of_small_range P'.approximate_translations_of_small_range β j
    (fun _ => rfl) (RingHom.congr_fun hβ) P.standard P'.standard
  have e₃ : ∀ r, φ.onBase (algebraMap R _ r) = algebraMap R _ r := fun r => by
    rw [e₁]
    exact β.commutes r
  have e₄ : ∀ w, φ.map_additive_coeffs w = j w := RingHom.congr_fun e₂
  exact ⟨⟨φ, e₃, fun a => (e₄ _).trans (j.commutes a), fun a b hab =>
    hj ((e₄ a).symm.trans (hab.trans (e₄ b))),
    h₃ R K g F _ T P.patch _ T' P'.patch P.approximate_translations_of_small_range P'.approximate_translations_of_small_range P.binary_polynomial_map_1 P'.binary_polynomial_map_1 φ P.good
      P.standard P'.standard P.patch_polynomial_condition P'.patch_polynomial_condition e₃ hφ,
    h₄ R K g F _ T P.patch _ T' P'.patch P.approximate_translations_of_small_range P'.approximate_translations_of_small_range φ hg e₃ hφ⟩, e₄⟩

theorem degree_compatibility_of_char_zero [CharZero K] (h₁ : polynomial_bound_substitution_condition) (h₂ : graded_scaling_extends_to_fraction_field)
    (h₃ : exists_root_translation_lifting_scaling) (h₄ : root_translation_derivation_and_det_condition) (hg : 0 < g) {h : R}
    (P : LocalizedReductionModel ρ h (FractionRing ρ.Red)) (h0 : h ≠ 0) (Γ : P.lifted_constraint_subspace.approximate_translations_of_small_range.CompatibleDegreeFamilies)
    (hΓ : letI := P.algebra; degree_family_compatible (𝒟 := P.approximate_translations_of_small_range) Γ) (t : kˣ) :
    Nonempty (P.lifted_constraint_subspace.GradedScalingLift Γ t) := by
  let := P.algebra
  have := (h₁ R K F.injective h h0).1
  obtain ⟨s, σ, hs, hσ⟩ := h₂ k ρ.Red (FractionRing ρ.Red) ρ.grade t
  let u := Units.map (algebraMap k (FractionRing ρ.Red)).toMonoidHom t
  have hu : ∀ d : ℤ, ((u ^ d : (FractionRing ρ.Red)ˣ) : FractionRing ρ.Red) =
      algebraMap k _ ((t : k) ^ d) := fun d => by simp [u]
  have hr : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      σ (algebraMap (localization_relation_of_weighted_sum_eq_zero K h) _ (algebraMap R _ r)) =
        (u : FractionRing ρ.Red) ^ d * algebraMap (localization_relation_of_weighted_sum_eq_zero K h) _ (algebraMap R _ r) := by
    intro d r hd
    rw [P.algebraMap_eq, hσ, hs d _ (ρ.reduction_mem_chart d r hd), Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply, map_pow]
    rfl
  obtain ⟨φ, e, hφ⟩ := h₃ R K g F _ _ P.patch P.approximate_translations_of_small_range h Γ u σ P.standard hΓ hr
  obtain ⟨c₁, c₂⟩ := h₄ R K g F _ _ P.patch P.approximate_translations_of_small_range P.binary_polynomial_map_1 u φ hg P.good P.standard
    P.patch_polynomial_condition (e ▸ hr) hφ
  rw [hu] at c₁ c₂
  refine ⟨⟨φ, s, hs, fun a => (RingHom.congr_fun e _).trans (hσ a), fun d v wed_100 => ?_, ?_, c₂⟩⟩
  · change φ.onFun (P.approximate_translations_of_small_range.red v) = algebraMap k (FractionRing ρ.Red) _ • P.approximate_translations_of_small_range.red v
    rw [P.standard.2.1, hφ.1 d 1 v ((hΓ.2 d v).1 wed_100), map_one, hu, smul_tmul', smul_eq_mul]
  · have : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (F.nonzero_of_avoids_subgroup ρ).constant_zero) = 1 := by
      simp [ProjectiveChartData.nonzero_of_avoids_subgroup]
    rw [this]
    exact c₁

variable (ρ) in
abbrev prime_polynomial_index : Type := {p : F.Open × (Fin g → F.rank_condition_eq) // ρ.red (F.minor p.2) ≠ 0}

def prime_polynomial_index.prime_polynomial_index_coefficient (a : prime_polynomial_index ρ) : R := F.den a.1.1 * F.minor a.1.2

theorem prime_polynomial_index.reduced_indexed_coefficient_ne_zero (a : prime_polynomial_index ρ) : ρ.red a.prime_polynomial_index_coefficient ≠ 0 := by
  rw [prime_polynomial_index.prime_polynomial_index_coefficient, map_mul]
  exact mul_ne_zero (ρ.den_reduction_ne_zero _) a.2

theorem independent_evaluation_criterion (h : chart_den_pow_mem_span_minors) {A : Type} [CommRing A] [IsDomain A] (x : R →+* A)
    (i : F.Open) (hx : x (F.den i) ≠ 0) : ∃ E, x (F.minor E) ≠ 0 := by
  obtain ⟨m, hm⟩ := h R K g F i
  by_contra! hE
  have : Ideal.span (Set.range F.minor) ≤ RingHom.ker x :=
    Ideal.span_le.2 (by rintro _ ⟨E, rfl⟩; exact hE E)
  exact pow_ne_zero m hx (by simpa using this hm)

theorem exists_localization_lift {S A : Type} (T : Type) [CommRing S] [CommRing A] [CommRing T]
    [Algebra S T] (x : S →+* A) (s : S) [IsLocalization.Away s T] (hs : IsUnit (x s)) :
    ∃ y : T →+* A, ∀ w, y (algebraMap S T w) = x w :=
  ⟨IsLocalization.Away.lift s hs, IsLocalization.Away.lift_eq s hs⟩

theorem LocalizedReductionModel.split (h₁ : adjoint_spectral_condition_of_filtration) {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T]
    [Algebra k T] [IsScalarTower k ρ.Red T] (P : LocalizedReductionModel ρ h T) : P.lifted_constraint_subspace.binary_polynomial_map_1.MatrixSplittingConditions :=
  letI := P.algebra
  h₁ R K g F _ _ P.patch P.approximate_translations_of_small_range P.binary_polynomial_map_1 P.good P.standard P.patch_polynomial_condition

theorem LocalizedReductionModel.exists_lift_of_reduction (h₁ : exists_independent_specialized_translates) {h : R} {T : Type} [CommRing T]
    [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] (P : LocalizedReductionModel ρ h T) {A : Type}
    [Field A] (y : T →+* A) :
    (∃ e : P.lifted_constraint_subspace.approximate_translations_of_small_range.exists_chart_for_parameter_fiber P.lifted_constraint_subspace.approximate_translations_of_small_range.origin →+* A, ∀ w, e (algebraMap _ _ w) = y w) ∧
      ∃ β : Fin (F.nonzero_of_avoids_subgroup ρ).rank → (F.nonzero_of_avoids_subgroup ρ).Func, LinearIndependent A fun b =>
        P.lifted_constraint_subspace.binary_polynomial_map_1.specialization_at_marked_point y (P.lifted_constraint_subspace.approximate_translations_of_small_range.translation_linear_map (P.lifted_constraint_subspace.binary_polynomial_map_1.func (β b))) :=
  letI := P.algebra
  h₁ R K g F _ _ P.patch P.approximate_translations_of_small_range P.binary_polynomial_map_1 P.good P.standard P.patch_polynomial_condition A y
    (by simpa using (map_ne_zero (y.comp (algebraMap k T))).2 ρ.cast_ne_zero_1)

theorem LocalizedReductionModel.fraction_ring_product_criterion [CharZero K] [Fintype (prime_polynomial_index ρ)] (h₁ : polynomial_bound_substitution_condition)
    (h₂ : graded_scaling_extends_to_fraction_field) (h₃ : exists_root_translation_lifting_scaling) (h₄ : root_translation_derivation_and_det_condition) (h₅ : multivariate_polynomial_condition_4)
    (h₆ : divisor_space_polynomial_system_condition) (hg : 0 < g)
    (G : LocalizedReductionModel ρ (∏ a : prime_polynomial_index ρ, a.prime_polynomial_index_coefficient) (FractionRing ρ.Red))
    (h0 : ∏ a : prime_polynomial_index ρ, a.prime_polynomial_index_coefficient ≠ 0) : ∃ Γ : G.lifted_constraint_subspace.approximate_translations_of_small_range.CompatibleDegreeFamilies,
      (∀ f i, algebraMap R (localization_relation_of_weighted_sum_eq_zero K _) (F.frame f i) ∈ Γ.graded_pieces 1) ∧
        ∀ t, Nonempty (G.lifted_constraint_subspace.GradedScalingLift Γ t) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, F.scale (algebraMap R K (∏ a : prime_polynomial_index ρ, a.prime_polynomial_index_coefficient)) =
      2 ^ e * algebraMap R K (∏ a : prime_polynomial_index ρ, a.prime_polynomial_index_coefficient) := by
    refine Finset.prod_induction _ (fun r => ∃ e : ℕ,
      F.scale (algebraMap R K r) = 2 ^ e * algebraMap R K r) ?_ ⟨0, by simp⟩ fun a _ => ?_
    · rintro a b ⟨d, hd⟩ ⟨e, he⟩
      exact ⟨d + e, by rw [map_mul, map_mul, hd, he]; ring⟩
    · obtain ⟨d, hd⟩ := F.exists_power_bound a.1.1
      refine ⟨d + (F.zero_value + g * F.unit_value_1), ?_⟩
      rw [prime_polynomial_index.prime_polynomial_index_coefficient, map_mul, map_mul, hd, (h₆ R K g F _ G.patch).1]
      ring
  let := G.algebra
  have := (h₁ R K F.injective _ h0).1
  obtain ⟨Γ, hΓ⟩ := h₅ R K g F _ _ G.patch G.approximate_translations_of_small_range _ e he G.standard
  exact ⟨Γ, fun f i => (hΓ.1 1 _).2 (by rw [zpow_one]; exact F.componentwise_identity f i),
    degree_compatibility_of_char_zero h₁ h₂ h₃ h₄ hg G h0 Γ hΓ⟩

set_option maxHeartbeats 800000 in
theorem specialization_of_polynomial_system_1 (h₁ : polynomial_bound_substitution_condition) (h₂ : exists_specialization_data_of_is_unit) (h₃ : exists_compatible_root_translation_morphism_1)
    (h₄ : derivation_compatible_of_root_translation) (h₅ : polynomial_translation_property) (h₆ : graded_scaling_extends_to_fraction_field)
    (h₇ : exists_root_translation_lifting_scaling) (h₈ : root_translation_derivation_and_det_condition) (h₉ : chart_den_pow_mem_span_minors) (h₁₀ : polynomial_degree_growth)
    (h₁₁ : adjoint_spectral_condition_of_filtration) (h₁₂ : exists_independent_specialized_translates) (h₁₃ : multivariate_polynomial_condition_4) (h_arg_672 : divisor_space_polynomial_system_condition) :
    exists_regular_reconstruction := by
  intro R K _ _ _ _ _ g hg F k _ ρ ⟨i₀⟩
  classical
  obtain ⟨E₀, h_loc_16118⟩ := independent_evaluation_criterion h₉ ρ.red i₀ (ρ.den_reduction_ne_zero i₀)
  let H : R := ∏ a : prime_polynomial_index ρ, a.prime_polynomial_index_coefficient
  have hH : ρ.red H ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => a.reduced_indexed_coefficient_ne_zero
  have h_ne_zero_173 : H ≠ 0 := fun h => hH (by rw [h, map_zero])
  have hunit : ∀ w : ρ.Red, w ≠ 0 → IsUnit (algebraMap ρ.Red (FractionRing ρ.Red) w) :=
    fun w hw => IsUnit.mk0 _ (by simpa using hw)
  have hdvd : ∀ a : prime_polynomial_index ρ, a.prime_polynomial_index_coefficient ∣ H :=
    fun a => Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  obtain ⟨G⟩ := h₂ R K g F k ρ i₀ E₀ H (FractionRing ρ.Red) (AlgHom.id _ _) Function.injective_id
    (hdvd ⟨(i₀, E₀), h_loc_16118⟩) (hunit _ hH)
  obtain ⟨Loc, _, _, _, _, _⟩ : ∃ (Loc : prime_polynomial_index ρ → Type) (_ : ∀ a, CommRing (Loc a))
      (_ : ∀ a, Algebra ρ.Red (Loc a)) (_ : ∀ a, Algebra k (Loc a))
      (_ : ∀ a, IsScalarTower k ρ.Red (Loc a)),
      ∀ a, IsLocalization.Away (ρ.red a.prime_polynomial_index_coefficient) (Loc a) :=
    ⟨fun a => Localization.Away (ρ.red a.prime_polynomial_index_coefficient), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩
  let j : ∀ a : prime_polynomial_index ρ, Loc a →ₐ[ρ.Red] FractionRing ρ.Red :=
    fun a => ⟨IsLocalization.Away.lift (ρ.red a.prime_polynomial_index_coefficient) (hunit _ a.reduced_indexed_coefficient_ne_zero),
      IsLocalization.Away.lift_eq _ _⟩
  have hj : ∀ a, Function.Injective (j a) := fun a =>
    (IsLocalization.lift_injective_iff _).2 fun x y => by
      rw [(IsFractionRing.injective ρ.Red (FractionRing ρ.Red)).eq_iff,
        (IsLocalization.injective (Loc a)
          (powers_le_nonZeroDivisors_of_noZeroDivisors a.reduced_indexed_coefficient_ne_zero)).eq_iff]
  have hP := fun a : prime_polynomial_index ρ => h₂ R K g F k ρ a.1.1 a.1.2 a.prime_polynomial_index_coefficient _ (j a) (hj a) dvd_rfl
    (IsLocalization.Away.algebraMap_isUnit (ρ.red a.prime_polynomial_index_coefficient))
  have P := fun a => (hP a).some
  choose res hres using fun a => polynomial_reduction_of_ring_conditions h₁ h₃ h₄ h₅ hg (P a) G (j a) (hj a) h_ne_zero_173
    (hdvd a)
  obtain ⟨Γ, hΓ, hs⟩ := G.fraction_ring_product_criterion h₁ h₆ h₇ h₈ h₁₃ h_arg_672 hg h_ne_zero_173
  refine ⟨{
    Gen := FractionRing ρ.Red
    Index := prime_polynomial_index ρ
    Loc := Loc
    gen := G.lifted_constraint_subspace
    loc := fun a => (P a).lifted_constraint_subspace
    res := res
    generator_indices_eq := IsFractionRing.injective ρ.Red _
    exists_ltwo_coordinate := fun z hz => h₁₀ R K g F k ρ _ z fun i E hE => ?_
    jacobian_coord_is_unit := fun f => hunit _ (ρ.jacobian_reduction_ne_zero f)
    split := fun a => (P a).split h₁₁
    augmented_atlas_filtration := Γ
    map_frame_mem_one := hΓ
    unit_action := fun t => (hs t).some }, ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := hz ⟨(i, E), hE⟩
    obtain ⟨n, v, wed_100⟩ := IsLocalization.Away.surj (ρ.red (prime_polynomial_index.prime_polynomial_index_coefficient ⟨(i, E), hE⟩)) w
    refine ⟨n, v, ?_⟩
    have := congrArg (j ⟨(i, E), hE⟩) wed_100
    rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, mul_comm] at this
    rw [hres]
    exact this
  · intro A _ x i E hx hE
    refine ⟨Set.univ, Ideal.span_univ, fun c _ => ?_⟩
    let a : prime_polynomial_index ρ := ⟨(i, E), hE⟩
    have ha : IsUnit (x (ρ.red a.prime_polynomial_index_coefficient)) := hx
    obtain ⟨y, hy⟩ := exists_localization_lift (Loc a) ((algebraMap A (Localization.Away c)).comp x)
      (ρ.red a.prime_polynomial_index_coefficient) (by rw [RingHom.comp_apply]; exact ha.map _)
    exact ⟨a, y, hy⟩
  · intro A _ x i hx
    obtain ⟨E, hE⟩ := independent_evaluation_criterion h₉ (x.comp ρ.red) i hx
    let a : prime_polynomial_index ρ := ⟨(i, E), fun h => hE (by rw [RingHom.comp_apply, h, map_zero])⟩
    have ha : IsUnit (x (ρ.red a.prime_polynomial_index_coefficient)) := IsUnit.mk0 _ (by
      rw [prime_polynomial_index.prime_polynomial_index_coefficient, map_mul, map_mul]
      exact mul_ne_zero hx hE)
    obtain ⟨y, hy⟩ := exists_localization_lift (Loc a) x _ ha
    exact ⟨a, y, hy, (P a).exists_lift_of_reduction h₁₂ y⟩

end w_arith.AbelianHeights_1.PolynomialAlgebra_1

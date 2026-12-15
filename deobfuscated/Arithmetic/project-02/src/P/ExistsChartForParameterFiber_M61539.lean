import P.FinitePadicDifferentialData_M98757

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1.PolynomialAdjunction
open CategoryTheory SmoothCurve_1 AlgebraicGeometry Limits
variable {R F K : Type} [CommRing R] [IsDomain R] [Field F] [Field K] [Algebra R F] [IsFractionRing R F] [Algebra F K]
  [Algebra R K] [IsScalarTower R F K]

def subalgebra_compatibility (S : Subalgebra R K) (S' : Subalgebra F K) : Prop :=
  S ≤ S'.restrictScalars R ∧ ∀ z ∈ S', ∃ r : R, r ≠ 0 ∧ algebraMap R K r * z ∈ S

def subalgebra_compatibility.exi_102 {S : Subalgebra R K} {S' : Subalgebra F K} (h : subalgebra_compatibility S S') : S →+* S' :=
  S.val.toRingHom.codRestrict S' fun z => h.1 z.2

theorem subalgebra_compatibility.exists_column_choice_for_det_product {S : Subalgebra R K} {S' : Subalgebra F K} (h : subalgebra_compatibility S S') : letI := h.exi_102.toAlgebra
    IsLocalization ((nonZeroDivisors R).map (algebraMap R S)) S' := by
  let := h.exi_102.toAlgebra
  refine (isLocalization_iff _ _).2 ⟨?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩
  · rintro ⟨_, r, hr, rfl⟩
    have : algebraMap S S' (algebraMap R S r) = algebraMap F S' (algebraMap R F r) :=
      Subtype.ext (IsScalarTower.algebraMap_apply R F K r)
    rw [this]
    exact (IsLocalization.map_units F ⟨r, hr⟩).map _
  · obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := h.2 z z.2
    exact ⟨(⟨_, hr⟩, ⟨_, r, mem_nonZeroDivisors_of_ne_zero tendsto_inv_pow_at_top_zero, rfl⟩), Subtype.ext (mul_comm _ _)⟩
  · have e' : (a : K) = b := congrArg (fun z : S' => (z : K)) e
    rw [Subtype.ext e']

theorem subalgebra_compatibility.exists_simple_lie_algebra_realization {S : Subalgebra R K} {S' : Subalgebra F K} (h : subalgebra_compatibility S S') :
    IsPullback (spec h.exi_102) (spec (algebraMap F S')) (spec (algebraMap R S)) (spec (algebraMap R F)) := by
  let := h.exi_102.toAlgebra
  have := h.exists_column_choice_for_det_product
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization (algebraMap R S)
    (algebraMap F S') (RingHom.ext fun r => Subtype.ext (IsScalarTower.algebraMap_apply R F K r).symm)
    (nonZeroDivisors R))

theorem adjoin_singleton_compatible (φ : K) : subalgebra_compatibility (Algebra.adjoin R {φ}) (Algebra.adjoin F {φ}) := by
  refine ⟨Algebra.adjoin_le (Algebra.subset_adjoin (R := F)), fun z hz => ?_⟩
  induction hz using Algebra.adjoin_induction with
  | mem y hy => exact ⟨1, one_ne_zero, by simpa using Algebra.subset_adjoin hy⟩
  | algebraMap a =>
    obtain ⟨⟨p, q⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) a
    refine ⟨q, nonZeroDivisors.ne_zero q.2, ?_⟩
    rw [IsScalarTower.algebraMap_apply R F K, ← map_mul, mul_comm, h, ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ _
  | add y w _ _ hy hw =>
    obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := hy
    obtain ⟨s, s0, hs⟩ := hw
    refine ⟨r * s, mul_ne_zero tendsto_inv_pow_at_top_zero s0, ?_⟩
    convert add_mem (mul_mem (Subalgebra.algebraMap_mem _ s) hr) (mul_mem (Subalgebra.algebraMap_mem _ r) hs) using 1
    rw [map_mul]; ring
  | mul y w _ _ hy hw =>
    obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := hy
    obtain ⟨s, s0, hs⟩ := hw
    refine ⟨r * s, mul_ne_zero tendsto_inv_pow_at_top_zero s0, ?_⟩
    convert mul_mem hr hs using 1
    rw [map_mul]; ring

theorem subalgebra_compatibility.int {S : Subalgebra R K} {S' : Subalgebra F K} (h : subalgebra_compatibility S S') (z : K) :
    (_root_.IsIntegral S z → _root_.IsIntegral S' z) ∧
      (_root_.IsIntegral S' z → ∃ r : R, r ≠ 0 ∧ _root_.IsIntegral S (algebraMap R K r * z)) := by
  let := h.exi_102.toAlgebra
  have := h.exists_column_choice_for_det_product
  have : IsScalarTower S S' K := .of_algebraMap_eq fun _ => rfl
  refine ⟨fun hz => hz.tower_top, fun hz => ?_⟩
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    ((nonZeroDivisors R).map (algebraMap R S)) (Rₘ := S') z hz
  obtain ⟨r, hr, e⟩ := m.2
  refine ⟨r, nonZeroDivisors.ne_zero hr, ?_⟩
  rwa [Submonoid.smul_def, ← e, algebraMap_smul, Algebra.smul_def] at hm

omit [IsDomain R] in
theorem algebraic_over_adjoin (φ z : K) : z ∈ exists_seq_lift_with_algebraic_extension R φ ↔ _root_.IsIntegral (Algebra.adjoin R {φ}) z := Iff.rfl

theorem generated_field_compatibility (φ : K) : subalgebra_compatibility (exists_seq_lift_with_algebraic_extension R φ) (exists_seq_lift_with_algebraic_extension F φ) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [Subalgebra.mem_restrictScalars, algebraic_over_adjoin]
    exact ((adjoin_singleton_compatible φ).int z).1 ((algebraic_over_adjoin φ z).1 hz)
  · simp only [algebraic_over_adjoin] at hz ⊢
    exact ((adjoin_singleton_compatible φ).int z).2 hz

theorem subalgebra_compatibility_sup_1 (hA : polynomial_aux_type) {φ : K} (h0 : φ ≠ 0) :
    subalgebra_compatibility (exists_seq_lift_with_algebraic_extension R φ ⊔ exists_seq_lift_with_algebraic_extension R φ⁻¹) (exists_seq_lift_with_algebraic_extension F φ ⊔ exists_seq_lift_with_algebraic_extension F φ⁻¹) := by
  refine ⟨sup_le (fun z hz => le_sup_left (a := exists_seq_lift_with_algebraic_extension F φ) ((generated_field_compatibility (R := R) φ).1 hz))
    fun z hz => le_sup_right (b := exists_seq_lift_with_algebraic_extension F φ⁻¹) ((generated_field_compatibility (R := R) φ⁻¹).1 hz), fun z hz => ?_⟩
  obtain ⟨n, hn⟩ := ((hA F K φ h0).1 z).1 hz
  obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := (generated_field_compatibility (R := R) φ).2 _ hn
  exact ⟨r, tendsto_inv_pow_at_top_zero, ((hA R K φ h0).1 _).2 ⟨n, by rwa [mul_left_comm]⟩⟩

theorem exists_chart_for_parameter_fiber {X : Scheme.{0}} (t : X ⟶ Spec (.of R)) {φ : K} (a : Spec (.of (exists_seq_lift_with_algebraic_extension R φ)) ⟶ X)
    (ha : a ≫ t = spec (algebraMap R _)) : ∃ a' : Spec (.of (exists_seq_lift_with_algebraic_extension F φ)) ⟶ pullback t (spec (algebraMap R F)),
      IsPullback a' (spec (generated_field_compatibility φ).exi_102) (pullback.fst _ _) a ∧ a' ≫ pullback.snd _ _ = spec (algebraMap F _) := by
  have h := (generated_field_compatibility (R := R) (F := F) φ).exists_simple_lie_algebra_realization
  refine ⟨pullback.lift (spec (generated_field_compatibility φ).exi_102 ≫ a) (spec (algebraMap F _)) (by rw [Category.assoc, ha, h.w]),
    IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback t _).flip, pullback.lift_snd _ _ _⟩
  rw [pullback.lift_snd, ha]
  exact h.flip

omit [IsDomain R] [IsFractionRing R F] in
theorem subalgebra_compatibility.commute_local_parameter_pow {S T : Subalgebra R K} {S' T' : Subalgebra F K} (h : subalgebra_compatibility S S') (h' : subalgebra_compatibility T T') (l : S ≤ T)
    (l' : S' ≤ T') : spec (Subalgebra.inclusion l').toRingHom ≫ spec h.exi_102 =
      spec h'.exi_102 ≫ spec (Subalgebra.inclusion l).toRingHom := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl))

omit [IsDomain R] in
theorem exists_valuation_adapted_coordinates {S T : Subalgebra R K} (l : S ≤ T) :
    spec (Subalgebra.inclusion l).toRingHom ≫ spec (algebraMap R S) = spec (algebraMap R T) := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl))

theorem exists_nearby_value_with_bounded_finset (hA : polynomial_aux_type) {φ : K} (G : ReciprocalAffineCharts R φ) (h0 : φ ≠ 0) :
    ∃ (G' : ReciprocalAffineCharts F φ) (i : G'.X ⟶ G.X), IsPullback i G'.t G.t (spec (algebraMap R F)) := by
  obtain ⟨a, ha, ha'⟩ := exists_chart_for_parameter_fiber (F := F) G.t G.a G.reduced_period_matrix_estimate
  obtain ⟨b, hb, hb'⟩ := exists_chart_for_parameter_fiber (F := F) G.t G.b G.inr_desc_1
  have hs := subalgebra_compatibility_sup_1 (R := R) (F := F) hA h0
  have e1 := (generated_field_compatibility φ).commute_local_parameter_pow hs le_sup_left le_sup_left
  have e2 := (generated_field_compatibility φ⁻¹).commute_local_parameter_pow hs le_sup_right le_sup_right
  have p1 := IsPullback.of_right (by
    rw [exists_valuation_adapted_coordinates, exists_valuation_adapted_coordinates]; exact hs.exists_simple_lie_algebra_realization.flip) e1 (generated_field_compatibility (R := R) (F := F) φ).exists_simple_lie_algebra_realization.flip
  have p2 := p1.paste_vert G.meet.flip.flip
  refine ⟨⟨_, pullback.snd G.t (spec (algebraMap R F)), a, b,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) ha.flip G.first_chart_condition,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hb.flip G.second_chart_condition, ?_, ha', hb', ?_⟩, _,
    IsPullback.of_hasPullback _ _⟩
  · refine Set.eq_univ_of_forall fun z => ?_
    rcases G.cover.ge (Set.mem_univ (pullback.fst G.t (spec (algebraMap R F)) z)) with ⟨y, hy⟩ | ⟨y, hy⟩
    · obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback ha z y hy.symm
      exact .inl ⟨w, hw⟩
    · obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback hb z y hy.symm
      exact .inr ⟨w, hw⟩
  · rw [← e2, ← ha.w] at p2
    refine IsPullback.of_bot p2 (pullback.hom_ext ?_ ?_) hb
    · rw [Category.assoc, p2.w, Category.assoc, Category.assoc, hb.w]
    · rw [Category.assoc, Category.assoc, ha', hb', exists_valuation_adapted_coordinates, exists_valuation_adapted_coordinates]

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1.PolynomialAdjunction

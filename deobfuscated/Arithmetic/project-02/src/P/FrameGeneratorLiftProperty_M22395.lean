import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_structure_condition_holds

open AlgebraicGeometry CategoryTheory

theorem valuation_lt_one_of_inv_not_mem_1 {K : Type} [Field K] (P : ValuationSubring K) {v : K} (wed_100 : v ∈ P)
    (hinv : v ≠ 0 → v⁻¹ ∉ P) : P.valuation v < 1 := by
  by_cases h0 : v = 0
  · subst h0; simp
  rcases lt_or_eq_of_le ((P.valuation_le_one_iff v).2 wed_100) with h | h
  · exact h
  · exfalso; apply hinv h0
    rw [← P.valuation_le_one_iff, map_inv₀, h, inv_one]

theorem valuation_of_nonzero_constant_coeff {K : Type} [Field K] (P : ValuationSubring K) {v : K} (wed_100 : v ∈ P)
    (hinv : v⁻¹ ∈ P) (h0 : v ≠ 0) : P.valuation v = 1 := by
  have hu : IsUnit (⟨v, wed_100⟩ : P) :=
    IsUnit.of_mul_eq_one (⟨v⁻¹, hinv⟩ : P) (Subtype.ext (mul_inv_cancel₀ h0))
  exact (P.valuation_eq_one_iff _).1 hu

def small {R K : Type} [CommRing R] [Field K] [Algebra R K] (B : Subalgebra R K)
    (T : Set (ValuationSubring K)) : Ideal B where
  carrier := {f | ∀ P ∈ T, (B : Set K) ⊆ P → P.valuation f.1 < 1}
  add_mem' {a b} ha hb P hP h_le_5717 := by
    show P.valuation (a.1 + b.1) < 1
    exact lt_of_le_of_lt (P.valuation.map_add _ _) (max_lt (ha P hP h_le_5717) (hb P hP h_le_5717))
  zero_mem' P _ _ := by simp
  smul_mem' c a ha P hP h_le_5717 := by
    show P.valuation (c.1 * a.1) < 1
    have h1 : P.valuation c.1 ≤ 1 := (P.valuation_le_one_iff _).2 (h_le_5717 c.2)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le h1) (ha P hP h_le_5717)

theorem polynomial_filter_embedding_condition {X Z : Scheme.{0}} (z : Z ⟶ X) (U : X.Opens) (w : Z) (hw : z w ∈ U)
    (a : Γ(X, U)) (ha : z.app U a = 0) :
    X.presheaf.germ U (z w) hw a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (z w)) := by
  intro hu
  have := hu.map (z.stalkMap w).hom
  rw [Scheme.Hom.germ_stalkMap_apply, ha, map_zero] at this
  exact not_isUnit_zero this

theorem frame_generator_lift_property {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} {x : X} (h : x ∈ U) :
    genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨x, trivial, h⟩

theorem normalized_relation_descent {R K : Type} [CommRing R] [Field K] [Algebra R K] {X : Scheme.{0}} [IsIntegral X]
    (e : X.functionField ≃+* K) {U : X.Opens} {B : Subalgebra R K}
    (h_subset_127 : (B : Set K) = e '' exists_polynomial_of_independent_ratios U) {s : X.functionField} (hs : s ∈ exists_polynomial_of_independent_ratios U) :
    e s ∈ B := by
  show e s ∈ (B : Set K)
  rw [h_subset_127]
  exact ⟨s, hs, rfl⟩

theorem affine_open_valuation_criterion {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R))
    [IsProper t] (hC : valuation_tuple_compatibility) (hS : affine_chart_data) {U : X.Opens} (hU : IsAffineOpen U)
    (hg : genericPoint X ∈ U) (W : ValuationSubring X.functionField) (hW : exists_polynomial_of_independent_ratios U ⊆ W) :
    ∃ x ∈ U, Dominates_1 W (localRing_1 x) ∧ ∀ x', Dominates_1 W (localRing_1 x') → x' = x := by
  obtain ⟨x, hxU, hx⟩ := ((hS R X t U hg).2.2 hU).2 W hW
  obtain ⟨x0, -, hu⟩ := hC R X t W (fun a => hW ((hS R X t U hg).1 a))
  exact ⟨x, hxU, hx, fun x' h' => (hu x' h').trans (hu x hx).symm⟩

theorem homogeneous_family_estimate {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X] (e : X.functionField ≃+* K)
    (P : ValuationSubring K) (y : X) (hP : (P : Set K) = e '' localRing_1 y) :
    Dominates_1 (P.comap e.toRingHom) (localRing_1 y) := by
  have h1 : ∀ f, f ∈ P.comap e.toRingHom ↔ f ∈ localRing_1 y := by
    intro f
    rw [ValuationSubring.mem_comap]
    show e f ∈ (P : Set K) ↔ _
    rw [hP]
    exact ⟨fun ⟨g, hg, hgf⟩ => e.injective hgf ▸ hg, fun h => ⟨f, h, rfl⟩⟩
  refine ⟨fun f hf => (h1 f).2 hf, fun f hf wed_100 => (h1 _).1 ?_⟩
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, wed_100, inv_one]

theorem integral_series_of_derivative_unit {R K : Type} [CommRing R] [Field K] [Algebra R K] {X Z : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of R)) [IsProper t] (z : Z ⟶ X) [IsClosedImmersion z] [Etale (z ≫ t)]
    (e : X.functionField ≃+* K) (he : ∀ a, e (constants_1 t a) = algebraMap R K a) (hC : valuation_tuple_compatibility)
    (hS : affine_chart_data) {U : X.Opens} (hU : IsAffineOpen U) (hg : genericPoint X ∈ U)
    (B : Subalgebra R K) (h_subset_127 : (B : Set K) = e '' exists_polynomial_of_independent_ratios U) :
    Algebra.FormallyUnramified R
      (B ⧸ small B {P | ∃ y ∈ Set.range z, (P : Set K) = e '' localRing_1 y}) := by
  set T := {P : ValuationSubring K | ∃ y ∈ Set.range z, (P : Set K) = e '' localRing_1 y}
  have hV : IsAffineOpen (z ⁻¹ᵁ U) := hU.preimage z
  let φ : R →+* Γ(X, U) :=
    (t.appLE ⊤ U (fun _ _ => trivial)).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
  let ψ : Γ(X, U) →+* Γ(Z, z ⁻¹ᵁ U) := (z.app U).hom
  have hψ : Function.Surjective ψ := z.app_surjective U hU
  have hfu : (ψ.comp φ).FormallyUnramified := by
    have h1 := Etale.etale_appLE (z ≫ t) (isAffineOpen_top (Spec (.of R))) hV
      (fun _ _ => trivial)
    have h2 : ψ.comp (t.appLE ⊤ U (fun _ _ => trivial)).hom =
        ((z ≫ t).appLE ⊤ (z ⁻¹ᵁ U) (fun _ _ => trivial)).hom := by
      rw [← Scheme.Hom.appLE_comp_appLE z t ⊤ U (z ⁻¹ᵁ U) (fun _ _ => trivial) le_rfl,
        Scheme.Hom.appLE_eq_app]
      rfl
    have h3 : ψ.comp φ = ((z ≫ t).appLE ⊤ (z ⁻¹ᵁ U) (fun _ _ => trivial)).hom.comp
        (Scheme.ΓSpecIso (.of R)).inv.hom := by
      rw [← h2]; rfl
    rw [h3]
    refine RingHom.FormallyUnramified.comp (RingHom.FormallyUnramified.of_surjective ?_)
      h1.formallyUnramified
    exact Function.RightInverse.surjective (g := (Scheme.ΓSpecIso (.of R)).hom.hom)
      (fun x => by simp)
  let α : Γ(X, U) →+* B := (e.toRingHom.comp (X.presheaf.germ U _ hg).hom).codRestrict B
    (fun a => normalized_relation_descent e h_subset_127 ⟨hg, a, rfl⟩)
  have hα : Function.Surjective α := by
    rintro ⟨b, hb⟩
    have : b ∈ e '' exists_polynomial_of_independent_ratios U := by rw [← h_subset_127]; exact hb
    obtain ⟨s, ⟨h, a, rfl⟩, rfl⟩ := this
    exact ⟨a, rfl⟩
  have exists_det_difference_representation : RingHom.ker ψ ≤ RingHom.ker ((Ideal.Quotient.mk (small B T)).comp α) := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    rintro P ⟨_, ⟨w, rfl⟩, hP⟩ h_le_5717
    have hW : exists_polynomial_of_independent_ratios U ⊆ P.comap e.toRingHom := fun s hs => by
      rw [SetLike.mem_coe, ValuationSubring.mem_comap]; exact h_le_5717 (normalized_relation_descent e h_subset_127 hs)
    obtain ⟨x, hxU, -, hu⟩ := affine_open_valuation_criterion t hC hS hU hg _ hW
    have hy : z w ∈ U := (hu _ (homogeneous_family_estimate e P _ hP)) ▸ hxU
    have hm := polynomial_filter_embedding_condition z U w hy a ha
    set s := X.presheaf.germ U (z w) hy a
    have : Nonempty U := ⟨⟨_, hg⟩⟩
    have hs : e (algebraMap _ X.functionField s) = (α a).1 := by
      rw [Scheme.algebraMap_germ_eq_germToFunctionField X hy a]
      rfl
    rw [← hs]
    apply valuation_lt_one_of_inv_not_mem_1
    · show _ ∈ (P : Set K)
      rw [hP]
      exact ⟨_, RingHom.mem_range.2 ⟨s, rfl⟩, rfl⟩
    · intro h0 h_loc_18471
      have : (e (algebraMap _ X.functionField s))⁻¹ ∈ (P : Set K) := h_loc_18471
      rw [hP] at this
      obtain ⟨g, hg', has_independent_restrictions⟩ := this
      obtain ⟨s', rfl⟩ := RingHom.mem_range.1 hg'
      have h1 : algebraMap (X.presheaf.stalk (z w)) X.functionField (s * s') =
          algebraMap (X.presheaf.stalk (z w)) X.functionField 1 := by
        apply e.injective
        rw [map_mul, map_mul, has_independent_restrictions, map_one, map_one, mul_inv_cancel₀ h0]
      have h2 := IsFractionRing.injective (X.presheaf.stalk (z w)) X.functionField h1
      exact (IsLocalRing.mem_maximalIdeal _).1 hm (IsUnit.of_mul_eq_one s' h2)
  let g := ψ.liftOfSurjective hψ ⟨(Ideal.Quotient.mk (small B T)).comp α, exists_det_difference_representation⟩
  have hgs : Function.Surjective g := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, rfl⟩ := hα b
    exact ⟨ψ a, by simp [g, RingHom.liftOfSurjective_comp_apply]⟩
  have key : g.comp (ψ.comp φ) = algebraMap R (B ⧸ small B T) := by
    refine RingHom.ext fun r => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply]
    simp only [g, RingHom.liftOfSurjective_comp_apply]
    rw [← Ideal.Quotient.mk_algebraMap, RingHom.comp_apply]
    congr 1
    apply Subtype.ext
    show e (X.presheaf.germ U _ hg (φ r)) = algebraMap R K r
    rw [← he]
    congr 1
    simp only [φ, constants_1, Scheme.Hom.appLE, RingHom.comp_apply, CommRingCat.hom_comp]
    erw [TopCat.Presheaf.germ_res_apply]
    rfl
  rw [← RingHom.formallyUnramified_algebraMap, ← key]
  exact RingHom.FormallyUnramified.comp hfu (RingHom.FormallyUnramified.of_surjective hgs)

end field_structure_condition_holds

theorem field_structure_condition_holds : field_structure_condition := by
  intro hB R K _ _ _ X Z _ t _ _ z _ _ e he
  classical
  have hS := hB.sections' R X t
  have hE := hB.etale_chart R K X t e he
  refine ⟨{c | ∃ U : X.Opens, AlgebraicGeometry.IsAffineOpen U ∧ genericPoint X ∈ U ∧
    (c.1 : Set K) = e '' exists_polynomial_of_independent_ratios U ∧ AnalyticGroupCoordinatesAtOne c.1 c.2}, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro c ⟨U, -, -, -, h⟩
    exact h
  · intro W hW
    obtain ⟨x, hx, -⟩ := hB.specialization_of_aeval_relations R X t (W.comap e.toRingHom) (fun a => by
      rw [ValuationSubring.mem_comap]
      show e _ ∈ W
      rw [he]
      exact hW a)
    obtain ⟨U, B, y, hxU, hU, h_subset_127, hch⟩ := hE x
    have hg := field_structure_condition_holds.frame_generator_lift_property hxU
    refine ⟨(B, y), ⟨U, hU, hg, h_subset_127, hch⟩, ?_⟩
    intro b hb
    have hb' : b ∈ e '' exists_polynomial_of_independent_ratios U := by rw [← h_subset_127]; exact hb
    obtain ⟨s, hs, rfl⟩ := hb'
    have h1 := hx.1 (((hS U hg).2.1 s).1 hs x hxU)
    rw [SetLike.mem_coe, ValuationSubring.mem_comap] at h1
    exact h1
  · intro W c hc c' hc' h_loc_17032 h_exists_157 b hb
    obtain ⟨U, hU, hg, h_subset_127, -⟩ := hc
    obtain ⟨U', hU', hg', h_arg_14691, -⟩ := hc'
    have sub : ∀ {V : X.Opens} {B : Subalgebra R K}, (B : Set K) = e '' exists_polynomial_of_independent_ratios V →
        (B : Set K) ⊆ W → exists_polynomial_of_independent_ratios V ⊆ W.comap e.toRingHom := fun h_loc_16392 h_mem_1894 s hs => by
      rw [SetLike.mem_coe, ValuationSubring.mem_comap]
      exact h_mem_1894 (field_structure_condition_holds.normalized_relation_descent e h_loc_16392 hs)
    obtain ⟨x, hxU, hx, -⟩ :=
      field_structure_condition_holds.affine_open_valuation_criterion t hB.specialization_of_aeval_relations hB.sections' hU hg _ (sub h_subset_127 h_loc_17032)
    obtain ⟨x', h_loc_4638, hx', hu'⟩ :=
      field_structure_condition_holds.affine_open_valuation_criterion t hB.specialization_of_aeval_relations hB.sections' hU' hg' _ (sub h_arg_14691 h_exists_157)
    have h_mem_197 : x ∈ U' := (hu' x hx) ▸ h_loc_4638
    have hb2 : b ∈ e '' exists_polynomial_of_independent_ratios U' := by rw [← h_arg_14691]; exact hb
    obtain ⟨s', hs', rfl⟩ := hb2
    have h_loc_23493 := ((hS U' hg').2.1 s').1 hs' x h_mem_197
    obtain ⟨s, hs, hs0, hsi, hss⟩ := ((hS U hg).2.2 hU).1 x hxU s' h_loc_23493
    refine ⟨e s, field_structure_condition_holds.normalized_relation_descent e h_subset_127 hs, ?_, ?_⟩
    · apply field_structure_condition_holds.valuation_of_nonzero_constant_coeff
      · exact h_loc_17032 (field_structure_condition_holds.normalized_relation_descent e h_subset_127 hs)
      · have h1 := hx.1 hsi
        rw [SetLike.mem_coe, ValuationSubring.mem_comap] at h1
        simpa using h1
      · simpa using hs0
    · rw [← map_mul]
      exact field_structure_condition_holds.normalized_relation_descent e h_subset_127 hss
  · rintro c ⟨U, hU, hg, h_subset_127, -⟩
    exact ⟨field_structure_condition_holds.small c.1 _, fun f hf P hP h_loc_21733 => hf P hP h_loc_21733,
      field_structure_condition_holds.integral_series_of_derivative_unit t z e he hB.specialization_of_aeval_relations hB.sections' hU hg c.1 h_subset_127⟩

end w_arith.SmoothCurve_1

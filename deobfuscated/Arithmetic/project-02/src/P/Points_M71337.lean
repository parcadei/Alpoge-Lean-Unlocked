import P.FinitePadicDifferentialData_M98757

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.EquivariantVectorCovectorFamily

open SmoothCurve_1 AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

namespace valuation_extension_condition_holds_11

open CategoryTheory

theorem finite_monomial_family_bound (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : ReciprocalAffineCharts R φ) :
    IsIntegral G.X := by
  haveI := G.first_chart_condition
  haveI := G.second_chart_condition
  have h_loc_10644 : IsReduced G.X := by
    apply +allowSynthFailures isReduced_of_isReduced_stalk
    intro x
    have hx : x ∈ Set.range G.a ∪ Set.range G.b := G.cover ▸ Set.mem_univ x
    rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact isReduced_of_injective _ (asIso (G.a.stalkMap y)).commRingCatIsoToRingEquiv.injective
    · exact isReduced_of_injective _ (asIso (G.b.stalkMap y)).commRingCatIsoToRingEquiv.injective
  have hirr : IrreducibleSpace G.X := by
    obtain ⟨z⟩ : Nonempty (Spec (.of ↥(exists_seq_lift_with_algebraic_extension R φ ⊔ exists_seq_lift_with_algebraic_extension R φ⁻¹))) := inferInstance
    have hz : G.a (spec (Subalgebra.inclusion (le_sup_left (b := exists_seq_lift_with_algebraic_extension R φ⁻¹))).toRingHom z) =
        G.b (spec (Subalgebra.inclusion (le_sup_right (a := exists_seq_lift_with_algebraic_extension R φ))).toRingHom z) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, G.meet.w]
    have hA : IsIrreducible (Set.range G.a) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image _ G.a.continuous.continuousOn
    have hB : IsIrreducible (Set.range G.b) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image _ G.b.continuous.continuousOn
    have hsub : Set.range G.b ⊆ _root_.closure (Set.range G.a) :=
      (subset_closure_inter_of_isPreirreducible_of_isOpen hB.isPreirreducible
        G.a.isOpenEmbedding.isOpen_range ⟨_, ⟨_, hz.symm⟩, ⟨_, rfl⟩⟩).trans
        (closure_mono Set.inter_subset_right)
    have huniv : _root_.closure (Set.range G.a) = Set.univ := by
      refine Set.eq_univ_of_univ_subset ?_
      rw [← G.cover]
      exact Set.union_subset subset_closure hsub
    have hc := hA.closure
    rw [huniv] at hc
    exact (irreducibleSpace_def _).mpr hc
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem reduced_of_reduced_tensor {R B k : Type} [CommRing R] [CommRing B] [Algebra R B] [Field k]
    [Algebra R k] {X : Scheme.{0}} (t : X ⟶ Spec (.of R)) (j : Spec (.of B) ⟶ X)
    (hj : j ≫ t = spec (algebraMap R B)) (hB : _root_.IsReduced (k ⊗[R] B)) :
    IsReduced (Limits.pullback j (Limits.pullback.fst t (spec (algebraMap R k)))) := by
  have h1 : _root_.IsReduced (B ⊗[R] k) :=
    isReduced_of_injective (Algebra.TensorProduct.comm R B k).toRingHom
      (Algebra.TensorProduct.comm R B k).injective
  have e := Limits.pullbackRightPullbackFstIso t (spec (algebraMap R k)) j ≪≫
    Limits.pullback.congrHom hj rfl ≪≫ pullbackSpecIso R B k
  exact isReduced_of_isOpenImmersion e.hom

theorem geometrically_reduced_of_reduced_base_change (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : ReciprocalAffineCharts R φ)
    (h : ∀ ψ ∈ ({φ, φ⁻¹} : Set K), ∀ (k : Type) [Field k] [Algebra R k],
      _root_.IsReduced (k ⊗[R] exists_seq_lift_with_algebraic_extension R ψ)) : GeometricallyReduced G.t := by
  haveI := G.first_chart_condition
  haveI := G.second_chart_condition
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro k _ _
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro z
  have hz : Limits.pullback.fst G.t (spec (algebraMap R k)) z ∈ Set.range G.a ∪ Set.range G.b :=
    G.cover ▸ Set.mem_univ _
  rcases hz with hz | hz
  · haveI := reduced_of_reduced_tensor G.t G.a G.reduced_period_matrix_estimate (h φ (by simp) k)
    have hz' : z ∈ Set.range (Limits.pullback.snd G.a
        (Limits.pullback.fst G.t (spec (algebraMap R k)))) := by
      rw [IsOpenImmersion.range_pullbackSnd]
      exact hz
    obtain ⟨w, rfl⟩ := hz'
    have e := asIso ((Limits.pullback.snd G.a
      (Limits.pullback.fst G.t (spec (algebraMap R k)))).stalkMap w)
    exact isReduced_of_injective _ e.commRingCatIsoToRingEquiv.injective
  · haveI := reduced_of_reduced_tensor G.t G.b G.inr_desc_1 (h φ⁻¹ (by simp) k)
    have hz' : z ∈ Set.range (Limits.pullback.snd G.b
        (Limits.pullback.fst G.t (spec (algebraMap R k)))) := by
      rw [IsOpenImmersion.range_pullbackSnd]
      exact hz
    obtain ⟨w, rfl⟩ := hz'
    have e := asIso ((Limits.pullback.snd G.b
      (Limits.pullback.fst G.t (spec (algebraMap R k)))).stalkMap w)
    exact isReduced_of_injective _ e.commRingCatIsoToRingEquiv.injective


theorem formally_smooth_localization_iff {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (q : PrimeSpectrum B) :
    (Localization.localRingHom (PrimeSpectrum.comap (algebraMap R B) q).asIdeal q.asIdeal
      (algebraMap R B) rfl).FormallySmooth ↔
      Algebra.FormallySmooth R (Localization.AtPrime q.asIdeal) := by
  set p := (PrimeSpectrum.comap (algebraMap R B) q).asIdeal
  set f := Localization.localRingHom p q.asIdeal (algebraMap R B) rfl
  let _ : Algebra (Localization.AtPrime p) (Localization.AtPrime q.asIdeal) := f.toAlgebra
  have : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q.asIdeal) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [RingHom.algebraMap_toAlgebra]
      exact (IsScalarTower.algebraMap_apply R B _ x).trans
        (Localization.localRingHom_to_map p q.asIdeal (algebraMap R B) rfl x).symm
  constructor
  · intro h
    have : Algebra.FormallySmooth (Localization.AtPrime p) (Localization.AtPrime q.asIdeal) := h
    have : Algebra.FormallySmooth R (Localization.AtPrime p) :=
      Algebra.FormallySmooth.of_isLocalization p.primeCompl
    exact Algebra.FormallySmooth.comp R (Localization.AtPrime p) _
  · intro h
    show Algebra.FormallySmooth (Localization.AtPrime p) (Localization.AtPrime q.asIdeal)
    exact Algebra.FormallySmooth.localization_base p.primeCompl

theorem stalk_map_on_prime_spectrum {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {X : Scheme.{0}}
    (t : X ⟶ Spec (.of R)) (j : Spec (.of B) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ t = spec (algebraMap R B)) (q : PrimeSpectrum B) :
    (t.stalkMap (j q)).hom.FormallySmooth ↔
      Algebra.FormallySmooth R (Localization.AtPrime q.asIdeal) := by
  have key : ∀ g : Spec (.of B) ⟶ Spec (.of R), g = spec (algebraMap R B) →
      ((g.stalkMap q).hom.FormallySmooth ↔
        Algebra.FormallySmooth R (Localization.AtPrime q.asIdeal)) := by
    rintro g rfl
    refine (RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff
      (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom (algebraMap R B)) q)).trans ?_
    exact formally_smooth_localization_iff q
  have hiso : ∀ y : Spec (.of B), IsIso (j.stalkMap y) := fun y => inferInstance
  have e : Arrow.mk (t.stalkMap (j q)) ≅ Arrow.mk ((j ≫ t).stalkMap q) :=
    Arrow.isoMk (Iso.refl _) (@asIso _ _ _ _ (j.stalkMap q) (hiso q)) (by
      simp only [Arrow.mk_hom, Iso.refl_hom, asIso_hom]
      exact Scheme.Hom.stalkMap_comp j t q)
  exact (RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff e).trans (key _ hj)

theorem poi_100 {R B k : Type} [CommRing R] [CommRing B] [Algebra R B] [Field k] [Algebra R k]
    {X : Scheme.{0}} (t : X ⟶ Spec (.of R)) (j : Spec (.of B) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ t = spec (algebraMap R B)) :
    ∃ e : (B →ₐ[R] k) ≃ {p : Spec (.of k) ⟶ X // p ≫ t = spec (algebraMap R k) ∧
      p (IsLocalRing.closedPoint k) ∈ Set.range j},
      ∀ f, ∃ q : PrimeSpectrum B, q.asIdeal = RingHom.ker f ∧
        (e f).1 (IsLocalRing.closedPoint k) = j q := by
  classical
  have h_loc_13305 : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hsub : ∀ p : Spec (.of k) ⟶ X, p (IsLocalRing.closedPoint k) ∈ Set.range j →
      Set.range p ⊆ Set.range j := by
    rintro p hp _ ⟨z, rfl⟩
    rwa [Subsingleton.elim z (IsLocalRing.closedPoint k)]
  let fwd : (B →ₐ[R] k) → {p : Spec (.of k) ⟶ X // p ≫ t = spec (algebraMap R k) ∧
      p (IsLocalRing.closedPoint k) ∈ Set.range j} := fun f =>
    ⟨Spec.map (CommRingCat.ofHom f.toRingHom) ≫ j, by
      refine ⟨?_, ⟨_, rfl⟩⟩
      rw [Category.assoc, hj, spec, ← Spec.map_comp]
      congr 1
      ext r
      simp⟩
  let bwd : {p : Spec (.of k) ⟶ X // p ≫ t = spec (algebraMap R k) ∧
      p (IsLocalRing.closedPoint k) ∈ Set.range j} → (B →ₐ[R] k) := fun p =>
    { toRingHom := (Spec.preimage (IsOpenImmersion.lift j p.1 (hsub p.1 p.2.2))).hom
      commutes' := by
        intro r
        have key : CommRingCat.ofHom (algebraMap R B) ≫
            Spec.preimage (IsOpenImmersion.lift j p.1 (hsub p.1 p.2.2)) =
            CommRingCat.ofHom (algebraMap R k) := by
          apply Spec.map_injective
          rw [Spec.map_comp, Spec.map_preimage, ← spec, ← hj, ← Category.assoc,
            IsOpenImmersion.lift_fac, p.2.1]
        have := congrArg (fun φ : CommRingCat.of R ⟶ CommRingCat.of k => φ.hom r) key
        simpa using this }
  have hlift : ∀ f : B →ₐ[R] k, ∀ H, IsOpenImmersion.lift j
      (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ j) H =
        Spec.map (CommRingCat.ofHom f.toRingHom) :=
    fun f H => (IsOpenImmersion.lift_uniq j _ H _ rfl).symm
  refine ⟨⟨fwd, bwd, fun f => ?_, fun p => ?_⟩, fun f => ?_⟩
  · have h1 : Spec.preimage (IsOpenImmersion.lift j (fwd f).1 (hsub (fwd f).1 (fwd f).2.2)) =
        CommRingCat.ofHom f.toRingHom := by
      apply Spec.map_injective
      rw [Spec.map_preimage]
      exact hlift f _
    ext b
    change (Spec.preimage (IsOpenImmersion.lift j (fwd f).1 (hsub (fwd f).1 (fwd f).2.2))).hom b
      = f b
    rw [h1]
    rfl
  · apply Subtype.ext
    change Spec.map (CommRingCat.ofHom (Spec.preimage
      (IsOpenImmersion.lift j p.1 (hsub p.1 p.2.2))).hom) ≫ j = p.1
    rw [CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]
  · refine ⟨Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint k), ?_, ?_⟩
    · change Ideal.comap f.toRingHom (IsLocalRing.maximalIdeal k) = _
      rw [IsLocalRing.maximalIdeal_eq_bot, RingHom.ker_eq_comap_bot]
      rfl
    · rfl

theorem count_1 (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (x : K)
    (a a' : O[X]) (hS : intermediate_field_valuation_extension_condition_3) (h1 : FiniteNormalizationCriterion O x a) (h2 : FiniteNormalizationCriterion O x⁻¹ a')
    (hc : IsCoprime a' a'.derivative) (G : ReciprocalAffineCharts O x) (k : Type) [Field k] [Algebra O k] :
    {p : Spec (.of k) ⟶ G.X | p ≫ G.t = spec (algebraMap O k) ∧
      ¬(G.t.stalkMap (p (IsLocalRing.closedPoint k))).hom.FormallySmooth}.encard =
      {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard := by
  classical
  obtain ⟨δ, prime_bound_le, h_le_2837, -, h_le_3772⟩ := h1.aev_100
  obtain ⟨δ', h_le_5014, h_arg_2951, -, h_arg_4465⟩ := h2.aev_100
  have := G.first_chart_condition
  have := G.second_chart_condition
  obtain ⟨e1, he1⟩ := poi_100 (k := k) G.t G.a G.reduced_period_matrix_estimate
  obtain ⟨e2, intertwine_transformed_operator⟩ := poi_100 (k := k) G.t G.b G.inr_desc_1
  have exists_root_action_scalar : ∀ f : exists_seq_lift_with_algebraic_extension O x →ₐ[O] k,
      (G.t.stalkMap ((e1 f).1 (IsLocalRing.closedPoint k))).hom.FormallySmooth ↔
        ∃ b, f (δ b) ≠ 0 := by
    intro f
    obtain ⟨q, hq, hp⟩ := he1 f
    rw [hp, stalk_map_on_prime_spectrum G.t G.a G.reduced_period_matrix_estimate q, hS _ _ δ h_le_2837 prime_bound_le q.asIdeal, hq]
    simp [RingHom.mem_ker]
  have grading_compatibility_of_conjugation : ∀ f : exists_seq_lift_with_algebraic_extension O x⁻¹ →ₐ[O] k,
      (G.t.stalkMap ((e2 f).1 (IsLocalRing.closedPoint k))).hom.FormallySmooth ↔
        ∃ b, f (δ' b) ≠ 0 := by
    intro f
    obtain ⟨q, hq, hp⟩ := intertwine_transformed_operator f
    rw [hp, stalk_map_on_prime_spectrum G.t G.b G.inr_desc_1 q, hS _ _ δ' h_arg_2951 h_le_5014 q.asIdeal, hq]
    simp [RingHom.mem_ker]
  have h_loc_15382 : ∀ f : exists_seq_lift_with_algebraic_extension O x⁻¹ →ₐ[O] k,
      (G.t.stalkMap ((e2 f).1 (IsLocalRing.closedPoint k))).hom.FormallySmooth := by
    intro f
    rw [grading_compatibility_of_conjugation]
    by_contra hcon
    push Not at hcon
    obtain ⟨E⟩ := h_arg_4465 k
    obtain ⟨c, hc1, nor_101⟩ := E ⟨f, hcon⟩
    obtain ⟨u, v, huv⟩ := hc
    have := congrArg (aeval c) huv
    simp [hc1, nor_101] at this
  obtain ⟨E⟩ := h_le_3772 k
  let g : {f : exists_seq_lift_with_algebraic_extension O x →ₐ[O] k // ∀ b, f (δ b) = 0} →
      {p : Spec (.of k) ⟶ G.X | p ≫ G.t = spec (algebraMap O k) ∧
        ¬(G.t.stalkMap (p (IsLocalRing.closedPoint k))).hom.FormallySmooth} :=
    fun f => ⟨(e1 f.1).1, (e1 f.1).2.1, by rw [exists_root_action_scalar]; push Not; exact f.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro f f' h
      have h' := congrArg Subtype.val h
      exact Subtype.ext (e1.injective (Subtype.ext h'))
    · rintro ⟨p, hs, hns⟩
      have hmem : p (IsLocalRing.closedPoint k) ∈ Set.range G.a := by
        have hy : p (IsLocalRing.closedPoint k) ∈ Set.range G.a ∪ Set.range G.b := by
          rw [G.cover]; trivial
        rcases hy with h | h
        · exact h
        · exfalso
          apply hns
          have := h_loc_15382 (e2.symm ⟨p, hs, h⟩)
          rwa [Equiv.apply_symm_apply] at this
      refine ⟨⟨e1.symm ⟨p, hs, hmem⟩, ?_⟩, ?_⟩
      · have := exists_root_action_scalar (e1.symm ⟨p, hs, hmem⟩)
        rw [Equiv.apply_symm_apply] at this
        intro b
        by_contra hb
        exact hns (this.2 ⟨b, hb⟩)
      · apply Subtype.ext
        simp [g]
  exact Set.encard_congr ((Equiv.ofBijective g hg).symm.trans E)

theorem exists_curve_derivation_bound (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (x : K)
    (a a' : O[X]) (hP : FinitePadicDifferentialData) (h1 : FiniteNormalizationCriterion O x a) (h2 : FiniteNormalizationCriterion O x⁻¹ a')
    (G : ReciprocalAffineCharts O x) [IsIntegral G.X] :
    ∀ y, ∃ U θ, y ∈ U ∧ regular_differential_on G.t U θ := by
  intro y
  have hy : y ∈ Set.range G.a ∪ Set.range G.b := by rw [G.cover]; trivial
  rcases hy with hy | hy
  · have := G.first_chart_condition
    obtain ⟨δ, prime_bound_le, h_le_2837, h_loc_17525, -⟩ := h1.aev_100
    obtain ⟨θ, hθ⟩ := hP O (exists_seq_lift_with_algebraic_extension O x) G.X G.t G.a δ G.reduced_period_matrix_estimate prime_bound_le h_le_2837 h_loc_17525
    exact ⟨_, θ, hy, hθ⟩
  · have := G.second_chart_condition
    obtain ⟨δ, prime_bound_le, h_le_2837, h_loc_17525, -⟩ := h2.aev_100
    obtain ⟨θ, hθ⟩ := hP O (exists_seq_lift_with_algebraic_extension O x⁻¹) G.X G.t G.b δ G.inr_desc_1 prime_bound_le h_le_2837 h_loc_17525
    exact ⟨_, θ, hy, hθ⟩

theorem prime_specialization_of_uniformizer : valuation_tower_of_padic_differential_data := by
  intro hB hS hP F K _ _ _ _ O x a a' hK hx h1 h2 hc
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx isAlgebraic_zero
  obtain ⟨G⟩ := hB.pole_bound_data O K x hx0
  obtain ⟨G', i, hi⟩ := hB.geometric_valuation_data_1 F K O x G hx0
  obtain ⟨C, e, he, ⟨eK⟩, -⟩ := hB.scheme_data_3 F K x G' hK hx
  have hI := valuation_extension_condition_holds_11.finite_monomial_family_bound O K x G
  refine ⟨C, G.X, hI, G.t, e.hom ≫ i, ⟨eK⟩, fun ν => ?_⟩
  have h_loc_758 : IsProper G.t := (hB.valuation_geometry_data O K x G hx0).1 (by
    rintro ψ (rfl | rfl)
    exacts [h1.fin, h2.fin])
  have h_loc_10644 : GeometricallyReduced G.t := valuation_extension_condition_holds_11.geometrically_reduced_of_reduced_base_change O K x G (by
    rintro ψ (rfl | rfl) k _ _
    exacts [h1.red k, h2.red k])
  have hpb : IsPullback (e.hom ≫ i) C.hom G.t (Spec.map (CommRingCat.ofHom O.subtype)) := by
    have h0 : IsPullback e.hom C.hom G'.t (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp [he]⟩
    simpa using h0.paste_horiz hi
  have hch := valuation_extension_condition_holds_11.exists_curve_derivation_bound F K O x a a' hP h1 h2 G
  constructor
  · rintro ⟨-, -, -, -, H⟩ k _ _
    have := H k (spec (algebraMap O k))
    rwa [valuation_extension_condition_holds_11.count_1 F K O x a a' hS h1 h2 hc G k] at this
  · intro H
    refine ⟨h_loc_758, h_loc_10644, hpb, hch, fun k _ s => ?_⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective s
    let := φ.hom.toAlgebra
    have := valuation_extension_condition_holds_11.count_1 F K O x a a' hS h1 h2 hc G k
    exact this ▸ H k

end valuation_extension_condition_holds_11

theorem valuation_extension_condition_holds_11 : valuation_tower_of_padic_differential_data :=
  valuation_extension_condition_holds_11.prime_specialization_of_uniformizer

end w_arith.ValuedFieldExtensions_5.EquivariantVectorCovectorFamily

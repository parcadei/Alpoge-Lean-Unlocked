import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace core_finiteness_holds

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
open Hyperbolic_1 (Space_1)

variable {Y : Type} [MeasurableSpace Y] {n : ℕ} [TopologicalSpace Y]

theorem measurable_embedding_chart (C : AuxiliaryPolynomialBounds Y n) (hG : C.Num_100) (hg : C.LocalSectionAxioms) {O : Set (Space_1 n)}
    {σ : Space_1 n → Y} (hs : C.evaluation_chart_condition O σ) : MeasurableEmbedding (O.domRestrict σ) := by
  have := hG.borel
  have hc : Continuous (O.domRestrict σ) := continuousOn_iff_continuous_domRestrict.1 hs.2.2.1
  have hind : IsInducing (O.domRestrict σ) := by
    refine IsInducing.of_comp hc hG.cont ?_
    have : C.p ∘ O.domRestrict σ = Subtype.val := by
      funext ξ; exact hs.2.2.2 ξ ξ.2
    rw [this]; exact IsInducing.subtypeVal
  have hinj : Function.Injective (O.domRestrict σ) := by
    intro a b hab
    apply Subtype.ext
    have := congrArg C.p hab
    simpa [hs.2.2.2 a a.2, hs.2.2.2 b b.2] using this
  have hrange : IsOpen (range (O.domRestrict σ)) := by
    rw [range_domRestrict]; exact (hg.analytic_family_specialization_1 O σ hs).1
  exact (IsOpenEmbedding.mk ⟨hind, hinj⟩ hrange).measurableEmbedding

theorem finsum_homogeneous_system (C : AuxiliaryPolynomialBounds Y n) {O : Set (Space_1 n)} {σ : Space_1 n → Y} (hs : C.evaluation_chart_condition O σ)
    (A : Set Y) (ξ : Space_1 n) :
    ∑' x : C.p ⁻¹' {ξ}, (A ∩ σ '' O).indicator (1 : Y → ℝ≥0∞) x =
      {η | η ∈ O ∧ σ η ∈ A}.indicator 1 ξ := by
  classical
  by_cases h : ξ ∈ O ∧ σ ξ ∈ A
  · rw [indicator_of_mem (show ξ ∈ {η | η ∈ O ∧ σ η ∈ A} from h)]
    have hp : σ ξ ∈ C.p ⁻¹' {ξ} := by simp [hs.2.2.2 ξ h.1]
    rw [tsum_eq_single (⟨σ ξ, hp⟩ : C.p ⁻¹' {ξ})]
    · exact indicator_of_mem (show σ ξ ∈ A ∩ σ '' O from ⟨h.2, mem_image_of_mem σ h.1⟩) _
    · rintro ⟨x, hx⟩ eva_108
      apply indicator_of_notMem
      rintro ⟨-, η, hη, rfl⟩
      apply eva_108
      have : η = ξ := by
        have := hs.2.2.2 η hη
        simp only [mem_preimage, mem_singleton_iff] at hx
        rw [← this, hx]
      subst this; rfl
  · rw [indicator_of_notMem (show ξ ∉ {η | η ∈ O ∧ σ η ∈ A} from h)]
    apply ENNReal.tsum_eq_zero.2
    rintro ⟨x, hx⟩
    apply indicator_of_notMem
    rintro ⟨hxA, η, hη, rfl⟩
    apply h
    have h1 : η = ξ := by
      have h2 : C.p (σ η) = ξ := hx
      rwa [hs.2.2.2 η hη] at h2
    subst h1
    exact ⟨hη, hxA⟩

theorem restrict_measure_eq_chart_map (C : AuxiliaryPolynomialBounds Y n) (hG : C.Num_100) (hg : C.LocalSectionAxioms) {O : Set (Space_1 n)}
    {σ : Space_1 n → Y} (hs : C.evaluation_chart_condition O σ) :
    C.μ.restrict (σ '' O) = Measure.map (O.domRestrict σ) (Measure.comap Subtype.val volume) := by
  have := hG.borel
  have he := measurable_embedding_chart C hG hg hs
  have hO : MeasurableSet O := hs.1.measurableSet
  have com_102 : MeasurableEmbedding (Subtype.val : O → Space_1 n) := MeasurableEmbedding.subtype_coe hO
  have h_loc_2541 : MeasurableSet (σ '' O) := (hg.analytic_family_specialization_1 O σ hs).1.measurableSet
  ext A hA
  rw [Measure.restrict_apply hA, he.map_apply, com_102.comap_apply]
  have hS : Subtype.val '' (O.domRestrict σ ⁻¹' A) = {η | η ∈ O ∧ σ η ∈ A} := by
    ext η; constructor
    · rintro ⟨ξ, hξ, rfl⟩; exact ⟨ξ.2, hξ⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨η, h1⟩, h2, rfl⟩
  have h_loc_22687 : MeasurableSet {η | η ∈ O ∧ σ η ∈ A} := by
    rw [← hS]; exact com_102.measurableSet_image.2 (he.measurable hA)
  rw [hS, ← lintegral_indicator_one (hA.inter h_loc_2541), hG.mass _ (measurable_one.indicator
    (hA.inter h_loc_2541))]
  simp_rw [finsum_homogeneous_system C hs A]
  rw [lintegral_indicator_one h_loc_22687, Measure.restrict_apply h_loc_22687]
  congr 1
  exact inter_eq_left.2 (fun η hη => hs.2.1 hη.1)

theorem ae_and_lintegral_image_chart (C : AuxiliaryPolynomialBounds Y n) (hG : C.Num_100) (hg : C.LocalSectionAxioms) : ∀ O σ, C.evaluation_chart_condition O σ →
    (∀ P : Y → Prop, (∀ᵐ x ∂C.μ.restrict (σ '' O), P x) ↔ ∀ᵐ ξ ∂volume.restrict O, P (σ ξ)) ∧
      ∀ g : Y → ℝ≥0∞, ∫⁻ x in σ '' O, g x ∂C.μ = ∫⁻ ξ in O, g (σ ξ) := by
  intro O σ hs
  have hO : MeasurableSet O := hs.1.measurableSet
  refine ⟨fun P => ?_, fun g => ?_⟩
  · rw [restrict_measure_eq_chart_map C hG hg hs, (measurable_embedding_chart C hG hg hs).ae_map_iff, ae_restrict_iff_subtype hO]
    rfl
  · rw [restrict_measure_eq_chart_map C hG hg hs, (measurable_embedding_chart C hG hg hs).lintegral_map, ← lintegral_subtype_comap hO]
    rfl

theorem tower_parameter_estimate (C : AuxiliaryPolynomialBounds Y n) (hG : C.Num_100) (hg : C.LocalSectionAxioms) : C.FiberCountingMeasure := by
  have := hG.borel
  have := hG.second
  have := hG.t2
  have hdom : MeasurableSet C.prime_quotient_substitution_relations := (hG.isOpen.preimage hG.cont).measurableSet
  have projection_intertwines_matrix : Measurable C.p := hG.cont.measurable
  have hae : ∀ᵐ x ∂C.μ, x ∈ C.prime_quotient_substitution_relations := by
    rw [ae_iff]
    have hm : MeasurableSet {x | ¬ x ∈ C.prime_quotient_substitution_relations} := hdom.compl
    rw [← lintegral_indicator_one hm, hG.mass _ (measurable_one.indicator hm),
      setLIntegral_congr_fun hG.isOpen.measurableSet (g := fun _ => 0) ?_, lintegral_zero]
    intro ξ hξ
    apply ENNReal.tsum_eq_zero.2
    rintro ⟨x, hx⟩
    apply indicator_of_notMem
    simp only [mem_setOf_eq, not_not]
    show C.p x ∈ C.base
    rw [show C.p x = ξ from hx]; exact hξ
  have hsplit : ∀ O d (σ : Fin d → Space_1 n → Y), IsOpen O → C.finite_lattice_configuration O σ →
      C.μ.restrict (C.p ⁻¹' O) = ∑ i, C.μ.restrict (σ i '' O) := by
    intro O d σ hO commuting_matrix_polynomial_relation
    have hU : C.p ⁻¹' O = ⋃ i, σ i '' O := by
      ext x; constructor
      · intro hx
        obtain ⟨i, -, hi⟩ := (commuting_matrix_polynomial_relation.2 (C.p x) hx).2.2 (show x ∈ C.p ⁻¹' {C.p x} from rfl)
        exact mem_iUnion.2 ⟨i, C.p x, hx, hi⟩
      · intro hx
        obtain ⟨i, η, hη, rfl⟩ := mem_iUnion.1 hx
        show C.p (σ i η) ∈ O
        rw [(commuting_matrix_polynomial_relation.1 i).2.2.2 η hη]; exact hη
    rw [hU, Measure.restrict_iUnion, Measure.sum_fintype]
    · intro i j hij
      show Disjoint (σ i '' O) (σ j '' O)
      refine disjoint_left.2 ?_
      rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      have hab : b = a := by
        have h2 := congrArg C.p hba
        rwa [(commuting_matrix_polynomial_relation.1 j).2.2.2 b hb, (commuting_matrix_polynomial_relation.1 i).2.2.2 a ha] at h2
      subst hab
      exact hij ((commuting_matrix_polynomial_relation.2 _ ha).2.1 (mem_univ i) (mem_univ j) hba.symm)
    · intro i; exact (hg.analytic_family_specialization_1 O (σ i) (commuting_matrix_polynomial_relation.1 i)).1.measurableSet
  have hfin : ∀ K, IsCompact K → K ⊆ C.base → C.μ (C.p ⁻¹' K) < ⊤ := by
    intro K hK h_le_5319
    rw [← Measure.map_apply projection_intertwines_matrix hK.isClosed.measurableSet]
    refine hK.measure_lt_top_of_nhdsWithin fun ξ hξ => ?_
    obtain ⟨r, hr, computability_principle_3⟩ := Metric.isOpen_iff.1 hG.isOpen ξ (h_le_5319 hξ)
    refine ⟨ball ξ r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ξ hr), ?_⟩
    rw [Measure.map_apply projection_intertwines_matrix measurableSet_ball]
    obtain ⟨d, σ, commuting_matrix_polynomial_relation⟩ := hG.split (ball ξ r) isOpen_ball (convex_ball ξ r) computability_principle_3
    rw [← Measure.restrict_apply_univ, hsplit _ d σ isOpen_ball commuting_matrix_polynomial_relation, Measure.coe_finset_sum,
      Finset.sum_apply]
    refine ENNReal.sum_lt_top.2 fun i _ => ?_
    have h1 := (ae_and_lintegral_image_chart C hG hg _ _ (commuting_matrix_polynomial_relation.1 i)).2 (fun _ => 1)
    simp only [setLIntegral_one] at h1
    rw [Measure.restrict_apply_univ, h1]
    exact measure_ball_lt_top
  have hlo_133 : ∀ g : Y → ℝ≥0∞, ContinuousOn g C.prime_quotient_substitution_relations →
      ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x := by
    intro g mem_bot_of_is_algebraic
    classical
    have hm : Measurable (C.prime_quotient_substitution_relations.indicator g) := by
      rw [← piecewise_eq_indicator]
      exact mem_bot_of_is_algebraic.measurable_piecewise continuousOn_const hdom
    rw [lintegral_congr_ae (hae.mono fun x hx => (indicator_of_mem hx g).symm), hG.mass _ hm]
    refine setLIntegral_congr_fun hG.isOpen.measurableSet fun ξ hξ => ?_
    refine tsum_congr fun x => indicator_of_mem ?_ g
    show C.p x ∈ C.base
    rw [show C.p x = ξ from x.2]; exact hξ
  refine ⟨hae, hfin, hlo_133, hsplit, ae_and_lintegral_image_chart C hG hg, ?_, ?_⟩
  · intro E _ _ O σ g hs
    have hO : MeasurableSet O := hs.1.measurableSet
    have he := measurable_embedding_chart C hG hg hs
    refine ⟨?_, fun q => ?_⟩
    · rw [restrict_measure_eq_chart_map C hG hg hs, he.integral_map, ← integral_subtype_comap hO]; rfl
    · rw [restrict_measure_eq_chart_map C hG hg hs, he.memLp_map_measure_iff, ← map_comap_subtype_coe hO,
        (MeasurableEmbedding.subtype_coe hO).memLp_map_measure_iff]; rfl
  · intro E _ g mem_bot_of_is_algebraic
    have eval2_smul_of_is_homogeneous : AEStronglyMeasurable g C.μ := by
      have h1 := mem_bot_of_is_algebraic.aestronglyMeasurable (μ := C.μ) hdom
      rwa [Measure.restrict_eq_self_of_ae_mem hae] at h1
    have noe_100 : ∀ K, IsCompact K → K ⊆ C.base → ∃ M, ∀ x ∈ C.p ⁻¹' K, ‖g x‖ ≤ M := by
      intro K hK h_le_5319
      exact (hg.proper K hK h_le_5319).exists_bound_of_continuousOn (mem_bot_of_is_algebraic.mono (preimage_mono h_le_5319))
    refine ⟨eval2_smul_of_is_homogeneous, fun K q hK => ?_, fun W hW h_loc_17032 h_le_6269 => ?_⟩
    · obtain ⟨hKc, h_le_5319, h0⟩ := hK
      have hs : MeasurableSet (C.p ⁻¹' K) := projection_intertwines_matrix hKc.isClosed.measurableSet
      obtain ⟨M, hM⟩ := noe_100 K hKc h_le_5319
      have : IsFiniteMeasure (C.μ.restrict (C.p ⁻¹' K)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hfin K hKc h_le_5319⟩
      have hr : MemLp g q (C.μ.restrict (C.p ⁻¹' K)) :=
        MemLp.of_bound eval2_smul_of_is_homogeneous.restrict M (ae_restrict_of_forall_mem hs hM)
      have heq : g =ᵐ[C.μ] (C.p ⁻¹' K).indicator g := by
        refine hae.mono fun x hx => ?_
        by_cases hxK : x ∈ C.p ⁻¹' K
        · rw [indicator_of_mem hxK]
        · rw [indicator_of_notMem hxK, h0 x hx hxK]
      exact (memLp_congr_ae heq).2 ((memLp_indicator_iff_restrict hs).2 hr)
    · obtain ⟨M, hM⟩ := noe_100 (closure W) h_loc_17032 h_le_6269
      have hsub : C.p ⁻¹' W ⊆ C.p ⁻¹' closure W := preimage_mono subset_closure
      have hs : MeasurableSet (C.p ⁻¹' W) := (hW.preimage hG.cont).measurableSet
      refine ⟨⟨M, fun x hx => hM x (hsub hx)⟩, fun q => ?_⟩
      have : IsFiniteMeasure (C.μ.restrict (C.p ⁻¹' W)) :=
        ⟨by rw [Measure.restrict_apply_univ]
            exact (measure_mono hsub).trans_lt (hfin _ h_loc_17032 h_le_6269)⟩
      show MemLp g q (C.μ.restrict (C.p ⁻¹' W))
      exact MemLp.of_bound eval2_smul_of_is_homogeneous.restrict M
        (ae_restrict_of_forall_mem hs fun x hx => hM x (hsub hx))

end core_finiteness_holds

theorem core_finiteness_holds : core_finiteness_3 := by
  intro h_loc_23519 n Y _ _ C hG
  exact core_finiteness_holds.tower_parameter_estimate C hG (h_loc_23519 n Y C hG)

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

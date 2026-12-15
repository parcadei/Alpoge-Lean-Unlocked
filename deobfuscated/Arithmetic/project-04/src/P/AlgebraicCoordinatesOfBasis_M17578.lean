import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace analytic_section_property_1

open Hyperbolic_1 (Space_1)
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ContDiff

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ} {C : AuxiliaryPolynomialBounds Y n}

lemma local_section_iff {O : Set (Space_1 n)} {σ : Space_1 n → Y} : C.evaluation_chart_condition O σ ↔
    IsOpen O ∧ O ⊆ C.base ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, C.p (σ ξ) = ξ := Iff.rfl

lemma continuous_at_of_chart_condition {O : Set (Space_1 n)} {σ : Space_1 n → Y} (h : C.evaluation_chart_condition O σ) {ξ : Space_1 n}
    (hξ : ξ ∈ O) : ContinuousAt σ ξ := by
  obtain ⟨h1, -, h3, -⟩ := local_section_iff.1 h
  exact h3.continuousAt (h1.mem_nhds hξ)

lemma eventually_chart_right_inverse {O : Set (Space_1 n)} {σ : Space_1 n → Y} (h : C.evaluation_chart_condition O σ) {ξ : Space_1 n}
    (hξ : ξ ∈ O) : ∀ᶠ η in 𝓝 ξ, η ∈ O ∧ C.p (σ η) = η := by
  obtain ⟨h1, -, -, h4⟩ := local_section_iff.1 h
  exact (show ∀ᶠ η in 𝓝 ξ, η ∈ O from h1.mem_nhds hξ).mono fun η hη => ⟨hη, h4 η hη⟩

lemma chart_image_mem {O : Set (Space_1 n)} {σ : Space_1 n → Y} (h : C.evaluation_chart_condition O σ) {ξ : Space_1 n}
    (hξ : ξ ∈ O) : σ ξ ∈ C.prime_quotient_substitution_relations := by
  obtain ⟨-, h2, -, h4⟩ := local_section_iff.1 h
  show C.p (σ ξ) ∈ C.base
  rw [h4 ξ hξ]
  exact h2 hξ

lemma section_eventually_eq_of_continuous_at (hC : C.Num_100) {y : Y} (hy : y ∈ C.prime_quotient_substitution_relations) {τ : Space_1 n → Y} {ξ : Space_1 n}
    (hc : ContinuousAt τ ξ) (h0 : τ ξ = y) (hp : ∀ᶠ η in 𝓝 ξ, C.p (τ η) = η) :
    C.sec y =ᶠ[𝓝 ξ] τ := by
  subst h0
  have h1 : ∀ᶠ η in 𝓝 ξ, C.sec (τ ξ) (C.p (τ η)) = τ η := hc.eventually (hC.sec _ hy).2
  filter_upwards [h1, hp] with η h1 hp
  rw [hp] at h1
  exact h1

lemma section_eventually_eq_chart (hC : C.Num_100) {O : Set (Space_1 n)} {σ : Space_1 n → Y} (h : C.evaluation_chart_condition O σ)
    {ξ : Space_1 n} (hξ : ξ ∈ O) : C.sec (σ ξ) =ᶠ[𝓝 ξ] σ :=
  section_eventually_eq_of_continuous_at hC (chart_image_mem h hξ) (continuous_at_of_chart_condition h hξ) rfl ((eventually_chart_right_inverse h hξ).mono fun _ h => h.2)

omit [MeasurableSpace Y] in
lemma eventually_ne_of_continuous_at [T2Space Y] {τ τ' : Space_1 n → Y} {ξ : Space_1 n} (hc : ContinuousAt τ ξ)
    (hc' : ContinuousAt τ' ξ) (eva_108 : τ ξ ≠ τ' ξ) : ∀ᶠ η in 𝓝 ξ, τ η ≠ τ' η := by
  obtain ⟨u, v, hu, wed_100, huv⟩ := t2_separation_nhds eva_108
  filter_upwards [hc.eventually hu, hc'.eventually wed_100] with η h1 h2
  exact huv.ne_of_mem h1 h2

lemma exists_chart_and_section_eq (hC : C.Num_100) {x : Y} (hx : x ∈ C.prime_quotient_substitution_relations) :
    (∃ O, C.evaluation_chart_condition O (C.sec x) ∧ C.p x ∈ O) ∧ C.sec x (C.p x) = x :=
  ⟨(hC.sec x hx).1, (hC.sec x hx).2.self_of_nhds⟩


lemma algebraic_coordinates_of_basis (exists_map_of_projective_relations : NormalLevelSubgroup) (hC : C.Num_100) : C.LocalSectionAxioms := by
  have := hC.t2
  have := hC.borel
  refine ⟨?restrict, fun x hx => (exists_chart_and_section_eq hC hx).2, ?mab_100, fun O σ hO => ?analytic_family_specialization_1, ?unique,
    ?proper, ?smooth, ?pull, ?integral_of_derivation_valuation_bounds, ?lift⟩
  case restrict =>
    intro B hB h_loc_7283
    refine ⟨hC.t2, hC.second, hC.borel, hB, hC.cont, ?_, ?_, ?_⟩
    · intro x hx
      have hxd : x ∈ C.prime_quotient_substitution_relations := h_loc_7283 hx
      obtain ⟨O, hO, h_loc_13692⟩ := (hC.sec x hxd).1
      obtain ⟨h1, -, h3, h4⟩ := local_section_iff.1 hO
      exact ⟨⟨O ∩ B, local_section_iff.2 ⟨h1.inter hB, inter_subset_right, h3.mono inter_subset_left,
        fun ξ hξ => h4 ξ hξ.1⟩, h_loc_13692, hx⟩, (hC.sec x hxd).2⟩
    · intro O hO hc h_mem_1786
      obtain ⟨d, σ, hs, hb⟩ := hC.split O hO hc (h_mem_1786.trans h_loc_7283)
      refine ⟨d, σ, fun i => ?_, hb⟩
      obtain ⟨h1, -, h3, h4⟩ := local_section_iff.1 (hs i)
      exact local_section_iff.2 ⟨h1, h_mem_1786, h3, h4⟩
    · intro g hg
      have hm : MeasurableSet (C.p ⁻¹' B) := (hB.preimage hC.cont).measurableSet
      show ∫⁻ x, g x ∂(C.μ.restrict (C.p ⁻¹' B)) = ∫⁻ ξ in B, ∑' x : C.p ⁻¹' {ξ}, g x
      rw [← lintegral_indicator hm, hC.mass _ (hg.indicator hm)]
      have hlo_133 : ∀ ξ, ∑' x : C.p ⁻¹' {ξ}, (C.p ⁻¹' B).indicator g x =
          B.indicator (fun ξ => ∑' x : C.p ⁻¹' {ξ}, g x) ξ := by
        intro ξ
        by_cases hξ : ξ ∈ B
        · rw [indicator_of_mem hξ]
          refine tsum_congr fun x => indicator_of_mem ?_ g
          show C.p x.1 ∈ B
          rw [show C.p x.1 = ξ from x.2]
          exact hξ
        · rw [indicator_of_notMem hξ]
          refine (tsum_congr fun x => indicator_of_notMem ?_ g).trans tsum_zero
          show C.p x.1 ∉ B
          rw [show C.p x.1 = ξ from x.2]
          exact hξ
      simp_rw [hlo_133]
      rw [lintegral_indicator hB.measurableSet, Measure.restrict_restrict hB.measurableSet,
        inter_eq_left.2 h_loc_7283]
  case mab_100 =>
    intro x hx
    obtain ⟨O, hO, h_loc_13692⟩ := (exists_chart_and_section_eq hC hx).1
    filter_upwards [eventually_chart_right_inverse hO h_loc_13692] with ξ hξ
    exact ⟨chart_image_mem hO hξ.1, hξ.2, section_eventually_eq_chart hC hO hξ.1⟩
  case analytic_family_specialization_1 =>
    refine ⟨?_, fun ξ hξ => section_eventually_eq_chart hC hO hξ⟩
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨ξ, hξ, rfl⟩
    obtain ⟨hOo, -, -, h4⟩ := local_section_iff.1 hO
    have hpc : Tendsto C.p (𝓝 (σ ξ)) (𝓝 ξ) := by
      have := hC.cont.tendsto (σ ξ)
      rwa [h4 ξ hξ] at this
    have h2 := hpc.eventually ((section_eventually_eq_chart hC hO hξ).and (hOo.mem_nhds hξ : ∀ᶠ η in 𝓝 ξ, η ∈ O))
    filter_upwards [(hC.sec _ (chart_image_mem hO hξ)).2, h2] with w h1 h2
    exact ⟨C.p w, h2.2, h2.1.symm.trans h1⟩
  case unique =>
    rintro O σ σ' hO h_loc_12522 hpre ⟨h_loc_13854, h_loc_7967, he⟩ ξ₁ h_loc_16821
    by_contra h_loc_15711
    have hopen : ∀ ξ ∈ O, σ ξ = σ' ξ → ∀ᶠ η in 𝓝 ξ, σ η = σ' η := by
      intro ξ hξ h
      have a := section_eventually_eq_chart hC hO hξ
      have b := section_eventually_eq_of_continuous_at hC (chart_image_mem hO hξ) (continuous_at_of_chart_condition h_loc_12522 hξ) h.symm
        ((eventually_chart_right_inverse h_loc_12522 hξ).mono fun _ h => h.2)
      exact a.symm.trans b
    obtain ⟨ζ, h_mem_2122, h_arg_4380, h_loc_16783⟩ := hpre (interior {ξ | σ ξ = σ' ξ}) (interior {ξ | σ ξ ≠ σ' ξ})
      isOpen_interior isOpen_interior
      (fun ξ hξ => by
        by_cases h : σ ξ = σ' ξ
        · exact Or.inl (mem_interior_iff_mem_nhds.2 (hopen ξ hξ h))
        · exact Or.inr (mem_interior_iff_mem_nhds.2 (eventually_ne_of_continuous_at (continuous_at_of_chart_condition hO hξ)
            (continuous_at_of_chart_condition h_loc_12522 hξ) h)))
      ⟨h_loc_13854, h_loc_7967, mem_interior_iff_mem_nhds.2 (hopen h_loc_13854 h_loc_7967 he)⟩
      ⟨ξ₁, h_loc_16821, mem_interior_iff_mem_nhds.2 (eventually_ne_of_continuous_at (continuous_at_of_chart_condition hO h_loc_16821) (continuous_at_of_chart_condition h_loc_12522 h_loc_16821) h_loc_15711)⟩
    have hu : ζ ∈ {ξ | σ ξ = σ' ξ} := interior_subset h_arg_4380
    have wed_100 : ζ ∈ {ξ | σ ξ ≠ σ' ξ} := interior_subset h_loc_16783
    exact wed_100 hu
  case proper =>
    intro K hK h_le_5319
    have nonvanishing_on_closed_ball_of_frequently : IsClosed (C.p ⁻¹' K) := hK.isClosed.preimage hC.cont
    have hε : ∀ ξ ∈ K, ∃ ε > 0, ball ξ ε ⊆ C.base := fun ξ hξ =>
      Metric.isOpen_iff.1 hC.isOpen ξ (h_le_5319 hξ)
    choose! ε hε0 h_le_5051 using hε
    have commuting_matrix_polynomial_relation : ∀ ξ, ∃ (d : ℕ) (σ : Fin d → Space_1 n → Y), ξ ∈ K → C.finite_lattice_configuration (ball ξ (ε ξ)) σ := by
      intro ξ
      by_cases hξ : ξ ∈ K
      · obtain ⟨d, σ, h⟩ := hC.split _ isOpen_ball (convex_ball _ _) (h_le_5051 ξ hξ)
        exact ⟨d, σ, fun _ => h⟩
      · exact ⟨0, Fin.elim0, fun h => absurd h hξ⟩
    choose d σ hσ using commuting_matrix_polynomial_relation
    obtain ⟨t, backward_orbit_weight_2, hcov⟩ := hK.elim_nhds_subcover (fun ξ => ball ξ (ε ξ / 2))
      (fun ξ hξ => ball_mem_nhds ξ (half_pos (hε0 ξ hξ)))
    let S : Space_1 n → Set Y := fun ξ =>
      ⋃ i : Fin (d ξ), Set.image (σ ξ i) (K ∩ closedBall ξ (ε ξ / 2))
    refine IsCompact.of_isClosed_subset (s := ⋃ ξ ∈ t, S ξ)
      (t.isCompact_biUnion fun ξ hξ => isCompact_iUnion fun i => ?_) nonvanishing_on_closed_ball_of_frequently ?_
    · have h_loc_21726 := backward_orbit_weight_2 ξ hξ
      refine (hK.inter_right isClosed_closedBall).image_of_continuousOn ?_
      obtain ⟨-, -, h3, -⟩ := local_section_iff.1 ((hσ ξ h_loc_21726).1 i)
      exact h3.mono fun η hη => mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hη.2)
        (half_lt_self (hε0 ξ h_loc_21726)))
    · intro z hz
      obtain ⟨ξ, h_mem_1357, h_loc_15105⟩ := mem_iUnion₂.1 (hcov hz)
      have h_loc_21726 := backward_orbit_weight_2 ξ h_mem_1357
      have h_mem_1253 : C.p z ∈ ball ξ (ε ξ) :=
        mem_ball.2 (lt_trans (mem_ball.1 h_loc_15105) (half_lt_self (hε0 ξ h_loc_21726)))
      obtain ⟨i, -, hi⟩ := ((hσ ξ h_loc_21726).2 (C.p z) h_mem_1253).surjOn
        (show z ∈ C.p ⁻¹' {C.p z} from rfl)
      exact mem_iUnion₂.2 ⟨ξ, h_mem_1357, mem_iUnion.2 ⟨i, ⟨C.p z, ⟨hz, mem_closedBall.2
        (le_of_lt (mem_ball.1 h_loc_15105))⟩, hi⟩⟩⟩
  case smooth =>
    intro E _ _ f hf
    refine ⟨fun x hx => ?_, fun O σ hO ξ hξ => ?_⟩
    · have h1 : ContinuousAt ((f ∘ C.sec x) ∘ C.p) x :=
        (hf x hx).continuousAt.comp hC.cont.continuousAt
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [(hC.sec x hx).2] with y hy
      simp only [Function.comp_apply, hy]
    · have h1 := hf _ (chart_image_mem hO hξ)
      rw [(local_section_iff.1 hO).2.2.2 ξ hξ] at h1
      exact (h1.congr_of_eventuallyEq ((section_eventually_eq_chart hC hO hξ).fun_comp f).symm).contDiffWithinAt
  case pull =>
    intro E f x hx
    obtain ⟨O, hO, h_loc_13692⟩ := (exists_chart_and_section_eq hC hx).1
    filter_upwards [eventually_chart_right_inverse hO h_loc_13692] with ξ h
    show f (C.p (C.sec x ξ)) = f ξ
    rw [h.2]
  case integral_of_derivation_valuation_bounds =>
    intro f hf
    have hat : ∀ O σ, C.evaluation_chart_condition O σ → ∀ ξ ∈ O, DifferentiableAt ℂ (f ∘ σ) ξ := by
      intro O σ hO ξ hξ
      have h1 := hf _ (chart_image_mem hO hξ)
      rw [(local_section_iff.1 hO).2.2.2 ξ hξ] at h1
      exact h1.congr_of_eventuallyEq ((section_eventually_eq_chart hC hO hξ).fun_comp f).symm
    have han : ∀ x ∈ C.prime_quotient_substitution_relations, AnalyticAt ℂ (f ∘ C.sec x) (C.p x) := by
      intro x hx
      obtain ⟨O, hO, h_loc_13692⟩ := (exists_chart_and_section_eq hC hx).1
      exact ((exists_map_of_projective_relations.integral_of_derivation_valuation_bounds n O (local_section_iff.1 hO).1).1 (f ∘ C.sec x)
        (fun ξ hξ => (hat O _ hO ξ hξ).differentiableWithinAt)).1 (C.p x) h_loc_13692
    exact ⟨fun x hx => (han x hx).contDiffAt.restrict_scalars ℝ, han,
      fun O σ hO ξ hξ => (hat O σ hO ξ hξ).differentiableWithinAt⟩
  case lift =>
    intro E _ _ O σ θ hO hθ hcs polynomial_criterion_of_level_bounds
    obtain ⟨hOo, h_arg_12961, -, h4⟩ := local_section_iff.1 hO
    have combine_arithmetic_bounds : ∀ x ∈ σ '' O, C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] θ := by
      rintro _ ⟨ξ, hξ, rfl⟩
      rw [h4 ξ hξ]
      filter_upwards [section_eventually_eq_chart hC hO hξ, hOo.mem_nhds hξ] with η h1 h2
      show (σ '' O).indicator (θ ∘ C.p) (C.sec (σ ξ) η) = θ η
      rw [h1, indicator_of_mem (mem_image_of_mem σ h2)]
      show θ (C.p (σ η)) = θ η
      rw [h4 η h2]
    have hout : ∀ x ∈ C.prime_quotient_substitution_relations, x ∉ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] 0 := by
      intro x hx h_loc_13692
      obtain ⟨⟨O', h_loc_12522, h_loc_17594⟩, homogeneous_component_eq_self_1⟩ := exists_chart_and_section_eq hC hx
      by_cases ht : C.p x ∈ tsupport θ
      · have hξ : C.p x ∈ O := polynomial_criterion_of_level_bounds ht
        have eva_108 : C.sec x (C.p x) ≠ σ (C.p x) := by
          rw [homogeneous_component_eq_self_1]
          exact fun h => h_loc_13692 ⟨_, hξ, h.symm⟩
        filter_upwards [eventually_ne_of_continuous_at (continuous_at_of_chart_condition h_loc_12522 h_loc_17594) (continuous_at_of_chart_condition hO hξ) eva_108, eventually_chart_right_inverse h_loc_12522 h_loc_17594]
          with η h1 h2
        show (σ '' O).indicator (θ ∘ C.p) (C.sec x η) = 0
        refine indicator_of_notMem ?_ _
        rintro ⟨η', complex_coordinates, he⟩
        have : η' = η := by rw [← h4 η' complex_coordinates, he, h2.2]
        subst this
        exact h1 he.symm
      · have exi_115 : ∀ᶠ η in 𝓝 (C.p x), η ∉ tsupport θ :=
          (isClosed_tsupport θ).isOpen_compl.mem_nhds ht
        filter_upwards [exi_115, eventually_chart_right_inverse h_loc_12522 h_loc_17594] with η h1 h2
        show (σ '' O).indicator (θ ∘ C.p) (C.sec x η) = 0
        by_cases hm : C.sec x η ∈ σ '' O
        · rw [indicator_of_mem hm]
          show θ (C.p (C.sec x η)) = 0
          rw [h2.2]
          exact image_eq_zero_of_notMem_tsupport h1
        · exact indicator_of_notMem hm _
    refine ⟨fun x hx => ?_, ⟨hcs.isCompact, polynomial_criterion_of_level_bounds.trans h_arg_12961, fun x hx ht => ?_⟩,
      fun x hx => ⟨combine_arithmetic_bounds x, hout x hx⟩⟩
    · by_cases hm : x ∈ σ '' O
      · exact hθ.contDiffAt.congr_of_eventuallyEq (combine_arithmetic_bounds x hm)
      · exact (contDiff_const (c := (0 : E))).contDiffAt.congr_of_eventuallyEq (hout x hx hm)
    · show (σ '' O).indicator (θ ∘ C.p) x = 0
      by_cases hm : x ∈ σ '' O
      · rw [indicator_of_mem hm]
        exact image_eq_zero_of_notMem_tsupport (f := θ) ht
      · exact indicator_of_notMem hm _

end analytic_section_property_1

theorem analytic_section_property_1 : analytic_growth_of_normal_level_subgroup := by
  intro exists_map_of_projective_relations n Y _ _ C hC
  exact _root_.w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis.analytic_section_property_1.algebraic_coordinates_of_basis exists_map_of_projective_relations hC

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

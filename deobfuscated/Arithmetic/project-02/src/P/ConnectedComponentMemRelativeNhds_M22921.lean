import P.ExistsValuationAdaptedCoordinates_M66415

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Core
open Hyperbolic_1 (Space_1)

variable {Y : Type} [TopologicalSpace Y] {m : ℕ}

private lemma exists_local_evaluation_section (l : EquivariantRadialContraction) {V : BoundaryClosedFlags Y m} (hV : V.radial_contraction_condition) {x : Y} (hx : x ∈ V.Ω) :
    ∃ (r : ℝ) (σ : Space_1 m → Y), 0 < r ∧ V.evaluation_chart_condition (ball (V.p x) r) σ ∧ σ (V.p x) = x := by
  obtain ⟨-, -, hsplit, -⟩ := l.analytic_family_specialization_1 m Y V hV
  have hopen : IsOpen {ξ : Space_1 m | MvPolynomial.eval ξ V.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval V.Δ) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (V.p x) (hV.2.1 x hx)
  obtain ⟨σ, hσ, hbij⟩ := hsplit (ball (V.p x) r) isOpen_ball (convex_ball _ _) fun ξ hξ => hball hξ
  obtain ⟨i, -, hi⟩ := (hbij (V.p x) (mem_ball_self hr)).surjOn (show x ∈ V.exists_nearby_value_with_bounded_finset (V.p x) from ⟨hx, rfl⟩)
  exact ⟨r, σ i, hr, hσ i, hi⟩

private lemma connected_component_mem_relative_nhds (l : EquivariantRadialContraction) {V : BoundaryClosedFlags Y m} (hV : V.radial_contraction_condition) {x : Y}
    (hx : x ∈ V.Ω) : connectedComponentIn V.Ω x ∈ 𝓝[V.Ω] x := by
  obtain ⟨hcont, -, -, hloc, -⟩ := l.analytic_family_specialization_1 m Y V hV
  obtain ⟨r, σ, hr, hσ, h_loc_12867⟩ := exists_local_evaluation_section l hV hx
  have hsub : σ '' ball (V.p x) r ⊆ connectedComponentIn V.Ω x := by
    refine IsPreconnected.subset_connectedComponentIn ?_ ⟨V.p x, mem_ball_self hr, h_loc_12867⟩ ?_
    · exact (convex_ball _ _).isPreconnected.image _ hσ.2.1
    · rintro _ ⟨ξ, hξ, rfl⟩
      exact (hσ.2.2 ξ hξ).1
  have h₁ : ∀ᶠ y in 𝓝[V.Ω] x, σ (V.p y) = y := by
    have h := hloc _ σ hσ (V.p x) (mem_ball_self hr)
    rwa [h_loc_12867] at h
  have h₂ : ∀ᶠ y in 𝓝[V.Ω] x, V.p y ∈ ball (V.p x) r := (hcont x hx) (ball_mem_nhds _ hr)
  filter_upwards [h₁, h₂] with y hy hyb
  exact hsub ⟨V.p y, hyb, hy⟩

private lemma exists_countable_component_representatives (l : EquivariantRadialContraction) {V : BoundaryClosedFlags Y m} (hV : V.radial_contraction_condition) :
    ∃ T : Set Y, T.Countable ∧ T ⊆ V.Ω ∧
      ∀ y ∈ V.Ω, ∃ x ∈ T, connectedComponentIn V.Ω y = connectedComponentIn V.Ω x := by
  obtain ⟨⟨-, aev_102, -⟩, -⟩ := l.mass m Y V hV
  let W : V.Ω → Set V.Ω := fun x => Subtype.val ⁻¹' connectedComponentIn V.Ω x
  have hW : ∀ x, IsOpen (W x) := by
    intro x
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hxy : connectedComponentIn V.Ω x = connectedComponentIn V.Ω y := connectedComponentIn_eq hy
    show Subtype.val ⁻¹' connectedComponentIn V.Ω x ∈ 𝓝 y
    rw [hxy, preimage_coe_mem_nhds_subtype]
    exact connected_component_mem_relative_nhds l hV y.2
  obtain ⟨S, hS, hSU⟩ := TopologicalSpace.isOpen_iUnion_countable W hW
  refine ⟨Subtype.val '' S, hS.image _, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · intro y hy
    have hmem : (⟨y, hy⟩ : V.Ω) ∈ ⋃ x ∈ S, W x := by
      rw [hSU]
      exact mem_iUnion.2 ⟨⟨y, hy⟩, mem_connectedComponentIn hy⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hmem
    exact ⟨x, ⟨x, hx, rfl⟩, (connectedComponentIn_eq hyx).symm⟩

private lemma volume_image_ne_zero (l : EquivariantRadialContraction) {V : BoundaryClosedFlags Y m} (hV : V.radial_contraction_condition) {x : Y} (hx : x ∈ V.Ω) :
    volume (V.p '' V.Ω) ≠ 0 := by
  obtain ⟨r, σ, hr, hσ, -⟩ := exists_local_evaluation_section l hV hx
  intro h
  refine (measure_ball_pos volume (V.p x) hr).ne' (measure_mono_null ?_ h)
  intro ξ hξ
  exact ⟨σ ξ, (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩

theorem intermediate_field_continuity_8 : continuous_field_condition_2 := by
  intro l v us iso automorphy_factor_pow_ne_zero_and_continuous n X _ A U hU hA
  obtain ⟨c, hc⟩ := us (n + 1) U.Δ
  have h_loc_16687 : ∀ j, (U.pull (A.proj j)).radial_contraction_condition := fun j =>
    (l.cover (n + 1) X (A.IterateUpperBound j) U (A.proj j) _ hU.1 ((v X A j).2.1 (n + 1) U)).1
  have hsep : ∀ j, (U.pull (A.proj j)).valuation_subrings_agree_at c := fun j => hc _ _ (h_loc_16687 j) rfl
  refine ⟨c, fun μ => ?_⟩
  by_contra eva_108
  push Not at eva_108
  choose T hme_102 h_mem_2282 hT using fun j => exists_countable_component_representatives l (h_loc_16687 j)
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  apply volume_image_ne_zero l hU.1 hx₀
  refine measure_mono_null (t := ⋃ j, ⋃ z ∈ T j, (U.p ∘ A.proj j) ''
    {w ∈ ((U.pull (A.proj j)).comp z).Ω | ((U.pull (A.proj j)).comp z).NormalizedMomentBounds c w μ}) ?_
    (measure_iUnion_null fun j => (measure_biUnion_null_iff (hme_102 j)).2 fun z hz => eva_108 j z (h_mem_2282 j hz))
  rintro _ ⟨x, hx, rfl⟩
  have h_ne_zero_207 : (A.proj 0 ⁻¹' {x}).Nonempty := by
    rw [← Set.encard_ne_zero, ((v X A 0).2.1 (n + 1) U).2 x hx]
    exact_mod_cast (v X A 0).1.ne'
  obtain ⟨y₀, hy₀⟩ := h_ne_zero_207
  obtain ⟨z₀, rfl⟩ := Quotient.mk''_surjective y₀
  have hπ : A.π z₀ = x := hy₀
  have hz₀ : A.π z₀ ∈ U.Ω := hπ ▸ hx
  obtain ⟨j, hfin⟩ := iso (n + 1) c μ X A U z₀ hU.1 hA hsep hz₀
  have hy : (Quotient.mk'' z₀ : A.IterateUpperBound j) ∈ (U.pull (A.proj j)).Ω := hz₀
  have h_loc_15574 := (automorphy_factor_pow_ne_zero_and_continuous n c μ (A.IterateUpperBound j) (U.pull (A.proj j)) (h_loc_16687 j) (hsep j) _ hy hfin).2
  obtain ⟨z, h_loc_16434, hcomp⟩ := hT j _ hy
  have hreg : (U.pull (A.proj j)).comp (Quotient.mk'' z₀) = (U.pull (A.proj j)).comp z := by
    unfold BoundaryClosedFlags.comp
    rw [hcomp]
  rw [hreg] at h_loc_15574
  refine mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨z, h_loc_16434, Quotient.mk'' z₀, ⟨?_, h_loc_15574⟩, congrArg U.p hπ⟩⟩
  show _ ∈ connectedComponentIn _ z
  rw [← hcomp]
  exact mem_connectedComponentIn hy

end w_arith.PolynomialLinearAlgebra_1.Core

import P.DifferentiableGermTransfer_M68059

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.MeasureChange
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V : BoundaryClosedFlags X n} {J : X → ℂ}

theorem uniform_bound_on_compact_flats (sh : extend_family_off_zero_locus) (map_tensor_action_1 : meromorphic_differential_condition_1) (hU : U.radial_contraction_condition) (h : U.has_unit_multiplier V J) :
    ∃ N : ℕ → Set X, (∀ k, IsOpen (N k)) ∧ V.Ω ⊆ ⋃ k, N k ∧ ∀ k, ∃ O σ, U.evaluation_chart_condition O σ ∧ MapsTo σ O V.Ω ∧
      InjOn (V.p ∘ σ) O ∧ N k ∩ U.Ω ⊆ σ '' O := by
  have hs := domain_subset_of_unit_multiplier h
  have key : ∀ x ∈ V.Ω, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∃ O σ, U.evaluation_chart_condition O σ ∧ MapsTo σ O V.Ω ∧
      InjOn (V.p ∘ σ) O ∧ N ∩ U.Ω ⊆ σ '' O := by
    intro x hx
    obtain ⟨O', τ, -, -, hτ⟩ := radial_contraction_differentiability sh h.1 x hx
    have hV := domain_mem_nhds_within sh hU h hx
    have hA : {y ∈ V.Ω | τ (V.p y) = y} ∈ 𝓝[U.Ω] x := by
      refine inter_mem hV ?_
      rw [nhdsWithin_restrict'' _ hV, inter_eq_right.2 hs]
      exact hτ
    obtain ⟨r, hr, σ, hσ, e⟩ := exists_local_evaluation_chart sh hU (hs hx)
    have hm : σ ⁻¹' {y ∈ V.Ω | τ (V.p y) = y} ∈ 𝓝 (U.p x) := by
      rw [← mem_map, map_nhds_chart sh hU hσ (mem_ball_self hr), e]
      exact hA
    obtain ⟨O, hO, hOo, h_loc_13692⟩ := _root_.mem_nhds_iff.1 (inter_mem hm (ball_mem_nhds _ hr))
    have h_mem_537 := evaluation_chart_condition_mono hσ hOo fun ξ hξ => (hO hξ).2
    have has_fderiv_at_im_of_has_deriv_at : σ '' O ∈ 𝓝[U.Ω] x := by
      rw [← e, ← map_nhds_chart sh hU h_mem_537 h_loc_13692]
      exact image_mem_map (hOo.mem_nhds h_loc_13692)
    obtain ⟨N, hN, h_loc_6434, hsub⟩ := mem_nhdsWithin.1 has_fderiv_at_im_of_has_deriv_at
    refine ⟨N, hN, h_loc_6434, O, σ, h_mem_537, fun ξ hξ => (hO hξ).1.1, fun ξ hξ ζ hζ hp => ?_, hsub⟩
    have : σ ξ = σ ζ := by rw [← (hO hξ).1.2, ← (hO hζ).1.2]; exact congrArg τ hp
    rw [← (h_mem_537.2.2 ξ hξ).2, ← (h_mem_537.2.2 ζ hζ).2, this]
  choose N hN h_loc_6434 hO using key
  have := (map_tensor_action_1 n X V h.1).1.2.1
  obtain ⟨s, aev_102, hcov⟩ := TopologicalSpace.countable_cover_nhds (f := fun x : V.Ω => Subtype.val ⁻¹' N x x.2)
    fun x => ((hN x x.2).preimage continuous_subtype_val).mem_nhds (h_loc_6434 x x.2)
  have hmem : ∀ x : V.Ω, ∃ y ∈ s, x.1 ∈ N y y.2 := fun x => by simpa using hcov.ge (mem_univ x)
  obtain ⟨x₀, hx₀⟩ := h.2.1
  obtain ⟨c, hc⟩ := aev_102.exists_eq_range ((hmem ⟨x₀, hx₀⟩).imp fun y hy => hy.1)
  refine ⟨fun k => N (c k) (c k).2, fun k => hN _ _, fun x hx => ?_, fun k => hO _ _⟩
  obtain ⟨y, hy, hxy⟩ := hmem ⟨x, hx⟩
  obtain ⟨k, rfl⟩ := hc.subset hy
  exact mem_iUnion.2 ⟨k, hxy⟩

theorem integral_tsum_1 (map_tensor_action_1 : meromorphic_differential_condition_1) [MeasurableSpace X] [BorelSpace X] (hU : U.radial_contraction_condition) {g : ℕ → X → ℝ≥0∞}
    (hg : ∀ k, Measurable (U.Ω.domRestrict (g k))) : U.paired_integrals_eq_diagonal (fun x => ∑' k, g k x) = ∑' k, U.paired_integrals_eq_diagonal (g k) := by
  obtain ⟨μ, -, -, hμ⟩ := (map_tensor_action_1 n X U hU).1.2.2.2
  rw [(hμ (fun x => ∑' k, g k x) (Measurable.tsum hg)).2]
  simp only [fun k => (hμ _ (hg k)).2]
  exact lintegral_tsum fun k => (hg k).aemeasurable

theorem measurable_restrict_indicator_of_continuous_on [MeasurableSpace X] [BorelSpace X] {A S : Set X} {F : X → ℝ≥0∞}
    (hS : MeasurableSet S) (hF : ContinuousOn F (S ∩ A)) : Measurable (A.domRestrict (S.indicator F)) := by
  classical
  have hc : ContinuousOn (fun x : A => F x) (Subtype.val ⁻¹' S) :=
    hF.comp continuous_subtype_val.continuousOn fun x hx => ⟨hx, x.2⟩
  have := hc.measurable_piecewise (g := fun _ => 0) continuousOn_const (measurable_subtype_coe hS)
  convert this using 1
  ext x
  simp [indicator, piecewise]

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.MeasureChange

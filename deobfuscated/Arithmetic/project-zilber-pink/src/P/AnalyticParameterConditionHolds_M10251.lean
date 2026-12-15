import P.AnalyticLocalSection_M20876
set_option autoImplicit false

namespace finite_scale_index.holds_after_finite_extension
open SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms
open Filter Topology Metric

private lemma generic_relations_rational_matrix {g : TranslatedThresholdFamily} {m d e : Type} [Fintype m] [Fintype d] [Fintype e] {U : siegel_uniformization_1 g m}
    {Q : BlockNormalFormConditions d (m ⊕ e)} {w : d → ℂ} {q : EquivariantFiltrationFamily g e} {γ : GermExpressionBound g} (hγ : γ ∈ U.Γ)
    (hq : Com_101 U Q w q) : Com_101 U Q w (exists_rational_matrix_polynomials γ q) := by
  obtain ⟨hh, h_mem_2487, heq⟩ := hq
  refine ⟨hh, (U.der_100 γ hγ q.1 h_mem_2487).1, ?_⟩
  simpa only [exists_rational_matrix_polynomials, (U.der_100 γ hγ q.1 h_mem_2487).2] using heq

theorem analytic_parameter_condition_holds_1 : analytic_parameter_condition := by
  intro polynomial_condition_7 analytic_condition_2 g m d _ _ U Q Z i int_109 h_loc_23508 h_loc_625 hsurj
  obtain ⟨wei_121, hw0⟩ := (polynomial_condition_7 d Q.h Q.ne).nonempty
  obtain ⟨r, hr, 𝓑, h_arg_14045, hball, h_arg_9960, hcov⟩ := analytic_condition_2 g m d Empty U Q wei_121 hw0
  have rea_104 : ball wei_121 (r / 2) ⊆ ball wei_121 r := ball_subset_ball (half_le_self hr.le)
  have hcb : closedBall wei_121 (r / 2) ⊆ ball wei_121 r := closedBall_subset_ball (half_lt_self hr)
  set T : Set ((d → ℂ) × (m → ℂ)) := {p | p.2 ∈ Z ∧ p.2 ∘ i = p.1}
  have hT : IsClosed T := by
    refine (int_109.preimage continuous_snd).inter (isClosed_eq ?_ continuous_fst)
    exact continuous_pi fun k => (continuous_apply (i k)).comp continuous_snd
  have hcont : ∀ b : 𝓑, ContinuousOn (fun w => (w, U.x (b.1.1 w).1)) (closedBall wei_121 (r / 2)) := by
    intro b
    have hb := h_arg_9960 b.1 b.2
    have h1 : ContinuousOn (fun w => U.x (b.1.1 w).1) (ball wei_121 r) :=
      U.ana_103.continuousOn.comp hb.1.continuousOn.fst fun w hw => (hb.2.2 w hw).1
    exact continuousOn_id.prodMk (h1.mono hcb)
  set A : 𝓑 → Set (d → ℂ) := fun b =>
    closedBall wei_121 (r / 2) ∩ (fun w => (w, U.x (b.1.1 w).1)) ⁻¹' T
  have hA : ∀ b, IsClosed (A b) := fun b =>
    (hcont b).preimage_isClosed_of_isClosed isClosed_closedBall hT
  have h_exists_96 : ∀ w ∈ ball wei_121 (r / 2), ∃ b : 𝓑, w ∈ A b := by
    intro w hw
    obtain ⟨z, hz, hzw⟩ := hsurj w (hball w (rea_104 hw))
    obtain ⟨v, wed_100, h_loc_12225⟩ := h_loc_23508 hz
    let q : EquivariantFiltrationFamily g Empty := (v, fun e => e.elim)
    have hq : Com_101 U Q w q := by
      refine ⟨hball w (rea_104 hw), wed_100, fun j => ?_⟩
      rcases j with j | e
      · have := h_loc_625 z hz j
        rw [hzw, ← h_loc_12225] at this
        exact this
      · exact e.elim
    obtain ⟨γ, hγ, b, hb, hmem⟩ := hcov w (rea_104 hw) q hq
    have heq := ((h_arg_9960 b hb).2.2 w (rea_104 hw)).2 _ hmem (generic_relations_rational_matrix hγ hq)
    have hx : U.x (b.1 w).1 = z := by
      rw [← heq]
      exact ((U.der_100 γ hγ v wed_100).2).trans h_loc_12225
    refine ⟨⟨b, hb⟩, ball_subset_closedBall hw, ?_⟩
    show U.x (b.1 w).1 ∈ Z ∧ U.x (b.1 w).1 ∘ i = w
    rw [hx]
    exact ⟨hz, hzw⟩
  obtain ⟨exi_122, -⟩ := h_exists_96 wei_121 (mem_ball_self (half_pos hr))
  have := h_arg_14045.to_subtype
  set f : 𝓑 → Set (d → ℂ) := fun b => A b ∪ (ball wei_121 (r / 2))ᶜ
  have hf : ∀ b, IsClosed (f b) := fun b => (hA b).union isOpen_ball.isClosed_compl
  have hfU : ⋃ b, f b = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ ball wei_121 (r / 2)
    · obtain ⟨b, hb⟩ := h_exists_96 w hw
      exact Set.mem_iUnion.2 ⟨b, Or.inl hb⟩
    · exact Set.mem_iUnion.2 ⟨exi_122, Or.inr hw⟩
  obtain ⟨p, h_monic_25, hpU⟩ := (dense_iUnion_interior_of_closed hf hfU).inter_open_nonempty
    (ball wei_121 (r / 2)) isOpen_ball ⟨wei_121, mem_ball_self (half_pos hr)⟩
  obtain ⟨b, hpb⟩ := Set.mem_iUnion.1 hpU
  have hV : interior (f b) ∩ ball wei_121 (r / 2) ∈ 𝓝 p :=
    (isOpen_interior.inter isOpen_ball).mem_nhds ⟨hpb, h_monic_25⟩
  refine ⟨p, b.1.1, (h_arg_9960 b.1 b.2).1 p (rea_104 h_monic_25), Filter.mem_of_superset hV fun w hw => ?_⟩
  have h_lt_62 : w ∈ A b := by
    rcases interior_subset hw.1 with h | h
    · exact h
    · exact absurd hw.2 h
  obtain ⟨h_loc_4923, h_integrable_8⟩ : U.x (b.1.1 w).1 ∈ Z ∧ U.x (b.1.1 w).1 ∘ i = w := h_lt_62.2
  have hwr : w ∈ ball wei_121 r := hcb h_lt_62.1
  refine ⟨⟨hball w hwr, ((h_arg_9960 b.1 b.2).2.2 w hwr).1, fun j => ?_⟩, h_loc_4923, h_integrable_8⟩
  rcases j with j | e
  · have := h_loc_625 _ h_loc_4923 j
    rw [h_integrable_8] at this
    exact this
  · exact e.elim

end finite_scale_index.holds_after_finite_extension

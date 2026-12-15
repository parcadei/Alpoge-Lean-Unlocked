import P.VolumeZeroSetBall_M07922

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

theorem analytic_differentiability_law : analytic_chart_condition_9 := by
  intro k rem n O h hO hc hh ⟨h_loc_13854, h_loc_7967, eva_108⟩
  have h_exists_106 : ∀ ξ ∈ O, ∃ᶠ z in 𝓝 ξ, h z ≠ 0 := fun ξ hξ exi_115 =>
    eva_108 ((k.analytic_ball_subalgebra n O hO).1 h hh |>.1.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hξ
      (exi_115.mono fun z hz => not_not.1 hz) h_loc_7967)
  have h_loc_17519 : O ⊆ closure {ξ ∈ O | h ξ ≠ 0} := fun ξ hξ =>
    mem_closure_iff_frequently.2 (((h_exists_106 ξ hξ).and_eventually (hO.mem_nhds hξ)).mono fun z hz => ⟨hz.2, hz.1⟩)
  refine ⟨h_loc_17519, DifferentiableMeasureMap.volume_zero_set_of_frequently_ne_zero hO hh h_exists_106, isPreconnected_of_forall_constant ?_⟩
  intro u hu x hx y hy
  have hS : IsOpen {ξ ∈ O | h ξ ≠ 0} := hh.continuousOn.isOpen_inter_preimage hO isOpen_ne
  let c : Bool → ℂ := fun b => cond b 1 0
  have h_inj_175 : Function.Injective c := by
    rintro (_ | _) (_ | _) <;> simp [c]
  have hf : DifferentiableOn ℂ (c ∘ u) {ξ ∈ O | h ξ ≠ 0} := by
    intro z hz
    have exi_115 : ∀ᶠ w in 𝓝 z, u w = u z :=
      (hu.continuousAt (hS.mem_nhds hz)).eventually (p := fun b => b = u z) (by simp [nhds_discrete])
    exact ((differentiableAt_const (c (u z))).congr_of_eventuallyEq
      (exi_115.mono fun w hw => congrArg c hw)).differentiableWithinAt
  obtain ⟨g, hg, hgf⟩ := rem n O h (c ∘ u) hO hh h_loc_17519 hf fun ξ _ => ⟨1, one_pos, by
    refine lt_of_le_of_lt (lintegral_mono (g := fun _ => 1) fun z => ?_) ?_
    · cases hz : u z <;> simp [c, hz]
    · rw [setLIntegral_one]
      exact (measure_mono inter_subset_left).trans_lt measure_ball_lt_top⟩
  have hfin : (range c).Finite := finite_range c
  have hmaps : MapsTo g O (range c) := fun z hz => by
    have := ((hg.continuousOn z hz).mono (sep_subset _ _)).mem_closure_image (h_loc_17519 hz)
    refine hfin.isClosed.closure_subset (closure_mono ?_ this)
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨u w, (hgf hw).symm⟩
  have := hc.constant_of_mapsTo hfin.isDiscrete hg.continuousOn hmaps hx.1 hy.1
  rw [hgf hx, hgf hy] at this
  exact h_inj_175 this

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace

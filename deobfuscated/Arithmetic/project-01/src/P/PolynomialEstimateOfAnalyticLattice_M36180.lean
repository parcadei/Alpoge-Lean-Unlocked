import P.BoundedLatticePairsOfMem_M20449
import P.MatrixBoundsOfEntrywiseApprox_M68267
set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology Set
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector

open HomogeneousContinuity in
theorem polynomial_estimate_of_analytic_lattice : AnalyticLatticeHypotheses → local_family_trivialization_exists := by
  intro o n N k d a b J _ U G Z ε pro_100 pj s hs
  have fl := o.first_variable_not_mem_ideal
  have ge := o.log_product_ratio_le_matrix_bound
  have gc := o.sum_finite_place_le_height
  have eta_100 := o.AnalyticFieldExtension
  have nb := o.NumberFieldLinearAlgebra
  classical
  have key := exists_limit_polynomial_system fl ge gc eta_100 pro_100 pj hs
  have number_field_pair_height := pro_100.isOpen.mem_nhds hs
  obtain ⟨δ, δ0, ev⟩ := nb (Fin N → Fin N → ℂ) (E k) (fun t => range (ε t)) (Bou_100 (G s)) s
    (isCompact_range (pj s hs).lines.1.continuous) (fun A h_loc_16640 h => by
      filter_upwards [number_field_pair_height, eventually_cone_projection_mem pro_100 hs A h_loc_16640 fun x m => h ((pj s hs).lines.2.ge ⟨x, m, rfl⟩)] with t h_mem_1071 ht z m
      obtain ⟨x, m', rfl⟩ := (pj t h_mem_1071).lines.2.le m
      exact ht x m') (by rintro _ ⟨x, rfl⟩; exact (key x).1)
  choose D O c₀ c φ P h1 h2 h3 h4 h5 abv_100 h7 using fun x => (key x).2 δ δ0
  have galois_valuation_estimate : ∀ x₀ x t, x ∈ (c₀ x₀).source → (c₀ x₀ x, t) ∈ D x₀ →
      ∀ᶠ q : E k × (Z s).M in 𝓝 (t, x), q.2 ∈ (c₀ x₀).source ∧ (c₀ x₀ q.2, q.1) ∈ D x₀ := fun x₀ x t m m' =>
    (continuousAt_snd.eventually ((c₀ x₀).open_source.eventually_mem m)).and
      (((((c₀ x₀).continuousAt m).comp_of_eq (continuousAt_snd (p := (t, x))) rfl).prodMk continuousAt_fst).eventually
        ((h1 x₀).eventually_mem m'))
  obtain ⟨W, hW, h_loc_20377, sigma_mem_subring⟩ := mem_nhds_iff.1 (ev.and (((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually
    (P := fun t x => ∃ x₀, x ∈ (c₀ x₀).source ∧ (c₀ x₀ x, t) ∈ D x₀)
      fun x _ => (galois_valuation_estimate x x s (h2 x) (h3 x)).mono fun _ m => ⟨x, m⟩).and number_field_pair_height))
  choose e he using fun t : W => HomogeneousContinuity.option_equiv_marked_label _ (HomogeneousContinuity.pull (pj t (hW t.2).2.2).lines.1.injective (hW t.2).1.1)
    (HomogeneousContinuity.pull (ρ := fun z x => dist (α := Fin N → Fin N → ℂ) x z < δ ∧ Bou_100 (G s) x z) (pj s hs).lines.1.injective (hW t.2).1.2)
  have matrix_reduction_of_auxiliary_bounds : ∀ t, Continuous (e t) := fun t => continuous_iff_continuousAt.2 fun x => by
    obtain ⟨x₀, m, m'⟩ := (hW t.2).2.1 x trivial
    obtain ⟨ht, q, -⟩ := h7 x₀ _ _ m'
    have c1 : ContinuousAt (fun x => φ x₀ (c₀ x₀ x, t.1)) x := ((abv_100 x₀).continuousOn.continuousAt ((h1 x₀).mem_nhds m')).comp
      (f := fun x => (c₀ x₀ x, t.1)) (((c₀ x₀).continuousAt m).prodMk continuousAt_const)
    refine (((c x₀ t ht).continuousAt_symm q.2.1).comp (f := fun x => φ x₀ (c₀ x₀ x, t.1)) c1).congr
      (((Continuous.prodMk_right t.1).continuousAt.eventually (galois_valuation_estimate x₀ x t m m')).mono fun x' r => ?_)
    obtain ⟨_, -, q, -⟩ := h7 x₀ _ _ r.2
    exact (he t _ _ q).symm.trans (congrArg (e t) ((c₀ x₀).left_inv r.1))
  have cusp_norm_bounds : (matrix_reduction_of_auxiliary_bounds ⟨s, sigma_mem_subring⟩).homeoOfEquivCompactToT2 = Homeomorph.refl _ := by
    refine Homeomorph.ext fun x => he ⟨s, sigma_mem_subring⟩ x x ⟨(dist_self (α := Fin N → Fin N → ℂ) (ε s x)).trans_lt δ0, ?_⟩
    obtain ⟨z, m, r⟩ := (pj s hs).lines.2.le ⟨x, rfl⟩
    show Bou_100 (G s) (ε s x) (ε s x)
    rw [← r]
    refine (relations_vanish_iff_actions_eq (pj s hs).form m.1 m.1).2 fun w _ => ?_
    have := matrix_index_avoids_shifted_indices m.1
    rw [analytic_pairing_at]
    field_simp
    ring
  refine ⟨W, sigma_mem_subring, h_loc_20377, fun t m => (hW m).2.2, fun t => (matrix_reduction_of_auxiliary_bounds t).homeoOfEquivCompactToT2, cusp_norm_bounds, fun x t mem_103 => ?_⟩
  obtain ⟨x₀, m, m'⟩ := (hW mem_103).2.1 x trivial
  refine ⟨D x₀ ∩ univ ×ˢ W, c₀ x₀, fun t => if h : t.1 ∈ O x₀ then c x₀ t h else chartAt (E n) (e t x), φ x₀, P x₀,
    ⟨(h1 x₀).inter (isOpen_univ.prod h_loc_20377), fun q r => (h7 x₀ _ _ r.1).elim fun _ v => ⟨v.1.1, r.2.2⟩, h4 x₀, fun t => ?_,
      (abv_100 x₀).mono inter_subset_left, fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.1,
      fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.2, fun t y r => ?_⟩, m, m', trivial, mem_103⟩
  · split_ifs with h
    exacts [h5 x₀ t h, (Z t).integral_of_derivation_valuation_bounds _]
  · obtain ⟨ht, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := h7 x₀ _ _ r.1
    have q : (matrix_reduction_of_auxiliary_bounds t).homeoOfEquivCompactToT2 ((c₀ x₀).symm y) = _ := he t _ _ definable_formula_exists_arrays
    simp only [dif_pos ht, q]
    exact ⟨(c x₀ t ht).right_inv bracket_quadratic_form_le.2.1, eva_104⟩

end ProjectiveVarieties_1.centralizes_rational_vector

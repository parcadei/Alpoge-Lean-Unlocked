import P.InseparableResidueComparison_M45289

set_option autoImplicit false

noncomputable section

open MvPolynomial IsLocalRing

namespace ProjectiveVarieties_1.E

theorem dedekind_condition_of_valuation_submodule : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → mem_span_iff_map_mem_and_homogeneous → dedekind_extension_hypothesis_3 → arithmetic_extension_condition_7 := by
  rintro exists_map_of_projective_relations - zero_free_polydisc_iff_ring_bifiltration ⟨c, cc, st⟩
  refine ⟨c, cc, fun σ s N n d a b L _ _ F l a0 exists_iterate_stable_prime_subset => ⟨(st σ).1, fun O exists_homogeneous_polynomial_over_algebra ⟨pr, dyadic_quadratic_valuation_bound⟩ => ?_⟩⟩
  have hq := (st σ).2 s N n d a b
  generalize c σ = q at hq exists_homogeneous_polynomial_over_algebra
  obtain ⟨F₀, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := O.subtype) (x := F)).2 fun x hx => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 (Finset.mem_coe.1 hx)
    exact ⟨⟨_, pr.1 α⟩, rfl⟩
  have e : (eval_eq_zero_of_mapped_theta_vanishing d (map O.subtype F₀)).comap (map O.subtype) = exists_nsmul_mem_lattice_span (gen (exists_ratio_generators d F₀)) := Ideal.ext fun f => by
    rw [dyadic_quadratic_valuation_bound.cut, show {g | g ∈ (eval_eq_zero_of_mapped_theta_vanishing d (map O.subtype F₀)).comap (map O.subtype) ∧ g.IsHomogeneous d} =
      (Submodule.span O (Set.range (exists_ratio_generators d F₀)) : Set (is_polynomial_map N O)) from Set.ext fun g => (zero_free_polydisc_iff_ring_bifiltration s N n d a b L O F₀ exists_iterate_stable_prime_subset pr g).symm,
      show Ideal.span (Submodule.span O (Set.range (exists_ratio_generators d F₀)) : Set (is_polynomial_map N O)) = gen (exists_ratio_generators d F₀) from
        Submodule.span_span_of_tower O (is_polynomial_map N O) _]
    rfl
  rw [e] at dyadic_quadratic_valuation_bound
  have un : ∀ y : O, O.valuation (y : L) = 1 → residue O y ≠ 0 := fun y h =>
    (residue_ne_zero_iff_isUnit y).2 ((O.valuation_eq_one_iff y).2 h)
  have mp := (exists_map_of_projective_relations.matrix_action_on_polynomial s N O F₀).2.2.2.2.2.1 _ (residue O)
  refine ⟨F₀, rfl, fun k _ φ x o => ?_, ?_⟩
  · obtain ⟨r, γ, hc⟩ := dyadic_quadratic_valuation_bound.canonical
    obtain ⟨w, c, tez_100, twm_100, -⟩ := (((exists_map_of_projective_relations.sat N O _).2.2.2.2.2.1 n a b r γ).1 hc).2 k φ x o.1 o.2
    exact ((((exists_map_of_projective_relations.gen N O _ _).1 k φ x).2 o).2 n w ⟨tez_100, twm_100⟩).2.1
  · have e2 : exists_nsmul_mem_lattice_span ((exists_nsmul_mem_lattice_span (gen (exists_ratio_generators d F₀))).map (map (residue O))) = eval_eq_zero_of_mapped_theta_vanishing d (map (residue O) F₀) := by
      obtain ⟨t, -, ht⟩ := (exists_map_of_projective_relations.exists_ratio_generators s N d).1
      rw [eval_eq_zero_of_mapped_theta_vanishing, show exists_ratio_generators d (map (residue O) F₀) = eval_eq_zero_of_aeval_eq_zero_of_indep (residue O) (exists_ratio_generators d F₀) from _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
        rw [ht, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map, coeff_map, ht], ((exists_map_of_projective_relations.gen N O _ _).2.2.2 _ (residue O)).1]
      exact le_antisymm (((exists_map_of_projective_relations.sat N _ _).2.2.1 _ ((exists_map_of_projective_relations.sat N O _).2.2.2.2.2.2 _ (residue O)).1).trans (exists_map_of_projective_relations.sat N _ _).2.1.le)
        ((exists_map_of_projective_relations.sat N _ _).2.2.1 _ (Ideal.map_mono (exists_map_of_projective_relations.sat N O _).1))
    obtain ⟨I, hI⟩ := hq (ResidueField O) (map (residue O) F₀) (by omega)
      (map_natCast (residue O) q ▸ un q ((congrArg O.valuation (map_natCast O.subtype q)).trans exists_homogeneous_polynomial_over_algebra)) a0 exists_iterate_stable_prime_subset.pos
      (mp.2.2.2.2 d ((support_map_of_injective F₀ O.subtype_injective).ge.trans exists_iterate_stable_prime_subset.multiadditive_extension)) (fun z => by
        obtain ⟨α, h⟩ := pr.2
        rw [coeff_map] at h
        refine un _ h ((coeff_map _ _ _).symm.trans ?_)
        rw [z]
        rfl)
      (e2 ▸ ((exists_map_of_projective_relations.sat N O _).2.2.2.2.2.2 _ (residue O)).2.2.2.2 n d a b dyadic_quadratic_valuation_bound)
    rw [mp.2.2.1] at hI
    exact ⟨I, (residue_ne_zero_iff_isUnit _).1 fun z => hI ((RingHom.map_det _ _).symm.trans z)⟩

end ProjectiveVarieties_1.E

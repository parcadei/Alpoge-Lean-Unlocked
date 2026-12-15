import P.ExistsFiniteIterateRepresentatives_M08185
import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical NNReal

theorem linear_independence_modular_criterion : modular_basis_lifting_condition := by
  intro scaled_det_eq_of_mem_span definable_of_prime_presentations partial_derivative_relations L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn r q hq hon
  have map_mod_principal : ∀ j, q j ∈ X.R n 0 := fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩
  have real_coordinate : ∀ j i, M.complex_differentiable_iff_antilinear_zero X n i (q j) ≤ 1 := fun j =>
    (finite_places_bound hM definable_of_prime_presentations ht hg (by omega) (map_mod_principal j) 1).1 ((unit_norm_and_coeff_le hon).1 j).le
  have comb : ∀ (c : Fin r → Ω) (l : Fin r → L), (∀ j, SquareCornerBounds b.1 (c j) (l j)) → ∀ i, _ := fun c l h i =>
    cusp_bounds_sum hM (n := n) (i := i) Finset.univ fun j _ => cusp_norm_smul hM (h j) (real_coordinate j i)
  refine ⟨Fintype.linearIndependent_iff.2 fun l hl j => ?_, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · refine (square_corner_bounds_algebra_map (b := b) (l j)).plane_interpolation_bound ?_
    rw [SquareCornerBounds, map_zero, sub_zero]
    refine ((unit_norm_and_coeff_le hon).2 (fun j => algebraMap L Ω (l j)) j).trans_lt ?_
    rw [(definable_of_prime_presentations L Ω F t ht hg X b S M hM).2.2.2.1 n (by omega) _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (map_mod_principal l)), Finset.sup_lt_iff (by simp)]
    intro i _
    obtain ⟨h1, h2⟩ := comb _ l (fun j => square_corner_bounds_algebra_map _) i
    exact (hM.ad_mul_vec_eq_zero_map i _ h1).1 (h2.trans (by simpa [Finset.sum_apply] using congrFun hl i))
  · rintro _ ⟨j, rfl⟩
    simpa [eventual_estimate_of_galois_measure] using ((definable_of_prime_presentations L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).1 _ (map_mod_principal j) (real_coordinate j)
  · obtain ⟨s, hs, h1, rfl⟩ := scaled_det_eq_of_mem_span.exists_theta_mem_mul_with_smul_identity L Ω F t ht hg X b S M hM hB n hn y hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hq.ge hs)
    choose l hl using fun j => ((partial_derivative_relations L Ω F t ht hg X b S M hM).1 _).1 (((unit_norm_and_coeff_le hon).2 c j).trans h1)
    exact (Submodule.mem_span_range_iff_exists_fun L).2 ⟨l, funext fun i => by
      simpa [Finset.sum_apply] using (comb c l hl i).2.symm⟩

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

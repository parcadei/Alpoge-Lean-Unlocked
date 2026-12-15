import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical NNReal

theorem integral_matrix_submodule_property : integral_matrix_degree_bound := by
  intro cl definable_of_prime_presentations co lo partial_derivative_relations rc pow_100 cusp_norm_bounds L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf n hn e r q τ hq hon he ⟨m, hm, hτ⟩
  have aev_100 := fun i => (pow_100 L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).2 n
  have real_coordinate : ∀ j i, M.complex_differentiable_iff_antilinear_zero X n i (q j) ≤ 1 := fun j => (finite_places_bound hM definable_of_prime_presentations ht hg hn (hq j) 1).1 ((unit_norm_and_coeff_le hon).1 j).le
  have mab_100 : ∀ x ∈ D, ∀ h, (∀ i, M.complex_differentiable_iff_antilinear_zero X n i h ≤ 1) → (∀ y ∉ D, y.finrank_le_sum_local_contributions (-(n * X.K y)) h) → ∀ j,
      SquareCornerBounds b.1 (eval_two_relation_of_algebraic_coefficients X n (exists_common_valuation_denominator M x) x j (exists_simple_lie_retract X n a h))
        (residue_family_value S n (monodromy_field_element M) (M.sp x) j (coordinate_power_transform S n (derivation_component M a) (M.cusp_norm_bounds X n h))) := fun x hx h wed_100 hr j => by
    rw [← show M.cusp_norm_bounds X n (exists_simple_lie_retract X n a h) = _ from funext fun i => (aev_100 i h (wed_100 i)).2]
    refine (rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)).2.2.2.2.2 n _ (aev_100 _ h (wed_100 _)).1 (fun y hy e => ?_) j
    have h_mem_1263 : y ∉ D := fun h_mem_1263 => hy (hI.marks.1 h_mem_1263 hx e)
    exact (((lo Ω F X d a hI.lift).2 y _ (y.rec_101 cl.algebraic_extension_condition_3)).2.1 (hI.evaluation_at_injective_places.2 y h_mem_1263) h).2 n (hr y h_mem_1263)
  have quadratic_forms_eq_sum_embeddings := fun x hx j => mab_100 x hx (q j) (real_coordinate j) fun y _ => by simpa using (mem_place_ring_iff cl).1 (hq j) y
  have tail := fun j i => cusp_bounds_sum hM (n := n) (i := i) D fun x hx => cusp_bounds_sum hM (Finset.range N) fun l _ =>
    cusp_norm_smul hM (quadratic_forms_eq_sum_embeddings x hx j (polynomial_family_relation_of_det_bound l)) ((he x hx).2 l i)
  have m768693 : ∀ j j', ∃ l : L, SquareCornerBounds b.1 (m j j') l := fun j j' => by
    refine ((partial_derivative_relations L Ω F t ht hg X b S M hM).1 _).1 (((unit_norm_and_coeff_le hon).2 (m j) j').trans ?_)
    rw [finite_places_bound hM definable_of_prime_presentations ht hg hn (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hq l)),
      ← sub_eq_iff_eq_add.2 (hm j)]
    exact fun i => (cusp_bounds_sub hM (aev_100 i _ (real_coordinate j i)).1 (tail j i).1).1
  choose m' hm' using m768693
  refine ⟨_, ?_, Matrix.of m', fun j => funext fun i => ?_, rfl⟩
  · rw [hτ]
    refine (square_corner_bounds_sum_2 _ fun j _ => hm' j j).add (square_corner_bounds_sum_2 _ fun x hx => square_corner_bounds_sum_2 _ fun j _ =>
      (mab_100 x hx _ ((he x hx).2 j) (fun y hy => ?_) _).fg_adjoin_and_is_transcendence_basis
        (((cusp_norm_bounds L Ω F t ht hg X b S M hM d a D N hI hf).2.1 x hx).mul (square_corner_bounds_int_cast _)))
    have eva_108 : y ≠ x := fun h => hy (h ▸ hx)
    simpa [Finsupp.single_eq_of_ne eva_108] using (mem_place_ring_iff cl).1 ((he x hx).1 j).1 y
  · have hd := cusp_bounds_sum hM (n := n) (i := i) Finset.univ fun l _ => cusp_norm_smul hM (hm' j l) (real_coordinate l i)
    have := (cusp_norm_add hM hd.1 (tail j i).1).2
    rw [hd.2, (tail j i).2, ← hm j, (aev_100 i _ (real_coordinate j i)).2] at this
    simpa [Finset.sum_apply] using this

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

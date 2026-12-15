import P.AtlasReductionPrinciple_M28501
import P.ExistsMapOfAevalEqZeroIff_M77266
import P.ExistsUniformValuationBoundOfIsAlgebra_M78564
set_option autoImplicit false

open w_arith ProjectiveVarieties_1.B MvPolynomial
namespace ProjectiveVarieties_1.D
open RingOfIntegers_3
theorem number_field_extension_of_dyadic_conditions : ReductionAndAtlasHypotheses → dyadic_derivation_condition.exists_locally_scaled_specialization → dyadic_derivation_condition.finite_height_bounded_rational_functions → finite_of_specialization_height_bounds := by
  intro _ chart_linear_comp_eq_transition weighted_product_pos_and_bound K _ _ fg
  obtain ⟨q, t, θ, P, W, Q, h, j, tb, top, ad_commutes_with_local_operators, h_loc_9411, block_witt_lift, mQ, theta_relation_value, h0, is_homogeneous_det_1, ja, ex⟩ := exists_basis_with_residue_control K fg
  choose co hc using ex
  refine ⟨P.natDegree.factorial, q, t, tb, fun κ _ C => ?_⟩
  obtain ⟨e, he⟩ := exists_uniform_lattice_bound_1 SmoothHypersurfaces_1.smooth_hypersurface_dedekind_prime P.natDegree mQ C
  refine ((weighted_product_pos_and_bound q (κ × Fin P.natDegree) h e h0).image fun c i => ∑ k, j (c (i, k)) * θ ^ k.1).subset fun σ hσ => ⟨fun z => co (σ z.1) z.2, fun a b t₀ norm_bound_operator_action n z => ?_, funext fun i => (hc (σ i)).symm⟩
  rw [map_mul, mul_ne_zero_iff] at n
  have s := coefficient_property_of_finite_expansion is_homogeneous_det_1 _ n.1
  refine he t₀ _ s (ad_commutes_with_local_operators.natDegree_map _) ((Polynomial.map_dvd _ theta_relation_value).trans (dvd_of_eq ?_)) (fun k => eval _ (a (z.1, k)) / eval _ b) (fun M _ _ η l r => ?_) z.2
  · rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (Q.map ·) (ringHom_ext (fun _ => by simp) fun _ => by simp)
  obtain ⟨π, pl, m, rfl, ht⟩ := chart_linear_comp_eq_transition K M q t θ P _ η tb.1 top ad_commutes_with_local_operators h_loc_9411 block_witt_lift r (s.aeval_derivative_ne_zero r)
  have ev : ∀ u : π.A, π.val u = π.φ u := fun u => dif_pos u.2
  have w := fun i => val (a := fun k => a (i, k)) (c := fun k => j (co (σ i) k)) ev pl ht m n.2 (fun k => by rw [← ja, ← ja, ← map_mul]; exact congrArg j (norm_bound_operator_action (i, k))) (hc (σ i))
  have := hσ M { π.A with algebraMap_mem' := exists_intermediate_field_with_indep_generators ev pl } π.val l ⟨π.φ, ev⟩ (fun _ g _ => pl g) (fun i => (ht i).1) (fun i => (w i).1) z.1
  simpa only [fun i => (w i).2, fun i => (ht i).2, Rat.cast_intCast] using this
end ProjectiveVarieties_1.D

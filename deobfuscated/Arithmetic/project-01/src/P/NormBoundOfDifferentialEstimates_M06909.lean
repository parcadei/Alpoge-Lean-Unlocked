import P.DifferentialHeightData_M94968
import P.EvalSumElimEqAlgebraMapMul_M90824
set_option autoImplicit false
namespace ProjectiveVarieties_1.centralizes_rational_vector
open Filter Topology
theorem norm_bound_of_differential_estimates : cont_diff_on_of_complex_differentiable_on → height_data_analytic_differential_condition → analytic_differential_condition_65 → analytic_differential_condition_8 → translated_frame_commutation := by
  intro cont_diff_at_transition frame_comp_inl fd weierstrass_polynomial B _ _ _ A _ _ _ n O N θ θ' m s hs v w
  have L := fun t (ht : t ∈ O) => (frame_comp_inl A n (N t)).2.2.1 (m.transfer_invariant_valuation_predicate t ht)
  have W := fun t (ht : t ∈ O) u => (L t ht).2.2.2.2.2.2.1 _ (m.wt t ht u).1
  choose G _ g1 g2 using fun k => weierstrass_polynomial B A O (fun t => adjoint_sub_eq_smul_imaginary_unit n k (N t)) θ θ' m.isOpen (fun t ht => local_analytic_sublevel_bound_1.admissible_weight_valuation_bound_1 (L t ht).1 le_rfl) (fd B A n O N θ θ' m k) s hs
  have d : ∀ k u, fderiv ℂ (G (k + 1)) s u = θ s u * thi_100 n k (N s) := fun k u => (g1 (k + 1) u).trans (local_analytic_sublevel_bound_1.eval_sum_elim_eq_algebra_map_mul (L s hs).1 (W s hs u).1 (W s hs u).2.1 k)
  have c : ∀ k, ContDiffAt ℂ 2 (G k) s := fun k => by
    obtain ⟨U, h, o, b⟩ := eventually_nhds_iff.1 (g2 k)
    exact ((cont_diff_at_transition B A (G k) U o fun t ht => (h t ht).1.differentiableWithinAt).contDiffAt (o.mem_nhds b)).of_le (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))
  have q : ∀ k u u', θ s u * thi_100 n (k + 1) (N s) * (θ s u' * thi_100 n k (N s)) = θ s u * θ s u' * thi_100 n k (N s) := fun k u u' => by
    rw [mul_assoc, ← mul_assoc (thi_100 n (k + 1) (N s)), (W s hs u').2.1 k, mul_assoc, (L s hs).1, if_pos rfl, mul_assoc]
  have e : ∀ k, θ s v * θ s w * thi_100 n k (N s) = θ s w * θ s v * thi_100 n k (N s) := fun k => by
    rw [← q, ← q, ← d, ← d, ← d, ← d]
    refine local_analytic_sublevel_bound_1.sym (c _) (g2 _).self_of_nhds.1 ?_ v w
    filter_upwards [m.isOpen.mem_nhds hs, g2 (k + 1), g2 (k + 1 + 1)] with t ht a b u
    have x : adjoint_sub_eq_smul_imaginary_unit n (k + 1 + 1) (N t) * fderiv ℂ (G (k + 1)) t u = fderiv ℂ (G (k + 1)) t u :=
      local_analytic_sublevel_bound_1.valuation_bound_of_not_integral (L t ht).1 (W t ht u).1 (W t ht u).2.1 (k + 1) a.2.2.1 (a.2.2.2.2.2 u)
    exact (congrArg (G (k + 1 + 1) t * ·) x).symm.trans (((mul_assoc _ _ _).symm.trans (congrArg (· * _) b.2.1)).trans x)
  have o : ∑ j ∈ Finset.range (n + 1), thi_100 n j (N s) = 1 := (L s hs).2.2.1
  show θ s v * θ s w = θ s w * θ s v
  rw [← mul_one (θ s v * θ s w), ← mul_one (θ s w * θ s v), ← o, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => e k
end ProjectiveVarieties_1.centralizes_rational_vector

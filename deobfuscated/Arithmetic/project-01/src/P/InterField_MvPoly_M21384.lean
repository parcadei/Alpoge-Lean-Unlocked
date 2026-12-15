import P.FieldRangeLeOfRatiosGenerate_M86899
import P.EvalSumElimEqAlgebraMapMul_M77763

set_option autoImplicit false
namespace UniformPoints_1.IntermediateFieldPolynomials_1
open MvPolynomial IntermediateField
theorem top : UniformPoints_1.polynomial_filtration_condition_2 := fun ⟨D, continuous_dbar_norm_sq_sum, exists_limit_polynomial_system⟩ ⟨c, cc, core⟩ => by
  refine ⟨fun σ => c (4 * σ + D σ), cc.comp (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (.const 4) .id) continuous_dbar_norm_sq_sum), fun k _ _ _ σ N l t ht F hF X cut dom => ?_⟩
  obtain ⟨α, a⟩ := frobenius_semilinear_generation F hF
  obtain ⟨K, L, _, _, _, _, j, ξ, κ, r, mul_mem_both, m, lm, η, f, adjoin_bound_of_polynomial_relation, s, g⟩ := (exists_limit_polynomial_system σ).2 k N l X α cut dom
  have nz : ∀ P, aeval ξ P ≠ 0 → ∃ x ∈ X, eval x P ≠ 0 := fun P o => by_contra fun u => o ((g P).2 fun x m => not_not.1 fun w => u ⟨x, m, w⟩)
  obtain o | o := (UniformBounds_1.GeneralPosition_1.poi_100 (F : Set k) X).eq_empty_or_nonempty
  · exact ⟨1, totalDegree_one.trans_le (Nat.zero_le _), nz 1 (by simp), fun x m => (o.le m).elim⟩
  obtain ⟨x, homogeneous_relation_matrix, hx⟩ := exists_polynomial_testing_sequence o (b := N + 2) (by simp) (by omega)
  obtain ⟨e, he⟩ := exists_biquadratic_expansion κ x fun i j => Submodule.span_mono s (a _ ((homogeneous_relation_matrix i).2 j))
  have f670928 : ∀ i, field_range_le_of_ratios_generate N κ (algebraMap (adjoin ℚ t) k ∘ e) i = x i := fun i => funext (he i)
  obtain ⟨n, ln, P, p, d, z⟩ := core (4 * σ + D σ) k K L j m _ N σ r κ ξ η f trivial (by omega) adjoin_bound_of_polynomial_relation (adjoin ℚ t) (algebraMap _ k) e
    (fun S => (homogeneous_system_of_integral_extension (algebraMap (adjoin ℚ t) k) ht Subtype.prop S).map fun f => f.toRingHom.toRatAlgHom) fun i P p => by
      rw [f670928]
      exact (g P).1 p _ (homogeneous_relation_matrix i).1
  exact ⟨P, d.trans ln, nz P p, (hx n P d).1 (Set.forall_mem_image.2 fun i w => f670928 i ▸ z i w)⟩
end UniformPoints_1.IntermediateFieldPolynomials_1

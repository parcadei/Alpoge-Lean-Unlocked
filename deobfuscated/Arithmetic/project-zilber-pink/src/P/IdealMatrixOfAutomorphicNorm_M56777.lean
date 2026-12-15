import P.IntegralPolynomialOfPrimeIdeal_M46131
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.IdealRepresentationCondition_M79009
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.residue_comparison_index_condition
open RankedValueSpace
theorem ideal_matrix_of_automorphic_norm (el : polynomial_integrality_principle) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (w : automorphic_norm_condition_1) : compatible_constant_coeff_lifts := fun _ => ⟨1, one_pos, fun p e _ _ r m U V π h d n z hz => by
  obtain ⟨⟨-, _, m'⟩, pa, -, l, -, ac, -⟩ := w.2 p e
  have k : RingHom.ker (IsLocalRing.residue e.W) = differential_lie_comparison_reindex p e.W := IsLocalRing.ker_residue.trans
    (m'.trans (congrArg (fun a => Ideal.span {a}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm))))
  have hp := e.v.hp.1
  have c : π.comp (MvPolynomial.eval₂Hom U.j U.t) = MvPolynomial.eval₂Hom V.j V.t := by
    rw [MvPolynomial.comp_eval₂Hom, h.1, funext h.2]
  have polynomial_eval_at_point : ring_hom_condition_1 p (π.comp (MvPolynomial.eval₂Hom U.j U.t)) := c ▸ V.exists_unique_adic_variable_lift
  obtain ⟨f, F, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := adic_lifting_of_surjective_reduction IsLocalRing.residue_surjective k pa.2 (zero_free_polydisc_iff_ring_bifiltration p 1 e.W _ hp pa l).2.2.1.2 U.exists_unique_adic_variable_lift polynomial_eval_at_point (affine_lie_morphism_of_torsion_fixed el hp U.pad U.exists_unique_adic_variable_lift)
    (affine_lie_morphism_of_torsion_fixed el hp V.pad) d (fun t => bot_ne_top (Ideal.jacobson_eq_top_iff.1 (top_le_iff.1
      (t.ge.trans (@IsAdicComplete.le_jacobson_bot _ _ _ V.pad.2))))) (z := z)
    (fun c => (congrArg z (MvPolynomial.eval₂Hom_C ..)).trans (RingHom.congr_fun hz c)) r.matrix_bound_of_embedding_weights.1.2 r.matrix_bound_of_embedding_weights.2.2.1 r.ι r.matrix_bound_of_embedding_weights.2.2.2
  exact ⟨f, F, RingHom.ext fun c => (congrArg f (MvPolynomial.eval₂Hom_C ..)).symm.trans (f1 c), f2, map_ring_bifiltration_exp_mul_exp⟩⟩
end finite_scale_index.period_coordinate_list.residue_comparison_index_condition

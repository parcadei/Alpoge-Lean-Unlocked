import P.AuxiliaryPolynomialBounds_M96979
import P.CoordinateEqZeroOfSingleMemSpan_M10160
import P.AevalPreservesCongruence_M95820
import P.PairingRadicalEqZero_M95035

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.RestrictedPairing
open Matrix finite_scale_index.L

theorem eq_zero_of_trace_orthogonal {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ} (h : D.lie_subspace_compatible U y) :
    ∀ w ∈ U, (∀ x ∈ U, w ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0) → w = 0 := fun _ a k => funext fun j => Rat.cast_eq_zero.1
  (congrFun (pairing_radical_eq_zero h _ (rational_cast_mem_real_span a) (real_pairing_zero_of_rat_pairing_zero k)) j)

theorem operator_relations_of_anticommutation : graded_family_valuation_of_even_theta_relations := by
  intro _ exists_alg_equiv_of_fixed_values first_factor_relation_of_product S D σ y u U N v m a p
  obtain ⟨u', w, -⟩ := (fib_100.local_matrix_mul_vec_mem D (fib_100.graded_matrix_ring (S.C D)) σ y y u m).1
  have M := small_range_sequence_of_det a.1.1
  have l : D.subobject_of_weighted_submodule y ≤ U := sInf_le ⟨a.1.2.1, a.1.2.2⟩
  have e : U = D.subobject_of_weighted_submodule y ⊔ U ⊓ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) := le_antisymm (fun z h => by
    obtain ⟨b, evr_100, blm_100⟩ := exists_orthogonal_projection_1 _ (eq_zero_of_trace_orthogonal (lie_compatible_of_small_range M)) z
    have c := sub_mem h (l evr_100)
    exact Submodule.mem_sup.2 ⟨b, evr_100, z - b, ⟨c, mem_matrix_centralizer_iff.2 fun x k => eq_zero_of_trace_orthogonal (lie_compatible_of_small_range M) _ (a.2 x (l k) _ c) fun t r => by
      rw [ad_skew_adjoint, blm_100 _ (M.2.1 x k t r), neg_zero]⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  obtain ⟨v', p', r⟩ := ((fib_100.k D u u' w U U ((congrArg₂ (FinitePrefixPermutation u) e e).mpr ((fib_100.k D u u' w _ _
    (exists_alg_equiv_of_fixed_values S D σ y y u m).2.1).2.1 (U ⊓ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y)) (U ⊓ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y)) fun N q a h => ⟨a, h, fun i => first_factor_relation_of_product D _ σ y u m a
      (mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span h.2) y M.2.2) N i q⟩).2)).2.2.2.2 le_rfl).2 N v N p ⟨p.1, fun a => ⟨_, p.2 a⟩⟩
  rwa [show v' = v from ext_iff_mulVec.2 fun z => fib_100.integer_matrix_map_injective (sub_eq_zero.1 (eq_zero_of_trace_orthogonal (lie_compatible_of_small_range a.1) _
    (sub_mem (p'.2 z).1 (p.2 z).1) fun x k => by
      rw [← sub_sub_sub_cancel_left _ _ ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z), sub_dotProduct, (p.2 z).2 x k, (p'.2 z).2 x k, sub_zero]))] at r

end finite_scale_index.H.RestrictedPairing

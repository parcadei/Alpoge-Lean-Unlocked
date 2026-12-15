import P.NumberFieldCoordinateConditions_M41079
import P.CoordinateEqZeroOfSingleMemSpan_M10160
import P.AevalPreservesCongruence_M95820
import P.PairingRadicalEqZero_M95035

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.MatrixReduction
open Matrix finite_scale_index.L

theorem completion_limit_of_lie_relations (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (local_condition_of_not_dvd : fib_100.polynomial_analyticity_condition_1) (first_factor_relation_of_product : polynomial_family_property_1) (S : DerivationEmbeddingInvariance) : even_theta_valuation_condition S := by
  intro D σ y u U m a
  obtain ⟨u', w, -⟩ := (fib_100.local_matrix_mul_vec_mem D (fib_100.graded_matrix_ring (S.C D)) σ y y u m).1
  have o := lie_compatible_of_small_range a
  obtain ⟨V, l, t, e⟩ := (lie_normalizer_reduction_1 D U y).1 o
  have q : derivation_residue_set V ⊓ D.pp y = derivation_residue_set U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (derivation_residue_set_le_iff.2 l)) (by
    rw [finrank_residue_inf_plane o, finrank_residue_inf_plane t.1]; exact Nat.mul_le_mul_left 2 ((polynomial_continuity_2 D U y o).2.1 V t.1 e.ge).1)
  obtain ⟨H, h⟩ : ∃ H : RootCorootAxioms D.n, ∀ z, z ∈ H ↔ ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field z = 0 :=
    ⟨LinearMap.ker ((ad D.L ℝ y).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  have s : U = V ⊔ U ⊓ H := le_antisymm (fun z k => by
    obtain ⟨b, evr_100, blm_100⟩ := exists_orthogonal_projection_1 V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
      (congrFun (pairing_radical_eq_zero t.1 _ (rational_cast_mem_real_span a) (real_pairing_zero_of_rat_pairing_zero k)) j)) z
    have c := sub_mem k (l evr_100)
    exact Submodule.mem_sup.2 ⟨b, evr_100, z - b, ⟨c, (h _).2 (pairing_radical_eq_zero t.1 _ (q.ge ⟨o.2.2 _ c, _, rfl⟩).1 fun x r => by
      rw [ad_skew_adjoint, real_pairing_zero_of_rat_pairing_zero blm_100 _ (ad_mem_of_mem_derivation_residue t.1.2.2 x r), neg_zero])⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  exact (congrArg₂ (FinitePrefixPermutation u) s s).mpr ((fib_100.k D u u' w _ _ (local_condition_of_not_dvd D _ σ y u V m t)).2.1 (U ⊓ H) (U ⊓ H)
    fun N p a k => ⟨a, k, fun i => first_factor_relation_of_product D _ σ y u m a ((h _).1 k.2) N i p⟩).2

end finite_scale_index.MatrixReduction

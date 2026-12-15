import P.AbsoluteValueConditionOfMatrix_M53137
import P.FormallyEtaleDerivationExtension_M90301
import P.ExistsInvertibleRowMinor_M26567
import P.PlaceMulVecLeHeight_M51999
import P.ValuationLeOneOfIsIntegral_M16173
import P.FinitePlaceAddLeOne_M36965
import P.InitialMatrixColumnsMulVec_M21533
import P.ExpandMaximalMinorByRows_M64583
import P.MixedMatrixMulVec_M86869
import P.RealCoordinateBasisApply_M44236
import P.ValuationMulVecLeOne_M87299
import P.LogarithmicParameterBound_M85565
import P.SubgroupIndexNonzeroOfInclusion_M60401
import P.LogarithmicFieldHeightNonneg_M31887
import P.CardMixedEmbeddingIndex_M87375
import P.ValuationLeOneOfIsIntegral_M98110
import P.ExistsIdealFactorCoprime_M15487
import P.FinitePlaceLeIffValuationLe_M38521
import P.DerivationComplementOfBracket_M14230
import P.RelIndexProd_M20815
import P.LocalMatrixMul_M53599
import P.FinitePlaceMatrixMulLeOne_M30556
import P.MulVecRowLinearCombination_M99199
import P.MatrixHypothesisHolds_M68492

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module Matrix
open scoped Classical

namespace has_integral_basis_1
open uniform_denominator
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem mem_local_matrix_lattice_iff (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) (a : Fin n → F) :
    a ∈ local_matrix_lattice w B ↔ ∀ k, w ((B *ᵥ a) k) ≤ 1 := Iff.rfl

theorem valuation_mul_vec_le_one (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F)
    (hB : ∀ i k, w (B i k) ≤ 1) (a : Fin n → F) (ha : ∀ k, w (a k) ≤ 1) (r : Fin n) :
    w ((B *ᵥ a) r) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine valuation_sum_mul_pow_le_one w _ _ fun k _ => ?_
  rw [map_mul]
  calc w (B r k) * w (a k) ≤ 1 * 1 :=
        mul_le_mul (hB r k) (ha k) (AbsoluteValue.nonneg w.1 _) zero_le_one
    _ = 1 := one_mul 1

theorem number_field_matrix_condition_holds_4 : finite_place_bound_matrix_condition := by
  intro hA h_loc_6968 F _ _ n B w G hG dif_105 hB
  have h_iff_28 : ∀ a, a ∈ G ↔ (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1 := by
    intro a; rw [← SetLike.mem_coe, hG]; rfl
  have hI : G ⊓ finite_place_subgroup n w = arithmetic_vector_subgroup F n := by
    ext a
    simp only [AddSubgroup.mem_inf, h_iff_28]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩ k
      refine integral_of_finite_places_le_one_1 fun v => ?_
      by_cases wed_100 : v = w
      · subst wed_100; exact h2 k
      · exact h1 v wed_100 k
    · intro ha
      have ha' : ∀ v : FinitePlace F, ∀ k, v (a k) ≤ 1 := fun v k => valuation_le_one_of_is_integral v (ha k)
      exact ⟨⟨valuation_mul_vec_le_one w B hB a (ha' w), fun v _ k => ha' v k⟩, ha' w⟩
  have hS : G ⊔ finite_place_subgroup n w = local_matrix_lattice w B := by
    apply le_antisymm
    · refine sup_le (fun a ha => ?_) (fun a ha => ?_)
      · exact ((h_iff_28 a).mp ha).1
      · exact valuation_mul_vec_le_one w B hB a ha
    · intro x hx
      choose a harnack_imaginary_part polynomial_differentiation using fun k => hA F w (x k)
      have hxa : x - a ∈ finite_place_subgroup n w := fun k => harnack_imaginary_part k
      have haG : a ∈ G := by
        refine (h_iff_28 a).mpr ⟨fun r => ?_, fun v wed_100 k => polynomial_differentiation k v wed_100⟩
        have e : B *ᵥ a = B *ᵥ x - B *ᵥ (x - a) := by
          rw [Matrix.mulVec_sub]; abel
        rw [e, Pi.sub_apply, sub_eq_add_neg]
        exact (FinitePlace.add_le w _ _).trans (max_le ((mem_local_matrix_lattice_iff w B x).mp hx r)
          (by rw [map_neg_eq_map]; exact valuation_mul_vec_le_one w B hB _ hxa r))
      have : x = a + (x - a) := by abel
      rw [this]
      exact AddSubgroup.add_mem_sup haG hxa
  have hcard := h_loc_6968 F n w B dif_105 hB
  rw [← hcard, finite_place_matrix_bound]
  apply le_of_eq
  change ((finite_place_subgroup n w).relIndex (local_matrix_lattice w B) : ℝ) = ((arithmetic_vector_subgroup F n).relIndex G : ℝ)
  rw [← hS, AddSubgroup.relIndex_sup_right, ← hI, AddSubgroup.inf_relIndex_left]

end has_integral_basis_1

theorem has_integral_basis_holds : has_integral_basis_1 :=
  uniform_place_bound_holds local_absolute_bound_holds
    (linear_independence_reduction_holds archimedean_matrix_estimate exists_invertible_row_minor expand_maximal_minor_by_rows (lattice_embedding_estimate_holds place_bound_of_coordinates)
      (integral_matrix_reduction_holds uniform_denominator_exists place_is_archimedean lattice_index_is_finite
        (absolute_value_condition_of_matrix exists_integral_away_approximation matrix_is_invertible matrix_has_full_rank finite_place_index_block_diag
          exists_local_border_matrix_reduction number_field_matrix_condition_holds_1 has_integral_basis_1.number_field_matrix_condition_holds_4 exists_invertible_row_minor
          expand_maximal_minor_by_rows local_matrix_estimate_holds matrix_hypothesis_holds)
        lattice_index_le_product covolume_le_index_bound) log_discr_estimate_of_field_height)

end w_arith.FixedDegree_1

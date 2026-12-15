import P.WeightedIrreducibilityBounds_M10298
import P.PolynomialExpressionBoundMapOfMonomial_M00694
set_option autoImplicit false

open Matrix
open Fintype (card)
namespace CanonicalHeights_1.P.PolynomialDeterminant_2
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem fg_adjoin_and_is_transcendence_basis (hk : siegel_uniformization_of_galois_compatibility) {x : ι → Q} {y : κ → Q} (h : ∀ j, ∃ i, y j = x i ∨ y j = -x i) : ht y ≤ ht x :=
  (hk ι κ x y).2.2.2.2.2.1 fun j => .inr ((h j).imp fun _ e => e.elim (fun e => ⟨1, IsOfFinOrder.one, by rw [e, one_mul]⟩)
    fun e => ⟨-1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩, by rw [e, neg_one_mul]⟩)

theorem exists_complementary_rank_minor (hk : siegel_uniformization_of_galois_compatibility) (G : Matrix κ ι Q) {B : ℝ} (h : ∀ i, ht (tendsto_of_flat_valuation_transfer (G i)) ≤ B) : ht (tendsto_of_flat_valuation_transfer fun p : κ × ι => G p.1 p.2) ≤ card κ * B := by
  classical
  have : ∀ s : Finset κ, ht (tendsto_of_flat_valuation_transfer fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1) ≤ s.card * B := fun s => by
    induction s using Finset.induction_on with
    | empty => exact (fg_adjoin_and_is_transcendence_basis hk (x := compare_compatible_matrix_images 0 (1 : Unit → Q)) fun j => ⟨Fin.elim0, .inl (by cases j <;> simp [tendsto_of_flat_valuation_transfer, compare_compatible_matrix_images])⟩).trans_eq ((hk Unit Unit 1 1).2.2.2.2.1 0 |>.trans (by simp))
    | insert a s n ih =>
      refine (fg_adjoin_and_is_transcendence_basis hk (x := tendsto_of_flat_valuation_transfer (Sum.elim (G a) fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1)) ?_).trans ((hk _ _ _ _).2.2.2.2.2.2.1.trans ?_)
      · rintro (_ | ⟨i, j⟩)
        · exact ⟨none, .inl rfl⟩
        by_cases e : i = a
        · exact ⟨some (.inl j), .inl (by simp [tendsto_of_flat_valuation_transfer, e])⟩
        · exact ⟨some (.inr (i, j)), .inl (by simp [tendsto_of_flat_valuation_transfer, e])⟩
      · rw [Finset.card_insert_of_notMem n]
        push_cast
        linarith [h a]
  simpa using this Finset.univ

end CanonicalHeights_1.P.PolynomialDeterminant_2

theorem CanonicalHeights_1.P.scaled_matrix_intertwining (integer_matrix_certificate_spec : CanonicalHeights_1.uniform_height_difference_bound) (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (lin : CanonicalHeights_1.intermediate_field_elimination_condition_1) (exists_homogeneous_decomposition_2 : CanonicalHeights_1.number_field_absolute_bound_4) : CanonicalHeights_1.homogeneous_matrix_data_for_doubling :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ m => CanonicalHeights_1.P.PolynomialDeterminant_2.exists_quartic_duplication_matrix integer_matrix_certificate_spec hk lin exists_homogeneous_decomposition_2 (fun _ _ _ _ G _ => CanonicalHeights_1.P.PolynomialDeterminant_2.exists_complementary_rank_minor hk G) m

import P.BlockMatrixCommutatorEq_M17472
import P.AdditionFormulaDerivatives_M20977

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.FieldMatrixSubspaces
open finite_scale_index finite_scale_index.L Matrix AckermannBounds_1 IntermediateField Module
open finite_scale_index.Top.U hiding WeightedIrreducibilityBounds
open finite_scale_index.W (aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
variable {F G : Sc} {R n m : ℕ} {D H : IsHypersurfacePresentation}

theorem aeval_preserves_congruence {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Matrix (Fin n) (Fin m) A) (x) : f ∘ (M *ᵥ x) = M.map f *ᵥ (f ∘ x) :=
  funext (f.map_mulVec M x)
theorem paired_splitting_comparison (li : intermediate_field_elimination_condition_1 F) (b : ContainsSpecialLinear_1 R) (l : m ≤ R) {M : Matrix (Fin n) (Fin m) ℚ} (i : Function.Injective M.mulVec) (s : WeightedIrreducibilityBounds R M) {x}
    (t : valuation_tuple_equivalent R (M *ᵥ x)) : valuation_tuple_equivalent (F R) x := by
  obtain ⟨y, e, q⟩ := (li R _ _ _ _ ⊥ b ((Fintype.card_fin m).trans_le l) (s.map (Rat.castHom ℂ))
    fun j => dependent_map (Rat.castHom ℂ) (t j)).2 x (aeval_preserves_congruence (Rat.castHom ℂ) M x).symm
  exact i ((Rat.castHom ℂ).injective.comp_left ((aeval_preserves_congruence (Rat.castHom ℂ) M y).trans e)) ▸ q
theorem weighted_filtration_matrix_bound (g : GradedFractionGenerators F) {L : IntegralLieBracket n} (s : EvenHeightInequalities R L) : WeightedIrreducibilityBounds (F (F R)) (scaled_mul_mem_filtration L ℚ) := fun i j => by
  have c := (Finset.card_fin n).trans_le s.2.1
  have := dependent_finset_sum g (definable_vector_combination g s.1) (c.trans (diagonal_exponent_le_add_one g R)) fun x _ => dependent_sum_mul_1 (K := ℚ) g s.1 c (fun y => exists_int_eq_coordinate (s.2.2 i x y) (blm_100 s.1))
    fun y => exists_int_eq_coordinate (s.2.2 j y x) (blm_100 s.1)
  simpa [scaled_mul_mem_filtration, trace, mul_apply] using this
theorem exi_111 {ι : Matrix (Fin n) (Fin m) ℚ} (i : LinearMap.ker ι.mulVecLin = ⊥) : ι.rank = m := by
  have := ι.mulVecLin.finrank_range_add_finrank_ker
  rwa [i, finrank_bot, finrank_fin_fun] at this

end PolynomialMethods.prime_finset_condition_6.FieldMatrixSubspaces

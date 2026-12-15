module
public import P.BasisCoordinatesMod_M45971
public import P.MeasureLiftAddErrorLe_M30674

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field.Quantitative_1.subspace_bound_condition.GaloisAction_12
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace ArithmeticPolynomialData

theorem measure_finset_union_le_sum {ι : Type} (s : Finset ι) (A : ι → characteristic_locus → Prop) :
    thi_100 (fun ω => ∃ j ∈ s, A j ω) ≤ ∑ j ∈ s, thi_100 (A j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty]
    exact (ResidueSums.measure_eq_zero_of_forall_not_1 fun ω ⟨j, hj, _⟩ => by simp at hj).le
  · intro a s ha ih
    rw [Finset.sum_insert ha]
    refine (ResidueSums.measure_le_add_of_cover (A := fun ω => ∃ j ∈ insert a s, A j ω) (B := A a)
      (C := fun ω => ∃ j ∈ s, A j ω) ?_).trans (add_le_add le_rfl ih)
    intro ω h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

theorem siegel_uniformization_eval_1 {q : ℕ} [NeZero q] {X : characteristic_locus → mem_of_coordinate_extension D q} (hX : siegel_uniformization_1 X) (j : D) :
    siegel_uniformization_1 (fun ω => X ω j) :=
  ((joint_iff_marginals_and_independence (E := fun (j : D) (ω : characteristic_locus) => X ω j)).1 hX).1 j

theorem coordinate_bound_translate (b : Module.Basis D ℤ O) {q : ℕ} (x : mem_of_coordinate_extension D q) (t : O)
    (h : ∀ j, (((x j + ((b.repr t j : ℤ) : ZMod q)).val : ℕ) : ℤ) = (x j).val + b.repr t j) :
    exists_uniform_adjoint_residual_bound b (translate_coordinates b x t) = exists_uniform_adjoint_residual_bound b x + t := by
  have ht : t = ∑ j, b.repr t j • b j := (b.sum_repr t).symm
  conv_rhs => rw [ht]
  simp only [exists_uniform_adjoint_residual_bound, translate_coordinates, basis_coordinates_mod, Pi.add_apply, h, add_smul, Finset.sum_add_distrib]

end ArithmeticPolynomialData

open ArithmeticPolynomialData in
theorem modular_shift_error_bound (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] {X : characteristic_locus → mem_of_coordinate_extension D q} (hX : siegel_uniformization_1 X)
    {t : characteristic_locus → O} (hi : Indep X t) {B : ℝ} (hB : ∀ ω j, |((b.repr (t ω) j : ℤ) : ℝ)| ≤ B) :
    thi_100 (fun ω => exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (t ω)) ≠ exists_uniform_adjoint_residual_bound b (X ω) + t ω) ≤ Fintype.card D * B / q := by
  have h_loc_1740 : ∀ j, thi_100 (fun ω => (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠
      (X ω j).val + b.repr (t ω) j) ≤ B / q := fun j =>
    ResidueSums.measure_lift_add_error_le (X := fun ω => X ω j) (V := fun ω => b.repr (t ω) j) (siegel_uniformization_eval_1 hX j)
      (hi.mono (fun ω ω' h => congrFun h j) (fun ω ω' h => by rw [h]))
      (fun ω => hB ω j)
  calc thi_100 _ ≤ thi_100 (fun ω => ∃ j ∈ (Finset.univ : Finset D),
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) := by
        refine ResidueSums.event_functional_mono fun ω hω => ?_
        by_contra hc
        push_neg at hc
        exact hω (coordinate_bound_translate b (X ω) (t ω) fun j => hc j (Finset.mem_univ j))
    _ ≤ ∑ j ∈ (Finset.univ : Finset D), thi_100 (fun ω =>
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) :=
      measure_finset_union_le_sum _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset D), (B / q) := Finset.sum_le_sum fun j _ => h_loc_1740 j
    _ = Fintype.card D * B / q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end com_125.Field.Quantitative_1.subspace_bound_condition.GaloisAction_12

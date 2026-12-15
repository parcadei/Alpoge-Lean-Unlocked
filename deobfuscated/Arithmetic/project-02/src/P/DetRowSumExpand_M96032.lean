module
public import Mathlib

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
open Matrix

theorem det_row_sum_expand {n L R : Type} [Fintype n] [DecidableEq n] [Fintype L] [CommRing R]
    (C : n → L → R) (W : L → n → R) :
    (Matrix.of fun i s => ∑ l, C i l * W l s).det =
      ∑ J : n → L, (∏ i, C i (J i)) * (Matrix.of fun i s => W (J i) s).det := by
  have key : (Matrix.of fun i s => ∑ l, C i l * W l s) = fun i => ∑ l, C i l • W l := by
    ext i s
    simp [Finset.sum_apply]
  rw [key]
  change (Matrix.detRowAlternating (n := n) (R := R)).toMultilinearMap
    (fun i => ∑ l, C i l • W l) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

end Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2

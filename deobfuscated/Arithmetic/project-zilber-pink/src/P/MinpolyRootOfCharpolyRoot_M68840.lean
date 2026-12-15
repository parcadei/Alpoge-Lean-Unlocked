import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

namespace w_arith.RelativeForm_1.number_field_polynomial_condition_16
open Polynomial

theorem minpoly_root_of_charpoly_root {k F L : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F]
    [Field L] [Algebra k L] (x : F) (r : L)
    (hr : ((Algebra.lmul k F x).charpoly.map (algebraMap k L)).IsRoot r) :
    ((minpoly k x).map (algebraMap k L)).IsRoot r := by
  classical
  have : Nonempty (Fin (Module.finrank k F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  set b := Module.finBasis k F
  set A := Algebra.leftMulMatrix b x with h_arg_14139
  have hA : aeval A (minpoly k x) = 0 := by
    rw [h_arg_14139, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  set scale_dominates_family := A.map (algebraMap k L) with h_arg_1463
  have h_loc_18930 : aeval scale_dominates_family ((minpoly k x).map (algebraMap k L)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have is_unit_of_matrix_base_change : scale_dominates_family = (Algebra.ofId k L).mapMatrix A := rfl
    rw [is_unit_of_matrix_base_change, Polynomial.aeval_algHom_apply, hA, map_zero]
  have hch : (Algebra.lmul k F x).charpoly = A.charpoly := by
    rw [h_arg_14139, Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]
  rw [hch, ← Matrix.charpoly_map] at hr
  have hspec : r ∈ spectrum L scale_dominates_family := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr
  have hmem := spectrum.subset_polynomial_aeval scale_dominates_family ((minpoly k x).map (algebraMap k L)) ⟨r, hspec, rfl⟩
  rw [h_loc_18930, spectrum.zero_eq] at hmem
  exact Set.mem_singleton_iff.mp hmem

end w_arith.RelativeForm_1.number_field_polynomial_condition_16

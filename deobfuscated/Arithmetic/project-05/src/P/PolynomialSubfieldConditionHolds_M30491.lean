module

public import P.ArithmeticPolynomialCondition_M69504
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open KaehlerDifferential TensorProduct

theorem polynomial_subfield_condition_holds_1 : polynomial_subfield_condition_3 := by
  intro k E L _ _ _ _ _ _ _ _ g y hli commuting_matrix_polynomial_relation
  have : Algebra.FormallyEtale E L := Algebra.FormallyEtale.of_isSeparable E L
  let b : Module.Basis (Fin g) E Ω[E⁄k] := Module.Basis.mk hli (by rw [commuting_matrix_polynomial_relation])
  let b' : Module.Basis (Fin g) L Ω[L⁄k] :=
    (b.baseChange L).map (tensorKaehlerEquivOfFormallyEtale k E L)
  have hb' : ⇑b' = fun j => D k L (algebraMap E L (y j)) := by
    funext j
    simp only [b', b, Module.Basis.map_apply, Module.Basis.baseChange_apply,
      Module.Basis.mk_apply]
    rw [← tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k E L (y j),
      LinearEquiv.apply_symm_apply]
  refine ⟨hb' ▸ b'.linearIndependent, ?_⟩
  rw [← hb']
  exact b'.span_eq

end w_arith.AbelianHeights_1

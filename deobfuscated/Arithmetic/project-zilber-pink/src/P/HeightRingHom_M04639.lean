import P.ExistsSIntegerToValuationSubring_M63483
import P.MulHeightAlgebraMapEqPowFinrank_M50812

namespace w_arith.RelativeForm_1.number_field_polynomial_condition_16
open NumberField Module IntermediateField
open AbcStatement_1 (ht)

theorem height_eq_affine_height_pair {K : Type} [Field K] [NumberField K] (x : K) : ht x = w_arith.Roth_1.Subspace_1.affineHeight_1 ![x, 1] := by
  have h1 : (![x, 1] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  rw [ht, w_arith.Roth_1.Subspace_1.affineHeight_1, w_arith.Roth_1.Subspace_1.relative_height_eq_mul_height_1 h1, Height.logHeight₁_eq_log_mulHeight₁,
    Height.mulHeight₁_eq_mulHeight]

theorem height_ring_hom {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (φ : K →+* L) (x : K) :
    ht (φ x) = ht x := by
  have wed_100 : (fun i => φ ((![x, 1] : Fin 2 → K) i)) = ![φ x, 1] := by
    funext i
    fin_cases i <;> simp
  rw [height_eq_affine_height_pair, height_eq_affine_height_pair, ← wed_100, w_arith.Roth_1.Subspace_1.residue_action_condition_holds K L φ 2 ![x, 1]]

theorem height_minpoly_root {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    [Field L] [NumberField L] [Algebra k L] (x : F) (r : L)
    (hr : ((minpoly k x).map (algebraMap k L)).IsRoot r) : ht r = ht x := by
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have hmem : r ∈ (minpoly k x).aroots L := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hx))]
    exact hr
  set φ := (algHomAdjoinIntegralEquiv k hx).symm ⟨r, hmem⟩
  have hφ : φ (AdjoinSimple.gen k x) = r := algHomAdjoinIntegralEquiv_symm_apply_gen k hx _
  have com_102 : (k⟮x⟯).val (AdjoinSimple.gen k x) = x := rfl
  rw [← hφ]
  refine (height_ring_hom (φ : k⟮x⟯ →+* L) (AdjoinSimple.gen k x)).trans ?_
  calc ht (AdjoinSimple.gen k x) = ht ((k⟮x⟯).val (AdjoinSimple.gen k x)) :=
        (height_ring_hom ((k⟮x⟯).val : k⟮x⟯ →+* F) _).symm
    _ = ht x := by rw [com_102]

end w_arith.RelativeForm_1.number_field_polynomial_condition_16

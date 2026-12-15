module
public import P.ExistsHeckeRepresentativePermutation_M49927
public import P.HeckeActionEq_M51198

@[expose] public section
namespace Corollaries_1

open UpperHalfPlane MvPolynomial
open scoped MatrixGroups

private theorem map_int_cast_mul_2 (p : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    (M * N).map ((↑) : ℤ → ZMod p) = M.map ((↑) : ℤ → ZMod p) * N.map ((↑) : ℤ → ZMod p) :=
  Matrix.map_mul (f := Int.castRingHom (ZMod p))

private def modular_vector_equiv (p : ℕ) (g : SL(2, ℤ)) : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) where
  toFun v := (g.1.map ((↑) : ℤ → ZMod p)).mulVec v
  invFun v := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec v
  left_inv v := by
    simp only [Matrix.mulVec_mulVec, ← map_int_cast_mul_2, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp
  right_inv v := by
    simp only [Matrix.mulVec_mulVec, ← map_int_cast_mul_2, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp

private theorem residue_action_eq_mul_vec (p : ℕ) (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    modular_vector_equiv p g v = (g.1.map ((↑) : ℤ → ZMod p)).mulVec v := rfl

private theorem matrix_action_filtered_sum {M : Type*} [AddCommMonoid M] (p : ℕ) [NeZero p]
    (g : SL(2, ℤ)) (f : (Fin 2 → ZMod p) → M) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0), f (modular_vector_equiv p g a) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0), f a := by
  refine Finset.sum_equiv (modular_vector_equiv p g) (fun a => ?_) (fun _ _ => rfl)
  have h0 : modular_vector_equiv p g 0 = 0 := by simp [residue_action_eq_mul_vec]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  exact not_congr ⟨fun h => by rw [h, h0], fun h => (modular_vector_equiv p g).injective (h.trans h0.symm)⟩

theorem torsion_coordinate_polynomial_smul (hW : modular_torsion_coordinate_invariance) (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime)
    (g : SL(2, ℤ)) (τ : ℍ) :
    torsion_coordinate_polynomial k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (torsion_coordinate_polynomial k p l τ) := by
  obtain ⟨e, he⟩ := exists_hecke_representative_permutation l hl g
  change _ = rename (Option.map (modular_vector_equiv p g)) _
  simp only [torsion_coordinate_polynomial]
  rw [map_sub (rename (R := ℂ) (Option.map (modular_vector_equiv p g))),
    map_mul (rename (R := ℂ) (Option.map (modular_vector_equiv p g)))]
  congr 1
  · rw [map_prod]
    refine Fintype.prod_equiv e _ _ fun B => ?_
    obtain ⟨γ, hγ⟩ := he B
    rw [map_sub (rename (R := ℂ) (Option.map (modular_vector_equiv p g))), rename_X, Option.map_none, map_sum,
      ← matrix_action_filtered_sum p g]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul (rename (R := ℂ) (Option.map (modular_vector_equiv p g))), rename_X, rename_C, Option.map_some,
      residue_action_eq_mul_vec]
    congr 2
    rw [hecke_translate_smul hl.pos hγ, Matrix.mulVec_mulVec, ← map_int_cast_mul_2, hγ,
      map_int_cast_mul_2, ← Matrix.mulVec_mulVec]
    exact congrArg _ (hW k p γ _ _)
  · congr 1
    · rw [map_sub (rename (R := ℂ) (Option.map (modular_vector_equiv p g))), rename_X, Option.map_none,
        map_sum, ← matrix_action_filtered_sum p g]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul (rename (R := ℂ) (Option.map (modular_vector_equiv p g))), rename_X, rename_C,
        Option.map_some, residue_action_eq_mul_vec]
      congr 2
      exact congrArg (fun z => (_ * z) ^ l) (hW k p g _ _)
    · rw [map_sub (rename (R := ℂ) (Option.map (modular_vector_equiv p g))),
        map_pow (rename (R := ℂ) (Option.map (modular_vector_equiv p g))), rename_X,
        Option.map_none, map_sum, ← matrix_action_filtered_sum p g]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul (rename (R := ℂ) (Option.map (modular_vector_equiv p g))),
        map_pow (rename (R := ℂ) (Option.map (modular_vector_equiv p g))), rename_X,
        rename_C, Option.map_some, residue_action_eq_mul_vec, ← Matrix.mulVec_smul]
      congr 2
      exact congrArg _ (hW k p g _ _)

end Corollaries_1

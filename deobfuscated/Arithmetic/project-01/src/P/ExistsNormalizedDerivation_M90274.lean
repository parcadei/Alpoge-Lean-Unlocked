module
public import P.MatrixBoundsOfEntrywiseApprox_M48802
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open w_arith.AbelianHeights_1.RelativeForm_1 w_arith.AbelianHeights_1.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace w_arith.AbelianHeights_1.RelativeForm_1.IntermediateFieldCoordinates

variable [Algebra base_field ℂ]

omit [Algebra base_field ℂ] in
theorem number_field_countable_2 (K : Ground_1) [NumberField K] : Countable K :=
  Finsupp.Countable.of_moduleFinite (R := ℚ)

omit [Algebra base_field ℂ] in
theorem countable_subfield_closure {S : Set ℂ} (hS : S.Countable) : Countable (Subfield.closure S) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (Subfield.cardinalMk_closure_le_max S).trans (max_le ?_ le_rfl)
  exact Cardinal.mk_le_aleph0_iff.2 hS.to_subtype

theorem algebraic_independent_affine {J : Type} {t : J → ℂ} (ht : AlgebraicIndependent base_field t)
    (a : J → base_field) {b : base_field} (hb : b ≠ 0) :
    AlgebraicIndependent base_field fun j => algebraMap base_field ℂ (a j) + algebraMap base_field ℂ b * t j := by
  set f : J → MvPolynomial J base_field := fun j =>
    MvPolynomial.C (a j) + MvPolynomial.C b * MvPolynomial.X j
  set g : J → MvPolynomial J base_field := fun j =>
    MvPolynomial.C (-(a j / b)) + MvPolynomial.C b⁻¹ * MvPolynomial.X j
  have hgf : ∀ p, MvPolynomial.bind₁ g (MvPolynomial.bind₁ f p) = p := by
    intro p
    have hX : (fun j => MvPolynomial.bind₁ g (f j)) = MvPolynomial.X := by
      funext j
      simp only [f, g, map_add, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right]
      rw [mul_add, ← add_assoc, ← MvPolynomial.C_mul, ← map_add, ← mul_assoc, ← MvPolynomial.C_mul,
        mul_inv_cancel₀ hb, map_one, one_mul]
      field_simp
      simp
    rw [MvPolynomial.bind₁_bind₁, hX, MvPolynomial.bind₁_X_left, AlgHom.id_apply]
  rw [algebraicIndependent_iff]
  intro p hp
  have h0 : MvPolynomial.aeval t (MvPolynomial.bind₁ f p) = 0 := by
    rw [MvPolynomial.aeval_bind₁]
    convert hp using 2
    ext j
    simp [f]
  rw [← hgf p, ht.eq_zero_of_aeval_eq_zero _ h0, map_zero]

theorem exists_normalized_derivation (hD : arithmetic_dedekind_polynomial_condition) {J : Type} {T : J → ℂ}
    (hT : AlgebraicIndependent base_field T) (c : J → ℂ) :
    ∃ D : Derivation base_field ℂ ℂ, ∀ j, D (T j) = c j := by
  obtain ⟨D, -, h_loc_1476⟩ := (hD J T).1 ⊥ c (hT.extendScalars _)
  exact ⟨D, h_loc_1476⟩

end w_arith.AbelianHeights_1.RelativeForm_1.IntermediateFieldCoordinates

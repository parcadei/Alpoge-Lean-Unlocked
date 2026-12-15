module
public import P.FiniteIndexPolynomialReduction_M78258

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

theorem exists_finite_extension_containing_coordinates : fg_subgroup_coordinates_in_finite_extension := by
  intro k _ r ι ρ hρ ω G E _ _ _ Γ hΓ
  classical
  obtain ⟨S, hS⟩ := hΓ
  let T : Set E := ⋃ P ∈ (S : Set (G.FieldValuedPoint E)), Set.range fun block_diagonal_adjoint : Fin (r + 1) × Fin (r + 1) =>
    (P : ω.FieldValuedPoint E).1.rep block_diagonal_adjoint.2 / (P : ω.FieldValuedPoint E).1.rep block_diagonal_adjoint.1
  have hT : T.Finite := Set.Finite.biUnion S.finite_toSet fun _ _ => Set.finite_range _
  haveI : Finite T := hT.to_subtype
  let F := IntermediateField.adjoin k T
  have hrange : Γ ≤ (G.map hρ F.val).range := by
    rw [← hS, AddSubgroup.closure_le]
    intro P hP
    have hrep : (P : ω.FieldValuedPoint E).1.rep ≠ 0 := (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep (P : ω.FieldValuedPoint E)).local_factor_congruence
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hrep
    replace hb : (P : ω.FieldValuedPoint E).1.rep b ≠ 0 := hb
    have hx := (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep (P : ω.FieldValuedPoint E)).smul (inv_ne_zero hb)
    refine (G.mem_map_range_iff_coeff_mem hρ F.val (b := b) hx (by simp [hb])).2 fun l => ⟨⟨_, IntermediateField.subset_adjoin k T
      (Set.mem_biUnion hP ⟨(b, l), rfl⟩)⟩, ?_⟩
    simp [div_eq_inv_mul]
  refine ⟨F, IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral, fun γ hγ x b hx hb l => ?_⟩
  obtain ⟨y, hy⟩ := (G.mem_map_range_iff_coeff_mem hρ F.val hx hb).1 (hrange hγ) l
  rw [← hy]
  exact y.2

end Corollaries_1.LogCotangent_1

module
public import P.LevelAlgebraicRelationCondition_M93703

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

def level_polynomial_algebra (g M : ℕ) : Subalgebra ℚ (polynomial_index_space_1 g) :=
  Algebra.adjoin ℚ (insert (algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M)) (insert (distinguished_polynomial_index g)
    (Set.range fun p : Multiset (Fin g) × Der_100 g M => polynomial_index_of_multiset p.1 M p.2)))

private def polynomial_grid_value (t : polynomial_grid g) : ℂ := t.elim 1 fun _ => (2 * Real.pi * I)⁻¹

private def grid_derivation (t : polynomial_grid g) : Derivation ℂ (polynomial_index_space_1 g) (polynomial_index_space_1 g) :=
  polynomial_grid_value t • holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1)

private theorem det_mem_subfield {n : Type} [Fintype n] [DecidableEq n] {S : Subalgebra ℚ (polynomial_index_space_1 g)}
    (A : Matrix n n (polynomial_index_space_1 g)) (hA : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  have h := RingHom.map_det S.val.toRingHom (Matrix.of fun i j => (⟨A i j, hA i j⟩ : S))
  have hm : S.val.toRingHom.mapMatrix (Matrix.of fun i j => (⟨A i j, hA i j⟩ : S)) = A := by
    ext i j
    rfl
  rw [hm] at h
  rw [← h]
  exact Subtype.property _

private theorem distinguished_index_mem_1 (M : ℕ) : distinguished_polynomial_index g ∈ level_polynomial_algebra g M :=
  Algebra.subset_adjoin (Or.inr (Or.inl rfl))

private theorem multiset_index_mem (s : Multiset (Fin g)) (M : ℕ) (c : Der_100 g M) :
    polynomial_index_of_multiset s M c ∈ level_polynomial_algebra g M :=
  Algebra.subset_adjoin (Or.inr (Or.inr ⟨(s, c), rfl⟩))

private theorem coordinate_operator_mem_algebra {M : ℕ} (t : polynomial_grid g) {F : polynomial_index_space_1 g} (hF : F ∈ level_polynomial_algebra g M) :
    grid_derivation t F ∈ level_polynomial_algebra g M := by
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨⟨s, c⟩, rfl⟩
    · rw [grid_derivation, Derivation.smul_apply, Derivation.map_algebraMap, smul_zero]
      exact zero_mem _
    · rw [grid_derivation, Derivation.smul_apply, single_distinguished_apply]
      split_ifs with ht
      · subst ht
        rw [polynomial_grid_value, Option.elim_none, one_smul]
        exact one_mem _
      · rw [smul_zero]
        exact zero_mem _
    · cases t with
      | none =>
        rw [grid_derivation, Derivation.smul_apply, polynomial_index_none_eq_zero, smul_zero]
        exact zero_mem _
      | some p =>
        rw [grid_derivation, Derivation.smul_apply, polynomial_index_pair_insert, smul_smul, polynomial_grid_value,
          Option.elim_some, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]
        exact multiset_index_mem _ M c
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (polynomial_index_space_1 g), Derivation.map_algebraMap]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private theorem det_coordinate_operator_formula (G : polynomial_grid g → polynomial_index_space_1 g) :
    combine_polynomial_indices G = distinguished_polynomial_index g ^ (2 * g + 3) * (Matrix.of fun s t => grid_derivation t (G s)).det := by
  have hB : (Matrix.of fun s t => grid_derivation t (G s)) = Matrix.of fun s t =>
      (fun t => algebraMap ℂ (polynomial_index_space_1 g) (polynomial_grid_value t)) t *
        (Matrix.of fun s t => holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (G s)) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, grid_derivation, Derivation.smul_apply,
      Algebra.smul_def]
  rw [hB, Matrix.det_mul_row, Fintype.prod_option, combine_polynomial_indices, holomorphic_subalgebra.complement_jacobian]
  simp only [polynomial_grid_value, Option.elim_none, Option.elim_some, map_one, one_mul, Finset.prod_const,
    Finset.card_univ, ← map_pow, inv_pow, Algebra.smul_def]
  ring

theorem rational_polynomial_subalgebra_le (g M : ℕ) : rational_polynomial_subalgebra g M ≤ level_polynomial_algebra g M := by
  refine sInf_le ⟨Algebra.subset_adjoin (Set.mem_insert _ _), fun c => ?_, fun E => ?_, fun F hF f i => ?_⟩
  · exact mul_mem (distinguished_index_mem_1 M) (multiset_index_mem 0 M c)
  · exact mul_mem (pow_mem (distinguished_index_mem_1 M) _)
      (det_mem_subfield _ fun i j => multiset_index_mem {j} M (E i))
  · have hG : ∀ s, Function.update (fun s => theta_constant M (f s)) i F s ∈ level_polynomial_algebra g M := by
      intro s
      rcases eq_or_ne s i with rfl | hs
      · rw [Function.update_self]
        exact hF
      · rw [Function.update_of_ne hs]
        exact mul_mem (distinguished_index_mem_1 M) (multiset_index_mem 0 M (f s))
    rw [det_coordinate_operator_formula]
    exact mul_mem (pow_mem (distinguished_index_mem_1 M) _)
      (det_mem_subfield _ fun s t => coordinate_operator_mem_algebra t (hG s))

end w_arith.AbelianHeights_1

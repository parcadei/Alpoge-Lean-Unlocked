module
public import P.SolutionSizeBoundOfIndependentCols_M81372
import all P.MulVecEqSumSmulCol_M82621

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 NumberField Matrix

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ}
  {m n : Type*} [Finite m] [Fintype n]
include hG

theorem exists_bounded_kernel_generators {A : Matrix m n F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (field_weight_filtration F J).size (A k l) ≤ G^[i] b) :
    ∃ z : n → n → F, (∀ a l, (field_weight_filtration F J).size (z a l) ≤ G^[i + 7] b) ∧
      ∀ c, A *ᵥ c = 0 ↔ c ∈ Submodule.span F (Set.range z) := by
  classical
  obtain ⟨t, hli, hcol⟩ := exists_column_basis A
  set B := A.submatrix id ((↑) : t → n)
  have ht : Nat.card t ≤ G^[i] b := by
    refine le_trans ?_ hn
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_univ t
  have hB : ∀ k l, (field_weight_filtration F J).size (B k l) ≤ G^[i] b := fun k l => hA k l
  choose y hy using hcol
  have h_loc_18716 : ∀ a l, (field_weight_filtration F J).size (y a l) ≤ G^[i + 5] b := fun a l =>
    solution_size_bound_of_independent_cols hG ht hB (fun k => hA k a) hli (hy a) l
  refine ⟨fun a => Pi.single a 1 - extend_by_zero t (y a), fun a l => ?_, fun x => ?_⟩
  · have h1 : (field_weight_filtration F J).size ((Pi.single a (1 : F) : n → F) l) ≤ G^[i + 5] b := by
      by_cases hl : l = a
      · subst hl
        simp
      · simp [hl]
    have h2 : (field_weight_filtration F J).size (extend_by_zero t (y a) l) ≤ G^[i + 5] b := by
      by_cases hl : l ∈ t
      · simpa [extend_by_zero, hl] using h_loc_18716 a ⟨l, hl⟩
      · simp [extend_by_zero, hl]
    exact hG.up ((field_weight_filtration F J).functional_sub_le_of_replacement hG h1 h2) (by omega)
  constructor
  · intro hx
    have h0 : ∑ a, x a • y a = 0 := mulVec_injective_iff.mpr hli (by
      rw [Matrix.mulVec_sum, Matrix.mulVec_zero, ← hx, mul_vec_eq_sum_smul_col A]
      simp [Matrix.mulVec_smul, hy])
    have he : ∑ a, x a • extend_by_zero t (y a) = 0 := by
      funext k
      by_cases hk : k ∈ t
      · simpa [extend_by_zero, hk, Finset.sum_apply] using congr_fun h0 ⟨k, hk⟩
      · simp [extend_by_zero, hk]
    have hx' : x = ∑ a, x a • (Pi.single a 1 - extend_by_zero t (y a)) := by
      simp only [smul_sub, Finset.sum_sub_distrib, he, sub_zero]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx']
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · intro hx
    have hle : Submodule.span F (Set.range fun a => (Pi.single a 1 - extend_by_zero t (y a) : n → F)) ≤
        LinearMap.ker A.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      simp [Matrix.mulVec_sub, mul_vec_extend_by_zero, hy, B]
    simpa using hle hx

end w_arith.scalar_extension_condition_1

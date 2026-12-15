module
public import P.ExistsChartForParameterFiber_M91011
public import P.Bounded_M51105

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_bound_6
open AbcStatement_1 MvPolynomial w_arith.V.EffectiveForm_1

def matrix_index_equiv (M : ℕ) : Fin 2 × Fin (M + 1) × Fin (M + 1) ≃ Fin (2 * (M + 1) ^ 2) :=
  ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (by ring)))

def pair_coordinate_1 (P : Pair) (l : Fin (2 * (P.M + 1) ^ 2)) : P.K :=
  ((((matrix_index_equiv P.M).symm l).1 : ℕ) : P.K) +
    P.x ((matrix_index_equiv P.M).symm l).2.2 / P.x ((matrix_index_equiv P.M).symm l).2.1

private theorem sum_nat_abs_coeff_add_le {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs
      ≤ ∑ a ∈ p.support ∪ q.support, ((p + q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ p.support ∪ q.support, ((p.coeff a).natAbs + (q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (p.coeff a) (q.coeff a)
    _ = ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib,
          ← Finset.sum_subset Finset.subset_union_left fun a _ h => by
            rw [notMem_support_iff.mp h, Int.natAbs_zero],
          ← Finset.sum_subset Finset.subset_union_right fun a _ h => by
            rw [notMem_support_iff.mp h, Int.natAbs_zero]]

private theorem sum_nat_abs_coeff_variable {σ : Type} (i : σ) :
    ∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs = 1 := by
  simp [support_X]

private theorem degree_coeff_bound_variable {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    Bounded_1 g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [sum_nat_abs_coeff_variable]; exact Nat.one_le_two_pow⟩

private theorem bounded_add_variables {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i j : σ) :
    Bounded_1 g (X i + X j : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_add _ _).trans ?_, (sum_nat_abs_coeff_add_le _ _).trans ?_⟩
  · rw [totalDegree_X, totalDegree_X, max_self]; exact hg
  · rw [sum_nat_abs_coeff_variable, sum_nat_abs_coeff_variable]
    calc 1 + 1 = 2 ^ 1 := rfl
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg

theorem pair_coordinate_ratio (P : Pair) (b i : Fin (P.M + 1)) :
    pair_coordinate_1 P (matrix_index_equiv P.M (0, b, i)) = P.x i / P.x b := by
  simp [pair_coordinate_1]

theorem matrix_index_eq_one_add_ratio (P : Pair) (b i : Fin (P.M + 1)) :
    pair_coordinate_1 P (matrix_index_equiv P.M (1, b, i)) = 1 + P.x i / P.x b := by
  simp [pair_coordinate_1]

theorem quotient_size_of_pair_coordinate (P : Pair) (l : Fin (2 * (P.M + 1) ^ 2)) :
    Quo_100 (2 * (P.M + 1) ^ 2) P.x (pair_coordinate_1 P l) := by
  have hg : 1 ≤ 2 * (P.M + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  obtain ⟨⟨e, b, i⟩, rfl⟩ := (matrix_index_equiv P.M).surjective l
  have hb : aeval P.x (X b : MvPolynomial (Fin (P.M + 1)) ℤ) ≠ 0 := by rw [aeval_X]; exact P.x_ne b
  rcases (by fin_cases e <;> simp : e = 0 ∨ e = 1) with rfl | rfl
  · refine ⟨X i, X b, degree_coeff_bound_variable hg i, degree_coeff_bound_variable hg b, hb, ?_⟩
    rw [pair_coordinate_ratio, aeval_X, aeval_X, mul_div_cancel₀ _ (P.x_ne b)]
  · refine ⟨X b + X i, X b, bounded_add_variables hg b i, degree_coeff_bound_variable hg b, hb, ?_⟩
    rw [matrix_index_eq_one_add_ratio, map_add, aeval_X, aeval_X, mul_add, mul_one, mul_div_cancel₀ _ (P.x_ne b)]

end w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_bound_6

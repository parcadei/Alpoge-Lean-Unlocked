import Mathlib

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.prime_ideal_bound_1

open MvPolynomial

variable {L ι : Type} [Field L] {n N : ℕ}

private def hypersurface_of_finite_trdeg (c : L) (v : Fin n → L) : MvPolynomial (Fin n) L := C c + ∑ j, C (v j) * X j

private theorem eval_affine_bivariate (c : L) (v : Fin n → L) (x : Fin n → L) :
    eval x (hypersurface_of_finite_trdeg c v) = c + ∑ j, v j * x j := by
  simp [hypersurface_of_finite_trdeg]

private theorem total_degree_affine_le_one_1 (c : L) (v : Fin n → L) : (hypersurface_of_finite_trdeg c v).totalDegree ≤ 1 := by
  unfold hypersurface_of_finite_trdeg
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp [totalDegree_X]

private theorem affine_linear_form_ne_zero {c : L} {v : Fin n → L} (h : c ≠ 0 ∨ v ≠ 0) : hypersurface_of_finite_trdeg c v ≠ 0 := by
  intro h0
  rcases h with hc | wed_100
  · apply hc
    have := congrArg (fun p : MvPolynomial (Fin n) L => p.coeff 0) h0
    simpa [hypersurface_of_finite_trdeg, coeff_X, coeff_C] using this
  · obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra szp_100
      push Not at szp_100
      exact wed_100 (funext szp_100)
    apply hj
    have := congrArg (fun p : MvPolynomial (Fin n) L => p.coeff (Finsupp.single j 1)) h0
    have h1 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single j 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
    simpa [hypersurface_of_finite_trdeg, coeff_X, coeff_C, h1, Finsupp.single_eq_single_iff, Finset.sum_ite_eq'] using this

theorem exists_grid_point_avoiding_hyperplanes (hN : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j) (s : Finset ι)
    (hs : s.card ≤ N) (c : ι → L) (v : ι → Fin n → L) (wed_100 : ∀ i ∈ s, c i ≠ 0 ∨ v i ≠ 0) :
    ∃ t : Fin n → Fin (N + 1), ∀ i ∈ s, c i + ∑ j, v i j * ((t j : ℕ) : L) ≠ 0 := by
  classical
  set P : MvPolynomial (Fin n) L := ∏ i ∈ s, hypersurface_of_finite_trdeg (c i) (v i)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => affine_linear_form_ne_zero (wed_100 i hi)
  set S : Finset L := Finset.univ.image fun i : Fin (N + 1) => ((i : ℕ) : L)
  have hS : S.card = N + 1 := by
    rw [Finset.card_image_of_injective _ (fun i j h => hN i j h)]
    simp
  by_contra hnone
  push Not at hnone
  apply hP
  refine eq_zero_of_eval_zero_at_prod_finset P (fun _ => S) (fun k => ?_) (fun x hx => ?_)
  · rw [hS]
    refine Nat.lt_succ_of_le (((degreeOf_le_totalDegree _ _).trans (totalDegree_finsetProd _ _)).trans ?_)
    refine (Finset.sum_le_sum fun i _ => total_degree_affine_le_one_1 (c i) (v i)).trans ?_
    simpa using hs
  · have hx' : ∀ j, ∃ a : Fin (N + 1), ((a : ℕ) : L) = x j := fun j => by
      simpa [S] using hx j
    choose t ht using hx'
    obtain ⟨i, hi, h0⟩ := hnone t
    rw [map_prod]
    refine Finset.prod_eq_zero hi ?_
    rw [eval_affine_bivariate]
    simpa [ht] using h0

end w_arith.PolynomialLinearAlgebra_1.Genus_1.prime_ideal_bound_1

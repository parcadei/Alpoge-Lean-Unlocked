import P.FinitePlaceMatrixBound_M47764

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Matrix
open scoped Classical

namespace local_matrix_estimate

variable {F ι : Type} [Field F] {n : ℕ}

theorem valuation_dot_product_le_one_1 [NumberField F] (w : FinitePlace F) (c b : Fin n → F) (hc : ∀ r, w (c r) ≤ 1)
    (hb : ∀ r, w (b r) ≤ 1) : w (∑ r, c r * b r) ≤ 1 := by
  refine Finset.sum_induction _ (fun x => w x ≤ 1) (fun x y hx hy => ?_) (by simp) ?_
  · exact (FinitePlace.add_le w x y).trans (max_le hx hy)
  · intro r _
    rw [map_mul]
    simpa using mul_le_mul (hc r) (hb r) (by positivity) zero_le_one

theorem mul_vec_row_linear_combination (N : Matrix ι (Fin n) F) (τ : Fin n → ι) (l : ι) (c : Fin n → F)
    (hc : ∀ k, N l k = ∑ r, c r * N (τ r) k) (a : Fin n → F) :
    (N *ᵥ a) l = ∑ r, c r * (N.submatrix τ id *ᵥ a) r := by
  simp only [mulVec, dotProduct, submatrix_apply, id, hc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring

end local_matrix_estimate

open local_matrix_estimate in
theorem local_matrix_estimate_holds : local_matrix_estimate := by
  intro hInj h_arg_11273 F ι _ _ _ _ n M Φ w hM dif_105 hint
  have hN : Function.Injective (Φ w * M).mulVec := by
    intro a b hab
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hab
    exact hM ((mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (Ne.isUnit dif_105))) hab)
  obtain ⟨τ, hτ, hmax, hrows⟩ := h_arg_11273 F ι w.1 n (Φ w * M) (hInj F ι n _ hN)
  refine ⟨τ, hτ, hmax, ?_⟩
  ext a
  simp only [finite_place_constraint_set, Finset.mem_singleton, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun r => h1 w rfl (τ r), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    intro v wed_100 l
    rw [wed_100]
    obtain ⟨c, hc, nonvanishing_on_closed_ball_of_frequently⟩ := hrows l
    rw [mul_vec_row_linear_combination _ τ l c nonvanishing_on_closed_ball_of_frequently a]
    exact valuation_dot_product_le_one_1 w c _ hc h1

end w_arith.FixedDegree_1

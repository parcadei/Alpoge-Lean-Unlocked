module
public import P.TriangularIndexWeightNonneg_M26089

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

private theorem triangular_weight_add (m m' : upper_triangular_indices g → ℤ) :
    triangular_index_weight_1 (m + m') = triangular_index_weight_1 m + triangular_index_weight_1 m' := by
  simp [triangular_index_weight_1, Finset.sum_add_distrib]

private theorem theta_summand_add_1 (M d d' : ℕ) (m m' : upper_triangular_indices g → ℤ) (x : polynomial_grid g → ℂ) :
    theta_exponential_summand M (d + d') (m + m') x = theta_exponential_summand M d m x * theta_exponential_summand M d' m' x := by
  simp only [theta_exponential_summand, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem defined_over_with_bound.mul {L : Subfield ℂ} {M : ℕ} {F G : polynomial_index_space_1 g} (hF : defined_over_with_bound L M F)
    (hG : defined_over_with_bound L M G) : defined_over_with_bound L M (F * G) := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hF⟩ := hF
  obtain ⟨J, d', m', b, hb, hm', h_loc_13710, hG⟩ := hG
  refine ⟨I × J, fun p => d p.1 + d' p.2, fun p => m p.1 + m' p.2, fun p => a p.1 * b p.2,
    fun p => L.mul_mem (ha p.1) (hb p.2), fun p => (hm p.1).add (hm' p.2), fun D B => ?_, fun x => ?_⟩
  · refine ((hfin D B).prod (h_loc_13710 D B)).subset ?_
    rintro ⟨i, j⟩ ⟨hd, ht⟩
    dsimp only at hd ht
    rw [triangular_weight_add] at ht
    have h1 := triangular_index_weight_nonneg (hm i)
    have h2 := triangular_index_weight_nonneg (hm' j)
    simp only [Set.mem_prod, Set.mem_ofPred_eq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · obtain ⟨dimension_eq, dimension_eq_1⟩ := hF x
    obtain ⟨continuous_matrix_eq, differential_eq⟩ := hG x
    have key : ∀ p : I × J, a p.1 * b p.2 * theta_exponential_summand M (d p.1 + d' p.2) (m p.1 + m' p.2) x.1 =
        a p.1 * theta_exponential_summand M (d p.1) (m p.1) x.1 * (b p.2 * theta_exponential_summand M (d' p.2) (m' p.2) x.1) := by
      intro p
      rw [theta_summand_add_1]
      ring
    simp only [key]
    refine ⟨?_, dimension_eq_1.mul_norm differential_eq⟩
    have wed_100 : (F * G).1 x = F.1 x * G.1 x := rfl
    rw [wed_100, ← dimension_eq.tsum_eq, ← continuous_matrix_eq.tsum_eq, tsum_mul_tsum_of_summable_norm dimension_eq_1 differential_eq]
    exact (summable_mul_of_summable_norm dimension_eq_1 differential_eq).hasSum

end w_arith.AbelianHeights_1

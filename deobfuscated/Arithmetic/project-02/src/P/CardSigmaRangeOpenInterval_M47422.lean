import P.ModelLiftingPrinciples_M83199

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.NatFinset

theorem card_sigma_range_open_interval (δ : ℕ) :
    ((Finset.range δ).sigma fun k => Finset.Ioo 0 k).card = prime_matrix_condition_of_siegel_geometry δ := by
  rw [Finset.card_sigma, prime_matrix_condition_of_siegel_geometry]
  simp only [Nat.card_Ioo]
  induction δ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases n with _ | _ | n
    · simp
    · simp
    · simp only [Nat.add_sub_cancel, Nat.sub_zero]
      rw [show n + 2 = (n + 1) + 1 from rfl, Nat.choose_succ_succ' (n + 1) 1]
      simp
      omega

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.NatFinset

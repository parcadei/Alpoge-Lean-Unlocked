import P.LogResidueNormNonneg_M19634
import P.FinitePolynomialHeightEstimate_M71893

namespace w_arith.Flat
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.LieFactorIsomorphism

def growth_sequence (n a : ℕ) : ℕ → ℕ := local_polynomial_weight n (polynomial_degree_bound_22 n) a

def natural_number_condition : Prop := ∀ n a : ℕ, 0 < n → n ≤ a → polynomial_bound_condition_7 (polynomial_height_bound_2 n) n a (growth_sequence n a)

theorem bound_of_almost_superadditivity (flat : dedekind_ideal_condition_4) (slope : AlmostSuperadditiveObservable) : natural_number_condition := fun _ _ hn hna =>
  ConstantTuple_1.PolynomialCoordinates_4.Over.local_polynomial_weight_bound_1 flat hn hna (finite_polynomial_height_estimate_1 slope
    (hna.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (by norm_num)))))

end w_arith.Flat

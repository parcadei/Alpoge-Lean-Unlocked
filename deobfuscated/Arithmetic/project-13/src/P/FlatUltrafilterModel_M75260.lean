import P.AbsEntryListProdLe_M06879

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws

structure ContainsSpecialLinear_1 (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  derivation_bound_of_gauss_valuation : Real.log J ≤ t
  scale_power_mul_succ_le : 20 ≤ J
  twenty_le_exponent : 20 ≤ b
  two_le_order : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  pow_le_index : t ^ C ≤ J
  parameter_pow_le : t ^ (10 * (b + 30)) ≤ J

structure FlatUltrafilterModel {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  hA : d.UniformBoxBounds c₀
  contains_special_linear_2 : ContainsSpecialLinear_1 n b C c₀ J (Real.log J)
  ζ : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n
  residue_weight_bounds_2 : PrimeSumParameters_1 d b C J (finite_evaluation_bound (1 / 2) (weight_pairing_of_twisted_conjugacy J) (Real.log J ^ b)) ζ
  extend_valuation_transfer : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    Pri_101.PrimeResidues_6.IndependentSumNormalForm (weight_pairing_of_twisted_conjugacy J) (finite_evaluation_bound (1 / 2) (weight_pairing_of_twisted_conjugacy J) (Real.log J ^ b)) (scale_index_1 b J)
        (ζ' P) (ζ P)

namespace FlatUltrafilterModel
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ}
def t (W : FlatUltrafilterModel d n) : ℝ := Real.log W.J
def Λ (W : FlatUltrafilterModel d n) : Finset ℝ := finite_evaluation_bound (1 / 2) (weight_pairing_of_twisted_conjugacy W.J) (Real.log W.J ^ W.b)
end FlatUltrafilterModel

def adjoint_relation_of_local_coordinates : ℝ := 10 ^ 30
def exi_138 {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (n : ℕ) : Filter (FlatUltrafilterModel d n) := Filter.principal {W | adjoint_relation_of_local_coordinates ≤ W.t}

class has_normalized_inverse_data (Q x : ℝ) (w : outParam ℤ) : Prop where
  le : |x| ≤ Q ^ w

end w_arith.E

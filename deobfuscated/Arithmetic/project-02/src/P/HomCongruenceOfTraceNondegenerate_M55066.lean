import P.WeightedResidueSubobject_M74154
import P.ExistsAdjoinCoeffsOfValuationCover_M09223

namespace w_arith.AllDegreesForm_1.LieFactorIsomorphism
open E

def polynomial_height_bound_2 (n : ℕ) : ℕ := 12000 * n * (E.PrimeResidueEstimates.residue_index n * 530) ^ 2
def scaled_cube_pow_height_bound (n m : ℕ) : ℕ := (200 * m ^ 3) ^ polynomial_height_bound_2 n
def polynomial_degree_bound_22 (n a k : ℕ) : ℕ := scaled_cube_pow_height_bound n (2 * k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * k ^ 4))
def local_polynomial_weight (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (weighted_order_bound.log_card_bound a a n k) + 1) * weighted_order_bound.log_card_bound a a n k
theorem polynomial_height_map_injective : Function.Injective polynomial_height_bound_2 :=
  (strictMono_nat_of_lt_succ fun n => by
    have h : E.PrimeResidueEstimates.residue_index n * 530 ≤ E.PrimeResidueEstimates.residue_index (n + 1) * 530 := by
      unfold E.PrimeResidueEstimates.residue_index mem_sup_multiples_iff
      omega
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.pow_le_pow_left h 2)
      (pow_pos (by unfold E.PrimeResidueEstimates.residue_index; omega) 2)).injective

end w_arith.AllDegreesForm_1.LieFactorIsomorphism

noncomputable section
namespace w_arith.AllDegreesForm_1.LieFactorIsomorphism
open NumberField Module

def hom_congruence_of_trace_nondegenerate (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  max (C * (1 + Real.log (finrank ℚ F)) ^ E) (number_field_bound_1 (Function.invFun polynomial_height_bound_2 E) F)

theorem number_field_height_bound_iff {n C : ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ} : hom_congruence_of_trace_nondegenerate (polynomial_height_bound_2 n) C F ≤ J ↔
    C * (1 + Real.log (finrank ℚ F)) ^ polynomial_height_bound_2 n ≤ J ∧ number_field_bound_1 n F ≤ J := by
  rw [hom_congruence_of_trace_nondegenerate, Function.leftInverse_invFun polynomial_height_map_injective n, max_le_iff]

def iteration_bound_condition (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : FiniteVariableData) (J : ℝ), T.AdmissibleHeightParameters → finite_variable_condition T → (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → hom_congruence_of_trace_nondegenerate E (B T.k) F ≤ J → number_field_parameter_bound_1 F T (B T.k) J

end w_arith.AllDegreesForm_1.LieFactorIsomorphism

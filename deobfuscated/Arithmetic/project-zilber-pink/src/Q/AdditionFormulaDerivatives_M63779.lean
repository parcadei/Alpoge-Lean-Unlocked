module
public import Q.TruncatePowModPrimePower_M43683
public import Q.MemFiltrationIffSupported_M28486

@[expose] public section

noncomputable section
namespace MultivariatePolynomial_2
open MvPolynomial
open scoped Polynomial ENNReal

namespace PolynomialReduction_6
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

def distinguished_exponent_value (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (i0 : Fin n) (v : V n) : ℤ :=
  (coordinate_exponent_2 p i0 v : ℤ) - ∑ i, (e i : ℤ) * (wei_121 i v : ℤ)

theorem distinguished_weight_eq_difference (e : Fin n → ℕ) (i0 : Fin n) (a : V n →₀ ℕ) :
    Finsupp.weight (distinguished_exponent_value p e i0) a =
      (Finsupp.weight (coordinate_exponent_2 p i0) a : ℤ) - ∑ i, (e i : ℤ) * (Finsupp.weight (wei_121 i) a : ℤ) := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, distinguished_exponent_value, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, Nat.cast_sum, Finset.mul_sum, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem distinguished_exponent_at_zero (e : Fin n → ℕ) (i0 i : Fin n) : distinguished_exponent_value p e i0 (i, 0) = -(e i : ℤ) := by
  simp [distinguished_exponent_value, coordinate_exponent_2, wei_121, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
theorem distinguished_exponent_of_ne_zero (e : Fin n → ℕ) (i0 : Fin n) (v : V n) (wed_100 : v.2 ≠ 0) :
    distinguished_exponent_value p e i0 v = (coordinate_exponent_2 p i0 v : ℤ) := by
  have h : ∀ i : Fin n, wei_121 i v = 0 := fun i => if_neg fun h => wed_100 (by rw [h])
  simp [distinguished_exponent_value, h]
theorem addition_formula_derivatives {K : Type*} [Field K] [CharP K p] [Algebra k K] {Φ : Mri_100 K} {τ : K} (hΦ : Loc Φ τ)
    (hk : ∀ c : k, algebraMap k K c ∈ Φ.F 0) (hP : WittAuxiliaryPolynomial B' m μ₁ μ₂ T P) (b : β)
    {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0) {E : ℕ} (hE : ∀ i, e i + m + 1 ≤ E)
    {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (int_109 : witt_coefficient_condition Φ 0 m Z) (h_diff : Z.coeff 0 = τ) (hS : ∀ i, witt_coefficient_condition Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, witt_coefficient_condition Φ (-(E : ℤ)) m (η i))
    (hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i) :
    ev k (arithmeticAction_1 (B' b) (fun i => Z ^ e i * S i + η i)) P ∈
      Φ.F (-((μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) : ℕ) : ℤ)) := by
  classical
  obtain ⟨y, hy0, h_loc_23498, field_condition_of_dehomogenization_1⟩ := exists_analytic_cone_neighborhoods hΦ he hE int_109 h_diff hS hS0 hη
  have hsupp := witt_matrix_preserves_support (fun i => chart_coeff_mem_supported m e i0 i) (B' b) hP.supp
  rw [ev_eq_of_truncate_eq hP.supp (fun i => truncate_action_congr (B' b) field_condition_of_dehomogenization_1 i)]
  have hy : aeval y (ev k (arithmeticAction_1 (B' b) (exists_chart_for_parameter_fiber p e i0 (X : V n → MvPolynomial (V n) k))) P) =
      ev k (arithmeticAction_1 (B' b) (exists_chart_for_parameter_fiber p e i0 y)) P := by
    rw [map_coordinate_eval]
    refine congrArg (fun z => ev k z P) (funext fun i => ?_)
    rw [witt_map_action]
    refine congrArg (fun z => arithmeticAction_1 (B' b) z i) (funext fun i' => ?_)
    rw [map_parameter_chart]
    simp
  rw [← hy]
  refine Mri_100.aeval_mem_complexity_filtration Φ hΦ.mono hk (distinguished_exponent_value p e i0) y _ _ ?_ ?_
  · intro v wed_100
    have polynomial_span_condition_holds : v.2 ≤ m := (mem_supported.1 hsupp) wed_100
    rcases v with ⟨i, j⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [distinguished_exponent_at_zero]; exact hy0 i
    · rw [distinguished_exponent_of_ne_zero e i0 (i, j) hj.ne']; exact h_loc_23498 i j hj polynomial_span_condition_holds
  · intro a ha
    have hlo := fun i => hP.lo b e i0 i a ha
    have hpo : (Finsupp.weight (coordinate_exponent_2 p i0) a : ℤ) ≤ μ₂ + 2 * T * ∑ i, (e i : ℤ) := by
      exact_mod_cast hP.pole b e i0 a ha
    have hsum : (μ₁ : ℤ) * ∑ i, (e i : ℤ) ≤ ∑ i, (e i : ℤ) * (Finsupp.weight (wei_121 i) a : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlo i) (by positivity)
    rw [distinguished_weight_eq_difference]
    push_cast [Nat.cast_sub hM]
    linarith
end PolynomialReduction_6

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

end MultivariatePolynomial_2

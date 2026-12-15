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
  simp only [Finsupp.weight_apply, Finsupp.sum, distinguished_exponent_value, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, Nat.cast_mul]; ring

theorem distinguished_exponent_at_zero (e : Fin n → ℕ) (i0 i : Fin n) : distinguished_exponent_value p e i0 (i, 0) = -(e i : ℤ) := by
  simp [distinguished_exponent_value, coordinate_exponent_2, wei_121]

theorem distinguished_exponent_of_ne_zero (e : Fin n → ℕ) (i0 : Fin n) (v : V n) (wed_100 : v.2 ≠ 0) :
    distinguished_exponent_value p e i0 v = (coordinate_exponent_2 p i0 v : ℤ) := by
  have : ∀ i : Fin n, wei_121 i v = 0 := fun i => by
    simp only [wei_121]; rw [if_neg]; rintro rfl; exact wed_100 rfl
  simp [distinguished_exponent_value, this]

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
  obtain ⟨y, hy0, h_loc_23498, trace_bound_of_entry_bounds⟩ := exists_analytic_cone_neighborhoods hΦ he hE int_109 h_diff hS hS0 hη
  rw [ev_eq_of_truncate_eq hP.supp (z' := arithmeticAction_1 (B' b) (exists_chart_for_parameter_fiber p e i0 y))
    (fun i => truncate_action_congr (B' b) (z := fun i => Z ^ e i * S i + η i) trace_bound_of_entry_bounds i)]
  set Q := ev k (arithmeticAction_1 (B' b) (exists_chart_for_parameter_fiber p e i0 (X : V n → MvPolynomial (V n) k))) P with h_loc_22225
  have h1 : ev k (arithmeticAction_1 (B' b) (exists_chart_for_parameter_fiber p e i0 y)) P = aeval y Q := by
    rw [h_loc_22225, map_coordinate_eval]
    congr 2
    funext i
    rw [witt_map_action]
    congr 2
    funext i'
    rw [map_parameter_chart]
    simp
  rw [h1]
  have hQs : Q ∈ supported k {v : V n | v.2 ≤ m} :=
    witt_matrix_preserves_support (fun i => chart_coeff_mem_supported m e i0 i) (B' b) hP.supp
  refine Mri_100.aeval_mem_complexity_filtration Φ hΦ.mono hk (distinguished_exponent_value p e i0) y _ Q ?_ ?_
  · intro v wed_100
    have hvm : v.2 ≤ m := (mem_supported.1 hQs) wed_100
    obtain ⟨i, j⟩ := v
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [distinguished_exponent_at_zero]; exact hy0 i
    · rw [distinguished_exponent_of_ne_zero e i0 (i, j) (Nat.pos_iff_ne_zero.1 hj)]
      exact h_loc_23498 i j hj hvm
  · intro a ha
    rw [distinguished_weight_eq_difference]
    have h_loc_23654 := hP.pole b e i0 a ha
    have hlo : μ₁ * ∑ i, e i ≤ ∑ i, e i * Finsupp.weight (wei_121 i) a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (hP.lo b e i0 i a ha)
    have h_loc_22453 : ((μ₁ * ∑ i, e i : ℕ) : ℤ) ≤ ∑ i, (e i : ℤ) * (Finsupp.weight (wei_121 i) a : ℤ) := by
      exact_mod_cast hlo
    have h_loc_23643 : (Finsupp.weight (coordinate_exponent_2 p i0) a : ℤ) ≤ ((μ₂ + 2 * T * ∑ i, e i : ℕ) : ℤ) := by
      exact_mod_cast h_loc_23654
    rw [Nat.cast_sub hM]
    linarith

end PolynomialReduction_6

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

end MultivariatePolynomial_2

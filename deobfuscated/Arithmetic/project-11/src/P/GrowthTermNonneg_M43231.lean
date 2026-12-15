import P.NumberFieldPolynomialProperty_M65210
import P.MemIffSupportWeightLe_M28137
import P.ExistsUniformTraceBound_M44118
import P.AevalMapSubring_M19582
import P.TruncateEqIffCoeffEq_M14500

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.FinitePolynomialData
open w_arith w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

variable [Pol_100]

section chain
variable {ι κ φ : Type} {n s k : ℕ}

private theorem witt_lift_step (p : ℕ) [Fact p.Prime] (r : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι =>
    n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) (j : ℕ) :
    null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k r τ γ U (j + 1) = null p
        (PrimeLocalAnalysis.padic_matrix_set_transform p) n k r τ γ U j ⊔ ArithmeticGrowth.relation_filtration_submodule p n k r τ γ U j :=
  rfl

theorem witt_coordinate_evaluation (p : ℕ) [Fact p.Prime] (r : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι =>
    n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) (w : WittCoordinateLift p ι (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    ∀ (j : ℕ) (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n), F ∈ null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k r τ γ U j →
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ ArithmeticGrowth.relation_filtration_submodule p n k r τ γ U i, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, eva_108 => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (eva_108 (by rw [h0, map_zero])).elim
  | j + 1, F, hF, eva_108 => by
    rw [witt_lift_step] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases analytic_polynomial_condition_of_special_linear : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact eva_108 (by rw [map_add, h, analytic_polynomial_condition_of_special_linear, add_zero])
      obtain ⟨i, hi, G, hG, hne_106⟩ := witt_coordinate_evaluation p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, hne_106⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, analytic_polynomial_condition_of_special_linear⟩

theorem integer_witt_lift_degree_bound (p : ℕ) [Fact p.Prime] (y : ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) y)
        (ArithmeticGrowth.padic_atlas_map (κ := κ) (φ := φ) (s :=
        s) p n F) =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) F := by
  unfold ArithmeticGrowth.padic_atlas_map ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := witt_lift_truncate_congr (p := p) (S := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.1 ht v.1.2 v.2

end chain

section constants
private theorem growth_term_nonneg (k s j : ℕ) : 0 ≤ ArithmeticGrowth.polynomial_weight_1 k s j := by
  unfold ArithmeticGrowth.polynomial_weight_1 ArithmeticGrowth.poly_growth_constant ArithmeticGrowth.degree_constant_3
  split_ifs
  · exact le_rfl
  · positivity

theorem place_factor_le {k s : ℕ} (hθ : 0 < ArithmeticGrowth.real_place_factor_1 k s) (j : ℕ) : ArithmeticGrowth.real_place_factor_1 k s ≤
    ArithmeticGrowth.coefficient_growth_factor_1 k s j := by
  unfold ArithmeticGrowth.coefficient_growth_factor_1
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem real_place_factor_le (k s j : ℕ) : ArithmeticGrowth.real_place_factor_1 k s ≤ ArithmeticGrowth.filtration_exponent k s j := by
  unfold ArithmeticGrowth.filtration_exponent
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => growth_term_nonneg k s i))
  unfold ArithmeticGrowth.poly_growth_constant; positivity

end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem mem_weight_filtration_of_mem {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type}
    [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : Pol_101 K dep} (hR : R ∈ weight_filtration p dep K 1
        (θ * N)) :
    R ∈ weight_filtration_1 p dep K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (μ * N) ∧ R ∈ weight_filtration_1 p dep K 1 (μ * N) := by
  have h_le_8814 : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [mem_iff_support_weight_le]
    intro a ha
    have h1 : finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) a ≤ finrank_adjoin_le_card_of_galois_labels p 1 a :=
      adjoint_bound_mono (fun l => by unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> simp) a
    linarith [(mem_weighted_submodule_iff_support.1 hR) a ha]
  · rw [mem_iff_support_weight_le]
    intro a ha
    linarith [(mem_weighted_submodule_iff_support.1 hR) a ha]
end count

end ExplicitBounds_1.FinitePolynomialData

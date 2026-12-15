import P.ExistsChartForParameterFiber_M53953
import P.EffectiveFormBoundMono_M13607
import P.AlgOfSizeMono_M83234
import P.AlgOfSizeOne_M52924
import P.ValuationComparisonOfLinearForms_M04997

noncomputable section

namespace w_arith.ExtensionMatrices.small_row_combination

open AbcStatement_1 Matrix w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound w_arith.V.EffectiveHeightBounds w_arith.Variants_1.residue_model_polynomial_vector_condition
open Fintype (card)

variable {G : ℕ → ℕ} {X : AnalyticLocalSection} (A : LocalDerivationBasis X)

theorem derivative_algebraic_size_bound (h_mem_1466 : Pol_100.integral_subfield_condition_1 G) (hD : Pol_100.integral_extension_condition_1 G) {g : ℕ} (hy : AlgebraicIndependent ℚ X.y)
    (hms : X.m + X.s ≤ g) (r : Fin (X.m + X.s)) {x : X.K} (hx : Alg_102 (g + 2) X.y x) :
    Alg_102 (G (G (g + 2))) X.y (A.aev_100 r x / x) := by
  let E := AlgebraicComputation.AnalyticLocalSection.reconstruction_field X hy
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g + 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have extended_function_family : E.Inv_100 (g + 2) fun i => A.aev_100 r (E.y i) := by
    refine ⟨hcard, hcard, fun (i : Fin X.m ⊕ Fin X.s) => ?_⟩
    change Alg_102 (g + 2) X.y (A.aev_100 r (X.y i))
    rw [coordinate_derivation_eq_delta]
    split_ifs
    · exact AlgebraicComputation.alg_111 (Moc_101.specialized_height_estimate.alg_103 X.y) (by omega)
    · exact Pol_100.linear_system_solution_quot_size_bound.zero_alg_of_size X.y (by omega)
  have hd : Alg_102 (G (g + 2)) X.y (A.aev_100 r x) := hD E (g + 2) (A.aev_100 r) x extended_function_family hx
  have hi : Alg_102 (G (g + 2)) X.y x⁻¹ := (h_mem_1466 E (g + 2) x x hx hx).2.2.2.1
  rw [div_eq_mul_inv]
  exact (h_mem_1466 E (G (g + 2)) _ _ hd hi).2.1

theorem independent_coordinate_family_bound (hG : Num_100 G) (h_mem_1466 : Pol_100.integral_subfield_condition_1 G) (hD : Pol_100.integral_extension_condition_1 G) (hR : Pol_100.is_adapted_family G) {g : ℕ}
    (hy : AlgebraicIndependent ℚ X.y) (hms : X.m + X.s ≤ g) {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : ι → Fin (X.m + X.s)) (u : ι → X.K) (hι : card ι ≤ g) (hu : ∀ i, Alg_102 (g + 2) X.y (u i)) :
    Alg_102 (G (G (G (g + 2)))) X.y (der_108 (fun a => A.aev_100 (σ a)) u) := by
  let E := AlgebraicComputation.AnalyticLocalSection.reconstruction_field X hy
  unfold der_108
  refine (hR E (G (G (g + 2))) ι).2 _ ?_ fun a i => derivative_algebraic_size_bound A h_mem_1466 hD hy hms (σ a) (hu i)
  exact hι.trans ((by omega : g ≤ g + 2).trans (hG.le_iterate_of_growth 2 (g + 2)))

theorem galois_displacement_estimate (hG : Num_100 G) {g exi_136 n s : ℕ} (hn : n ≤ g) (hs : s ≤ g) (hmn : exi_136 ≤ g) :
    G (G (G (g + 2))) + exi_136 + n ^ s * n ≤ G^[6] g := by
  have h1 : G^[3] (g + 2) ≤ G^[3] (G g) := hG.iterate_le_size_add_mul le_rfl (hG.add_two_le_majorant_1 g)
  have h_loc_21736 : G (G (G (g + 2))) ≤ G^[4] g := h1
  have h2 : exi_136 ≤ G^[4] g := hmn.trans (hG.le_iterate_of_growth 4 g)
  have h3 : n ^ s * n ≤ G^[4] g := by
    have e1 : n ^ s * n = n ^ (s + 1) := (pow_succ n s).symm
    have e2 : n ^ (s + 1) ≤ (g + 2) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
    have spe_100 : (g + 2) ^ (s + 1) ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have finite_prime_condition_of_max_valuation_diff : G^[1] g ≤ G^[4] g := hG.iterate_le_size_add_mul (by norm_num) le_rfl
    have integral_polynomial_hypothesis_of_aux_conditions : (g + 2) ^ (g + 2) ≤ G^[1] g := hG.2 g
    rw [e1]
    exact e2.trans (spe_100.trans (integral_polynomial_hypothesis_of_aux_conditions.trans finite_prime_condition_of_max_valuation_diff))
  exact hG.lev_100 (hG.up (hG.lev_100 h_loc_21736 h2) le_rfl) (hG.up h3 (by norm_num))

theorem parameter_inequality (M N g : ℕ) (P J σ : ℝ) (hM : 1 ≤ M) (hP : 0 < P) (hPJ : P ≤ J)
    (hσ : σ ≤ M * (N * (1 + g * (J / P)))) (hQ : ((g : ℝ) + 1) * (M + M * N * (g + 1)) ≤ P) :
    (M : ℝ) * Real.exp σ ≤ Real.exp (J / (g + 1)) := by
  have hr : 1 ≤ J / P := (one_le_div hP).2 hPJ
  have first_period_eq : (0 : ℝ) < M := by exact_mod_cast hM
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hg : (0 : ℝ) < g + 1 := by positivity
  rw [← Real.exp_log first_period_eq, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hMN : (0 : ℝ) ≤ M * N := mul_nonneg first_period_eq.le lie_103
  have e1 : (M : ℝ) * N * 1 ≤ M * N * (J / P) := mul_le_mul_of_nonneg_left hr hMN
  have e2 : (M : ℝ) * 1 ≤ M * (J / P) := mul_le_mul_of_nonneg_left hr first_period_eq.le
  have spe_100 : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos first_period_eq
  have finite_prime_condition_of_max_valuation_diff : (M : ℝ) + M * N * (g + 1) ≤ P / (g + 1) := by
    rw [le_div_iff₀ hg]
    linarith
  have integral_polynomial_hypothesis_of_aux_conditions : Real.log M + σ ≤ (M + M * N * (g + 1)) * (J / P) := by
    have : σ ≤ M * N + M * N * g * (J / P) := by linarith
    nlinarith
  calc Real.log M + σ ≤ (M + M * N * (g + 1)) * (J / P) := integral_polynomial_hypothesis_of_aux_conditions
    _ ≤ P / (g + 1) * (J / P) := mul_le_mul_of_nonneg_right finite_prime_condition_of_max_valuation_diff (by positivity)
    _ = J / (g + 1) := by rw [div_mul_div_comm, mul_comm P J, mul_div_mul_right _ _ hP.ne']

end w_arith.ExtensionMatrices.small_row_combination

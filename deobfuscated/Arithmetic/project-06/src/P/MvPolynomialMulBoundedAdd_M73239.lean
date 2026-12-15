import P.Count_M51156
import P.BombieriLangHeightConjectureHolds_M88644
import P.EffectiveFormBoundMono_M83746

noncomputable section
namespace w_arith.LogarithmicHeights_1
open MvPolynomial w_arith.V.EffectiveForm_1
open w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition (effective_form_bound_mono alg_111)

private theorem mv_polynomial_mul_bounded_add {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_int_const {σ : Type} {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : Bounded_1 g (C m : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 m hm

private theorem height_polynomial_bound_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : height_polynomial_bound g q) : height_polynomial_bound g' q :=
  ⟨hq.1.trans h, fun k => effective_form_bound_mono h (hq.2 k)⟩

private theorem height_bound_x_sub_constant {σ : Type} {n : ℕ} (hn : 1 ≤ n) {c : MvPolynomial σ ℤ} (hc : Bounded_1 n c) :
    height_polynomial_bound n (Polynomial.X - Polynomial.C c) := by
  refine ⟨by rw [Polynomial.natDegree_X_sub_C]; exact hn, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa [Bounded_1] using hc
  · simpa using bounded_int_const (σ := σ) (g := n) (m := 1) (by simp [Nat.one_le_two_pow])
  · have h0 : (Polynomial.X - Polynomial.C c : Polynomial (MvPolynomial σ ℤ)).coeff (k + 1 + 1) = 0 := by
      simp [Polynomial.coeff_X]
    rw [h0]
    simpa using bounded_int_const (σ := σ) (g := n) (m := 0) (by simp)

private theorem polynomial_relation_height_bound_1 (hM : Pol_100.mv_polynomial_relation_condition_2) (hC : Pol_100.polynomial_specialization_condition_50) {τ K : Type} [Field K]
    (y : τ → K) (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ)) (α β : K) (hV : V.Monic) (hW : W.Monic)
    (h_le_2148 : height_polynomial_bound n V) (h_le_6269 : height_polynomial_bound n W) (hα : V.eval₂ (aeval y).toRingHom α = 0)
    (hβ : W.eval₂ (aeval y).toRingHom β = 0) :
    (∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ height_polynomial_bound ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α + β) = 0) ∧
    ∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ height_polynomial_bound ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α * β) = 0 := by
  obtain ⟨N, S, P, hN, hSP, hS, hP⟩ := hM y n V W α β hV hW h_le_2148 h_le_6269 hα hβ
  have hle : (Fintype.card (Fin N) + 2 * n + 1) ^ 2 ≤ (n ^ 2 + 2 * n + 1) ^ 2 := by
    rw [Fintype.card_fin]; exact Nat.pow_le_pow_left (by omega) 2
  exact ⟨⟨S.charpoly, S.charpoly_monic, height_polynomial_bound_mono hle (hC S (2 * n) fun i j => (hSP i j).1), hS⟩,
    ⟨P.charpoly, P.charpoly_monic, height_polynomial_bound_mono hle (hC P (2 * n) fun i j => (hSP i j).2), hP⟩⟩

private theorem succ_le_pow_succ {B k x : ℕ} (hB : 2 ≤ B) (h : x ≤ B ^ k) : x + 1 ≤ B ^ (k + 1) := by
  have h1 : 1 ≤ B ^ k := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  nlinarith

private theorem quartic_succ_le_pow {B k k' m : ℕ} (hB : 2 ≤ B) (hm : m + 1 ≤ B ^ k) (hk : 4 * k + 1 ≤ k') :
    (m ^ 2 + 2 * m + 1) ^ 2 + 1 ≤ B ^ k' := by
  have e : (m ^ 2 + 2 * m + 1) ^ 2 = (m + 1) ^ 4 := by ring
  rw [e]
  have h4 : (m + 1) ^ 4 ≤ B ^ (4 * k) := by rw [pow_mul']; exact Nat.pow_le_pow_left hm 4
  exact (succ_le_pow_succ hB h4).trans (Nat.pow_le_pow_right (by omega) hk)

private theorem degree_cost_le_iterate {g n0 n1 power_growth_estimate_of_le_pow : ℕ} (h0 : n0 = g * g + 1) (h1 : n1 = (n0 ^ 2 + 2 * n0 + 1) ^ 2)
    (h2 : power_growth_estimate_of_le_pow = (n1 ^ 2 + 2 * n1 + 1) ^ 2) :
    1 ≤ n0 ∧ 2 * g ≤ n0 ∧ g + 1 ≤ n0 ∧ n0 ≤ n1 ∧ n1 ≤ power_growth_estimate_of_le_pow ∧ power_growth_estimate_of_le_pow ≤ (power_growth_estimate_of_le_pow + 2) ^ 2 ∧ (power_growth_estimate_of_le_pow + 2) ^ 2 ≤ (g + 2) ^ 200 := by
  have hB : 2 ≤ g + 2 := by omega
  have s0 : n0 + 1 ≤ (g + 2) ^ 2 := by rw [h0]; nlinarith
  have s1 : n1 + 1 ≤ (g + 2) ^ 9 := by rw [h1]; exact quartic_succ_le_pow hB s0 (by norm_num)
  have s2 : power_growth_estimate_of_le_pow + 1 ≤ (g + 2) ^ 37 := by rw [h2]; exact quartic_succ_le_pow hB s1 (by norm_num)
  have mul_vec_eq_zero_of_det_ne_zero : power_growth_estimate_of_le_pow + 2 ≤ (g + 2) ^ 38 := by have := succ_le_pow_succ hB s2; omega
  refine ⟨by omega, by rw [h0]; nlinarith, by rw [h0]; nlinarith, ?_, ?_,
    (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by norm_num) _), ?_⟩
  · rw [h1, show (n0 ^ 2 + 2 * n0 + 1) ^ 2 = (n0 + 1) ^ 4 by ring]
    exact (Nat.le_succ n0).trans (Nat.le_self_pow (by norm_num) _)
  · rw [h2, show (n1 ^ 2 + 2 * n1 + 1) ^ 2 = (n1 + 1) ^ 4 by ring]
    exact (Nat.le_succ n1).trans (Nat.le_self_pow (by norm_num) _)
  · calc (power_growth_estimate_of_le_pow + 2) ^ 2 ≤ ((g + 2) ^ 38) ^ 2 := Nat.pow_le_pow_left mul_vec_eq_zero_of_det_ne_zero 2
      _ = (g + 2) ^ 76 := by rw [← pow_mul]
      _ ≤ (g + 2) ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem arithmetic_polynomial_condition_86 : LogarithmicHeights_1.polynomial_height_condition_33 := by
  intro h_arg_12437 h_arg_11652 hC hM residue_coordinate_projection E g a b ha hb
  beta_reduce
  set n0 := g * g + 1 with form_nonneg_of_mem
  set n1 := (n0 ^ 2 + 2 * n0 + 1) ^ 2 with hn1
  set power_growth_estimate_of_le_pow := (n1 ^ 2 + 2 * n1 + 1) ^ 2 with hn2
  obtain ⟨h_le_1246, hg0, hg1, hei_103, h12, hT, hle_120⟩ := degree_cost_le_iterate form_nonneg_of_mem hn1 hn2
  generalize (g + 2) ^ 200 = top at hle_120 ⊢
  obtain ⟨hia, hy, hm⟩ := h_arg_12437 E.y g a
  replace hia := hia ha
  refine ⟨?_, ?_, alg_111 (by omega) hia.1, alg_111 (by omega) hia.2,
    fun i => alg_111 (by omega) (hy i), fun m hm' => alg_111 (by omega) (hm m hm')⟩
  all_goals
    obtain ⟨coeff_add_2, h_le_8770, hca, h_loc_21289, h_analytic_53, h_arg_4168, h_arg_1547⟩ := h_arg_11652 E g a ha
    obtain ⟨valuation_det_le_of_span, OrbitChartFamily, hcb, h_arg_11330, h_le_6269, h_arg_3258, h_arg_9370⟩ := h_arg_11652 E g b hb
    have h_loc_15547 : height_polynomial_bound n0 h_le_8770 := height_polynomial_bound_mono (by omega) h_arg_4168
    have h_loc_16260 : height_polynomial_bound n0 OrbitChartFamily := height_polynomial_bound_mono (by omega) h_arg_3258
    have hc : Bounded_1 power_growth_estimate_of_le_pow (coeff_add_2 * valuation_det_le_of_span) := effective_form_bound_mono (by omega) (mv_polynomial_mul_bounded_add hca hcb)
    have hc0 : aeval E.y (coeff_add_2 * valuation_det_le_of_span) ≠ 0 := by rw [map_mul]; exact mul_ne_zero h_loc_21289 h_arg_11330
  ·
    have scaled_root_bound : ∀ c : MvPolynomial E.τ ℤ, (Polynomial.X - Polynomial.C c).eval₂ (aeval E.y).toRingHom
        (aeval E.y c) = 0 := fun c => by simp
    obtain ⟨-, dedekind_valuation_condition_1, dedekind_valuation, h_arg_9831, h_arg_11058⟩ := polynomial_relation_height_bound_1 hM hC E.y n0 h_le_8770 _ _ _ h_analytic_53 (Polynomial.monic_X_sub_C valuation_det_le_of_span)
      h_loc_15547 (height_bound_x_sub_constant h_le_1246 (effective_form_bound_mono (by omega) hcb)) h_arg_1547 (scaled_root_bound valuation_det_le_of_span)
    obtain ⟨-, matrix_inv_and_det_derivative_formulas, double_le_scaled_pow, h_arg_3277, h_arg_7679⟩ := polynomial_relation_height_bound_1 hM hC E.y n0 OrbitChartFamily _ _ _ h_le_6269 (Polynomial.monic_X_sub_C coeff_add_2)
      h_loc_16260 (height_bound_x_sub_constant h_le_1246 (effective_form_bound_mono (by omega) hca)) h_arg_9370 (scaled_root_bound coeff_add_2)
    obtain ⟨⟨U, hU, h_mem_1589, h_loc_12974⟩, -⟩ := polynomial_relation_height_bound_1 hM hC E.y n1 dedekind_valuation_condition_1 matrix_inv_and_det_derivative_formulas _ _ dedekind_valuation double_le_scaled_pow h_arg_9831 h_arg_3277 h_arg_11058 h_arg_7679
    refine alg_111 hle_120 (residue_coordinate_projection E.y power_growth_estimate_of_le_pow (coeff_add_2 * valuation_det_le_of_span) U (a + b) hc hc0 hU h_mem_1589 ?_)
    rw [← h_loc_12974, map_mul]; ring_nf
  ·
    obtain ⟨-, U, hU, h_mem_1589, h_loc_12974⟩ := polynomial_relation_height_bound_1 hM hC E.y n0 h_le_8770 OrbitChartFamily _ _ h_analytic_53 h_le_6269 h_loc_15547 h_loc_16260 h_arg_1547 h_arg_9370
    refine alg_111 hle_120 (residue_coordinate_projection E.y power_growth_estimate_of_le_pow (coeff_add_2 * valuation_det_le_of_span) U (a * b) hc hc0 hU (height_polynomial_bound_mono h12 h_mem_1589) ?_)
    rw [← h_loc_12974, map_mul]; ring_nf

end w_arith.LogarithmicHeights_1

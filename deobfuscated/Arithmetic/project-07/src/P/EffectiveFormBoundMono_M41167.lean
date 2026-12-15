module
public import P.MvPolynomialRelationCondition_M70657

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

private def sum_nat_abs_coeff {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_norm_eq_sum_of_support_subset {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : sum_nat_abs_coeff P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [MvPolynomial.notMem_support_iff.mp ha]

private theorem polynomial_height_add_le_3 {σ : Type} (P Q : MvPolynomial σ ℤ) : sum_nat_abs_coeff (P + Q) ≤ sum_nat_abs_coeff P + sum_nat_abs_coeff Q := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset (P + Q) support_add, coeff_norm_eq_sum_of_support_subset P Finset.subset_union_left,
    coeff_norm_eq_sum_of_support_subset Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem polynomial_height_monomial_le {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : sum_nat_abs_coeff (monomial m c) ≤ c.natAbs := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset _ support_monomial_subset]
  simp [coeff_monomial]

private theorem polynomial_height_mul_le_2 {σ : Type} (P Q : MvPolynomial σ ℤ) : sum_nat_abs_coeff (P * Q) ≤ sum_nat_abs_coeff P * sum_nat_abs_coeff Q := by
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  have house_zero_2 : sum_nat_abs_coeff (0 : MvPolynomial σ ℤ) = 0 := by simp [sum_nat_abs_coeff]
  rw [hPQ]
  calc _ ≤ ∑ a ∈ P.support, sum_nat_abs_coeff (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        Finset.le_sum_of_subadditive sum_nat_abs_coeff house_zero_2.le polynomial_height_add_le_3 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (Finset.le_sum_of_subadditive sum_nat_abs_coeff house_zero_2.le polynomial_height_add_le_3 _ _).trans
          (Finset.sum_le_sum fun b _ => (polynomial_height_monomial_le _ _).trans (Int.natAbs_mul _ _).le)
    _ = sum_nat_abs_coeff P * sum_nat_abs_coeff Q := by rw [sum_nat_abs_coeff, sum_nat_abs_coeff, Finset.sum_mul_sum]

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem height_polynomial_bound_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : height_polynomial_bound g q) : height_polynomial_bound g' q :=
  ⟨hq.1.trans h, fun k => effective_form_bound_mono h (hq.2 k)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {g g' : ℕ} (h : g ≤ g') {x : K}
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

private theorem mv_polynomial_mul_bounded_add {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (polynomial_height_mul_le_2 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem bounded_int_const {σ : Type} {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : Bounded_1 g (C m : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C m).le.trans (Nat.zero_le _), ?_⟩
  change sum_nat_abs_coeff (C m : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [coeff_norm_eq_sum_of_support_subset _ (s := {0}) (by rw [C_apply]; exact support_monomial_subset), Finset.sum_singleton,
    coeff_zero_C]
  exact hm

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

private theorem polynomial_relation_height_bound_1 (hM : mv_polynomial_relation_condition_2) (hC : polynomial_specialization_condition_50) {τ K : Type} [Field K] (y : τ → K)
    (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ)) (α β : K) (hV : V.Monic) (hW : W.Monic) (h_le_2148 : height_polynomial_bound n V)
    (h_le_6269 : height_polynomial_bound n W) (hα : V.eval₂ (aeval y).toRingHom α = 0) (hβ : W.eval₂ (aeval y).toRingHom β = 0) :
    (∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ height_polynomial_bound ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α + β) = 0) ∧
    ∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ height_polynomial_bound ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α * β) = 0 := by
  obtain ⟨N, S, P, hN, hSP, hS, hP⟩ := hM y n V W α β hV hW h_le_2148 h_le_6269 hα hβ
  have hle : (Fintype.card (Fin N) + 2 * n + 1) ^ 2 ≤ (n ^ 2 + 2 * n + 1) ^ 2 := by
    rw [Fintype.card_fin]; exact Nat.pow_le_pow_left (by omega) 2
  exact ⟨⟨S.charpoly, S.charpoly_monic, height_polynomial_bound_mono hle (hC S (2 * n) fun i j => (hSP i j).1), hS⟩,
    ⟨P.charpoly, P.charpoly_monic, height_polynomial_bound_mono hle (hC P (2 * n) fun i j => (hSP i j).2), hP⟩⟩

private theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

private theorem le_iterate_of_prime_power_window_3 {G : ℕ → ℕ} (hG : Num_100 G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans ((Nat.le_add_right _ 2).trans (prime_power_window_bounds_1 hG _))

private theorem witt_level_representation_bound {G : ℕ → ℕ} (hG : Num_100 G) {m x : ℕ} (hm : m ≤ x) (hx : 2 ≤ x) :
    (m ^ 2 + 2 * m + 1) ^ 2 ≤ G x := by
  have h1 : (m ^ 2 + 2 * m + 1) ^ 2 = (m + 1) ^ 4 := by ring
  rw [h1]
  exact ((Nat.pow_le_pow_left (by omega : m + 1 ≤ x + 2) 4).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 x)

theorem homogeneous_polynomial_criterion_1 : matrix_polynomial_estimate_2 := by
  intro h_arg_12437 h_arg_11652 hC hM residue_coordinate_projection G G' hL E g a b ha hb
  have hG := hL.1
  set n0 := g * g + 1 with form_nonneg_of_mem
  set n1 := (n0 ^ 2 + 2 * n0 + 1) ^ 2 with hn1
  set power_growth_estimate_of_le_pow := (n1 ^ 2 + 2 * n1 + 1) ^ 2 with hn2
  have h_le_5384 : n0 ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    calc n0 ≤ (g + 2) ^ 2 := by rw [form_nonneg_of_mem]; nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_le_2511 : n1 ≤ G (G g) := witt_level_representation_bound hG h_le_5384 (by have := prime_power_window_bounds_1 hG g; omega)
  have h_le_6063 : power_growth_estimate_of_le_pow ≤ G (G (G g)) := witt_level_representation_bound hG h_le_2511 (by have := prime_power_window_bounds_1 hG (G g); omega)
  have hle_120 : (power_growth_estimate_of_le_pow + 2) ^ 2 ≤ G' g := by
    have h4 : (power_growth_estimate_of_le_pow + 2) ^ 2 ≤ G (G (G (G g))) := by
      have h3 := prime_power_window_bounds_1 hG (G (G g))
      exact ((Nat.pow_le_pow_left (by omega : power_growth_estimate_of_le_pow + 2 ≤ G (G (G g)) + 2) 2).trans
        (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 _)
    have h_loc_21002 : G (G (G (G g))) ≤ G^[99] g := by
      rw [show 99 = 95 + 4 from rfl, Function.iterate_add_apply]
      exact le_iterate_of_prime_power_window_3 hG 95 _
    exact h4.trans (h_loc_21002.trans (hL.2 g))
  have hg0 : 2 * g ≤ n0 := by rw [form_nonneg_of_mem]; nlinarith
  have hei_103 : n0 ≤ n1 := by rw [hn1]; nlinarith
  have h12 : n1 ≤ power_growth_estimate_of_le_pow := by rw [hn2]; nlinarith
  have hT : power_growth_estimate_of_le_pow ≤ (power_growth_estimate_of_le_pow + 2) ^ 2 := by nlinarith
  have h_le_1246 : 1 ≤ n0 := by omega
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

end w_arith.V.EffectiveForm_1.Pol_100

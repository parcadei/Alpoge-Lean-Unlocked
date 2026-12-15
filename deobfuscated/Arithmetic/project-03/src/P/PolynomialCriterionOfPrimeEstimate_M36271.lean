module
public import P.DyadicScaleBounds_M53251

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem polynomial_criterion_of_prime_estimate (hB : auxiliary_coefficient_condition) (hD : mvpoly_height_condition) (h2 : mvpoly_degree_condition) (hS : auxiliary_relation_change_of_residues) (hE : mvpoly_vanishing_condition) (h3 : mvpoly_independence_condition) : multivariate_degree_condition_29 := by
  intro a b δ Φ hΦ
  obtain ⟨D, hD0, h_loc_19869, hg⟩ := hB a b δ Φ hΦ
  refine ⟨D, hD0, h_loc_19869, ?_⟩
  intro ν hν p hp h_loc_2611 h_arg_11725 x hx
  have five_le_prime_1 : δ + 2 < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have hlo_168 : bivariate_degree_condition p a b Φ := hg p hp h_loc_2611 (by omega)
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, -, -, hr₁, hd₁, -, -, -, -, -⟩ := hD p a b δ Φ hΦ hlo_168 five_le_prime_1
  obtain ⟨Q, E, T, hT, hle_123, hiso, h_loc_3752, hind, eva_108⟩ := h2 p a b δ ν l₁ m₁ Φ x hΦ hlo_168 hν h_arg_11725 hr₁ hd₁ hx
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  refine ⟨exists_map_of_aeval_eq_zero_iff p a b Q, (E : ℝ) / p, ?_, hE p a b E Q hiso, eva_108, ?_⟩
  · rw [div_le_iff₀ hpos]
    linarith [mul_comm (p : ℝ) (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1)]
  · exact h3 p a b δ ν E T Φ Q hΦ hlo_168 hν h_arg_11725 hT hle_123 hiso
      (fun l m hr hd => hS p a b δ (p * ν) Φ l₁ m₁ l m Q hΦ hlo_168 five_le_prime_1 hr₁ hd₁ hr hd hind)

end w_arith.Roth_1.NaturalScalarFamilyCondition

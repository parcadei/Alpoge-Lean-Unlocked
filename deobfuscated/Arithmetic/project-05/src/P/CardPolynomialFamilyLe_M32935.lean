module
public import P.GrowthBoundComparison_M90486
public import P.ExistsLipschitzRemainder_M97994
public import P.ValuativeRankOneBounds_M52527
public import P.AevalCompRenameInr_M31476
public import P.FractionFieldImageMono_M64883

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.four_term_bounds
open w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.FactorialBounds

def diagonal_growth_bound_2 (b : ℕ) : ℕ := (3 * field_extension_bound b + 2) * (b + 1) ^ (b + 1) + 2 * field_extension_bound b + (b + 1) * b + 2 * b + 1

theorem Bounded_1.mono {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : Bounded_1 g P) (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem height_polynomial_bound.mono {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ} (h : height_polynomial_bound g q) (hg : g ≤ g') :
    height_polynomial_bound g' q :=
  ⟨h.1.trans hg, fun k => (h.2 k).mono hg⟩

theorem projective_coset_condition.mono {γ Φ B : Type} {s : ℕ} {𝓜 : ProjectiveImageCriterion γ s Φ B} {g g' : ℕ} (h : projective_coset_condition g 𝓜) (hg : g ≤ g') :
    projective_coset_condition g' 𝓜 :=
  ⟨h.1.mono hg, h.2.1.mono hg, fun f => (h.2.2.1 f).mono hg, fun f => (h.2.2.2.1 f).mono hg,
    fun β => (h.2.2.2.2 β).mono hg⟩

theorem card_polynomial_family_le_2 (Φ B : Type) [Fintype Φ] [Fintype B] {s b N : ℕ} (hs : s ≤ b) (hΦ : Fintype.card Φ ≤ N)
    (hB : Fintype.card B ≤ N) : Fintype.card (polynomial_family_space Φ B s b) ≤ (3 * N + 2) * (b + 1) ^ (b + 1) := by
  have hp : (b + 1) ^ (s + 1) ≤ (b + 1) ^ (b + 1) := Nat.pow_le_pow_right b.succ_pos (Nat.succ_le_succ hs)
  have hc : Fintype.card (polynomial_family_space Φ B s b) = (2 + Fintype.card Φ * 2 + Fintype.card B) * (b + 1) ^ (s + 1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_option]
    ring
  rw [hc]
  exact Nat.mul_le_mul (by omega) hp

theorem diagonal_growth_estimate : size_function_condition diagonal_growth_bound_2 := by
  intro exists_integral_lift_of_integer intertwining_operator_comparison hV d G h_loc_213 s S 𝓜 X b m J t L _ _ _ ϑ w β τ βi hs module_condition_of_valuation_and_aut hdb hX eval2_smul_of_is_homogeneous blo_104 hat ht hw hsum
  obtain ⟨𝒢, -, noe_100, cover⟩ := finite_index_polynomial_bound (frame_family_type d s S) S s b
  obtain ⟨𝓖, h_arg_13275, c, commuting_matrix_polynomial_relation, hc⟩ := cover X 𝓜 eval2_smul_of_is_homogeneous
  have qua_113 : s ≤ b := module_condition_of_valuation_and_aut.trans hdb
  have hΦ : Fintype.card (frame_family_type d s S) ≤ field_extension_bound b := card_frame_family_le hdb qua_113 S
  have hB : Fintype.card S ≤ field_extension_bound b :=
    (Fintype.card_le_of_injective (fun β' : S => (frame_component β' 0 : frame_family_type d s S))
      fun _ _ h => by simpa [frame_component] using h).trans hΦ
  have hγ := card_polynomial_family_le_2 (frame_family_type d s S) S qua_113 hΦ hB
  have h₁ : (s + 1) * b ≤ (b + 1) * b := Nat.mul_le_mul_right b (Nat.succ_le_succ qua_113)
  have h₂ : (b + 1) * b = b ^ 2 + b := by ring
  have h₃ : (3 * field_extension_bound b + 2) * (b + 1) ^ (b + 1) + 2 * field_extension_bound b + (b + 1) * b + 2 * b + 1 = diagonal_growth_bound_2 b := rfl
  generalize (3 * field_extension_bound b + 2) * (b + 1) ^ (b + 1) = A at hγ h₃
  have h₄ : (s + 1) * b + 1 ≤ diagonal_growth_bound_2 b := by linarith [Nat.zero_le A, Nat.zero_le (field_extension_bound b)]
  have h₅ : b ^ 2 + 1 ≤ diagonal_growth_bound_2 b := by linarith [Nat.zero_le A, Nat.zero_le (field_extension_bound b)]
  have h_loc_14065 := hV _ _ _ s 𝓖 b (diagonal_growth_bound_2 b) m hs (hs.trans_le qua_113) (by linarith [Nat.zero_le ((b + 1) * b)])
    ((noe_100 𝓖 h_arg_13275).mono h₄)
  have hN : 2 * (intertwining_operator_comparison (diagonal_growth_bound_2 b) m + intertwining_operator_comparison (diagonal_growth_bound_2 b) m * b ^ 2) ≤ 2 * comparison_size_bound diagonal_growth_bound_2 intertwining_operator_comparison b m :=
    Nat.mul_le_mul_left 2 <|
      calc intertwining_operator_comparison (diagonal_growth_bound_2 b) m + intertwining_operator_comparison (diagonal_growth_bound_2 b) m * b ^ 2 = intertwining_operator_comparison (diagonal_growth_bound_2 b) m * (b ^ 2 + 1) := by ring
        _ ≤ (intertwining_operator_comparison (diagonal_growth_bound_2 b) m + 1) * diagonal_growth_bound_2 b := Nat.mul_le_mul (Nat.le_succ _) h₅
  obtain ⟨H, H0, finite_place_sum, lattice_hermite_polynomial⟩ := ProjectiveHeight.galois_coefficient_estimate number_field_algebra_condition_1 commuting_matrix_polynomial_relation hc hX h_loc_14065 hN blo_104 hat ht hw hsum
  exact ⟨H, H0, ⟨finite_place_sum.1.trans (h_loc_213 b), finite_place_sum.2⟩, lattice_hermite_polynomial⟩

end w_arith.exists_symplectic_action_with_shift.four_term_bounds

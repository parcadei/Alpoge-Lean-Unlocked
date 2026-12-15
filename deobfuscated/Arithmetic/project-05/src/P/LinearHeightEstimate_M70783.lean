module
public import P.AuxiliaryCondition_M10469
public import P.TwoPowLeExp_M29036

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc
open Polynomial w_arith.exists_symplectic_action_with_shift.Core PolynomialEmbeddingBounds

def linear_height_polynomial_bound (δ k₂ c : ℕ) : ℕ := 40 * (c + 2) * (δ + 1) ^ 2 + 4 * k₂ + 8

section
variable {L η ζ A : Type} {E : ζ → Type} [Field L] [NumberField L] [Fintype η] [Fintype ζ] [Fintype A]
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] {𝒞 : PolynomialListBounds ℚ η ζ} (S : 𝒞.WeightFiltrationSplitting (algebraMap ℚ L) A E) (a₀ : A)
  (τ : L →+* ℂ)

def PolynomialListBounds.WeightFiltrationSplitting.algebraic_element_condition_1 (a : A) : Prop := τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀))

def PolynomialListBounds.WeightFiltrationSplitting.admissible_fiber_element (i : ζ) (σ : E i) : Prop :=
  τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨ τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀)))

theorem PolynomialListBounds.WeightFiltrationSplitting.section_coordinate_condition_1 {a : A} (ha : S.algebraic_element_condition_1 a₀ τ a) (i : ζ) : S.admissible_fiber_element a₀ τ i (S.s i a) := by
  have h1 := S.exists_rational_intertwiner_of_weight_vanishing i a
  have h2 := S.exists_rational_intertwiner_of_weight_vanishing i a₀
  rw [← aeval_def] at h1 h2
  unfold PolynomialListBounds.WeightFiltrationSplitting.admissible_fiber_element
  rw [← h1, ← h2]
  exact aeval_eq_or_conj τ _ ha

theorem PolynomialListBounds.WeightFiltrationSplitting.finite_family_height_estimate_1 {δ k₁ k₂ c : ℕ} {B h NE : ℝ} (hB : 0 ≤ B) (hh : 0 ≤ h)
    (hA : Fintype.card A ≤ δ) (hE : ∀ i, Fintype.card (E i) ≤ δ) (hc : Fintype.card η + Fintype.card ζ ≤ c)
    (hD : 𝒞.D ≠ 0) (h_loc_24907 : 2 * B + 2 * δ + 2 ≤ NE)
    (hbe : ∀ a, ‖τ (aeval (S.Θ a) 𝒞.be / (𝒞.D : L))‖ ≤ Real.exp B)
    (hy : ∀ j a, ‖τ (aeval (S.Θ a) (𝒞.y j) / (𝒞.D : L))‖ ≤ Real.exp B)
    (hz : ∀ i σ, ‖τ (aeval (S.ρ i σ) (𝒞.adjoint_conjugate_bracket_coordinates i) / (𝒞.D : L))‖ ≤ Real.exp B)
    (hy0 : ∀ j, ‖τ (aeval (S.Θ a₀) (𝒞.y j) / (𝒞.D : L))‖ ≤ Real.exp h)
    (h_loc_8439 : ∀ i, ‖τ (aeval (S.ρ i (S.s i a₀)) (𝒞.adjoint_conjugate_bracket_coordinates i) / (𝒞.D : L))‖ ≤ Real.exp h)
    {θ e' : ζ → ℚ[X]} {e : ℚ[X]} {β : ℚ}
    (hβ : ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖ ≤ β)
    (h_le_7586 : Real.exp (-B) ≤ ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖)
    (h_loc_3150 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (θ i))‖ ≤ δ + 1)
    (h_le_3478 : ∀ i σ σ', σ ≠ σ' → 1 / 3 ≤ ‖τ (aeval (S.ρ i σ) (θ i)) - τ (aeval (S.ρ i σ') (θ i))‖)
    (h_le_6726 : ∀ i σ, Real.exp (-B - 2) ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖)
    (h_le_8554 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ 2)
    (h_le_2214 : ∀ i σ, S.admissible_fiber_element a₀ τ i σ → 1 / 2 ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖)
    (h_le_441 : ∀ i σ, ¬ S.admissible_fiber_element a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ Real.exp (-B))
    (h_le_934 : ∀ a, S.algebraic_element_condition_1 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ 2)
    (h_le_5952 : ∀ a, ¬ S.algebraic_element_condition_1 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ Real.exp (-NE))
    (hsum : 1 / 2 ≤ ‖τ (∑ a, aeval (S.Θ a) e ^ k₂)‖)
    (T : RootEnumerationCertificate L η ζ A E) (hT : (S.filtration_polynomial_data θ e' e 1 β).AuxiliarySizeBounds T) (h_loc_852 : T.AffineRelationSystem k₁ k₂) :
    ∀ t ∈ T.filtered_piece_le_homogeneous_image, ‖τ t‖ ≤ (2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3)) ^ ((3 * c + 5) * (δ + 1)) := by
  obtain ⟨hs, hvp, h_mem_2083, hi, ha⟩ := hT
  dsimp only [PolynomialListBounds.WeightFiltrationSplitting.filtration_polynomial_data, PolynomialListBounds.filtration_polynomial_data] at hs hvp h_mem_2083 hi ha
  rw [map_one] at hvp
  obtain ⟨h_arg_5290, h_arg_12888, h_loc_4157⟩ := h_loc_852
  have hD' : (𝒞.D : L) ≠ 0 := by exact_mod_cast hD
  have h_loc_9691 : algebraMap ℚ L 𝒞.D = (𝒞.D : L) := eq_ratCast _ _
  have h_loc_12524 : ∀ i σ, T.exists_rational_intertwiner_of_weight_vanishing i σ = aeval (S.ρ i σ) (θ i) := fun i σ => by rw [(hi i σ).1, aeval_def]
  have h_loc_4457 : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => by rw [(hi i σ).2.1, aeval_def]
  have h_loc_16434 : ∀ i σ, T.z i σ = aeval (S.ρ i σ) (𝒞.adjoint_conjugate_bracket_coordinates i) / (𝒞.D : L) := fun i σ => by
    rw [eq_div_iff hD', mul_comm, ← h_loc_9691, (hi i σ).2.2, aeval_def]
  have h_loc_6409 : ∀ a, T.f670928 a = aeval (S.Θ a) e := fun a => by rw [(ha a).1, aeval_def]
  have h_loc_14300 : ∀ a, T.be a = aeval (S.Θ a) 𝒞.be / (𝒞.D : L) := fun a => by
    rw [eq_div_iff hD', mul_comm, ← h_loc_9691, (ha a).2.1, aeval_def]
  have hyT : ∀ j a, T.y j a = aeval (S.Θ a) (𝒞.y j) / (𝒞.D : L) := fun j a => by
    rw [eq_div_iff hD', mul_comm, ← h_loc_9691, (ha a).2.2 j, aeval_def]
  have prime_bound_le : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have h3 : (1 : ℝ) ≤ 3 ^ δ := one_le_pow₀ (by norm_num)
  have h_loc_12920 : (3 : ℝ) ^ δ ≤ Real.exp (2 * δ) := three_pow_le_exp_twice δ
  have h_le_1512 : (δ : ℝ) + 1 ≤ 3 ^ δ := succ_le_three_pow δ
  have h_loc_13119 : 1 ≤ Real.exp h := Real.one_le_exp hh
  have h_loc_9518 : 1 ≤ Real.exp B := Real.one_le_exp hB
  have h_loc_4200 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have h_loc_20404 : Real.exp B * Real.exp (-B) = 1 := by rw [← Real.exp_add]; simp
  have height_cons_one_le_sum : 0 < ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖ := (Real.exp_pos _).trans_le h_le_7586
  have h_lt_1188 : (0 : ℝ) < β := height_cons_one_le_sum.trans_le hβ
  have hg' : ∀ i σ, (1 / 3 : ℝ) ^ δ ≤ ‖τ (T.g' i σ)‖ := by
    intro i σ
    unfold RootEnumerationCertificate.g'
    rw [map_prod, norm_prod]
    calc (1 / 3 : ℝ) ^ δ ≤ (1 / 3) ^ (Finset.univ.erase σ).card :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num)
            ((Finset.card_erase_le).trans (by rw [Finset.card_univ]; exact hE i))
      _ = ∏ h_arg_9762 ∈ Finset.univ.erase σ, (1 / 3 : ℝ) := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun σ' hσ' => by
          rw [map_sub, h_loc_12524, h_loc_12524]; exact h_le_3478 i σ σ' (Finset.ne_of_mem_erase hσ').symm
  have h_lt_723 : (0 : ℝ) < (1 / 3) ^ δ := by positivity
  have h_loc_4575 : 1 / (1 / 3 : ℝ) ^ δ = 3 ^ δ := by rw [one_div_pow, one_div_one_div]
  have hia : ∀ i a, ‖τ (T.ia i a)‖ ≤ 3 ^ δ := fun i a => by
    rw [← h_loc_4575]; exact norm_le_reciprocal_of_mul_eq_one τ h_lt_723 (by rw [(h_arg_5290 i a).1, hvp]) (hg' i (T.s i a))
  have hib : ∀ i a, ‖τ (T.ib i a)‖ ≤ 3 ^ δ * Real.exp (B + 2) := by
    intro i a
    have hei_109 : Real.exp (-B - 2) * (1 / 3) ^ δ ≤ ‖τ (T.ep' i (T.s i a) * T.g' i (T.s i a))‖ := by
      rw [map_mul, norm_mul, h_loc_4457]
      exact mul_le_mul (h_le_6726 _ _) (hg' _ _) h_lt_723.le (norm_nonneg _)
    refine (norm_le_reciprocal_of_mul_eq_one τ (by positivity) (by rw [(h_arg_5290 i a).2, hvp]) hei_109).trans (le_of_eq ?_)
    rw [show -B - 2 = -(B + 2) by ring, Real.exp_neg, one_div_pow]
    field_simp <;> ring
  have h_le_8311 : ∀ i a, S.algebraic_element_condition_1 a₀ τ a → ‖τ (T.ib i a)‖ ≤ 2 * 3 ^ δ := by
    intro i a hb
    have hei_109 : 1 / 2 * (1 / 3) ^ δ ≤ ‖τ (T.ep' i (T.s i a) * T.g' i (T.s i a))‖ := by
      rw [map_mul, norm_mul, h_loc_4457, hs]
      exact mul_le_mul (h_le_2214 _ _ (S.section_coordinate_condition_1 a₀ τ hb i)) (by rw [← hs]; exact hg' _ _) h_lt_723.le
        (norm_nonneg _)
    refine (norm_le_reciprocal_of_mul_eq_one τ (by positivity) (by rw [(h_arg_5290 i a).2, hvp]) hei_109).trans (le_of_eq ?_)
    rw [one_div_pow]
    field_simp <;> ring
  have h_loc_21909 : ‖τ T.integral_field_realization_norm_of_coords‖ ≤ 2 := by
    have h := norm_le_reciprocal_of_mul_eq_one τ (by norm_num : (0 : ℝ) < 1 / 2) (by rw [h_loc_4157, hvp])
      (by simp only [h_loc_6409]; exact hsum)
    norm_num at h; exact h
  have h_loc_15369 : ‖τ T.β‖ = β := by
    rw [h_mem_2083, eq_ratCast, map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_of_nonneg h_lt_1188.le]
  have h_loc_10071 : ∀ a, ‖τ (T.le_pow_of_exponent_le a)‖ * β = ‖τ (T.be a)‖ := by
    intro a
    have h := congrArg (fun x => ‖τ x‖) (h_arg_12888 a)
    simp only [hvp, one_pow, mul_one, map_mul, norm_mul, h_loc_15369] at h
    exact h
  have h_le_1565 : ∀ a, ‖τ (T.le_pow_of_exponent_le a)‖ ≤ Real.exp (2 * B) := by
    intro a
    have h1 := h_loc_10071 a
    rw [h_loc_14300] at h1
    have h2 := hbe a
    have tan_101 := norm_nonneg (τ (T.le_pow_of_exponent_le a))
    have : ‖τ (T.le_pow_of_exponent_le a)‖ * Real.exp (-B) ≤ Real.exp B :=
      (mul_le_mul_of_nonneg_left (h_le_7586.trans hβ) tan_101).trans (h1.le.trans h2)
    rw [show 2 * B = B + B by ring, Real.exp_add]
    calc ‖τ (T.le_pow_of_exponent_le a)‖ = ‖τ (T.le_pow_of_exponent_le a)‖ * Real.exp (-B) * Real.exp B := by
          rw [mul_assoc, mul_comm (Real.exp (-B)), h_loc_20404, mul_one]
      _ ≤ Real.exp B * Real.exp B := mul_le_mul_of_nonneg_right this (Real.exp_pos B).le
  have h_le_6362 : ∀ a, S.algebraic_element_condition_1 a₀ τ a → ‖τ (T.le_pow_of_exponent_le a)‖ ≤ 1 := by
    intro a hb
    have h1 := h_loc_10071 a
    rw [h_loc_14300, norm_aeval_div_eq_of_conj τ _ _ hb] at h1
    exact le_of_mul_le_mul_right (by linarith : ‖τ (T.le_pow_of_exponent_le a)‖ * β ≤ 1 * β) h_lt_1188
  set G := Real.exp (h + 2 * δ + 3) with hG
  have h_loc_10555 : G = Real.exp h * Real.exp (2 * δ) * Real.exp 3 := by rw [hG, ← Real.exp_add, ← Real.exp_add]
  have double_block_equiv_1 : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by positivity)
  have continuous_matrix_eq : 4 * 3 ^ δ * Real.exp h ≤ G := by
    rw [h_loc_10555]
    have h_loc_24111 : 4 * 3 ^ δ ≤ Real.exp 3 * Real.exp (2 * δ) := mul_le_mul h_loc_4200 h_loc_12920 (by positivity) (by positivity)
    calc 4 * 3 ^ δ * Real.exp h ≤ Real.exp 3 * Real.exp (2 * δ) * Real.exp h :=
          mul_le_mul_of_nonneg_right h_loc_24111 (Real.exp_pos h).le
      _ = Real.exp h * Real.exp (2 * δ) * Real.exp 3 := by ring
  have lift_compatibility_1 : (3 : ℝ) ^ δ ≤ G := by
    have : (3 : ℝ) ^ δ * 1 ≤ 3 ^ δ * (4 * Real.exp h) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have differential_eq : 2 * Real.exp h ≤ G := by
    have : 2 * Real.exp h ≤ 4 * 3 ^ δ * Real.exp h := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos h).le
    linarith
  have h_loc_361 : (2 : ℝ) ≤ G := by linarith
  have h_loc_7969 : ∀ j a, ‖τ (T.analytic_jet_coordinates j a)‖ ≤ G := by
    intro j a
    obtain ⟨w, hw, hw'⟩ := T.exists_jet_coordinate_witness j a
    rw [hw, map_mul, norm_mul, h_loc_6409]
    by_cases hb : S.algebraic_element_condition_1 a₀ τ a
    · have h_loc_1336 : 2 * 3 ^ δ ≤ 2 * 3 ^ δ * Real.exp h := le_mul_of_one_le_right (by positivity) h_loc_13119
      have h_le_4577 : Real.exp h ≤ 2 * 3 ^ δ * Real.exp h :=
        le_mul_of_one_le_left (Real.exp_pos h).le (by linarith)
      have hwb : ‖τ w‖ ≤ 2 * 3 ^ δ * Real.exp h := by
        rcases hw' with rfl | rfl | rfl | ⟨l, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
        · rw [map_one, norm_one]; linarith
        · rw [hvp, map_one, norm_one]; linarith
        · linarith [h_le_6362 a hb]
        · rw [hyT, norm_aeval_div_eq_of_conj τ _ _ hb]; linarith [hy0 l]
        · rw [h_loc_12524]; linarith [h_loc_3150 i (T.s i a)]
        · linarith [hia i a]
        · linarith [h_le_8311 i a hb]
      have he := h_le_934 a hb
      calc ‖τ (aeval (S.Θ a) e)‖ * ‖τ w‖ ≤ 2 * (2 * 3 ^ δ * Real.exp h) :=
            mul_le_mul he hwb (norm_nonneg _) (by norm_num)
        _ ≤ G := by linarith
    · have hwb : ‖τ w‖ ≤ 3 ^ δ * Real.exp (2 * B + 2) := by
        have hx : Real.exp B ≤ Real.exp (2 * B + 2) := Real.exp_le_exp.mpr (by linarith)
        have hx2 : Real.exp (2 * B) ≤ Real.exp (2 * B + 2) := Real.exp_le_exp.mpr (by linarith)
        have hx3 : Real.exp (B + 2) ≤ Real.exp (2 * B + 2) := Real.exp_le_exp.mpr (by linarith)
        have hx1 : 1 ≤ Real.exp (2 * B + 2) := Real.one_le_exp (by linarith)
        have hK1 : (3 : ℝ) ^ δ ≤ 3 ^ δ * Real.exp (2 * B + 2) := le_mul_of_one_le_right (by positivity) hx1
        have hKx : Real.exp (2 * B + 2) ≤ 3 ^ δ * Real.exp (2 * B + 2) :=
          le_mul_of_one_le_left (Real.exp_pos _).le h3
        have h_le_5319 : 3 ^ δ * Real.exp (B + 2) ≤ 3 ^ δ * Real.exp (2 * B + 2) :=
          mul_le_mul_of_nonneg_left hx3 (by positivity)
        rcases hw' with rfl | rfl | rfl | ⟨l, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
        · rw [map_one, norm_one]; linarith
        · rw [hvp, map_one, norm_one]; linarith
        · linarith [h_le_1565 a]
        · rw [hyT]; linarith [hy l a]
        · rw [h_loc_12524]; linarith [h_loc_3150 i (T.s i a)]
        · linarith [hia i a]
        · linarith [hib i a]
      have he := h_le_5952 a hb
      have eval2_smul_of_is_homogeneous : Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2)) ≤ 1 := by
        calc Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2))
            ≤ Real.exp (-NE) * (Real.exp (2 * δ) * Real.exp (2 * B + 2)) := by gcongr
          _ = Real.exp (-NE + 2 * δ + (2 * B + 2)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc ‖τ (aeval (S.Θ a) e)‖ * ‖τ w‖ ≤ Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2)) :=
            mul_le_mul he hwb (norm_nonneg _) (by positivity)
        _ ≤ G := eval2_smul_of_is_homogeneous.trans (by linarith)
  have h_le_2618 : ∀ i σ, ‖τ (T.exists_rational_intertwiner_of_weight_vanishing i σ)‖ ≤ G := fun i σ => by rw [h_loc_12524]; linarith [h_loc_3150 i σ]
  have h_le_3815 : ∀ i σ, ‖τ (T.ep' i σ)‖ ≤ G := fun i σ => by rw [h_loc_4457]; linarith [h_le_8554 i σ]
  have h_le_3438 : ∀ i σ, ‖τ (T.ep' i σ * T.z i σ)‖ ≤ G := by
    intro i σ
    rw [map_mul, norm_mul, h_loc_4457, h_loc_16434]
    by_cases hb : S.admissible_fiber_element a₀ τ i σ
    · rw [norm_aeval_div_eq_of_conj τ _ _ hb]
      calc _ ≤ 2 * Real.exp h := mul_le_mul (h_le_8554 i σ) (h_loc_8439 i) (norm_nonneg _) (by norm_num)
        _ ≤ G := differential_eq
    · calc _ ≤ Real.exp (-B) * Real.exp B := mul_le_mul (h_le_441 i σ hb) (hz i σ) (norm_nonneg _) (by positivity)
        _ ≤ G := by rw [mul_comm, h_loc_20404]; linarith
  have h_le_4093 : ‖τ T.integral_field_realization_norm_of_coords‖ ≤ G := by linarith
  exact T.jet_enumeration_bound τ δ c G (by linarith) hA hE hc h_loc_7969 h_le_2618 h_le_3815 h_le_3438 h_le_4093

end

namespace PolynomialEmbeddingBounds

theorem linear_bound_le_polynomial_constant (δ k₂ c : ℕ) : (38 * δ + 4 * k₂ + 8 : ℝ) ≤ linear_height_polynomial_bound δ k₂ c := by
  unfold linear_height_polynomial_bound
  push_cast
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  nlinarith [mul_nonneg hc (mul_nonneg hd hd), mul_nonneg hc hd, mul_nonneg hd hd]

theorem linear_height_estimate_1 {δ k₂ c : ℕ} {B X n : ℝ} (hB : 0 ≤ B) (hX : X ≤ 2 * B + 2 * δ + 2 * k₂ + 2)
    (form_nonneg_of_mem : 0 ≤ n) (hn : n ≤ δ) : 2 * (X + 6 * n * (B + 2)) ≤ linear_height_polynomial_bound δ k₂ c * (B + 1) := by
  have hC := linear_bound_le_polynomial_constant δ k₂ c
  have h1 : n * B ≤ δ * B := mul_le_mul_of_nonneg_right hn hB
  have h2 : (38 * δ + 4 * k₂ + 8 : ℝ) * (B + 1) ≤ linear_height_polynomial_bound δ k₂ c * (B + 1) :=
    mul_le_mul_of_nonneg_right hC (by linarith)
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hk : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  nlinarith [mul_nonneg hd hB, mul_nonneg hk hB]

theorem exponential_height_factor_bound (δ k₂ c : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3)) ^ ((3 * c + 5) * (δ + 1)) ≤
      Real.exp (linear_height_polynomial_bound δ k₂ c * (h + 1)) := by
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hk : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  have h2 : 2 * ((δ : ℝ) + 1) ≤ Real.exp (δ + 1) := by
    have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) δ
    norm_num at h1
    have := two_pow_le_exp (δ + 1)
    push_cast at this
    rw [pow_succ] at this
    linarith
  have hbase : 2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3) ≤ Real.exp (h + 3 * δ + 4) := by
    calc _ ≤ Real.exp (δ + 1) * Real.exp (h + 2 * δ + 3) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (h + 3 * δ + 4) := by rw [← Real.exp_add]; congr 1; ring
  have h_le_66 : ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) ≤ linear_height_polynomial_bound δ k₂ c := by
    unfold linear_height_polynomial_bound
    push_cast
    nlinarith [mul_nonneg hc (mul_nonneg hd hd), mul_nonneg hc hd, mul_nonneg hd hd]
  have hm0 : (0 : ℝ) ≤ (3 * c + 5) * (δ + 1) := by positivity
  have hm1 : ((3 * c + 5 : ℝ) * (δ + 1)) ≤ ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) :=
    le_mul_of_one_le_right hm0 (by linarith)
  have e1 : ((3 * c + 5 : ℝ) * (δ + 1)) * h ≤ ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) * h :=
    mul_le_mul_of_nonneg_right hm1 hh
  have e2 : ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) * h ≤ linear_height_polynomial_bound δ k₂ c * h :=
    mul_le_mul_of_nonneg_right h_le_66 hh
  calc _ ≤ Real.exp (h + 3 * δ + 4) ^ ((3 * c + 5) * (δ + 1)) := pow_le_pow_left₀ (by positivity) hbase _
    _ = Real.exp ((((3 * c + 5) * (δ + 1) : ℕ) : ℝ) * (h + 3 * δ + 4)) := by rw [← Real.exp_nat_mul]
    _ ≤ _ := by
        rw [Real.exp_le_exp]
        push_cast
        nlinarith

end PolynomialEmbeddingBounds

theorem galois_family_bound (h_le_1577 : dedekind_ideal_condition_3) (δ k₁ k₂ c : ℕ) (hk : 0 < k₂) :
    ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : PolynomialListBounds ℚ η ζ)
    (S : 𝒞.WeightFiltrationSplitting (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.adjoint_conjugate_bracket_coordinates i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.adjoint_conjugate_bracket_coordinates i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, projective_point_field_condition δ ((linear_height_polynomial_bound δ k₂ c : ℕ) * (B + 1)) θ e' e vp β ∧ (S.filtration_polynomial_data θ e' e vp β).GeneralPosition_1 k₂ ∧
      (∀ T, (S.filtration_polynomial_data θ e' e vp β).AuxiliarySizeBounds T → T.AffineRelationSystem k₁ k₂ → ∀ t ∈ T.filtered_piece_le_homogeneous_image, ‖τ t‖ ≤ Real.exp ((linear_height_polynomial_bound δ k₂ c : ℕ) * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀) := by
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ τ B h hA hE hc hD hB hh v hΘ hρ h_loc_7519 hy0 h_loc_8439
  classical
  simp only [v] at hΘ hρ h_loc_7519 hy0 h_loc_8439 ⊢
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h_loc_12920 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h_le_3087 : Real.exp (-2) ≤ 1 / 3 := by
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h_loc_12920
  have h_ne_zero_894 : ∀ i, (1 : ℝ) ≤ Fintype.card (E i) := fun i => by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨S.s i a₀⟩
  have h_ne_zero_421 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨a₀⟩
  have h_loc_16667 : ∀ i, (Fintype.card (E i) : ℝ) ≤ δ := fun i => by exact_mod_cast hE i
  have h_loc_14764 : (Fintype.card A : ℝ) ≤ δ := by exact_mod_cast hA
  have prime_bound_le : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  have h_exists_71 : ∀ i, ∃ b : ℚ[X], b.degree < Fintype.card (E i) ∧ HeightAxioms b (2 + 6 * Fintype.card (E i) * (B + 2)) ∧
      ∀ σ, ‖τ (aeval (S.ρ i σ) b) - complex_family_polynomial_value (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))‖ ≤ Real.exp (-2) := fun i =>
    equivariant_filtration_estimate h_le_1577 (root_filtration_family (𝒞.prime_ideal_matrix_lift i) (S.ρ i) (S.inj.2 i) (S.weighted_monomial_mem.2 i) (S.s i a₀)) τ B 2
      (complex_family_polynomial_value fun σ => τ (S.ρ i σ)) hB (by norm_num) (separating_map_conj _)
      (exists_conjugate_root τ (𝒞.prime_ideal_matrix_lift i) (S.ρ i) (S.weighted_monomial_mem.2 i))
      (fun σ => ⟨(hρ i σ).1, (norm_rank_code_le_card (fun σ => τ (S.ρ i σ)) σ).trans (by linarith [h_ne_zero_894 i])⟩)
      (fun σ σ' eva_108 => (hρ i σ).2.2 σ' (Ne.symm eva_108))
  choose θ h_loc_16167 h_arg_12663 h_arg_13334 using h_exists_71
  have hr1 : |Real.exp (-B - 1)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith)
  have h_exists_117 : ∀ i, ∃ b : ℚ[X], b.degree < Fintype.card (E i) ∧
      HeightAxioms b ((B + 2) + 6 * Fintype.card (E i) * (B + 2)) ∧
      ∀ σ, ‖τ (aeval (S.ρ i σ) b) - complex_auxiliary_function_2 (τ (S.ρ i (S.s i a₀))) 1 (Real.exp (-B - 1)) (τ (S.ρ i σ))‖ ≤
        Real.exp (-(B + 2)) := fun i =>
    equivariant_filtration_estimate h_le_1577 (root_filtration_family (𝒞.prime_ideal_matrix_lift i) (S.ρ i) (S.inj.2 i) (S.weighted_monomial_mem.2 i) (S.s i a₀)) τ B (B + 2)
      (complex_auxiliary_function_2 (τ (S.ρ i (S.s i a₀))) 1 (Real.exp (-B - 1))) hB (by linarith) (auxiliary_function_conj _ _ _)
      (exists_conjugate_root τ (𝒞.prime_ideal_matrix_lift i) (S.ρ i) (S.weighted_monomial_mem.2 i))
      (fun σ => ⟨(hρ i σ).1, (norm_auxiliary_function_le_one _ (by simp) hr1 _).trans (by linarith [h_ne_zero_894 i])⟩)
      (fun σ σ' eva_108 => (hρ i σ).2.2 σ' (Ne.symm eva_108))
  choose e' h_arg_4107 h_arg_13875 h_arg_1693 using h_exists_117
  obtain ⟨NE, h_loc_24907⟩ : ∃ x : ℝ, x = 2 * B + 2 * δ + 2 * k₂ + 2 := ⟨_, rfl⟩
  obtain ⟨e, h_arg_10004, h_arg_5230, h_arg_10387⟩ : ∃ b : ℚ[X], b.degree < Fintype.card A ∧
      HeightAxioms b (NE + 6 * Fintype.card A * (B + 2)) ∧
      ∀ a, ‖τ (aeval (S.Θ a) b) - complex_auxiliary_function_2 (τ (S.Θ a₀)) 1 0 (τ (S.Θ a))‖ ≤ Real.exp (-NE) :=
    equivariant_filtration_estimate h_le_1577 (root_filtration_family 𝒞.W S.Θ S.inj.1 S.weighted_monomial_mem.1 a₀) τ B NE (complex_auxiliary_function_2 (τ (S.Θ a₀)) 1 0) hB
      (by rw [h_loc_24907]; linarith) (auxiliary_function_conj _ _ _) (exists_conjugate_root τ 𝒞.W S.Θ S.weighted_monomial_mem.1)
      (fun a => ⟨(hΘ a).1, (norm_auxiliary_function_le_one _ (by simp) (by simp) _).trans (by linarith)⟩)
      (fun a a' eva_108 => (hΘ a).2.2.2 a' (Ne.symm eva_108))
  obtain ⟨β, h_le_1699, h_loc_2926, h_le_8096⟩ := exists_rat_between_with_height _ B hB h_loc_7519 (hΘ a₀).2.1
  have h_lt_1188 : (0 : ℝ) < β := ((Real.exp_pos _).trans_le h_loc_7519).trans_le h_le_1699
  have h_ne_zero_1056 : β ≠ 0 := by exact_mod_cast h_lt_1188.ne'
  have h_loc_3150 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (θ i))‖ ≤ δ + 1 := by
    intro i σ
    have h1 := norm_sub_norm_le (τ (aeval (S.ρ i σ) (θ i))) (complex_family_polynomial_value (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)))
    have h2 : ‖complex_family_polynomial_value (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))‖ ≤ Fintype.card (E i) := norm_rank_code_le_card _ σ
    linarith [h_arg_13334 i σ, h_loc_16667 i]
  have h_le_3478 : ∀ i σ σ', σ ≠ σ' → 1 / 3 ≤ ‖τ (aeval (S.ρ i σ) (θ i)) - τ (aeval (S.ρ i σ') (θ i))‖ := by
    intro i σ σ' eva_108
    have h3 : 1 ≤ ‖complex_family_polynomial_value (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)) -
        complex_family_polynomial_value (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ'))‖ :=
      one_le_norm_separating_map_sub (fun σ => τ (S.ρ i σ)) (τ.injective.comp (S.inj.2 i)) eva_108
    have h4 := norm_sub_le_norm_sub_add_norm_sub (complex_family_polynomial_value (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)))
      (τ (aeval (S.ρ i σ) (θ i))) (complex_family_polynomial_value (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ')))
    have h5 := norm_sub_le_norm_sub_add_norm_sub (τ (aeval (S.ρ i σ) (θ i))) (τ (aeval (S.ρ i σ') (θ i)))
      (complex_family_polynomial_value (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ')))
    have abv_100 := norm_sub_rev (complex_family_polynomial_value (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))) (τ (aeval (S.ρ i σ) (θ i)))
    linarith [h_arg_13334 i σ, h_arg_13334 i σ']
  have h_le_6686 : Real.exp (-B - 1) = Real.exp (-B - 2) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h_loc_3761 : Real.exp (-B) = Real.exp (-B - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h_loc_21053 : Real.exp (-(B + 2)) = Real.exp (-B - 2) := by ring_nf
  have hx0 : 0 < Real.exp (-B - 2) := Real.exp_pos _
  have hxa : Real.exp (-B - 2) ≤ 1 / 3 := (Real.exp_le_exp.mpr (by linarith)).trans h_le_3087
  have hxe : 2 * Real.exp (-B - 2) ≤ Real.exp (-B - 2) * Real.exp 1 := by nlinarith
  have hee : Real.exp 1 + 1 ≤ Real.exp 1 * Real.exp 1 := by nlinarith
  have h_le_6708 : Real.exp (-B - 2) * (Real.exp 1 + 1) ≤ Real.exp (-B - 2) * (Real.exp 1 * Real.exp 1) :=
    mul_le_mul_of_nonneg_left hee hx0.le
  have hB1 : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h_le_1806 : ∀ i σ, (S.admissible_fiber_element a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i)) - 1‖ ≤ Real.exp (-B - 2)) ∧
      (¬ S.admissible_fiber_element a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i)) - (Real.exp (-B - 1) : ℂ)‖ ≤ Real.exp (-B - 2)) := by
    intro i σ
    have h := h_arg_1693 i σ
    rw [h_loc_21053] at h
    constructor
    · intro hb
      have hb' : τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨ τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀))) := hb
      rwa [complex_auxiliary_function_2, ite_cond_eq_true _ _ (eq_true hb'), Complex.ofReal_one] at h
    · intro hb
      have hb' : ¬ (τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨
          τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀)))) := hb
      rwa [complex_auxiliary_function_2, ite_cond_eq_false _ _ (eq_false hb')] at h
  have hnr : ‖((Real.exp (-B - 1) : ℝ) : ℂ)‖ = Real.exp (-B - 2) * Real.exp 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, h_le_6686]
  have h_le_2214 : ∀ i σ, S.admissible_fiber_element a₀ τ i σ → 1 / 2 ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖ := by
    intro i σ hb
    have h := (h_le_1806 i σ).1 hb
    have := norm_sub_norm_le (1 : ℂ) (τ (aeval (S.ρ i σ) (e' i)))
    rw [norm_one, norm_sub_rev] at this
    linarith
  have h_le_441 : ∀ i σ, ¬ S.admissible_fiber_element a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ Real.exp (-B) := by
    intro i σ hb
    have h := (h_le_1806 i σ).2 hb
    have := norm_sub_norm_le (τ (aeval (S.ρ i σ) (e' i))) ((Real.exp (-B - 1) : ℝ) : ℂ)
    rw [hnr] at this
    rw [h_loc_3761, h_le_6686]
    linarith
  have h_le_6726 : ∀ i σ, Real.exp (-B - 2) ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖ := by
    intro i σ
    by_cases hb : S.admissible_fiber_element a₀ τ i σ
    · linarith [h_le_2214 i σ hb]
    · have h := (h_le_1806 i σ).2 hb
      have := norm_sub_norm_le ((Real.exp (-B - 1) : ℝ) : ℂ) (τ (aeval (S.ρ i σ) (e' i)))
      rw [hnr, norm_sub_rev] at this
      linarith
  have h_le_8554 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ 2 := by
    intro i σ
    by_cases hb : S.admissible_fiber_element a₀ τ i σ
    · have h := (h_le_1806 i σ).1 hb
      have := norm_sub_norm_le (τ (aeval (S.ρ i σ) (e' i))) 1
      rw [norm_one] at this
      linarith
    · linarith [h_le_441 i σ hb]
  have h_le_2193 : Real.exp (-NE) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [h_loc_24907]; linarith)
  have h_le_5508 : ∀ a, S.algebraic_element_condition_1 a₀ τ a → ‖τ (aeval (S.Θ a) e) - 1‖ ≤ Real.exp (-NE) := by
    intro a hb
    have hb' : τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀)) := hb
    have h := h_arg_10387 a
    rwa [complex_auxiliary_function_2, ite_cond_eq_true _ _ (eq_true hb'), Complex.ofReal_one] at h
  have h_le_5952 : ∀ a, ¬ S.algebraic_element_condition_1 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ Real.exp (-NE) := by
    intro a hb
    have hb' : ¬ (τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀))) := hb
    have h := h_arg_10387 a
    rwa [complex_auxiliary_function_2, ite_cond_eq_false _ _ (eq_false hb'), Complex.ofReal_zero, sub_zero] at h
  have h_le_934 : ∀ a, S.algebraic_element_condition_1 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ 2 := by
    intro a hb
    have h := h_le_5508 a hb
    have := norm_sub_norm_le (τ (aeval (S.Θ a) e)) 1
    rw [norm_one] at this
    linarith
  have h_loc_18716 : Fintype.card A * (k₂ * 2 ^ k₂) * Real.exp (-NE) ≤ 1 / 2 := by
    have hA2 : (Fintype.card A : ℝ) ≤ Real.exp δ := by
      have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) δ
      norm_num at h1
      linarith [two_pow_le_exp δ]
    have valuation_condition_of_analytic_hypotheses : (k₂ : ℝ) * 2 ^ k₂ ≤ Real.exp (2 * k₂) := by
      have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) k₂
      norm_num at h1
      have h2 := two_pow_le_exp k₂
      have h3 : (k₂ : ℝ) * 2 ^ k₂ ≤ 2 ^ k₂ * 2 ^ k₂ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h4 : (2 : ℝ) ^ k₂ * 2 ^ k₂ ≤ Real.exp k₂ * Real.exp k₂ := mul_le_mul h2 h2 (by positivity) (by positivity)
      rw [show (2 : ℝ) * k₂ = k₂ + k₂ by ring, Real.exp_add]
      linarith
    calc (Fintype.card A : ℝ) * (k₂ * 2 ^ k₂) * Real.exp (-NE)
        ≤ Real.exp δ * Real.exp (2 * k₂) * Real.exp (-NE) := by gcongr
      _ = Real.exp (-(2 * B + δ + 2)) := by rw [← Real.exp_add, ← Real.exp_add, h_loc_24907]; congr 1; ring
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := by linarith
  have h_loc_544 := approximate_indicator_power_bound (fun a => τ (aeval (S.Θ a) e)) (S.algebraic_element_condition_1 a₀ τ) a₀ (Or.inl rfl)
    (Real.exp (-NE)) h_le_2193 k₂ hk h_le_5508 h_le_5952 h_loc_18716
  have hsum : 1 / 2 ≤ ‖τ (∑ a, aeval (S.Θ a) e ^ k₂)‖ := by
    rw [map_sum]; simpa only [map_pow] using h_loc_544
  refine ⟨θ, e', e, 1, β, ?_, ?_, ?_, ?_⟩
  ·
    have integral_finset : (1 : ℝ) ≤ linear_height_polynomial_bound δ k₂ c := by have := linear_bound_le_polynomial_constant δ k₂ c; linarith
    refine ⟨?_, ?_, ?_⟩
    · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ha)
      · exact ⟨(h_loc_16167 i).trans_le (by exact_mod_cast hE i), fun k => (log_height_coeff_le_twice (h_arg_12663 i) k).trans
          (linear_height_estimate_1 hB (by linarith) (by positivity) (h_loc_16667 i))⟩
      · exact ⟨(h_arg_4107 i).trans_le (by exact_mod_cast hE i), fun k => (log_height_coeff_le_twice (h_arg_13875 i) k).trans
          (linear_height_estimate_1 hB (by linarith) (by positivity) (h_loc_16667 i))⟩
      · rw [Set.mem_singleton_iff] at ha
        subst ha
        exact ⟨h_arg_10004.trans_le (by exact_mod_cast hA), fun k => (log_height_coeff_le_twice h_arg_5230 k).trans
          (linear_height_estimate_1 hB (by rw [h_loc_24907]) (by positivity) h_loc_14764)⟩
    · rw [Height.logHeight₁_one]; exact mul_nonneg (by positivity) (by linarith)
    · exact h_le_8096.trans (le_mul_of_one_le_left (by linarith) integral_finset)
  ·
    dsimp only [PolynomialListBounds.WeightFiltrationSplitting.GeneralPosition_1, PolynomialListBounds.WeightFiltrationSplitting.filtration_polynomial_data, PolynomialListBounds.filtration_polynomial_data]
    refine ⟨(_root_.map_ne_zero _).mpr hD, by simp, (_root_.map_ne_zero _).mpr h_ne_zero_1056, ?_, ?_, ?_⟩
    · intro i σ σ' hσ
      by_contra eva_108
      have h := h_le_3478 i σ σ' eva_108
      simp only [← aeval_def] at hσ
      rw [hσ, sub_self, norm_zero] at h
      linarith
    · intro i σ h0
      have h := h_le_6726 i σ
      rw [aeval_def, h0, map_zero, norm_zero] at h
      linarith
    · intro h0
      have h := hsum
      simp only [aeval_def] at h
      rw [h0, map_zero, norm_zero] at h
      linarith
  ·
    intro T hT h_loc_852 t ht
    have h_le_7270 : 2 * B + 2 * δ + 2 ≤ NE := by rw [h_loc_24907]; linarith
    exact (S.finite_family_height_estimate_1 a₀ τ hB hh hA hE hc hD h_le_7270 (fun a => (hΘ a).2.1) (fun j a => (hΘ a).2.2.1 j)
      (fun i σ => (hρ i σ).2.1) hy0 h_loc_8439 h_le_1699 h_loc_7519 h_loc_3150 h_le_3478 h_le_6726 h_le_8554 h_le_2214 h_le_441 h_le_934 h_le_5952 hsum T hT h_loc_852
      t ht).trans (exponential_height_factor_bound δ k₂ c hh)
  ·
    rw [abs_of_pos h_lt_1188]; exact h_loc_2926

theorem number_field_polynomial_property_27 : algebraic_hypothesis := fun _ h_le_1577 δ k₁ k₂ c hk => ⟨linear_height_polynomial_bound δ k₂ c, galois_family_bound h_le_1577 δ k₁ k₂ c hk⟩

end w_arith.exists_symplectic_action_with_shift.Loc

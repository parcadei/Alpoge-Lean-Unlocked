module
public import P.WeightedResidueErrorBound_M71738
public import P.PrimeExpLogAndLogBound_M21535

@[expose] public section

namespace Corollaries_1

open Matrix Real UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

open weierstrass_dedekind_criterion.ValuationIntegralityCriterion weierstrass_dedekind_criterion.PolynomialPrimes weierstrass_dedekind_criterion.fueter_polya_assertion
  weierstrass_dedekind_criterion.PrimeMatrixArithmetic in
theorem weierstrass_dedekind_criterion_2 : weierstrass_dedekind_criterion := by
  intro hE hW hU p n _ κ ρ J τ hp hn hκ hρ _ hneg blo_104 hτ hy house_zero_2
  have hL := large_prime_log_lower_bound hp
  have h_le_3848 := ten_thousand_le_of_degree_bound hp
  have hy1 : 1 ≤ τ.im := by
    have : (1 : ℝ) ≤ Real.log p ^ 20 := one_le_pow₀ (by linarith)
    linarith
  set S := ∑ c : Fin 3 → ZMod 48, ‖residue_character_sum_1 κ c‖ * ∏ i, complex_family_size (fun x : ZMod p => modular_residue_value (c i) τ x) with hS
  have hpos : ∀ d : ZMod 48, 0 < complex_family_size (fun x : ZMod p => modular_residue_value d τ x) := fun d =>
    lt_of_lt_of_le (by positivity) (modular_residue_family_size_lower_bound d τ hy1 h_le_3848)
  have hS0 : 0 < S := by
    obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ZMod 48, residue_character_sum_1 κ c ≠ 0 := by
      have key : ∀ v : Fin 3 → ℤ, (6 : ℤ) ∣ ∑ i, v i ∧ v ⬝ᵥ v ≡ 2 * n [ZMOD 48] →
          (fun i => (((v i : ZMod 48)).val : ℤ)) = v → ∃ c : Fin 3 → ZMod 48, residue_character_sum_1 κ c ≠ 0 := by
        intro v wed_100 com_102
        refine ⟨fun i => (v i : ZMod 48), ?_⟩
        have h1 := hκ.1 v
        simp only [wed_100, and_self, ↓reduceIte] at h1
        simp only [residue_character_sum_1, com_102, ne_eq, Int.cast_eq_zero]
        intro h0
        rw [h0] at h1
        norm_num at h1
      rcases hn with rfl | rfl | rfl | rfl
      · exact key ![1, 47, 0] ⟨by simp [Fin.sum_univ_three], by simp [Int.ModEq, dotProduct, Fin.sum_univ_three]⟩ (by funext i; fin_cases i <;> rfl)
      · exact key ![3, 2, 1] ⟨by simp [Fin.sum_univ_three], by simp [Int.ModEq, dotProduct, Fin.sum_univ_three]⟩ (by funext i; fin_cases i <;> rfl)
      · exact key ![3, 4, 47] ⟨by simp [Fin.sum_univ_three], by simp [Int.ModEq, dotProduct, Fin.sum_univ_three]⟩ (by funext i; fin_cases i <;> rfl)
      · exact key ![5, 45, 46] ⟨by simp [Fin.sum_univ_three], by simp [Int.ModEq, dotProduct, Fin.sum_univ_three]⟩ (by funext i; fin_cases i <;> rfl)
    have hle : ‖residue_character_sum_1 κ c‖ * ∏ i, complex_family_size (fun x : ZMod p => modular_residue_value (c i) τ x) ≤ S := by
      rw [hS]
      exact Finset.single_le_sum (f := fun c : Fin 3 → ZMod 48 =>
        ‖residue_character_sum_1 κ c‖ * ∏ i, complex_family_size (fun x : ZMod p => modular_residue_value (c i) τ x))
        (fun c _ => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => (hpos (c i)).le)) (a := c) (by simp only [Finset.mem_univ])
    exact lt_of_lt_of_le (mul_pos (norm_pos_iff.2 hc) (Finset.prod_pos fun i _ => hpos (c i))) hle
  set θ := period_coordinate_value (p := p) κ τ with hθ
  set N := special_linear_fiber J with hN
  have : Fact (2 < p) := ⟨by omega⟩
  have h_le_3777 : (1 : SL(2, ZMod p)) ∈ N := by simp [hN, special_linear_fiber]
  have h_loc_7437 : (-1 : SL(2, ZMod p)) ∈ N := by simp [hN, special_linear_fiber]
  have eva_108 : (-1 : SL(2, ZMod p)) ≠ 1 := by
    intro h
    have := congrArg (fun g : SL(2, ZMod p) => g 0 0) h
    simp at this
    exact ZMod.neg_one_ne_one this
  have h_le_2326 : ∀ φ : (Fin 3 → ZMod p) → ℂ, tensor_action_1 ρ 1 φ = φ := by
    intro φ
    funext x
    simp only [tensor_action_1, map_one, Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hxy
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra h
        push Not at h
        exact hxy (funext h).symm
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
    · simp
  have h_loc_7661 : ∀ φ : (Fin 3 → ZMod p) → ℂ, star φ ⬝ᵥ φ = ((∑ x, ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
    intro φ
    simp only [dotProduct, Pi.star_apply]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  have h0 : ∑ g ∈ N, star θ ⬝ᵥ tensor_action_1 ρ g θ = 0 := by
    have : star θ ⬝ᵥ representation_transform ρ J θ = 0 := by rw [house_zero_2]; simp
    rw [← this]
    simp only [representation_transform, dotProduct, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  set N' := (N.erase 1).erase (-1) with hN'
  have hsplit : ∑ g ∈ N, star θ ⬝ᵥ tensor_action_1 ρ g θ = star θ ⬝ᵥ tensor_action_1 ρ 1 θ +
      star θ ⬝ᵥ tensor_action_1 ρ (-1) θ + ∑ g ∈ N', star θ ⬝ᵥ tensor_action_1 ρ g θ := by
    rw [← Finset.add_sum_erase N _ h_le_3777, ← Finset.add_sum_erase (N.erase 1) _ (Finset.mem_erase.2 ⟨eva_108, h_loc_7437⟩)]
    ring
  set Θ := ∑ x, ‖θ x‖ ^ 2 with hΘ
  have h_le_5903 : 2 * Θ ≤ ∑ g ∈ N', ‖star θ ⬝ᵥ tensor_action_1 ρ g θ‖ := by
    rw [h_le_2326, hneg, h_loc_7661, h0] at hsplit
    have heq : (((2 * Θ : ℝ)) : ℂ) = -∑ g ∈ N', star θ ⬝ᵥ tensor_action_1 ρ g θ := by
      rw [hΘ]
      push_cast at hsplit ⊢
      linear_combination (-1 : ℂ) * hsplit
    have := congrArg norm heq
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => sq_nonneg _))] at this
    rw [this]
    exact norm_sum_le _ _
  have hsub : ∀ (P : SL(2, ZMod p) → Prop) [DecidablePred P], N'.filter P ⊆ N := by
    intro P _ g hg
    simp only [Finset.mem_filter, hN', Finset.mem_erase] at hg
    exact hg.1.2.2
  have h_le_5228 : ∀ (P : SL(2, ZMod p) → Prop) [DecidablePred P], ((N'.filter P).card : ℝ) ≤ 4 * p := by
    intro P _
    exact_mod_cast (Finset.card_le_card (hsub P)).trans (special_linear_fiber_card_le blo_104)
  have h_loc_18014 : ((N'.filter fun g : SL(2, ZMod p) => g 1 0 = 0).card : ℝ) ≤ 4 * p := h_le_5228 _
  have h_le_5740 : 0 ≤ 48 ^ 3 * (Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 /
      (Real.exp (-(200 * π * τ.im / p)) / 4)) * S := mul_nonneg (by positivity) hS0.le
  have hA : ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => g 1 0 = 0), ‖star θ ⬝ᵥ tensor_action_1 ρ g θ‖ ≤
      4 * p * (48 ^ 3 * (Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 /
        (Real.exp (-(200 * π * τ.im / p)) / 4)) * S) := by
    calc _ ≤ ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => g 1 0 = 0), 48 ^ 3 * (Real.exp (-(π * τ.im * p / (48 * p))) *
          (40 * p) ^ 2 / (Real.exp (-(200 * π * τ.im / p)) / 4)) * S := by
          refine Finset.sum_le_sum fun g hg => ?_
          simp only [Finset.mem_filter, hN', Finset.mem_erase] at hg
          exact symplectic_period_estimate hκ hn hρ blo_104 τ hy1 h_le_3848 hg.1.2.2 hg.2 hg.1.2.1 hg.1.1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h_loc_18014 h_le_5740
  have hB : ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), ‖star θ ⬝ᵥ tensor_action_1 ρ g θ‖ ≤
      48 ^ 3 * S * ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), representation_weight ρ τ g ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    have := period_tensor_inner_bound hκ ρ τ hy1 h_le_3848 g
    linarith
  set X := 48 ^ 2 * (10 ^ 4 * (1 + √(p / τ.im)) ^ 2 / p) with hX
  have hrX : ∀ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), representation_weight ρ τ g ≤ √X := by
    intro g hg
    simp only [Finset.mem_filter] at hg
    exact (le_abs_self _).trans (Real.abs_le_sqrt (nontriangular_matrix_sq_bound hU hp hρ hτ hg.2))
  have hr0 : ∀ g, 0 ≤ representation_weight ρ τ g := fun g => Real.sqrt_nonneg _
  have h_loc_14487 : ∀ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0),
      representation_weight ρ τ g ^ 3 ≤ representation_weight ρ τ g ^ 2 * √X := by
    intro g hg
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (hrX g hg) (sq_nonneg _)
  have hε : 48 ^ 3 * ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), representation_weight ρ τ g ^ 3 ≤ 1 / 10 := by
    by_cases h_mem_2233 : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)
    · obtain ⟨hA1, hAB, finsupp_identity, h_le_1761, h_loc_18716⟩ := floor_cutoff_bounds hp hy h_mem_2233
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h_loc_18716
      calc _ ≤ ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), representation_weight ρ τ g ^ 2 * √X :=
            Finset.sum_le_sum h_loc_14487
        _ ≤ ∑ g ∈ N, representation_weight ρ τ g ^ 2 * √X := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ => mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
            exact hsub _
        _ = (∑ g ∈ N, representation_weight ρ τ g ^ 2) * √X := by rw [Finset.sum_mul]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            calc _ ≤ ∑ g ∈ N, 48 ^ 2 * ((2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9 +
                  ((modular_pairs p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).filter
                    fun v => g.1 *ᵥ v ∈ modular_pairs p ⌊Real.log p * √(p / τ.im)⌋₊
                      ⌊100 * Real.log p * √(p * τ.im)⌋₊).card) / p) :=
                  Finset.sum_le_sum fun g _ => matrix_coefficient_bound hW hU hp hρ hτ h_mem_2233 g
              _ = 48 ^ 2 * ((N.card * (2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9) +
                  ((∑ g ∈ N, ((modular_pairs p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).filter
                    fun v => g.1 *ᵥ v ∈ modular_pairs p ⌊Real.log p * √(p / τ.im)⌋₊
                      ⌊100 * Real.log p * √(p * τ.im)⌋₊).card : ℕ) : ℝ)) / p) := by
                  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
                  push_cast
                  ring
              _ ≤ _ := by
                  have hc := special_linear_fiber_card_le blo_104
                  have height_bound_scaled_monomial := modular_pair_fiber_count hE blo_104 _ _ hA1 hAB finsupp_identity h_le_1761
                  have hle_103 : (N.card : ℝ) ≤ 4 * p := by exact_mod_cast hc
                  gcongr
    · push Not at h_mem_2233
      have hh := residue_norm_error_le_tenth hp h_mem_2233
      rw [← hX] at hh
      refine le_trans (mul_le_mul_of_nonneg_left (?_ : _ ≤ 4 * p * X * √X) (by norm_num)) (le_of_eq_of_le (by ring) hh)
      calc _ ≤ ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), X * √X := by
            refine Finset.sum_le_sum fun g hg => (h_loc_14487 g hg).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            simp only [Finset.mem_filter] at hg
            exact nontriangular_matrix_sq_bound hU hp hρ hτ hg.2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * p * (X * √X) := mul_le_mul_of_nonneg_right (h_le_5228 _) (mul_nonneg (by rw [hX]; positivity) (Real.sqrt_nonneg _))
        _ = 4 * p * X * √X := by ring
  have h_loc_4251 := gaussian_tail_ratio_le_tenth hp hy1
  have hei_109 := exponential_error_le_tenth hp hy
  have h_loc_3150 := modular_exponential_bound hκ τ hy1 h_le_3848
  have hsum := Finset.sum_filter_add_sum_filter_not N' (fun g : SL(2, ZMod p) => g 1 0 = 0)
    (fun g => ‖star θ ⬝ᵥ tensor_action_1 ρ g θ‖)
  have e1 : 4 * p * (48 ^ 3 * (Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 /
      (Real.exp (-(200 * π * τ.im / p)) / 4)) * S) ≤ S / 10 := by
    have := mul_le_mul_of_nonneg_right hei_109 hS0.le
    linarith
  have e2 : 48 ^ 3 * S * ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), representation_weight ρ τ g ^ 3 ≤ S / 10 := by
    have := mul_le_mul_of_nonneg_right hε hS0.le
    linarith
  have spe_100 : (1 - 1 / 10) * S ≤ Θ := by
    refine le_trans ?_ h_loc_3150
    exact mul_le_mul_of_nonneg_right (by linarith) hS0.le
  linarith

end Corollaries_1

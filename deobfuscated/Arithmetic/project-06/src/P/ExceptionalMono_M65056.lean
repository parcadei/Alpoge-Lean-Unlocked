import P.FieldPointPolynomialReduction_M92373

namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial NumberField AbcStatement_1 Height w_arith.V.EffectiveForm_1 w_arith.One
open Fintype (card)

namespace has_integral_coefficients

theorem rat_height_eq_log_max_1 (q : ℚ) : ht q = logHeight₁ q := by
  simp [ht, Module.finrank_self]

theorem self_le_tower (h n : ℕ) : n ≤ tower_1 h n := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional_1 e t) (he : e ≤ e') :
    Exceptional_1 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hc.trans (Nat.pow_le_pow_right two_pos he)⟩, hz⟩

theorem exceptional_of_coordinate_zero {σ F : Type} [CommRing F] {t : σ → F} {s : σ} (hs : t s = 0) : Exceptional_1 1 t := by
  refine ⟨X s, X_ne_zero s, ⟨(totalDegree_X s).le, ?_⟩, by simpa using hs⟩
  simp [support_X]

theorem matrix_coordinate_bound_antitone {σ ι : Type} [Fintype σ] [DecidableEq σ] {x : ι → ℚ} {V : Matrix σ ι ℚ} {G G' : ℝ}
    (h : matrix_coordinate_bound x V G) (hG : G' ≤ G) : matrix_coordinate_bound x V G' := by
  obtain ⟨S, o, o', h1, h2, h3⟩ := h
  exact ⟨S, o, o', h1, hG.trans h2, h3⟩

theorem polynomial_factor_le_exponential (g : ℕ) :
    (g + 1 + 1) * (2 * (20000 * (g + 1) ^ 4) + 2 ^ g + 10 * (g + 1) + 20) ≤ 2 ^ (48 * (g + 1)) := by
  have hP : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  have h_le_4618 : (g + 1) ^ 4 ≤ (2 ^ (g + 1)) ^ 4 := Nat.pow_le_pow_left hP.le 4
  have hg : 2 ^ g ≤ 2 ^ (g + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ g)
  have h_le_3288 : 2 ^ (g + 1) ≤ (2 ^ (g + 1)) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h_lt_382 : 2 ^ 16 ≤ (2 ^ (g + 1)) ^ 16 := Nat.pow_le_pow_left (by omega) 16
  rw [mul_comm 48, pow_mul]
  generalize 2 ^ (g + 1) = P at *
  generalize hQ : P ^ 4 = Q at *
  have hP1 : 1 ≤ P := by omega
  calc (g + 1 + 1) * (2 * (20000 * (g + 1) ^ 4) + 2 ^ g + 10 * (g + 1) + 20)
      ≤ P * (40000 * Q + P + 30 * P) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ P * (P ^ 16 * Q) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = P ^ 21 := by rw [← hQ]; ring
    _ ≤ P ^ 48 := Nat.pow_le_pow_right hP1 (by norm_num)

theorem degree_estimate_le_quartic (g : ℕ) :
    100 * (g + 1) * (g + 1 + 1) ^ 2 * (48 * (g + 1) + (g + 1) + 1) ≤ 20000 * (g + 1) ^ 4 := by
  have h1 : (g + 1 + 1) ^ 2 ≤ 4 * (g + 1) ^ 2 :=
    calc (g + 1 + 1) ^ 2 ≤ (2 * (g + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * (g + 1) ^ 2 := by ring
  calc 100 * (g + 1) * (g + 1 + 1) ^ 2 * (48 * (g + 1) + (g + 1) + 1)
      ≤ 100 * (g + 1) * (4 * (g + 1) ^ 2) * (50 * (g + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)
    _ = 20000 * (g + 1) ^ 4 := by ring

theorem iterated_power_growth_lower_bounds (h_loc_2020 : siegel_generator_iteration_bounds) (a g : ℕ) (hga : g ≤ a) :
    (g + 1) ^ g * (power_growth_bound a)^[9] ((power_growth_bound a)^[9] (2 ^ 2 ^ g)) ≤ ((power_growth_bound a)^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) ∧
      4 ≤ ((power_growth_bound a)^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) := by
  obtain ⟨hF, -, hG⟩ := h_loc_2020 a
  obtain ⟨hmono, ten_101, height_bound_prod, -⟩ := hG _ hF
  have hg2 : g < 2 ^ g := Nat.lt_two_pow_self
  have hg0 : 2 ^ g ≤ 2 ^ 2 ^ g := Nat.pow_le_pow_right two_pos hg2.le
  have h_le_6587 : 2 ≤ 2 ^ 2 ^ g := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ 2 ^ g := Nat.pow_le_pow_right two_pos (Nat.one_le_two_pow)
  rw [← Function.iterate_add_apply, ← Function.iterate_mul]
  have hx : (g + 1) ^ g ≤ (power_growth_bound a)^[1] (2 ^ 2 ^ g) :=
    ten_101 0 _ _ _ (by simp only [Function.iterate_zero, id]; linarith) (by nlinarith)
  have h_le_3706 : (g + 1) ^ g ≤ (power_growth_bound a)^[18] (2 ^ 2 ^ g) := hx.trans (hmono 1 18 _ _ (by norm_num) le_rfl)
  have hxy : 1000 * ((g + 1) ^ g + (power_growth_bound a)^[18] (2 ^ 2 ^ g) + (g + 1) ^ g * (power_growth_bound a)^[18] (2 ^ 2 ^ g) + 1) ≤
      (power_growth_bound a)^[19] (2 ^ 2 ^ g) := (height_bound_prod 18 _ _ _ h_le_3706 le_rfl).1
  have hN : 19 ≤ 9 ^ 9 * (3 * (g + 1) + 3) :=
    le_trans (by norm_num : 19 ≤ 9 ^ 9) (Nat.le_mul_of_pos_right _ (by omega))
  have hlast := hmono 19 _ _ (2 * 2 ^ 2 ^ g) hN (Nat.le_mul_of_pos_left _ two_pos)
  have h4 := hmono 0 (9 ^ 9 * (3 * (g + 1) + 3)) (2 * 2 ^ 2 ^ g) (2 * 2 ^ 2 ^ g) (Nat.zero_le _) le_rfl
  rw [Function.iterate_zero_apply] at h4
  refine ⟨?_, le_trans (by linarith) h4⟩
  have h_le_8217 : (g + 1) ^ g * (power_growth_bound a)^[18] (2 ^ 2 ^ g) ≤ (power_growth_bound a)^[19] (2 ^ 2 ^ g) := by
    refine le_trans ?_ hxy
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by norm_num))
    exact Nat.le_succ_of_le (Nat.le_add_left _ _)
  exact h_le_8217.trans hlast

theorem scaled_exponential_le_larger_power {c Z : ℕ} (g : ℕ) (hc : c ≤ Z) (int_109 : 4 ≤ Z) :
    c * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) ≤ 2 ^ Z ^ (2 * g + 5) := by
  have hW : Z ≤ Z ^ (2 * (g + 1) + 2) := Nat.le_self_pow (by omega) Z
  have nor_101 : c ≤ 2 ^ Z := hc.trans Nat.lt_two_pow_self.le
  have h1 : 1 + 2 ^ Z ^ (2 * (g + 1) + 2) ≤ 2 ^ (Z ^ (2 * (g + 1) + 2) + 1) := by
    rw [pow_succ (2 : ℕ) (Z ^ (2 * (g + 1) + 2))]
    have := Nat.one_le_two_pow (n := Z ^ (2 * (g + 1) + 2))
    linarith
  have he : Z ^ (2 * g + 5) = Z ^ (2 * (g + 1) + 2) * Z := by
    rw [show 2 * g + 5 = (2 * (g + 1) + 2) + 1 by ring, pow_succ]
  calc c * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) ≤ 2 ^ Z * 2 ^ (Z ^ (2 * (g + 1) + 2) + 1) := Nat.mul_le_mul nor_101 h1
    _ = 2 ^ (Z + (Z ^ (2 * (g + 1) + 2) + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ Z ^ (2 * g + 5) := Nat.pow_le_pow_right two_pos (by rw [he]; nlinarith)

end has_integral_coefficients

open has_integral_coefficients in
theorem integral_coefficients_1 : has_integral_coefficients := by
  intro h_loc_2020 h_loc_2605 har_101 h_loc_17045 h_loc_24042 h_arg_185 h_loc_20711 h_arg_3496 g σ ν _ _ _ _ ρ hcard hρ x v hx
  beta_reduce
  have hE : 2 ^ (((power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)) ^ (2 * g + 5) ≤
      tower_1 3 (10 ^ 15 * (g + 1) ^ 5) := h_loc_20711 g
  have hga : g ≤ 2 ^ (20000 * (g + 1) ^ 4 + 1) := by
    have : g + 1 ≤ (g + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨h_loc_5869, h_loc_478⟩ := iterated_power_growth_lower_bounds h_loc_2020 _ g hga
  generalize int_109 : ((power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) = Z at hE h_loc_5869 h_loc_478
  have h_le_943 : 10 ^ 15 * (g + 1) ^ 5 ≤ tower_1 3 (10 ^ 15 * (g + 1) ^ 5) := self_le_tower _ _
  have hcs : card σ + card ν ≤ g := by rw [Fintype.card_sum] at hcard; exact hcard
  have hg0 : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le)
  by_cases h0 : ∃ s, x (.inl s) = 0
  · left
    obtain ⟨s, hs⟩ := h0
    refine exceptional_mono_1 (exceptional_of_coordinate_zero (t := x ∘ .inl) (s := s) hs) ?_
    have : 1 ≤ (g + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    omega
  push Not at h0
  have h_ne_zero_173 : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  by_cases h_loc_15676 : ((2 ^ Z ^ (2 * (g + 1) + 2) : ℕ) : ℝ) ≤ ∑ l, logHeight₁ (x l)
  · by_cases szp_100 : ∀ (a : InfinitePlace ℚ → σ → σ ⊕ ν) (b : FinitePlace ℚ → σ → σ ⊕ ν),
        (∀ w, coordinate_minor x v (a w) ≠ 0) → (∀ w, coordinate_minor x v (b w) ≠ 0) →
        adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + (tower_1 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ)
    · exact Or.inr szp_100
    left
    push Not at szp_100
    obtain ⟨a, b, ha, hb, hlt⟩ := szp_100
    obtain ⟨ρ', x', v', f, h_loc_17569, h_loc_21899, h_le_2045, hxl, hH, hf⟩ := h_arg_185 (2 ^ 2 ^ g) σ ν ρ x v (by positivity) hρ hx h0
    have h_loc_10339 := h_loc_24042 σ (σ ⊕ ν) (σ ⊕ Fin (card ν + 1)) x v x' v' f a b hf ha hb
    have det_eq_weight_two_minor : ((card σ ^ 2 : ℕ) : ℝ) ≤ (tower_1 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := by
      have h1 : card σ ^ 2 ≤ (g + 1) ^ 5 :=
        (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
      exact_mod_cast h1.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans h_le_943)
    have h_loc_4271 : (∑ l, logHeight₁ (x' l)) / ((g + 1 : ℕ) : ℝ) ≤
        adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b - (card σ : ℝ) ^ 2 := by
      rw [hH]
      have : (∑ l, logHeight₁ (x l)) / ((g + 1 : ℕ) : ℝ) = (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) := by
        push_cast; ring
      push_cast at det_eq_weight_two_minor
      linarith
    have hV := h_arg_3496 (2 ^ (20000 * (g + 1) ^ 4 + 1)) σ (card ν + 1) (g + 1) (g + 1) (2 ^ g) (20000 * (g + 1) ^ 4)
      (48 * (g + 1)) (2 * 2 ^ 2 ^ g) ρ' x' v' (by omega) (by omega) (by omega) h_loc_17569 (polynomial_factor_le_exponential g) (degree_estimate_le_quartic g)
      le_rfl h_le_2045 h_loc_21899 (by rw [int_109, hH]; exact h_loc_15676) (matrix_coordinate_bound_antitone h_loc_10339 (by exact_mod_cast h_loc_4271))
    rw [int_109, hxl] at hV
    refine exceptional_mono_1 hV ((Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) Z)).trans hE)
  · right
    intro a b ha hb
    push Not at h_loc_15676
    have exists_square_parameter_configuration : SiegelGeneratorStep (2 ^ (20000 * (g + 1) ^ 4 + 1)) (power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))
        (power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] := ⟨(h_loc_2020 _).1, fun _ => le_rfl⟩
    have h_mem_229 := h_loc_17045 _ _ _ exists_square_parameter_configuration (2 ^ 2 ^ g) σ ν ℚ ρ x v (hcard.trans hg0) hρ hx
    have h_loc_2086 : ∀ β : σ → σ ⊕ ν, logHeight₁ (coordinate_minor x v β) ≤
        (((power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] ((power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) :
          ℝ) * (1 + ∑ l, logHeight₁ (x l)) := fun β => by
      have := har_101 _ _ _ exists_square_parameter_configuration _ ℚ (σ ⊕ ν) x _ (h_mem_229.2.2 β)
      simpa only [rat_height_eq_log_max_1] using this
    have h_loc_9729 : card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
      rw [Fintype.card_fun, Fintype.card_sum]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hfin := scaled_exponential_le_larger_power g h_loc_5869 h_loc_478
    have hnum : ((card (σ → σ ⊕ ν) : ℕ) : ℝ) *
        ((((power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] ((power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) :
          ℝ) * (1 + ∑ l, logHeight₁ (x l))) ≤ (tower_1 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := by
      have hc : ((card (σ → σ ⊕ ν) : ℕ) : ℝ) ≤ ((g + 1) ^ g : ℕ) := by exact_mod_cast h_loc_9729
      have h_loc_21416 : (((g + 1) ^ g * (power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
          ((power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) : ℕ) : ℝ) ≤
          (tower_1 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := Nat.cast_le.mpr (hfin.trans hE)
      push_cast at h_loc_21416 h_loc_15676 hc ⊢
      have h_loc_13464 := h_loc_15676.le
      calc _ ≤ ((g : ℝ) + 1) ^ g * ((((power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
            ((power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) : ℝ) * (1 + 2 ^ Z ^ (2 * (g + 1) + 2))) := by
            refine mul_le_mul hc (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
              (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (pow_nonneg (by linarith) _)
        _ ≤ _ := by linarith
    calc adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b ≤ ∑ β, logHeight₁ (coordinate_minor x v β) :=
          h_loc_2605 ℚ (σ → σ ⊕ ν) σ _ _ a b
      _ ≤ ∑ _β : σ → σ ⊕ ν, (((power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
            ((power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) : ℝ) * (1 + ∑ l, logHeight₁ (x l)) :=
          Finset.sum_le_sum fun β _ => h_loc_2086 β
      _ = ((card (σ → σ ⊕ ν) : ℕ) : ℝ) * ((((power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
            ((power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) : ℝ) * (1 + ∑ l, logHeight₁ (x l))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (tower_1 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := hnum
      _ ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + (tower_1 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := by
          have : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
            mul_nonneg (div_nonneg zero_le_one (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])) h_ne_zero_173
          linarith

end w_arith.V.CoprimeSumHypotheses

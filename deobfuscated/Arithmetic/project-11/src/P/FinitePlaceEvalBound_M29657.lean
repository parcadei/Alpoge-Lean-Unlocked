import P.FieldTuple_M62871
import P.MapCoeffProdLinearFactors_M86079

section

noncomputable section

namespace ExplicitBounds_1.PolynomialAlgebra_2

open Ari_102 Polynomial NumberField

theorem aeval_last_neg_one {N E : ℕ} (hN : 0 < N) (hE : 0 < E)
    {τ : MvPolynomial (Fin N) ℤ} (hτ : integer_mv_polynomial_size_bound E τ) (S : Type) [CommRing S] :
    MvPolynomial.aeval (fun j : Fin N => if (j : ℕ) + 1 = N then (-1 : S) else 0) τ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let ε : Fin (m + 1) → S := fun i => if i = 0 then 1 else 0
  have hP : ∏ i, (X - C (ε i)) = (X - C 1) * X ^ m := by
    simp [Fin.prod_univ_succ, ε, Fin.succ_ne_zero]
  have hc : (fun j : Fin (m + 1) => if (j : ℕ) + 1 = m + 1 then (-1 : S) else 0) =
      fun j => (∏ i, (X - C (ε i))).coeff j := by
    funext j
    rw [hP, ExplicitBounds_1.PolynomialSpecialization_15.coeff_x_sub_one_mul_x_pow]
  have h0 : coordinate_factor_1 ε 0 = 1 := by
    rw [coordinate_factor_1, hP]
    simp [ε, derivative_mul]
  have hs : ∀ i : Fin m, coordinate_factor_1 ε i.succ = 0 := fun i => by
    simp [coordinate_factor_1, ε, Fin.succ_ne_zero]
  rw [hc, hτ S ε, Fin.sum_univ_succ, h0]
  simp [hs, zero_pow hE.ne']

theorem finite_place_eval_bound {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {y : F} {z : ι → F} (hz : ∀ i, w (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) :
    w y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · simp
  · exact hz i

theorem valuation_le_one_of_coordinate {F ι : Type} [Field F] [NumberField F] (v : InfinitePlace F)
    {y : F} {z : ι → F} (hz : ∀ i, v (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) :
    v y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · rw [← InfinitePlace.norm_embedding_eq]
    simp
  · exact hz i

theorem polynomial_grid_estimate {γ σ ν ζ φ : Type} {𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : ParametricPolynomialData γ (σ ⊕ Option ν) (polynomial_grid 𝒜.W.natDegree M ζ) φ} {d e : ℕ} {δ C : ℝ}
    (hE : 0 < E) (het : 𝒜.OpenFlagRestriction I) (hτ : integer_mv_polynomial_size_bound E τ) (hℬ : TrivialPolynomialSpecialization 𝒜 M τ ℬ)
    (h : ℬ.int_mv_polynomial_ideal_height_condition I d e δ C) : 𝒜.int_mv_polynomial_ideal_height_condition I d e δ C := by
  intro r hr
  obtain ⟨ρ, hρ, hB⟩ := h r hr
  refine ⟨ρ, hρ, fun F _ _ hd J c t ϑ a b hD hc h_loc_7048 htJ theta_pos_1 h_loc_14352 hW hβ hzf hzi hδ => ?_⟩
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have h_ne_zero_73 : (𝒜.W.map (eval_sum_vars c t)).eval ϑ = 0 := by
    rwa [eval_map]
  have hW' : (derivative (𝒜.W.map (eval_sum_vars c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact het F c t ϑ hc h_loc_14352 hW
  have hN : 0 < 𝒜.W.natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [eval_parameter_polynomial, (𝒜.monic.natDegree_eq_zero).1 h0, eval₂_one] at hW
    exact one_ne_zero hW
  have hτ1 := aeval_last_neg_one hN hE hτ F
  have hBD : eval_sum_vars c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h h_loc_14352 h_ne_zero_73 hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have wed_100 := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at wed_100
  rw [ht't] at wed_100
  simp only [show t' (.inr none) = ϑ from rfl] at wed_100
  obtain ⟨u, hu, -, wed_100⟩ := wed_100
  have hη : (𝒜.W.map (eval_sum_vars c t)).eval ϑ * u = 0 := by rw [h_ne_zero_73, zero_mul]
  have hAD : eval_sum_vars c t 𝒜.D ≠ 0 := h_loc_14352
  have h_loc_4261 : ∀ f, eval_parameter_polynomial c t' 0 (ℬ.β f) / eval_sum_vars c t' ℬ.D =
      eval_parameter_polynomial c t ϑ (𝒜.β f) / eval_sum_vars c t 𝒜.D := by
    intro f
    obtain ⟨-, h_loc_23535, -⟩ := wed_100 f
    have h := h_loc_23535 (eval_parameter_polynomial c t' 0 (ℬ.β f) / eval_sum_vars c t' ℬ.D)
        (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : polynomial_grid 𝒜.W.natDegree M ζ → F),
      (∀ w, eval_sum_vars c t' ℬ.D * Z w = eval_parameter_polynomial c t' 0 (ℬ.z f w)) → ∀ w,
        Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = eval_parameter_polynomial c t ϑ (𝒜.z f i) /
            eval_sum_vars c t 𝒜.D := by
    intro f Z int_109
    obtain ⟨h_mem_1330, -, h_loc_344⟩ := wed_100 f
    obtain ⟨h1, h2, h3, h4⟩ := h_loc_344 Z int_109
    simp only [hη, neg_zero] at h1 h2 h3
    have h_ne_zero_982 : ((𝒜.β f).map (eval_sum_vars c t)).eval ϑ ≠ 0 := h_mem_1330.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · rw [show 𝒜.W.natDegree - (j : ℕ) - 1 = 0 by omega,
          show 𝒜.W.natDegree - (j : ℕ) = 1 by omega, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    rintro (j | ⟨_ | i, j⟩ | ⟨⟩)
    · rw [hinl]
      split_ifs
      exacts [Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl]
    · have h := h3 j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        exact Or.inr (Or.inl (mul_left_cancel₀ h_ne_zero_982 (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left h_ne_zero_982)
    · have h := h2 i j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        refine Or.inr (Or.inr (Or.inr ⟨i, ?_⟩))
        rw [eq_div_iff hAD, mul_comm, h, eval_map]
        rfl
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hAD)
    · rw [show (fun j => Z (.inl j)) = _ from funext hinl, hτ1, one_mul] at h4
      exact Or.inr (Or.inl h4)
  have int_109 : ∀ f w,
      eval_sum_vars c t' ℬ.D * (eval_parameter_polynomial c t' 0 (ℬ.z f w) / eval_sum_vars c t' ℬ.D) =
        eval_parameter_polynomial c t' 0 (ℬ.z f w) := fun f w => mul_div_cancel₀ _ hBD
  have h_loc_19600 : AbcStatement_1.ht (0 : F) ≤ C * J := by
    have h0 : AbcStatement_1.ht (0 : F) = 0 := by simp [AbcStatement_1.ht, Height.logHeight₁_zero]
    rw [h0]
    exact (div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)).trans theta_pos_1
  refine hB F hd J c t' 0 a b hD hc h_loc_7048 ?_ h_loc_19600 hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, theta_pos_1, htJ _]
  · rw [eval_parameter_polynomial, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := h_loc_4261 f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · exact fun w i => finite_place_eval_bound w (hzf w) (key (b w) _ (int_109 (b w)) i)
  · exact fun v i => valuation_le_one_of_coordinate v (hzi v) (key (a v) _ (int_109 (a v)) i)
  · rwa [show (fun f => eval_parameter_polynomial c t' 0 (ℬ.β f) / eval_sum_vars c t' ℬ.D) = _ from
      funext h_loc_4261]

end ExplicitBounds_1.PolynomialAlgebra_2

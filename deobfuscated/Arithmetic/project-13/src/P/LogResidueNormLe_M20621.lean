import P.PlaceSelectionHeightInequality_M18404
import P.FinitePlaceEvalBound_M75967
import P.EffectiveFormBoundMono_M70581

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open Ari_102 w_arith.V w_arith.V.SeparatingFormFamily Polynomial NumberField

theorem number_field_polynomial_condition_holds_20 : number_field_polynomial_condition_4 := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ e B δ C r ρ hE exists_unique_adic_variable_lift hτ hℬ hB F _ _ J c t ϑ a b hD hc h_loc_7048 htJ theta_pos_1 h_loc_14352 hW
      hβ hzf hzi hδ
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have h_ne_zero_73 : (𝒜.W.map (eval_nested_mv_polynomial c t)).eval ϑ = 0 := by
    rw [eval_map]
    exact hW
  have hW' : (derivative (𝒜.W.map (eval_nested_mv_polynomial c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact exists_unique_adic_variable_lift F c t ϑ hc h_loc_14352 hW
  have hN : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h | h
    · have h1 := (Polynomial.Monic.natDegree_eq_zero 𝒜.monic).1 h
      rw [eval_polynomial_mv_polynomial, h1, eval₂_one] at hW
      exact absurd hW one_ne_zero
    · exact h
  have hτ1 := aeval_last_neg_one hN hE hτ F
  have hBD : eval_nested_mv_polynomial c t' ℬ.D ≠ 0 := by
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
  have hη : (𝒜.W.map (eval_nested_mv_polynomial c t)).eval ϑ * u = 0 := by rw [h_ne_zero_73, zero_mul]
  have hAD : eval_nested_mv_polynomial c t 𝒜.D ≠ 0 := h_loc_14352
  have h_loc_4261 : ∀ f, eval_polynomial_mv_polynomial c t' 0 (ℬ.β f) / eval_nested_mv_polynomial c t' ℬ.D =
      eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D := by
    intro f
    obtain ⟨-, h_loc_23535, -⟩ := wed_100 f
    have h := h_loc_23535 (eval_polynomial_mv_polynomial c t' 0 (ℬ.β f) / eval_nested_mv_polynomial c t' ℬ.D) (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : Base 𝒜.W.natDegree M ζ → F),
      (∀ w, eval_nested_mv_polynomial c t' ℬ.D * Z w = eval_polynomial_mv_polynomial c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c t 𝒜.D := by
    intro f Z int_109
    obtain ⟨h_mem_1330, -, h_loc_344⟩ := wed_100 f
    obtain ⟨h1, h2, h3, h4⟩ := h_loc_344 Z int_109
    simp only [hη, neg_zero] at h1 h2 h3
    have h_ne_zero_982 : ((𝒜.β f).map (eval_nested_mv_polynomial c t)).eval ϑ ≠ 0 := h_mem_1330.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree, Z (.inl j) = if (j : ℕ) + 1 =
        𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · have e1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have e0 : 𝒜.W.natDegree - (j : ℕ) - 1 = 0 := by omega
        rw [e0, e1, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    intro w
    rcases w with j | ⟨_ | i, j⟩ | ⟨⟩
    · rw [hinl]
      split_ifs
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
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
  have int_109 : ∀ f w, eval_nested_mv_polynomial c t' ℬ.D * (eval_polynomial_mv_polynomial c t' 0 (ℬ.z f w) / eval_nested_mv_polynomial c t' ℬ.D) =
      eval_polynomial_mv_polynomial c t' 0 (ℬ.z f w) :=
    fun f w => by field_simp
  have h_loc_19600 : AbcStatement_1.ht (0 : F) ≤ C * J := by
    have h0 : AbcStatement_1.ht (0 : F) = 0 := by simp [AbcStatement_1.ht, Height.logHeight₁_zero]
    have hn : 0 ≤ AbcStatement_1.ht ϑ := div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)
    rw [h0]
    exact hn.trans theta_pos_1
  refine hB F J c t' 0 a b hD hc h_loc_7048 ?_ h_loc_19600 hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, theta_pos_1, htJ _]
  · rw [eval_polynomial_mv_polynomial, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := h_loc_4261 f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · intro w i
    exact finite_place_eval_bound w (hzf w) (key (b w) _ (int_109 (b w)) i)
  · intro v i
    exact valuation_le_one_of_coordinate v (hzi v) (key (a v) _ (int_109 (a v)) i)
  · rw [show (fun f => eval_polynomial_mv_polynomial c t' 0 (ℬ.β f) / eval_nested_mv_polynomial c t' ℬ.D) = _ from funext h_loc_4261]
    exact hδ

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1

end

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm
open w_arith.V.is_adapted_family (specialize weighted_witt_fraction_bound witt_homogeneous_certificate TwistedHolomorphicRepresentation)
open w_arith.V.EffectiveForm_1 (Bounded_1)
open w_arith.V.EffectiveForm_1.FiniteIndexData.polynomial_lift_condition (witt_polynomial_comparison effective_form_bound_mono)
open Fintype (card)

namespace height_bound_composition

theorem integral_coordinate_height_estimate (hL : number_field_extension_condition_5) {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' B B' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F}
    {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F} (h : IntegralCoordinateHeightBounds den num k B ρ J c z τ M)
    (hk : k ≤ k')
    (hB : B' ≤ B) (blo_104 : 0 ≤ J) : IntegralCoordinateHeightBounds den num k' B' ρ J c z τ M where
  local_log_height := ((hL F).2 B').2.2 B hB |>.trans h.local_log_height
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  det_den_ne_zero := h.det_den_ne_zero
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) blo_104)⟩

end height_bound_composition

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1

end

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm
  w_arith.V.is_adapted_family
open AbcStatement_1 (ht)
open w_arith.V.EffectiveForm_1 (Bounded_1 quot_of_size_height_bound)
open Fintype (card)

namespace polynomial_specialization_condition_4

theorem clear_common_denominator {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : graded_configuration_bound I c) (m : 𝓞 F) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = algebraMap (𝓞 F) F m * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s m * u = 1) : graded_configuration_bound I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := analytic_image_condition_3.scaled_eval_eq_support_sum (Int.castRingHom F) P D le_rfl (algebraMap (𝓞 F) F m) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * m ^ (D - a.degree) * ∏ i,
      y i ^ a i
    with hX
  have h_loc_24386 : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, hy]
  have hR := analytic_image_condition_3.scaled_eval_eq_support_sum (Int.castRingHom R) P D le_rfl (s m) fun g => u * s (y g)
  have h_le_2865 : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s m ^ (D - a.degree) * ∏ i,
      (s m * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [h_le_2865, h_loc_24386, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s m ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem log_residue_norm_le {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : log_residue_norm x ≤ lie_hom_of_commutator x := by
  have h := ((w_arith.V.is_adapted_family.number_field_polynomial_bound_holds_6 F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold log_residue_norm
  rw [div_le_iff₀ hd]
  linarith

end polynomial_specialization_condition_4

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1

end

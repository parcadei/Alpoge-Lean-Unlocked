module

public import P.AdmissibleMultiIndex_M34581

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses

open AbcStatement_1 NumberField Height MvPolynomial Module

private theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (he : e ≤ e')
    (h : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, ⟨exists_weighted_homogeneous_monic_relation, hsum⟩, ht⟩ := h
  exact ⟨H, hH, ⟨exists_weighted_homogeneous_monic_relation.trans he, hsum.trans (Nat.pow_le_pow_right two_pos he)⟩, ht⟩

private theorem lt_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (n : ℕ) : n < G n :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (n + 2))) (hG.2 n)

private theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun n => (lt_prime_power_window hG n).le) hij b

private theorem lifted_growth_product_bound {G G' : ℕ → ℕ} (hL : Lift G G') {g d N : ℕ} (hN : N ≤ (g + 1) ^ g) :
    N * d * G (G g) * (1 + G (g + d)) ≤ G' (g + d) := by
  obtain ⟨hG, hG'⟩ := hL
  set b := g + d
  have hb := lt_prime_power_window hG b
  have h_loc_1919 := lt_prime_power_window hG (G b)
  have hN' : N ≤ G (G b) := hN.trans <| (Nat.pow_le_pow_left (by omega) g).trans <|
    (Nat.pow_le_pow_right (by omega) (by omega)).trans <| (hG.2 b).trans h_loc_1919.le
  have h_le_422 : G (G g) ≤ G (G b) := hG.1 (hG.1 (by omega))
  set c := G (G b)
  calc N * d * G (G g) * (1 + G b) ≤ c * c * c * c := by gcongr <;> omega
    _ ≤ (c + 2) ^ (c + 2) := by
      rw [show c * c * c * c = c ^ 4 by ring]
      exact (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G^[3] b := hG.2 c
    _ ≤ G' b := (maj_100 hG (by norm_num) b).trans        (hG' b)

theorem diagonal_growth_estimate : size_function_condition := by
  intro h_mem_2241 G G' hL hQ hT hN g σ ν _ _ _ _ ρ hcard hρ F _ _ x v wed_100
  set D := 1 + Real.log |(discr F : ℝ)|
  have hD : 1 ≤ D := le_add_of_nonneg_right (Real.log_nonneg (by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this))
  have hsum : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  rcases le_or_gt ((G (g + finrank ℚ F) : ℝ) * D) (∑ l, ht (x l)) with h_loc_15676 | h_loc_18716
  · by_cases h_arg_10105 : coset_condition_genus g x v
    · have h_le_5658 : G g ≤ G' g := (maj_100 hL.1 (i := 1) (by norm_num) g).trans (hL.2 g)
      exact .inl (exceptional_mono_1 h_le_5658 (hN g σ ν ρ hcard hρ F x v wed_100 h_arg_10105 h_loc_15676))
    refine .inr fun a b ha hb => ?_
    have := not_lt.1 fun h => h_arg_10105 ⟨a, b, ha, hb, h⟩
    have : (0 : ℝ) ≤ faltings_coset_bound G' g (finrank ℚ F) * D := by positivity
    linarith
  refine .inr fun a b ha hb => ?_
  set d := finrank ℚ F
  have hd : (0 : ℝ) < d := by exact_mod_cast finrank_pos
  have h_loc_2086 (I : σ → σ ⊕ ν) :
      logHeight₁ (coordinate_minor x v I) ≤ d * (G (G g) * (1 + ∑ l, ht (x l))) := by
    have := hQ (G g) F (σ ⊕ ν) x _ ((hT g σ ν F ρ x v hcard hρ wed_100).2.2 I)
    rwa [ht, div_le_iff₀ hd, mul_comm] at this
  have h_loc_18314 : Fintype.card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      ((Fintype.card_le_of_embedding (Function.Embedding.inl)).trans hcard))
  have log_height_nat_cast_le_finrank_mul : ((Fintype.card (σ → σ ⊕ ν) * d * G (G g) * (1 + G (g + d)) : ℕ) : ℝ) ≤
      faltings_coset_bound G' g d := by exact_mod_cast lifted_growth_product_bound hL h_loc_18314
  push_cast at log_height_nat_cast_le_finrank_mul
  have exists_ad_nilpotent_eigenvector_of_row_pairings : 1 + ∑ l, ht (x l) ≤ (1 + G (g + d)) * D := by nlinarith
  calc adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b
      ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (coordinate_minor x v I) := h_mem_2241 F _ σ _ _ a b
    _ ≤ Fintype.card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + ∑ l, ht (x l)))) := by
      refine (Finset.sum_le_sum fun I _ => h_loc_2086 I).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ Fintype.card (σ → σ ⊕ ν) * (d * (G (G g) * ((1 + G (g + d)) * D))) := by gcongr
    _ ≤ faltings_coset_bound G' g d * D := by nlinarith
    _ ≤ _ := by linarith

end w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses

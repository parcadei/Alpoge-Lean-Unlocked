import P.FiniteIndexData_M35784

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error
open Ari_102 NumberField Module w_arith.V w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm

private def mixed_vector_of_places {F : Type} [Field F] [NumberField F] (g : InfinitePlace F → ℝ) :
    mixedEmbedding.mixedSpace F :=
  (fun w => g w.1, fun w => (g w.1 : ℂ))

private lemma mixed_embedding_norm_eq_abs {F : Type} [Field F] [NumberField F] (g : InfinitePlace F → ℝ)
    (w : InfinitePlace F) : mixedEmbedding.normAtPlace w (mixed_vector_of_places g) = |g w| := by
  rcases w.isReal_or_isComplex with hw | hw
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw]
    simp [mixed_vector_of_places, Real.norm_eq_abs]
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex hw]
    simp [mixed_vector_of_places]

private lemma integral_polynomial_extension_lemma (hI : fractional_ideal_approximation_at_infinity) {F : Type} [Field F] [NumberField F]
    (g : InfinitePlace F → ℝ) :
    ∃ u : 𝓞 F, ∀ w : InfinitePlace F,
      w (u : F) ≤ |g w| + degree_exponential_bound F ∧ |g w| - degree_exponential_bound F ≤ w (u : F) := by
  obtain ⟨u, hu, h_loc_8553⟩ := hI F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos) (by simp)
      (mixed_vector_of_places g)
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hu
  refine ⟨a, fun w => ?_⟩
  have h := h_loc_8553 w
  rw [mul_one] at h
  have hE : mixedEmbedding.normAtPlace w (mixedEmbedding F (algebraMap (𝓞 F) F a)) = w (a : F) :=
    mixedEmbedding.normAtPlace_apply w _
  have hP := mixed_embedding_norm_eq_abs g w
  have h1 := mixedEmbedding.normAtPlace_add_le w (mixed_vector_of_places g)
    (-(mixed_vector_of_places g - mixedEmbedding F (algebraMap (𝓞 F) F a)))
  have h2 := mixedEmbedding.normAtPlace_add_le w (mixedEmbedding F (algebraMap (𝓞 F) F a))
    (mixed_vector_of_places g - mixedEmbedding F (algebraMap (𝓞 F) F a))
  rw [mixedEmbedding.normAtPlace_neg, ← sub_eq_add_neg, sub_sub_cancel] at h1
  rw [add_sub_cancel] at h2
  change _ = w (algebraMap (𝓞 F) F a) at hE
  constructor <;> linarith

private lemma house_le_of_forall_infinite_place {F : Type} [Field F] [NumberField F] {x : F} {B : ℝ}
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun τ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

private lemma logarithmic_degree_growth_bound {F : Type} [Field F] [NumberField F] (n : ℕ) :
    Real.log (1 + (n + 1) * degree_exponential_bound F) ≤ (n + 2) * logarithmic_field_height F := by
  have hL : 0 ≤ log_discriminant F := by
    unfold log_discriminant
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_diff_61 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hμ : 2 ≤ degree_exponential_bound F := by
    unfold degree_exponential_bound
    have := Real.one_le_exp hL
    nlinarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmono : Real.log (1 + (n + 1) * degree_exponential_bound F) ≤ Real.log (degree_exponential_bound F * (n + 3 / 2)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hsplit : Real.log (degree_exponential_bound F * (n + 3 / 2))
      = Real.log 2 + 2 * Real.log (finrank ℚ F) + log_discriminant F + Real.log (n + 3 / 2) := by
    unfold degree_exponential_bound
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
    push_cast
    ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h3 : Real.log (n + 3 / 2) ≤ n + 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n + 3 / 2)
    linarith
  unfold logarithmic_field_height
  have height_bound_prod : 0 ≤ Real.log (finrank ℚ F) * log_discriminant F := mul_nonneg h_diff_61 hL
  nlinarith

theorem extension_number_field_polynomial_condition : exists_archimedean_dominating_combination := by
  classical
  intro hI F _ _ φ _ x
  by_cases hφ : IsEmpty φ
  · exact ⟨0, fun f => isEmptyElim f, fun _ f => isEmptyElim f⟩
  rw [not_isEmpty_iff] at hφ
  set μ := degree_exponential_bound F
  set n : ℕ := Fintype.card φ
  have hμ : 0 ≤ μ := by unfold μ degree_exponential_bound; positivity
  have hn1 : 1 ≤ n := Fintype.card_pos
  set T : ℝ := 1 + n * μ
  have hT : 0 ≤ T := by positivity
  have hmax : ∀ w : InfinitePlace F, ∃ c, ∀ f, w (x f) ≤ w (x c) := fun w => by
    obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun f => w (x f)) Finset.univ_nonempty
    exact ⟨c, fun f => hc f (Finset.mem_univ f)⟩
  choose c hc using hmax
  have h_loc_19040 : ∀ f : φ, ∃ u : 𝓞 F, ∀ w : InfinitePlace F,
      w (u : F) ≤ |if c w = f then T else 0| + μ ∧ |if c w = f then T else 0| - μ ≤ w (u : F) :=
    fun f => integral_polynomial_extension_lemma hI (fun w => if c w = f then T else 0)
  choose y hy using h_loc_19040
  refine ⟨y, fun f => ?_, fun w f => ?_⟩
  · have hle : ∀ w : InfinitePlace F, w (y f : F) ≤ 1 + (n + 1) * μ := fun w => by
      have := (hy f w).1
      split_ifs at this <;> simp [abs_of_nonneg hT] at this <;> nlinarith
    exact (Real.log_le_log (lt_max_of_lt_left one_pos)
      (max_le (by nlinarith) (house_le_of_forall_infinite_place hle))).trans (logarithmic_degree_growth_bound n)
  · set M := w (x (c w))
    have hM : 0 ≤ M := AbsoluteValue.nonneg _ _
    have h_loc_15676 : T - μ ≤ w (y (c w) : F) := by
      have := (hy (c w) w).2
      simpa [abs_of_nonneg hT] using this
    have h_loc_18716 : ∀ f' ∈ Finset.univ.erase (c w), w ((y f' : F) * x f') ≤ μ * M := fun f' hf' => by
      have eva_108 : c w ≠ f' := fun h => (Finset.ne_of_mem_erase hf') h.symm
      have := (hy f' w).1
      simp only [eva_108, ↓reduceIte, abs_zero, zero_add] at this
      rw [map_mul]
      exact mul_le_mul this (hc w f') (AbsoluteValue.nonneg _ _) hμ
    have hsum : w (∑ f' ∈ Finset.univ.erase (c w), (y f' : F) * x f') ≤
        ((n : ℝ) - 1) * (μ * M) := by
      refine (AbsoluteValue.sum_le _ _ _).trans ((Finset.sum_le_sum h_loc_18716).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ,
        Nat.cast_sub hn1, Nat.cast_one]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c w))]
    have h_loc_16003 := AbsoluteValue.add_le w.1
        ((y (c w) : F) * x (c w) + ∑ f' ∈ Finset.univ.erase (c w), (y f' : F) * x f')
      (-∑ f' ∈ Finset.univ.erase (c w), (y f' : F) * x f')
    rw [add_neg_cancel_right, AbsoluteValue.map_neg, map_mul] at h_loc_16003
    change w (y (c w) : F) * M ≤ w _ + w _ at h_loc_16003
    have := hc w f
    nlinarith

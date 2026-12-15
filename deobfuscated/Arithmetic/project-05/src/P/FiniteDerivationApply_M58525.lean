module
public import P.AbsoluteValueExtensionPoint_M73884

@[expose] public section

noncomputable section
namespace w_arith.V.bombieri_lang_height_hypothesis

theorem finite_derivation_apply {M ι : Type} [Field M] [CharZero M] (s : Finset ι) (f : ι → Derivation ℚ M M) (x : M) :
    (∑ b ∈ s, f b) x = ∑ b ∈ s, f b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih]

theorem log_deriv_det_update {M : Type} [Field M] [CharZero M] {t : ℕ} (D : Fin t → Derivation ℚ M M) (τ : Fin t → M)
    (a : Fin t) (g : M) :
    der_108 D (Function.update τ a g) =
      ((Matrix.of fun b i => D b (τ i) / τ i).updateCol a fun b => D b g / g).det := by
  unfold der_108
  congr 1
  ext b i
  by_cases h : i = a
  · subst h; simp
  · simp [h]

theorem log_derivation_eq_jacobian_ratio {M : Type} [Field M] [CharZero M] {t : ℕ} (D : Fin t → Derivation ℚ M M) (τ : Fin t → M)
    (a : Fin t) (g : M) :
    (∑ b, ((Matrix.of fun b i => D b (τ i) / τ i).adjugate a b / der_108 D τ) • D b) g / g =
      der_108 D (Function.update τ a g) / der_108 D τ := by
  rw [log_deriv_det_update, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, finite_derivation_apply]
  simp only [Derivation.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem valuation_comparison_hypothesis_holds : valuation_comparison_hypothesis := by
  classical
  intro M _ _ O t D Ξ τ₀ h_loc_6163 hJ₀
  let S := (Fintype.piFinset fun _ : Fin t => Ξ).filter fun τ => der_108 D τ ≠ 0
  have h_loc_5334 : τ₀ ∈ S := by simp [S, Fintype.mem_piFinset, h_loc_6163, hJ₀]
  obtain ⟨τ₁, hτ₁, h_loc_8096⟩ := S.exists_max_image (fun τ => O.valuation (der_108 D τ)) ⟨τ₀, h_loc_5334⟩
  let S' := S.filter fun τ => O.valuation (der_108 D τ) = O.valuation (der_108 D τ₁)
  have hS₁ : τ₁ ∈ S' := by simp [S', hτ₁]
  obtain ⟨τ, hτ, hmax⟩ := S'.exists_max_image
    (fun τ => (Finset.univ.filter fun a => O.valuation (τ a) = 1).card) ⟨τ₁, hS₁⟩
  have h_mem_1138 : τ ∈ S := (Finset.mem_filter.1 hτ).1
  have h_loc_12933 : O.valuation (der_108 D τ) = O.valuation (der_108 D τ₁) := (Finset.mem_filter.1 hτ).2
  have h_mem_2039 : ∀ a, τ a ∈ Ξ := Fintype.mem_piFinset.1 (Finset.mem_filter.1 h_mem_1138).1
  have h_le_7537 : der_108 D τ ≠ 0 := (Finset.mem_filter.1 h_mem_1138).2
  have hpos : 0 < O.valuation (der_108 D τ) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 h_le_7537
  refine ⟨τ, fun a => ∑ b, ((Matrix.of fun b i => D b (τ i) / τ i).adjugate a b / der_108 D τ) • D b, h_mem_2039, h_le_7537,
    fun a g => log_derivation_eq_jacobian_ratio D τ a g, fun a g hg => ?_⟩
  dsimp only [log_derivative_valuation_condition]
  rw [log_derivation_eq_jacobian_ratio]
  have hu : ∀ i, Function.update τ a g i ∈ Ξ := by
    intro i
    by_cases h : i = a
    · subst h; simpa using hg
    · simpa [Function.update_of_ne h] using h_mem_2039 i
  rw [Valuation.map_div]
  by_cases h0 : der_108 D (Function.update τ a g) = 0
  · rw [h0, Valuation.map_zero, zero_div]
    exact ⟨zero_le, fun _ _ => zero_lt_one⟩
  have h_subset_95 : Function.update τ a g ∈ S := by simp [S, Fintype.mem_piFinset, hu, h0]
  have hle : O.valuation (der_108 D (Function.update τ a g)) ≤ O.valuation (der_108 D τ) :=
    h_loc_12933 ▸ h_loc_8096 _ h_subset_95
  refine ⟨(div_le_one₀ hpos).2 hle, fun hna hgu => (div_lt_one₀ hpos).2 ?_⟩
  refine lt_of_le_of_ne hle fun heq => ?_
  have h_mem_230 : Function.update τ a g ∈ S' := by simp [S', h_subset_95, heq, h_loc_12933]
  have hcard := hmax _ h_mem_230
  refine absurd hcard (not_le.2 (Finset.card_lt_card ?_))
  refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨a, by simp [hgu], by simp [hna]⟩
  intro i hi
  have hi' : O.valuation (τ i) = 1 := (Finset.mem_filter.1 hi).2
  have hia : i ≠ a := fun h => hna (h ▸ hi')
  simp [Function.update_of_ne hia, hi']

end w_arith.V.bombieri_lang_height_hypothesis

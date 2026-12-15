import P.ExistsChartForParameterFiber_M53953

noncomputable section

namespace w_arith.ExtensionMatrices.abs_value_valuation_compatibility

open NumberField Matrix

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_sub_le_max_2 (w : FinitePlace F) (a b : F) : w (a - b) ≤ max (w a) (w b) := by
  simpa [sub_eq_add_neg, map_neg_eq_map] using FinitePlace.add_le w a (-b)

theorem finite_place_sum_le_of_forall_le (w : FinitePlace F) {α : Type} (s : Finset α) (f : α → F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, w (f i) ≤ C) : w (∑ i ∈ s, f i) ≤ C := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => by simpa using hC) ?_
  intro j s hj ih h
  rw [Finset.sum_insert hj]
  exact (FinitePlace.add_le w _ _).trans
    (max_le (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem local_matrix_norm_bound {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] {s N k : ℕ}
    (w : FinitePlace F) (x : ι → F) (V : Matrix σ ι F) (e : Fin s → σ → F) (r : Fin s → F)
    (Q : ℝ) (π : F) (hN1 : 1 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))
    (h_loc_1709 : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ Q)
    (hπ : w π = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) (hr : ∀ a, w (r a) ≤ 1 ∨ w (r a) = Q)
    (hc : ∀ l, ∃ c : F, w c ≤ 1 ∧ (w (x l) = 1 → w c ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ∧
      ∀ a, w ((e a ᵥ* V) l / x l - c * r a) ≤ 1)
    (Ψ : MultilinearMap F (fun _ : Fin N => σ → F) F) (hcap : multilinear_form_bound k Ψ) (b : ℝ)
    (hB : ∀ t t₀, plane_parametrization_condition w x (t₀ ᵥ* V) → (∀ i, t i = t₀ ∨ valuation_subring_derivation_condition w.1 x (t i ᵥ* V)) → w (Ψ t) ≤ Real.exp (-b))
    (a : Fin N → Fin s) :
    w (Ψ fun i => e (a i)) ≤ (Q * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ k * Real.exp (-b) := by
  have first_period_eq : (0 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by linarith
  have h_ne_zero_368 : 0 < Q := by linarith
  have h_loc_3705 : 1 ≤ Q * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
    rw [le_mul_inv_iff₀ first_period_eq, one_mul]
    exact h_loc_1709
  have ten_101 : 1 ≤ (Q * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ k := one_le_pow₀ h_loc_3705
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := Real.exp_pos (-b)
  by_cases h_loc_18716 : ∀ a, w (r a) ≤ 1
  · have exh_100 : ∀ a, valuation_subring_derivation_condition w.1 x (e a ᵥ* V) := by
      intro a l
      obtain ⟨c, hc1, -, hca⟩ := hc l
      show w _ ≤ 1
      have hsplit : (e a ᵥ* V) l / x l = ((e a ᵥ* V) l / x l - c * r a) + c * r a := by ring
      rw [hsplit]
      refine (FinitePlace.add_le w _ _).trans (max_le (hca a) ?_)
      rw [map_mul]
      exact mul_le_one₀ hc1 (apply_nonneg _ _) (h_loc_18716 a)
    have hreg : plane_parametrization_condition w x ((0 : σ → F) ᵥ* V) := fun l => by
      simp only [Matrix.zero_vecMul, Pi.zero_apply, zero_div, map_zero]
      exact ⟨first_period_eq.le, fun _ => zero_le_one⟩
    have h := hB (fun i => e (a i)) 0 hreg fun i => Or.inr (exh_100 (a i))
    exact h.trans (le_mul_of_one_le_left parabolic_lie_automorphism_exp_of_nilpotent_ad.le ten_101)
  push_neg at h_loc_18716
  obtain ⟨a1, harnack_imaginary_part⟩ := h_loc_18716
  obtain ⟨a0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun a => w (r a)) ⟨a1, Finset.mem_univ _⟩
  have h_loc_2442 : ∀ a, w (r a) ≤ w (r a0) := fun a => hmax a (Finset.mem_univ _)
  have h0 : w (r a0) = Q := (hr a0).resolve_left (not_le.2 (by linarith [h_loc_2442 a1]))
  have hr0 : r a0 ≠ 0 := by
    intro h
    rw [h, map_zero] at h0
    linarith
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact (inv_pos.2 first_period_eq).ne' hπ.symm
  set t₀ : σ → F := (r a0 * π)⁻¹ • e a0 with ht₀
  set ℓ : Fin s → σ → F := fun a => e a - (r a / r a0) • e a0 with h_arg_12439
  have h_mem_1416 : ∀ a, e a = (r a * π) • t₀ + ℓ a := by
    intro a
    funext j
    have key : r a * π * (r a0 * π)⁻¹ = r a / r a0 := by
      rw [mul_inv, div_eq_mul_inv]
      field_simp
    simp only [ht₀, h_arg_12439, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← mul_assoc, key]
    ring
  have hℓ : ∀ a, valuation_subring_derivation_condition w.1 x (ℓ a ᵥ* V) := by
    intro a l
    obtain ⟨c, -, -, hca⟩ := hc l
    show w _ ≤ 1
    have wed_100 : (ℓ a ᵥ* V) l = (e a ᵥ* V) l - r a / r a0 * (e a0 ᵥ* V) l := by
      simp [h_arg_12439, Matrix.sub_vecMul, Matrix.smul_vecMul]
    have hsplit : (ℓ a ᵥ* V) l / x l =
        ((e a ᵥ* V) l / x l - c * r a) - r a / r a0 * ((e a0 ᵥ* V) l / x l - c * r a0) := by
      rw [wed_100]
      linear_combination (-c) * div_mul_cancel₀ (r a) hr0
    rw [hsplit]
    refine (finite_place_sub_le_max_2 w _ _).trans (max_le (hca a) ?_)
    rw [map_mul]
    refine mul_le_one₀ ?_ (apply_nonneg _ _) (hca a0)
    rw [map_div₀]
    exact div_le_one_of_le₀ (h_loc_2442 a) (apply_nonneg _ _)
  have hreg : plane_parametrization_condition w x (t₀ ᵥ* V) := by
    intro l
    obtain ⟨c, hc1, hcu, hca⟩ := hc l
    have wed_100 : (t₀ ᵥ* V) l / x l = (r a0 * π)⁻¹ * (((e a0 ᵥ* V) l / x l - c * r a0) + c * r a0) := by
      simp only [ht₀, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
      ring
    have hy : w (((e a0 ᵥ* V) l / x l - c * r a0) + c * r a0) ≤ max 1 (w c * Q) := by
      exact (FinitePlace.add_le w _ _).trans (max_le_max (hca a0) (le_of_eq (by rw [map_mul, h0])))
    have hl : w ((r a0 * π)⁻¹) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) / Q := by
      rw [map_inv₀, map_mul, h0, hπ, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    have noe_100 : w ((t₀ ᵥ* V) l / x l) ≤
        max ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) / Q) ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) * w c) := by
      rw [wed_100, map_mul, hl]
      calc _ ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) / Q * max 1 (w c * Q) :=
            mul_le_mul_of_nonneg_left hy (div_pos first_period_eq h_ne_zero_368).le
        _ = _ := by
          rw [mul_max_of_nonneg _ _ (div_pos first_period_eq h_ne_zero_368).le, mul_one]
          congr 1
          rw [mul_comm (w c) Q, ← mul_assoc, div_mul_cancel₀ _ h_ne_zero_368.ne']
    refine ⟨noe_100.trans (max_le ?_ ?_), fun hu => noe_100.trans (max_le ?_ ?_)⟩
    · exact div_le_self first_period_eq.le (by linarith)
    · exact mul_le_of_le_one_right first_period_eq.le hc1
    · exact (div_le_one h_ne_zero_368).2 h_loc_1709
    · calc (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) * w c
          ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (hcu hu) first_period_eq.le
        _ = 1 := mul_inv_cancel₀ first_period_eq.ne'
  have hβ : Ψ (fun i => e (a i)) =
      ∑ S : Finset (Fin N), Ψ (S.piecewise (fun i => (r (a i) * π) • t₀) fun i => ℓ (a i)) := by
    have hsum : (fun i => e (a i)) = (fun i => (r (a i) * π) • t₀) + fun i => ℓ (a i) :=
      funext fun i => h_mem_1416 (a i)
    rw [hsum, Ψ.map_add_univ]
  have h_loc_5629 : ∀ S : Finset (Fin N), w (Ψ (S.piecewise (fun i => (r (a i) * π) • t₀) fun i => ℓ (a i))) ≤
      (Q * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ k * Real.exp (-b) := by
    intro S
    have hlo_148 : (S.piecewise (fun i => (r (a i) * π) • t₀) fun i => ℓ (a i)) =
        S.piecewise (fun i => (r (a i) * π) • (S.piecewise (fun _ => t₀) fun i => ℓ (a i)) i)
          (S.piecewise (fun _ => t₀) fun i => ℓ (a i)) := by
      funext i
      by_cases hi : i ∈ S <;> simp [hi]
    rw [hlo_148, Ψ.map_piecewise_smul, smul_eq_mul, map_mul]
    by_cases hk : k < S.card
    · rw [hcap (S.piecewise (fun _ => t₀) fun i => ℓ (a i)) S t₀ hk fun i hi => by simp [hi], map_zero,
        mul_zero]
      exact mul_nonneg (pow_nonneg (zero_le_one.trans h_loc_3705) _) parabolic_lie_automorphism_exp_of_nilpotent_ad.le
    push_neg at hk
    have h1 : w (Ψ (S.piecewise (fun _ => t₀) fun i => ℓ (a i))) ≤ Real.exp (-b) := by
      refine hB (S.piecewise (fun _ => t₀) fun i => ℓ (a i)) t₀ hreg fun i => ?_
      by_cases hi : i ∈ S
      · left
        simp [hi]
      · right
        simpa [hi] using hℓ (a i)
    have h2 : w (∏ i ∈ S, r (a i) * π) ≤ (Q * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ k := by
      rw [map_prod]
      calc ∏ i ∈ S, w (r (a i) * π) ≤ ∏ _i ∈ S, (Q * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) := by
            refine Finset.prod_le_prod₀ (fun _ _ => apply_nonneg _ _) fun i _ => ?_
            rw [map_mul, hπ]
            exact mul_le_mul_of_nonneg_right ((h_loc_2442 (a i)).trans h0.le) (by positivity)
        _ = (Q * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ S.card := Finset.prod_const _
        _ ≤ _ := pow_le_pow_right₀ h_loc_3705 hk
    exact mul_le_mul h2 h1 (apply_nonneg _ _) (pow_nonneg (zero_le_one.trans h_loc_3705) _)
  rw [hβ]
  exact finite_place_sum_le_of_forall_le w _ _ (mul_nonneg (pow_nonneg (zero_le_one.trans h_loc_3705) _) parabolic_lie_automorphism_exp_of_nilpotent_ad.le) fun S _ => h_loc_5629 S

end w_arith.ExtensionMatrices.abs_value_valuation_compatibility

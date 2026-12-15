import P.TopDifferentialForm_M12723

noncomputable section

namespace w_arith.witt_homogeneous_certificate.discriminant_error_bound

open NumberField Height MvPolynomial Module

namespace plane_curve_height_bound

theorem log_height_nat_cast_le_6 {K ι : Type*} [Field K] [AdmissibleAbsValues K] [Finite ι] (k : ι → ℕ) {N : ℕ}
    (hN : 1 ≤ N) (hk : ∀ i, k i ≤ N) :
    logHeight (fun i => (k i : K)) ≤ totalWeight K * Real.log N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have key : mulHeight (fun i => (k i : K)) ≤ (N : ℝ) ^ totalWeight K := by
    rcases eq_or_ne (fun i => (k i : K)) 0 with h | h
    · rw [h, mulHeight_zero]
      exact one_le_pow₀ hN'
    have : Nonempty ι := (Function.ne_iff.mp h).nonempty
    rw [mulHeight_eq h]
    have h_loc_1904 : (AdmissibleAbsValues.archAbsVal.map fun v : AbsoluteValue K ℝ => ⨆ i, v (k i : K)).prod ≤
        (N : ℝ) ^ totalWeight K := by
      rw [totalWeight, ← Multiset.prod_replicate, ← Multiset.map_const']
      refine Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
        fun v _ => ciSup_le fun i => (v.apply_nat_le_self (k i)).trans (by exact_mod_cast hk i)
    have hnon : ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i, v.val (k i : K) ≤ 1 := by
      have hle (v : AdmissibleAbsValues.nonarchAbsVal (K := K)) : ⨆ i, v.val (k i : K) ≤ 1 :=
        ciSup_le fun i => IsNonarchimedean.apply_natCast_le_one (by simp) (by simp)
          (AdmissibleAbsValues.isNonarchimedean v.val v.property)
      by_cases hs : (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
          ⨆ i, v.val (k i : K)).Finite
      · rw [finprod_eq_prod_of_mulSupport_subset _ hs.coe_toFinset.symm.subset]
        exact Finset.prod_le_one₀ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v.val _) fun v _ => hle v
      · rw [finprod_of_infinite_mulSupport hs]
    calc _ ≤ (N : ℝ) ^ totalWeight K * 1 :=
          mul_le_mul h_loc_1904 hnon (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
            (by positivity)
      _ = _ := mul_one _
  rw [logHeight_eq_log_mulHeight, ← Real.log_pow]
  exact Real.log_le_log (mulHeight_pos _) key


def directional_polynomial (Λ : Finset (Fin 3)) (c j : Fin 3) : Fin 3 →₀ ℕ :=
  (if c ∈ Λ then Finsupp.single c 1 else 0) + Finsupp.single j (Λ.erase c).card

theorem modular_value_eq_q_expansion {F : Type} [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (c j : Fin 3) :
    top_differential_form Λ G (c, j) = pderiv c G * monomial (directional_polynomial Λ c j) 1 := by
  unfold top_differential_form directional_polynomial
  rw [X_pow_eq_monomial]
  split_ifs <;> simp [X, monomial_mul_monomial, mul_assoc]

def transform_exponent (Λ : Finset (Fin 3)) (c j : Fin 3) (β : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
  β - directional_polynomial Λ c j + Finsupp.single c 1

theorem top_form_coeff {F : Type} [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (c j : Fin 3)
    (β : Fin 3 →₀ ℕ) (hβ : (top_differential_form Λ G (c, j)).coeff β ≠ 0) :
    (top_differential_form Λ G (c, j)).coeff β = ((transform_exponent Λ c j β c : ℕ) : F) * G.coeff (transform_exponent Λ c j β) := by
  rw [modular_value_eq_q_expansion, coeff_mul_monomial'] at hβ ⊢
  split_ifs at hβ ⊢ with h
  · rw [coeff_pderiv]
    simp [transform_exponent, mul_comm]
  · exact absurd rfl hβ

theorem coeff_ne_zero_of_top_form_coeff {F : Type} [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F)
    (c j : Fin 3) (β : Fin 3 →₀ ℕ) (hβ : (top_differential_form Λ G (c, j)).coeff β ≠ 0) :
    G.coeff (transform_exponent Λ c j β) ≠ 0 := by
  have h := hβ
  rw [top_form_coeff Λ G c j β hβ] at h
  exact right_ne_zero_of_mul h

theorem exponent_le_of_homogeneous {F : Type} [Field F] {N : ℕ} {G : MvPolynomial (Fin 3) F}
    (hG : G.IsHomogeneous N) {α : Fin 3 →₀ ℕ} (hα : G.coeff α ≠ 0) (c : Fin 3) : α c ≤ N := by
  have h := hG hα
  have h' : α.degree = N := by
    rw [← h, Finsupp.degree_eq_weight_one]
    rfl
  exact h' ▸ Finsupp.le_degree c α

end plane_curve_height_bound

open plane_curve_height_bound in
theorem plane_curve_height_estimate : plane_curve_height_bound := by
  intro N F _ _ Λ G hN hG
  classical
  let y : (Σ _ : Unit, G.support) → F := fun p => G.coeff p.2
  let π : (Σ q, (top_differential_form Λ G q).support) → Σ _ : Unit, G.support := fun p =>
    ⟨(), ⟨transform_exponent Λ p.1.1 p.1.2 p.2, mem_support_iff.mpr
      (coeff_ne_zero_of_top_form_coeff Λ G p.1.1 p.1.2 p.2 (mem_support_iff.mp p.2.2))⟩⟩
  let k : (Σ q, (top_differential_form Λ G q).support) → ℕ := fun p => transform_exponent Λ p.1.1 p.1.2 p.2 p.1.1
  have hx : (fun p : Σ q, (top_differential_form Λ G q).support => (top_differential_form Λ G p.1).coeff p.2) =
      (fun p => (k p : F)) * (y ∘ π) := by
    funext p
    exact top_form_coeff Λ G p.1.1 p.1.2 p.2 (mem_support_iff.mp p.2.2)
  have hk (p : Σ q, (top_differential_form Λ G q).support) : k p ≤ N :=
    exponent_le_of_homogeneous hG
      (coeff_ne_zero_of_top_form_coeff Λ G p.1.1 p.1.2 p.2 (mem_support_iff.mp p.2.2)) _
  unfold coeffHeight_1
  rw [hx]
  calc _ ≤ logHeight (fun p => (k p : F)) + logHeight (y ∘ π) := logHeight_mul_le _ _
    _ ≤ totalWeight F * Real.log N + logHeight y :=
        add_le_add (log_height_nat_cast_le_6 k hN hk) (logHeight_comp_le _ _)
    _ = _ := by rw [totalWeight_eq_finrank, add_comm]

end w_arith.witt_homogeneous_certificate.discriminant_error_bound

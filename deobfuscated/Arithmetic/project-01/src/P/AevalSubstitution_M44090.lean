module

public import P.HomCongruenceOfTraceNondegenerate_M87273
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2.exponential_integrability_inequality
open MvPolynomial w_arith.V.EffectiveForm_1
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (coefficient_height)
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst subfield_descent_condition)

namespace polynomial_identity_condition_7

theorem aeval_substitution {σ υ : Type} (p : σ → ℚ) (x : υ → ℚ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    aeval x (subst p P) = aeval (Sum.elim p x) P := by
  unfold subst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k h =>
    simp only [map_mul, h]
    rcases k with a | b <;> simp

theorem subst_pderiv_right {σ υ : Type} [DecidableEq υ] (p : σ → ℚ) (i : υ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    subst p (pderiv (Sum.inr i) P) = pderiv i (subst p P) := by
  unfold subst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k h =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, h]
    rcases k with a | b
    · simp
    · by_cases hb : b = i
      · subst hb
        simp
      · have hb' : (Sum.inr b : σ ⊕ υ) ≠ Sum.inr i := fun e => hb (Sum.inr_injective e)
        simp [pderiv_X_of_ne hb', pderiv_X_of_ne hb]

theorem subst_rename_sum_map {σ υ h_arg_12988 : Type} (p : σ → ℚ) (f : υ → h_arg_12988) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    subst p (rename (Sum.map id f) P) = rename f (subst p P) := by
  unfold subst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k h =>
    simp only [map_mul, h]
    rcases k with a | b <;> simp

theorem subst_iterated_pderiv {σ υ : Type} [DecidableEq υ] (p : σ → ℚ) (ℓ : List υ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    subst p (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) P) = ℓ.foldr (fun i Q => pderiv i Q) (subst p P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, subst_pderiv_right, ih]

theorem total_degree_subst_le_2 {σ υ : Type} (p : σ → ℚ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    (subst p P).totalDegree ≤ P.totalDegree := by
  unfold subst
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans (le_totalDegree hm))
  refine (totalDegree_pow _ _).trans ?_
  rcases k with a | b
  · simp
  · simp [totalDegree_X]

theorem iterated_pderiv_degree_height_le {α κ : Type} (e : α → κ) (ℓ : List α) (P : MvPolynomial κ ℤ) :
    (ℓ.foldr (fun i Q => pderiv (e i) Q) P).totalDegree ≤ P.totalDegree ∧
      coefficient_height (ℓ.foldr (fun i Q => pderiv (e i) Q) P) ≤ P.totalDegree ^ ℓ.length * coefficient_height P := by
  induction ℓ with
  | nil => simp
  | cons i ℓ ih =>
    refine ⟨(bombieri_lang_height_conjecture_1.total_degree_pderiv_le_of_le_succ _ _).trans ih.1, ?_⟩
    calc coefficient_height (pderiv (e i) (ℓ.foldr (fun i Q => pderiv (e i) Q) P))
        ≤ (ℓ.foldr (fun i Q => pderiv (e i) Q) P).totalDegree * coefficient_height (ℓ.foldr (fun i Q => pderiv (e i) Q) P) :=
          bombieri_lang_height_conjecture_1.coefficient_height_pderiv_le _ _
      _ ≤ P.totalDegree * (P.totalDegree ^ ℓ.length * coefficient_height P) := Nat.mul_le_mul ih.1 ih.2
      _ = P.totalDegree ^ (i :: ℓ).length * coefficient_height P := by rw [List.length_cons, pow_succ]; ring

end polynomial_identity_condition_7

open polynomial_identity_condition_7 in
theorem polynomial_identity_8 : polynomial_identity_condition_7 := by
  intro h_loc_11894 σ τ _ _ p U ρ ω H het eva_108 house_zero_2
  have hx' : ∃ x' : U → ℚ, (∀ t : U, (t : τ) ∈ (∅ : Finset τ) → x' t = ω t) ∧ aeval x' (subst p H) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine eva_108 (MvPolynomial.funext fun x => ?_)
    simpa [MvPolynomial.coe_aeval_eq_eval] using hc x (by simp)
  have h_mem_816 : aeval (fun t : U => ω t) (subst p H) = 0 := by
    rw [aeval_substitution]
    exact house_zero_2
  obtain ⟨ℓ, j, -, hlen, h_arg_7171⟩ := h_loc_11894 τ ℚ ℚ U ∅ (fun i => subst p (ρ i)) ω (subst p H) het hx' h_mem_816
  have hsize := iterated_pderiv_degree_height_le (Sum.inr : U → σ ⊕ U) ℓ H
  have hD : ℓ.length ≤ H.totalDegree := hlen.trans (total_degree_subst_le_2 p H)
  refine ⟨j, j.2, rename (Sum.map id Subtype.val) (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) H),
    (totalDegree_rename_le _ _).trans hsize.1, ?_, ?_⟩
  · refine (bombieri_lang_height_conjecture_1.coefficient_height_rename_le _ _).trans (hsize.2.trans (Nat.mul_le_mul_right _ ?_))
    rcases Nat.eq_zero_or_pos H.totalDegree with h0 | hpos
    · have hl : ℓ.length = 0 := by omega
      rw [h0, hl]
    · exact Nat.pow_le_pow_right hpos hD
  · have h_loc_12675 : (fun i => subst p (Function.update ρ (j : τ)
        (rename (Sum.map id Subtype.val) (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) H)) i)) =
        Function.update (fun i => subst p (ρ i)) (j : τ)
          (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) (subst p H))) := by
      funext i
      rw [Function.apply_update (fun _ => subst p) ρ (j : τ), subst_rename_sum_map, subst_iterated_pderiv]
    rw [h_loc_12675]
    exact h_arg_7171

end w_arith.V.number_field_polynomial_2.exponential_integrability_inequality

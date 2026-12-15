module

public import P.Core_M09523

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSumIntegrals
set_option linter.unusedSectionVars false
variable {V P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {Y E : (∀ v, X v) → ℚ}

def differential_membership_iff (Y E : (∀ v, X v) → ℚ) (ν k : ℕ) : (∀ v, Fin ν → X v) → ℚ :=
  ∑ σ : Fin ν → Bool,
    if #{i | σ i = true} = k then family_comparison_of_pointwise (X := fun _ => X) fun i => cond (σ i) Y E else 0

theorem power_add_eq_sum_mixed_terms (ν : ℕ) : exists_uniform_valuation_bound_of_is_algebraic ν (Y + E) = ∑ k : Fin (ν + 1), differential_membership_iff Y E ν k := by
  funext w
  have hY : ∀ x, (Y + E) x = ∑ b : Bool, cond b Y E x := fun x => by simp [Fintype.sum_bool]
  simp only [exists_uniform_valuation_bound_of_is_algebraic, differential_membership_iff, Finset.sum_apply, ite_apply, Pi.zero_apply, family_comparison_of_pointwise, hY]
  rw [Fintype.prod_sum, Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have hσ : #{i | σ i = true} < ν + 1 :=
    (card_le_univ _).trans_lt (by simp)
  rw [sum_eq_single ⟨_, hσ⟩ (fun k _ hk => if_neg fun h => hk (Fin.ext h.symm)) (by simp)]
  simp

theorem exists_integer_power_factor (hY : Integral Y) {N : ℕ} (hE : ∀ x, ∃ n : ℤ, E x = N * n) (ν k : ℕ)
    (w : ∀ v, Fin ν → X v) : ∃ n : ℤ, differential_membership_iff Y E ν k w = N ^ (ν - k) * n := by
  choose a ha using hY
  choose b hb using hE
  simp only [differential_membership_iff, Finset.sum_apply, ite_apply, Pi.zero_apply, family_comparison_of_pointwise]
  refine sum_induction _ (fun q : ℚ => ∃ n : ℤ, q = N ^ (ν - k) * n)
    (fun _ _ ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, by rw [hm, hn]; push_cast; ring⟩) ⟨0, by simp⟩
    fun σ _ => ?_
  split_ifs with hσ
  · refine ⟨(∏ i ∈ {i | σ i = true}, a fun v => w v i) *
      ∏ i ∈ {i | ¬σ i = true}, b fun v => w v i, ?_⟩
    have hc : #{i | ¬σ i = true} = ν - k := by
      have := card_filter_add_card_filter_not (s := univ) fun i : Fin ν => σ i = true
      simp only [card_univ, Fintype.card_fin] at this
      omega
    simp only [Bool.cond_eq_ite, ite_apply, prod_ite, ha, hb, prod_mul_distrib, prod_const, hc]
    push_cast
    ring
  · exact ⟨0, by simp⟩

theorem abs_mixed_coefficient_le_pow {M : ℝ} (hM : ∀ x, |(Y x : ℝ)| + |(E x : ℝ)| ≤ M) (ν k : ℕ)
    (w : ∀ v, Fin ν → X v) : |(differential_membership_iff Y E ν k w : ℝ)| ≤ M ^ ν := by
  calc _ ≤ ∏ i : Fin ν, ∑ b : Bool, |((cond b Y E fun v => w v i : ℚ) : ℝ)| := by
        rw [Fintype.prod_sum]
        simp only [differential_membership_iff, Finset.sum_apply, ite_apply, Pi.zero_apply, family_comparison_of_pointwise, Rat.cast_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
        split_ifs <;> simp [abs_prod] <;> positivity
    _ ≤ ∏ _i : Fin ν, M :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
          fun _ _ => by simpa [Fintype.sum_bool] using hM _
    _ = M ^ ν := by simp

theorem flat_mixed_coefficient_bound (F : MonotoneTensorFunctional P) (y : V → P) {β η : ℝ}
    (hY : Y ≠ 0 → F.val (is_term_eval_section Y y) ≤ β - η) (hE : E ≠ 0 → F.val (is_term_eval_section E y) ≤ β)
    {ν k : ℕ} (h : differential_membership_iff Y E ν k ≠ 0) :
    F.val (is_term_eval_section (differential_membership_iff Y E ν k) y) ≤ ν * (β + F.g y * Real.log 2) - k * η := by
  refine (F.bound_of_disjoint_prime_supports _ y (s := ν * β - k * η) (fun σ hT => ?_) h).trans (le_of_eq ?_)
  · split_ifs at hT ⊢ with hσ
    · have eva_108 : ∀ i, cond (σ i) Y E ≠ 0 := fun i hi =>
        hT (funext fun z => prod_eq_zero (mem_univ i) (congrFun hi _))
      rw [F.family_comparison_of_pointwise _ eva_108]
      calc ∑ i, F.val (is_term_eval_section (cond (σ i) Y E) y)
          ≤ ∑ i : Fin ν, (β - if σ i = true then η else 0) :=
            sum_le_sum fun i _ => by
              have := eva_108 i
              cases hi : σ i <;> simp only [hi, cond_true, cond_false] at this ⊢
              · simpa using hE this
              · simpa using hY this
        _ = ν * β - k * η := by simp [sum_sub_distrib, sum_ite, hσ]
    · exact absurd rfl hT
  · simp [Real.log_pow]
    ring

theorem valuation_sub_le_add_log_two (F : MonotoneTensorFunctional P) (y : V → P) {T : (∀ v, X v) → ℚ}
    (hY : Y ≠ 0 → F.val (is_term_eval_section Y y) ≤ F.val (is_term_eval_section T y)) (h : T - Y ≠ 0) :
    F.val (is_term_eval_section (T - Y) y) ≤ F.val (is_term_eval_section T y) + F.g y * Real.log 2 := by
  have hs : T - Y = ∑ b : Bool, cond b T ((-1 : ℚ) • Y) := by
    simp [Fintype.sum_bool, sub_eq_add_neg]
  rw [hs] at h ⊢
  refine (F.bound_of_disjoint_prime_supports _ y (s := F.val (is_term_eval_section T y)) (fun b hb => ?_) h).trans (by simp)
  cases b
  · rw [cond_false, F.smul (by norm_num)]
    exact hY fun h0 => hb (by rw [h0, smul_zero]; rfl)
  · exact le_rfl

end Ari_102.FiniteConfigurations.FiniteSumIntegrals

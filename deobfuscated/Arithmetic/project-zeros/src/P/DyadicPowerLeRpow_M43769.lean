module

public import P.SiegelValueLeOfPolynomialMap_M86327
import P.PrimeIdealExtensionStep_M44361

@[expose] public section

open Finset

namespace Ari_102.ProjectiveKobayashiChain

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {M : Type} [Fintype M] [DecidableEq M] {P : Type} (F : MonotoneTensorFunctional P)

noncomputable def finset_weight (y : V → P) (S : Finset V) : ℝ := F.g fun v : S => y v

theorem finset_weight_univ (y : V → P) : finset_weight F y univ = F.g y :=
  F.value_eq_of_range_eq (Set.ext fun _ => ⟨fun ⟨v, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨⟨v, mem_univ v⟩, h⟩⟩)

def dyadic_power_le_rpow (S : Finset V) (T : M → (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  ∑ m, if ∀ u ∈ S, (z u).2 = m then T m fun v => (z v).1 else 0

theorem dyadic_evaluation_of_constant {S : Finset V} (hS : S.Nonempty) (T : M → (∀ v, X v) → ℚ)
    {z : ∀ v, X v × M} {m : M}
    (h : ∀ u ∈ S, (z u).2 = m) : dyadic_power_le_rpow S T z = T m fun v => (z v).1 := by
  obtain ⟨u₀, h_mem_1062⟩ := hS
  have e : ∀ m', (∀ u ∈ S, (z u).2 = m') ↔ m = m' := fun m' =>
    ⟨fun h' => (h u₀ h_mem_1062).symm.trans (h' u₀ h_mem_1062), fun e u hu => e ▸ h u hu⟩
  simp [dyadic_power_le_rpow, e]

theorem dyadic_factor_eq_zero_of_ne {S : Finset V} (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {u v : V}
    (hu : u ∈ S) (wed_100 : v ∈ S) (h : (z u).2 ≠ (z v).2) : dyadic_power_le_rpow S T z = 0 :=
  sum_eq_zero fun _ _ => if_neg fun h' => h ((h' u hu).trans (h' v wed_100).symm)

theorem eval_bound_insert (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    (q : V) :
    F.val (is_term_eval_section (dyadic_power_le_rpow (insert q S) T) y) ≤
      F.val (is_term_eval_section (dyadic_power_le_rpow S T) y) +
        (finset_weight F y (insert q S) - finset_weight F y S) * Real.log (Fintype.card M) := by
  have hc : ∀ x, dyadic_power_le_rpow S T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (x u).2 = (x v).2 :=
    fun x hx u hu v wed_100 => by_contra fun h => hx (dyadic_factor_eq_zero_of_ne T hu wed_100 h)
  refine le_trans ?_ (F.tensor_value_of_common_color (dyadic_power_le_rpow S T) y S hS (fun _ a => a.2) hc q)
  refine F.exists_residue_specialization (BasedComparisonFamily.sub' (fun _ a => (a, a.2)) fun x => ?_) y
  dsimp only
  split_ifs with hq
  · unfold dyadic_power_le_rpow
    refine sum_congr rfl fun m _ => if_congr ⟨fun h u hu => h u (mem_insert_of_mem hu),
      fun h u hu => ?_⟩ rfl rfl
    obtain rfl | hu := mem_insert.1 hu
    · obtain ⟨u₀, h₀⟩ := hS
      exact (hq u₀ h₀).symm.trans (h u₀ h₀)
    · exact h u hu
  · exact sum_eq_zero fun _ _ => if_neg fun h => hq fun u hu =>
      (h u (mem_insert_of_mem hu)).trans (h q (mem_insert_self q S)).symm

theorem eval_bound_union (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    (B : Finset V) :
    F.val (is_term_eval_section (dyadic_power_le_rpow (B ∪ S) T) y) ≤
      F.val (is_term_eval_section (dyadic_power_le_rpow S T) y) +
        (finset_weight F y (B ∪ S) - finset_weight F y S) * Real.log (Fintype.card M) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert q B _ ih =>
    rw [insert_union]
    have := eval_bound_insert F T y (S := B ∪ S) (hS.mono subset_union_right) q
    linarith

theorem based_comparison_of_product [Nonempty V] (T : M → (∀ v, X v) → ℚ) :
    BasedComparisonFamily (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Equiv.Perm M) univ) (family_comparison_of_pointwise (X := fun _ : M => X) T))
      (family_comparison_of_pointwise (X := fun (_ : M) v => X v × M) fun _ => dyadic_power_le_rpow univ T) := by
  refine BasedComparisonFamily.sub' (fun _ a i => (a.2 (a.1 i), a.1 i)) fun z => ?_
  dsimp only [exists_bounded_integer_kernel_generators, family_comparison_of_pointwise, finite_product_integrality]
  split_ifs with h
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    rw [one_mul, ← Equiv.prod_comp (z v₀).1 fun m => T m fun v => (z v).2 m]
    refine prod_congr rfl fun i _ => ?_
    rw [dyadic_evaluation_of_constant univ_nonempty T (z := fun v => ((z v).2 ((z v).1 i), (z v).1 i))
      (m := (z v₀).1 i) fun u _ => by rw [h u (mem_univ _) v₀ (mem_univ _)]]
    exact congrArg _ (funext fun v => by dsimp only; rw [h v (mem_univ _) v₀ (mem_univ _)])
  · push_neg at h
    obtain ⟨u, -, v, -, huv⟩ := h
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 huv
    rw [zero_mul]
    refine Eq.symm (prod_eq_zero (mem_univ i) (dyadic_factor_eq_zero_of_ne T (mem_univ u) (mem_univ v) ?_))
    exact hi

theorem le_log_factorial (N : ℕ) : N * Real.log N - N ≤ Real.log N.factorial := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h := Real.log_le_log (div_pos hp hf) (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg N) N)
  rw [Real.log_div hp.ne' hf.ne', Real.log_pow, Real.log_exp] at h
  linarith

theorem exists_eval_ge_log_card_sub_one [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (is_term_eval_section (T m) y)) :
    s + F.g y * (Real.log (Fintype.card M) - 1) ≤ F.val (is_term_eval_section (dyadic_power_le_rpow univ T) y) := by
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  obtain ⟨m⟩ := ‹Nonempty M›
  obtain ⟨x, hx⟩ := Function.ne_iff.1 (hT m)
  have hs : dyadic_power_le_rpow univ T ≠ 0 := fun h0 => hx (by
    simpa [h0] using (dyadic_evaluation_of_constant univ_nonempty T (z := fun v => (x v, m)) fun _ _ => rfl).symm)
  have key := F.exists_residue_specialization (based_comparison_of_product T) y
  rw [F.mul _ _ y (finite_assignment_bound _) (product_form_ne_zero hT), F.eval_section_val, F.family_comparison_of_pointwise _ hT,
    F.family_comparison_of_pointwise _ fun _ => hs, Fintype.card_perm, sum_const, card_univ, nsmul_eq_mul,
    show (F.g fun v : (univ : Finset V) => y v) = F.g y from finset_weight_univ F y] at key
  have hsum : (Fintype.card M : ℝ) * s ≤ ∑ m, F.val (is_term_eval_section (T m) y) := by
    simpa using card_nsmul_le_sum univ (fun m => F.val (is_term_eval_section (T m) y)) s fun m _ => (h m).2
  have hM : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hM
  linarith [mul_le_mul_of_nonneg_left (le_log_factorial (Fintype.card M)) (F.g_nonneg_1 y)]

theorem based_comparison_tensor_power [Nonempty V] (T : M → (∀ v, X v) → ℚ) (n : ℕ) :
    BasedComparisonFamily (dyadic_power_le_rpow univ fun w : Fin n → M => family_comparison_of_pointwise (X := fun _ : Fin n => X) fun i => T (w i))
      (exists_uniform_valuation_bound_of_is_algebraic n (dyadic_power_le_rpow univ T)) := by
  refine BasedComparisonFamily.sub' (fun _ a i => (a.1 i, a.2 i)) fun z => ?_
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases h : ∀ u, (z u).2 = (z v₀).2
  · rw [dyadic_evaluation_of_constant univ_nonempty _ fun u _ => h u]
    dsimp only [family_comparison_of_pointwise, exists_uniform_valuation_bound_of_is_algebraic]
    exact prod_congr rfl fun i _ =>
      (dyadic_evaluation_of_constant univ_nonempty T (z := fun v => ((z v).1 i, (z v).2 i)) (m := (z v₀).2 i)
        fun u _ => congrFun (h u) i).symm
  · push_neg at h
    obtain ⟨u, hu⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [dyadic_factor_eq_zero_of_ne _ (mem_univ u) (mem_univ v₀) hu]
    dsimp only [exists_uniform_valuation_bound_of_is_algebraic]
    refine Eq.symm (prod_eq_zero (mem_univ i) (dyadic_factor_eq_zero_of_ne T (mem_univ u) (mem_univ v₀) ?_))
    exact hi

theorem exists_eval_ge_log_card [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (is_term_eval_section (T m) y)) :
    s + F.g y * Real.log (Fintype.card M) ≤ F.val (is_term_eval_section (dyadic_power_le_rpow univ T) y) := by
  refine FinitePolynomialFamilies.le_of_all_nat_mul_le_add (c := F.g y) fun n => ?_
  have hw : ∀ w : Fin n → M, family_comparison_of_pointwise (X := fun _ : Fin n => X) (fun i => T (w i)) ≠ 0 ∧
      n * s ≤ F.val (is_term_eval_section (family_comparison_of_pointwise (X := fun _ : Fin n => X) fun i => T (w i)) y) := fun w => by
    refine ⟨product_form_ne_zero fun i => (h (w i)).1, ?_⟩
    rw [F.family_comparison_of_pointwise _ fun i => (h (w i)).1]
    simpa using card_nsmul_le_sum univ (fun i => F.val (is_term_eval_section (T (w i)) y)) s fun i _ => (h (w i)).2
  have h1 := exists_eval_ge_log_card_sub_one F _ y hw
  have h2 := F.exists_residue_specialization (based_comparison_tensor_power T n) y
  rw [F.pow] at h2
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem weight_log_card_le_value [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V}
    (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (is_term_eval_section (T m) y)) :
    s + finset_weight F y S * Real.log (Fintype.card M) ≤ F.val (is_term_eval_section (dyadic_power_le_rpow S T) y) := by
  haveI : Nonempty V := ⟨hS.choose⟩
  have h1 := eval_bound_union F T y hS univ
  rw [union_eq_left.2 (subset_univ S), finset_weight_univ] at h1
  linarith [exists_eval_ge_log_card F T y h]

end Ari_102.ProjectiveKobayashiChain

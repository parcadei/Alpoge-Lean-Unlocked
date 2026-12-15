module
public import P.WittEvaluationSubmoduleLaws_M67324
public import Mathlib

@[expose] public section

namespace w_arith.V.SeparatingFormFamily
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 Polynomial

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem iterate_verschiebung_coeff_eq_zero_1 (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem iterate_verschiebung_coeff_self (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

theorem mul_iterate_verschiebung (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply (⇑WittVector.verschiebung) j d, ih,
      Function.iterate_succ_apply' (⇑WittVector.frobenius), Function.iterate_succ_apply (⇑WittVector.verschiebung)]
    congr 1
    rw [mul_comm _ d, WittVector.verschiebung_mul_frobenius, mul_comm]

theorem iterate_frobenius_coeff_zero_1 [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

def restrict_series_degree (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

def witt_component (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

theorem restrict_add_witt_component (a : WittVector p S) (j : ℕ) : restrict_series_degree a j + witt_component a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [restrict_series_degree, witt_component, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [restrict_series_degree, witt_component, WittVector.coeff_mk]; split_ifs <;> simp

theorem witt_component_eq_iterate_verschiebung (a : WittVector p S) (j : ℕ) :
    witt_component a j = (⇑WittVector.verschiebung)^[j] ((witt_component a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [witt_component, WittVector.coeff_mk, hi]

theorem coeff_add_iterate_verschiebung (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      restrict_series_degree y j + (⇑WittVector.verschiebung)^[j] ((witt_component y j).shift j + e) := by
    rw [iterate_map_add, ← witt_component_eq_iterate_verschiebung, ← add_assoc, restrict_add_witt_component]
  rw [hsum, WittVector.coeff_add_of_disjoint, iterate_verschiebung_coeff_self, WittVector.add_coeff_zero,
    WittVector.shift_coeff]
  · simp [restrict_series_degree, witt_component, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (iterate_verschiebung_coeff_eq_zero_1 _ hi)
    · exact Or.inl (by simp [restrict_series_degree, WittVector.coeff_mk, hi])

theorem eval_coeff_zero_congr (f : (WittVector p S)[X]) {a b : WittVector p S} (h : a.coeff 0 = b.coeff 0) :
    (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  have hp : ∀ m : ℕ, (a ^ m).coeff 0 = (b ^ m).coeff 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero]
    | succ m ih => rw [pow_succ, pow_succ, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, ih, h]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [eval_add, eval_add, WittVector.add_coeff_zero, WittVector.add_coeff_zero, hf, hg]
  | monomial m r => rw [eval_monomial, eval_monomial, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, hp]

theorem witt_eval_coeff_taylor [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ} (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (restrict_series_degree θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  have prime_bound_le : (witt_component θ j).coeff 0 = 0 := by simp [witt_component, WittVector.coeff_mk, hj]
  have hd : ((witt_component θ j).shift j).coeff 0 = θ.coeff j := by
    simp [WittVector.shift_coeff, witt_component, WittVector.coeff_mk]
  obtain ⟨k, hk⟩ := binomExpansion g (restrict_series_degree θ j) (witt_component θ j)
  have key : g.eval θ = g.eval (restrict_series_degree θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (restrict_series_degree θ j) + k * witt_component θ j) *
        (witt_component θ j).shift j) := by
    rw [← mul_iterate_verschiebung, ← witt_component_eq_iterate_verschiebung]
    conv_lhs => rw [← restrict_add_witt_component θ j]
    rw [hk]; ring
  have hw : ((derivative g).eval (restrict_series_degree θ j) + k * witt_component θ j).coeff 0 = ((derivative g).eval θ).coeff 0 := by
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, prime_bound_le, mul_zero, add_zero]
    exact eval_coeff_zero_congr _ (by simp [restrict_series_degree, WittVector.coeff_mk, hj])
  rw [key, coeff_add_iterate_verschiebung, WittVector.mul_coeff_zero, iterate_frobenius_coeff_zero_1, hd, hw]

end Witt

def affine_recursive_degree_bound (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * affine_recursive_degree_bound G c j

theorem recursive_degree_bound_mono_1 (G c : ℕ) : Monotone (affine_recursive_degree_bound G c) :=
  monotone_nat_of_le_succ fun j => by
    show affine_recursive_degree_bound G c j ≤ 2 * c + (G + 1) * affine_recursive_degree_bound G c j
    nlinarith [Nat.zero_le (affine_recursive_degree_bound G c j), Nat.zero_le G]

theorem prime_field_of_elimination (hs : polynomial_elimination_condition_70) : polynomial_lifting_property_1 := by
  intro G c n
  refine ⟨affine_recursive_degree_bound G c n, ?_⟩
  intro p _ K _ _ η S _ _ x g θ u hG hg scaled_root_bound hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, h_loc_13410, -, int, h_arg_4944, mulI, -⟩ := hs p K n η S x
  have h_loc_17822 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → bounded_adjoin_representation p K n x a z → bounded_adjoin_representation p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have h_loc_6313 : ∀ a : ℕ, bounded_adjoin_representation p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have h_loc_22330 : ∀ {a : ℕ} {z : WittVector p S}, bounded_adjoin_representation p K n x a z → ∀ m : ℕ,
      bounded_adjoin_representation p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have finite_matrix_condition_63 : ∀ {a : ℝ} {y : S}, y ∈ witt_evaluation_submodule p K n x a → ∀ m : ℕ, y ^ m ∈ witt_evaluation_submodule p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact h_loc_13410 _ _ _ _ ih hy
  have h_loc_22830 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, bounded_adjoin_representation p K n x C (f k)) →
      bounded_adjoin_representation p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (bounded_adjoin_representation p K n x C) (fun a b ha hb => (h_arg_4944 C a b ha hb).1) (h_loc_6313 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ witt_evaluation_submodule p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := finite_matrix_condition_63 h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ witt_evaluation_submodule p K n x (affine_recursive_degree_bound G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show affine_recursive_degree_bound G c 0 = c from rfl]
      exact h1
    | succ i =>
      have h_loc_10794 : bounded_adjoin_representation p K n x (affine_recursive_degree_bound G c i) (restrict_series_degree θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [restrict_series_degree, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast recursive_degree_bound_mono_1 G c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [restrict_series_degree, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have exi_115 : bounded_adjoin_representation p K n x (c + G * affine_recursive_degree_bound G c i : ℕ) (g.eval (restrict_series_degree θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine h_loc_22830 _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact h_loc_17822 (by gcongr) (mulI _ _ _ _ (hg k) (h_loc_22330 h_loc_10794 k))
      have local_valuation_transfer_of_variable_family := witt_eval_coeff_taylor (j := i + 1) g θ (by omega)
      rw [scaled_root_bound] at local_valuation_transfer_of_variable_family
      simp only [WittVector.zero_coeff] at local_valuation_transfer_of_variable_family
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have h_loc_16978 : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (restrict_series_degree θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * local_valuation_transfer_of_variable_family.symm - θ.coeff (i + 1) * hD
      rw [h_loc_16978]
      refine Submodule.neg_mem _ ?_
      have hm := h_loc_13410 _ _ _ _ (hu0 (i + 1) hj) (exi_115 (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * affine_recursive_degree_bound G c i) ≤ affine_recursive_degree_bound G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * affine_recursive_degree_bound G c i
        nlinarith [Nat.zero_le (affine_recursive_degree_bound G c i)]
      calc _ = ((c + (c + G * affine_recursive_degree_bound G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast recursive_degree_bound_mono_1 G c hj.le) (main j hj)

theorem prime_field_condition_6 : polynomial_lifting_property_1 := prime_field_of_elimination witt_evaluation_submodule_laws

end w_arith.V.SeparatingFormFamily

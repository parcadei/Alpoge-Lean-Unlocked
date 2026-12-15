module

public import P.FgAdjoinAndIsTranscendenceBasis_M85628

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

def tensor_functional_estimate_2 (F : MonotoneTensorFunctional P) (ℓ : ℕ) (G : ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) (r : ℝ) : Prop :=
  ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ), (∀ j, rational_functional_condition ℓ (m j) (t j)) ∧ T = ∑ j, t j ∧
    ∑ j, Real.exp ((F.val (is_term_eval_section (t j) y) - m j) / G) ≤ Real.exp (r / G)

variable {F : MonotoneTensorFunctional P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {r s : ℝ}

theorem kernel_generator_map_sum {ι : Type} [Fintype ι] (S : (∀ v, X v) → ℚ) (t : ι → (∀ v, Y v) → ℚ) :
    exists_bounded_integer_kernel_generators S (∑ j, t j) = ∑ j, exists_bounded_integer_kernel_generators S (t j) := funext fun z => by simp [exists_bounded_integer_kernel_generators, mul_sum]

theorem kernel_generators_sum {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    exists_bounded_integer_kernel_generators (∑ j, t j) T = ∑ j, exists_bounded_integer_kernel_generators (t j) T := funext fun z => by simp [exists_bounded_integer_kernel_generators, sum_mul]

namespace tensor_functional_estimate_2

theorem tensor_estimate_sum {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (m : ι → ℤ) (h : ∀ j, rational_functional_condition ℓ (m j) (t j))
    (hr : ∑ j, Real.exp ((F.val (is_term_eval_section (t j) y) - m j) / G) ≤ Real.exp (r / G)) : tensor_functional_estimate_2 F ℓ G y (∑ j, t j) r := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨_, fun j => t (e j), fun j => m (e j), fun j => h _, (e.sum_comp t).symm,
    (e.sum_comp fun j => Real.exp ((F.val (is_term_eval_section (t j) y) - m j) / G)).trans_le hr⟩

theorem exists_bounded_local_ideal_expansion (r : ℝ) : tensor_functional_estimate_2 F ℓ G y (0 : (∀ v, X v) → ℚ) r :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, by simpa using (Real.exp_pos _).le⟩

theorem parametrization_of_codim_one {m : ℤ} (h : rational_functional_condition ℓ m S) : tensor_functional_estimate_2 F ℓ G y S (F.val (is_term_eval_section S y) - m) :=
  ⟨1, fun _ => S, fun _ => m, fun _ => h, by simp, by simp⟩

theorem exists_tensor_functional_estimate (S : (∀ v, X v) → ℚ) : ∃ r, tensor_functional_estimate_2 F ℓ G y S r :=
  let ⟨_, hm⟩ := exists_rational_functional_bound (ℓ := ℓ) S
  ⟨_, parametrization_of_codim_one hm⟩

theorem pol_100 {ι : Type} [Fintype ι] {x : ι → (∀ v, X v) → ℚ} {w : ι → ℝ} (h : ∀ i, tensor_functional_estimate_2 F ℓ G y (x i) (w i))
    (hr : ∑ i, Real.exp (w i / G) ≤ Real.exp (r / G)) : tensor_functional_estimate_2 F ℓ G y (∑ i, x i) r := by
  choose J t m hm ht hw using h
  have hx : ∑ i, x i = ∑ p : Σ i, Fin (J i), t p.1 p.2 := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => ht i
  rw [hx]
  refine tensor_estimate_sum _ (fun p => m p.1 p.2) (fun p => hm _ _) (le_trans ?_ hr)
  rw [Fintype.sum_sigma]
  exact sum_le_sum fun i _ => hw i

variable (hne_106 : 0 < G)
include hne_106

theorem mono (h : tensor_functional_estimate_2 F ℓ G y S r) (hr : r ≤ s) : tensor_functional_estimate_2 F ℓ G y S s :=
  let ⟨J, t, m, hm, ht, hw⟩ := h
  ⟨J, t, m, hm, ht, hw.trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hr hne_106.le))⟩

theorem map (L : ((∀ v, Y v) → ℚ) → (∀ v, X v) → ℚ) (hL : ∀ J (t : Fin J → _), L (∑ j, t j) = ∑ j, L (t j))
    {k : ℤ} {c : ℝ} (hk : ∀ m t, rational_functional_condition ℓ m t → rational_functional_condition ℓ (m + k) (L t))
    (hc : ∀ t, F.val (is_term_eval_section (L t) y) ≤ F.val (is_term_eval_section t y) + c) (h : tensor_functional_estimate_2 F ℓ G y T r) :
    tensor_functional_estimate_2 F ℓ G y (L T) (r + (c - k)) := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  refine ⟨J, fun j => L (t j), fun j => m j + k, fun j => hk _ _ (hm j), hL J t, ?_⟩
  rw [add_div, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← Real.exp_add, ← add_div, Real.exp_le_exp]
  refine div_le_div_of_nonneg_right ?_ hne_106.le
  push_cast
  linarith [hc (t j)]

theorem prime_condition_mono (h : tensor_comparison S T) (hT : tensor_functional_estimate_2 F ℓ G y T r) : tensor_functional_estimate_2 F ℓ G y S r := by
  obtain ⟨A, hA⟩ := h
  rw [show S = map_sum_bilinear_columns (fun v a b => (A v a b : ℚ)) T from funext hA]
  simpa using hT.map hne_106 (map_sum_bilinear_columns fun v a b => (A v a b : ℚ)) (fun _ => bilinear_columns_sum _ _) (k := 0) (c := 0)
    (fun m t h => by simpa using h.map_sum_bilinear_columns A) fun t => by simpa using F.exists_residue_specialization ⟨_, fun _ => rfl⟩ y

theorem smul (c : ℚ) (h : tensor_functional_estimate_2 F ℓ G y S r) : tensor_functional_estimate_2 F ℓ G y (c • S) (r - padicValRat ℓ c) := by
  by_cases hc : c = 0
  · simpa [hc] using exists_bounded_local_ideal_expansion r
  simpa [sub_eq_add_neg] using h.map hne_106 (c • ·) (fun _ _ => smul_sum) (c := 0) (fun m t h => h.smul c)
    fun t => by simp [F.smul hc]

protected theorem exists_bounded_integer_kernel_generators (hS : tensor_functional_estimate_2 F ℓ G y S r) (hT : tensor_functional_estimate_2 F ℓ G y T s) : tensor_functional_estimate_2 F ℓ G y (exists_bounded_integer_kernel_generators S T) (r + s) := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := hS
  rw [kernel_generators_sum]
  refine pol_100 (w := fun j => s + (F.val (is_term_eval_section (t j) y) - m j)) (fun j => ?_) ?_
  · exact hT.map hne_106 (exists_bounded_integer_kernel_generators (t j)) (fun _ => kernel_generator_map_sum _) (fun k u hu => add_comm (m j) k ▸ (hm j).exists_bounded_integer_kernel_generators hu)
      fun u => (F.mat_101 _ _ y).trans_eq (add_comm _ _)
  · simp only [add_div, Real.exp_add, ← mul_sum]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le

theorem tensor_estimate_one (h : ∀ x, S x = 1) : tensor_functional_estimate_2 F ℓ G y S 0 := by
  have h1 : tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic 0 S) 0 := by
    simpa [F.pow] using parametrization_of_codim_one (F := F) (G := G) (y := y)
      (rational_functional_condition.regular_of_integral_fraction (ℓ := ℓ) (S := exists_uniform_valuation_bound_of_is_algebraic 0 S) fun _ => ⟨1, by simp [exists_uniform_valuation_bound_of_is_algebraic]⟩)
  exact h1.prime_condition_mono hne_106 (tensor_comparison.sub' (fun _ _ => Fin.elim0) fun x => by simp [h, exists_uniform_valuation_bound_of_is_algebraic])

private theorem prime_bound_finset_combination {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ} (h : ∀ i, tensor_functional_estimate_2 F ℓ G y (T i) (r i)) (s : Finset ι) :
    tensor_functional_estimate_2 F ℓ G y (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => exact tensor_estimate_one hne_106 fun _ => prod_empty
  | insert j s hj ih =>
    rw [sum_insert hj]
    exact ((h j).exists_bounded_integer_kernel_generators hne_106 ih).prime_condition_mono hne_106 (tensor_comparison.sub' (fun _ x => (x j, x)) fun z => prod_insert hj)

protected theorem family_comparison_of_pointwise {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ} (h : ∀ i, tensor_functional_estimate_2 F ℓ G y (T i) (r i)) :
    tensor_functional_estimate_2 F ℓ G y (family_comparison_of_pointwise T) (∑ i, r i) := prime_bound_finset_combination hne_106 h univ

protected theorem exists_uniform_valuation_bound_of_is_algebraic (h : tensor_functional_estimate_2 F ℓ G y S r) (n : ℕ) : tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic n S) (n * r) := by
  simpa [tensor_power_eq_family_comparison] using tensor_functional_estimate_2.family_comparison_of_pointwise hne_106 (X := fun _ : Fin n => X) fun _ => h

theorem negative_padic_valuation_bound (h : tensor_functional_estimate_2 F ℓ G y S r) {x : ∀ v, X v} (hx : S x ≠ 0) : -(padicValRat ℓ (S x) : ℝ) ≤ r := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  obtain ⟨j, hj⟩ := exists_valuation_le_sum_valuation hm hx
  have h1 := (single_le_sum (f := fun j => Real.exp ((F.val (is_term_eval_section (t j) y) - m j) / G))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ j)).trans hw
  rw [Real.exp_le_exp, div_le_div_iff_of_pos_right hne_106] at h1
  have h2 : (m j : ℝ) ≤ padicValRat ℓ ((∑ j, t j) x) := by exact_mod_cast hj
  linarith [F.nonneg_of_invariant_approximation (is_term_eval_section (t j) y)]

end tensor_functional_estimate_2

section submodule_dimension_bound_of_span
variable (hne_106 : 0 < G)
include hne_106

private theorem log_sum_exp_functional_bound {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ} (hm : ∀ j, rational_functional_condition ℓ (m j) (t j))
    (h0 : ∑ j, t j ≠ 0) :
    tensor_functional_estimate_2 F ℓ G y (∑ j, t j) (G * Real.log (∑ j, Real.exp ((F.val (is_term_eval_section (t j) y) - m j) / G))) := by
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  refine ⟨J, t, m, hm, rfl, le_of_eq ?_⟩
  rw [mul_div_cancel_left₀ _ hne_106.ne', Real.exp_log (sum_pos (fun _ _ => Real.exp_pos _) ⟨j, hj⟩)]

theorem tensor_functional_estimate_2.log_functional_le_of_estimate (h : tensor_functional_estimate_2 F ℓ G y S r) (h0 : S ≠ 0) : weighted_tensor_functional F ℓ G S y ≤ r := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  set s : Finset (Fin J) := {j | t j ≠ 0} with hs
  let e : Fin s.card → Fin J := s.orderEmbOfFin rfl
  have hsum {M : Type} [AddCommMonoid M] (f : Fin J → M) : ∑ j, f (e j) = ∑ j ∈ s, f j := by
    rw [← sum_coe_sort s, ← (s.orderIsoOfFin rfl).toEquiv.sum_comp]
    rfl
  refine csInf_le_of_le ⟨-(padicValRat ℓ ((∑ j, t j) x) : ℝ), ?_⟩
    ⟨_, fun j => t (e j), fun j => m (e j), fun j => ⟨?_, hm _⟩, ?_, rfl⟩ ?_
  · rintro _ ⟨J', t', m', hm', ht', rfl⟩
    rw [ht'] at hx h0 ⊢
    exact (log_sum_exp_functional_bound hne_106 (fun j => (hm' j).2) h0).negative_padic_valuation_bound hne_106 hx
  · exact (mem_filter.1 (s.orderEmbOfFin_mem rfl j)).2
  · rw [hsum, sum_filter_ne_zero]
  · obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h0
    rw [hsum fun j => Real.exp ((F.val (is_term_eval_section (t j) y) - m j) / G), ← le_div_iff₀' hne_106,
      Real.log_le_iff_le_exp (sum_pos (fun _ _ => Real.exp_pos _) ⟨j, by simpa [hs] using hj⟩)]
    exact (sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans hw

theorem tensor_estimate_of_log_lt (h0 : S ≠ 0) (h : weighted_tensor_functional F ℓ G S y < r) : tensor_functional_estimate_2 F ℓ G y S r := by
  obtain ⟨m₀, hm₀⟩ := exists_rational_functional_bound (ℓ := ℓ) S
  obtain ⟨_, ⟨J, t, m, hm, rfl, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (by exact ⟨_, 1, fun _ => S, fun _ => m₀, fun _ => ⟨h0, hm₀⟩, by simp, rfl⟩) h
  exact (log_sum_exp_functional_bound hne_106 (fun j => (hm j).2) h0).mono hne_106 hlt.le

end submodule_dimension_bound_of_span
end Ari_102.FiniteConfigurations

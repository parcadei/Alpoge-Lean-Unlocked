module

public import P.FgAdjoinAndIsTranscendenceBasis_M85628

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

def tensor_functional_estimate_2 (F : MonotoneTensorFunctional P) (ℓ : ℕ) (G : ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) (r : ℝ) : Prop :=
  ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ), (∀ j, rational_functional_condition ℓ (m j) (t j)) ∧
    T = ∑ j, t j ∧ ∑ j, Real.exp ((F.val (is_term_eval_section (t j) y) - m j) / G) ≤ Real.exp (r / G)

variable {F : MonotoneTensorFunctional P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r s : ℝ}

theorem kernel_generators_sum {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    exists_bounded_integer_kernel_generators (∑ j, t j) T = ∑ j, exists_bounded_integer_kernel_generators (t j) T := by
  funext z; simp [exists_bounded_integer_kernel_generators, sum_mul]

namespace tensor_functional_estimate_2

theorem tensor_estimate_sum {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (m : ι → ℤ)
    (h : ∀ j, rational_functional_condition ℓ (m j) (t j))
    (hr : ∑ j, Real.exp ((F.val (is_term_eval_section (t j) y) - m j) / G) ≤ Real.exp (r / G)) :
    tensor_functional_estimate_2 F ℓ G y (∑ j, t j) r := by
  let e := Fintype.equivFin ι
  exact ⟨_, fun k => t (e.symm k), fun k => m (e.symm k), fun k => h _,
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm,
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans_le hr⟩

theorem exists_bounded_local_ideal_expansion (r : ℝ) : tensor_functional_estimate_2 F ℓ G y (0 : (∀ v, X v) → ℚ) r :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp,
    by rw [Fin.sum_univ_zero]; exact (Real.exp_pos _).le⟩

theorem parametrization_of_codim_one {m : ℤ} (h : rational_functional_condition ℓ m S) : tensor_functional_estimate_2 F ℓ G y S (F.val (is_term_eval_section S y) - m) :=
  ⟨1, fun _ => S, fun _ => m, fun _ => h, by simp, by simp⟩

theorem exists_tensor_functional_estimate (S : (∀ v, X v) → ℚ) : ∃ r, tensor_functional_estimate_2 F ℓ G y S r := by
  obtain ⟨m, hm⟩ := exists_rational_functional_bound (ℓ := ℓ) S
  exact ⟨_, parametrization_of_codim_one hm⟩

theorem pol_100 {ι : Type} [Fintype ι] {x : ι → (∀ v, X v) → ℚ} {w : ι → ℝ}
    (h : ∀ i, tensor_functional_estimate_2 F ℓ G y (x i) (w i))
    (hr : ∑ i, Real.exp (w i / G) ≤ Real.exp (r / G)) : tensor_functional_estimate_2 F ℓ G y (∑ i, x i) r := by
  choose J t m ht hx hw using h
  rw [sum_congr rfl fun i _ => hx i, ← Fintype.sum_sigma']
  exact tensor_estimate_sum _ _ (fun p => ht p.1 p.2)
    (by rw [Fintype.sum_sigma]; exact (sum_le_sum fun i _ => hw i).trans hr)

variable (hne_106 : 0 < G)
include hne_106

theorem mono (h : tensor_functional_estimate_2 F ℓ G y S r) (hr : r ≤ s) : tensor_functional_estimate_2 F ℓ G y S s := by
  obtain ⟨J, t, m, ht, hS, hle⟩ := h
  exact ⟨J, t, m, ht, hS, hle.trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hr hne_106.le))⟩

theorem map (L : ((∀ v, Y v) → ℚ) → (∀ v, X v) → ℚ)
    (hL : ∀ J (t : Fin J → _), L (∑ j, t j) = ∑ j, L (t j))
    {k : ℤ} {c : ℝ} (hk : ∀ m t, rational_functional_condition ℓ m t → rational_functional_condition ℓ (m + k) (L t))
    (hc : ∀ t, F.val (is_term_eval_section (L t) y) ≤ F.val (is_term_eval_section t y) + c) (h : tensor_functional_estimate_2 F ℓ G y T r) :
    tensor_functional_estimate_2 F ℓ G y (L T) (r + (c - k)) := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := h
  refine ⟨J, fun j => L (t j), fun j => m j + k, fun j => hk _ _ (ht j), hL J t, ?_⟩
  calc _ ≤ ∑ j, Real.exp ((F.val (is_term_eval_section (t j) y) - m j) / G) * Real.exp ((c - k) / G) :=
        sum_le_sum fun j _ => by
          rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
          exact div_le_div_of_nonneg_right (by push_cast; linarith [hc (t j)]) hne_106.le
    _ ≤ _ := by
        rw [← sum_mul, add_div, Real.exp_add]
        exact mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le

theorem prime_condition_mono (h : tensor_comparison S T) (hT : tensor_functional_estimate_2 F ℓ G y T r) : tensor_functional_estimate_2 F ℓ G y S r := by
  obtain ⟨A, hA⟩ := h
  have := hT.map hne_106 (map_sum_bilinear_columns fun v a b => (A v a b : ℚ)) (fun J t => bilinear_columns_sum _ _ _) (k := 0)
    (c := 0) (fun m t h => by rw [add_zero]; exact h.map_sum_bilinear_columns A)
    fun t => by rw [add_zero]; exact F.exists_residue_specialization (tensor_comparison.exists_residue_specialization ⟨A, fun _ => rfl⟩) y
  rwa [Int.cast_zero, sub_zero, add_zero, ← funext hA] at this

theorem smul (c : ℚ) (h : tensor_functional_estimate_2 F ℓ G y S r) : tensor_functional_estimate_2 F ℓ G y (c • S) (r - padicValRat ℓ c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]; exact exists_bounded_local_ideal_expansion _
  have := h.map hne_106 (fun t => c • t) (fun _ _ => smul_sum ..) (k := padicValRat ℓ c) (c := 0)
    (fun m t h => h.smul c) fun t => (F.smul hc t y).trans_le (le_add_of_nonneg_right le_rfl)
  rwa [zero_sub, ← sub_eq_add_neg] at this

protected theorem exists_bounded_integer_kernel_generators (hS : tensor_functional_estimate_2 F ℓ G y S r) (hT : tensor_functional_estimate_2 F ℓ G y T s) :
    tensor_functional_estimate_2 F ℓ G y (exists_bounded_integer_kernel_generators S T) (r + s) := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := hS
  rw [kernel_generators_sum]
  refine tensor_functional_estimate_2.pol_100 (fun j => hT.map hne_106 (exists_bounded_integer_kernel_generators (t j))
    (fun _ u => funext fun z => by simp [exists_bounded_integer_kernel_generators, Finset.sum_apply, mul_sum]) (k := m j)
    (c := F.val (is_term_eval_section (t j) y)) (fun m' u h => by rw [add_comm]; exact (ht j).exists_bounded_integer_kernel_generators h)
    fun u => (F.mat_101 _ _ y).trans_eq (add_comm _ _)) ?_
  simp only [add_div, Real.exp_add, ← mul_sum]
  exact (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le).trans_eq (mul_comm _ _)

theorem tensor_estimate_one (h : ∀ x, S x = 1) : tensor_functional_estimate_2 F ℓ G y S 0 := by
  have h1 := parametrization_of_codim_one (F := F) (ℓ := ℓ) (G := G) (y := y)
    (rational_functional_condition.regular_of_integral_fraction (fun _ => ⟨1, by simp [exists_uniform_valuation_bound_of_is_algebraic]⟩ : Integral (exists_uniform_valuation_bound_of_is_algebraic 0 S)))
  rw [F.pow, Nat.cast_zero, zero_mul, Int.cast_zero, sub_zero] at h1
  exact h1.prime_condition_mono hne_106 (tensor_comparison.sub' (fun _ a _ => a) fun x => by simp [exists_uniform_valuation_bound_of_is_algebraic, h x])

protected theorem family_comparison_of_pointwise {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ}
    (h : ∀ i, tensor_functional_estimate_2 F ℓ G y (T i) (r i)) :
    tensor_functional_estimate_2 F ℓ G y (family_comparison_of_pointwise T) (∑ i, r i) := by
  have key (s : Finset ι) :
      tensor_functional_estimate_2 F ℓ G y (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) (∑ i ∈ s, r i) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact tensor_estimate_one hne_106 fun _ => prod_empty
    | @insert j s hj ih =>
      rw [sum_insert hj]
      exact ((h j).exists_bounded_integer_kernel_generators hne_106 ih).prime_condition_mono hne_106 (tensor_comparison.sub' (fun v a => (a j, a)) fun x => by
        rw [prod_insert hj]; rfl)
  exact key univ

protected theorem exists_uniform_valuation_bound_of_is_algebraic (h : tensor_functional_estimate_2 F ℓ G y S r) (n : ℕ) : tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic n S) (n * r) := by
  have := tensor_functional_estimate_2.family_comparison_of_pointwise hne_106 (X := fun _ : Fin n => X) fun _ => h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact this

theorem negative_padic_valuation_bound (h : tensor_functional_estimate_2 F ℓ G y S r) {x : ∀ v, X v} (hx : S x ≠ 0) :
    -(padicValRat ℓ (S x) : ℝ) ≤ r := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := h
  obtain ⟨j, hj⟩ := exists_valuation_le_sum_valuation ht hx
  have h1 := (single_le_sum (fun i _ => (Real.exp_pos ((F.val (is_term_eval_section (t i) y) - m i) / G)).le)
    (mem_univ j)).trans hr
  rw [Real.exp_le_exp, div_le_div_iff_of_pos_right hne_106] at h1
  have h2 := F.nonneg_of_invariant_approximation (is_term_eval_section (t j) y)
  have h3 : (m j : ℝ) ≤ padicValRat ℓ ((∑ j, t j) x) := by exact_mod_cast hj
  linarith

end tensor_functional_estimate_2

section submodule_dimension_bound_of_span
variable (hne_106 : 0 < G)
include hne_106

private theorem log_sum_exp_functional_bound {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ}
    (hm : ∀ j, rational_functional_condition ℓ (m j) (t j)) (h0 : ∑ j, t j ≠ 0) :
    tensor_functional_estimate_2 F ℓ G y (∑ j, t j) (G * Real.log (∑ j, Real.exp ((F.val (is_term_eval_section (t j) y) - m j) / G))) := by
  obtain ⟨j, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  refine ⟨J, t, m, hm, rfl, le_of_eq ?_⟩
  rw [mul_div_cancel_left₀ _ hne_106.ne',
    Real.exp_log (sum_pos (fun i _ => Real.exp_pos _) ⟨j, mem_univ j⟩)]

theorem tensor_functional_estimate_2.log_functional_le_of_estimate (h : tensor_functional_estimate_2 F ℓ G y S r) (h0 : S ≠ 0) : weighted_tensor_functional F ℓ G S y ≤ r := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨J, t, m, ht, hS, hr⟩ := h
  let e := Fintype.equivFin {j // t j ≠ 0}
  have key {M : Type} [AddCommMonoid M] (f : Fin J → M) :
      ∑ i, f (e.symm i) = ∑ j ∈ univ.filter (fun j => t j ≠ 0), f j :=
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans (sum_subtype _ (by simp) f).symm
  have hpos : 0 < ∑ i, Real.exp ((F.val (is_term_eval_section (t (e.symm i)) y) - m (e.symm i)) / G) := by
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (hS ▸ h0 : ∑ j, t j ≠ 0)
    exact sum_pos (fun i _ => Real.exp_pos _) ⟨e ⟨j, hj⟩, mem_univ _⟩
  refine csInf_le_of_le ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩
    ⟨_, fun i => t (e.symm i), fun i => m (e.symm i), fun i => ⟨(e.symm i).2, ht _⟩, hS.trans ?_,
      rfl⟩ ?_
  · rintro _ ⟨J', t', m', ht', rfl, rfl⟩
    exact (log_sum_exp_functional_bound hne_106 (fun j => (ht' j).2) h0).negative_padic_valuation_bound hne_106 hx
  · rw [key t, sum_filter_ne_zero]
  · rw [mul_comm G, ← le_div_iff₀ hne_106, Real.log_le_iff_le_exp hpos,
      key fun j => Real.exp ((F.val (is_term_eval_section (t j) y) - m j) / G)]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => (Real.exp_pos _).le).trans hr

theorem tensor_estimate_of_log_lt (h0 : S ≠ 0) (h : weighted_tensor_functional F ℓ G S y < r) : tensor_functional_estimate_2 F ℓ G y S r := by
  obtain ⟨m, hm⟩ := exists_rational_functional_bound (ℓ := ℓ) S
  obtain ⟨_, ⟨J, t, m', ht, rfl, rfl⟩, ha⟩ := exists_lt_of_csInf_lt
    (by exact ⟨_, 1, fun _ => S, fun _ => m, fun _ => ⟨h0, hm⟩, by simp, rfl⟩) h
  exact (log_sum_exp_functional_bound hne_106 (fun j => (ht j).2) h0).mono hne_106 ha.le

end submodule_dimension_bound_of_span
end Ari_102.FiniteConfigurations

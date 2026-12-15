module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M50719
import P.PrimeIdealExtensionStep_M44361

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {F : MonotoneTensorFunctional P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P}
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {r s a : ℝ} (hne_106 : 0 < G)
include hne_106

set_option linter.unusedSectionVars false

private theorem derivation_coordinate_valuation (h0 : S ≠ 0) :
    BddBelow {r | ∃ n : ℕ, 0 < n ∧ r = weighted_tensor_functional F ℓ G (exists_uniform_valuation_bound_of_is_algebraic n S) y / n} := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have := (tensor_estimate_of_log_lt hne_106 (siegel_pow_ne_zero h0 n) hr).negative_padic_valuation_bound hne_106 (x := fun v _ => x v)
    (by simpa [exists_uniform_valuation_bound_of_is_algebraic] using pow_ne_zero n hx)
  simp [exists_uniform_valuation_bound_of_is_algebraic, padicValRat.pow] at this
  linarith

private theorem subadditive_log_tensor_power (h0 : S ≠ 0) : Subadditive fun n => weighted_tensor_functional F ℓ G (exists_uniform_valuation_bound_of_is_algebraic n S) y := by
  intro m n
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := fun k => tensor_estimate_of_log_lt hne_106 (F := F) (ℓ := ℓ) (y := y) (siegel_pow_ne_zero h0 k)
    (lt_add_of_pos_right _ (half_pos hε))
  have := (((h m).exists_bounded_integer_kernel_generators hne_106 (h n)).prime_condition_mono hne_106 (matrix_pow_prod_add_single S m n).1).log_functional_le_of_estimate hne_106 (siegel_pow_ne_zero h0 _)
  dsimp only
  linarith

private theorem tendsto_normalized_log_tensor_power (h0 : S ≠ 0) :
    Tendsto (fun n : ℕ => weighted_tensor_functional F ℓ G (exists_uniform_valuation_bound_of_is_algebraic n S) y / n) atTop (𝓝 (is_algebraic_of_mem_adjoin_1 F ℓ G S y)) := by
  have hs := subadditive_log_tensor_power hne_106 (F := F) (ℓ := ℓ) (y := y) h0
  obtain ⟨b, hb⟩ := derivation_coordinate_valuation hne_106 (F := F) (ℓ := ℓ) (y := y) h0
  rw [show is_algebraic_of_mem_adjoin_1 F ℓ G S y = hs.lim by
    rw [Subadditive.lim]; unfold is_algebraic_of_mem_adjoin_1; congr 1; ext
    constructor <;> rintro ⟨n, hn, e⟩ <;> exact ⟨n, hn, e.symm⟩]
  refine hs.tendsto_lim ⟨min 0 b, ?_⟩
  rintro _ ⟨_ | n, rfl⟩
  · simp
  · exact (min_le_right _ _).trans (hb ⟨_, n.succ_pos, rfl⟩)

theorem eventually_tensor_estimate (h0 : S ≠ 0) (h : is_algebraic_of_mem_adjoin_1 F ℓ G S y < a) :
    ∀ᶠ n : ℕ in atTop, tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic n S) (n * a) := by
  filter_upwards [(tendsto_normalized_log_tensor_power hne_106 h0).eventually_lt_const h, eventually_gt_atTop 0] with n hn form_nonneg_of_mem
  rw [div_lt_iff₀ (by exact_mod_cast form_nonneg_of_mem), mul_comm] at hn
  exact tensor_estimate_of_log_lt hne_106 (siegel_pow_ne_zero h0 n) hn

theorem exists_large_tensor_estimate (h0 : S ≠ 0) (h : is_algebraic_of_mem_adjoin_1 F ℓ G S y < a) :
    ∃ n : ℕ, 0 < n ∧ tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic n S) (n * a) :=
  ((eventually_gt_atTop 0).and (eventually_tensor_estimate hne_106 h0 h)).exists

theorem tensor_functional_estimate_2.tensor_multiplicity_bound {n : ℕ} (h : tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic n S) r) (h0 : S ≠ 0) :
    n * is_algebraic_of_mem_adjoin_1 F ℓ G S y ≤ r := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [exists_uniform_valuation_bound_of_is_algebraic] using h.negative_padic_valuation_bound hne_106 (x := fun _ i => i.elim0) (by simp [exists_uniform_valuation_bound_of_is_algebraic])
  · have h1 : is_algebraic_of_mem_adjoin_1 F ℓ G S y ≤ weighted_tensor_functional F ℓ G (exists_uniform_valuation_bound_of_is_algebraic n S) y / n := csInf_le (derivation_coordinate_valuation hne_106 h0) ⟨n, hn, rfl⟩
    have h2 := h.log_functional_le_of_estimate hne_106 (siegel_pow_ne_zero h0 n)
    rw [le_div_iff₀ (by exact_mod_cast hn)] at h1
    linarith

theorem tensor_functional_estimate_2.quadratic_form_sub_le {n : ℕ} (h : tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic n S) (n * a)) (h0 : S ≠ 0) (hn : 0 < n) :
    is_algebraic_of_mem_adjoin_1 F ℓ G S y ≤ a :=
  le_of_mul_le_mul_left (h.tensor_multiplicity_bound hne_106 h0) (by exact_mod_cast hn)

private theorem exists_uniform_flat_bound (h : ∀ᶠ n : ℕ in atTop, tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic n S) (n * a)) :
    ∃ K : ℝ, ∀ n : ℕ, tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic n S) (n * a + K) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  choose c hc using fun n : ℕ => tensor_functional_estimate_2.exists_tensor_functional_estimate (F := F) (ℓ := ℓ) (G := G) (y := y) (exists_uniform_valuation_bound_of_is_algebraic n S)
  obtain ⟨K, hK⟩ := Finite.exists_le fun i : Fin N => c i - i * a
  refine ⟨max K 0, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hc n).mono hne_106 (by linarith [le_max_left K 0, (hK ⟨n, hn⟩ : c n - n * a ≤ K)])
  · exact (hN n hn).mono hne_106 (by linarith [le_max_right K 0])

private theorem tensor_family_functional_bound {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → (∀ v, X v) → ℚ}
    {K : ι → ℝ} (h : ∀ i (n : ℕ), tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic n (T i)) (n * a + K i)) {n : ℕ}
    (u : Fin n → ι) : tensor_functional_estimate_2 F ℓ G y (family_comparison_of_pointwise fun k => T (u k)) (n * a + ∑ i, K i) := by
  let e i := (Fintype.equivFin {k // u k = i}).symm
  have hc : ∑ i, Fintype.card {k // u k = i} = n := by
    simpa using Fintype.card_congr (Equiv.sigmaFiberEquiv u)
  have hK := tensor_functional_estimate_2.family_comparison_of_pointwise hne_106 fun i => h i (Fintype.card {k // u k = i})
  refine (hK.prime_condition_mono hne_106 (tensor_comparison.sub' (fun v z i j => z (e i j).1) fun z => ?_)).mono hne_106 ?_
  · simp only [family_comparison_of_pointwise, exists_uniform_valuation_bound_of_is_algebraic]
    refine (Fintype.prod_fiberwise u _).symm.trans (prod_congr rfl fun i _ => ?_)
    rw [← (e i).prod_comp]
    exact prod_congr rfl fun j _ => by rw [(e i j).2]
  · rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hc]

theorem tensor_sum_log_bound {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ)
    (h : ∀ i, T i ≠ 0 → is_algebraic_of_mem_adjoin_1 F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    is_algebraic_of_mem_adjoin_1 F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · simp at h0
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK : ∀ i, ∃ K : ℝ, ∀ n : ℕ, tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic n (T i)) (n * (s + ε) + K) := fun i => by
    refine exists_uniform_flat_bound hne_106 ?_
    by_cases hi : T i = 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show exists_uniform_valuation_bound_of_is_algebraic n (T i) = 0 from funext fun z => by simp [exists_uniform_valuation_bound_of_is_algebraic, hi, hn.ne']]
      exact tensor_functional_estimate_2.exists_bounded_local_ideal_expansion _
    · exact eventually_tensor_estimate hne_106 hi (by linarith [h i hi])
  choose K hK using hK
  have hw : ∀ n : ℕ, tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic n (∑ i, T i))
      (n * (s + ε) + ∑ i, K i + n * (G * Real.log (Fintype.card ι))) := fun n => by
    rw [show exists_uniform_valuation_bound_of_is_algebraic n (∑ i, T i) = ∑ u : Fin n → ι, family_comparison_of_pointwise fun k => T (u k) from
      funext fun z => by simp [exists_uniform_valuation_bound_of_is_algebraic, family_comparison_of_pointwise, Fintype.prod_sum]]
    refine tensor_functional_estimate_2.pol_100 (fun u => tensor_family_functional_bound hne_106 hK u) ?_
    rw [add_div _ (_ * _), mul_div_assoc, mul_div_cancel_left₀ _ hne_106.ne', Real.exp_add,
      Real.exp_nat_mul, Real.exp_log hι]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact le_of_eq (mul_comm _ _)
  exact FinitePolynomialFamilies.le_of_all_nat_mul_le_add (c := ∑ i, K i) fun n => by linarith [(hw n).tensor_multiplicity_bound hne_106 h0]

end Ari_102.FiniteConfigurations

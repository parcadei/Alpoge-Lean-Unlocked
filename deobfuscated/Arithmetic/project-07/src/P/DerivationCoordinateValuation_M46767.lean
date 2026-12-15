module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M50719
import P.PrimeIdealExtensionStep_M44361

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {F : MonotoneTensorFunctional P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {r s a : ℝ} (hne_106 : 0 < G)
include hne_106

set_option linter.unusedSectionVars false

private theorem neg_padic_order_le {x : ∀ v, X v} (hx : S x ≠ 0) :
    -(padicValRat ℓ (S x) : ℝ) ≤ weighted_tensor_functional F ℓ G S y :=
  le_of_forall_gt_imp_ge_of_dense fun _ hr => (tensor_estimate_of_log_lt hne_106 (Function.ne_iff.2 ⟨x, hx⟩) hr).negative_padic_valuation_bound hne_106 hx

private theorem neg_padic_val_le_div {x : ∀ v, X v} (hx : S x ≠ 0) {n : ℕ} (hn : 0 < n) :
    -(padicValRat ℓ (S x) : ℝ) ≤ weighted_tensor_functional F ℓ G (exists_uniform_valuation_bound_of_is_algebraic n S) y / n := by
  have hp : (exists_uniform_valuation_bound_of_is_algebraic n S fun v _ => x v) = S x ^ n := by simp [exists_uniform_valuation_bound_of_is_algebraic]
  have := neg_padic_order_le (F := F) (ℓ := ℓ) (y := y) hne_106 (hp ▸ pow_ne_zero n hx : (exists_uniform_valuation_bound_of_is_algebraic n S fun v _ => x v) ≠ 0)
  rw [hp, padicValRat.pow] at this
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  push_cast at this
  linarith

private theorem subadditive_log_tensor_power (h0 : S ≠ 0) : Subadditive fun n => weighted_tensor_functional F ℓ G (exists_uniform_valuation_bound_of_is_algebraic n S) y := fun m n => by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hm := tensor_estimate_of_log_lt (F := F) (ℓ := ℓ) (y := y) hne_106 (siegel_pow_ne_zero h0 m) (lt_add_of_pos_right _ (half_pos hε))
  have hn := tensor_estimate_of_log_lt (F := F) (ℓ := ℓ) (y := y) hne_106 (siegel_pow_ne_zero h0 n) (lt_add_of_pos_right _ (half_pos hε))
  linarith [((hm.exists_bounded_integer_kernel_generators hne_106 hn).prime_condition_mono hne_106 (matrix_pow_prod_add_single S m n).1).log_functional_le_of_estimate hne_106 (siegel_pow_ne_zero h0 _)]

private theorem tendsto_normalized_log_tensor_power (h0 : S ≠ 0) :
    Tendsto (fun n : ℕ => weighted_tensor_functional F ℓ G (exists_uniform_valuation_bound_of_is_algebraic n S) y / n) atTop (𝓝 (is_algebraic_of_mem_adjoin_1 F ℓ G S y)) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hb : BddBelow (Set.range fun n : ℕ => weighted_tensor_functional F ℓ G (exists_uniform_valuation_bound_of_is_algebraic n S) y / n) := by
    refine ⟨min 0 (-(padicValRat ℓ (S x) : ℝ)), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact (min_le_right _ _).trans (neg_padic_val_le_div hne_106 hx hn)
  convert (subadditive_log_tensor_power hne_106 h0).tendsto_lim hb
  rw [is_algebraic_of_mem_adjoin_1, Subadditive.lim]
  congr 1
  ext r
  exact ⟨fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩, fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩⟩

theorem eventually_tensor_estimate (h0 : S ≠ 0) (h : is_algebraic_of_mem_adjoin_1 F ℓ G S y < a) :
    ∀ᶠ n : ℕ in atTop, tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic n S) (n * a) := by
  filter_upwards [(tendsto_normalized_log_tensor_power hne_106 h0).eventually_lt_const h, eventually_gt_atTop 0] with n hn form_nonneg_of_mem
  exact tensor_estimate_of_log_lt hne_106 (siegel_pow_ne_zero h0 n) ((div_lt_iff₀' (by exact_mod_cast form_nonneg_of_mem)).1 hn)

theorem exists_large_tensor_estimate (h0 : S ≠ 0) (h : is_algebraic_of_mem_adjoin_1 F ℓ G S y < a) : ∃ n : ℕ, 0 < n ∧ tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic n S) (n * a) :=
  ((eventually_gt_atTop 0).and (eventually_tensor_estimate hne_106 h0 h)).exists

theorem tensor_functional_estimate_2.tensor_multiplicity_bound {n : ℕ} (h : tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic n S) r) (h0 : S ≠ 0) : n * is_algebraic_of_mem_adjoin_1 F ℓ G S y ≤ r := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [exists_uniform_valuation_bound_of_is_algebraic] using h.negative_padic_valuation_bound hne_106 (x := fun _ => Fin.elim0) (by simp [exists_uniform_valuation_bound_of_is_algebraic])
  rw [← le_div_iff₀' (by exact_mod_cast hn)]
  refine csInf_le_of_le ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩ ⟨n, hn, rfl⟩ ?_
  · rintro _ ⟨k, hk, rfl⟩
    exact neg_padic_val_le_div hne_106 hx hk
  · exact div_le_div_of_nonneg_right (h.log_functional_le_of_estimate hne_106 (siegel_pow_ne_zero h0 n)) n.cast_nonneg

theorem tensor_functional_estimate_2.quadratic_form_sub_le {n : ℕ} (h : tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic n S) (n * a)) (h0 : S ≠ 0) (hn : 0 < n) :
    is_algebraic_of_mem_adjoin_1 F ℓ G S y ≤ a :=
  le_of_mul_le_mul_left (h.tensor_multiplicity_bound hne_106 h0) (by exact_mod_cast hn)

private theorem exists_uniform_flat_bound (h : ∀ᶠ n : ℕ in atTop, tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic n S) (n * a)) :
    ∃ K : ℝ, ∀ n : ℕ, tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic n S) (n * a + K) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  choose r hr using fun n : ℕ => tensor_functional_estimate_2.exists_tensor_functional_estimate (F := F) (ℓ := ℓ) (G := G) (y := y) (exists_uniform_valuation_bound_of_is_algebraic n S)
  obtain ⟨K, hK⟩ := Finite.exists_le fun n : Fin N => r n - n * a
  refine ⟨max K 0, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hr n).mono hne_106 (by linarith [hK ⟨n, hn⟩, le_max_left K 0])
  · exact (hN n hn).mono hne_106 (by linarith [le_max_right K 0])

private theorem tensor_family_functional_bound {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → (∀ v, X v) → ℚ} {K : ι → ℝ}
    (h : ∀ i (n : ℕ), tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic n (T i)) (n * a + K i)) {n : ℕ} (u : Fin n → ι) :
    tensor_functional_estimate_2 F ℓ G y (family_comparison_of_pointwise fun k => T (u k)) (n * a + ∑ i, K i) := by
  let e (i : ι) := Fintype.equivFin {k // u k = i}
  have hcard : ∑ i, Fintype.card {k // u k = i} = n := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv u), Fintype.card_fin]
  have h1 := tensor_functional_estimate_2.family_comparison_of_pointwise hne_106 fun i => h i (Fintype.card {k // u k = i})
  rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hcard] at h1
  refine h1.prime_condition_mono hne_106 (tensor_comparison.sub' (fun v x i j => x ((e i).symm j)) fun x => ?_)
  rw [family_comparison_of_pointwise, family_comparison_of_pointwise, ← Fintype.prod_fiberwise u]
  refine prod_congr rfl fun i _ => ?_
  rw [exists_uniform_valuation_bound_of_is_algebraic, ← (e i).symm.prod_comp]
  exact prod_congr rfl fun j _ => by rw [((e i).symm j).2]

theorem tensor_sum_log_bound {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (h : ∀ i, T i ≠ 0 → is_algebraic_of_mem_adjoin_1 F ℓ G (T i) y ≤ s)
    (h0 : ∑ i, T i ≠ 0) : is_algebraic_of_mem_adjoin_1 F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have exi_115 (i : ι) : ∀ᶠ n : ℕ in atTop, tensor_functional_estimate_2 F ℓ G y (exists_uniform_valuation_bound_of_is_algebraic n (T i)) (n * (s + ε)) := by
    by_cases hi : T i = 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show exists_uniform_valuation_bound_of_is_algebraic n (T i) = 0 from funext fun _ => by simp [exists_uniform_valuation_bound_of_is_algebraic, hi, hn.ne']]
      exact tensor_functional_estimate_2.exists_bounded_local_ideal_expansion _
    · exact eventually_tensor_estimate hne_106 hi ((h i hi).trans_lt (lt_add_of_pos_right _ hε))
  choose K hK using fun i => exists_uniform_flat_bound hne_106 (exi_115 i)
  refine FinitePolynomialFamilies.le_of_all_nat_mul_le_add (c := ∑ i, K i) fun n => tensor_functional_estimate_2.tensor_multiplicity_bound hne_106 ?_ h0
  rw [show exists_uniform_valuation_bound_of_is_algebraic n (∑ i, T i) = ∑ u : Fin n → ι, family_comparison_of_pointwise fun k => T (u k) from
    funext fun z => by simp only [exists_uniform_valuation_bound_of_is_algebraic, family_comparison_of_pointwise, Finset.sum_apply, Fintype.prod_sum]]
  refine tensor_functional_estimate_2.pol_100 (fun u => tensor_family_functional_bound hne_106 hK u) (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    ← Real.exp_log (pow_pos hc n), ← Real.exp_add, Real.log_pow]
  congr 1
  field_simp
  ring

end Ari_102.FiniteConfigurations

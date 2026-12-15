module

public import P.LieWordBoundOfInjectiveSumElim_M49933
public import P.ExistsUniformValuationBoundOfIsAlgebra_M53096

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

theorem le_of_log_error_1 {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * Real.log ((m * n : ℕ) + 1)) : a ≤ b := by
  have hl : Tendsto (fun m : ℕ => Real.log ((m * n : ℕ) + 1) / m) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun m => div_nonneg (Real.log_nonneg
      (le_add_of_nonneg_left (Nat.cast_nonneg _))) m.cast_nonneg) ?_ (by
        simpa using ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop).add
            (tendsto_const_div_atTop_nhds_zero_nat (Real.log (n + 1)))))
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    gcongr
    push_cast; nlinarith [(Nat.one_le_cast (α := ℝ)).2 hm]
  refine ge_of_tendsto (by simpa using tendsto_const_nhds.add (hl.const_mul C)) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have := h m hm; push_cast at this
  rw [← sub_le_iff_le_add', mul_div_assoc', le_div_iff₀ hm']; linarith

namespace BoundedTensorFunctional
variable (φ : BoundedTensorFunctional V)

theorem val_zero_power (T : (∀ v, X v) → ℚ) : φ.val (exists_uniform_valuation_bound_of_is_algebraic 0 T) = 0 := by
  have z {A B : V → Type} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)] (U : (∀ v, A v) → ℚ)
      (W : (∀ v, B v) → ℚ) : tensor_comparison (exists_uniform_valuation_bound_of_is_algebraic 0 U) (exists_uniform_valuation_bound_of_is_algebraic 0 W) :=
    tensor_comparison_of_local_support (fun _ _ i => i.elim0) (fun _ _ => True) (fun _ _ => by simp [exists_uniform_valuation_bound_of_is_algebraic]) (by simp)
  have h0 : exists_uniform_valuation_bound_of_is_algebraic 0 (exists_uniform_valuation_bound_of_is_algebraic 0 T) ≠ 0 := fun h => by simpa [exists_uniform_valuation_bound_of_is_algebraic] using congrFun h fun _ i => i.elim0
  have h1 : exists_uniform_valuation_bound_of_is_algebraic 0 T ≠ 0 := fun h => by simpa [exists_uniform_valuation_bound_of_is_algebraic] using congrFun h fun _ i => i.elim0
  have := φ.pow 0 h1
  simp only [CharP.cast_eq_zero, zero_mul] at this
  exact le_antisymm (this ▸ φ.mono (z T (exists_uniform_valuation_bound_of_is_algebraic 0 T)) h1) (this ▸ φ.mono (z (exists_uniform_valuation_bound_of_is_algebraic 0 T) T) h0)

theorem val_weighted_fiber_sum_le {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ}
    {τ : ∀ v, Λ v → ℕ} (h : weighted_sum_on_count_fibre c T n τ ≠ 0) : φ.val (weighted_sum_on_count_fibre c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (count_fibre_tensor_comparison c T n τ) h).trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [val_zero_power]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  refine φ.pow n fun hT => nonzero_of_weighted_fibre_sum_ne_zero hz ?_
  simp [hT, exists_uniform_valuation_bound_of_is_algebraic, hn.ne']

def weighted_rational_sum_bound (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, weighted_sum_on_count_fibre (fun _ a => a) T n τ ≠ 0 →
    φ.val (weighted_sum_on_count_fibre (fun _ a => a) T n τ) + weighted_degree_sum wt τ ≤ n * s + C * Real.log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem weighted_rational_sum_bound.weighted_value_le_log_bound (h : φ.weighted_rational_sum_bound T wt s C)
    (hR : weighted_polynomial_relation_1 R (fun _ => w) (exists_uniform_valuation_bound_of_is_algebraic n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1) := by
  classical
  let U (τ : ∀ v, X v → Fin (n + 1)) : (∀ v, Fin n → X v) → ℚ :=
    if w ≤ weighted_degree_sum wt fun v l => (τ v l : ℕ) then weighted_sum_on_count_fibre (fun _ a => a) T n fun v l => τ v l else 0
  have hU (τ z) (hz : ¬∀ v, lie_102 (fun a => a) (z v) = fun l => (τ v l : ℕ)) : U τ z = 0 := by
    simp only [U]; split_ifs <;> simp [weighted_sum_eq_zero_of_count_ne _ _ hz]
  have hS z : (∑ τ, U τ) z = if w ≤ ∑ v, ∑ i, wt v (z v i) then exists_uniform_valuation_bound_of_is_algebraic n T z else 0 := by
    have ht : ∀ v, lie_102 (fun a => a) (z v) = fun l => (label_count (fun _ a => a) z v l : ℕ) :=
      fun _ => rfl
    rw [sum_eq_supported_term _ hU, ← weighted_count_eq_sum wt ht]
    simp only [U]; split_ifs <;> simp [weighted_sum_on_count_fibre_eq _ _ ht]
  obtain ⟨A, e, hA⟩ := hR.mat_100 (U := ∑ τ, U τ) (fun z hz => by simp [hS, hz])
    fun z hz => by simp [hS, not_le.2 hz]
  have hb := φ.sum_le U (s := n * s + C * Real.log (n + 1) - w) (fun τ hτ => by
    simp only [U] at hτ ⊢; split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    · exact absurd rfl hτ) (hA.local_factor_congruence h0)
  rw [log_card_function_family] at hb
  linarith [φ.siegel_value_le_of_polynomial_map hA h0]

theorem weighted_rational_sum_bound.le (h : φ.weighted_rational_sum_bound T wt s C)
    (hR : weighted_polynomial_relation_1 R (fun _ => w) (exists_uniform_valuation_bound_of_is_algebraic n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s := by
  refine le_of_log_error_1 (n := n) (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) fun m hm => ?_
  have hm := (hR.exists_uniform_valuation_bound_of_is_algebraic m).rename (fun v => (exists_arithmetic_threshold (X v) m n).symm) (U := exists_uniform_valuation_bound_of_is_algebraic (m * n) T)
    (mem_weight_of_fixed_of_mem_weight := fun z => ∑ v, ∑ i, wt v (z v i)) (fun z => by rw [← nested_power_bound_eq]; simp) fun z =>
    (sum_comm.trans (sum_congr rfl fun v _ => (sum_flatten_eq_sum_sum (wt v) _).symm.trans (by simp))).le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
  have := h.weighted_value_le_log_bound hm (siegel_pow_ne_zero h0 m)
  rw [φ.pow m h0] at this
  push_cast at this ⊢
  linarith

variable (φ)

theorem weighted_tensor_value_formula (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    BddAbove {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ weighted_sum_on_count_fibre (fun _ a => a) T n τ ≠ 0 ∧
      r = (φ.val (weighted_sum_on_count_fibre (fun _ a => a) T n τ) + weighted_degree_sum wt τ) / n} := by
  refine ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩
  rintro _ ⟨n, τ, hn, hp, rfl⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  rw [div_le_iff₀ (by positivity), weighted_count_eq_sum wt (counts_eq_of_weighted_sum_ne_zero hz)]
  have : ∑ v, ∑ i, wt v (z v i) ≤ ∑ v, ∑ _ : Fin n, ∑ a, |wt v a| :=
    sum_le_sum fun v _ => sum_le_sum fun i _ => (le_abs_self _).trans
      (single_le_sum (fun a _ => abs_nonneg (wt v a)) (mem_univ _))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at this
  nlinarith [φ.val_weighted_fiber_sum_le hp]

theorem weighted_tensor_size_spec (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    φ.weighted_rational_sum_bound T wt (φ.weighted_tensor_size T wt) 0 := by
  intro n τ hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
    simpa [weighted_count_eq_sum wt (counts_eq_of_weighted_sum_ne_zero hz)] using φ.val_weighted_fiber_sum_le hp
  have : _ ≤ φ.weighted_tensor_size T wt := le_csSup (φ.weighted_tensor_value_formula T wt) ⟨n, τ, hn, hp, rfl⟩
  rw [div_le_iff₀ (by positivity)] at this
  linarith

theorem valuation_add_weight_le_tensor_size (hR : weighted_polynomial_relation_1 R (fun _ => w) (exists_uniform_valuation_bound_of_is_algebraic n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.weighted_tensor_size T wt :=
  (φ.weighted_tensor_size_spec T wt).le hR h0

theorem weight_bound_of_support (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = exists_uniform_valuation_bound_of_is_algebraic n T fun v => f v (x v))
    (hlo_118 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.weighted_tensor_size T wt :=
  φ.valuation_add_weight_le_tensor_size ((weighted_polynomial_relation_1.exists_root_reflection_matrix _ _).exi_108 f p hR hlo_118 hw) h0

theorem weighted_slope_le_of_fiber_bounds (h0 : T ≠ 0) (h : ∀ n τ, weighted_sum_on_count_fibre (fun _ a => a) T n τ ≠ 0 →
    φ.val (weighted_sum_on_count_fibre (fun _ a => a) T n τ) + weighted_degree_sum wt τ ≤ n * s) : φ.weighted_tensor_size T wt ≤ s := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  let z : ∀ v, Fin 1 → X v := fun v _ => x v
  refine csSup_le ⟨_, 1, fun v => lie_102 (fun a => a) (z v), one_pos, Function.ne_iff.2 ⟨z, ?_⟩, rfl⟩
    ?_
  · rwa [weighted_sum_on_count_fibre_eq (τ := fun v => lie_102 (fun a => a) (z v)) (z := z) _ _ fun _ => rfl, exists_uniform_valuation_bound_of_is_algebraic,
      Fin.prod_univ_one]
  rintro _ ⟨n, τ, hn, hp, rfl⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [h n τ hp]

theorem _root_.Ari_102.FiniteConfigurations.weighted_polynomial_relation_1.weighted_sum_on_count_fibre {Λ : V → Type} [∀ v, Fintype (Λ v)] (c : ∀ v, X v → Λ v)
    (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ} {U : (∀ v, Y v) → ℚ} {mem_weight_of_fixed_of_mem_weight : (∀ v, Y v) → ℝ}
    (h : weighted_polynomial_relation_1 (exists_uniform_valuation_bound_of_is_algebraic n T) (fun z => ∑ v, ∑ i, β v (c v (z v i))) U mem_weight_of_fixed_of_mem_weight) :
    weighted_polynomial_relation_1 (weighted_sum_on_count_fibre c T n τ) (fun _ => weighted_degree_sum β τ) U mem_weight_of_fixed_of_mem_weight :=
  h.exi_108 (fun _ a => a) (fun v a => lie_102 (c v) a = τ v) (fun _ hx => weighted_sum_on_count_fibre_eq c T hx)
    (fun _ hx => weighted_sum_eq_zero_of_count_ne c T hx) fun _ hx => (weighted_count_eq_sum β hx).le

theorem weighted_rational_sum_bound.weighted_slope_le_of_fiber_bounds {φ : BoundedTensorFunctional V} (h : φ.weighted_rational_sum_bound T wt s C) (h0 : T ≠ 0) :
    φ.weighted_tensor_size T wt ≤ s :=
  φ.weighted_slope_le_of_fiber_bounds h0 fun n _ hp => h.le ((weighted_polynomial_relation_1.exists_root_reflection_matrix (exists_uniform_valuation_bound_of_is_algebraic n T) _).weighted_sum_on_count_fibre (fun _ a => a) wt) hp

end BoundedTensorFunctional
end Ari_102.FiniteConfigurations

module

public import P.LieWordBoundOfInjectiveSumElim_M49933
public import P.ExistsUniformValuationBoundOfIsAlgebra_M53096

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

theorem le_of_log_error_1 {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * Real.log ((m * n : ℕ) + 1)) : a ≤ b := by
  have h1 : Tendsto (fun m : ℕ => Real.log ((m * n : ℕ) + 1) / m) atTop (𝓝 0) := by
    have hl : Tendsto (fun m : ℕ => Real.log m / m) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hc : Tendsto (fun m : ℕ => Real.log (n + 1) / m) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero' (.of_forall fun m => div_nonneg (Real.log_nonneg (by simp; positivity)) m.cast_nonneg)
      ?_ (by simpa using hl.add hc)
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    gcongr
    push_cast
    linarith
  refine ge_of_tendsto (x := atTop) (f := fun m : ℕ => b + C * (Real.log ((m * n : ℕ) + 1) / m))
    (by simpa using (h1.const_mul C).const_add b) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_of_mul_le_mul_left ((h m hm).trans_eq ?_) hm'
  field_simp

namespace BoundedTensorFunctional
variable (φ : BoundedTensorFunctional V)

theorem val_zero_power (T : (∀ v, X v) → ℚ) : φ.val (exists_uniform_valuation_bound_of_is_algebraic 0 T) = 0 := by
  have one {Y : V → Type} (U : (∀ v, Y v) → ℚ) : exists_uniform_valuation_bound_of_is_algebraic 0 U ≠ 0 := fun h => by
    simpa [exists_uniform_valuation_bound_of_is_algebraic] using congrFun h fun _ i => i.elim0
  have res {Y Z : V → Type} [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] (U : (∀ v, Y v) → ℚ) (W : (∀ v, Z v) → ℚ) :
      φ.val (exists_uniform_valuation_bound_of_is_algebraic 0 U) ≤ φ.val (exists_uniform_valuation_bound_of_is_algebraic 0 W) :=
    φ.mono (tensor_comparison_of_local_support (fun _ _ i => i.elim0) (fun _ _ => True) (fun _ _ => by simp [exists_uniform_valuation_bound_of_is_algebraic]) (by simp)) (one U)
  have h := φ.pow 0 (one T)
  rw [Nat.cast_zero, zero_mul] at h
  exact le_antisymm ((res _ _).trans_eq h) (h.ge.trans (res _ _))

theorem val_weighted_fiber_sum_le {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ}
    (h : weighted_sum_on_count_fibre c T n τ ≠ 0) : φ.val (weighted_sum_on_count_fibre c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (count_fibre_tensor_comparison c T n τ) h).trans_eq ?_
  rcases n with _ | n
  · simp [val_zero_power]
  · refine φ.pow _ ?_
    rintro rfl
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    exact nonzero_of_weighted_fibre_sum_ne_zero hz (by simp [exists_uniform_valuation_bound_of_is_algebraic])

def weighted_rational_sum_bound (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, weighted_sum_on_count_fibre (fun _ a => a) T n τ ≠ 0 →
    φ.val (weighted_sum_on_count_fibre (fun _ a => a) T n τ) + weighted_degree_sum wt τ ≤ n * s + C * Real.log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem weighted_rational_sum_bound.weighted_value_le_log_bound (h : φ.weighted_rational_sum_bound T wt s C)
    (hR : weighted_polynomial_relation_1 R (fun _ => w) (exists_uniform_valuation_bound_of_is_algebraic n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1) := by
  classical
  set U : (∀ v, X v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ := fun τ =>
    if w ≤ weighted_degree_sum wt fun v a => τ v a then weighted_sum_on_count_fibre (fun _ a => a) T n fun v a => τ v a else 0 with hU
  have hsum (z : ∀ v, Fin n → X v) : (∑ τ, U τ) z = if w ≤ ∑ v, ∑ i, wt v (z v i) then exists_uniform_valuation_bound_of_is_algebraic n T z else 0 := by
    rw [sum_eq_supported_term (c := fun _ a => a) U fun τ z hz => ?_]
    · have hz : ∀ v, lie_102 (fun a => a) (z v) = fun a => (label_count (fun _ a => a) z v a : ℕ) := fun _ => rfl
      simp only [hU, weighted_count_eq_sum (c := fun _ a => a) wt hz, ite_apply, weighted_sum_on_count_fibre_eq _ T hz, Pi.zero_apply]
    · simp only [hU, ite_apply, weighted_sum_eq_zero_of_count_ne _ T hz, Pi.zero_apply, ite_self]
  obtain ⟨A, e, hA⟩ := hR.mat_100 (U := ∑ τ, U τ) (fun z hz => by rw [hsum, ite_eq_left hz])
    fun z hz => by rw [hsum, ite_eq_right hz.not_ge]
  have h1 := φ.sum_le U (s := n * s + C * Real.log (n + 1) - w) (fun τ hτ => ?_) (hA.local_factor_congruence h0)
  · rw [log_card_function_family] at h1
    have h2 := φ.siegel_value_le_of_polynomial_map hA h0
    linarith
  · simp only [hU] at hτ ⊢
    split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    · exact absurd rfl hτ

theorem weighted_rational_sum_bound.le (h : φ.weighted_rational_sum_bound T wt s C)
    (hR : weighted_polynomial_relation_1 R (fun _ => w) (exists_uniform_valuation_bound_of_is_algebraic n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) : φ.val R + w ≤ n * s := by
  refine le_of_log_error_1 (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) (n := n) fun m _ => ?_
  have hm : weighted_polynomial_relation_1 (exists_uniform_valuation_bound_of_is_algebraic m R) (fun _ => m * w) (exists_uniform_valuation_bound_of_is_algebraic (m * n) T) fun z => ∑ v, ∑ k, wt v (z v k) := by
    have hp : weighted_polynomial_relation_1 (exists_uniform_valuation_bound_of_is_algebraic m R) (fun _ => m * w) (exists_uniform_valuation_bound_of_is_algebraic m (exists_uniform_valuation_bound_of_is_algebraic n T)) fun z => ∑ j, ∑ v, ∑ i, wt v (z v j i) := by
      simpa using hR.exists_uniform_valuation_bound_of_is_algebraic m
    refine hp.rename (fun v => (exists_arithmetic_threshold (X v) m n).symm) (fun z => by rw [← nested_power_bound_eq]; simp) fun z => ?_
    rw [sum_comm]
    exact (sum_congr rfl fun v _ => by rw [← sum_flatten_eq_sum_sum]; simp).le
  have := h.weighted_value_le_log_bound hm (siegel_pow_ne_zero h0 m)
  rw [φ.pow m h0] at this
  push_cast at this ⊢
  linarith

variable (φ)

theorem weighted_tensor_value_formula (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    BddAbove {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ weighted_sum_on_count_fibre (fun _ a => a) T n τ ≠ 0 ∧
      r = (φ.val (weighted_sum_on_count_fibre (fun _ a => a) T n τ) + weighted_degree_sum wt τ) / n} := by
  refine ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩
  rintro _ ⟨n, τ, hn, h, rfl⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  rw [div_le_iff₀' (by exact_mod_cast hn), mul_add, weighted_count_eq_sum wt (counts_eq_of_weighted_sum_ne_zero hz), mul_sum]
  refine add_le_add (φ.val_weighted_fiber_sum_le h) (sum_le_sum fun v _ => ?_)
  calc ∑ i, wt v (z v i) ≤ ∑ _i : Fin n, ∑ a, |wt v a| := sum_le_sum fun i _ =>
        (le_abs_self _).trans (single_le_sum (f := fun a => |wt v a|) (fun _ _ => abs_nonneg _) (mem_univ _))
    _ = _ := by simp

theorem weighted_tensor_size_spec (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) : φ.weighted_rational_sum_bound T wt (φ.weighted_tensor_size T wt) 0 := by
  intro n τ h
  rw [zero_mul, add_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    simpa [weighted_count_eq_sum wt (counts_eq_of_weighted_sum_ne_zero hz)] using φ.val_weighted_fiber_sum_le h
  · exact (div_le_iff₀' (by exact_mod_cast hn)).1 (le_csSup (φ.weighted_tensor_value_formula T wt) ⟨n, τ, hn, h, rfl⟩)

theorem valuation_add_weight_le_tensor_size (hR : weighted_polynomial_relation_1 R (fun _ => w) (exists_uniform_valuation_bound_of_is_algebraic n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.weighted_tensor_size T wt := (φ.weighted_tensor_size_spec T wt).le hR h0

theorem weight_bound_of_support (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = exists_uniform_valuation_bound_of_is_algebraic n T fun v => f v (x v)) (hlo_118 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.weighted_tensor_size T wt :=
  φ.valuation_add_weight_le_tensor_size ((weighted_polynomial_relation_1.exists_root_reflection_matrix _ _).exi_108 f p hR hlo_118 hw) h0

theorem weighted_slope_le_of_fiber_bounds (h0 : T ≠ 0) (h : ∀ n τ, weighted_sum_on_count_fibre (fun _ a => a) T n τ ≠ 0 →
    φ.val (weighted_sum_on_count_fibre (fun _ a => a) T n τ) + weighted_degree_sum wt τ ≤ n * s) : φ.weighted_tensor_size T wt ≤ s := by
  refine csSup_le ?_ ?_
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 (siegel_pow_ne_zero h0 1)
    refine ⟨_, 1, fun v => lie_102 (fun a => a) (z v), one_pos, fun hp => hz ?_, rfl⟩
    rw [← weighted_sum_on_count_fibre_eq (fun _ a => a) T fun _ => rfl, hp]
  · rintro _ ⟨n, τ, hn, hp, rfl⟩
    exact (div_le_iff₀' (by exact_mod_cast hn)).2 (h n τ hp)

theorem _root_.Ari_102.FiniteConfigurations.weighted_polynomial_relation_1.weighted_sum_on_count_fibre {Λ : V → Type} [∀ v, Fintype (Λ v)] (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ)
    {τ : ∀ v, Λ v → ℕ} {U : (∀ v, Y v) → ℚ} {mem_weight_of_fixed_of_mem_weight : (∀ v, Y v) → ℝ} (h : weighted_polynomial_relation_1 (exists_uniform_valuation_bound_of_is_algebraic n T) (fun z => ∑ v, ∑ i, β v (c v (z v i))) U mem_weight_of_fixed_of_mem_weight) :
    weighted_polynomial_relation_1 (weighted_sum_on_count_fibre c T n τ) (fun _ => weighted_degree_sum β τ) U mem_weight_of_fixed_of_mem_weight :=
  h.exi_108 (fun _ a => a) (fun v a => lie_102 (c v) a = τ v) (fun _ => weighted_sum_on_count_fibre_eq c T)
    (fun _ => weighted_sum_eq_zero_of_count_ne c T) fun _ hx => (weighted_count_eq_sum β hx).le

theorem weighted_rational_sum_bound.weighted_slope_le_of_fiber_bounds {φ : BoundedTensorFunctional V} (h : φ.weighted_rational_sum_bound T wt s C) (h0 : T ≠ 0) : φ.weighted_tensor_size T wt ≤ s :=
  φ.weighted_slope_le_of_fiber_bounds h0 fun _ _ hp => h.le ((weighted_polynomial_relation_1.exists_root_reflection_matrix _ _).weighted_sum_on_count_fibre (fun _ a => a) wt) hp

end BoundedTensorFunctional
end Ari_102.FiniteConfigurations

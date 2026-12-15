module

public import P.SiegelPowNeZero_M06599

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteCounting_1
variable {B Z W V Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]

def rational_weight_condition (θ : B → Z → ℚ) : Prop := ∀ b z, θ b z = 0 ∨ θ b z = 1

theorem tensor_power_differential_family (T : Inv_100 B Z W V X) (u : B → Z → W) (θ : B → Z → ℚ) (m : ℕ) :
    exists_uniform_valuation_bound_of_is_algebraic m (T.differential_family_estimate u θ) = (T.exists_uniform_valuation_bound_of_is_algebraic m).differential_family_estimate (fun b z i => u b (z i)) fun b z => ∏ i, θ b (z i) := by
  funext x
  simp only [exists_uniform_valuation_bound_of_is_algebraic, Inv_100.differential_family_estimate, Inv_100.exists_uniform_valuation_bound_of_is_algebraic, Fintype.prod_sum, prod_mul_distrib]
  rw [← (Equiv.piComm fun (_ : B) (_ : Fin m) => Z).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.prod_comm]
  rfl

private def split (m ν : ℕ) (Y : Type) : (Fin (m * ν) → Y) ≃ (Fin m → Fin ν → Y) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Y)).trans (Equiv.curry _ _ _)

private theorem differential_family_split_blocks (T : Inv_100 B Z W V X) (m ν : ℕ) (u : B → (Fin m → Fin ν → Z) → Fin m → Fin ν → W)
    (θ : B → (Fin m → Fin ν → Z) → ℚ) (x : ∀ v, Fin (m * ν) → X v) :
    (T.exists_uniform_valuation_bound_of_is_algebraic (m * ν)).differential_family_estimate (fun b z => (split m ν W).symm (u b (split m ν Z z))) (fun b z => θ b (split m ν Z z)) x =
      ((T.exists_uniform_valuation_bound_of_is_algebraic ν).exists_uniform_valuation_bound_of_is_algebraic m).differential_family_estimate u θ fun v => split m ν (X v) (x v) := by
  simp only [Inv_100.differential_family_estimate, Inv_100.exists_uniform_valuation_bound_of_is_algebraic]
  rw [← (Equiv.piCongrRight fun _ : B => split m ν Z).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [split, Function.uncurry]

private theorem differential_family_sum_expansion {J : Type} [Fintype J] [DecidableEq J] (T : Inv_100 B Z W V X) (u : B → Z → W)
    (key : Z → J) (c : B → J → ℚ) : T.differential_family_estimate u (fun b z => c b (key z)) =
      ∑ γ : B → J, (∏ b, c b (γ b)) • T.differential_family_estimate u fun b z => if key z = γ b then 1 else 0 := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Inv_100.differential_family_estimate, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fun b => key (z b))]
  · simp
  · intro γ _ hγ
    rw [Fintype.prod_boole, ite_eq_right fun h => hγ (funext h).symm, zero_mul, mul_zero]
  · simp

private def extended_index [DecidableEq Z] {m : ℕ} (z : Fin m → Z) (a : Z) : Fin (m + 1) :=
  ⟨#{i | z i = a}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin m))⟩

private theorem prod_eq_prod_pow_count [DecidableEq Z] {m : ℕ} (f : Z → ℚ) (z : Fin m → Z) :
    ∏ i, f (z i) = ∏ a, f a ^ (extended_index z a : ℕ) := by
  rw [← prod_fiberwise univ z]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_congr rfl fun i hi => congrArg f (mem_filter.1 hi).2, prod_const]
  rfl

private theorem le_of_linear_le_add_log_1 {a b c : ℝ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + c * Real.log (m + 1)) : a ≤ b := by
  have exh_100 : Tendsto (fun m : ℕ => Real.log (m + 1) / m) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun m : ℕ => b + c * (Real.log (m + 1) / m)) atTop (𝓝 b) := by
    simpa using (exh_100.const_mul c).const_add b
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hm']
  linarith [h m hm]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : MonotoneTensorFunctional Q) {T : Inv_100 B Z W V X} (y : V → Q)

private theorem valuation_differential_family_bound {s : ℝ} (h : ∀ m : ℕ, 0 < m → ∀ u θ, rational_weight_condition θ → (T.exists_uniform_valuation_bound_of_is_algebraic m).differential_family_estimate u θ ≠ 0 →
    F.val (is_term_eval_section ((T.exists_uniform_valuation_bound_of_is_algebraic m).differential_family_estimate u θ) y) ≤ m * s) (u : B → Z → W) (θ : B → Z → ℚ) (h0 : T.differential_family_estimate u θ ≠ 0) :
    F.val (is_term_eval_section (T.differential_family_estimate u θ) y) ≤ s := by
  classical
  refine le_of_linear_le_add_log_1 (c := F.g y * (Fintype.card B * Fintype.card Z)) fun m hm => ?_
  have hsum := tensor_power_differential_family T u θ m
  simp only [prod_eq_prod_pow_count] at hsum
  rw [differential_family_sum_expansion (T.exists_uniform_valuation_bound_of_is_algebraic m) _ extended_index fun b τ => ∏ a, θ b a ^ (τ a : ℕ)] at hsum
  have hle := F.bound_of_disjoint_prime_supports _ y (s := m * s) (fun γ hγ => by
    rw [F.smul (left_ne_zero_of_smul hγ)]
    exact h m hm _ _ (fun b z => by split_ifs <;> simp) (right_ne_zero_of_smul hγ))
    (hsum ▸ Ari_102.siegel_pow_ne_zero h0 m)
  rw [← hsum, F.pow] at hle
  simpa [mul_assoc] using hle

theorem tensor_power_valuation_estimate {s : ℝ} (h : ∀ ν : ℕ, 0 < ν → ∀ u θ, rational_weight_condition θ → (T.exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ ≠ 0 →
    F.val (is_term_eval_section ((T.exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ) y) ≤ ν * s) (ν : ℕ) (u : B → (Fin ν → Z) → Fin ν → W)
    (θ : B → (Fin ν → Z) → ℚ) (h0 : (T.exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ ≠ 0) : F.val (is_term_eval_section ((T.exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ) y) ≤ ν * s := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · simpa using eval_section_value_le_log_card_sum F ((T.exists_uniform_valuation_bound_of_is_algebraic 0).differential_family_estimate u θ) y
  refine valuation_differential_family_bound F y (fun m hm u' θ' hθ h_loc_23187 => ?_) u θ h0
  have hequiv := rational_weight_compatibility.finite_blowup_sequence_of_relation (fun v => split m ν (X v)) (differential_family_split_blocks T m ν u' θ')
  rw [← F.congr hequiv, ← mul_assoc, ← Nat.cast_mul]
  exact h _ (Nat.mul_pos hm hν) _ _ (fun b z => hθ b _) (hequiv.2.exists_residue_specialization.local_factor_congruence h_loc_23187)

end Ari_102.FiniteConfigurations.FiniteCounting_1

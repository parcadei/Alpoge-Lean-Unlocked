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
  simp only [Ari_102.exists_uniform_valuation_bound_of_is_algebraic, Inv_100.differential_family_estimate, Inv_100.exists_uniform_valuation_bound_of_is_algebraic, Fintype.prod_sum, prod_mul_distrib]
  refine Fintype.sum_equiv (Equiv.piComm fun _ _ => Z) _ _ fun p => ?_
  simp only [Equiv.piComm_apply, Function.swap]
  rw [Finset.prod_comm]

private def split (m ν : ℕ) (Y : Type) : (Fin (m * ν) → Y) ≃ (Fin m → Fin ν → Y) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Y)).trans (Equiv.curry _ _ _)

private theorem differential_family_split_blocks (T : Inv_100 B Z W V X) (m ν : ℕ)
    (u : B → (Fin m → Fin ν → Z) → Fin m → Fin ν → W)
    (θ : B → (Fin m → Fin ν → Z) → ℚ) (x : ∀ v, Fin (m * ν) → X v) :
    (T.exists_uniform_valuation_bound_of_is_algebraic (m * ν)).differential_family_estimate (fun b z => (split m ν W).symm (u b (split m ν Z z)))
        (fun b z => θ b (split m ν Z z)) x =
      ((T.exists_uniform_valuation_bound_of_is_algebraic ν).exists_uniform_valuation_bound_of_is_algebraic m).differential_family_estimate u θ fun v => split m ν (X v) (x v) := by
  simp only [Inv_100.differential_family_estimate, Inv_100.exists_uniform_valuation_bound_of_is_algebraic]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => split m ν Z) _ _ fun z => ?_
  simp only [Equiv.piCongrRight_apply]
  congr 1
  rw [← Fintype.prod_prod_type']
  refine Eq.symm (Fintype.prod_equiv finProdFinEquiv _ _ fun p => ?_)
  exact congrArg (fun w => T _ w _) (funext fun b => congrArg
    (fun q : Fin m × Fin ν => u b (split m ν Z (z b)) q.1 q.2)
    (finProdFinEquiv.symm_apply_apply p).symm)

private theorem differential_family_sum_expansion {J : Type} [Fintype J] [DecidableEq J] (T : Inv_100 B Z W V X)
    (u : B → Z → W) (key : Z → J) (c : B → J → ℚ) : T.differential_family_estimate u (fun b z => c b (key z)) =
      ∑ γ : B → J, (∏ b, c b (γ b)) • T.differential_family_estimate u fun b z => if key z = γ b then 1 else 0 := by
  funext x
  simp only [Inv_100.differential_family_estimate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single fun b => key (z b)]
  · simp
  · intro γ _ hγ
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hγ
    exact mul_eq_zero_of_right _
      (mul_eq_zero_of_left (prod_eq_zero (mem_univ b) (ite_eq_right hb.symm)) _)
  · simp

private def extended_index [DecidableEq Z] {m : ℕ} (z : Fin m → Z) (a : Z) : Fin (m + 1) :=
  ⟨#{i | z i = a}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin m))⟩

private theorem le_of_linear_le_add_log_1 {a b c : ℝ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + c * Real.log (m + 1)) : a ≤ b := by
  have h1 : Tendsto (fun m : ℕ => c * (Real.log (m + 1) / m)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul c
  refine sub_nonpos.1 (ge_of_tendsto h1 ?_)
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.2 hm)]
  linarith [h m hm]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : MonotoneTensorFunctional Q) {T : Inv_100 B Z W V X}
  (y : V → Q)

private theorem valuation_differential_family_bound {s : ℝ} (h : ∀ m : ℕ, 0 < m → ∀ u θ, rational_weight_condition θ →
    (T.exists_uniform_valuation_bound_of_is_algebraic m).differential_family_estimate u θ ≠ 0 → F.val (is_term_eval_section ((T.exists_uniform_valuation_bound_of_is_algebraic m).differential_family_estimate u θ) y) ≤ m * s) (u : B → Z → W)
    (θ : B → Z → ℚ) (h0 : T.differential_family_estimate u θ ≠ 0) :
    F.val (is_term_eval_section (T.differential_family_estimate u θ) y) ≤ s := by
  classical
  refine le_of_linear_le_add_log_1 (c := F.g y * (Fintype.card B * Fintype.card Z)) fun m hm => ?_
  have h1 := Ari_102.siegel_pow_ne_zero h0 m
  rw [← F.pow]
  rw [tensor_power_differential_family, funext₂ fun b (z : Fin m → Z) =>
      ((prod_fiberwise univ z fun i => θ b (z i)).symm.trans (prod_congr rfl fun a _ =>
        (prod_congr rfl fun i hi => congrArg (θ b) (mem_filter.1 hi).2).trans (prod_const _)) :
        _ = ∏ a, θ b a ^ (extended_index z a : ℕ)),
    differential_family_sum_expansion _ _ extended_index fun b k => ∏ a, θ b a ^ (k a : ℕ)] at h1 ⊢
  refine (F.bound_of_disjoint_prime_supports _ y (s := m * s) (fun γ hγ => ?_) h1).trans ?_
  · rw [F.smul (smul_ne_zero_iff.1 hγ).1]
    exact h m hm _ _ (fun _ _ => (ite_eq_or_eq _ _ _).symm) (smul_ne_zero_iff.1 hγ).2
  · push_cast [Fintype.card_fun, Fintype.card_fin, Real.log_pow]
    linarith

theorem tensor_power_valuation_estimate {s : ℝ} (h : ∀ ν : ℕ, 0 < ν → ∀ u θ, rational_weight_condition θ →
    (T.exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ ≠ 0 → F.val (is_term_eval_section ((T.exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ) y) ≤ ν * s) (ν : ℕ)
    (u : B → (Fin ν → Z) → Fin ν → W) (θ : B → (Fin ν → Z) → ℚ) (h0 : (T.exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ ≠ 0) :
    F.val (is_term_eval_section ((T.exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ) y) ≤ ν * s := by
  obtain rfl | hν := ν.eq_zero_or_pos
  · simpa using eval_section_value_le_log_card_sum F ((T.exists_uniform_valuation_bound_of_is_algebraic 0).differential_family_estimate u θ) y
  refine valuation_differential_family_bound F y (fun m hm u' θ' hz eva_108 => ?_) u θ h0
  have int_109 := rational_weight_compatibility.finite_blowup_sequence_of_relation (fun v => split m ν (X v)) (differential_family_split_blocks T m ν u' θ')
  rw [← F.congr int_109 y]
  exact (h _ (Nat.mul_pos hm hν) _ _ (fun b z => hz b _) (int_109.2.exists_residue_specialization.local_factor_congruence eva_108)).trans_eq
    (by push_cast; ring)

end Ari_102.FiniteConfigurations.FiniteCounting_1

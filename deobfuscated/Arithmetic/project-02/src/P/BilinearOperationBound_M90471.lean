module

public import P.WronskianValuationBounds_M57599
public import P.FiniteIndexHeightBound_M78704

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FiniteFamily_1

def bilinear_operation_bound (K E Y : ℕ) : FiniteCountingParameters := ⟨E, K * Y, K * Y, 0, Y⟩

section weighted_complexity_le
variable (p q : FiniteCountingParameters)
@[simp] lemma component_add : (p + q).f670928 = p.f670928 + q.f670928 := rfl
@[simp] lemma cm_add : (p + q).cm = p.cm + q.cm := rfl
@[simp] lemma lower_sum_add : (p + q).s = p.s + q.s := rfl
@[simp] lemma alpha_add : (p + q).α = p.α + q.α := rfl
@[simp] lemma upper_sum_add : (p + q).S = p.S + q.S := rfl
end weighted_complexity_le

lemma flat_on_subinterval {DifferentialGeneratingSystem : Frame} {i₀ i₁ i e h : ℕ} (H : DifferentialGeneratingSystem.Flat i₀ i₁ h) (a : i₀ ≤ i) (b : i + e ≤ i₁) :
    DifferentialGeneratingSystem.Flat i (i + e) h := H.fg_adjoin_and_is_transcendence_basis a ((Nat.le_add_right i e).trans b) b

lemma ratio_multiplier_mono {a b : ℕ} (h : a ≤ b) : eta_100 a ≤ eta_100 b :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right h)) 3

lemma one_le_ratio_multiplier (a : ℕ) : 1 ≤ eta_100 a := Nat.one_le_pow _ _ (Nat.succ_pos _)

variable [V : Val] {DifferentialGeneratingSystem : Frame} {T h i W W' N N' τ τ' v v' b b' k : ℕ} {p q : FiniteCountingParameters}

lemma weighted_norm_bound.mono (H : weighted_norm_bound DifferentialGeneratingSystem T h i p W N τ v) (e : p.Le q) (hF : DifferentialGeneratingSystem.Flat i (i + q.f670928) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : τ' ≤ τ) (h4 : v' ≤ v) : weighted_norm_bound DifferentialGeneratingSystem T h i q W' N' τ' v' := fun Q J PrimeAdicLiftingHypotheses Kv _ _ _ _ a b c d =>
  (H Q J PrimeAdicLiftingHypotheses Kv (a.trans h1) (b.trans h2) (c.trans h3) (d.trans h4)).mono e hF

lemma finite_size_condition_1.mono (H : finite_size_condition_1 DifferentialGeneratingSystem T h i p W N b) (e : p.Le q) (hF : DifferentialGeneratingSystem.Flat i (i + q.f670928) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : b' ≤ b) : finite_size_condition_1 DifferentialGeneratingSystem T h i q W' N' b' := fun Q J PrimeAdicLiftingHypotheses Kv _ _ _ _ a b c =>
  (H Q J PrimeAdicLiftingHypotheses Kv (a.trans h1) (b.trans h2) (c.trans h3)).mono e hF

lemma finite_size_condition_1.finite_family_of_curried_bounds (hN : N ≤ 2 ^ k) : finite_size_condition_1 DifferentialGeneratingSystem T h i ⟨0, 0, W * (1000 * N * (b + 1) * (k + 1) ^ 2), 0, 0⟩ W N b := by
  intro Q J PrimeAdicLiftingHypotheses Kv _ _ _ _ hQ blo_104 hb
  have hp : differential_data_joint_weight_filtration (W * (1000 * N * (b + 1) * (k + 1) ^ 2)) fun x : Q × J × (PrimeAdicLiftingHypotheses ⊕ Kv) → F =>
      ∏ q, Deduction_1 fun p => x (q, p) := by
    let := Val.aeval_zero_of_universal_vanishing
    refine growth_le_of_power_bound (joint_weight_filtration_prod fun q => joint_weight_filtration_reindex (joint_filtration_of_card_le (blo_104.trans hN)) fun p => (q, p)) ?_
    gcongr
  exact Box.reindex_bounded_family (@differential_height_family_condition.exists_column_choice_for_det_product Val.aeval_zero_of_universal_vanishing _ _ _ _ _ hp) fun x => is_admissible_scalar.witt_filtration_finset_prod fun g => is_admissible_scalar.witt_filtration_finset_prod fun q => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _

lemma finite_size_condition_1.exists_simple_lie_algebra_realization (H : finite_size_condition_1 DifferentialGeneratingSystem T h i p W N b) (hN : N ≤ 2 ^ k) (hb : τ + v + 2 * k + 3 ≤ b) :
    weighted_norm_bound DifferentialGeneratingSystem T h i (p + ⟨0, W * N * b, W * N * b + W * N * b, 0, 0⟩) W N τ v := by
  intro Q J PrimeAdicLiftingHypotheses Kv _ _ _ _ hQ blo_104 ht wed_100
  refine Box.use ((finite_index_height_bound T k Q J PrimeAdicLiftingHypotheses Kv (blo_104.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ hQ blo_104 ?_)
  · gcongr; omega
  · gcongr; omega
  · simp; omega

lemma finite_family_parameter_bound {G β L B n d τ₁ τ₂ s a : ℕ} (period_function_space : 0 < G) (h_ne_zero_720 : 0 < β) (constantZero_1 : 0 < B) (hN : N ≤ G * B * β)
    (wed_100 : b' + 1 ≤ L * d) (hb : L * d + b' + 1 ≤ b) (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁)
    (h2 : G * n ≤ 2 ^ τ₂) (hs : 10 ^ 8 * (L + 1) * W * (G * n * β) * (b + τ₁ + τ₂) ≤ s)
    (ha : 10 * L * W * (G * n * β) * (b + τ₁ + τ₂) ≤ a)
    (H : weighted_norm_bound DifferentialGeneratingSystem T h i p (W * (L * G)) (2 * (n * β)) τ₁ b)
    (H' : weighted_norm_bound DifferentialGeneratingSystem T h (i + p.f670928) q (W * L) (2 * (G * n)) τ₂ (β * b)) (hF : DifferentialGeneratingSystem.Flat i (i + (p.f670928 + q.f670928)) h) :
    finite_size_condition_1 DifferentialGeneratingSystem T h i (p + q + ⟨0, a, s + a, 0, 0⟩) W N b' := by
  intro Q J PrimeAdicLiftingHypotheses Kv _ _ _ _ hQ blo_104 ht
  have R := cardinality_parameter_estimate (T := T) (b := b) Q J PrimeAdicLiftingHypotheses Kv period_function_space h_ne_zero_720 constantZero_1 (blo_104.trans hN) (le_trans (by omega) wed_100)
    (le_trans (by omega) hb) hn h1 h2
  refine Box.use (R.mono (le_trans (by gcongr) hs) le_rfl (le_trans (by gcongr) ha)) (Box.both (H _ _ _ _ ?_ ?_ ?_ ?_)
    (H' _ _ _ _ ?_ ?_ ?_ ?_) (fun x => is_admissible_scalar.witt_filtration_finset_prod fun g => is_admissible_scalar.witt_filtration_finset_prod fun q => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _)
    (fun x => is_admissible_scalar.witt_filtration_finset_prod fun g => is_admissible_scalar.witt_filtration_finset_prod fun q => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _) hF)
  all_goals simp only [Fintype.card_prod, Fintype.card_fin, le_refl]
  all_goals gcongr

end FiniteFamily_1
end
end Ari_102.PolynomialEliminationData

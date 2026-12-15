module

public import P.WronskianValuationBounds_M33991
public import P.LogQuadraticBound_M41337

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSetFamilies
open Flat (half_support_integral)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

abbrev coefficient_order_condition (T : (∀ v, X v) → ℚ) : Type := {x // T x ≠ 0}

def eval2_pderiv_sum_smul_map (T : (∀ v, X v) → ℚ) (x : coefficient_order_condition T) : ℚ := T x.1

def change_box_modulus (T : (∀ v, X v) → ℚ) (v : V) : Setoid (coefficient_order_condition T) := Setoid.ker fun x => x.1 v

variable {T : (∀ v, X v) → ℚ}

theorem nonempty_coeff_order_of_ne_zero (hT : T ≠ 0) : Nonempty (coefficient_order_condition T) :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; ⟨⟨x, hx⟩⟩

theorem lower_left_entry_nonzero (hT : T ≠ 0) : eval2_pderiv_sum_smul_map T ≠ 0 :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; Function.ne_iff.2 ⟨⟨x, hx⟩, hx⟩

theorem coefficient_order_ext {x x' : coefficient_order_condition T} (h : ∀ v, change_box_modulus T v x x') : x = x' := Subtype.ext (funext h)

private theorem valuation_transfer_projection_1 {P : Type} [Fintype P] (π : P → V) :
    (valuation_transfer_of_weights (eval2_pderiv_sum_smul_map T) fun p x => x.1 (π p)) = valuation_transfer_of_weights T fun p x => x (π p) := by
  classical
  funext z
  rw [valuation_transfer_of_weights, valuation_transfer_of_weights, ← sum_filter_of_ne (s := univ) (p := fun x => T x ≠ 0) fun x _ hx h0 => hx (by simp [h0])]
  rw [sum_subtype (p := fun x => T x ≠ 0) (F := inferInstance) _ fun x => by simp]
  rfl

variable (G : Flat)

theorem flat_value_change_box [Nonempty V] (y : V → double_block_equiv) : G.val (is_term_eval_section T y) = weighted_flat_value G (eval2_pderiv_sum_smul_map T) y (change_box_modulus T) := by
  have h : (valuation_transfer_of_weights T fun v x => x v) = T := funext fun z => by
    rw [valuation_transfer_of_weights, sum_eq_single z (fun x _ hx => ite_eq_right fun hz => hx (funext hz).symm) (by simp)]
    simp
  conv_lhs => rw [← h, ← valuation_transfer_projection_1 fun v => v, valuation_transfer_eq_kernel_flat_value]
  rfl

theorem weighted_flat_value_eq [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (y : V × A → double_block_equiv) :
    G.val (is_term_eval_section (tensor_power_eval T A) y) = weighted_flat_value G (eval2_pderiv_sum_smul_map T) y fun p => change_box_modulus T p.1 := by
  have h : tensor_power_eval T A = valuation_transfer_of_weights T fun p x => x p.1 := funext fun z => sum_congr rfl fun x _ => ite_congr_of_iff Iff.rfl
  rw [h, ← valuation_transfer_projection_1 Prod.fst, valuation_transfer_eq_kernel_flat_value]
  rfl

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem coordinate_influence_eq_functional (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : coordinate_influence T v = lie_100 (change_box_modulus T v) := by
  classical
  rw [coordinate_influence, lie_100, change_box_modulus, Nat.card_congr (Setoid.quotientKerEquivRange _), ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  congr 2
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp)

@[reducible] def coefficient_mul_action (h : BoundedPermutationWeights T ξ Y Γ ρ) : MulAction Γ (coefficient_order_condition T) where
  smul g x := ⟨fun v => ρ v g (x.1 v), (h.inv g x.1).trans_ne x.2⟩
  one_smul x := Subtype.ext (funext fun v => by change ρ v 1 _ = _; rw [map_one]; rfl)
  mul_smul g g' x := Subtype.ext (funext fun v => by change ρ v (g * g') _ = _; rw [map_mul]; rfl)

theorem change_box_modulus_le (h : BoundedPermutationWeights T ξ Y Γ ρ) (e : E) : change_box_modulus T (.inl false) ≤ change_box_modulus T (.inr e) :=
  fun x x' hx => h.square_corner_bounds_reindex x.1 x'.1 x.2 x'.2 hx e

theorem change_box_modulus_mono (h : BoundedPermutationWeights T ξ Y Γ ρ) {e e' : E} (he : ξ e ≤ ξ e') : change_box_modulus T (.inr e) ≤ change_box_modulus T (.inr e') :=
  fun x x' hx => h.chain x.1 x'.1 x.2 x'.2 e e' he hx

theorem coordinate_factor_smul (h : BoundedPermutationWeights T ξ Y Γ ρ) (g : Γ) (x : coefficient_order_condition T) :
    letI := coefficient_mul_action h; eval2_pderiv_sum_smul_map T (g • x) = eval2_pderiv_sum_smul_map T x := h.inv g x.1

theorem permutation_vertex_bound (h : BoundedPermutationWeights T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := coefficient_mul_action h; invariant_setoid_1 Γ (change_box_modulus T v) :=
  fun g _ _ hx => congrArg (ρ v g) hx

theorem permutation_weight_estimate (h : BoundedPermutationWeights T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := coefficient_mul_action h; invariant_setoid Γ (change_box_modulus T v) := by
  let := coefficient_mul_action h
  have end' : ∀ s, invariant_setoid Γ (change_box_modulus T (.inl s)) := fun s x x' => h.trans s x.1 x'.1 x.2 x'.2
  rcases v with s | e
  exacts [end' s, (end' false).mono (change_box_modulus_le h e)]

end chain

end Ari_102.FiniteConfigurations.FiniteSetFamilies

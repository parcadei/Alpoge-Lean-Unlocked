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
  let ⟨x, hx⟩ := Function.ne_iff.mp hT; ⟨⟨x, hx⟩⟩

theorem lower_left_entry_nonzero (hT : T ≠ 0) : eval2_pderiv_sum_smul_map T ≠ 0 :=
  fun h => (nonempty_coeff_order_of_ne_zero hT).elim fun x => x.2 (congrFun h x)

theorem coefficient_order_ext {x x' : coefficient_order_condition T} (h : ∀ v, change_box_modulus T v x x') : x = x' := Subtype.ext (funext h)

private theorem valuation_transfer_projection_1 {P : Type} [Fintype P] (π : P → V) :
    (valuation_transfer_of_weights (eval2_pderiv_sum_smul_map T) fun p x => x.1 (π p)) = valuation_transfer_of_weights T fun p x => x (π p) := by
  funext z
  unfold valuation_transfer_of_weights eval2_pderiv_sum_smul_map
  rw [← sum_filter_of_ne (p := (T · ≠ 0)) fun x _ => mt fun h => by simp [h],
    ← sum_subtype_eq_sum_filter, subtype_univ]

open Classical in
private theorem valuation_transfer_projection : valuation_transfer_of_weights T (fun v (x : ∀ v, X v) => x v) = T := by
  funext z
  refine (Fintype.sum_eq_single z fun x hx => ?_).trans (by simp)
  exact if_neg fun h => hx (funext h).symm

variable (G : Flat)

theorem flat_value_change_box [Nonempty V] (y : V → double_block_equiv) : G.val (is_term_eval_section T y) = weighted_flat_value G (eval2_pderiv_sum_smul_map T) y (change_box_modulus T) := by
  have h := valuation_transfer_eq_kernel_flat_value G (eval2_pderiv_sum_smul_map T) (fun v x => x.1 v) y
  rwa [valuation_transfer_projection_1, valuation_transfer_projection] at h

theorem weighted_flat_value_eq [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (y : V × A → double_block_equiv) :
    G.val (is_term_eval_section (tensor_power_eval T A) y) = weighted_flat_value G (eval2_pderiv_sum_smul_map T) y fun p => change_box_modulus T p.1 := by
  have h : tensor_power_eval T A = valuation_transfer_of_weights T fun (p : V × A) x => x p.1 :=
    funext fun z => sum_congr rfl fun x _ => ite_congr_of_iff Iff.rfl
  rw [h, ← valuation_transfer_projection_1 Prod.fst]
  apply valuation_transfer_eq_kernel_flat_value

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ]
  {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem coordinate_influence_eq_functional (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) :
    coordinate_influence T v = lie_100 (change_box_modulus T v) := by
  unfold coordinate_influence lie_100
  congr 2
  rw [← Nat.card_eq_finsetCard]
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp)).trans
    (Nat.card_congr (Setoid.quotientKerEquivRange fun x : coefficient_order_condition T => x.1 v)).symm

@[reducible] def coefficient_mul_action (h : BoundedPermutationWeights T ξ Y Γ ρ) : MulAction Γ (coefficient_order_condition T) where
  smul g x := ⟨fun v => ρ v g (x.1 v), (h.inv g x.1).trans_ne x.2⟩
  one_smul x := Subtype.ext (funext fun v => by change ρ v 1 _ = _; rw [map_one]; rfl)
  mul_smul g g' x :=
    Subtype.ext (funext fun v => by change ρ v (g * g') _ = _; rw [map_mul]; rfl)

theorem change_box_modulus_le (h : BoundedPermutationWeights T ξ Y Γ ρ) (e : E) :
    change_box_modulus T (.inl false) ≤ change_box_modulus T (.inr e) :=
  fun x x' hx => h.square_corner_bounds_reindex x.1 x'.1 x.2 x'.2 hx e

theorem change_box_modulus_mono (h : BoundedPermutationWeights T ξ Y Γ ρ) {e e' : E} (he : ξ e ≤ ξ e') :
    change_box_modulus T (.inr e) ≤ change_box_modulus T (.inr e') :=
  fun x x' hx => h.chain x.1 x'.1 x.2 x'.2 e e' he hx

theorem coordinate_factor_smul (h : BoundedPermutationWeights T ξ Y Γ ρ) (g : Γ) (x : coefficient_order_condition T) :
    letI := coefficient_mul_action h; eval2_pderiv_sum_smul_map T (g • x) = eval2_pderiv_sum_smul_map T x :=
  h.inv g x.1

theorem permutation_vertex_bound (h : BoundedPermutationWeights T ξ Y Γ ρ) (v : Bool ⊕ E) :
    letI := coefficient_mul_action h; invariant_setoid_1 Γ (change_box_modulus T v) :=
  fun g _ _ hx => congrArg (ρ v g) hx

theorem permutation_weight_estimate (h : BoundedPermutationWeights T ξ Y Γ ρ) (v : Bool ⊕ E) :
    letI := coefficient_mul_action h; invariant_setoid Γ (change_box_modulus T v) := by
  letI := coefficient_mul_action h
  have ho (s : Bool) : invariant_setoid Γ (change_box_modulus T (.inl s)) := fun x x' => h.trans s x.1 x'.1 x.2 x'.2
  rcases v with s | e
  exacts [ho s, (ho false).mono (change_box_modulus_le h e)]

end chain

end Ari_102.FiniteConfigurations.FiniteSetFamilies

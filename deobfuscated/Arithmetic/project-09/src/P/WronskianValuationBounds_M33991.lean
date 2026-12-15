module

public import P.EqOfAgreeOnFinset_M59895

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations
open Flat (half_support_integral)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

def tensor_power_eval (T : (∀ v, X v) → ℚ) (A : Type) (z : ∀ p : V × A, X p.1) : ℚ :=
  open Classical in ∑ x : ∀ v, X v, if ∀ p, z p = x p.1 then T x else 0

def differential_order_condition (G : Flat) (T : (∀ v, X v) → ℚ) (y : V → double_block_equiv) (c : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → double_block_equiv),
    G.val (is_term_eval_section T y) + c * half_support_integral k ≤ G.val (is_term_eval_section (tensor_power_eval T A) fun p => y p.1 + k p.2)

def WronskianValuationBounds (T : (∀ v, X v) → ℚ) (y : V → double_block_equiv) (f₀ c : ℝ) : Prop :=
  ∀ G : Flat, f₀ ≤ G.val (is_term_eval_section T y) → differential_order_condition G T y c

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]

def axis_configuration (ξ : E → ℝ) (L : ℝ) : Bool ⊕ E → double_block_equiv
  | .inl false => 0
  | .inl true => !₂[0, L]
  | .inr e => !₂[ξ e, 0]

open Classical in
def coordinate_influence (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : ℝ := Real.log #{a : X v | ∃ x, T x ≠ 0 ∧ x v = a}

def tensor_weight (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) : ℝ :=
  (∫ s in Set.Ioi (0 : ℝ), ⨆ e, if s ≤ ξ e then coordinate_influence T (.inr e) else 0) / 2

structure BoundedPermutationWeights (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (Y : ℝ) (Γ : Type) [Group Γ]
    (ρ : ∀ v, Γ →* Equiv.Perm (X v)) : Prop where
  ne : T ≠ 0
  scale_y_nonneg_1 : 0 ≤ Y
  range : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y
  square_corner_bounds_reindex : ∀ x x', T x ≠ 0 → T x' ≠ 0 → x (.inl false) = x' (.inl false) → ∀ e, x (.inr e) = x' (.inr e)
  chain : ∀ x x', T x ≠ 0 → T x' ≠ 0 → ∀ e e', ξ e ≤ ξ e' → x (.inr e) = x' (.inr e) → x (.inr e') = x' (.inr e')
  inv : ∀ g x, T (fun v => ρ v g (x v)) = T x
  trans : ∀ (s : Bool) x x', T x ≠ 0 → T x' ≠ 0 → ∃ g, ρ (.inl s) g (x (.inl s)) = x' (.inl s)

end chain

end Ari_102.FiniteConfigurations

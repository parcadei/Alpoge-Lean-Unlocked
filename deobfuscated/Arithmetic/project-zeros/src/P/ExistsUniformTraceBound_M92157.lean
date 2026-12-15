module

public import P.TensorFunctionalPush_M61536
public import P.HalfSupportIntegralEqRange_M85615
public import P.ExistsBoundedCounterexampleCondition_M84136

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations
open Flat (half_support_integral)

structure FiniteVariableFamily : Type 1 where
  V : Type
  X : V → Type
  [vertex_fintype : Fintype V]
  [vertex_decidable_eq : DecidableEq V]
  [sum_index_eq : ∀ v, Fintype (X v)]
  T : (∀ v, X v) → ℚ
  y : V → double_block_equiv
  wt : ∀ v, X v → ℝ
  wei_121 : ℝ

attribute [instance] FiniteVariableFamily.vertex_fintype FiniteVariableFamily.vertex_decidable_eq FiniteVariableFamily.sum_index_eq

def dual_block (p : double_block_equiv) : double_block_equiv := !₂[p 0, -p 1]

namespace FiniteVariableFamily
def is_analytic_over_of_involution_preserving (F : Flat) (a : FiniteVariableFamily) : ℝ := (canonical_tensor_functional F.toMonotoneTensorFunctional a.y).weighted_tensor_size a.T a.wt + a.wei_121
open Classical in
def ex (F : Flat) (G : ℝ) (a : FiniteVariableFamily) : ℝ := if a.T = 0 then 0 else Real.exp (a.is_analytic_over_of_involution_preserving F / G)
def norm_sum_le_homogeneous_card (a : FiniteVariableFamily) (x : ∀ v, a.X v) : ℝ := ∑ v, a.wt v (x v) + a.wei_121

def up (a : FiniteVariableFamily) (c : ℝ) : FiniteVariableFamily := { a with wei_121 := a.wei_121 + c }
def restrict_ultrascale (a : FiniteVariableFamily) (T : (∀ v, a.X v) → ℚ) : FiniteVariableFamily := { a with T := T }
def reweight_variable_family (a : FiniteVariableFamily) (y : a.V → double_block_equiv) (wt : ∀ v, a.X v → ℝ) (wei_121 : ℝ) : FiniteVariableFamily :=
  { a with y := y, wt := wt, wei_121 := wei_121 }
def eval_weighted_homogeneous_scale (a : FiniteVariableFamily) (t : ℝ) : FiniteVariableFamily := a.reweight_variable_family (fun v => t • a.y v) (fun v x => t * a.wt v x) (t * a.wei_121)
def shift (a : FiniteVariableFamily) (c : double_block_equiv) : FiniteVariableFamily := a.reweight_variable_family (fun v => a.y v + c) a.wt a.wei_121
def flat_condition_transpose (a : FiniteVariableFamily) : FiniteVariableFamily := a.reweight_variable_family (fun v => dual_block (a.y v)) a.wt a.wei_121

def mul (a b : FiniteVariableFamily) : FiniteVariableFamily where
  V := a.V ⊕ b.V
  X := Sum.rec a.X b.X
  sum_index_eq := Sum.rec a.sum_index_eq b.sum_index_eq
  T z := a.T (fun v => z (.inl v)) * b.T fun v => z (.inr v)
  y := Sum.elim a.y b.y
  wt := Sum.rec a.wt b.wt
  wei_121 := a.wei_121 + b.wei_121

open Classical in
def exists_adjoin_coeffs_of_valuation_cover {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] (y : V → double_block_equiv) : FiniteVariableFamily where
  V := V
  X _ := M
  T z := if ∀ u v, z u = z v then 1 else 0
  y := y
  wt _ _ := 0
  wei_121 := 0

open Classical in
def variable_condition_extend (a : FiniteVariableFamily) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → double_block_equiv) : FiniteVariableFamily where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  sum_index_eq := Sum.rec a.sum_index_eq fun _ => inferInstance
  T z := if ∀ p, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  wei_121 := a.wei_121

open Classical in
def partial_assignment_value {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)]
    [∀ i, DecidableEq (L i)] [∀ i l, Fintype (X i l)] (i : ι) (T : (∀ l, X i l) → ℚ)
    (z : ∀ p : Σ i, L i, Option (X p.1 p.2)) : ℚ :=
  if ∀ j l, j ≠ i → z ⟨j, l⟩ = none then ∑ x, if ∀ l, z ⟨i, l⟩ = some (x l) then T x else 0 else 0

open Classical in
def substitute_variable_family (a : FiniteVariableFamily) {M : Type} [Fintype M] (v₀ : a.V) (c : a.X v₀ → M) (Y : M → FiniteVariableFamily) : FiniteVariableFamily where
  V := a.V ⊕ Σ m, (Y m).V
  X := Sum.rec a.X fun p => Option ((Y p.1).X p.2)
  sum_index_eq := Sum.rec a.sum_index_eq fun _ => inferInstance
  T z := a.T (fun v => z (.inl v)) *
    partial_assignment_value (X := fun m => (Y m).X) (c (z (.inl v₀))) (Y _).T fun p => z (.inr p)
  y := Sum.elim a.y fun p => (Y p.1).y p.2
  wt := Sum.rec (fun v x => a.wt v x + if h : v = v₀ then (Y (c (h ▸ x))).wei_121 else 0)
    fun p o => o.elim 0 ((Y p.1).wt p.2)
  wei_121 := a.wei_121

open Classical in
def reweight_variable (a : FiniteVariableFamily) (v₀ : a.V) (g : a.X v₀ → ℝ) : FiniteVariableFamily :=
  a.reweight_variable_family a.y (fun v x => a.wt v x + if h : v = v₀ then g (h ▸ x) else 0) a.wei_121
end FiniteVariableFamily

structure CommonPlacement (𝕜 : Type) {V V' : Type} (X : V → Type) (X' : V' → Type) (y : V → double_block_equiv)
    (y' : V' → double_block_equiv) : Type 1 where
  Z : Type
  [fin_equiv_zmod : Fintype Z]
  place : Z → double_block_equiv
  p : V → Z
  p' : V' → Z
  hp : ∀ v, y v = place (p v)
  hp' : ∀ v, y' v = place (p' v)
  A : Z → (∀ v, X v) → (∀ v, X' v) → 𝕜
  loc : ∀ z x₁ x₂ x₁' x₂', (∀ v, p v = z → x₁ v = x₂ v) → (∀ v, p' v = z → x₁' v = x₂' v) →
    A z x₁ x₁' = A z x₂ x₂'

attribute [instance] CommonPlacement.fin_equiv_zmod

def FiniteVariableFamily.SiegelGeneratorStep (a b : FiniteVariableFamily) : Prop :=
  ∃ S : CommonPlacement ℚ a.X b.X a.y b.y, (∀ x, a.T x = ∑ x', (∏ z, S.A z x x') * b.T x') ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.norm_sum_le_homogeneous_card x ≤ b.norm_sum_le_homogeneous_card x'

def FiniteVariableFamily.labelled_configuration_relation : FiniteVariableFamily → FiniteVariableFamily → Prop := Relation.ReflTransGen FiniteVariableFamily.SiegelGeneratorStep

def FiniteVariableFamily.PolynomialGrowthFiltration (a b : FiniteVariableFamily) : Prop :=
  ∃ (S : CommonPlacement (Polynomial ℚ) a.X b.X a.y b.y) (e : ℕ),
    (∀ x, ∀ i ≤ e, (∑ x', (∏ z, S.A z x x') * Polynomial.C (b.T x')).coeff i =
      if i = e then a.T x else 0) ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.norm_sum_le_homogeneous_card x ≤ b.norm_sum_le_homogeneous_card x'

structure Moc_101 (A : Type) : Type 1 where
  L : Type
  X : L → Type
  [h_arg_12038 : Fintype L]
  [h_arg_10539 : DecidableEq L]
  [sum_index_eq : ∀ l, Fintype (X l)]
  T : A → (∀ l, X l) → ℚ
  d : L → double_block_equiv
  wt : ∀ l, X l → ℝ
  wei_121 : ℝ

attribute [instance] Moc_101.h_arg_12038 Moc_101.h_arg_10539 Moc_101.sum_index_eq

namespace Moc_101
variable {A B : Type}
def inv_product_pos_and_le_inv_mul_pow (e : Moc_101 A) : ℝ := ⨆ l, ‖e.d l‖
def norm_sum_le_homogeneous_card (e : Moc_101 A) (x : ∀ l, e.X l) : ℝ := ∑ l, e.wt l (x l) + e.wei_121
def up (e : Moc_101 A) (c : ℝ) : Moc_101 A := { e with wei_121 := e.wei_121 + c }
def eval_weighted_homogeneous_scale (e : Moc_101 A) (t : ℝ) : Moc_101 A :=
  { e with d := fun l => t • e.d l, wt := fun l x => t * e.wt l x, wei_121 := t * e.wei_121 }
def flat_condition_transpose (e : Moc_101 A) : Moc_101 A := { e with d := fun l => dual_block (e.d l) }
def exi_108 (e : Moc_101 A) (f : B → A) : Moc_101 B := { e with T := fun b => e.T (f b) }

open Classical in
def finite_family_of_curried_bounds (A : Type) [Fintype A] : Moc_101 A where
  L := Unit
  X _ := A
  T ω z := if z () = ω then 1 else 0
  d _ := 0
  wt _ _ := 0
  wei_121 := 0

def mul (e : Moc_101 A) (e' : Moc_101 B) : Moc_101 (A × B) where
  L := e.L ⊕ e'.L
  X := Sum.rec e.X e'.X
  sum_index_eq := Sum.rec e.sum_index_eq e'.sum_index_eq
  T ω z := e.T ω.1 (fun l => z (.inl l)) * e'.T ω.2 fun l => z (.inr l)
  d := Sum.elim e.d e'.d
  wt := Sum.rec e.wt e'.wt
  wei_121 := e.wei_121 + e'.wei_121

open Classical in
def wei_100 {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, Moc_101 (A p)) : Moc_101 (∀ p, A p) where
  L := Σ p, (e p).L
  X l := (e l.1).X l.2
  T ω z := ∏ p, (e p).T (ω p) fun l => z ⟨p, l⟩
  d l := (e l.1).d l.2
  wt l := (e l.1).wt l.2
  wei_121 := ∑ p, (e p).wei_121

open Classical in
def eval_sum_elim_eq_algebra_map_mul {ι : Type} [Fintype ι] (a : ι → Moc_101 A) : Moc_101 (ι × A) where
  L := Option (Σ i, (a i).L)
  X := Option.rec ι fun p => Option ((a p.1).X p.2)
  sum_index_eq := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω.1 then
    FiniteVariableFamily.partial_assignment_value (X := fun i => (a i).X) ω.1 ((a ω.1).T ω.2) fun p => z (some p) else 0
  d := fun o => o.elim 0 fun p => (a p.1).d p.2
  wt := Option.rec (fun i => (a i).wei_121) fun p o => o.elim 0 ((a p.1).wt p.2)
  wei_121 := 0

def SiegelGeneratorStep (e e' : Moc_101 A) : Prop :=
  (∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) ∧ ∃ S : CommonPlacement ℚ e.X e'.X e.d e'.d,
    (∀ ω x, e.T ω x = ∑ x', (∏ z, S.A z x x') * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → e.norm_sum_le_homogeneous_card x ≤ e'.norm_sum_le_homogeneous_card x'

def labelled_configuration_relation : Moc_101 A → Moc_101 A → Prop := Relation.ReflTransGen SiegelGeneratorStep
def Eqv (e e' : Moc_101 A) : Prop := e.labelled_configuration_relation e' ∧ e'.labelled_configuration_relation e
def Int_103 [Fintype A] (e : Moc_101 A) : Prop := e.Eqv (finite_family_of_curried_bounds A)
end Moc_101

def matrix_relation_of_modular_compatibility {A B : Type} [Fintype A] [Fintype B] (s : ℝ) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ) :
    FiniteVariableFamily where
  V := t.L ⊕ u.L
  X := Sum.rec t.X u.X
  sum_index_eq := Sum.rec t.sum_index_eq u.sum_index_eq
  T z := ∑ β, ∑ α, k β α * t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)
  y := Sum.elim (fun l => t.d l + !₂[0, s]) u.d
  wt := Sum.rec t.wt u.wt
  wei_121 := t.wei_121 + u.wei_121

open Classical in
def exi_114 {A : Type} [Fintype A] (s : ℝ) (t u : Moc_101 A) : FiniteVariableFamily :=
  (matrix_relation_of_modular_compatibility s t u fun β α => if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A)))

open Classical in
def homogeneous_zero_of_linear_tests {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) (b : κ → Moc_101 A)
    (a : ι → Moc_101 A) (m : Matrix κ ι ℚ) : FiniteVariableFamily :=
  (matrix_relation_of_modular_compatibility s (Moc_101.eval_sum_elim_eq_algebra_map_mul b) (Moc_101.eval_sum_elim_eq_algebra_map_mul a) fun β α => if β.2 = α.2 then m β.1 α.1 else 0).up
    (-(s * Real.log (Fintype.card A)))

def Moc_101.local_exponent_sum_sub_correction (F : Flat) {A : Type} [Fintype A] (τ : Moc_101 A) : ℝ := (exi_114 0 τ (Moc_101.finite_family_of_curried_bounds A)).is_analytic_over_of_involution_preserving F

def flat_valuation_transfer (F : Flat) {S C R : Type} (𝒰 : Filter S) {A : S → Type} [∀ σ, Fintype (A σ)] (s : ℝ)
    (u : C → ∀ σ, Moc_101 (A σ)) (t : R → ∀ σ, Moc_101 (A σ)) (r : FinitelyGeneratedRelAlgClosedBase C R) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    Tendsto (fun σ => (homogeneous_zero_of_linear_tests s (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m).ex F s) 𝒰 (𝓝 (r.N b a m))

def binary_lattice_criterion {S C : Type} (𝒰 : Filter S) {A : S → Type} (u : C → ∀ σ, Moc_101 (A σ)) : Prop :=
  ∀ c, Tendsto (fun σ => (u c σ).inv_product_pos_and_le_inv_mul_pow) 𝒰 (𝓝 0)

end Ari_102.FiniteConfigurations

module

public import P.VariableConditionExtend_M12880
import P.ExistsAdditiveLpIsometry_M03889

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixIntegration
variable {A B : Type}

structure WeightlessPointMass (e : Moc_101 A) (φ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (φ ω) = 1
  zero : ∀ ω z, z ≠ φ ω → e.T ω z = 0
  wt : ∀ l x, e.wt l x = 0

namespace WeightlessPointMass
variable {e e' : Moc_101 A} {f : Moc_101 B} {φ : A → ∀ l, e.X l} {φ' : A → ∀ l, e'.X l}
  {ψ : B → ∀ l, f.X l}

private theorem scaled_matrix_product_expansion (h : WeightlessPointMass e φ) : PeriodMatrix.WeightlessPointMass e φ := ⟨h.one, h.zero, h.wt⟩

theorem eq_of_point_mass_ne_zero (h : WeightlessPointMass e φ) {ω x} (hx : e.T ω x ≠ 0) : x = φ ω :=
  by_contra fun H => hx (h.zero ω x H)

theorem prime_degree_bounds_map_cast_int_matrix (h : WeightlessPointMass e φ) (h' : WeightlessPointMass e' φ') (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (hw : e.wei_121 ≤ e'.wei_121)
    (hφ : ∀ l ω ω', (∀ l', e'.d l' = e.d l → φ' ω l' = φ' ω' l') → φ ω l = φ ω' l) :
    e.labelled_configuration_relation e' :=
  PeriodMatrix.weight_condition_of_fiber_comparison h.scaled_matrix_product_expansion h'.scaled_matrix_product_expansion hd hφ hw

theorem exi_108 (h : WeightlessPointMass e φ) (g : B → A) : WeightlessPointMass (e.exi_108 g) fun b => φ (g b) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩

theorem mul (h : WeightlessPointMass e φ) (h' : WeightlessPointMass f ψ) :
    WeightlessPointMass (e.mul f) fun ω => Sum.rec (φ ω.1) (ψ ω.2) :=
  let H := h.scaled_matrix_product_expansion.mul h'.scaled_matrix_product_expansion
  ⟨H.one, H.zero, H.wt⟩

theorem weightless_point_mass_sum [Fintype A] (h : WeightlessPointMass e φ) {Q : Type} [Fintype Q] (M : Q → Type)
    [∀ p, Fintype (M p)] (scaled_pair_sum : ∀ p, A → M p) (q : Q → double_block_equiv) :
    WeightlessPointMass (e.weightless_point_mass_sum M scaled_pair_sum q) fun ω => Sum.rec (φ ω) fun p => scaled_pair_sum p ω where
  one ω := (ite_eq_left fun _ => rfl).trans (h.one ω)
  zero ω z hz := by
    by_cases hp : ∀ p, z (.inr p) = scaled_pair_sum p ω
    · exact (ite_eq_left hp).trans <| h.zero ω _ fun H =>
        hz <| funext fun | .inl l => congrFun H l | .inr p => hp p
    · exact ite_eq_right hp
  wt | .inl l, x => h.wt l x | .inr _, _ => rfl

end WeightlessPointMass

theorem configuration_weightless_point_mass (I : Finset indexed_three_by_three_matrix) (j : ℕ) (x : configuration_space indexed_three_by_three_matrix) (E : Finset ℝ) :
    WeightlessPointMass (configuration_transfer I j x E) fun ω => Option.rec ω fun e => ω.scaled_pair_sum (x e) :=
  let H := PeriodMatrix.configuration_weightless_point_mass I j x E
  ⟨H.one, H.zero, H.wt⟩

theorem weightless_product_index {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) :
    WeightlessPointMass (product_index_transfer n j ξ) fun ω => Option.rec ω ω where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero _ _ hz := by
    classical exact ite_eq_right fun H => hz <| funext fun | none => H.1 | some i => H.2 i
  wt _ _ := rfl

def SamePowerClasses [Fintype A] (e e' : Moc_101 A) : Prop := e.valuation_transfer_compatible e' ∧ e'.valuation_transfer_compatible e

theorem SamePowerClasses.up [Fintype A] {e e' : Moc_101 A} (h : SamePowerClasses e e') (c : ℝ) :
    SamePowerClasses (e.up c) (e'.up c) :=
  ⟨h.1.up c, h.2.up c⟩

theorem SamePowerClasses.mul [Fintype A] [Fintype B] {e e' : Moc_101 A} {f f' : Moc_101 B} (h : SamePowerClasses e e')
    (h' : SamePowerClasses f f') : SamePowerClasses (e.mul f) (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem matrix_comparison_of_same_power_classes [Fintype A] {ι κ : Type} [Fintype ι] [Fintype κ] (F : Flat) {s G : ℝ}
    (hG : 0 < G) {b b' : κ → Moc_101 A} {a a' : ι → Moc_101 A} (hb : ∀ k, SamePowerClasses (b k) (b' k))
    (ha : ∀ i, SamePowerClasses (a i) (a' i)) (m : Matrix κ ι ℚ) :
    (homogeneous_zero_of_linear_tests s b a m).ex F G = (homogeneous_zero_of_linear_tests s b' a' m).ex F G :=
  le_antisymm (exponent_le_of_linear_tests F hG (fun k => (hb k).1) (fun i => (ha i).1) m)
    (exponent_le_of_linear_tests F hG (fun k => (hb k).2) (fun i => (ha i).2) m)

end Ari_102.FiniteConfigurations.MatrixIntegration

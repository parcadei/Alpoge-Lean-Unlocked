module

public import P.HalfSupportIntegralEqRange_M85615
public import P.ExistsUniformValuationBoundOfIsAlgebra_M84116
import P.SiegelValueLeOfPolynomialMap_M08878
import P.SiegelPowNeZero_M59913

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

namespace Inv_100

theorem exists_binary_weight_reduction [Fintype B] [DecidableEq B] [Fintype Z] (T : Inv_100 B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.exists_uniform_valuation_bound_of_is_algebraic (m * ν)).differential_family_estimate u' θ' x =
        ∏ s, (T.exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) :=
  FiniteEnumeration_16.exists_binary_weight_reduction T m ν u θ hθ

end Inv_100

def recursive_specialization (node : A → B) (pos : A → double_block_equiv) (b : B) : Set double_block_equiv := pos '' {a | node a = b}

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace LabelledConfigurationFunctional
variable (ψ : LabelledConfigurationFunctional P B G)

theorem nonneg_of_invariant_approximation (T : Inv_100 B Z W V X) (y : V → P) : 0 ≤ ψ.val T y :=
  FiniteEnumeration_16.nonneg_of_invariant_approximation ψ T y
theorem pow (T : Inv_100 B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.exists_uniform_valuation_bound_of_is_algebraic n) y = n * ψ.val T y :=
  FiniteEnumeration_16.pow ψ T y n
theorem arithmetic_parameter_estimate (T : Inv_100 B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (Inv_100.siegel_family_of_rat_function B (T.differential_family_estimate u θ)) y ≤ ψ.val T y :=
  FiniteEnumeration_16.arithmetic_parameter_estimate ψ T y u θ
theorem exists_log_value_representation (hG : 0 < G) : ∃ F : MonotoneTensorFunctional P, ψ.edge_embedding_compatible F id id :=
  FiniteEnumeration_16.exists_log_value_representation ψ hG
set_option linter.unusedVariables false in
theorem eval_extended_family_eq_sum (hG : 0 < G) {T : Inv_100 B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (analytic_polynomial_bound_3 : B → Finset M) (hM : ∀ b, (analytic_polynomial_bound_3 b).Nonempty) :
    ψ.val (T.extend_siegel_family node analytic_polynomial_bound_3) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (analytic_polynomial_bound_3 b).card :=
  FiniteEnumeration_16.eval_extended_family_eq_sum ψ h0 y node pos analytic_polynomial_bound_3 hM
theorem functional_comp_le {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos :=
  FiniteEnumeration_16.functional_comp_le ψ b pos f
theorem functional_le_labelled_value {F : MonotoneTensorFunctional P} (hF : ψ.edge_embedding_compatible F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos :=
  FiniteEnumeration_16.functional_le_labelled_value ψ hF b pos
theorem labelled_value_option_le (hG : 0 < G) {F : MonotoneTensorFunctional P} (hF : ψ.edge_embedding_compatible F id id) [Nonempty A] (b : B)
    (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) :=
  FiniteEnumeration_16.labelled_value_option_le ψ hG hF b pos q
set_option linter.unusedVariables false in
theorem functional_le_add_sum_dist (hG : 0 < G) {F : MonotoneTensorFunctional P} (hF : ψ.edge_embedding_compatible F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) :=
  FiniteEnumeration_16.functional_le_add_sum_dist ψ hF b pos pos'

theorem exists_ultralimit_functional {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → LabelledConfigurationFunctional P B G) :
    ∃ ψ : LabelledConfigurationFunctional P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : Inv_100 B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) :=
  FiniteEnumeration_16.exists_ultralimit_functional hG 𝒰 Ψ
end LabelledConfigurationFunctional

section ext
variable {Q P₀ : Type} (F : MonotoneTensorFunctional Q) (ι : P₀ → Q) (hne_106 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g (ι ∘ y) ≤ G)
include hne_106 hG

theorem exists_compatible_labelled_functional [Nonempty V] {T : Inv_100 B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B)
    (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, tensor_family_condition F (T.exists_uniform_valuation_bound_of_is_algebraic n) (ι ∘ y) node (ι ∘ pos) (n * s) r) :
    ∃ ψ : LabelledConfigurationFunctional P₀ B G, ψ.edge_embedding_compatible F ι id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  FiniteEnumeration_16.exists_compatible_labelled_functional hne_106 (F := F.exi_108 ι) hG h0 y node pos s r fun n M _ analytic_polynomial_bound_3 u θ eva_108 => by
    rw [MonotoneTensorFunctional.pullback_val_eval, Sum.comp_elim]; exact h n M analytic_polynomial_bound_3 u θ eva_108

theorem weighted_configuration_estimate {J : Type} [Fintype J] (p₀ : P₀) {T : Inv_100 B Z W V X} (h0 : T ≠ 0)
    (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → rational_label_condition y φ → weighted_configuration_value y φ ((T.exists_uniform_valuation_bound_of_is_algebraic n).differential_family_estimate u θ) ≠ 0 →
      F.val (is_term_eval_section (weighted_configuration_value y φ ((T.exists_uniform_valuation_bound_of_is_algebraic n).differential_family_estimate u θ)) fun v => ι ((y v).elim id fun _ => p₀)) ≤
        n * s) :
    ∃ ψ : LabelledConfigurationFunctional (P₀ ⊕ J) B G, ψ.edge_embedding_compatible F ι Sum.inl ∧ ψ.val T y ≤ s :=
  FiniteEnumeration_16.weighted_configuration_estimate hne_106 (F := F.exi_108 ι) hG p₀ h0 y s h
end ext

end Ari_102.FiniteConfigurations

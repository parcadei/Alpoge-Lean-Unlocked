import P.ValuationEqExpNegOrder_M32220
import P.ExistsIntegralCommutatorExpansion_M79455

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

section Linear
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

def box (U : Submodule k V) (U' : Submodule k V') : Submodule k (V ⊗[k] V') :=
  Submodule.map₂ (TensorProduct.mk k V V') U U'

variable (k) in
def sums_1 (A : Set V) (A' : Set V') : AddSubgroup (V ⊗[k] V') :=
  .closure (Set.image2 (fun v v' => v ⊗ₜ[k] v') A A')

def exists_ball_differentiable_scaled_chart (ν : V → ℝ≥0) (W : Submodule k V) : Set V := {v | v ∈ W ∧ ν v ≤ 1}

def tensor_subspace_seminorm (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0) (W : Submodule k V) (W' : Submodule k V') :
    V ⊗[k] V' → ℝ≥0 := affine_relation_bifiltration_transfer b (Set.image2 (fun v v' => v ⊗ₜ[k] v') (exists_ball_differentiable_scaled_chart ν W) (exists_ball_differentiable_scaled_chart ν' W'))

end Linear

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def exists_congruent_lift_of_small_coordinates (D : Derivation k F F) (i : ℕ) : F ⊗[k] F →ₗ[k] F :=
  LinearMap.mul' k F ∘ₗ LinearMap.lTensor F ((D : F →ₗ[k] F) ^ i)

def exists_computable_phase_bound (D : Derivation k F F) (i : ℕ) : Submodule k (F ⊗[k] F) := ⨅ j < i, LinearMap.ker (exists_congruent_lift_of_small_coordinates D j)

def rel_101 (X : Frame k F) (a b : ℤ) (i : ℕ) : Submodule k (F ⊗[k] F) := box (X.R a 0) (X.R b 0) ⊓ exists_computable_phase_bound X.D i

def exists_column_choice_for_det_product (P : Place_1 k F) (n : ℤ) : Submodule k F := .span k {f | P.finrank_le_sum_local_contributions n f}

def frame_index_condition (X : Frame k F) (a b : ℤ) (i : ℕ) : Prop :=
  ∀ e ∈ box ⊤ (X.R b 0) ⊓ exists_computable_phase_bound X.D i, e ∈ Submodule.span F (rel_101 X a b i : Set (F ⊗[k] F))

def Full_1 (X : Frame k F) (a b : ℤ) (i : ℕ) : Prop := (rel_101 X a b i).map (exists_congruent_lift_of_small_coordinates X.D i) = X.R (a + b + i) 0

def place_derivation_compatibility (y : Place_1 k F) (d : Derivation ℤ k k) (a : Derivation ℤ F F) : Prop :=
  CompatibleReductionLift d a ∧ y.valuation_pow_degree_le_of_total_degree_le (a y.exists_bounded_homogeneous_reduction) = -1 ∧ ∀ P : Place_1 k F, P ≠ y → P.finrank_le_sum_local_contributions 0 (a P.exists_bounded_homogeneous_reduction)

def SquareCornerBounds (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0) (ξ : F) (ρ : ℝ≥0) (n : ℕ) : Set F :=
  {a | ∃ α : ℤ →₀ k, (∀ j, b (α j) ≤ ρ ^ j.natAbs) ∧ m (a - α.sum fun j e => e • ξ ^ j) ≤ ρ ^ n}

def tensor_valuation_set (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) : Set (F ⊗[k] F) :=
  {s | s ∈ sums_1 k (exists_ball_differentiable_scaled_chart (frame_valuation X a b) (X.R a 0)) (exists_ball_differentiable_scaled_chart (frame_valuation X a' b) (X.R a' 0)) ∧ s ∈ exists_computable_phase_bound X.D i}

def local_log_height (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) : ℝ := drop (frame_valuation X (a + a' + i) b)
  (exists_factor_cyclic_quotient (tensor_subspace_seminorm b (frame_valuation X a b) (frame_valuation X a' b) (X.R a 0) (X.R a' 0)) (exists_congruent_lift_of_small_coordinates X.D i) (rel_101 X a a' i)) (X.R (a + a' + i) 0)

structure ValuedSpanningFamily (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) {r : ℕ} (e : Fin r → F)
    (c : Fin r → k) : Prop where
  span : Submodule.span k (Set.range e) = X.R (a + a' + i) 0
  on : valued_family_condition b (frame_valuation X (a + a' + i) b) e
  size : ∀ l, c l ≠ 0 ∧ b (c l) ≤ 1
  lead : ∀ l, ∃ s ∈ tensor_valuation_set X b a a' i, exists_congruent_lift_of_small_coordinates X.D i s = c l • e l

structure FrameFields (X : Frame k F) where
  Φ : Type
  G : Type
  [h_arg_11026 : Field Φ]
  [h_arg_6007 : Field G]
  [h_arg_14353 : Algebra k Φ]
  [matrix_entry_relation_on_ball : Algebra k G]
  [alg : Algebra Φ G]
  [tower_1 : IsScalarTower k Φ G]
  [has_100 : IsCurveFunctionField Φ G]
  i : F →ₐ[k] Φ
  j : F →ₐ[k] G
  Y : Frame Φ G
  is_algebraic_of_is_integral_adjoin : ∀ c : Φ, ∃ p : Polynomial F, p ≠ 0 ∧ p.eval₂ i.toRingHom c = 0
  integral_basis_comparison : prime_matrix_condition_of_siegel_geometry Φ G = prime_matrix_condition_of_siegel_geometry k F
  inj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Φ G) j)
  frame : Y.x = j X.x ∧ ∀ f, Y.D (j f) = j (X.D f)
  exists_finsupp_finite_place_exponents : ∀ P' : Place_1 Φ G, (∃ P : Place_1 k F, ∀ f, P'.valuation_pow_degree_le_of_total_degree_le (j f) = P.valuation_pow_degree_le_of_total_degree_le f) ∨ ∀ f, P'.finrank_le_sum_local_contributions 0 (j f)
  above : ∀ P : Place_1 k F, ∃! P' : Place_1 Φ G, ∀ f, P'.valuation_pow_degree_le_of_total_degree_le (j f) = P.valuation_pow_degree_le_of_total_degree_le f
  aev_100 : ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F), CompatibleReductionLift d a →
    ∃ (a' : Derivation ℤ Φ Φ) (A : Derivation ℤ G G), CompatibleReductionLift a' A ∧ (∀ f, a' (i f) = i (a f)) ∧ ∀ f, A (j f) = j (a f)

attribute [instance] FrameFields.h_arg_11026 FrameFields.h_arg_6007 FrameFields.h_arg_14353 FrameFields.matrix_entry_relation_on_ball FrameFields.alg FrameFields.tower_1 FrameFields.has_100

namespace FrameFields
variable {X : Frame k F} (Q : FrameFields X)

def ι : F ⊗[k] F →ₐ[k] Q.G := Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom k Q.Φ Q.G).comp Q.i) Q.j

def UniformSectionFrameBounds (P' : Place_1 Q.Φ Q.G) (P : Place_1 k F) : Prop := ∀ f, P'.valuation_pow_degree_le_of_total_degree_le (Q.j f) = P.valuation_pow_degree_le_of_total_degree_le f

def four_term_relation (P' : Place_1 Q.Φ Q.G) : Prop := ∀ f, P'.finrank_le_sum_local_contributions 0 (Q.j f)

def residue_action_compatible (Δ : Place_1 Q.Φ Q.G) : Prop := Q.four_term_relation Δ ∧ ∀ f, Δ.val (Q.j f) = Q.i f

def FiniteScaleHypotheses (a : Derivation ℤ F F) (a' : Derivation ℤ Q.Φ Q.Φ) (A : Derivation ℤ Q.G Q.G) : Prop :=
  CompatibleReductionLift a' A ∧ (∀ f, a' (Q.i f) = Q.i (a f)) ∧ ∀ f, A (Q.j f) = Q.j (a f)

def IndependentTriple (Δ : Place_1 Q.Φ Q.G) (a b : ℤ) (i : ℕ) : Prop := ∀ P' : Place_1 Q.Φ Q.G, ∃ s ∈ rel_101 X a b i, s ≠ 0 ∧
  P'.valuation_pow_degree_le_of_total_degree_le (Q.ι s) + (b • Q.Y.K + -Finsupp.single Δ (i : ℤ) : CartierDivisor Q.Φ Q.G) P' = 0

end FrameFields

def tensor_estimate_principle (p : ∀ (k V V' : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'], Prop) :
    Prop := ∀ (k V V' : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'], p k V V'

def tower_pairing_criterion (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F], Frame k F → Prop) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F), p k F X

def frame_fields_principle (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F), FrameFields X → Prop) :
    Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F), 2 ≤ prime_matrix_condition_of_siegel_geometry k F →
  ∀ Q : FrameFields X, p k F X Q

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

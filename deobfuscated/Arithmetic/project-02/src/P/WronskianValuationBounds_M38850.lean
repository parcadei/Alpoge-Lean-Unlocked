import P.ExistsUniformTraceBound_M66492

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open Module IntermediateFieldIndependence_2
open scoped NNReal Classical

section

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

def local_section_fibre {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (P : Finset S.monodromy_comparison_condition) (w : Ω) : Set F :=
  {η | η ∈ X.R 2 0 ∧ frame_valuation X 2 b η ≤ 1 ∧ ∀ β ∈ P, ∃ e, b e ≤ b w ∧ ∃ a ∈ M.Pol_101 β, ∃ a' ∈ M.Pol_101 β,
    η * M.gen X β ^ 2 - algebraMap Ω F e = M.par β * a + M.par (S.adj_100 β) * a'}

variable (L) in
def linear_form_bound {r : ℕ} (ξ : Fin r → F →ₗ[Ω] Ω) (y : ℝ) : Prop := ∀ ε > 0, ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S)
  (P : Finset S.monodromy_comparison_condition) (w : Ω), IntegralModelGeneration X b M P ∧ (∀ β ∈ P, M.AdjointInvariantProjector b β w) ∧
    (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) * drop (affine_relation_bifiltration_transfer b (local_section_fibre X b M P w))
      (affine_relation_bifiltration_transfer b (local_section_fibre X b M P w) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) +
        3 * ∑ β ∈ P, eta_100 (b w) ^ 2 / M.sum_nat_abs_coeff_le β ≤ y + ε

end

def lower_bound_of_linear_form_bounds : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω)
  (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → CompatibleReductionLift d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → translated_coordinate_estimate C.X a η = 0) →
    ∀ φ : AbsoluteValueExtensionPoint L t → ℝ, Isn_100 φ → (∀ b, linear_form_bound L C.X b.1 ξ (φ b)) → C.mem_level_three_of_related ≤ mul_volume_ball_le_lintegral_of_circle_average φ

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K)

def uniform_derivation_property {n : ℕ} (e : Fin n → K) (ν : ℕ) (t : ℕ → ℝ) (φ : K) : Prop :=
  ∃ c : Fin n → k, φ = ∑ j, c j • e j ∧ ∀ j : Fin n, j < ν → v (c j) ≤ t j

structure WronskianValuationBounds {g : ℕ} (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k) (ν : ℕ) (m : ℕ → ℕ) (δ : ℝ) : Prop where
  wr : ∀ i i' l, uniform_derivation_property v (G (2 * n₀ + n₁ + 1)) ν (fun j => Real.exp δ * v q ^ m j)
    ((G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l)
  sq : ∀ (i : Fin (dim g 2)) l, ν ≤ i → uniform_derivation_property v (G (2 * n₀ + n₁ + 1)) ν (fun _ => Real.exp δ * v q)
    (G 2 i * G (2 * n₀ + n₁ - 1) l)

end

def trace_linear_form_bound : Prop := valued_frame_principle fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω), (∀ a, ∀ η ∈ X.R 2 0, ξ a η = exi_114 X b (u a) η) →
    linear_form_bound L X β ξ ((2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) * coordinate_pow_mem_of_homogeneous_system (fun a => β a) b u r)

def finite_valuation_condition_26 : Prop := ∀ g : ℕ, ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℝ,
  valued_frame_principle fun L Ω F _ _ _ _ _ X β s b => prime_matrix_condition_of_siegel_geometry Ω F = g → ∀ (r ν : ℕ) (m : ℕ → ℕ) (u : Fin r → Fin s → Ω)
    (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (α δ θ : ℝ), ν ≤ dim g 2 → (∀ i, 0 < m i) →
    0 ≤ α → α ≤ 1 → 0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = exi_114 X b (u a) η) →
    ValuationOperatorBounds (fun a => β a) X b n₀ n₁ G q ν u δ θ → WronskianValuationBounds (fun a => β a) X n₀ n₁ G q ν m δ →
      linear_form_bound L X β ξ ((2 * g - 2) * (max θ (coordinate_pow_mem_of_homogeneous_system (fun a => β a) b u 1 - α * local_component_lifting (fun a => β a) q) +
        coordinate_pow_mem_of_homogeneous_system (fun a => β a) b u r - coordinate_pow_mem_of_homogeneous_system (fun a => β a) b u 1) +
          3 * (α ^ 2 * ∑ i ∈ Finset.range ν, (1 / m i : ℝ)) * local_component_lifting (fun a => β a) q + A * δ)

def valuation_and_linear_form_conditions : Prop := translated_coordinate_eq_neg_trace_term ∧ trace_bound_valuation_extension_condition ∧ trace_linear_form_bound ∧ finite_valuation_condition_26

end w_arith.ValuedFieldExtensions_5

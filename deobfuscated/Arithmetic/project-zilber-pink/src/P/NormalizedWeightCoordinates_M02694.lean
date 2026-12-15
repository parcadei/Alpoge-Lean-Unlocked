import P.SubmoduleLimitModel_M85544

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicIntertwinerCompatibility
open Matrix
variable (p : ℕ) [Fact p.Prime]
structure LocalMatrixApproximation where
  Λ : Type
  [r : NormedCommRing Λ]
  [al : NormedAlgebra ℚ_[p] Λ]
  [lattice_span_locus_mono : IsUltrametricDist Λ]
  [on : NormOneClass Λ]
  G : Type
  [transfer_invariant_valuation_predicate : Group G]
  a : G →* Λ ≃ₐ[ℚ_[p]] Λ
  χ : G →* ℤ_[p]ˣ
  𝒪 : Set (Subgroup G)
attribute [instance] LocalMatrixApproximation.r LocalMatrixApproximation.al LocalMatrixApproximation.lattice_span_locus_mono LocalMatrixApproximation.on LocalMatrixApproximation.transfer_invariant_valuation_predicate
variable {p} (S : LocalMatrixApproximation p) {κ κ' : Type} [Fintype κ] [DecidableEq κ]
def NormalizedWeightCoordinates {R : Type} [Norm R] (r : ℝ) (A : Matrix κ' κ R) : Prop := ∀ i j, ‖A i j‖ ≤ r
namespace LocalMatrixApproximation
def up (A : Matrix κ' κ ℚ_[p]) : Matrix κ' κ S.Λ := A.map (algebraMap ℚ_[p] S.Λ)
def z (g : S.G) : ℚ_[p] := ((S.χ g : ℤ_[p]) : ℚ_[p]) - 1
def ThetaLevelHypotheses (N : Subgroup S.G) (x : S.Λ) : Prop := ∀ g ∈ N, S.a g x = x
def OrthogonalParitySystem (ρ : S.G → Matrix κ κ ℚ_[p]) : Prop := ∀ ε : ℝ, 0 < ε → ∃ N ∈ S.𝒪, ∀ g ∈ N, NormalizedWeightCoordinates ε (ρ g - 1)
def filtered_power_submodule (N : Subgroup S.G) (ρ : S.G → Matrix κ κ ℚ_[p]) : Prop := ρ 1 = 1 ∧ ∀ g ∈ N, ∀ h ∈ N, ρ (g * h) = ρ g * ρ h
def PadicIntertwinerCompatibility (ρ : S.G → Matrix κ κ ℚ_[p]) (Θ : Matrix κ κ S.Λ) : Prop := ∃ (B B' : Matrix κ κ S.Λ) (C : ℝ), ∃ N ∈ S.𝒪, B * B' = 1 ∧
  ∀ g ∈ N, (∀ i j, S.ThetaLevelHypotheses N ((B' * S.up (ρ g) * B.map (S.a g)) i j)) ∧
    NormalizedWeightCoordinates (C * ‖S.z g‖ ^ 2) (S.up (ρ g) * B.map (S.a g) * B' - 1 - S.z g • Θ)
open Classical in
structure PadicIsometricAction (ζ : ℕ → S.Λ) (A : Subalgebra ℚ_[p] S.Λ) : Prop where
  odd : 2 < p
  iso : ∀ g x, ‖S.a g x‖ = ‖x‖
  exists_spanning_field_generators : ∀ N ∈ S.𝒪, N.Normal ∧ N.FiniteIndex ∧ (∀ N' ∈ S.𝒪, ∃ N'' ∈ S.𝒪, N'' ≤ N ⊓ N') ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℤ_[p]ˣ, ‖u.1 - 1‖ ≤ ε → ∃ g ∈ N, S.χ g = u
  exists_bounded_eliminant_of_invariant_family : ∀ ε : ℝ, 0 < ε → ∃ N ∈ S.𝒪, ∀ g ∈ N, ‖S.z g‖ ≤ ε
  cont_diff_at_smul_fderiv_apply : Dense (A : Set S.Λ) ∧ ∀ y ∈ A, (∀ g, S.a g y ∈ A) ∧ ∃ N ∈ S.𝒪, S.ThetaLevelHypotheses N y
  bas : ∀ N ∈ S.𝒪, ∃ (n : ℕ) (x y : Fin n → S.Λ) (α : S.Λ),
    (∀ w, w = α ∨ (∃ i, w = x i ∨ w = y i) → w ∈ A ∧ S.ThetaLevelHypotheses (N ⊓ S.χ.ker) w ∧ ‖w‖ ≤ p) ∧
    (∀ h ∈ S.χ.ker, ∑ i, x i * S.a h (y i) = if h ∈ N then 1 else 0) ∧
    ∑ᶠ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, S.a c.out.1 α = 1
  definable_coordinate_bounds : ζ 0 = 1 ∧ ∑ i ∈ Finset.range p, ζ 1 ^ i = 0 ∧ ∀ j, ζ (j + 1) ^ p = ζ j ∧ ‖ζ j‖ ≤ 1 ∧
    ∀ g, S.a g (ζ j) = ζ j ^ (S.χ g).1.appr j
  cyc : ∀ x ∈ A, S.ThetaLevelHypotheses S.χ.ker x → ‖x‖ ≤ 1 →
    x ∈ AddSubgroup.closure {w | ∃ c ∈ A, ∃ j i, S.ThetaLevelHypotheses ⊤ c ∧ ‖c‖ ≤ p ∧ w = c * ζ j ^ i}
end LocalMatrixApproximation
def universal_directional_condition (Q : ∀ {p : ℕ} [Fact p.Prime], LocalMatrixApproximation p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : LocalMatrixApproximation p) ζ A,
  CompleteSpace S.Λ → S.PadicIsometricAction ζ A → Q S
def padic_representation_condition (Q : ∀ {p : ℕ} [Fact p.Prime] (S : LocalMatrixApproximation p) {κ : Type} [Fintype κ] [DecidableEq κ], (S.G → Matrix κ κ ℚ_[p]) → Prop) :
    Prop := universal_directional_condition fun S => ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ρ : S.G → Matrix κ κ _), Q S ρ

def absolute_value_domination : Prop := universal_directional_condition fun {p _} S => ∀ N ∈ S.𝒪, ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ γ ∈ N', S.χ γ ≠ 1 → ∀ x, S.ThetaLevelHypotheses (N ⊓ S.χ.ker) x →
  (∃ x₀ y, S.ThetaLevelHypotheses (N ⊓ S.χ.ker) y ∧ S.a γ x₀ = x₀ ∧ x = x₀ + (S.a γ y - y) ∧ ‖x₀‖ ≤ p ^ 5 * ‖x‖ ∧ ‖y‖ ≤ p ^ 5 * ‖x‖) ∧
  (S.a γ (S.a γ x - x) = S.a γ x - x → S.a γ x = x) ∧
  (S.a γ x = x → ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → S.a g x = x)
def successor_growth_step : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : LocalMatrixApproximation p) ζ A, S.PadicIsometricAction ζ A → ∀ x, S.ThetaLevelHypotheses ⊤ x → x ∈ closure {y | y ∈ A ∧ S.ThetaLevelHypotheses ⊤ y}
def intermediate_field_relation_hypothesis : Prop := padic_representation_condition fun {p _} S κ _ _ ρ => S.OrthogonalParitySystem ρ → ∀ N ∈ S.𝒪, ∀ r : ℝ, S.filtered_power_submodule N ρ → 0 ≤ r → r * p < 1 → (∀ g ∈ N, NormalizedWeightCoordinates r (ρ g - 1)) →
  ∃ B : Matrix κ κ S.Λ, NormalizedWeightCoordinates (r * p) (B - 1) ∧ ∀ h ∈ N ⊓ S.χ.ker, S.up (ρ h) * B.map (S.a h) = B
def polynomial_method_hypothesis : Prop := ∀ (A : Type) [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [NormOneClass A] (γ : A →+* A) (c r : ℝ),
  1 ≤ c → 0 ≤ r → r * c ^ 3 < 1 → (∀ x, ‖γ x‖ = ‖x‖) →
  (∀ x, ∃ x₀ y, γ x₀ = x₀ ∧ x = x₀ + (γ y - y) ∧ ‖x₀‖ ≤ c * ‖x‖ ∧ ‖y‖ ≤ c * ‖x‖) → ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (U : Matrix κ κ A), NormalizedWeightCoordinates r (U - 1) → ∃ B U' : Matrix κ κ A, NormalizedWeightCoordinates (r * c) (B - 1) ∧ NormalizedWeightCoordinates (r * c) (U' - 1) ∧ U'.map γ = U' ∧ U * B.map γ = B * U'
def padic_matrix_power_linearization_and_density : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : LocalMatrixApproximation p) (κ : Type) [Fintype κ] [DecidableEq κ] (U : Matrix κ κ S.Λ) (z : ℚ_[p]),
  CompleteSpace S.Λ → 2 < p → NormalizedWeightCoordinates (p : ℝ)⁻¹ (U - 1) → ‖z - 1‖ < 1 → z ≠ 1 → (∃ Θ, NormalizedWeightCoordinates ‖z - 1‖⁻¹ Θ ∧ ∀ k : ℕ,
    NormalizedWeightCoordinates (‖z ^ k - 1‖ ^ 2 / ‖z - 1‖ ^ 2) (U ^ k - 1 - (z ^ k - 1) • Θ)) ∧
  ∀ (w : ℚ_[p]) (ε : ℝ), ‖w - 1‖ ≤ ‖z - 1‖ → 0 < ε → ∃ k : ℕ, ‖z ^ k - w‖ ≤ ε
def exists_normalized_padic_intertwiner : Prop := universal_directional_condition fun {p _} S => ∀ N ∈ S.𝒪, ∃ C : ℝ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ρ : S.G → Matrix κ κ ℚ_[p]),
  S.OrthogonalParitySystem ρ → S.filtered_power_submodule N ρ → (∀ g ∈ N, NormalizedWeightCoordinates ((p : ℝ)⁻¹ ^ 20) (ρ g - 1)) → ∃ Θ, S.PadicIntertwinerCompatibility ρ Θ ∧ NormalizedWeightCoordinates C Θ
def padic_intertwiner_criterion : Prop := padic_representation_condition fun {p _} S κ _ _ ρ => ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (ρ' : S.G → Matrix κ' κ' ℚ_[p])
  (T : Matrix κ' κ ℚ_[p]) Θ scale_eq_1,
  S.PadicIntertwinerCompatibility ρ Θ → S.PadicIntertwinerCompatibility ρ' scale_eq_1 → (∃ N ∈ S.𝒪, ∀ g ∈ N, T * ρ g = ρ' g * T) → S.up T * Θ = scale_eq_1 * S.up T
def absolute_value_bound_46 : Prop := padic_representation_condition fun S _ _ _ ρ => ∀ Θ g, S.filtered_power_submodule ⊤ ρ → S.PadicIntertwinerCompatibility ρ Θ → S.up (ρ g) * Θ.map (S.a g) = Θ * S.up (ρ g)
def period_tuple_condition : Prop := padic_representation_condition fun S _ _ _ ρ => ∀ N ∈ S.𝒪, ∀ Θ (ε : ℝ), S.OrthogonalParitySystem ρ → S.filtered_power_submodule N ρ → S.PadicIntertwinerCompatibility ρ Θ → 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ ρ' scale_eq_1, S.OrthogonalParitySystem ρ' → S.filtered_power_submodule N ρ' → S.PadicIntertwinerCompatibility ρ' scale_eq_1 → (∀ g ∈ N, NormalizedWeightCoordinates δ (ρ' g - ρ g)) → NormalizedWeightCoordinates ε (scale_eq_1 - Θ)
def bounded_presentation_embedding : Prop := ∀ (p : ℕ) [Fact p.Prime] (S S' : LocalMatrixApproximation p) (f : S.Λ →ₐ[ℚ_[p]] S'.Λ) (κ : Type) [Fintype κ] [DecidableEq κ] ρ ρ'
  (Θ : Matrix κ κ S.Λ), (∀ x, ‖f x‖ ≤ ‖x‖) → (∀ N ∈ S.𝒪, ∃ N' ∈ S'.𝒪, ∀ σ ∈ N', ∃ g ∈ N, ρ' σ = ρ g ∧ S'.χ σ = S.χ g ∧
    ∀ x, f (S.a g x) = S'.a σ (f x)) → S.PadicIntertwinerCompatibility ρ Θ → S'.PadicIntertwinerCompatibility ρ' (Θ.map f)
def absolute_valuation_compatibility : Prop := padic_representation_condition fun S κ _ _ ρ => ∀ w : κ → ℤ, (∃ N ∈ S.𝒪, ∀ g ∈ N, ρ g = diagonal fun i => (S.z g + 1) ^ w i) →
  S.PadicIntertwinerCompatibility ρ (diagonal fun i => (w i : S.Λ))
def signed_level_compact_cover_criterion : Prop := padic_representation_condition fun {p _} S κ _ _ ρ => ∀ N ∈ S.𝒪, ∀ Θ (Q : MvPolynomial (κ × κ) ℚ_[p]), S.OrthogonalParitySystem ρ → S.filtered_power_submodule N ρ → S.PadicIntertwinerCompatibility ρ Θ →
  (∀ g ∈ N, MvPolynomial.eval (fun i => ρ g i.1 i.2) Q = 0) → ∀ M, Polynomial.X ^ M ∣ MvPolynomial.aeval (fun i =>
    (∑ k ∈ Finset.range M, (Polynomial.X : Polynomial S.Λ) ^ k • (((k.factorial : ℚ_[p])⁻¹ • Θ ^ k).map Polynomial.C)) i.1 i.2) Q
def modular_matrix_condition_9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : LocalMatrixApproximation p) ζ, S.PadicIsometricAction ζ ⊤ → ∃ (S' : LocalMatrixApproximation p) (ι : S.Λ →ₐ[ℚ_[p]] S'.Λ) (e : S'.G ≃* S.G),
  CompleteSpace S'.Λ ∧ S'.PadicIsometricAction (ι ∘ ζ) ι.range ∧ (∀ x, ‖ι x‖ = ‖x‖) ∧ (∀ g, S'.χ g = S.χ (e g) ∧ ∀ x, S'.a g (ι x) = ι (S.a (e g) x)) ∧
    (∀ N, N ∈ S'.𝒪 ↔ N.map e.toMonoidHom ∈ S.𝒪) ∧ ∀ (S₀ : LocalMatrixApproximation p) (f : S.Λ →ₐ[ℚ_[p]] S₀.Λ), CompleteSpace S₀.Λ →
      (∀ x, ‖f x‖ ≤ ‖x‖) → ∃ f' : S'.Λ →ₐ[ℚ_[p]] S₀.Λ, f'.comp ι = f ∧ ∀ x, ‖f' x‖ ≤ ‖x‖

open IntegralExtensions (InvariantTensorStabilizer bounded_lattice_pairs_of_mem padic_unit_stabilizer_condition witt_matrix_compatibility weighted_trace_comparison valuation_comparison_at_level LieRepresentationData matrix_condition_quadratic_update)
def valued_field_tower_condition_1 : Prop := ∀ (p : ℕ) (ν : AbsoluteValue ℂ ℝ) (K : Subfield ℂ) (b : Finset ℂ) (r : ℝ), p.Prime → IsNonarchimedean ν →
  ν p < 1 → (∀ a ∈ K, (ν a < 1 → ν a ≤ ν p) ∧ (ν a ≤ 1 → ∃ c ∈ K, ν (a - c ^ p) < 1)) →
  (∀ σ : InvariantTensorStabilizer, (∀ a ∈ K, σ a = a) → ∀ a, IsAlgebraic K a → ν (σ a) = ν a) → (∀ a ∈ b, IsAlgebraic K a) → r < 1 →
  ∃ y ∈ Subfield.closure (K ∪ b ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set ℂ), ν y ≤ 1 ∧ ∀ σ : InvariantTensorStabilizer, (∀ a ∈ K, σ a = a) →
    (∀ ζ j, ζ ^ p ^ j = 1 → σ ζ = ζ) → (∃ a ∈ b, σ a ≠ a) → r < ν (σ y - y)
structure PadicComplexRealization (u : bounded_lattice_pairs_of_mem p) (S : LocalMatrixApproximation p) (ι : ℂ ≃+* S.Λ) (k : S.G →* InvariantTensorStabilizer) : Prop where
  cp : CompleteSpace S.Λ ∧ (∀ x, ‖ι x‖ = u.v.ν x) ∧ ∀ c, algebraMap ℚ_[p] S.Λ c = ι (u.j c)
  exists_independent_descent : Function.Injective k ∧ Set.range k = u.G ∅ ∧ ∀ g, padic_unit_stabilizer_condition (k g) (S.χ g) ∧ ∀ x, S.a g (ι x) = ι (k g x)
  exists_finite_valuation_neighborhood : (∀ N ∈ S.𝒪, ∃ b, u.is_dependent_over_set b ∧ ∀ g, g ∈ N ↔ k g ∈ u.G b) ∧ ∀ b, u.is_dependent_over_set b → ∃ N ∈ S.𝒪, ∀ g ∈ N, k g ∈ u.G b
def number_field_prime_condition_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : bounded_lattice_pairs_of_mem p), (∀ σ : InvariantTensorStabilizer, (∀ a ∈ u.K, σ a = a) → ∃ τ ∈ u.G ∅, ∀ a, IsAlgebraic u.K a → τ a = σ a) ∧
  (∀ z : ℤ_[p]ˣ, ∃ σ ∈ u.G ∅, padic_unit_stabilizer_condition σ z) ∧ ∀ (j : ℕ) (ζ : ℂ), ζ ^ p ^ j = 1 →
    (∀ x ∈ Subfield.closure (insert ζ u.K), u.v.ν x ≤ 1 → x ∈ Subring.closure (insert ζ u.W)) ∧
    IsDiscreteValuationRing (Subring.closure (insert ζ u.W : Set ℂ))
def power_series_valuation_hypothesis : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : bounded_lattice_pairs_of_mem p), 2 < p → ∃ S ι k ζ A, PadicComplexRealization u S ι k ∧ S.PadicIsometricAction ζ A ∧ ∀ x, ι x ∈ A → IsAlgebraic u.K x

def continuous_measure_condition : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (e : PowerSeries O →+* ℂ) (b : Finset ℂ),
  Function.Injective e → (∀ x ∈ b, IsAlgebraic e.range x) → IsIntegrallyClosed (PowerSeries O) ∧
    ∃ (n : ℕ) (x : Fin (n + 1) → ℂ), x 0 = 1 ∧ LinearIndependent e.range x ∧ ∀ y, y ∈ Submodule.span e.range (Set.range x) ↔
      y ∈ Subfield.closure (e.range ∪ b : Set ℂ) ∧ IsIntegral e.range y
variable (u : bounded_lattice_pairs_of_mem p) (e : PowerSeries u.W →+* ℂ) (t : ℕ → ℂ)
def ArithmeticProjectorData : Prop := t 0 = e .X ∧ ∀ j, t (j + 1) ^ p = t j
def extended_automorphy_subgroup : Set InvariantTensorStabilizer := {σ | σ ∈ weighted_trace_comparison e ∧ ∀ j, σ (t j) = t j}
def padic_specialization_property (Q : ∀ {p : ℕ} [Fact p.Prime] (u : bounded_lattice_pairs_of_mem p), (PowerSeries u.W →+* ℂ) → (ℕ → ℂ) → Subring ℂ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (u : bounded_lattice_pairs_of_mem p) e t O, 2 < p → IntegralExtensions.PowerSeriesIntegralModel u e O → ArithmeticProjectorData u e t → Q u e t O
def projective_box_power_comparison : Prop := padic_specialization_property fun u e t _ => ∃ u' s, valuation_comparison_at_level u e u' s ∧ ∀ j, s (t j) ∈ u'.K
def padic_root_of_unity_specialization : Prop := padic_specialization_property fun {p _} u e t _ => ∀ (j : ℕ) (ζ : ℂ), ζ ^ p ^ j = 1 → ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O')
  (_ : IsDiscreteValuationRing O') (e' : PowerSeries O' →+* ℂ), Function.Injective e' ∧
    e'.range = Subring.closure (e.range ∪ {t j, ζ} : Set ℂ)
def matrix_descent_1 : Prop := padic_specialization_property fun {p _} u e t O => ∀ u' s x (m : ℕ), valuation_comparison_at_level u e u' s → (∀ j, s (t j) ∈ u'.K) → (p : ℂ) ^ m * x ∈ O →
  (∀ σ ∈ extended_automorphy_subgroup u e t, u'.v.ν (s (σ x)) ≤ 1) → x ∈ O
def algebraic_dependence_condition_2 : Prop := padic_specialization_property fun u e t O => ∀ s s' : O →+* ℂ, (∀ a : O, (∀ σ ∈ extended_automorphy_subgroup u e t, σ a = a) → s a = s' a) →
  ∃ σ ∈ extended_automorphy_subgroup u e t, ∀ a a' : O, σ a = a' → s a' = s' a
def integer_polynomial_root_and_separation_bounds : Prop := padic_specialization_property fun {p _} u e t O => ∀ u' s (b : Finset ℂ) (r : ℝ), valuation_comparison_at_level u e u' s → (∀ j, s (t j) ∈ u'.K) → r < 1 →
  (∀ σ ∈ extended_automorphy_subgroup u e t, ∀ a ∈ b, σ a ∈ b) → ∀ h ∈ extended_automorphy_subgroup u e t, padic_unit_stabilizer_condition (p := p) h 1 → (∃ a ∈ b, h a ≠ a) → ∃ y ∈ O,
    (∀ σ ∈ extended_automorphy_subgroup u e t, padic_unit_stabilizer_condition (p := p) σ 1 → (∀ a ∈ b, σ a = a) → σ y = y) ∧ r < u'.v.ν (s (h y - y))
def mem_and_fixed_by_compatible_automorphisms {n : ℕ} (ρ : InvariantTensorStabilizer → transform_compatible n ℤ_[p]) : Prop := LieRepresentationData (weighted_trace_comparison e) (fun _ => True) ρ ∧ ∀ V : ValuationSubring ℂ, (∀ f, e f ∈ V) →
  (p : ℂ)⁻¹ ∈ V → ∀ σ ∈ weighted_trace_comparison e, (∀ a ∈ V, V.valuation (σ a - a) < 1) → ρ σ = 1
def differential_valuation_subfield_polynomial_cond : Prop := padic_specialization_property fun {p _} u e _ O => ∀ n (ρ : InvariantTensorStabilizer → transform_compatible n ℤ_[p]) (ε : ℝ), mem_and_fixed_by_compatible_automorphisms u e ρ → 0 < ε → ∀ h ∈ weighted_trace_comparison e, ¬ NormalizedWeightCoordinates ε (ρ h - 1) →
  ∃ (m k : ℕ) (x y : Fin k → O), (∀ σ ∈ weighted_trace_comparison e, NormalizedWeightCoordinates ε (ρ σ - 1) → ∀ i, σ (x i) = x i ∧ σ (y i) = y i) ∧
    ∑ i, x i * (h (y i) - y i) = (p : ℂ) ^ m
def padic_specialization_action_compatibility : Prop := padic_specialization_property fun {p _} u e t O => ∀ n (ρ : InvariantTensorStabilizer → transform_compatible n ℤ_[p]) u' s, mem_and_fixed_by_compatible_automorphisms u e ρ → valuation_comparison_at_level u e u' s → (∀ j, s (t j) ∈ u'.K) →
  ∃ (S : LocalMatrixApproximation p) (k : S.G →* InvariantTensorStabilizer), (∃ ζ A, S.PadicIsometricAction ζ A) ∧ CompleteSpace S.Λ ∧ Set.range k = extended_automorphy_subgroup u e t ∧ (S.OrthogonalParitySystem fun g => matrix_condition_quadratic_update (ρ (k g))) ∧
    ∀ (u₀ : bounded_lattice_pairs_of_mem p) S₀ ι₀ k₀ (s₀ : O →+* ℂ), PadicComplexRealization u₀ S₀ ι₀ k₀ → (∀ a : O, a.1 ∈ e.range ∨ a.1 ∈ Set.range t → s₀ a ∈ u₀.W) →
      ∃ f : S.Λ →ₐ[ℚ_[p]] S₀.Λ, (∀ x, ‖f x‖ ≤ ‖x‖) ∧ (∀ N ∈ S.𝒪, ∃ N' ∈ S₀.𝒪, ∀ σ ∈ N', ∃ g ∈ N, S₀.χ σ = S.χ g ∧
        (∀ a a' : O, k g a = a' → k₀ σ (s₀ a) = s₀ a') ∧ ∀ x, f (S.a g x) = S₀.a σ (f x)) ∧
        (u₀ = u' → (∀ a, s₀ a = s a) → ∀ x, (∀ g, f (S.a g x) = 0) → x = 0)
def absolute_value_condition_36 : Prop := padic_matrix_power_linearization_and_density → absolute_value_domination
def valuation_condition_16 : Prop := absolute_value_domination → intermediate_field_relation_hypothesis → polynomial_method_hypothesis → padic_matrix_power_linearization_and_density → exists_normalized_padic_intertwiner
def absolute_value_growth : Prop := absolute_value_domination → padic_intertwiner_criterion
def absolute_valuation_condition_1 : Prop := padic_intertwiner_criterion → absolute_value_bound_46
def period_tuple_condition_of_height_data : Prop := exists_normalized_padic_intertwiner → padic_intertwiner_criterion → period_tuple_condition
def field_continuity_condition : Prop := exists_normalized_padic_intertwiner → padic_intertwiner_criterion → signed_level_compact_cover_criterion
def valuation_condition_of_tower_and_prime : Prop := valued_field_tower_condition_1 → number_field_prime_condition_16 → power_series_valuation_hypothesis
def valuation_comparison_5 : Prop := number_field_prime_condition_16 → padic_root_of_unity_specialization
def matrix_descent_of_integrality : Prop := padic_root_of_unity_specialization → continuous_measure_condition → matrix_descent_1
def analytic_differential_of_polynomial_conditions : Prop := valued_field_tower_condition_1 → number_field_prime_condition_16 → padic_root_of_unity_specialization → integer_polynomial_root_and_separation_bounds
def absolute_value_bound_38 : Prop := modular_matrix_condition_9 → number_field_prime_condition_16 → continuous_measure_condition → padic_root_of_unity_specialization → matrix_descent_1 → algebraic_dependence_condition_2 → integer_polynomial_root_and_separation_bounds → differential_valuation_subfield_polynomial_cond → padic_specialization_action_compatibility
def valuation_extension_condition_211 : Prop := exists_normalized_padic_intertwiner → padic_intertwiner_criterion → absolute_value_bound_46 → period_tuple_condition → bounded_presentation_embedding → absolute_valuation_compatibility → signed_level_compact_cover_criterion → number_field_prime_condition_16 → power_series_valuation_hypothesis → projective_box_power_comparison → padic_specialization_action_compatibility → IntegralExtensions.exists_padic_intertwiner_of_odd_prime
def absolute_valuation_condition_5 : Prop := successor_growth_step → number_field_prime_condition_16 → power_series_valuation_hypothesis → IntegralExtensions.valuation_integrality_condition_4
end finite_scale_index.PadicIntertwinerCompatibility

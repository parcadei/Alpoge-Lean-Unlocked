import P.Core_M20675
import P.FieldRangeLeOfRatiosGenerate_M71913

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K MvPolynomial NumberField Height Module Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def theta_coefficient (M : ℕ) (Ω : Matrix ν ν ℂ) (b : FiniteRelationWitnesses ν M) : ℂ := EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b)

noncomputable def exists_glued_residue_data (Ω : Matrix ν ν ℂ) (a : V ν) (j : Option ν) : ℂ :=
  ∑' l : ν → ℤ, j.elim 1 (fun i => (l i : ℂ) + a.1 i) *
    ex ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) + (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ complex_of_rooted_direction_system a.2)

noncomputable def valuation_comparison_of_linear_forms (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) : Matrix (FiniteRelationWitnesses ν N) (Option ν) ℂ :=
  of fun b j => ex (sym (field_range_le_of_ratios_generate b) a) * exists_glued_residue_data Ω (a + field_range_le_of_ratios_generate b) j

noncomputable def exi_109 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) (b : FiniteRelationWitnesses ν N) : ℂ := valuation_comparison_of_linear_forms N Ω a b none

noncomputable def tangent_1 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) (I : Option ν → FiniteRelationWitnesses ν N) : ℂ :=
  ((valuation_comparison_of_linear_forms N Ω a).submatrix I id).det

noncomputable def torsion_card_le_degree_pow (M : ℕ) (l : (ν → ℤ) × (ν → ℤ)) : V ν := (M : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier l

end

def is_etale_polynomial_presentation {L ι : Type} [Field L] (i : L →+* ℂ) (y : ι → L) (v : ι → ℂ) : Prop := ∃ κ : ℂ, κ ≠ 0 ∧ v = κ • (i ∘ y)

structure AlgebraicPeriodData (g M : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  i : L →+* ℂ
  y : FiniteRelationWitnesses (Fin g) M → L
  exi_130 : Adj_101 Ω
  root : ∃ ζ, i ζ = ex (1 / M ^ 2)
  torsion_subgroup_reduction : is_etale_polynomial_presentation i y (theta_coefficient M Ω)

def period_log_height_discriminant_bound (g M : ℕ) (C : ℕ → ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (z : AlgebraicPeriodData g M L),
  logHeight z.y ≤ C (finrank ℚ L) * (1 + Real.log |(discr L : ℝ)|)

def polynomial_growth_bounds_compatible (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop := ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ period_log_height_discriminant_bound g (M g) (C g)

def level_dimension_condition (g N : ℕ) : Prop := ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Adj_101 Ω → ∀ a, tangent_1 N Ω a ≠ 0

def uniform_dimension_bound_2 (g N M c : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (z : AlgebraicPeriodData g M L) l w,
  is_etale_polynomial_presentation z.i w (tangent_1 N z.Ω (torsion_card_le_degree_pow M l)) → (g + 2) * logHeight z.y ≤ logHeight w + c * finrank ℚ L

def arithmetic_polynomial_hypothesis : Prop := ∀ g, ∃ N ≠ 0, 8 ∣ N ∧ level_dimension_condition g N ∧ ∀ M ≠ 0, N ∣ M → ∃ c, uniform_dimension_bound_2 g N M c

def generic_point_arithmetic_polynomial_condition : Prop := ∃ (N : ℕ → ℕ) (c : ℕ → ℕ → ℕ), Computable N ∧ Computable₂ c ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ level_dimension_condition g (N g) ∧ ∀ M ≠ 0, N g ∣ M → uniform_dimension_bound_2 g (N g) M (c g M)

def arithmetic_polynomial_condition_8 : Prop := ∀ (g N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (Q : MvPolynomial (FiniteRelationWitnesses (Fin g) N) ℂ), Adj_101 Ω →
  Q.IsHomogeneous k → (∀ a, eval (exi_109 N Ω a) Q = 0) →
    ∀ a j, ∑ b, eval (exi_109 N Ω a) (pderiv b Q) * valuation_comparison_of_linear_forms N Ω a b j = 0

def etale_presentation_with_log_height_bound : Prop := ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : AlgebraicPeriodData g M L), M ≠ 0 → N ∣ M →
  ∀ l, ∃ x, is_etale_polynomial_presentation z.i x (exi_109 N z.Ω (torsion_card_le_degree_pow M l)) ∧ logHeight x ≤ logHeight z.y

def simultaneous_nonvanishing_at_generic_points : Prop := ∀ (g N M k r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (S : Finset (MvPolynomial (Fin r × FiniteRelationWitnesses (Fin g) N) ℂ)), Adj_101 Ω → Even N → M ≠ 0 → N * k.factorial ∣ M →
  ∑ H ∈ S, H.totalDegree ≤ k →
  (∀ H ∈ S, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
    ∃ a : Fin r → V (Fin g), eval (fun v => exi_109 N Ω (a v.1) v.2) H ≠ 0) →
  ∃ l : Fin r → _, ∀ H ∈ S, eval (fun v => exi_109 N Ω (torsion_card_le_degree_pow M (l v.1)) v.2) H ≠ 0

def arithmetic_system_condition (k : ℕ → ℕ → ℕ) : Prop := ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : AlgebraicPeriodData g M L),
  Even N → level_dimension_condition g N → M ≠ 0 → N * (k g N).factorial ∣ M →
  ∃ (f : Option (Fin g) → FiniteRelationWitnesses (Fin g) N) (d : ℕ) (ρ : FiniteRelationWitnesses (Fin g) N → (Fin d → Option (Option (Fin g))) → L), d ≤ k g N ∧
    (∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n → (∀ a, eval (exi_109 N z.Ω a ∘ f) Q = 0) → Q = 0) ∧
    logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ k g N * (logHeight z.y + finrank ℚ L) ∧
    ∀ b ∉ Set.range f, let Q : MvPolynomial _ ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b f)
      (∀ a, eval (exi_109 N z.Ω a) Q = 0) ∧ ∃ a, eval (exi_109 N z.Ω a) (pderiv b Q) ≠ 0

def polynomial_relation_condition_1 : Prop := ∀ (e : ℕ → ℕ) (k : ℕ → ℕ → ℕ), ∃ m r : ℕ → ℕ → ℕ,
  (Computable e → Computable₂ k → Computable₂ m ∧ Computable₂ r) ∧ ∀ C, NumberFieldPolynomials_2.degree_coefficient_bounds e C → arithmetic_polynomial_condition_8 →
    etale_presentation_with_log_height_bound → simultaneous_nonvanishing_at_generic_points → arithmetic_system_condition k → ∀ g N c, N ≠ 0 → Even N → level_dimension_condition g N →
      uniform_dimension_bound_2 g N (N * (m g N + 1)) c →
        period_log_height_discriminant_bound g (N * (m g N + 1)) fun d => r g N * (c + 1) * d + ∑ n ∈ Finset.range (r g N), C n d

def integer_ring_condition : Prop := ∀ e C, NumberFieldPolynomials_2.degree_coefficient_bounds e C →
  (∃ M C', polynomial_growth_bounds_compatible M C' ∧ (Computable₂ C → ∀ g, Computable (C' g))) ∧
    (Computable e → Computable₂ C → ∃ M C', Computable M ∧ Computable₂ C' ∧ polynomial_growth_bounds_compatible M C')

end NumberFieldEmbeddings_1

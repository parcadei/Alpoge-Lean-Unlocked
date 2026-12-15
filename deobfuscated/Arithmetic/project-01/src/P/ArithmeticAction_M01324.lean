import P.ContDiffAtComplexLinearApply_M39456
import P.ExistsMaximalIdealOfValuation_M98392
import P.FinrankSpanAevalLe_M41518
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.K
open MvPolynomial Module
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)

section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {N : ℕ}
def rational_matrix_bound_base {R : Type} [One R] (a : Fin N → R) : Fin (N + 1) → R := Fin.cons 1 a
def den (f : E291425.DifferentialLieComparison k N) (a : Fin N → Ω) : Ω := f.cont_diff_at_complex_linear_apply (rational_matrix_bound_base a) 0
def arithmeticAction_1 (f : E291425.DifferentialLieComparison k N) (a : Fin N → Ω) : Fin N → Ω := fun l => f.cont_diff_at_complex_linear_apply (rational_matrix_bound_base a) l.succ / den f a
variable (k) in
def exi_111 (z : ι → Ω) : ℕ∞ := (AlgebraicIndependent.matroid k Ω).eRk (Set.range z)
variable (k) in
def NaturalScalarFamilyCondition (z : ι → Ω) (a : Ω) : Prop := IsAlgebraic (Algebra.adjoin k (Set.range z)) a
def power_series_evaluation_condition (S : Set (MvPolynomial ι k)) (z : ι → Ω) : Prop := ∀ q ∈ S, aeval z q = 0
def PolynomialGrowthFiltration (S : Set (MvPolynomial ι k)) (T : ℕ) : Prop := ∀ q ∈ S, q.totalDegree ≤ T
def Top (S : Set (MvPolynomial ι k)) (z : ι → Ω) : Prop := power_series_evaluation_condition S z ∧ ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] [IsAlgClosed Ω']
  (z' : ι → Ω'), power_series_evaluation_condition S z' → eval_eq_zero_of_mapped_theta_vanishing k z' ≤ eval_eq_zero_of_mapped_theta_vanishing k z → exi_111 k z' ≤ exi_111 k z
variable (k) in
def finite_place_sum [Fintype ι] (z : ι → Ω) (D : ℕ) (a : Ω) : Prop :=
  ∀ O : ValuationSubring Ω, Over k O → O.valuation a ≤ max 1 (sup_coordinate_valuation O z) ^ D
variable (k) in
def PolarizedPeriodData (ξ η : Fin N → Ω) (p q : ℕ) : Submodule k Ω := Submodule.span k
  {a | ∃ A B : MvPolynomial (Fin N) k, A.totalDegree ≤ p ∧ B.totalDegree ≤ q ∧ a = aeval ξ A * aeval η B}
end
abbrev scaled_corrections_mem_valuation_subring (N : ℕ) := MvPolynomial (Fin N) base_field
abbrev BinaryPolynomial_1 (N : ℕ) := MvPolynomial (Fin N ⊕ Fin N) base_field
abbrev compatible_level_coordinates {Ω ι : Type} [Field Ω] [Algebra base_field Ω] (ξ : ι → Ω) : Prop := AlgebraicIndependent base_field ξ
def LocalAutomorphismCompatibility {ι : Type} (E : IntermediateField ℚ base_field) (A : MvPolynomial ι base_field) : Prop := ∀ m, A.coeff m ∈ E

def assemble_complex_blocks : Prop := ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι base_field)), 2 ≤ T → PolynomialGrowthFiltration S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι base_field)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra base_field Ω] (z : ι → Ω), Top S z → eval_eq_zero_of_mapped_theta_vanishing base_field z ∈ Ps) ∧ ∀ a : ι → base_field, power_series_evaluation_condition S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra base_field Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ eval_eq_zero_of_mapped_theta_vanishing base_field z ≤ eval_eq_zero_of_mapped_theta_vanishing base_field a
def weierstrass_series_ideal : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι base_field)) (Ω : Type) [Field Ω]
  [Algebra base_field Ω] (z : ι → Ω) (q : κ → MvPolynomial ι base_field), 2 ≤ T → PolynomialGrowthFiltration S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ compatible_level_coordinates (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ base_field, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def extend_with_witnesses : Prop := ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι base_field)) (Ω : Type) [Field Ω]
  [Algebra base_field Ω] (z : ι → Ω), 2 ≤ T → PolynomialGrowthFiltration S T → Top S z → ∃ r : MvPolynomial ι base_field, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → base_field, power_series_evaluation_condition S a → eval a r ≠ 0 → eval_eq_zero_of_mapped_theta_vanishing base_field z ≤ eval_eq_zero_of_mapped_theta_vanishing base_field a
def intermediate_field_valuation_bound_6 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι base_field)) (Ω : Type) [Field Ω]
  [Algebra base_field Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι base_field), 2 ≤ T → PolynomialGrowthFiltration S T → Top S z →
  (∀ i, NaturalScalarFamilyCondition base_field (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ base_field, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, finite_place_sum base_field (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      finite_place_sum base_field (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def intermediate_field_valuation_extension_property : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial_1 N)) (Ω : Type) [Field Ω] [Algebra base_field Ω] (ξ : Fin N → Ω), 2 ≤ T →
  PolynomialGrowthFiltration S T → compatible_level_coordinates ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, NaturalScalarFamilyCondition base_field ξ (η l)}.encard ≤ (T ^ c : ℕ)
def valued_field_generation_condition : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial_1 N)), 2 ≤ T → PolynomialGrowthFiltration S T → ∃ q q' : scaled_corrections_mem_valuation_subring N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → base_field, power_series_evaluation_condition S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra base_field Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), compatible_level_coordinates ξ ∧ compatible_level_coordinates η ∧
      power_series_evaluation_condition S (Sum.elim ξ η) ∧ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim ξ η) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim a b)
def local_conjugate_weight_compatibility : Prop := ∀ N (Φ : E291425.DifferentialLieComparison base_field N) (Ω : Type) [Field Ω] [Algebra base_field Ω] [IsAlgClosed Ω] (η : Fin N → Ω),
  den Φ η ≠ 0 → ∀ l, NaturalScalarFamilyCondition base_field (arithmeticAction_1 Φ η) (η l)
def height_bound_condition_3 : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial_1 N)) (Φ : E291425.DifferentialLieComparison base_field N) (Ω : Type) [Field Ω] [Algebra base_field Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField base_field Ω), 2 ≤ T → PolynomialGrowthFiltration S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (arithmeticAction_1 Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, NaturalScalarFamilyCondition base_field ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin base_field (Set.range (arithmeticAction_1 Φ η))) → (∃ l, ¬ NaturalScalarFamilyCondition base_field ξ (arithmeticAction_1 Φ η l)) → Φ.d ≤ T ^ c
def valuation_extension_hypothesis_5 : Prop := ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (a : Ω), IsAlgebraic F a →
  (∀ g : Ω ≃ₐ[F] Ω, g a = a) → a ∈ (algebraMap F Ω).range
def scalar_extension_hypothesis : Prop := ∀ N (E : IntermediateField ℚ base_field) (Ω : Type) [Field Ω] [Algebra base_field Ω] [IsAlgClosed Ω] (η : Fin N → Ω)
  (s : Ω) (A B : scaled_corrections_mem_valuation_subring N) (T : ℕ), compatible_level_coordinates η → B ≠ 0 → A.totalDegree ≤ T → B.totalDegree ≤ T → aeval η B * s = aeval η A →
  (∀ g : Ω ≃+* Ω, (∀ c ∈ E, g (algebraMap base_field Ω c) = algebraMap base_field Ω c) → (∀ l, g (η l) = η l) → g s = s) →
    ∃ A' B' : scaled_corrections_mem_valuation_subring N, LocalAutomorphismCompatibility E A' ∧ LocalAutomorphismCompatibility E B' ∧ B' ≠ 0 ∧ A'.totalDegree ≤ T ∧ B'.totalDegree ≤ T ∧ aeval η B' * s = aeval η A'
def valuation_extension_assumption : Prop := ∀ N (Ω Ω' : Type) [Field Ω] [Algebra base_field Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra base_field Ω'] (ξ : Fin N → Ω)
  (coordinate_values η' : Fin N → Ω'), compatible_level_coordinates ξ → compatible_level_coordinates coordinate_values → (∀ l, NaturalScalarFamilyCondition base_field coordinate_values (η' l)) →
    ∃ η : Fin N → Ω, eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim ξ η) = eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim coordinate_values η')
def valuation_subextension_condition_2 : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial_1 N)) (Ω : Type) [Field Ω] [Algebra base_field Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  PolynomialGrowthFiltration S T → Top S (Sum.elim ξ η) → compatible_level_coordinates ξ → (∀ l, NaturalScalarFamilyCondition base_field ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank base_field (PolarizedPeriodData base_field ξ η p a) ∧
      finrank base_field (PolarizedPeriodData base_field ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def effective_homogeneous_ideal_membership : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i

end AlgebraicCoordinates_1.K

import P.DerivationEmbeddingInvariance_M07527
import P.ValuationEqExpNegOrder_M32220
import P.ExistsIntegralCommutatorExpansion_M79455

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open Module
open scoped NNReal Classical

section FixedPairDecomposition
variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F) {r : ℕ}

def eval_two_relation_of_algebraic_coefficients (n : ℤ) (z : F) (P : Place_1 k F) (i : ℤ) (q : F) : k := P.exists_nonzero_coeff_expansion z i (q / X.D z ^ n)

def exists_simple_lie_retract (n : ℤ) (a : Derivation ℤ F F) (q : F) : F := a q + n * X.D (a X.x) * q

def exists_finite_valuation_test (f : F) : Derivation ℤ F F := f • X.D.restrictScalars ℤ

def derivation_place_condition (a : Derivation ℤ F F) (D : Finset (Place_1 k F)) (z : Place_1 k F → F) (N : ℕ) : Prop :=
  (∀ P ∈ D, P.valuation_pow_degree_le_of_total_degree_le (z P) = 1 ∧ P.finrank_le_sum_local_contributions (1 - N) (a (z P))) ∧ ∀ P ∉ D, P.finrank_le_sum_local_contributions 0 (a P.exists_bounded_homogeneous_reduction)

def LocalGermData (n : ℤ) (P : Place_1 k F) (z : F) (e : ℕ → F) : Prop :=
  ∀ j : ℕ, e j ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧ ∀ i, eval_two_relation_of_algebraic_coefficients X n z P (polynomial_family_relation_of_det_bound i) (e j) = if i = j then 1 else 0

def local_approximation_condition_2 (n : ℤ) (a : Derivation ℤ F F) (D : Finset (Place_1 k F)) (z : Place_1 k F → F) (N : ℕ)
    (e : Place_1 k F → ℕ → F) (q : Fin r → F) (τ : k) : Prop :=
  finite_expansion_condition (fun P => eval_two_relation_of_algebraic_coefficients X n (z P) P) (exists_simple_lie_retract X n a) n (fun P => P.exists_nonzero_coeff_expansion (z P) 1 (a (z P))) D N e q τ

def BaseChangeCompatibility (n : ℤ) (a : Derivation ℤ F F) (D : Finset (Place_1 k F)) (z : Place_1 k F → F) (N : ℕ) (q : Fin r → F)
    (τ : k) : Prop := ∃ e, (∀ P ∈ D, LocalGermData X n P (z P) (e P)) ∧ local_approximation_condition_2 X n a D z N e q τ

end FixedPairDecomposition

section TranscendentalPlaceData
variable {L ι : Type} [Field L] (S : FiniteFieldFamily L) {r : ℕ}

def coordinate_power_transform (n : ℤ) (f q : ∀ i, S.K i) : ∀ i, S.K i := fun i => exists_simple_lie_retract (S.X i) n (exists_finite_valuation_test (S.X i) (f i)) (q i)

def residue_family_value (n : ℤ) (z : ∀ β : S.monodromy_comparison_condition, S.K β.1) (β : S.monodromy_comparison_condition) (i : ℤ) (q : ∀ i, S.K i) : L :=
  eval_two_relation_of_algebraic_coefficients (S.X β.1) n (z β) β.2 i (q β.1)

def comparison_value (f : ∀ i, S.K i) (z : ∀ β : S.monodromy_comparison_condition, S.K β.1) (β : S.monodromy_comparison_condition) : L := β.2.exists_nonzero_coeff_expansion (z β) 1 (f β.1 * (S.X β.1).D (z β))

def valuation_classification_condition (π : ι → S.monodromy_comparison_condition) (D : Finset ι) : Prop :=
  Set.InjOn π D ∧ (∀ x ∈ D, π x ∉ S.filtration_data_of_injective_cast) ∧ ∀ i, ∃ x ∈ D, (π x).1 = i

def marked_fiber_condition (f : ∀ i, S.K i) (π : ι → S.monodromy_comparison_condition) (D : Finset ι) (z : ∀ β : S.monodromy_comparison_condition, S.K β.1) (N : ℕ) : Prop :=
  ∀ β : S.monodromy_comparison_condition, β.2.valuation_pow_degree_le_of_total_degree_le (z β) = 1 ∧
    β.2.finrank_le_sum_local_contributions (if β ∈ D.image π then 1 - N else if β ∈ S.filtration_data_of_injective_cast then 1 else 0) (f β.1 * (S.X β.1).D (z β))

def residue_sequence_condition_1 (n : ℤ) (β : S.monodromy_comparison_condition) (z : ∀ β : S.monodromy_comparison_condition, S.K β.1) (e : ℕ → ∀ i, S.K i) : Prop :=
  ∀ j : ℕ, e j ∈ S.FilteredRationalSection n (Pi.single β.1 (Finsupp.single β.2 ((j : ℤ) + 1))) ∧
    ∀ i, residue_family_value S n z β (polynomial_family_relation_of_det_bound i) (e j) = if i = j then 1 else 0

def monodromy_family_condition (n : ℤ) (f : ∀ i, S.K i) (π : ι → S.monodromy_comparison_condition) (D : Finset ι) (z : ∀ β : S.monodromy_comparison_condition, S.K β.1) (N : ℕ)
    (e : ι → ℕ → ∀ i, S.K i) (q : Fin r → ∀ i, S.K i) (τ : L) : Prop :=
  finite_expansion_condition (fun x => residue_family_value S n z (π x)) (coordinate_power_transform S n f) n (fun x => comparison_value S f z (π x)) D N e q τ

end TranscendentalPlaceData

section Model
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S)

def exists_common_valuation_denominator (x : Place_1 Ω F) : F := M.par (M.sp x) - algebraMap Ω F (x.val (M.par (M.sp x)))

def monodromy_field_element (β : S.monodromy_comparison_condition) : S.K β.1 := M.red β.1 (M.par β)

def derivation_component (a : Derivation ℤ F F) (i : S.ι) : S.K i := M.red i (a (M.z i))

def comparison_at_constant (β : S.monodromy_comparison_condition) (c : Ω) : Prop := M.par β * M.par (S.adj_100 β) = algebraMap Ω F c

def valuation_derivation_compatible (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) : Prop := ∀ c, b (d c) ≤ b c

variable (L) in
def Flat (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) : Prop := ∀ c : L, b (d (algebraMap L Ω c)) < 1

structure Integral (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F) (D : Finset (Place_1 Ω F))
    (N : ℕ) : Prop where
  log : valuation_derivation_compatible b d
  lift : CompatibleReductionLift d a
  marks : valuation_classification_condition S M.sp D
  evaluation_at_injective_places : derivation_place_condition a D (exists_common_valuation_denominator M) N
  size : ∀ i, M.v i (a (M.z i)) ≤ 1

def SquareCornerBounds (b : Valuation Ω ℝ≥0) (c : Ω) (l : L) : Prop := b (c - algebraMap L Ω l) < 1

def weighted_value_condition_1 {t : Ω} (b : AbsoluteValueExtensionPoint L t) (τ : Ω) (ρ : ℚ) : Prop := (eta_100 (b.1 t) = -1 → b.1 (-t * τ - ρ) < 1) ∧
  ∀ c : L, eta_100 (b.1 (t - algebraMap L Ω c)) = 1 → b.1 ((t - algebraMap L Ω c) * τ - ρ) < 1

end Model

def tower_pairing_criterion (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F], Frame k F → Prop) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F), p k F X

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

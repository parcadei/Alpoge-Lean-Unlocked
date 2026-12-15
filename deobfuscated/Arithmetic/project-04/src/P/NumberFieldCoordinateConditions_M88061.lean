import P.ExistsFieldExtensionOfIntegral_M16617
import P.InvariantSiegelFamily_M34407

noncomputable section

open MvPolynomial NumberField Module w_arith.V.EffectiveForm_1

namespace w_arith.PolynomialLinearAlgebra_1.Cone

structure System where
  N : ℕ
  A : ℕ
  r : ℕ
  q : ℕ
  wt : Fin N → ℤ
  W : ℕ
  E : ℕ
  scaled_ball_mean_le_integral : Finset (Fin N)
  base : Fin r
  eqn : Fin q → MvPolynomial (Fin N) ℤ
  exists_local_modular_solution : Fin r → Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin A) ℤ
  δ : Fin r → Fin q → MvPolynomial (Fin N) ℤ

namespace System
variable (Q : System) {L : Type} [Field L]

def Pol_100 (s : ℕ) : Prop := 2 * Q.N + Q.A + Q.r + Q.q + Q.W + Q.E ≤ s ∧
  ∀ i, Bounded_1 s (Q.eqn i) ∧ ∀ S, Bounded_1 s (Q.exists_local_modular_solution S i) ∧ Bounded_1 s (Q.δ S i)

def eval_weighted_homogeneous_scale (μ : L) (x : Fin Q.N → L) (p : Fin Q.N) : L := μ ^ Q.wt p * x p

def pow (x : Fin Q.N → L) (p : Fin Q.N) : L := if 0 < Q.wt p then x p ^ (Q.W / (Q.wt p).toNat) else 0

def DifferentialGenericPoint (x : Fin Q.N → L) : Prop := (∀ i, aeval x (Q.eqn i) = 0) ∧ ∃ l, aeval x (Q.δ Q.base l) ≠ 0

def pair_decomposition_compatible_1 (x : Fin Q.N → L) (S : Fin Q.r) (b : Fin Q.N ⊕ Fin Q.A → L) : Prop := ∀ i, aeval (Sum.elim x b) (Q.exists_local_modular_solution S i) = 0

def filtered_piece_le_homogeneous_image (x : Fin Q.N → L) : Set (Fin Q.r × (Fin Q.N → L)) := {z | ∃ b, Q.pair_decomposition_compatible_1 x z.1 (Sum.elim z.2 b)}

def finite_lattice_configuration (x : Fin Q.N → L) : Prop := ∀ (L' : Type) [Field L'] (ρ : L →+* L'), ∀ z ∈ Q.filtered_piece_le_homogeneous_image (ρ ∘ x),
  ∃ z' ∈ Q.filtered_piece_le_homogeneous_image x, z = (z'.1, ρ ∘ z'.2)

def Num_100 (x : Fin Q.N → L) (O : ValuationSubring L) : Prop :=
  ∃ z ∈ Q.filtered_piece_le_homogeneous_image x, (∀ p, z.2 p ∈ O) ∧ ∃ l, O.valuation (aeval z.2 (Q.δ z.1 l)) = 1

def rooted_direction_relation (x : Fin Q.N → L) (O : ValuationSubring L) (a : L) : Prop :=
  ∀ z ∈ Q.filtered_piece_le_homogeneous_image x, ∃ p ∈ Q.scaled_ball_mean_le_integral, O.valuation (a ^ Q.wt p) ≤ O.valuation (z.2 p)

def UniformSectionFrameBounds (x : Fin Q.N → L) (v : AbsoluteValue L ℝ) (a : L) : Prop :=
  a ≠ 0 ∧ ∃ z ∈ Q.filtered_piece_le_homogeneous_image x, ∀ p ∈ Q.scaled_ball_mean_le_integral, v (z.2 p) ≤ v (a ^ Q.wt p)

structure EquivariantRadialContraction : Prop where
  weights : 0 < Q.W ∧ (∀ p, Q.wt p ≠ 0 → Q.wt p ∣ Q.W) ∧ ∀ p ∈ Q.scaled_ball_mean_le_integral, 0 < Q.wt p
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L), Q.DifferentialGenericPoint x → (Q.base, x) ∈ Q.filtered_piece_le_homogeneous_image x ∧
    (∀ p, Q.wt p ≤ 0 → x p = 0 ∨ Q.wt p = 0 ∧ x p = 1) ∧ (∀ z ∈ Q.filtered_piece_le_homogeneous_image x, ∃ p ∈ Q.scaled_ball_mean_le_integral, z.2 p ≠ 0) ∧
      ∀ μ ≠ (0 : L), Q.DifferentialGenericPoint (Q.eval_weighted_homogeneous_scale μ x) ∧ ∀ z ∈ Q.filtered_piece_le_homogeneous_image x, (z.1, Q.eval_weighted_homogeneous_scale μ z.2) ∈ Q.filtered_piece_le_homogeneous_image (Q.eval_weighted_homogeneous_scale μ x)
  eq_of_coefficient_map_eq : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) S b, Q.DifferentialGenericPoint x → Q.pair_decomposition_compatible_1 x S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L, (∀ i, ∑ l, v l * aeval (Sum.elim x b) (pderiv (Sum.inr l) (Q.exists_local_modular_solution S i)) = 0) → v = 0
  unit : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) (O : ValuationSubring L), Q.DifferentialGenericPoint x →
    O.valuation (Q.W : L) = 1 → ∀ z ∈ Q.filtered_piece_le_homogeneous_image x, (∀ p, z.2 p ∈ O) → (∃ l, O.valuation (aeval z.2 (Q.δ z.1 l)) = 1) →
      (∃ p ∈ Q.scaled_ball_mean_le_integral, O.valuation (z.2 p) = 1) ∧
        ∀ η : L, O.valuation η = 1 → ∃ l, O.valuation (aeval (Q.eval_weighted_homogeneous_scale η z.2) (Q.δ z.1 l)) = 1
  below : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) (O : ValuationSubring L), Q.DifferentialGenericPoint x →
    (∀ c : ℚ, (c : L) ∈ O) → Q.Num_100 x O → Q.rooted_direction_relation x O 1

def hom_congruence_of_trace_nondegenerate (c : ℕ) : ℕ := Q.W * ((Q.N + 1) ^ (c + 1) * (c + 1)).factorial

def DifferentialExactness : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (n c j k : ℕ) (x : Fin Q.N → K)
  (D : Basis (Fin n) K (Derivation ℚ K K)), 0 < n → Q.DifferentialGenericPoint x → gen x = ⊤ → Q.finite_lattice_configuration (algebraMap K L ∘ x) →
  (Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x)).encard ≤ c → ∃ f ≠ (0 : K), ∀ O : ValuationSubring L, (∀ a : ℚ, (a : L) ∈ O) →
    ∃ u : Fin n → K, (Q.Num_100 (algebraMap K L ∘ x) O → ∀ i, O.valuation (algebraMap K L (u i)) = 1) ∧
      ∀ a, Q.rooted_direction_relation (algebraMap K L ∘ x) O a → ∀ B, 1 ≤ B → (∀ p, O.valuation (algebraMap K L (Q.pow x p)) ≤ B) → ∀ p,
        O.valuation (a ^ (j * Q.hom_congruence_of_trace_nondegenerate c) * algebraMap K L (Q.pow x p ^ k * f)) ≤
          B ^ (n + 2) * O.valuation (algebraMap K L (derivation_height D u)) ^ (j * Q.hom_congruence_of_trace_nondegenerate c + k * Q.E + 1)

def ThetaValueCompatibility {F : Type} [Field F] [NumberField F] (x : Fin Q.N → F) (S : Set (FinitePlace F)) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E], Q.finite_lattice_configuration (algebraMap F E ∘ x) →
    ∀ v ∉ DenseRationalPlaceSystem.exists_field_extension_of_integral E S, v (Q.W : E) = 1 → ∃ μ ≠ (0 : F), ∃ z ∈ Q.filtered_piece_le_homogeneous_image (algebraMap F E ∘ Q.eval_weighted_homogeneous_scale μ x),
      (∀ p, v (z.2 p) ≤ 1) ∧ (∃ l, v (aeval z.2 (Q.δ z.1 l)) = 1) ∧
        ∀ a ∈ IntermediateField.adjoin F (Set.range z.2), ∃ b : F, v a = v (algebraMap F E b)

def function_field_height_condition_1 (r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (x : Fin Q.N → F) (S : Set (FinitePlace F)), Q.DifferentialGenericPoint x → S.Finite → Q.ThetaValueCompatibility x S →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (a : InfinitePlace E → E) (b : FinitePlace E → E),
      (∀ v, Q.UniformSectionFrameBounds (algebraMap F E ∘ x) v.1 (a v)) ∧ (∀ v, Q.UniformSectionFrameBounds (algebraMap F E ∘ x) v.1 (b v)) ∧
      {v : FinitePlace E | v (b v) ≠ 1}.Finite ∧
      ∑ v : InfinitePlace E, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace E, Real.log (v (b v)) ≤
        finrank F E * ((1 + ε) * (finite_place_set_weight S + Real.log |(discr F : ℝ)|) + B)

end System

def function_field_height_of_differential_exactness (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (Q : System), Q.Pol_100 g → Q.EquivariantRadialContraction → Q.DifferentialExactness → Q.function_field_height_condition_1 g (1 / (g + 1)) (G g)

end w_arith.PolynomialLinearAlgebra_1.Cone

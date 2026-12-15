import P.IntegralProjectiveFamily_M01751
import P.CoreHypotheses_M83913
import P.ExistsEmbeddingTranscendentalImage_M65803

noncomputable section

open MvPolynomial w_arith.V.EffectiveForm_1
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1
open Cone

variable {g : ℕ}

def FixedPairDecomposition.exists_embedding_tensor_retraction {R : Type} [CommRing R] {N : ℕ} (C : FixedPairDecomposition R g) (co : Fin N → ℕ × ℤ) (p : Fin N) : R :=
  C.c (co p).1 (co p).2

def FixedPairDecomposition.IsForm_1 {R : Type} [CommRing R] (C : FixedPairDecomposition R g) (S : Finset ℕ) : Prop :=
  C.theta_value_entry_nonvanishing ∧ C.BlockNormalForm ∧ C.RelatedMatrixImages ∧ C.card_mul_error_le = S

structure Isw_100 (g : ℕ) (S₀ : Finset ℕ) (Q : System) (co : Fin Q.N → ℕ × ℤ) (cell : Fin Q.r → Finset ℕ) : Prop where
  box : Set.range co = bounded_standard_monomials g ∧ (∀ p, Q.wt p = (co p).2) ∧ ∀ p, p ∈ Q.scaled_ball_mean_le_integral ↔ co p ∈ standard_monomials g
  deg_101 : Q.W = small g ∧ Q.E = small g * (1 + ∑ i ∈ S₀, i)
  cells : cell Q.base = S₀ ∧ Function.Injective cell ∧ Set.range cell = {S | bounded_triple g S}
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L),
    (∀ i, aeval x (Q.eqn i) = 0) ↔ ∃ C : FixedPairDecomposition L g, C.IsForm_1 S₀ ∧ C.exists_embedding_tensor_retraction co = x
  filtered_piece_le_homogeneous_image : ∀ (L : Type) [Field L] [CharZero L] (C : FixedPairDecomposition L g), C.IsForm_1 S₀ → ∀ z,
    z ∈ Q.filtered_piece_le_homogeneous_image (C.exists_embedding_tensor_retraction co) ↔ ∃ b D, C.pair_decomposition_compatible_1 (cell z.1) b D ∧ D.exists_embedding_tensor_retraction co = z.2
  eq_of_coefficient_map_eq : ∀ (L : Type) [Field L] [CharZero L] (C : FixedPairDecomposition L g) S b, C.IsForm_1 S₀ → Q.pair_decomposition_compatible_1 (C.exists_embedding_tensor_retraction co) S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L,
      (∀ i, ∑ l, v l * aeval (Sum.elim (C.exists_embedding_tensor_retraction co) b) (pderiv (Sum.inr l) (Q.exists_local_modular_solution S i)) = 0) → v = 0
  discr : ∀ (R : Type) [CommRing R] (D : FixedPairDecomposition R g) S, IsUnit (small g : R) → D.theta_value_entry_nonvanishing → D.RelatedMatrixImages → D.card_mul_error_le = cell S →
    D.pair_decomposition_condition fun l => aeval (D.exists_embedding_tensor_retraction co) (Q.δ S l)

def polynomial_system_property : Prop := ∀ G G', theta_locus_at 1 G G' → ∀ (g : ℕ) (S₀ : Finset ℕ), 0 < g → bounded_triple g S₀ →
  ∃ Q co cell, Isw_100 g S₀ Q co cell ∧ Q.Pol_100 (G' g)

def system_principle (P : System → Prop) : Prop := ∀ g S₀ Q co cell, 0 < g → Isw_100 g S₀ Q co cell → P Q

def SignExponentEncoding (Q : System) {R : Type} [CommRing R] (x : Fin Q.N → R) {len : ℕ} (w : Fin 5 → Fin len → R) (m : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (ρ : R →+* L), Q.DifferentialGenericPoint (ρ ∘ x) ∧ (∀ i, ∃ l, ρ (w i l) ≠ 0) ∧
    ∀ O : ValuationSubring L, (∀ l, ∃ l', O.valuation (ρ (w 3 l)) ≤ O.valuation (ρ (w 2 l'))) ∧ (Q.finite_lattice_configuration (ρ ∘ x) →
      (∀ a, Q.rooted_direction_relation (ρ ∘ x) O a ↔ ∀ l', ∃ l, O.valuation (a ^ m * ρ (w 1 l')) ≤ O.valuation (ρ (w 0 l))) ∧
      (Q.Num_100 (ρ ∘ x) O ↔ ∃ l', ∀ l, O.valuation (ρ (w 2 l)) ≤ O.valuation (ρ (w 3 l'))))

def sign_exponent_encoding_over_fg_subring : Prop := ∀ (Q : System) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (c : ℕ)
  (x : Fin Q.N → K), Q.EquivariantRadialContraction → Q.DifferentialGenericPoint x → Q.finite_lattice_configuration (algebraMap K L ∘ x) → (Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x)).encard ≤ c →
    ∃ (R : Subalgebra ℚ K) (x' : Fin Q.N → R) (len : ℕ) (w : Fin 5 → Fin len → R), R.FG ∧ (∀ p, (x' p : K) = x p) ∧
      SignExponentEncoding Q x' w (Q.hom_congruence_of_trace_nondegenerate c) ∧ insert 0 (Set.range fun l => (w 4 l : K)) = insert 0 (Set.range (Q.pow x))

def weighted_norm_mul_le {R X : Type} [CommRing R] {len : ℕ} (ρ : X → R →+* ℂ) (w : Fin len → R) (x : X) : ℝ :=
  Real.log (Hyperbolic_1.exists_bounded_radical_certificate fun l => ρ x (w l))

def valuation_differential_condition : Prop := ∀ g S₀ Q co cell, 0 < g → Isw_100 g S₀ Q co cell → ∀ (R : Type) [CommRing R] [Algebra ℚ R]
  [Algebra.FiniteType ℚ R] (C : FixedPairDecomposition R g) (len m n : ℕ) (w : Fin 5 → Fin len → R) (X : Type) [TopologicalSpace X]
  (U : BoundaryClosedFlags X n) (ρ : X → R →+* ℂ), C.IsForm_1 S₀ → 0 < m → SignExponentEncoding Q (C.exists_embedding_tensor_retraction co) w m → U.radial_contraction_condition →
  (∀ a, U.is_differentiable_function fun x => ρ x a) → flag_plane_bound U (fun x => C.map (ρ x))
    ((m : ℝ)⁻¹ • (weighted_norm_mul_le ρ (w 0) - weighted_norm_mul_le ρ (w 1))) (weighted_norm_mul_le ρ (w 2) - weighted_norm_mul_le ρ (w 3))

def FixedPairDecomposition.paired_integrals_eq_diagonal (C : FixedPairDecomposition ℂ g) : ℝ := ∑ p ∈ bounded_standard_monomials g with 0 < p.2, ‖C.c p.1 p.2‖ ^ (2 * (small g / p.2.toNat))

def effective_form_and_divisor_rigidity : Prop := ∀ (g n : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (C : X → FixedPairDecomposition ℂ g)
  (ψ : X → ℝ), 0 < g → U.radial_contraction_and_connected → U.IsMeromorphicUnitAtCusp ψ → (∀ j w, U.is_differentiable_function fun x => (C x).c j w) →
  (∀ x ∈ U.Ω, (C x).IsForm_1 S₀ ∧ IsIntegrallyClosed (C x).ring) →
  (∀ σ, U.matrix_orbit_condition σ → ∃ N e C', IntegralProjectiveFamily (C ∘ σ) N e C' ∧ complex_pullback_growth_condition σ ψ (-e / N)) →
    (∀ ε > (0 : ℝ), U.EffectiveForm_1 ((small g * (1 + ∑ i ∈ S₀, i) : ℕ) • ψ - (fun x => Real.log (C x).paired_integrals_eq_diagonal) + ε • U.α)) ∧
    (n = 1 → U.Le ψ 0 → U.Le 0 ψ → ∃ D, ∀ x ∈ U.Ω, C x = D)

def valuation_derivation_condition_2 : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g →
  (∀ S₀, bounded_triple g S₀ → ∃ Q co cell, Isw_100 g S₀ Q co cell ∧ Q.function_field_height_condition_1 r ε B) →
    sharp_mordell_bound_3 g r ε (B + r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g))

def sharp_mordell_bound_with_ack : Prop := ∀ s g : ℕ, 0 < g → g ≤ s → sharp_mordell_bound_3 g s (1 / (s + 1)) (ack 19 (s + 5))

end w_arith.PolynomialLinearAlgebra_1.Genus_1

import P.PairedIntegralsEqDiagonal_M14733
import P.SmallRangeSequence_M46378

noncomputable section

open Set Filter Topology Metric IsLocalRing
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel
open Cone

structure PuncturedGermField : Type 1 where
  K : Type
  [field : Field K]
  [char : CharZero K]
  ι : K →+* Germ (𝓝[≠] (0 : ℂ)) ℂ
  range : ∀ f : ℂ → ℂ, (∃ a, ι a = f) ↔ MeromorphicAt f 0
  O : ValuationSubring K
  mem : ∀ a, a ∈ O ↔ ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ι a = f
  s : Kˣ
  coord : ι s = (id : ℂ → ℂ)
  ev : O →+* ℂ
  value : ∀ (a : O) (f : ℂ → ℂ), AnalyticAt ℂ f 0 → ι a = f → ev a = f 0

attribute [instance] PuncturedGermField.field PuncturedGermField.char

def PuncturedGermField.ThetaRelationEmbedding (G : PuncturedGermField) {R : Type} [CommRing R] (ρ : ℂ → R →+* ℂ) (N : ℕ) (ρ' : R →+* G.K) : Prop :=
  ∀ a, G.ι (ρ' a) = (fun s => ρ (s ^ N) a : ℂ → ℂ)

def PuncturedGermField.SubobjectReindexing (G : PuncturedGermField) (N : ℕ) (τ : G.K → G.K) : Prop :=
  ∀ a (f : ℂ → ℂ), G.ι a = f → G.ι (τ a) = (fun s => f (s ^ N) : ℂ → ℂ)

def valuation_subring_family_level_condition {K ι : Type} [Field K] (O : ValuationSubring K) (s : Kˣ) (a : ι → K) (n : ℤ) : Prop :=
  (∀ l, O.valuation (a l) ≤ O.valuation (s ^ n : Kˣ)) ∧ ∃ l, O.valuation (a l) = O.valuation (s ^ n : Kˣ)

def LocallyScaledValuation {K : Type} [Field K] (O : ValuationSubring K) (ev : O →+* ℂ) : Prop :=
  IsDiscreteValuationRing O ∧ (∀ c : ℚ, (c : K) ∈ O) ∧ Function.Surjective ev ∧ RingHom.ker ev = maximalIdeal O

def exists_compatible_valued_derivations : Prop := Nonempty PuncturedGermField

def local_section_box_parametrization : Prop := ∀ G : PuncturedGermField, LocallyScaledValuation G.O G.ev ∧ G.O.valuation G.s < 1 ∧
  (∀ a ≠ (0 : G.K), ∃ n : ℤ, G.O.valuation a = G.O.valuation (G.s ^ n : G.Kˣ)) ∧
  (∀ N > 0, ∃ τ : G.K →+* G.K, G.SubobjectReindexing N τ ∧ ∀ a, G.O.valuation (τ a) = G.O.valuation a ^ N) ∧
  ∀ (R : Type) [CommRing R] (ρ : ℂ → R →+* ℂ), (∀ a, MeromorphicAt (fun s => ρ s a) 0) → ∃ ρ', G.ThetaRelationEmbedding ρ 1 ρ'

def valuation_bound_condition_1 : Prop := ∀ (G : PuncturedGermField) (R X : Type) [CommRing R] (ρ : X → R →+* ℂ) (σ : ℂ → X) (N len : ℕ) ρ'
  (w : Fin len → R), 0 < N → G.ThetaRelationEmbedding (ρ ∘ σ) N ρ' → (∃ l, ρ' (w l) ≠ 0) →
    ∃ n, valuation_subring_family_level_condition G.O G.s (ρ' ∘ w) n ∧ complex_pullback_growth_condition σ (weighted_norm_mul_le ρ w) (n / N)

def meromorphic_valuation_condition_3 : Prop := ∀ (G : PuncturedGermField) (L : Type) [Field L] [Algebra G.K L], FiniteDimensional G.K L →
  ∃ N > 0, ∃ τ : L →+* G.K, G.SubobjectReindexing N (τ ∘ algebraMap G.K L)

def meromorphic_valuation_condition_2 : Prop := ∀ (G : PuncturedGermField) (S : Subalgebra ℚ G.K), S.FG → ∃ r > (0 : ℝ), ∃ e : ℂ → S →+* ℂ, ∀ a,
  DifferentiableOn ℂ (fun s => e s a) (ball 0 r \ {0}) ∧ G.ι a = (fun s => e s a : ℂ → ℂ) ∧
    ∀ h : a.1 ∈ G.O, DifferentiableOn ℂ (Function.update (fun s => e s a) 0 (G.ev ⟨a, h⟩)) (ball 0 r)

def valuation_comparison_condition_38 : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C D : FixedPairDecomposition K g) (μ : Kˣ) Φ, 0 < g → C.OrderedFamilyIso D μ Φ →
  D.f (2 * g) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∃ T : Finset K, ∀ (S : Type) [CommRing S] (ρ : S →+* K)
    (C₀ D₀ : FixedPairDecomposition S g) (μ₀ : Sˣ), Function.Injective ρ → ↑T ⊆ range ρ → IsUnit (small g : S) → C₀.theta_value_entry_nonvanishing → D₀.theta_value_entry_nonvanishing →
      C₀.map ρ = C → D₀.map ρ = D → ρ μ₀ = μ → ∃ Φ₀, C₀.OrderedFamilyIso D₀ μ₀ Φ₀

def meromorphic_valuation_condition : Prop := ∀ (G : PuncturedGermField) (g N : ℕ) (e : ℤ) (R : Type) [CommRing R] [Algebra ℚ R] [Algebra.FiniteType ℚ R]
  (C : FixedPairDecomposition R g) (ρ : ℂ → R →+* ℂ) ρ' (D : FixedPairDecomposition G.O g) Φ, 0 < g → 0 < N → C.theta_value_entry_nonvanishing → G.ThetaRelationEmbedding ρ N ρ' → D.theta_value_entry_nonvanishing → D.RelatedMatrixImages →
  (C.map ρ').OrderedFamilyIso (D.map G.O.subtype) (G.s ^ e) Φ → ∃ C', IntegralProjectiveFamily (fun s => C.map (ρ s)) N e C' ∧ C' 0 = D.map G.ev

def meromorphic_valuation_condition_1 : Prop := ∀ g > 0, (∀ (R R' ι : Type) [CommRing R] [CommRing R'] (ρ : R →+* R') (C : FixedPairDecomposition R g)
    (C' : ι → FixedPairDecomposition R g), IsUnit (small g : R) → C.theta_value_entry_nonvanishing → C.pair_decomposition_compatibility C' → (C.map ρ).pair_decomposition_compatibility fun a => (C' a).map ρ) ∧
  ∀ (G : PuncturedGermField) (C : FixedPairDecomposition G.K g), C.theta_value_entry_nonvanishing → ∃ N > 0, ∃ (τ : G.K →+* G.K) (r : ℕ) (C' : Fin r → FixedPairDecomposition G.K g),
    G.SubobjectReindexing N τ ∧ (C.map τ).pair_decomposition_compatibility C'

def fixed_pair_reduction_property (P : ∀ {g r : ℕ} {K : Type} [Field K] (Q : System), (Fin Q.N → ℕ × ℤ) → FixedPairDecomposition K g → (Fin r → FixedPairDecomposition K g) →
    Prop) : Prop := ∀ g S₀ Q co cell, 0 < g → Isw_100 g S₀ Q co cell → ∀ (K : Type) [Field K] [CharZero K] (r : ℕ)
  (C : FixedPairDecomposition K g) (C' : Fin r → FixedPairDecomposition K g), C.IsForm_1 S₀ → Q.DifferentialGenericPoint (C.exists_embedding_tensor_retraction co) → C.pair_decomposition_compatibility C' → P Q co C C'

def DifferentialExactness : Prop := fixed_pair_reduction_property fun {g r _} _ Q co C C' => Q.finite_lattice_configuration (C.exists_embedding_tensor_retraction co) ∧ 0 < r ∧
  Prod.snd '' Q.filtered_piece_le_homogeneous_image (C.exists_embedding_tensor_retraction co) = range (fun a => (C' a).exists_embedding_tensor_retraction co) ∧ ∀ a, ∃ p ∈ standard_monomials g, (C' a).c p.1 p.2 ≠ 0

def Pol_100 : Prop := fixed_pair_reduction_property fun {g _ K} _ Q co C C' => ∀ (O : ValuationSubring K) (s : Kˣ), O.valuation s < 1 →
  (∀ a j w, (C' a).c j w ≠ 0 → ∃ n : ℤ, O.valuation ((C' a).c j w) = O.valuation (s ^ n : Kˣ) ^ small g) → ∃ e : ℤ,
    (∀ j : ℤ, Q.rooted_direction_relation (C.exists_embedding_tensor_retraction co) O (s ^ j : Kˣ) ↔ -e ≤ j) ∧
    (∃ a, ∀ p ∈ standard_monomials g, ((s ^ e : Kˣ) : K) ^ p.2 * (C' a).c p.1 p.2 ∈ O) ∧
    ∀ a, ∃ p ∈ standard_monomials g, 1 ≤ O.valuation (((s ^ e : Kˣ) : K) ^ p.2 * (C' a).c p.1 p.2)

def meromorphic_order_condition : Prop := fixed_pair_reduction_property fun {g _ K} _ Q co C C' => ∀ (O : ValuationSubring K) (ev : O →+* ℂ) (μ : Kˣ),
  LocallyScaledValuation O ev → (∃ a, ∀ p ∈ standard_monomials g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∈ O) →
  (∀ a, ∃ p ∈ standard_monomials g, 1 ≤ O.valuation ((μ : K) ^ p.2 * (C' a).c p.1 p.2)) → ∃ (D : FixedPairDecomposition O g) (Φ : _), D.theta_value_entry_nonvanishing ∧
    D.RelatedMatrixImages ∧ C.OrderedFamilyIso (D.map O.subtype) μ Φ ∧ ¬(D.map ev).CoprimeTripleSequence ∧
    (μ = 1 → IsIntegrallyClosed (D.map ev).ring → Q.Num_100 (C.exists_embedding_tensor_retraction co) O)

def meromorphic_reduction_condition : Prop := fixed_pair_reduction_property fun {g _ K} _ Q co C _ => ∀ (O : ValuationSubring K) (ev : O →+* ℂ), LocallyScaledValuation O ev →
  Q.Num_100 (C.exists_embedding_tensor_retraction co) O → ∃ (D : FixedPairDecomposition O g) (Φ : _), D.theta_value_entry_nonvanishing ∧ D.RelatedMatrixImages ∧ C.OrderedFamilyIso (D.map O.subtype) 1 Φ ∧
    IsIntegrallyClosed (D.map ev).ring

end w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel

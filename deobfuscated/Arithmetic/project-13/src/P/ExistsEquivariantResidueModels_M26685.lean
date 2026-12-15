import P.WeightedResidueSubobject_M74154
import P.AdmissibleScale_M54950

noncomputable section
namespace w_arith.AllDegreesForm_1
open scoped NNReal BigOperators
open Ari_102 Ari_102.number_field_zeta_condition NumberField w_arith.E w_arith.E.PrimeListAlgorithms
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

def exists_equivariant_residue_models : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), 0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → PrimeLocalAnalysis.specialize_at_vanishing_parameter η l ≤ PrimeLocalAnalysis.lo η l') → 7 ≤ p →
    ∃ 𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ, (𝒥.normalized_moment_condition_1 ∧ normalized_moment_condition_2 𝒥) ∧ ∀ l : Λ, ∃ S : PrimeLocalAnalysis.EquivariantResidueModel W n l η,
      E.PrimePowerResidues.residue_model_condition_1 S ∧ ∀ (j : Fin n) E, siegel_uniformization_1 E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.exi_102 (S.T.G (j + 1) E)

def exists_prime_cutoff_with_exact_fibre_bounds : Prop :=
  ∀ {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n → 10 ^ 6 * ((mem_sup_multiples_iff 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ (E.PrimeResidueEstimates.residue_index n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
    (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : ThresholdIndexedPath d n, FiniteScaleParameters S (E.PrimeResidueEstimates.residue_index n) J t ∧ ContainsSpecialLinear_1 n (E.PrimeResidueEstimates.residue_index n) (E.PrimeResidueEstimates.residue_index n * 530) S.c₀ J t ∧
      S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧
      ∃ ξ : ∀ P : Nat.Primes, local_measure_index (p := P) (A.res P) n, ∀ P ∈ S.W, ExactFibreBounds (S.ζ' P) (ξ P) S.κ' S.lam

def number_field_prime_condition_46 : Prop := exists_equivariant_residue_models → exists_prime_cutoff_with_exact_fibre_bounds

end w_arith.AllDegreesForm_1

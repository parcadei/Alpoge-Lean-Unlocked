import P.AdmissibleScale_M54950
import P.WittCoordinateLift_M64596
import P.ExistsCoordinateRepresentatives_M73812
import P.IntegralDifferentialBasis_M38895

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.number_field_zeta_condition NumberField w_arith.E w_arith.E.PrimeListAlgorithms
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

section Values
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} (ξ : local_measure_index W n) (Z : A → characteristic_locus → ZMod (p ^ n)) (w : G.NormalizedWeightCoordinates dep → A → witt_vector_ring p) (σ : ℝ)
def weighted_residue_subobject (x : G.WeightedResidueData dep (ι → witt_vector_ring p)) : W.M.Sub Unit :=
  (ξ Z (Matrix.of (G.exists_fraction_of_adjoin_eq dep x.y w)) (G.wt dep x.s x.t)).step (x.β * σ)
def lattice_pair_element (s : RationalUltrascale) {V : Type} (y : V → ι → witt_vector_ring p) (x : BoundedLatticePairs (SevenIndexConstraint ι V)) : W.M.Sub Unit :=
  (x.is_homogeneous_bind_bihomogeneous fun a => G.RationalUltrascale.S dep s (G.map_weierstrass_point y a)).eval (weighted_residue_subobject ξ Z w σ)
def ultrascale_value (s : RationalUltrascale) : ℝ :=
  Con_101.rel ((G.RationalUltrascale.M dep s (V := ι → witt_vector_ring p)).eval (weighted_residue_subobject ξ Z w σ))
    ((G.RationalUltrascale.Pol_101 dep s (V := ι → witt_vector_ring p)).eval (weighted_residue_subobject ξ Z w σ))
end Values

def prime_degree_bound_condition (D : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : RationalUltrascale, s.A ≤ D k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ D k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (ζ : IndependentSum W n) (ξ : local_measure_index W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n)) (w : G.NormalizedWeightCoordinates dep → A → witt_vector_ring p) {V : Type}
      (y : V → ι → witt_vector_ring p), ExactFibreBounds ζ ξ (σ ^ 2) l → siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis (Matrix.of w) → D k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ D k * ultrascale_value ξ Z w σ s ∧ ∀ x x' : BoundedLatticePairs (SevenIndexConstraint ι V), x.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) → x'.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) →
        matrix_list_prod_bound x + matrix_list_prod_bound x' ≤ k →
        |Con_101.rel (lattice_pair_element ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (lattice_pair_element ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          ultrascale_value ξ Z w σ s * lattice_pair_comparison p dep (s.N * σ) y x x'| ≤ 1 / k * ultrascale_value ξ Z w σ s

def rational_scale_height_condition (F : Type) [Field F] [NumberField F] (T : FiniteVariableData) (s : RationalUltrascale) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → log_residue_norm M ≤ m * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmissibleVertexLabels T Q J q M y e →
    ∃ L : ValuedLatticeRealization T s m (fun v l => log_residue_norm (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : PrimeLocalAnalysis.prime_measure_space_2 p) (ζ : IndependentSum W T.n) (ξ : local_measure_index W T.n) (σ : ℝ)
        (l : ℝ≥0) (τ : 𝓞 F →+* witt_vector_ring p) (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Z : A → characteristic_locus → ZMod (p ^ T.n))
        (w : G.NormalizedWeightCoordinates T.dep → A → witt_vector_ring p), p ≠ q ∧ IsUnit (τ M) ∧ ExactFibreBounds ζ ξ (σ ^ 2) l ∧ siegel_uniformization_1 (fun ω α => Z α ω) ∧
        IntegralDifferentialBasis (Matrix.of w) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
        ∀ y' : T.V → T.ι → witt_vector_ring p, (∀ v l, (q : witt_vector_ring p) ^ e v l * y' v l = τ (y v l)) →
          ∀ x ∈ differential_membership_iff T s, |Con_101.val (x.eval L.val) -
            Con_101.val ((x.map (G.WeightedResidueData.map fun v : WittCoordinateLift T => y' v.1)).eval (weighted_residue_subobject ξ Z w σ))| ≤
              matrix_list_prod_bound x * (1 / (1200 * (m : ℝ) ^ 6))

def prime_bound_condition (P : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : FiniteVariableData) (s : RationalUltrascale) (m : ℕ) (J : ℝ), CubicSplittingHeightData T s m → finite_variable_condition T →
    recursive_complexity_bound (P m) F ≤ J → rational_scale_height_condition F T s m (P m) J

def finite_log_bound_2 : Prop := ∀ D P : ℕ → ℕ, prime_degree_bound_condition D → prime_bound_condition P → parameter_bound_of_recursive_complexity (constantM_1 D P)

open Classical in
def prime_field_condition_17 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), 0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → PrimeLocalAnalysis.specialize_at_vanishing_parameter η l ≤ PrimeLocalAnalysis.lo η l') → 7 ≤ p →
    ∃ 𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ, (𝒥.normalized_moment_condition_1 ∧ normalized_moment_condition_2 𝒥) ∧ ∀ l : Λ, ∃ S : PrimeLocalAnalysis.EquivariantResidueModel W n l η,
      E.PrimePowerResidues.residue_model_condition_1 S ∧ ∀ (j : Fin n) E, siegel_uniformization_1 E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.exi_102 (S.T.G (j + 1) E)

def number_field_prime_condition_75 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n → 10 ^ 6 * ((mem_sup_multiples_iff 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ (E.PrimeResidueEstimates.residue_index n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
    (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : ThresholdIndexedPath d n, FiniteScaleParameters S (E.PrimeResidueEstimates.residue_index n) J t ∧ ContainsSpecialLinear_1 n (E.PrimeResidueEstimates.residue_index n) (E.PrimeResidueEstimates.residue_index n * 530) S.c₀ J t ∧
      S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧
      ∃ ξ : ∀ P : Nat.Primes, local_measure_index (p := P) (A.res P) n, ∀ P ∈ S.W, ExactFibreBounds (S.ζ' P) (ξ P) S.κ' S.lam

def number_field_prime_of_prime_field_condition : Prop := prime_field_condition_17 → number_field_prime_condition_75

end w_arith.AllDegreesForm_1

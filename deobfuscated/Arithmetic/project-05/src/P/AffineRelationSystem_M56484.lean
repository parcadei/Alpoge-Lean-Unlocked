module
public import P.ExistsBoundedIntEvalNeZero_M71008
public import P.MatrixListProdBound_M52671
public import P.DisjointAverageNormDistBounds_M58801

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

def derivation_finset_prod (x : ℤ) : ℝ := Real.log (max 1 |(x : ℝ)|)

inductive SevenIndexConstraint (ι V : Type)
  | t (z : V) (T : Finset ι) (θ : ℝ)
  | c (ω : ι → ℝ≥0) (γ : ℝ)
namespace SevenIndexConstraint
variable {ι V : Type}
def AffineRelationSystem (k : ℕ) : SevenIndexConstraint ι V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ k
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ k
def GeneratedFunctionAlgebra (A : Set V) : SevenIndexConstraint ι V → Prop
  | .t z _ _ => z ∈ A
  | .c _ _ => True
end SevenIndexConstraint

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def constraint_submodule_1 : SevenIndexConstraint ι V → Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (height_parameter_space p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N)
  | .t z T θ => exists_bounded_integral_polynomial p dep _ N (weight_filtration_submodule dep _ (integer_witt_lift p _ (y z)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ * N))
  | .c ω γ => exists_bounded_integral_polynomial p dep _ N (weight_filtration p dep _ (fun l => (ω l : ℝ)) (γ * N))
def bounded_complexity_of_uniform_implication (x x' : BoundedLatticePairs (SevenIndexConstraint ι V)) : ℝ :=
  subspace_distance_3 (x.eval (constraint_submodule_1 p dep N y)) (x'.eval (constraint_submodule_1 p dep N y)) / Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (height_parameter_space p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N)
end

structure Pad_200 (ι V : Type) where
  ϖ : ι
  g : ℝ
  P : BoundedLatticePairs (SevenIndexConstraint ι V)
structure WeightedFiniteSupport (ι V : Type) where
  z : V
  T : Finset ι
  θ : ℝ
  ω : ι → ℝ≥0
  γ : ℝ
  pl : List (Pad_200 ι V)
def WeightedFiniteSupport.S {ι V : Type} (r : WeightedFiniteSupport ι V) : BoundedLatticePairs (SevenIndexConstraint ι V) := .atom (.t r.z r.T r.θ)
def WeightedFiniteSupport.K {ι V : Type} (o : V) (r : WeightedFiniteSupport ι V) : BoundedLatticePairs (SevenIndexConstraint ι V) :=
  .fold_lattice_pairs (.atom (.c r.ω r.γ)) (r.pl.map fun f => f.P ⊓ .atom (.t o {f.ϖ} (f.g + r.θ)))

structure FiniteVariableData : Type 1 where
  ι : Type
  V : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  k : ℕ
  n : ℕ
  dep : ι → ℕ
  τ : ι → ℝ≥0
  o : V
  small : Set V
  rules : List (WeightedFiniteSupport ι V)
attribute [instance] FiniteVariableData.fin FiniteVariableData.dec
namespace FiniteVariableData
variable (T : FiniteVariableData)
structure AdmissibleHeightParameters : Prop where
  card : Fintype.card T.ι ≤ T.k ∧ T.n ≤ T.k ∧ 0 < T.k
  ne : Nonempty T.ι
  dep : ∀ l, 0 < T.dep l ∧ T.dep l ≤ T.n
  tau : ∀ l, 2 / (T.k : ℝ) ≤ T.τ l ∧ (T.τ l : ℝ) ≤ 2 - 1 / T.k
  zero : T.o ∈ T.small
  size : (T.rules.map fun r => Pri_101.prime_power_bound_condition.matrix_list_prod_bound (r.K T.o)).sum ≤ T.k
  rule : ∀ r ∈ T.rules, r.S.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem T.k) ∧ (r.K T.o).box_parametrization_principle (fun a => a.AffineRelationSystem T.k ∧ a.GeneratedFunctionAlgebra T.small) ∧
    ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g
def prime_coordinate_estimate_2 (p : ℕ) [Fact p.Prime] (N : ℝ) (y : T.V → T.ι → ℤ) (dp : T.V → T.ι → ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * bounded_complexity_of_uniform_implication p T.dep N y r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (bounded_complexity_of_uniform_implication p T.dep N y r.S f.P + bounded_complexity_of_uniform_implication p T.dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k
structure Val (Q : ℕ) (J : ℝ) (y : T.V → T.ι → ℤ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, derivation_finset_prod (y v l) ≤ (T.τ l - 1 / T.k) * J
  small : ∀ v ∈ T.small, ∀ l, Q * derivation_finset_prod (y v l) ≤ J
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  height_data_reindex : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ J / T.k ≤ derivation_finset_prod (y r.z f.ϖ) ∧
          2 * derivation_finset_prod (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def PolynomialTraceRealization (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ y, T.Val Q J y → ∀ M : ℤ, M ≠ 0 → derivation_finset_prod M ≤ T.k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      T.prime_coordinate_estimate_2 p N y fun v l => derivation_finset_prod (y v l) / J
end FiniteVariableData
def exists_polynomial_trace_realization_2 : Prop := ∀ T : FiniteVariableData, T.AdmissibleHeightParameters → ∃ J₀ Q : ℕ, T.PolynomialTraceRealization J₀ Q
def number_field_polynomial_condition_10 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ ∀ T : FiniteVariableData, T.AdmissibleHeightParameters → T.PolynomialTraceRealization (F T.k) (F T.k)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n k : ℕ)
def associated_submodule_2 (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) : Submodule K (Pol_101 K fun _ : ι => n) :=
  (weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 1 ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap
def null (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → Pol_101 K fun _ : ι => n) :
    ℕ → Submodule K (Pol_101 K fun _ : ι => n)
  | 0 => ⊥
  | j + 1 => null r τ γ U j ⊔ weight_filtration_1 p _ K 1 k ⊓ weight_filtration_1 p _ K τ (γ j) ⊓
      ⨅ f, (Submodule.span K {U j f} ⊔ associated_submodule_2 p K n k r ⊔ null r τ γ U j) * weight_filtration_1 p _ K 1 k
end
def has_negligible_height {ι : Type} (k Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) : Prop := F.totalDegree ≤ k ∧ ∀ a, Q * derivation_finset_prod (F.coeff a) ≤ J

def DifferentialHypotheses (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, derivation_finset_prod (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ i, has_negligible_height k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, has_negligible_height k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        derivation_finset_prod (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (derivation_finset_prod (eval z (u j f)) / J)) →
    M ≠ 0 → derivation_finset_prod M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (fun i => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ i)) τ γ
        (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) F = 0

open NumberField in
def uniform_parameter_bounds (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ derivation_finset_prod (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (derivation_finset_prod (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → derivation_finset_prod M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2)) 
          (fun l => exists_universal_support_polynomial p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, disjoint_average_norm_dist_bounds p _ _ (X (u j, i))) ^ g j) s,
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end w_arith

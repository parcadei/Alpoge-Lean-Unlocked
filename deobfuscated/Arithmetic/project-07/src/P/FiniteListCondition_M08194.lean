import P.Core_M02966
import P.PrimeComputability_M57821

noncomputable section
namespace w_arith.E.PrimeListAlgorithms
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

def finite_list_growth_bound (F : ℕ → ℕ) : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (m : ℕ), T.AdmissibleHeightParameters → (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → ultrascale_prime_bound T s m (F m) J
def finite_list_selection_condition : Prop := ∀ F : ℕ → ℕ, finite_list_growth_bound F → w_arith.E.packing_function_condition_1 F

def finite_list_condition : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (m : ℕ), CubicSplittingHeightData T s m → ∀ (b : Bool) (x : BoundedLatticePairs (w_arith.SevenIndexConstraint T.ι T.V)),
  matrix_list_prod_bound (up T s b x) ≤ 7 * m ^ 2 * matrix_list_prod_bound x
def list_support_condition_1 : Prop := ∀ (T : w_arith.FiniteVariableData), T.AdmissibleHeightParameters → ∀ r ∈ T.rules,
  matrix_list_prod_bound (r.K T.o) = 1 + (r.pl.map fun f => matrix_list_prod_bound f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.box_parametrization_principle (fun a => a.AffineRelationSystem T.k ∧ a.GeneratedFunctionAlgebra T.small) ∧
    (w_arith.SevenIndexConstraint.t T.o {f.ϖ} (f.g + r.θ) : w_arith.SevenIndexConstraint T.ι T.V).AffineRelationSystem T.k

def finite_list_hypothesis : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (m : ℕ), CubicSplittingHeightData T s m →
  (G.RationalUltrascale.M T.dep s : BoundedLatticePairs (EtaleSolution T)).box_parametrization_principle (fun a => EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.FunctionFieldFrameBounds T a) ∧
  (G.RationalUltrascale.Pol_101 T.dep s : BoundedLatticePairs (EtaleSolution T)).box_parametrization_principle (fun a => EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.FunctionFieldFrameBounds T a)
def finite_enumeration_condition : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (m : ℕ), CubicSplittingHeightData T s m → ∀ x : BoundedLatticePairs (w_arith.SevenIndexConstraint T.ι T.V),
  x.box_parametrization_principle (fun a => a.AffineRelationSystem T.k ∧ a.GeneratedFunctionAlgebra T.small) → (up T s false x).box_parametrization_principle (fun a => EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.solution_matches_option T none a)
def list_partition_condition : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (m : ℕ), CubicSplittingHeightData T s m → ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ),
  (w_arith.SevenIndexConstraint.t z U θ : w_arith.SevenIndexConstraint T.ι T.V).AffineRelationSystem T.k →
  (up T s true (.atom (.t z U θ))).box_parametrization_principle (fun a => EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.solution_matches_option T (some z) a)
def finite_list_condition_3 : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) {𝔏 : Type} [Lattice 𝔏] (val : EtaleSolution T → 𝔏) (b : Bool)
  (x : BoundedLatticePairs (w_arith.SevenIndexConstraint T.ι T.V)), (up T s b x).eval val ≤ (G.RationalUltrascale.M T.dep s : BoundedLatticePairs (EtaleSolution T)).eval val
def finite_list_reduction : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) {𝔏 : Type} [Lattice 𝔏] (val : EtaleSolution T → 𝔏) (β : G.FilteredNilpotentGenerators T.dep),
  (G.RationalUltrascale.M T.dep s : BoundedLatticePairs (EtaleSolution T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩

def lifted_relation_eval_bounds : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) {𝔏 : Type} [Lattice 𝔏] (val : EtaleSolution T → 𝔏) (r : w_arith.WeightedFiniteSupport T.ι T.V),
  (up T s false (.atom (.c r.ω r.γ))).eval val ≤ (up T s false (r.K T.o)).eval val ∧
  ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓ (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val ≤
    (up T s false (r.K T.o)).eval val

def list_cover_condition : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : ValuedLatticeRealization T s m dp w ε) (v : Option T.V) (x : BoundedLatticePairs (EtaleSolution T)), x.box_parametrization_principle (fun a => EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.solution_matches_option T v a) → matrix_list_prod_bound x ≤ w →
  -((3 * (matrix_list_prod_bound x : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val)
def finite_enumeration_condition_1 : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : ValuedLatticeRealization T s m dp w ε), 0 ≤ ε → ∀ (v : Option T.V) (x x' : BoundedLatticePairs (EtaleSolution T)),
  x.box_parametrization_principle (fun a => EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.solution_matches_option T v a) → x'.box_parametrization_principle (fun a => EtaleSolution.AffineRelationSystem T m a ∧ EtaleSolution.solution_matches_option T v a) → matrix_list_prod_bound x + matrix_list_prod_bound x' ≤ w →
  L.io (x.eval L.val) (x'.eval L.val) ≤ 3 * w * ε
def finite_list_cover_condition : Prop := list_cover_condition → finite_enumeration_condition_1

def finite_list_comparison : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : ValuedLatticeRealization T s m dp w ε), CubicSplittingHeightData T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.reindex_sigma_of_admissible r f (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) (L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w * ε
def finite_list_extension_condition : Prop := finite_enumeration_condition_1 → finite_list_hypothesis → list_partition_condition → finite_enumeration_condition → finite_list_condition → list_support_condition_1 → list_computability_condition_2 → finite_list_comparison
def lattice_rule_evaluation_bound : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : ValuedLatticeRealization T s m dp w ε), CubicSplittingHeightData T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.reindex_sigma_of_admissible r f (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    dp r.z f.ϖ * (f.g * s.N) * (Con_101.rel (L.ev T true r.S) (L.ev T false f.P) +
      Con_101.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε
def finite_list_condition_of_partition_and_support : Prop := finite_enumeration_condition_1 → finite_list_comparison → finite_enumeration_condition → list_partition_condition → finite_list_condition → list_support_condition_1 → list_computability_condition_2 → lifted_relation_eval_bounds → lattice_rule_evaluation_bound
def list_support_condition : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : ValuedLatticeRealization T s m dp w ε), CubicSplittingHeightData T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules,
  ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * Con_101.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (Con_101.rel (L.ev T true r.S) (L.ev T false f.P) +
      Con_101.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum + 14 * (m : ℝ) * (w : ℝ) * ε / s.N
def finite_list_condition_1 : Prop := lattice_rule_evaluation_bound → list_cover_condition → finite_enumeration_condition → list_partition_condition → finite_list_condition → finite_list_condition_3 → finite_list_reduction → list_support_condition_1 → list_computability_condition_2 → lifted_relation_eval_bounds → list_support_condition

def list_membership_condition : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p)
  (ζ : number_field_zeta_condition.IndependentSum W T.n) (σ : ℝ) (E : G.NormalizedWeightCoordinates T.dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ),
  (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) → ∀ (b : Bool) (x : BoundedLatticePairs (w_arith.SevenIndexConstraint T.ι T.V)),
  G.residue_weighted_subobject s ζ E σ y' x =
    ((up T s b x).map (G.WeightedResidueData.map fun v : WittCoordinateLift T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))).eval (G.independent_residue_weight ζ E σ)
def finite_list_uniform_bound : Prop := ∀ (T : w_arith.FiniteVariableData) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
  (p : ℕ) (y' : T.V → T.ι → ℤ), T.AdmissibleHeightParameters → w_arith.E.AdmissibleExponentData T Q J q y e →
  (∀ v, w_arith.E.weighted_congruence_relation q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0
def list_selection_condition_1 : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (m : ℕ), CubicSplittingHeightData T s m →
  (∀ x ∈ differential_membership_iff T s, x.box_parametrization_principle (EtaleSolution.AffineRelationSystem T m) ∧ matrix_list_prod_bound x ≤ 35 * m ^ 3) ∧ ((differential_membership_iff T s).map matrix_list_prod_bound).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, up T s true r.S ∈ differential_membership_iff T s ∧ (up T s true r.S ⊓ up T s false (r.K T.o)) ∈ differential_membership_iff T s ∧
    ∀ f ∈ r.pl, (up T s true r.S ⊓ up T s false f.P) ∈ differential_membership_iff T s ∧
      (up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ differential_membership_iff T s
def finset_list_condition : Prop := finite_list_condition → finite_enumeration_condition → list_partition_condition → list_support_condition_1 → list_computability_condition_2 → list_selection_condition_1

def finite_list_bound : Prop := ∀ {L₁ L₂ : Type} [Lattice L₁] [Con_101 L₁] [Lattice L₂] [Con_101 L₂] (a b : L₁) (a' b' : L₂)
  (α β : ℝ), |Con_101.val a - Con_101.val a'| ≤ α → |Con_101.val (a ⊓ b) - Con_101.val (a' ⊓ b')| ≤ β →
  |Con_101.rel a b - Con_101.rel a' b'| ≤ α + β
def list_enumeration_condition : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : ValuedLatticeRealization T s m dp w ε), CubicSplittingHeightData T s m → 0 ≤ ε → 35 * m ^ 3 ≤ w →
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (ζ : number_field_zeta_condition.IndependentSum W T.n) (σ : ℝ)
    (E : G.NormalizedWeightCoordinates T.dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ),
  (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) →
  L.local_prime_weight_3 T (differential_membership_iff T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))) → ∀ r ∈ T.rules,
  |Con_101.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
      Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' (r.K T.o))| ≤ 2 * (w * ε) ∧
  ∀ f ∈ r.pl, |Con_101.rel (L.ev T true r.S) (L.ev T false f.P) -
      Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' f.P)| ≤ 2 * (w * ε) ∧
    |Con_101.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
      Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε)
def list_enumeration_of_selection_and_bound_1 : Prop := list_membership_condition → list_selection_condition_1 → finite_list_bound → list_enumeration_condition
def finite_list_bound_1 : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R R' e δ : ℝ),
  0 ≤ δ → (∀ f ∈ pl, 0 ≤ c f) → |R - R'| ≤ δ → (∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * R' ≤ (pl.map fun f => c f * (a' f + b' f)).sum + (e + (|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * δ)
def list_selection_condition : Prop := ∀ (k m : ℕ) (C γ finite_sequence_average : ℝ), 1 ≤ k → k ≤ m → 1 ≤ (m : ℝ) * finite_sequence_average → 0 ≤ C → C ≤ k * k → 0 ≤ γ → γ ≤ k →
  14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / finite_sequence_average +
    (|C - γ| + 2 * C) * (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) ≤ 1 / (m : ℝ)

end w_arith.E.PrimeListAlgorithms

import P.ConstantH_M44363

noncomputable section
namespace w_arith.E.PrimeListAlgorithms
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

variable (T : w_arith.FiniteVariableData)

def WittCoordinateLift : Type := T.V × Bool
instance : Zero (WittCoordinateLift T) := ⟨(T.o, false)⟩
abbrev EtaleSolution : Type := G.WeightedResidueData T.dep (WittCoordinateLift T)
def EtaleSolution.AffineRelationSystem (m : ℕ) (a : EtaleSolution T) : Prop := (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
  |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)
def EtaleSolution.FunctionFieldFrameBounds (a : EtaleSolution T) : Prop := a.y = 0 ∧ a.s ≤ a.t
def EtaleSolution.solution_matches_option : Option T.V → EtaleSolution T → Prop
  | some z, a => a.y = (z, true) ∨ EtaleSolution.FunctionFieldFrameBounds T a
  | none, a => a.y.2 = false
def up (s : RationalUltrascale) (b : Bool) (x : BoundedLatticePairs (w_arith.SevenIndexConstraint T.ι T.V)) : BoundedLatticePairs (EtaleSolution T) :=
  x.is_homogeneous_bind_bihomogeneous fun a => G.RationalUltrascale.S T.dep s (G.map_weierstrass_point (fun v => ((v, b) : WittCoordinateLift T)) a)

structure ValuedLatticeRealization (s : RationalUltrascale) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  𝔏 : Type
  [rk : CompleteValuedLattice 𝔏]
  val : EtaleSolution T → 𝔏
  Ψ : Option T.V → 𝔏 → ℝ
  io : 𝔏 → 𝔏 → ℝ
  reindex_sigma_of_admissible : w_arith.WeightedFiniteSupport T.ι T.V → w_arith.Pad_200 T.ι T.V → 𝔏 → 𝔏 → ℝ
  pairing_eval_nonneg : ∀ x x' : BoundedLatticePairs (EtaleSolution T), 0 ≤ io (x.eval val) (x'.eval val)
  reindexed_sum_le_depth_mul_rel : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S', reindex_sigma_of_admissible r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * Con_101.rel S S'
  reindexed_sum_triangle : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'', reindex_sigma_of_admissible r f S S'' ≤ reindex_sigma_of_admissible r f S S' + reindex_sigma_of_admissible r f S' S''
  sup_le_add : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : BoundedLatticePairs (EtaleSolution T)) S, reindex_sigma_of_admissible r f (x.eval val ⊔ x'.eval val) S ≤
    reindex_sigma_of_admissible r f (x.eval val) S + reindex_sigma_of_admissible r f (x'.eval val) S + io (x.eval val) (x'.eval val)
  inf_le_add : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : BoundedLatticePairs (EtaleSolution T)) S, reindex_sigma_of_admissible r f S (x.eval val ⊓ x'.eval val) ≤
    reindex_sigma_of_admissible r f S (x.eval val) + reindex_sigma_of_admissible r f S (x'.eval val) + io (x.eval val) (x'.eval val)
  top : ∀ v (x : BoundedLatticePairs (EtaleSolution T)), x.box_parametrization_principle (EtaleSolution.AffineRelationSystem T m) → matrix_list_prod_bound x ≤ w → Ψ v (x.eval val) ≤ ε
  configuration_mem_of_cases : ∀ v (x x' : BoundedLatticePairs (EtaleSolution T)), Ψ v (x.eval val) + Ψ v (x'.eval val) + io (x.eval val) (x'.eval val) ≤
    Ψ v (x.eval val ⊔ x'.eval val) + Ψ v (x.eval val ⊓ x'.eval val) + ε
  eq_zero_of_mem_kernel : ∀ v a, EtaleSolution.AffineRelationSystem T m a → EtaleSolution.solution_matches_option T v a → -ε ≤ Ψ v (val a)
  con : ∀ r ∈ T.rules, ∀ f ∈ r.pl, reindex_sigma_of_admissible r f (val (G.RationalUltrascale.mab_100 T.dep s ((r.z, true) : WittCoordinateLift T) {f.ϖ} r.θ))
    (val (G.RationalUltrascale.mab_100 T.dep s (0 : WittCoordinateLift T) {f.ϖ} (f.g + r.θ))) ≤ ε
  bound_le_norm_mul_pow : ∀ r ∈ T.rules, ∀ x x' : BoundedLatticePairs (EtaleSolution T), x.box_parametrization_principle (EtaleSolution.AffineRelationSystem T m) → x'.box_parametrization_principle (EtaleSolution.AffineRelationSystem T m) → x.box_parametrization_principle (EtaleSolution.solution_matches_option T (some r.z)) →
    x'.box_parametrization_principle (EtaleSolution.solution_matches_option T none) → matrix_list_prod_bound x + matrix_list_prod_bound x' ≤ w →
    (∀ β, x.eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval val ⊔ x'.eval val) ⊓ val (G.RationalUltrascale.mat_100 T.dep s r.ω r.γ) ≤ x'.eval val →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) * Con_101.rel (x.eval val) (x'.eval val) ≤
      (r.pl.map fun f => reindex_sigma_of_admissible r f (x.eval val) (x'.eval val)).sum - Ψ (some r.z) (x.eval val) - Ψ none (x'.eval val) + ε
attribute [instance] ValuedLatticeRealization.rk

def ValuedLatticeRealization.local_prime_weight_3 {s : RationalUltrascale} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : ValuedLatticeRealization T s m dp w ε)
    (𝒲 : List (BoundedLatticePairs (EtaleSolution T))) {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeLocalAnalysis.prime_measure_space_2 p} (ζ : number_field_zeta_condition.IndependentSum W T.n) (σ : ℝ) (E : G.NormalizedWeightCoordinates T.dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ T.n))
    (pri_110 : T.V → T.ι → ZMod (p ^ T.n)) : Prop :=
  ∀ x ∈ 𝒲, |Con_101.val (x.eval L.val) -
    Con_101.val ((x.map (G.WeightedResidueData.map fun v : WittCoordinateLift T => pri_110 v.1)).eval (G.independent_residue_weight ζ E σ))| ≤ matrix_list_prod_bound x * ε

def differential_membership_iff (s : RationalUltrascale) : List (BoundedLatticePairs (EtaleSolution T)) := T.rules.flatMap fun r =>
  up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]

def ultrascale_prime_bound (s : RationalUltrascale) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → w_arith.derivation_finset_prod M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, w_arith.E.AdmissibleExponentData T Q J q y e →
    ∃ L : ValuedLatticeRealization T s m (fun v l => w_arith.derivation_finset_prod (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : PrimeLocalAnalysis.prime_measure_space_2 p) (ζ : number_field_zeta_condition.IndependentSum W T.n) (σ : ℝ)
          (E : G.NormalizedWeightCoordinates T.dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ Pri_101.BlockNormalForm ζ (σ ^ 2) ∧
          PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, w_arith.E.weighted_congruence_relation q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.local_prime_weight_3 T (differential_membership_iff T s) ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {T}
structure CubicSplittingHeightData (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (m : ℕ) : Prop where
  wf : T.AdmissibleHeightParameters
  tau : ∀ l, T.τ l ≤ 1
  k : T.k ≤ m
  A : s.A ≤ m
  e : s.ε ≤ 1
  N : s.N ≤ 1
  index_mem : 1 ≤ m * s.N

variable (T)
def ValuedLatticeRealization.ev {s : RationalUltrascale} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : ValuedLatticeRealization T s m dp w ε) (b : Bool)
    (x : BoundedLatticePairs (w_arith.SevenIndexConstraint T.ι T.V)) : L.𝔏 :=
  (up T s b x).eval L.val

end w_arith.E.PrimeListAlgorithms

import P.ConstantH_M44363

noncomputable section

namespace ExplicitBounds_1.determinant_system_condition
open Ari_102 w_arith
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

variable (T : w_arith.FiniteVariableData)

def residue_index_type : Type := T.V × Bool

instance : Zero (residue_index_type T) := ⟨(T.o, false)⟩

abbrev residue_space : Type := G.WeightedResidueData T.dep (residue_index_type T)

def residue_space.BoundedAdjointLattice (m : ℕ) (a : residue_space T) : Prop :=
  (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
    |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)

def residue_space.FunctionFieldFrameBounds (a : residue_space T) : Prop := a.y = 0 ∧ a.s ≤ a.t

def residue_space.residue_fiber : Option T.V → residue_space T → Prop
  | some z, a => a.y = (z, true) ∨ residue_space.FunctionFieldFrameBounds T a
  | none, a => a.y.2 = false

def rescale_lattice_pairs (s : RationalUltrascale) (b : Bool) (x : BoundedLatticePairs (w_arith.SevenIndexConstraint T.ι T.V)) : BoundedLatticePairs (residue_space T) :=
  x.is_homogeneous_bind_bihomogeneous fun a => G.RationalUltrascale.S T.dep s (G.map_weierstrass_point (fun v => ((v, b) : residue_index_type T)) a)

structure AlmostSuperadditiveObservable (s : RationalUltrascale) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  carrier : Type
  [rank_eq_1 : CompleteValuedLattice carrier]
  value : residue_space T → carrier
  slope : Option T.V → carrier → ℝ
  input_output_data : carrier → carrier → ℝ
  reindex_sigma : w_arith.WeightedFiniteSupport T.ι T.V → w_arith.Pad_200 T.ι T.V → carrier → carrier → ℝ
  lower_bound_eq : ∀ x x' : BoundedLatticePairs (residue_space T), 0 ≤ input_output_data (x.eval value) (x'.eval value)
  measure_bound_2 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S',
    reindex_sigma r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * Con_101.rel S S'
  auxiliary_measure_bound : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'',
    reindex_sigma r f S S'' ≤ reindex_sigma r f S S' + reindex_sigma r f S' S''
  measure_le : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : BoundedLatticePairs (residue_space T)) S,
    reindex_sigma r f (x.eval value ⊔ x'.eval value) S ≤
      reindex_sigma r f (x.eval value) S + reindex_sigma r f (x'.eval value) S +
        input_output_data (x.eval value) (x'.eval value)
  measure_bound_eq : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : BoundedLatticePairs (residue_space T)) S,
    reindex_sigma r f S (x.eval value ⊓ x'.eval value) ≤
      reindex_sigma r f S (x.eval value) + reindex_sigma r f S (x'.eval value) +
        input_output_data (x.eval value) (x'.eval value)
  height_bound_of_mul_le : ∀ v (x : BoundedLatticePairs (residue_space T)), x.box_parametrization_principle (residue_space.BoundedAdjointLattice T m) → matrix_list_prod_bound x ≤ w →
    slope v (x.eval value) ≤ ε
  matrix_bound_eq : ∀ v (x x' : BoundedLatticePairs (residue_space T)),
    slope v (x.eval value) + slope v (x'.eval value) + input_output_data (x.eval value) (x'.eval value) ≤
      slope v (x.eval value ⊔ x'.eval value) + slope v (x.eval value ⊓ x'.eval value) + ε
  matrix_eq_zero : ∀ v a, residue_space.BoundedAdjointLattice T m a → residue_space.residue_fiber T v a → -ε ≤ slope v (value a)
  continuity : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    reindex_sigma r f (value (G.RationalUltrascale.mab_100 T.dep s ((r.z, true) : residue_index_type T) {f.ϖ}
        r.θ))
      (value (G.RationalUltrascale.mab_100 T.dep s (0 : residue_index_type T) {f.ϖ} (f.g + r.θ))) ≤ ε
  liouville : ∀ r ∈ T.rules, ∀ x x' : BoundedLatticePairs (residue_space T), x.box_parametrization_principle (residue_space.BoundedAdjointLattice T m) →
    x'.box_parametrization_principle (residue_space.BoundedAdjointLattice T m) → x.box_parametrization_principle (residue_space.residue_fiber T (some r.z)) →
    x'.box_parametrization_principle (residue_space.residue_fiber T none) → matrix_list_prod_bound x + matrix_list_prod_bound x' ≤ w →
    (∀ β, x.eval value ≤ value ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval value ⊔ x'.eval value) ⊓ value (G.RationalUltrascale.mat_100 T.dep s r.ω r.γ) ≤ x'.eval value
        →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
        Con_101.rel (x.eval value) (x'.eval value) ≤
      (r.pl.map fun f => reindex_sigma r f (x.eval value) (x'.eval value)).sum -
        slope (some r.z) (x.eval value) - slope none (x'.eval value) + ε

attribute [instance] AlmostSuperadditiveObservable.rank_eq_1

def AlmostSuperadditiveObservable.independent_sum_residue_weight {s : RationalUltrascale} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : AlmostSuperadditiveObservable T s m dp w ε) (𝒲 : List (BoundedLatticePairs (residue_space T))) {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeLocalAnalysis.prime_measure_space_2 p} (ζ : number_field_zeta_condition.IndependentSum W T.n) (σ : ℝ)
    (E : G.NormalizedWeightCoordinates T.dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ T.n)) (pri_110 : T.V → T.ι → ZMod (p ^
        T.n)) : Prop :=
  ∀ x ∈ 𝒲, |Con_101.val (x.eval L.value) -
    Con_101.val ((x.map (G.WeightedResidueData.map fun v : residue_index_type T => pri_110 v.1)).eval (G.independent_residue_weight ζ E σ))| ≤ matrix_list_prod_bound x * ε

def lattice_pair_list (s : RationalUltrascale) : List (BoundedLatticePairs (residue_space T)) := T.rules.flatMap fun r =>
  rescale_lattice_pairs T s true r.S :: (rescale_lattice_pairs T s true r.S ⊓ rescale_lattice_pairs T s false (r.K
      T.o)) ::
    r.pl.flatMap fun f =>
      [rescale_lattice_pairs T s true r.S ⊓ rescale_lattice_pairs T s false f.P,
        rescale_lattice_pairs T s true r.S ⊓ rescale_lattice_pairs T s true (.atom (.t r.z {f.ϖ}
            r.θ))]

def rational_scale_height_condition (s : RationalUltrascale) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → derivation_finset_prod M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, w_arith.E.AdmissibleExponentData T Q J q y e →
    ∃ L : AlmostSuperadditiveObservable T s m (fun v l => derivation_finset_prod (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : PrimeLocalAnalysis.prime_measure_space_2 p)
        (ζ : number_field_zeta_condition.IndependentSum W T.n) (σ : ℝ) (E : G.NormalizedWeightCoordinates T.dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^
            T.n)),
        ¬ (p : ℤ) ∣ q * M ∧ Pri_101.BlockNormalForm ζ (σ ^ 2) ∧ PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => E α ω) ∧
          (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, w_arith.E.weighted_congruence_relation q ((p : ℤ) ^ T.n) (y v) (e v) (y'
              v)) →
            L.independent_sum_residue_weight T (lattice_pair_list T s) ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

structure AdmissibleScaleParameters (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (m : ℕ) : Prop where
  height_parameters : T.AdmissibleHeightParameters
  tau_le_one_1 : ∀ l, T.τ l ≤ 1
  jet_submodule_le : T.k ≤ m
  generated_subring_le : s.A ≤ m
  epsilon_le_one_div_hundred : s.ε ≤ 1
  period_index_le_exp : s.N ≤ 1
  one_le_mul_level : 1 ≤ m * s.N

def AlmostSuperadditiveObservable.lattice_pair_element {s : RationalUltrascale} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : AlmostSuperadditiveObservable T s m dp w ε) (b : Bool) (x : BoundedLatticePairs (w_arith.SevenIndexConstraint T.ι T.V)) : L.carrier :=
  (rescale_lattice_pairs T s b x).eval L.value

def prime_bound_condition (F : ℕ → ℕ) : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (m : ℕ), T.AdmissibleHeightParameters →
  (∀ l, T.τ l ≤ 1) → T.k ≤ m → s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N →
  ∀ J : ℝ, F m ≤ J → rational_scale_height_condition T s m (F m) J

def prime_modular_condition_4 : Prop := ∀ (T : w_arith.FiniteVariableData), T.AdmissibleHeightParameters → ∀ k' : ℕ, T.k ≤ k' →
  ∀ r ∈ T.rules,
  r.S.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k') ∧ (r.K T.o).box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k') ∧ matrix_list_prod_bound (r.K
      T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k') ∧ matrix_list_prod_bound f.P ≤
      T.k ∧
    (BoundedLatticePairs.atom (SevenIndexConstraint.t r.z {f.ϖ} r.θ) : BoundedLatticePairs (w_arith.SevenIndexConstraint T.ι T.V)).box_parametrization_principle
        (SevenIndexConstraint.AffineRelationSystem k')

def prime_residue_frame_condition : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (m : ℕ), AdmissibleScaleParameters T s m →
  ∀ (b : Bool) (x : BoundedLatticePairs (w_arith.SevenIndexConstraint T.ι T.V)), matrix_list_prod_bound (rescale_lattice_pairs T s b x) ≤ 7 * m ^ 2 * matrix_list_prod_bound x

def prime_residue_lattice_condition : Prop := ∀ (T : w_arith.FiniteVariableData), T.AdmissibleHeightParameters → ∀ r ∈ T.rules,
  matrix_list_prod_bound (r.K T.o) = 1 + (r.pl.map fun f => matrix_list_prod_bound f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.box_parametrization_principle (fun a => a.AffineRelationSystem T.k ∧ a.GeneratedFunctionAlgebra T.small) ∧
    (SevenIndexConstraint.t T.o {f.ϖ} (f.g + r.θ) : w_arith.SevenIndexConstraint T.ι
        T.V).AffineRelationSystem T.k

def residue_frame_extension_condition : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (m : ℕ), AdmissibleScaleParameters T s m →
  ∀ x : BoundedLatticePairs (w_arith.SevenIndexConstraint T.ι T.V), x.box_parametrization_principle
      (fun a => a.AffineRelationSystem T.k ∧ a.GeneratedFunctionAlgebra T.small) →
    (rescale_lattice_pairs T s false x).box_parametrization_principle (fun a => residue_space.BoundedAdjointLattice T m a ∧ residue_space.residue_fiber T none a)

def residue_lattice_approximation_condition : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (m : ℕ), AdmissibleScaleParameters T s m →
  ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ), (SevenIndexConstraint.t z U θ : w_arith.SevenIndexConstraint T.ι
      T.V).AffineRelationSystem T.k →
    (rescale_lattice_pairs T s true (.atom (.t z U θ))).box_parametrization_principle
      (fun a => residue_space.BoundedAdjointLattice T m a ∧ residue_space.residue_fiber T (some z) a)

def modular_weight_condition : Prop := ∀ (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (m : ℕ), AdmissibleScaleParameters T s m →
  (∀ x ∈ lattice_pair_list T s, x.box_parametrization_principle (residue_space.BoundedAdjointLattice T m) ∧ matrix_list_prod_bound x ≤ 35 * m ^ 3) ∧
  ((lattice_pair_list T s).map matrix_list_prod_bound).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, rescale_lattice_pairs T s true r.S ∈ lattice_pair_list T s ∧
    (rescale_lattice_pairs T s true r.S ⊓ rescale_lattice_pairs T s false (r.K T.o)) ∈ lattice_pair_list T s ∧
    ∀ f ∈ r.pl, (rescale_lattice_pairs T s true r.S ⊓ rescale_lattice_pairs T s false f.P) ∈ lattice_pair_list T s ∧
      (rescale_lattice_pairs T s true r.S ⊓ rescale_lattice_pairs T s true (.atom (.t r.z {f.ϖ}
          r.θ))) ∈ lattice_pair_list T s

def prime_residue_hypothesis_3 : Prop := prime_residue_frame_condition → residue_frame_extension_condition → residue_lattice_approximation_condition →
  prime_residue_lattice_condition → prime_modular_condition_4 → modular_weight_condition

end ExplicitBounds_1.determinant_system_condition

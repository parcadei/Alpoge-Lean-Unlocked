module

public import P.WittCoordinateLift_M41727

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.Pri_101
open number_field_zeta_condition

abbrev prime_residue_space := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ℝ →
  BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift (ZMod (p ^ n)))) → BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift (ZMod (p ^ n)))) → ℝ
abbrev determinant_product_equations := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ), IndependentSum W n → ℝ → Prop

def tendsto_of_flat_valuation_transfer : Finset (Fin 7) := {0, 1, 4, 5, 6}
def sig {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → A) : WittCoordinateLift A :=
  ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v, ![z 0, z 1 ^ e * z 2, z 0] v, 0, 0, z 1, z 2, z 1]
def pair_coordinate_lift {A : Type} [CommRing A] (v : Fin 3) (z : Fin 2 → A) : WittCoordinateLift A :=
  ![z 0, z 1, z 0, z 1, 0, 0, ![z 0, z 1, z 0 + z 1] v]
def eq_zero_of_grid_vanishing (d B : ℕ) : List (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d → Fin (B + 1))).toList.map fun z i => ((z i : ℕ) : ℤ)
def up (A : Type) [IntCast A] (x : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift ℤ))) : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift A)) :=
  x.map (SevenIndexConstraint.map fun z l => (z l : A))

structure subgroup_set_condition where
  n : ℕ
  r₀ : ℕ
  B : ℕ
  θ : ℝ
  g : ℕ → ℝ
  residue_mass : ℝ≥0
  theta_sign_exponent : ℝ≥0
  γ₁ : ℝ
  g₂ : ℝ
  γ₂ : ℝ
  normalized_coordinate_ratio : ℝ

namespace subgroup_set_condition
variable (c : subgroup_set_condition)
def weyl_element_anticommutes_cartan : Fin 7 → ℝ≥0 := ![0, 0, 0, 0, 1, 1, 1]
def w₁ : Fin 7 → ℝ≥0 := ![c.residue_mass, c.theta_sign_exponent, 0, 0, 0, 0, 0]
def w₂ : Fin 7 → ℝ≥0 := ![c.residue_mass, c.theta_sign_exponent, c.residue_mass, c.theta_sign_exponent, 0, 0, 0]
def h {V : Type} : BoundedLatticePairs (SevenIndexConstraint V) := .atom (.c weyl_element_anticommutes_cartan c.θ)
def o (γ : ℝ) : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift ℤ)) := .atom (.t 0 {6} γ)
def a (v : Fin 3) (e : ℕ) : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift ℤ)) :=
  .fold_lattice_pairs (.atom (.t (sig v e 0) tendsto_of_flat_valuation_transfer (5 * c.θ))) ((eq_zero_of_grid_vanishing 3 c.B).map fun z => .atom (.t (sig v e z) tendsto_of_flat_valuation_transfer (5 * c.θ)))
def d (v : Fin 3) : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift ℤ)) :=
  .fold_lattice_pairs (.atom (.t (pair_coordinate_lift v 0) Finset.univ (3 * c.θ)))
    ((eq_zero_of_grid_vanishing 2 c.B).map fun z => .atom (.t (pair_coordinate_lift v z) Finset.univ (3 * c.θ)))
open Classical in
def types : Finset (Fin 3 × ℕ) := (Finset.univ ×ˢ Finset.Icc 1 (c.r₀ ^ 2)).filter fun q => 0 < c.g q.2
def k₁ : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift ℤ)) :=
  .fold_lattice_pairs (c.h ⊔ .atom (.c c.w₁ c.γ₁)) (c.types.toList.map fun q => c.a q.1 q.2 ⊓ o (c.g q.2 + 4 * c.θ))
def k₂ : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift ℤ)) :=
  .fold_lattice_pairs (c.h ⊔ .atom (.c c.w₂ c.γ₂)) ([1, 2].map fun v => c.k₁ ⊓ c.d v ⊓ o (c.g₂ + 2 * c.θ))

structure WittCoordinateRelations (D : prime_residue_space) (p : ℕ) [Fact p.Prime] (N : ℝ) : Prop where
  free : ∀ (z z' : WittCoordinateLift (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, z l = z' l) → 0 ≤ θ' →
    D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T θ')) = 0
  compatible_on_low_coordinates : ∀ (z z' : WittCoordinateLift (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, (l : ℕ) < 4 → z l = z' l) →
    0 ≤ θ' → D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T (θ' + c.θ)) ⊔ c.h) = 0
  atom_derivative_eq_zero : ∀ q ∈ c.types, ∀ z, D p c.n N (.atom (.t (sig q.1 q.2 z) tendsto_of_flat_valuation_transfer (4 * c.θ))) (up _ (c.a q.1 q.2)) = 0
  atom_eval_eq_zero : ∀ v z, D p c.n N (.atom (.t (pair_coordinate_lift v z) Finset.univ (2 * c.θ))) (up _ (c.d v)) = 0
  unit_add_condition : ∀ x y : ZMod (p ^ c.n), IsUnit y → IsUnit (x + y) →
    c.normalized_coordinate_ratio ≤ D p c.n N (.atom (.t ![x, y, x, y, 0, 0, 0] Finset.univ c.θ)) (up _ c.k₂)
end subgroup_set_condition

def prime_residue_condition_12 (D : prime_residue_space) : Prop :=
  ∃ C : ℝ, ∀ (r₀ : ℕ) (L : ℝ) (residue_mass theta_sign_exponent : ℝ≥0), 1 ≤ r₀ → residue_mass ≤ 3 / 5 → 1 / 2 ≤ theta_sign_exponent → theta_sign_exponent ≤ 3 / 5 →
    ∃ (c : subgroup_set_condition) (T Λ N₀ P₀ : ℝ), c.r₀ = r₀ ∧ c.residue_mass = residue_mass ∧ c.theta_sign_exponent = theta_sign_exponent ∧ 0 < c.n ∧ 0 < T ∧ L ≤ Λ ∧ 0 < c.θ ∧ 0 < c.normalized_coordinate_ratio ∧
      (∀ e : ℕ, 1 ≤ e → e ≤ r₀ ^ 2 → T * ((e - 1) * Λ - C * e) ≤ c.g e) ∧
      0 ≤ c.γ₁ ∧ c.γ₁ ≤ T * ((residue_mass + theta_sign_exponent) * Λ + C) ∧ 0 ≤ c.γ₂ ∧ c.γ₂ < c.g₂ ∧
      ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), P₀ ≤ p → N₀ ≤ N → N ^ 3 ≤ p → c.WittCoordinateRelations D p N

def determinant_residue_condition (X : determinant_product_equations) (D : prime_residue_space) : Prop :=
  ∀ (n : ℕ) {V : Type} (𝒲 : List (BoundedLatticePairs (SevenIndexConstraint V) × BoundedLatticePairs (SevenIndexConstraint V))) (η : ℝ), 0 < n →
    (∀ q ∈ 𝒲, q.1.box_parametrization_principle SevenIndexConstraint.AffineRelationSystem ∧ q.2.box_parametrization_principle SevenIndexConstraint.AffineRelationSystem) → 0 < η →
    ∃ (s : RationalUltrascale) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (ζ : IndependentSum W n) (σ : ℝ)
      (E : NormalizedWeightCoordinates n → characteristic_locus → ZMod (p ^ n)) (y : V → WittCoordinateLift (ZMod (p ^ n))),
      X p W n ζ (σ ^ 2) → siegel_uniformization_1 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      let val := fun x : BoundedLatticePairs (WeightedResidueData (WittCoordinateLift (ZMod (p ^ n))) n) => x.eval (independent_residue_weight ζ E σ)
      let h_loc_1138 := Con_101.rel (val (s.M n)) (val (s.Pol_101 n))
      v₀ ≤ h_loc_1138 ∧ ∀ q ∈ 𝒲,
        |Con_101.rel (val ((q.1.map (SevenIndexConstraint.map y)).is_homogeneous_bind_bihomogeneous (s.S n))) (val ((q.2.map (SevenIndexConstraint.map y)).is_homogeneous_bind_bihomogeneous (s.S n))) -
          h_loc_1138 * D p n (s.N * σ) (q.1.map (SevenIndexConstraint.map y)) (q.2.map (SevenIndexConstraint.map y))| ≤ η * h_loc_1138

def SmallRangeSequence (R : UltrafilterScale) (τ : Fin 7 → ℝ≥0) (x : WittCoordinateLift prime_measure_index_1) : Prop :=
  ∀ l, R.finite_family_count_condition (x l) ∧ R.hom_100 (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l

def exists_residue_specialization (i m : ℕ) (x : WittCoordinateLift prime_measure_index_1) : WittCoordinateLift (ZMod m) := fun l => (x l i : ZMod m)

structure RankedValueSpace (X : determinant_product_equations) (R : UltrafilterScale) (τ : Fin 7 → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : CompleteValuedLattice 𝔏]
  val : WeightedResidueData (WittCoordinateLift prime_measure_index_1) R.n → 𝔏
  Tight : WittCoordinateLift prime_measure_index_1 → Set 𝔏
  reindex_sigma_of_admissible : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, SmallRangeSequence R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : FilteredNilpotentGenerators R.n → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  val_mem_of_small_range : ∀ x : WeightedResidueData (WittCoordinateLift prime_measure_index_1) R.n, SmallRangeSequence R τ x.y → x.AlgebraicCoordinateData → val x ∈ Tight x.y
  tight_sup_closed : ∀ z, SmallRangeSequence R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  inf_mem_tight : ∀ z, SmallRangeSequence R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  map_int_lift_eq_zero_value : ∀ y : WittCoordinateLift ℤ, Tight (fun l => (y l : prime_measure_index_1)) = Tight 0
  reindexed_sum_le_depth_mul_rel : ∀ u g S S', (PadicComplexValuation.fin u).AffineRelationSystem R → 0 ≤ g → reindex_sigma_of_admissible u g S S' ≤ (PadicComplexValuation.fin u).depth R * g * Con_101.rel S S'
  reindexed_sum_triangle : ∀ u g S S' S'', (PadicComplexValuation.fin u).AffineRelationSystem R → 0 ≤ g → reindex_sigma_of_admissible u g S S'' ≤ reindex_sigma_of_admissible u g S S' + reindex_sigma_of_admissible u g S' S''
  sup_le_add : ∀ u g z S', (PadicComplexValuation.fin u).AffineRelationSystem R → 0 ≤ g → SmallRangeSequence R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    reindex_sigma_of_admissible u g (S₁ ⊔ S₂) S' ≤ reindex_sigma_of_admissible u g S₁ S' + reindex_sigma_of_admissible u g S₂ S'
  inf_le_add : ∀ u g z S, (PadicComplexValuation.fin u).AffineRelationSystem R → 0 ≤ g → SmallRangeSequence R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    reindex_sigma_of_admissible u g S (S₁ ⊓ S₂) ≤ reindex_sigma_of_admissible u g S S₁ + reindex_sigma_of_admissible u g S S₂
  con : ∀ u g z s β, (PadicComplexValuation.fin u).AffineRelationSystem R → 0 < (PadicComplexValuation.fin u).depth R → 2 * (PadicComplexValuation.fin u).depth R < τ 6 → 0 ≤ g → SmallRangeSequence R τ z →
    z 6 = algebraic_relation_of_cofinite_specializations u → (∀ b, s b = if FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain b = 6 then 1 else 0) → reindex_sigma_of_admissible u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  pairwise_independent_family_bound : ∀ {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) z (ω : Fin 7 → ℝ≥0) (γ : ℝ) S K,
    (∀ f, (PadicComplexValuation.fin (u f)).AffineRelationSystem R ∧ 0 ≤ g f) → Pairwise (fun f f' => (PadicComplexValuation.fin (u f)).places_coprime R (.fin (u f'))) →
    SmallRangeSequence R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z → K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω β.matrix_evaluations_eq_on_domain, 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω β.matrix_evaluations_eq_on_domain, γ⟩ ≤ K →
    (∑ f, (PadicComplexValuation.fin (u f)).depth R * g f - γ) * Con_101.rel S K ≤ ∑ f, reindex_sigma_of_admissible (u f) (g f) S K
  W : ∀ P : Nat.Primes, PrimeLocalAnalysis.prime_measure_space_2 P
  ζ : ∀ p : ℕ × Nat.Primes, IndependentSum (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, NormalizedWeightCoordinates R.n → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.prime_scale_filter, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ siegel_uniformization_1 fun ω α => E p α ω
  exi_138 : Tendsto σ R.prime_scale_filter atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.prime_scale_filter, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : BoundedLatticePairs (WeightedResidueData (WittCoordinateLift prime_measure_index_1) R.n), x.box_parametrization_principle (fun a => SmallRangeSequence R τ a.y ∧ a.AlgebraicCoordinateData) →
    x'.box_parametrization_principle (fun a => SmallRangeSequence R τ a.y ∧ a.AlgebraicCoordinateData) →
    Tendsto (fun p : ℕ × Nat.Primes => Con_101.rel ((x.map (WeightedResidueData.map (exists_residue_specialization p.1 _))).eval (independent_residue_weight (ζ p) (E p) (σ p)))
      ((x'.map (WeightedResidueData.map (exists_residue_specialization p.1 _))).eval (independent_residue_weight (ζ p) (E p) (σ p)))) R.prime_scale_filter (𝓝 (Con_101.rel (x.eval val) (x'.eval val)))

attribute [instance] RankedValueSpace.rk

def determinant_product_condition_2 (X : determinant_product_equations) : Prop :=
  ∀ (R : UltrafilterScale) (τ : Fin 7 → ℝ≥0), 0 < R.n → (∀ l, 0 < τ l ∧ τ l < 2 ∧ ∃ q : ℚ, (τ l : ℝ) = q) → Nonempty (RankedValueSpace X R τ)

end Ari_102.Pri_101

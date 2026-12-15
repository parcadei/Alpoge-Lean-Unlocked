import P.AffineRelationSystem_M08893
import P.InvariantSiegelFamily_M88393
import P.FiltrationBreakpoints_M71507

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

structure RankLevelSizeBounds (p n : ℕ) (l θ R : ℝ≥0) (t J : ℝ) : Prop where
  place_mul_norm_pow_le_one : 7 ≤ p
  sum : θ + R = 3 * l
  le : θ ≤ 2 * l ∧ l ≤ R ∧ R ≤ 2 * l
  exists_uniform_residue_bound : n * Real.log p ≤ t ^ 2 ∧ 4 ≤ t ∧ t ^ 2 ≤ J
  exists_uniform_approximation_exponent : 16 * l * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) ≤ 1

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {j : ℕ}

def pre (c : ℝ≥0) (x : ReductionCompatible W j) : ReductionCompatible W (j + 1) := fun L => c • witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ x (reduce_prime_power p j ∘ L)
def compare_local_measure_profiles {D : CommonMeasureFamily W} {η l : ℝ} (L : FiltrationBreakpoints D η l) : ℕ → ∀ j, ReductionCompatible W j
  | i + 1, j + 1 => reduction_compatible_succ (compare_local_measure_profiles L i j)
  | _, j => L.G j
structure EquivariantReductionBounds (l θ R : ℝ≥0) (t : ℝ) (x : ReductionCompatible W (j + 1)) (x' : ReductionCompatible W j) (q : ReductionCompatible W (j + 1)) :
    Prop where
  equivariant_filtration_assignment_of_approx : EquivariantFiltrationAssignment x ∧ EquivariantFiltrationAssignment x' ∧ EquivariantFiltrationAssignment q
  le : Le x (witt_lift_matrix_condition W) ∧ Le x' (witt_lift_matrix_condition W) ∧ Le q fun E => R • witt_lift_matrix_condition W E
  split : ∀ {Δ : Type} A₁ A₂ (Z : characteristic_locus → Δ) (c : Fin 3 → W.M.F), siegel_uniformization_1 (exi_114 A₁ A₂) →
      Indep (exi_114 A₁ A₂) Z → (∀ v, bou_100 Z (c v)) →
    dist (weighted_triple_value θ fun v => (l • x (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ c v)
      ((q (homogeneous_gluing_base_change A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ weighted_triple_value θ c) ^ 2 ≤
          20 * l * t * isi_100 (exi_148 (weighted_triple_value θ c))
def reduction_comparison_term (θ : ℝ≥0) (y : ReductionCompatible W (j + 1)) (y' : ReductionCompatible W j) (E E₂ : characteristic_locus → ZMod (p ^ (j + 1))) : W.M.F :=
  weighted_triple_value θ fun v => y (homogeneous_gluing_base_change E E₂ ((polynomial_bound_by_sixth_power v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂
def reduction_step_compatible (θ : ℝ≥0) (y : ReductionCompatible W (j + 1)) (y' : ReductionCompatible W j) (y₄ : ReductionCompatible W (j + 1)) : Prop :=
  Eqv y₄ ∧ ∀ E E₂, siegel_uniformization_1 (exi_114 E E₂) → y₄ E = filtration_level_condition_bounded_filtration_map E (reduction_comparison_term θ y y' E E₂)

section Source
variable {Δ : Type} {Q : ℕ} [NeZero Q] (Z : characteristic_locus → Δ) (x : Δ → ZMod Q) (a : W.M.F)
structure Moc_100 (j : ℕ) (m J : ℝ) : Prop where
  loc : Loc Z
  eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 (x ∘ Z)
  fix : bou_100 Z a
  size : 2 * (p : ℝ) ^ j ≤ m ∧ m * J ^ 5 ≤ Q ∧ Real.log Q ≤ J
def scaled_integer_observable (l : ℝ≥0) (V : characteristic_locus → ℤ) : W.M.F := filtration_level_condition_bounded_filtration_map V (a ⊞₂ l • witt_lift_matrix_condition W (valuation_of_directional_difference (x ∘ Z) V))
def reduction_scale_condition (l : ℝ≥0) (Y : ReductionCompatible W j) : Prop :=
  Eqv Y ∧ ∀ E, siegel_uniformization_1 E → Indep E Z → Y E = scaled_integer_observable Z x a l (exists_uniform_adjoint_residual_bound E)
def MatrixNormScaling {Γ : Type} (J : ℝ) (T : characteristic_locus → Γ) (S : Γ → ℤ) (g : residue_coordinate_space) : Prop :=
  prime_power_lift_condition_reindex g T = T ∧ thi_100 (fun ω => prime_power_lift_condition_reindex g (x ∘ Z) ω ≠ valuation_of_directional_difference (x ∘ Z) (S ∘ T) ω) ≤ J⁻¹ ^ 3
def EquivariantAnalyticProjection (j : ℕ) (m J d : ℝ) : Prop := ∀ {Γ : Type} (T : characteristic_locus → Γ) (S : Γ → ℤ), Indep T Z →
  (∀ ω, |(S (T ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (T ω)) → ∃ g, MatrixNormScaling Z x J T S g ∧ dist (g • a) a ≤ d
def reduction_parameter_condition (q : ReductionCompatible W j) (m J d : ℝ) : Prop :=
  ∀ {Γ : Type} (T : characteristic_locus → Γ) (S : Γ → ℤ), Indep T Z → (∀ ω, |(S (T ω) : ℝ)| ≤ m) →
  siegel_uniformization_1 (derivation_residue_set (p ^ j) (S ∘ T)) → ∃ g, MatrixNormScaling Z x J T S g ∧
      dist (g • a ⊞₂ q (derivation_residue_set _ (S ∘ T))) (a ⊞₂ q (derivation_residue_set _ (S ∘ T))) ≤ d
def Moc_103 (r : ReductionCompatible W j) (d : ℝ) : Prop := finite_group_approximation_condition d r Z (fun z => ((x z).val : ZMod (p ^ j))) a
end Source

def truncated_geometric_transform {D : CommonMeasureFamily W} {η l : ℝ} (L : FiltrationBreakpoints D η l) (n : ℕ) (E : characteristic_locus → Fin n → ZMod (p ^ n)) :
    W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin n => scale_tolerance η l • (L.G (n - i)).up n fun ω => E ω i
structure ProjectiveKobayashiChain (n : ℕ) (q : ℕ → ℕ) where
  idx : ℕ → ℕ
  box : ∀ i : Fin n, Box (q i) (q (i + 1))
  level_seven_fiber_relations : ∀ i : Fin n, (box i).prime_level = idx i ∧ (box i).prime_exponent = idx (i + 1)
abbrev ProjectiveKobayashiChain.X {n q} (c : ProjectiveKobayashiChain n q) (i : ℕ) : characteristic_locus → ZMod (q i) := exists_geometric_bound_of_generators (q i) (c.idx i)
abbrev ProjectiveKobayashiChain.name {n q} (c : ProjectiveKobayashiChain n q) (i : ℕ) : prime_measure_index := sum_sq_norm_inner_matrix_mul_vec_eq (q i) (c.idx i)
def UniformSectionFrameBounds {D : CommonMeasureFamily W} {η l : ℝ} (L : FiltrationBreakpoints D η l) {n q} (c : ProjectiveKobayashiChain n q) (I : Finset prime_measure_index)
    (δ : ℝ) (u : W.M.F) : Prop :=
  ∀ E : characteristic_locus → Fin n → ZMod (p ^ n), siegel_uniformization_1 E → Indep E (fin_110 I) →
    dist (truncated_geometric_transform L n (fun ω i => E ω i + derivation_residue_set _ (exists_uniform_adjoint_residual_bound (c.X i)) ω) ⊞₂ u) (truncated_geometric_transform L n E ⊞₂ u) ≤ δ

end w_arith.E.PrimePowerResidues

module

public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.AlgebraicRelationOfCofiniteSpecializat_M02194

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

inductive PadicComplexValuation
  | fin (u : ℕ → ℕ)
  | inf (u : ℕ → ℕ)
def PadicComplexValuation.u : PadicComplexValuation → ℕ → ℕ | .fin u => u | .inf u => u
def PadicComplexValuation.encard_ge_of_short_vector : PadicComplexValuation → prime_measure_index_1 | .fin u => algebraic_relation_of_cofinite_specializations u | .inf _ => 1
def PadicComplexValuation.gram_form_eq_quadratic_of_sum : PadicComplexValuation → prime_residue_family → prime_residue_family → prime_residue_family
  | .fin u, X, Y => X + algebraic_relation_of_cofinite_specializations u • Y
  | .inf u, X, Y => algebraic_relation_of_cofinite_specializations u • X + Y
noncomputable def PadicComplexValuation.depth (R : UltrafilterScale) (𝔭 : PadicComplexValuation) : ℝ := R.hom_100 fun i => Real.log (𝔭.u i)
def PadicComplexValuation.AffineRelationSystem (R : UltrafilterScale) (𝔭 : PadicComplexValuation) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), 2 ≤ 𝔭.u i) ∧ R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations 𝔭.u) ∧ ∀ u, 𝔭 = .inf u → 0 < 𝔭.depth R
def PadicComplexValuation.places_coprime (R : UltrafilterScale) : PadicComplexValuation → PadicComplexValuation → Prop
  | .fin u, .fin v => ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i)
  | .inf _, .inf _ => False
  | _, _ => True

def sum_100 (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (p q : σ × Fin n) : ℝ :=
  if p.1 = q.1 then (min (p.2 : ℕ) q.2 + 1) * κ else 0
def wt (n i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then i else 1
def top (n : ℕ) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then t else 0
def paired_integrals_eq_diagonal (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : ℝ := ∑ j, (a j : ℝ) * ((j : ℕ) + 1) * κ

def norm_kronecker_eq_mul {n : ℕ} (a : Fin n → ℝ≥0) (l : ℕ) : ℝ≥0 := ∑ j : Fin n, if l ≤ (j : ℕ) then a j else 0
def weight_vector_condition {n : ℕ} (a a' : Fin n → ℝ≥0) : Prop :=
  ∀ l, norm_kronecker_eq_mul a' l ≤ norm_kronecker_eq_mul a l ∧ norm_kronecker_eq_mul a l ≤ norm_kronecker_eq_mul a' l + 1 ∧ norm_kronecker_eq_mul a (l + 1) ≤ norm_kronecker_eq_mul a' l

structure EquivariantCone (R : UltrafilterScale) where
  X : Type
  [cone : MetricConeWithPairing X]
  [act : MulAction ProjectiveVarieties_1 X]
  smul_box_add : ∀ (g : ProjectiveVarieties_1) (x y : X), g • (x ⊞ y) = g • x ⊞ g • y
  smul_comm_1 : ∀ (g : ProjectiveVarieties_1) (t : ℝ≥0) (x : X), g • t • x = t • g • x
  bilinear_form_smul_invariant_1 : ∀ (g : ProjectiveVarieties_1) (x y : X), matrix_family_bilinear_form (g • x) (g • y) = matrix_family_bilinear_form x y
  D : X → ℝ
  degree_nonneg_of_rank_zero : ∀ x, 0 ≤ D x
  density_shift_smul : ∀ (t : ℝ≥0) x, D (t • x) = t * D x
  functional_smul : ∀ (g : ProjectiveVarieties_1) x, D (g • x) = D x
  lower_semicontinuous_functional : LowerSemicontinuous D
  bdd : ℝ≥0 → Set X
  clip : ℝ≥0 → X → X
  clip_mem_bdd : ∀ A x, clip A x ∈ bdd (2 * A)
  distance_nonincreasing : ∀ A x, D (clip A x) ≤ D x
  weight_transform_le : ∀ A x, isi_100 (clip A x) ≤ isi_100 x
  tendsto_approx_self : ∀ x, Tendsto (fun A => clip A x) atTop (𝓝 x)
  bdd_smul : ∀ A (t : ℝ≥0) x, x ∈ bdd A → t • x ∈ bdd (t * A)
  κ : ℝ
  quadratic_bound : 0 < κ
  K : {σ : Type} → [Fintype σ] → (σ → prime_residue_family) → (σ × Fin R.n → ℝ≥0) → X
  exists_comb_eq : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → prime_residue_family), (∀ α, ∃ z, R.locus_weight_bound (Z α) z) → R.prime_residue_family_condition Z →
    ∃ c : ConeGramRealization X (σ × Fin R.n) (sum_100 σ R.n κ), c.comb = K Z
  restrict_weights_to_embedding : ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → prime_residue_family) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0),
    (∀ α, ∃ z, R.locus_weight_bound (Z α) z) → R.prime_residue_family_condition Z → (∀ p, p.1 ∉ Set.range e → a p = 0) →
    K Z a = K (Z ∘ e) fun p => a (e p.1, p.2)
  smul_kernel_eq : ∀ {σ : Type} [Fintype σ] (Z : σ → prime_residue_family) (g : ProjectiveVarieties_1) a, (∀ α, ∃ z, R.locus_weight_bound (Z α) z) →
    g • K Z a = K (fun α => g • Z α) a
  kernel_eq_of_local_equiv : ∀ {σ : Type} [Fintype σ] (Z Z' : σ → prime_residue_family) a, (∀ α, ∃ z, R.locus_weight_bound (Z α) z) → (∀ α i, Loc (Z' α i)) →
    (∀ α, R.residue_family_compatible (Z α) (Z' α)) → K Z a = K Z' a
  distinct_residue_family_estimate : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → prime_residue_family) (α γ : σ) (β χ : prime_measure_index_1) a, α ≠ γ →
    (∀ α, ∃ z, R.locus_weight_bound (Z α) z) → R.prime_residue_family_condition Z → R.finite_family_count_condition β → R.finite_family_count_condition χ → (∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) →
    (∃ z, R.locus_weight_bound (β • Z α + χ • Z γ) z) → (∀ l, norm_kronecker_eq_mul (fun j => a (α, j)) l ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) l) →
    K (Function.update Z α (β • Z α + χ • Z γ)) a = K Z a
  functional_single_family_le : ∀ (Z : prime_residue_family) z (a : Fin R.n → ℝ≥0), R.locus_weight_bound Z z →
    D (K (fun _ : Unit => Z) fun p => a p.2) ≤ paired_integrals_eq_diagonal R.n κ a * R.hom_100 z
  B : PadicComplexValuation → Type
  [mul_pair_indexed_matrix_apply : ∀ 𝔭, MetricSpace (B 𝔭)]
  [coordinate_transform : ∀ 𝔭, Had_100 (B 𝔭)]
  [integral_mem_local_ring : ∀ 𝔭, MulAction ProjectiveVarieties_1 (B 𝔭)]
  [mem_period_index_set : ∀ 𝔭, IsIsometricSMul ProjectiveVarieties_1 (B 𝔭)]
  ν : ∀ 𝔭, X → B 𝔭
  modular_matrix_entry : ∀ 𝔭, X → B 𝔭 → ℝ
  map_smul_1 : ∀ 𝔭 (g : ProjectiveVarieties_1) x, 𝔭.AffineRelationSystem R → ν 𝔭 (g • x) = g • ν 𝔭 x
  dist_map_le_1 : ∀ 𝔭 x y, 𝔭.AffineRelationSystem R → dist (ν 𝔭 x) (ν 𝔭 y) ≤ dist x y
  dist_origin : ∀ 𝔭 x, 𝔭.AffineRelationSystem R → dist (ν 𝔭 x) (ν 𝔭 0) = isi_100 x
  busemann_function_condition : ∀ 𝔭 x, 𝔭.AffineRelationSystem R → Had_100.real_function_measure_condition (modular_matrix_entry 𝔭 x)
  busemann_basepoint_eq_zero : ∀ 𝔭 x, 𝔭.AffineRelationSystem R → modular_matrix_entry 𝔭 x (ν 𝔭 0) = 0
  bound_smul : ∀ 𝔭 (t : ℝ≥0) x p, 𝔭.AffineRelationSystem R → modular_matrix_entry 𝔭 (t • x) p = t * modular_matrix_entry 𝔭 x p
  pairing_smul_invariant : ∀ 𝔭 (g : ProjectiveVarieties_1) x p, 𝔭.AffineRelationSystem R → modular_matrix_entry 𝔭 (g • x) (g • p) = modular_matrix_entry 𝔭 x p
  abs_sub_le_mul_dist : ∀ 𝔭 x y p q, 𝔭.AffineRelationSystem R → (modular_matrix_entry 𝔭 x p - modular_matrix_entry 𝔭 y p) - (modular_matrix_entry 𝔭 x q - modular_matrix_entry 𝔭 y q) ≤ dist x y * dist p q
  pairing_le_busemann : ∀ 𝔭 x z, 𝔭.AffineRelationSystem R → matrix_family_bilinear_form x z ≤ modular_matrix_entry 𝔭 x (ν 𝔭 z)
  dist_sq_le : ∀ 𝔭 x p, 𝔭.AffineRelationSystem R → dist p (ν 𝔭 x) ^ 2 ≤ dist p (ν 𝔭 0) ^ 2 + isi_100 x ^ 2 - 2 * modular_matrix_entry 𝔭 x p
  col : ∀ {ι : Type} [Fintype ι] (𝔭 : ι → PadicComplexValuation) (p : ∀ a, B (𝔭 a)) (x z : X), (∀ a, (𝔭 a).AffineRelationSystem R) →
    Pairwise (fun a a' => (𝔭 a).places_coprime R (𝔭 a')) →
    (-D x + ∑ a, (𝔭 a).depth R * modular_matrix_entry _ x (p a)) + (-D z + ∑ a, (𝔭 a).depth R * modular_matrix_entry _ z (p a)) ≤
      -D (x ⊞ z) + ∑ a, (𝔭 a).depth R * modular_matrix_entry _ (x ⊞ z) (p a)
  valuation_dist_of_prime_selection : ∀ (Ps : ℕ → Finset ℕ) x y (e : ℝ), (∀ i, ∀ P ∈ Ps i, P.Prime) → (PadicComplexValuation.fin fun i => ∏ P ∈ Ps i, P).AffineRelationSystem R →
    (∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → dist (ν (.fin P) x) (ν (.fin P) y) ≤ e) →
    dist (ν (.fin fun i => ∏ P ∈ Ps i, P) x) (ν (.fin fun i => ∏ P ∈ Ps i, P) y) ≤ e

attribute [instance] EquivariantCone.cone EquivariantCone.act EquivariantCone.mul_pair_indexed_matrix_apply EquivariantCone.coordinate_transform EquivariantCone.integral_mem_local_ring EquivariantCone.mem_period_index_set

namespace EquivariantCone
variable {R : UltrafilterScale} (W : EquivariantCone R)

def ζ (t : ℝ≥0) (Z : prime_residue_family) : W.X := W.K (fun _ : Unit => Z) fun p => top R.n t p.2
def determinant_product_equations_of_fintype : ℝ := R.n * W.κ
def smooth_transition_chain_rule (𝔭 : PadicComplexValuation) (z x : W.X) : ℝ := W.modular_matrix_entry 𝔭 z (W.ν 𝔭 x) - matrix_family_bilinear_form x z
def matrix_family_prime_weight_condition (𝔭 : PadicComplexValuation) (S : Set W.X) : Prop := ∀ x ∈ S, ∀ z ∈ S, W.smooth_transition_chain_rule 𝔭 z x = 0
def valuation_sequence_condition_1 (𝔭 : PadicComplexValuation) (𝔖 : Set (ℕ → ℝ)) : Prop :=
  ∀ {σ : Type} [Fintype σ] (Z : σ → prime_residue_family) z, R.prime_residue_bounds Z z → (∀ α, z α ∈ 𝔖) → W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K Z))
def SiegelGeneratorStep (𝔭 : PadicComplexValuation) (𝔖 : Set (ℕ → ℝ)) (w w' : ℕ → ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → prime_residue_family) z (α γ : σ) a, α ≠ γ → R.prime_residue_bounds Z z → z α = w → z γ = w' →
    (∀ δ, δ ≠ α → δ ≠ γ → z δ ∈ 𝔖) → weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + 𝔭.encard_ge_of_short_vector • Z γ)) a) = W.ν 𝔭 (W.K Z a)

def admissible_sequence_family (𝔭 : PadicComplexValuation) (𝔖 : Set (ℕ → ℝ)) (r : ℕ) (z : ℕ → ℕ → ℝ) : Prop :=
  (∀ α ≤ r, z α ∈ 𝔖 ∧ R.max_valuation_eq_pow_mul_max_valuation (z α)) ∧ ∀ α < r, W.SiegelGeneratorStep 𝔭 𝔖 (z α) (z (α + 1)) ∧
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.encard_ge_of_short_vector i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)
def Num_100 (𝔖 : Set (ℕ → ℝ)) (P : ℕ → ℕ) : Prop :=
  W.valuation_sequence_condition_1 (.fin P) 𝔖 ∧
  (∀ (Z : Fin 2 → prime_residue_family) z, R.prime_residue_bounds Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    W.matrix_family_prime_weight_condition (.fin P) (Set.range (W.K ![Z 0 + Z 1, Z 0]))) ∧
  ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    (∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)) → W.SiegelGeneratorStep (.fin P) 𝔖 w w'

structure LocalDivisorSpaces where
  m : ℕ
  u : Fin m → ℕ → ℕ
  pt : ∀ a, W.B (.fin (u a))
  ok : ∀ a, (PadicComplexValuation.fin (u a)).AffineRelationSystem R
  disjoint_span_image_1 : Pairwise fun a a' => (PadicComplexValuation.fin (u a)).places_coprime R (.fin (u a'))
  weierstrass_pole_criterion : ∀ a i, Squarefree (u a i)
  fixed : ∃ H : Fin m → Set ProjectiveVarieties_1, UltrafilterScale.projective_family_condition H ∧ ∀ a, ∀ g ∈ H a, g • pt a = pt a
  𝔞 : ℝ
  depth_mul_dist_le : ∀ a, (PadicComplexValuation.fin (u a)).depth R * dist (pt a) (W.ν _ 0) ≤ 𝔞
noncomputable def LocalDivisorSpaces.local_exponent_sum_sub_correction {W : EquivariantCone R} (τ : W.LocalDivisorSpaces) (x : W.X) : ℝ :=
  ∑ a, (PadicComplexValuation.fin (τ.u a)).depth R * W.modular_matrix_entry _ x (τ.pt a)
noncomputable def LocalDivisorSpaces.bound {W : EquivariantCone R} (τ : W.LocalDivisorSpaces) : ℝ := 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * τ.𝔞
end EquivariantCone

structure ValuedEquivariantCone (R : UltrafilterScale) (a b c : ℕ → ℕ) extends EquivariantCone R where
  valuation_bound_of_log_gap : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → prime_residue_family) z (α γ : σ) w (𝔭 : PadicComplexValuation), α ≠ γ →
    R.prime_residue_bounds Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.AffineRelationSystem R →
    weight_vector_condition (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ residue_subspace_element, R.locus_weight_bound (𝔭.gram_form_eq_quadratic_of_sum (Z α) (Z γ)) residue_subspace_element) →
    ∀ ε > 0, ∃ x : X, dist x (K (Function.update Z α (𝔭.gram_form_eq_quadratic_of_sum (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (isi_100 (K Z w) ^ 2 - (paired_integrals_eq_diagonal R.n κ (fun j => w (α, j)) - paired_integrals_eq_diagonal R.n κ fun j => w (γ, j))) + D x
        - D (K Z w) - ε ≤ 𝔭.depth R * toEquivariantCone.modular_matrix_entry 𝔭 x (ν 𝔭 (K Z w))
  good : ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.exists_group_factorization i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.field_condition_of_adjoint_spectrum ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      toEquivariantCone.Num_100 𝔖 P
  weighted_sub_le : ∀ (τ : toEquivariantCone.LocalDivisorSpaces) x, -D x + τ.local_exponent_sum_sub_correction x ≤ τ.bound * isi_100 x
  S : X → X → X → ℝ
  score_le_add_dist_infty : ∀ x y z x' y' z', S x y z - S x' y' z' ≤ dist x x' + dist y y' + dist z z'
  configuration_distance : (ℕ → ℕ) → X → X → ℝ
  sequence_pair_value : X → X → ℝ
  relation_of_depth_zero_mul_pow : ∀ (v v' u : ℕ → ℕ) (r : ℕ) y z, (∀ i, v i = v' i * u i ^ r) → (PadicComplexValuation.fin u).AffineRelationSystem R →
    (PadicComplexValuation.fin v').depth R = 0 → R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations v') → (∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) →
    configuration_distance v y z = (PadicComplexValuation.fin u).depth R * toEquivariantCone.modular_matrix_entry _ y (ν (.fin u) ((r : ℝ≥0) • z))
  vanishes_of_depth_zero : ∀ v y z, (PadicComplexValuation.fin v).depth R = 0 → R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations v) → configuration_distance v y z = 0
  log_distance_eq_depth_mul : ∀ (u : ℕ → ℕ) (ξ : ℝ≥0) y z, (PadicComplexValuation.inf u).AffineRelationSystem R →
    R.hom_100 (fun i => Real.log (c i / a i)) = ξ * (PadicComplexValuation.inf u).depth R →
    sequence_pair_value y z = (PadicComplexValuation.inf u).depth R * toEquivariantCone.modular_matrix_entry _ y (ν (.inf u) (ξ • z))
  abs_weighted_diff_le_dist_mul_dist : ∀ v y z y' z', R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations v) → configuration_distance v y z - configuration_distance v y' z' ≤
    (PadicComplexValuation.fin v).depth R * (dist y y' * isi_100 z + isi_100 y' * dist z z')
  UniformBounds_1 : ∀ (τ : toEquivariantCone.LocalDivisorSpaces) (A₀ A₁ : ℝ≥0) (z₀ z₁ sum_imaginary_smul_eq y : X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ bdd A₀ → z₁ ∈ bdd A₀ → sum_imaginary_smul_eq ∈ bdd A₀ → y ∈ bdd A₁ →
    -D y + τ.local_exponent_sum_sub_correction y + configuration_distance a y z₀ + configuration_distance b y z₁ + configuration_distance c y sum_imaginary_smul_eq + sequence_pair_value y z₀ ≤
      (PadicComplexValuation.fin c).depth R * (isi_100 y * (S z₀ z₁ sum_imaginary_smul_eq + isi_100 y) + 9 * A₁ ^ 2) +
      ((D z₀ - τ.local_exponent_sum_sub_correction z₀) + (D z₁ - τ.local_exponent_sum_sub_correction z₁) + (D sum_imaginary_smul_eq - τ.local_exponent_sum_sub_correction sum_imaginary_smul_eq)) + 2 * (3 * A₀ + A₁) * τ.bound
  κ₁ : ℝ
  kappa_bound_of_log_gap : ∀ (Z : Fin 2 → prime_residue_family) z, R.prime_residue_bounds Z z → (∀ α, 0 < R.hom_100 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * κ - 3 / 2 * κ₁) * R.n ≤ √(R.n * κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * κ) -
      S (toEquivariantCone.ζ 1 (Z 0)) (toEquivariantCone.ζ 1 (Z 0 + Z 1)) (toEquivariantCone.ζ 1 (Z 1)) ^ 2))

namespace ValuedEquivariantCone
variable {R : UltrafilterScale} {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c)

structure ApproximateRootTranslations (R : UltrafilterScale) where
  σ : Type
  [h_loc_8188 : Fintype σ]
  ι : Type
  [fι : Fintype ι]
  [h_loc_15596 : DecidableEq ι]
  eval_sum_elim_eq_algebra_map_mul : σ → ι
  Z : σ → prime_residue_family
  z : σ → ℕ → ℝ
  t : ι → ℝ
  prime_measure_estimate_pos : ∀ k, 0 < t k
  card : ∀ k, (Finset.univ.filter fun α => eval_sum_elim_eq_algebra_map_mul α = k).card ≤ 2
  finite_index_condition_3 : ∀ k, R.prime_residue_bounds (fun α : {α // eval_sum_elim_eq_algebra_map_mul α = k} => Z α) fun α => z α
  homogeneous_vanishing_bound_pos : ∀ α, 0 < R.hom_100 (z α)
  eventually_norm_sub_fderiv_le_second_variable : ∀ Q : ι → ℕ → ℕ, (∀ k i, 1 ≤ Q k i) → (∀ k, R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations (Q k)) ∧ (PadicComplexValuation.fin (Q k)).depth R < t k) →
    R.residue_family_compatible_1 Z fun α => Q (eval_sum_elim_eq_algebra_map_mul α)
attribute [instance] ApproximateRootTranslations.h_loc_8188 ApproximateRootTranslations.fι ApproximateRootTranslations.h_loc_15596
noncomputable def CompatibleLieEmbedding (d : ApproximateRootTranslations R) (x : W.X) : ℝ :=
  ∑ k, d.t k * matrix_family_bilinear_form x (W.K (fun α : {α // d.eval_sum_elim_eq_algebra_map_mul α = k} => d.Z α) fun p => top R.n 1 p.2)

end ValuedEquivariantCone

noncomputable def exi_112 (n r : ℕ) : ℝ := √(32 * n / r + 64 * n ^ 2 / r ^ 2)
noncomputable def prime_scale_factor (n r : ℕ) : ℝ := 3 * √(8 * exi_112 n r + 4 * exi_112 n r ^ 2)

end Ari_102.number_field_zeta_condition

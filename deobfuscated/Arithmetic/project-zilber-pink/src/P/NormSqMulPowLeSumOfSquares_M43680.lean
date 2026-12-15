import P.ExistsSymplecticActionWithShift_M15912
import P.ExistsBoundedAnnihilatorOfAeval_M58032

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField is_admissible_matrix.galois_equivariant_correspondence_growth
open MatrixSubmoduleGeometry (eval_product_coeff_relation exists_integral_adjoint_separator exists_bounded_radical_certificate mixed_monomial_coordinate exists_fraction_of_adjoin_eq PeriodUniformization EvenAutomorphicFunctionConditions GeneratedDegreeBound Std theta_transformation_law_3 mat_110 IsRat pairing_condition_of_abs_det_le exists_positive_trace_ratio period_endomorphism_algebra projective_point_field_condition)

def Pad_200 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (t : Γ) : Prop :=
  1 ≤ t ∧ ∀ a b, ν (a + b) ≤ t * max (ν a) (ν b)
def sum_sq_norm_inner_matrix_mul_vec_eq {Γ κ : Type} [LinearOrderedCommGroupWithZero Γ] [Fintype κ] (ν : ℂ →*₀ Γ) (x : κ → ℂ) : Γ :=
  Finset.univ.sup fun i => ν (x i)
def is_dependent_over_set {κ : Type} (x : κ → ℂ) : Prop := ∀ i, IsAlgebraic ℚ (x i)
def Le {κ κ' : Type} [Fintype κ] [Fintype κ'] (e : ℕ) (x : κ → ℂ) (y : κ' → ℂ) : Prop :=
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, Pad_200 ν t → sum_sq_norm_inner_matrix_mul_vec_eq ν x ≤ t ^ e * sum_sq_norm_inner_matrix_mul_vec_eq ν y
def ArithmeticProjectorData {κ : Type} (k : Equ_100) (x : κ → ℂ) : Prop := ∀ i j, x i / x j ∈ k
def ThetaLevelHypotheses (k : Equ_100) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ k, σ a = a

def intermediate_field_relation_hypothesis : Prop := (∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ) (y : κ' → ℂ) (e : ℕ), Le e x y →
    (is_dependent_over_set y → is_dependent_over_set x) ∧ (NaturalScalarFamilyCondition y → x ≠ 0 → NaturalScalarFamilyCondition x ∧ complex_vector_height x ≤ complex_vector_height y + e)) ∧
  (∀ (κ : Type) [Fintype κ] (x : κ → ℂ), NaturalScalarFamilyCondition x → (∀ s : ℂ, s ≠ 0 → NaturalScalarFamilyCondition (s • x) ∧ complex_vector_height (s • x) = complex_vector_height x) ∧
    ∀ n : ℕ, NaturalScalarFamilyCondition (x ^ n) ∧ complex_vector_height (x ^ n) = n * complex_vector_height x) ∧
  ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ) (y : κ' → ℂ), NaturalScalarFamilyCondition x → NaturalScalarFamilyCondition y →
    NaturalScalarFamilyCondition (fun p : κ × κ' => x p.1 * y p.2) ∧ complex_vector_height (fun p : κ × κ' => x p.1 * y p.2) = complex_vector_height x + complex_vector_height y

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def vanishes_on_lifts (θ : (ι → ℝ) → ℂ) : Prop := ∀ P, ∃ c, θ (P + mat_110 c) ≠ 0
def common_quadratic_bound {r : ℕ} (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (v : Matrix ι (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℂ)
    (a : (ι → ℤ) × (Fin r → ℤ)) : ℂ :=
  PeriodUniformization E (exists_fraction_of_adjoin_eq N a.1) θ (v *ᵥ mixed_monomial_coordinate a.2) * exp ((fun j => (a.2 j : ℂ)) ⬝ᵥ S *ᵥ fun j => (a.2 j : ℂ))
def approximate_orbit_set : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g (H n r : ℕ) v S c₀,
  EvenAutomorphicFunctionConditions E J θ → theta_transformation_law_3 g E θ → vanishes_on_lifts θ → 0 < H → 0 < n → is_algebraic_of_mem_adjoin_1 E θ (4 * H) 0 c₀ ≠ 0 →
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, Pad_200 ν t →
    let ψ := fun a => sum_sq_norm_inner_matrix_mul_vec_eq ν fun c : ι → Fin (4 * H) =>
      common_quadratic_bound E θ (4 * H * n) v S (a + (fun i => ((n * c i : ℕ) : ℤ), 0)) / is_algebraic_of_mem_adjoin_1 E θ (4 * H) 0 c₀
    EvenHeightInequalities (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) (2 * H) (t ^ 2 ^ Fintype.card ι * sum_sq_norm_inner_matrix_mul_vec_eq ν ![1, 1 / 2] ^ g)
      (sum_sq_norm_inner_matrix_mul_vec_eq ν (definable_coordinate_bounds (is_algebraic_of_mem_adjoin_1 E θ (4 * H) 0))) (fun a => ν (common_quadratic_bound E θ (4 * H * n) v S a / is_algebraic_of_mem_adjoin_1 E θ (4 * H) 0 c₀)) ψ ∧ ∀ a, ψ a ≠ 0
def number_field_galois_condition_1 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g, EvenAutomorphicFunctionConditions E J θ → theta_transformation_law_3 g E θ → vanishes_on_lifts θ
def galois_field_condition : Prop := integral_differential_tensor_lattice → intermediate_field_relation_hypothesis → monomial_parameter_count_condition → approximate_orbit_set → number_field_galois_condition_1 → exists_symplectic_action_with_shift

def has_maximal_galois_displacement : Prop := ∀ (K : Equ_100) [NumberField K] [IsGalois ℚ K] (T G R C : Type) [AddCommGroup T] [Finite T] [Group G]
  [Finite G] [Fintype R] [DistribMulAction G T] (s : G →* (K ≃ₐ[ℚ] K)) (S₀ : AddSubgroup T) (w : T) (n ν d ρ : ℕ)
  (π : C → T) (Φ : R → C → K) (η ε : ℝ) (y : Fin (2 * ρ + 1) → R),
  (∀ γ : G, ∀ x ∈ S₀, γ • x ∈ S₀) → 2 ^ n • w ∈ S₀ → Nat.card {x : T // 2 • x = 0} ≤ ν →
  Module.finrank ℚ K ≤ d * Nat.card s.range → 0 ≤ η → 0 < ε → (∀ b, complex_vector_height (fun a => (Φ a b : ℂ)) ≤ η) →
  (∀ γ : G, ∃ (p : R ≃ R) (f : C ≃ C) (c : C → ℂ), ∀ b, c b ≠ 0 ∧ π (f b) = γ • π b ∧
    ∀ a, (s γ (Φ a b) : ℂ) = c b * Φ (p a) (f b)) →
  (∀ (a : Fin (2 * ρ + 1) → R) (ξ : Fin (2 * ρ + 1) → ℂ) (b : C) (j : ℤ),
    (∀ b', π b' - (π b - j • w) ∈ S₀ → ∑ i, ξ i * Φ (a i) b' = 0) →
      ‖∑ i, ξ i * Φ (a i) b‖ ≤ ε * ((∑ i, ‖ξ i‖) * ⨆ a, ‖(Φ a b : ℂ)‖)) →
  (∃ P : Finset C, P.card ≤ ρ ∧ ∀ b, π b ∈ S₀ → ∃ p ∈ P, ∃ c : ℂ, ∀ i, (Φ (y i) b : ℂ) = c * Φ (y i) p) →
  2 * ν * d * (η + Real.log (2 * ρ + 1)) < -Real.log ε →
  ∃ ξ : Fin (2 * ρ + 1) → ℂ, ξ ≠ 0 ∧ ∀ b (j : ℤ), π b - j • w ∈ S₀ → ∑ i, ξ i * Φ (y i) b = 0
def weighted_value_condition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : Equ_100) [NumberField k]
  (η : ℝ) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℤ), EvenAutomorphicFunctionConditions E J θ → 0 < N' → 1 ≤ η → 60 * R * exists_bounded_radical_certificate E J w ≤ 1 →
  (∀ σ, ThetaLevelHypotheses k σ → ∀ N, 0 < N → ∃ (u : _) (b : ι → ℤ), theta_transformation_law_1 E θ N σ u w (N' • b)) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ N ((t : ℝ) • w)) ∧ complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp η * ‖PeriodUniformization E (exists_fraction_of_adjoin_eq N' a) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a : ι → ℤ, ∑ i, ξ i * PeriodUniformization E (exists_fraction_of_adjoin_eq N' (y i)) θ (((j : ℝ) / 2 ^ n) • w + mixed_monomial_coordinate (N' • a)) = 0
def galois_extension_condition_3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ, EvenAutomorphicFunctionConditions E J θ →
  (∀ N (σ : ℂ ≃+* ℂ) u w c, 0 < N → theta_transformation_law_1 E θ N σ u w c → ∀ (q : ℤ) (l : ι → ℤ),
    theta_transformation_law_1 E θ N σ u ((q : ℝ) • w + mixed_monomial_coordinate l) (q • c + (u *ᵥ l - l))) ∧
  (vanishes_on_lifts θ → ∀ (W : Submodule ℝ (ι → ℝ)) (L : ℕ), IsRat W → W ≠ ⊥ → ∃ y : Fin L → ι → ℤ, ∀ ξ : Fin L → ℂ,
    (∀ x ∈ W, ∑ i, ξ i * PeriodUniformization E (exists_fraction_of_adjoin_eq (2 * L) (y i)) θ x = 0) → ξ = 0) ∧
  ∀ w, ∃ W, IsLeast (MatrixSubmoduleGeometry.FiberDegreeCompatibility J w) W
def equivariant_coordinate_condition_2 {r : ℕ} (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (k : Equ_100) (v : Matrix ι (Fin r) ℝ) : Prop :=
  ∀ σ, ThetaLevelHypotheses k σ → ∀ N, 0 < N → ∀ n, ∃ u c, theta_transformation_law_1 E θ N σ u (v *ᵥ mixed_monomial_coordinate n) c
def Bou_100 {r : ℕ} {κ : Type} {R : Type} [Ring R] (v : Matrix κ (Fin r) R) (Y : ℝ) : Prop := ∀ n : Fin r → ℤ,
  (∃ (e : ℕ) (a : κ → ℤ), 0 < e ∧ e • (v *ᵥ fun j => (n j : R)) = fun i => (a i : R)) → ∃ q : ℤ, q ≠ 0 ∧
    q • n ∈ Submodule.span ℤ {b : Fin r → ℤ | (∀ j, |(b j : ℝ)| ≤ Y) ∧ ∃ (e : ℕ) (a : κ → ℤ), 0 < e ∧ (e : ℝ) ≤ Y ∧
      e • (v *ᵥ fun j => (b j : R)) = fun i => (a i : R)}
def repeated_block_matrix : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M r : ℕ), 4 ∣ M → 0 < M → ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ g
  (k : Equ_100) [NumberField k] (X : ℝ) (v : Matrix ι (Fin r) ℝ), EvenAutomorphicFunctionConditions E J θ → theta_transformation_law_3 g E θ → g ≤ Fintype.card ι → Std E →
  Module.finrank ℚ k ≤ X → (∀ i j, |J i j| ≤ X) → NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ M 0) → complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M 0) ≤ X →
  (∀ j, NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ M (vᵀ j)) ∧ complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M (vᵀ j)) ≤ X) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp X * ‖is_algebraic_of_mem_adjoin_1 E θ M P a‖) → equivariant_coordinate_condition_2 E θ k v → Bou_100 v ((X + 2) ^ c)
def galois_coordinate_condition : Prop := ∀ r : ℕ, ∃ c : ℕ, ∀ (k : Equ_100) [NumberField k] (X : ℝ) (z : Fin r → ℂ), Module.finrank ℚ k ≤ X →
  (∀ j, SiegelGeometry.ex (z j) ∈ k ∧ complex_vector_height ![1, SiegelGeometry.ex (z j)] ≤ X) → Bou_100 (replicateRow Unit z) ((X + 2) ^ c)

def norm_sq_mul_pow_le_sum_of_squares (κ : Type) [DecidableEq κ] {R : Type} [Zero R] (A : Matrix ι ι R) : Matrix (ι × κ) (ι × κ) R :=
  blockDiagonal fun _ => A
def OrderedFamilyIso {κ : Type} [Fintype κ] [DecidableEq κ] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (A : Matrix (ι × κ) (ι × κ) ℤ)
    (D : ℕ) : Prop := 0 < D ∧ Aᵀ * norm_sq_mul_pow_le_sum_of_squares κ E * A = ((D : ℤ) ^ 2) • norm_sq_mul_pow_le_sum_of_squares κ E ∧ pairing_condition_of_abs_det_le A ∈ period_endomorphism_algebra (norm_sq_mul_pow_le_sum_of_squares κ J)
def LocalGeneratingSystemBounds (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
  (A : Matrix (ι × κ) (ι × κ) ℤ) (D : ℕ), OrderedFamilyIso E J A D → ∃ s : ℂ, s ≠ 0 ∧ ∀ M : ℕ, 0 < M → ∀ c : ι × κ → ℤ,
    ∃ (ζ : (ι × κ → Fin (2 * D)) → ℂ) (x : (ι × κ → Fin (2 * D)) → ι × κ → ℤ),
      (∀ m, ζ m ^ (2 * (2 * D ^ 2 * M) ^ 2) = 1) ∧ ∀ y : ι × κ → ℝ,
      s * ∏ j, PeriodUniformization E (exists_fraction_of_adjoin_eq M fun i => c (i, j)) θ (fun i => ((D : ℝ)⁻¹ • exists_positive_trace_ratio (pairing_condition_of_abs_det_le A) *ᵥ y) (i, j)) =
        ∑ m, ζ m * ∏ j, PeriodUniformization E (exists_fraction_of_adjoin_eq (2 * D ^ 2 * M) fun i => x m (i, j)) θ fun i => y (i, j)
def norm_bound_galois_field_condition : Prop := integral_block_form ∧ ∀ g, ∀ τ ∈ SiegelGeometry.exi_130 g, LocalGeneratingSystemBounds (-J (Fin g) ℤ) (-SiegelGeometry.complex_of_rooted_direction_system τ) (SiegelGeometry.finite_place_chordal_distance_properties.complex_series_value τ)
def extract_matrix_block {R : Type} (A : Matrix (ι × Fin 2) (ι × Fin 2) R) : Matrix ι ι R := of fun i j => A (i, 0) (j, 1)
def mv_polynomial_degree_bound_1 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ m c : ℕ, ∀ (E : Matrix ι ι ℤ) J (X : ℝ), GeneratedDegreeBound E J → Std E →
  0 ≤ X → projective_point_field_condition (period_endomorphism_algebra J) X → ∃ (A : Fin m → Matrix (ι × Fin 2) (ι × Fin 2) ℤ) (D : Fin m → ℕ),
    (∀ l, OrderedFamilyIso E J (A l) (D l) ∧ (D l : ℝ) ≤ (X + 2) ^ c ∧ pairing_condition_of_abs_det_le (extract_matrix_block (A l)) ∈ period_endomorphism_algebra J ∧ ∀ p q, |(A l p q : ℝ)| ≤ (X + 2) ^ c) ∧
      period_endomorphism_algebra J ⊆ Submodule.span ℚ (Set.range fun l => pairing_condition_of_abs_det_le (extract_matrix_block (A l)))
def ThetaDivisionTower : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ A (D M : ℕ) (p : ι → ℝ) (k : Equ_100),
  EvenAutomorphicFunctionConditions E J θ → vanishes_on_lifts θ → LocalGeneratingSystemBounds E J θ → OrderedFamilyIso E J A D → 0 < M → 2 ∣ M → let N := 2 * D ^ 2 * M
  let p' := (D : ℝ)⁻¹ • exists_positive_trace_ratio (pairing_condition_of_abs_det_le (extract_matrix_block A)) *ᵥ p
  (NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ N p) → NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ N 0) → NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ M p') ∧
    complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M p') ≤ complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ N p) + complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ N 0) + (2 * D) ^ (2 * Fintype.card ι)) ∧
  (SiegelGeometry.ex (1 / (2 * N ^ 2 : ℕ)) ∈ k → ArithmeticProjectorData k (is_algebraic_of_mem_adjoin_1 E θ N p) → ArithmeticProjectorData k (is_algebraic_of_mem_adjoin_1 E θ N 0) → ArithmeticProjectorData k (is_algebraic_of_mem_adjoin_1 E θ M p'))
def affine_lie_arithmetic_point_transfer : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : Equ_100) [NumberField k]
  (w : ι → ℝ) (N : ℕ), EvenAutomorphicFunctionConditions E J θ → 0 < N → (∀ σ, ThetaLevelHypotheses k σ → ∃ u b, theta_transformation_law_1 E θ N σ u w b) → ∃ k' : Equ_100,
    FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ArithmeticProjectorData k' (is_algebraic_of_mem_adjoin_1 E θ N w)
def maps_to_and_image_diameter_bound : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (r : ℕ), ∃ c : ℕ,
  ∀ (E : Matrix ι ι ℤ) J (U : Submodule ℚ (Matrix ι (Fin r) ℚ)) (D₁ D₂ : Matrix (Fin r) κ ℤ) (X : ℕ), GeneratedDegreeBound E J → Std E →
  finite_index_span_condition U X → (∀ w ∈ U, J * is_admissible_matrix.exists_positive_trace_ratio w ∈ extend_matrix_subspace ℝ U) → (∀ i j, |D₁ i j| ≤ X ∧ |D₂ i j| ≤ X) → D₂ * D₁ᵀ = 0 →
  (∀ w ∈ U, ∀ w' ∈ U, (wᵀ * pairing_condition_of_abs_det_le E * w' * (D₁ * D₁ᵀ - D₂ * D₂ᵀ).map Int.cast).trace = 0) →
  ∃ A D, OrderedFamilyIso E J A D ∧ D ≤ (X + 2) ^ c ∧ ∀ w ∈ extend_matrix_subspace ℝ U,
    (D : ℝ)⁻¹ • exists_positive_trace_ratio (pairing_condition_of_abs_det_le A) *ᵥ (fun p => (w * D₁.map (Int.cast : ℤ → ℝ)) p.1 p.2) =
      fun p => (w * D₂.map (Int.cast : ℤ → ℝ)) p.1 p.2
def number_field_polynomial_condition_47 : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∃ c : ℕ, ∀ (X : ℕ) (𝒮 : Set (Matrix m n ℤ)) (x : Matrix m n ℂ),
  (∀ i j, |(x i j).re| ≤ X) → (∀ a ∈ 𝒮, (∀ i j, |a i j| ≤ X) ∧ ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X ∧
    e * ∑ i, ∑ j, a i j * x i j = z) →
  ∃ (q : ℕ) (z : Matrix m n ℤ) (U : Submodule ℚ (Matrix m n ℚ)), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |z i j| ≤ (X + 2) ^ c) ∧
    finite_index_span_condition U ((X + 2) ^ c) ∧ (∀ w, w ∈ U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0) ∧
    (∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * (x i j + z i j / q) = 0) ∧
    ∀ (K : Type) [Field K] [CharZero K] (w : Matrix m n K), w ∈ extend_matrix_subspace K U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0

end is_admissible_matrix.complex_span_of_rational_vectors

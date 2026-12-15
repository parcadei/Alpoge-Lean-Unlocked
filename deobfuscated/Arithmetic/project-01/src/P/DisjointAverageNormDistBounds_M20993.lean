import P.DifferentialHeightData_M94968

noncomputable section

open Filter Topology Asymptotics Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector

structure ComplexOperatorData (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] where
  n : ℕ
  d : Module.End ℂ S
  (N L Λ h : S →L[ℂ] S)

variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀]

abbrev zpow_mul_mem_padic_int_iff (X : S →L[ℂ] S) : Module.End ℂ S := X.toLinearMap

namespace ComplexOperatorData
variable (P : ComplexOperatorData S)

def T : S →L[ℂ] S := P.N + I • (P.L - P.Λ)
def σ : S →L[ℂ] S := exists_combined_theta_data P.n P.T
def Q (u v : S) : ℂ := ⟪u, P.σ v⟫_ℂ
def bounded_polynomial_projection : Module.End ℂ S := zpow_mul_mem_padic_int_iff P.N * P.d - P.d * zpow_mul_mem_padic_int_iff P.N
def exists_real_invertible_intertwiner : Module.End ℂ S := (1 / 2 : ℂ) • (P.d + P.bounded_polynomial_projection)
def disjoint_average_norm_dist_bounds : Module.End ℂ S := (1 / 2 : ℂ) • (P.d - P.bounded_polynomial_projection)
def d' : Module.End ℂ S := -(zpow_mul_mem_padic_int_iff P.σ * P.d * zpow_mul_mem_padic_int_iff P.σ)
def complex_linear_endomorphism : Module.End ℂ S := -(zpow_mul_mem_padic_int_iff P.σ * P.disjoint_average_norm_dist_bounds * zpow_mul_mem_padic_int_iff P.σ)
def complex_endomorphism : Module.End ℂ S := -(zpow_mul_mem_padic_int_iff P.σ * P.exists_real_invertible_intertwiner * zpow_mul_mem_padic_int_iff P.σ)
def hypersurface_bound_of_jacobian : Subalgebra ℂ (S →L[ℂ] S) := Algebra.adjoin ℂ {P.N, P.L, P.Λ}

structure CommutingLefschetzData : Prop where
  sl : LefschetzTriple P.L P.Λ P.h
  operators_commute : Commute P.N P.L
  commute_generators : Commute P.N P.Λ
  transfer_invariant_valuation_predicate : analytic_order_condition P.n P.T
  normal_split_quotient : SplitLieQuotient (zpow_mul_mem_padic_int_iff P.N) (zpow_mul_mem_padic_int_iff P.N)
  lattice_split_quotient : SplitLieQuotient (zpow_mul_mem_padic_int_iff P.L) (zpow_mul_mem_padic_int_iff P.Λ)
  sq : P.d * P.d = 0
  LocalMatrixAlgebraData : Commute (zpow_mul_mem_padic_int_iff P.L) P.d
  hd : DifferentialHeightData (zpow_mul_mem_padic_int_iff P.h) P.d 1
  Non_101 : zpow_mul_mem_padic_int_iff P.N * P.bounded_polynomial_projection - P.bounded_polynomial_projection * zpow_mul_mem_padic_int_iff P.N = P.d
  d_skew_adjoint : ∀ u v, P.Q (P.d u) v = -P.Q u (P.d v)

structure BoundedSymmetricOperators (J : ℕ → S →L[ℂ] S) : Prop where
  symm : ∀ k u v, P.Q (J k u) v = P.Q u (J k v)
  bdd : ∃ C, ∀ k, ‖J k‖ ≤ C
  exists_commutator_bound : ∃ C, ∀ k u, ‖P.d (J k u) - J k (P.d u)‖ ≤ C * ‖u‖
  comm : ∀ b ∈ P.hypersurface_bound_of_jacobian, ∃ C, ∀ k u, ‖P.d (b (J k u) - J k (b u))‖ ≤ C * ‖u‖
  smooth : ∀ k, ∃ C, ∀ u, ‖P.d (J k u)‖ ≤ C * ‖u‖
  homotopy : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∃ A R : S →L[ℂ] S, ‖A‖ ≤ ε ∧ ‖R‖ ≤ ε ∧
    ∀ u, J k u - u = P.d (A u) + A (P.d u) + R u
  compact : ∀ k, ∀ δ > (0 : ℝ), ∃ (m : ℕ) (F : S →L[ℂ] (Fin m → ℂ)), ∀ u, ‖J k u‖ ≤ δ * ‖u‖ + ‖F u‖

def commuting_lefschetz_and_bounded_operators : Prop := P.CommutingLefschetzData ∧ ∃ J, P.BoundedSymmetricOperators J

def tensor_subspace_condition (X : Module.End ℂ S) (u : Completion S) : Prop := ∀ s : S, ⟪((X s : S) : Completion S), u⟫_ℂ = 0

def completion_submodule : Submodule ℂ (Completion S) where
  carrier := {u | tensor_subspace_condition P.d u ∧ tensor_subspace_condition P.d' u}
  add_mem' := fun hu wed_100 => ⟨fun s => by rw [inner_add_right, hu.1 s, wed_100.1 s, add_zero],
    fun s => by rw [inner_add_right, hu.2 s, wed_100.2 s, add_zero]⟩
  zero_mem' := ⟨fun _ => inner_zero_right _, fun _ => inner_zero_right _⟩
  smul_mem' := fun c _ hu => ⟨fun s => by rw [inner_smul_right, hu.1 s, mul_zero],
    fun s => by rw [inner_smul_right, hu.2 s, mul_zero]⟩

def TwoPointTestFunction (X : Module.End ℂ S) (u a : Completion S) : Prop := ∃ s : ℕ → S,
  Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u) ∧ Tendsto (fun j => ((X (s j) : S) : Completion S)) atTop (𝓝 a)

def completion_point_condition (u : Completion S) : Prop := ∃ s : ℕ → S, Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u) ∧
  ∀ X ∈ [P.exists_real_invertible_intertwiner, P.disjoint_average_norm_dist_bounds, P.complex_linear_endomorphism, P.complex_endomorphism], Tendsto (fun j => X (s j)) atTop (𝓝 0)

def IntegralDifferentialBasis {r : ℕ} (b : Fin r → Completion S) : Prop := Orthonormal ℂ b ∧ Submodule.span ℂ (Set.range b) = P.completion_submodule

def operator_compatibility (X : Module.End ℂ S) (y : S →L[ℂ] S) : Prop := ∃ w : S →L[ℂ] S, zpow_mul_mem_padic_int_iff y = X * zpow_mul_mem_padic_int_iff w + zpow_mul_mem_padic_int_iff w * X

structure ContinuousOperatorIsomorphism (P₀ : ComplexOperatorData S₀) (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) : Prop where
  n_eq : P.n = P₀.n
  left : ∀ u, e' (e u) = u
  right : ∀ u, e (e' u) = u
  d : ∀ u, e (P.d u) = P₀.d (e u)
  h : ∀ u, e (P.h u) = P₀.h (e u)
  Q : ∀ u v, P₀.Q (e u) (e v) = P.Q u v

end ComplexOperatorData

open ComplexOperatorData

def co {r : ℕ} (b : Fin r → Completion S) (u : Completion S) : Fin r → ℂ := fun i => ⟪b i, u⟫_ℂ
def operator_matrix_linear_map {r₀ r : ℕ} (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) :
    (S →L[ℂ] S₀) →ₗ[ℂ] Matrix (Fin r₀) (Fin r) ℂ where
  toFun X := Matrix.of fun i j => ⟪b₀ i, X.completion (b j)⟫_ℂ
  map_add' X Y := by
    ext i j
    have : (X + Y).completion (b j) = X.completion (b j) + Y.completion (b j) := by
      induction b j using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih a => simp [Completion.coe_add]
    simp [this, inner_add_right]
  map_smul' c X := by
    ext i j
    have : (c • X).completion (b j) = c • X.completion (b j) := by
      induction b j using Completion.induction_on with
      | hp => exact isClosed_eq (c • X).completion.continuous (c • X.completion).continuous
      | ih a => simp [Completion.coe_smul]
    simp [this, inner_smul_right]
abbrev completion_tuple {r : ℕ} (b : Fin r → Completion S) := operator_matrix_linear_map b b

def compare_local_sections (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y : S →L[ℂ] S) : S₀ →L[ℂ] S₀ := e ∘L y ∘L e'

def rep {r₀ r : ℕ} (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S)
    (j : Fin r₀) : Completion S₀ := e.completion (∑ i, operator_matrix_linear_map b b₀ e' i j • b i)

def operator_predicate (p : ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (_P : ComplexOperatorData S), Prop) : Prop :=
  ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (P : ComplexOperatorData S), p S P

def continuous_matrix_condition_1 : Prop := operator_predicate fun _ _ _ P => P.CommutingLefschetzData → AdjointDifferentialPairs P.disjoint_average_norm_dist_bounds P.complex_endomorphism P.exists_real_invertible_intertwiner P.complex_linear_endomorphism ∧ P.d = P.exists_real_invertible_intertwiner + P.disjoint_average_norm_dist_bounds ∧
  P.d' = P.complex_linear_endomorphism + P.complex_endomorphism ∧ SplitLieQuotient (zpow_mul_mem_padic_int_iff P.σ) (zpow_mul_mem_padic_int_iff P.σ) ∧ P.σ * P.σ = 1 ∧ P.σ ∈ P.hypersurface_bound_of_jacobian ∧ P.h ∈ P.hypersurface_bound_of_jacobian ∧
  DifferentialHeightData (zpow_mul_mem_padic_int_iff P.N) P.exists_real_invertible_intertwiner 1 ∧ DifferentialHeightData (zpow_mul_mem_padic_int_iff P.N) P.disjoint_average_norm_dist_bounds (-1) ∧ DifferentialHeightData (zpow_mul_mem_padic_int_iff P.h) P.exists_real_invertible_intertwiner 1 ∧ DifferentialHeightData (zpow_mul_mem_padic_int_iff P.h) P.disjoint_average_norm_dist_bounds 1 ∧
  Commute (zpow_mul_mem_padic_int_iff P.L) P.exists_real_invertible_intertwiner ∧ Commute (zpow_mul_mem_padic_int_iff P.L) P.disjoint_average_norm_dist_bounds ∧
  zpow_mul_mem_padic_int_iff P.Λ * P.disjoint_average_norm_dist_bounds - P.disjoint_average_norm_dist_bounds * zpow_mul_mem_padic_int_iff P.Λ = -I • P.complex_linear_endomorphism ∧ zpow_mul_mem_padic_int_iff P.Λ * P.exists_real_invertible_intertwiner - P.exists_real_invertible_intertwiner * zpow_mul_mem_padic_int_iff P.Λ = I • P.complex_endomorphism ∧
  (∀ y ∈ P.hypersurface_bound_of_jacobian, ∃ y' ∈ P.hypersurface_bound_of_jacobian, SplitLieQuotient (zpow_mul_mem_padic_int_iff y) (zpow_mul_mem_padic_int_iff y')) ∧
  ∀ u, ‖(P.d + P.d') u‖ ^ 2 = ‖P.d u‖ ^ 2 + ‖P.d' u‖ ^ 2 ∧ ‖(P.disjoint_average_norm_dist_bounds + P.complex_endomorphism) u‖ ^ 2 = ‖P.disjoint_average_norm_dist_bounds u‖ ^ 2 + ‖P.complex_endomorphism u‖ ^ 2 ∧
    ‖(P.exists_real_invertible_intertwiner + P.complex_linear_endomorphism) u‖ ^ 2 = ‖P.exists_real_invertible_intertwiner u‖ ^ 2 + ‖P.complex_linear_endomorphism u‖ ^ 2 ∧
    ‖(P.d + P.d') u‖ ^ 2 = 2 * ‖(P.disjoint_average_norm_dist_bounds + P.complex_endomorphism) u‖ ^ 2 ∧ ‖(P.exists_real_invertible_intertwiner + P.complex_linear_endomorphism) u‖ = ‖(P.disjoint_average_norm_dist_bounds + P.complex_endomorphism) u‖

def two_point_test_of_tensor_subspace : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (X : Module.End ℂ S)
  (J J' : ℕ → S →L[ℂ] S), SplitLieQuotient X X → (∀ k, SplitLieQuotient (zpow_mul_mem_padic_int_iff (J k)) (zpow_mul_mem_padic_int_iff (J' k))) → (∃ C, ∀ k, ‖J k‖ ≤ C) →
  (∀ s s', Tendsto (fun k => ⟪s', J k s⟫_ℂ) atTop (𝓝 ⟪s', s⟫_ℂ)) → (∀ k, ∃ C, ∀ u, ‖X (J k u)‖ ≤ C * ‖u‖) →
  (∃ C, ∀ k u, ‖X (J k u) - J k (X u)‖ ≤ C * ‖u‖) → ∀ u, tensor_subspace_condition X u → TwoPointTestFunction X u 0

def matrix_continuity_condition : Prop := operator_predicate fun _ _ _ P => P.commuting_lefschetz_and_bounded_operators →
  (∀ u, (u ∈ P.completion_submodule ↔ P.completion_point_condition u) ∧ (u ∈ P.completion_submodule ↔ tensor_subspace_condition (P.disjoint_average_norm_dist_bounds + P.complex_endomorphism) u) ∧ (u ∈ P.completion_submodule ↔ tensor_subspace_condition (P.exists_real_invertible_intertwiner + P.complex_linear_endomorphism) u) ∧
    (u ∈ P.completion_submodule ↔ tensor_subspace_condition (P.d + P.d') u)) ∧ ∀ y ∈ P.hypersurface_bound_of_jacobian, ∀ u ∈ P.completion_submodule, y.completion u ∈ P.completion_submodule

def completion_basis_and_distance_bound : Prop := operator_predicate fun S _ _ P => P.commuting_lefschetz_and_bounded_operators → FiniteDimensional ℂ P.completion_submodule ∧
  (∃ b : Fin (Module.finrank ℂ P.completion_submodule) → Completion S, P.IntegralDifferentialBasis b) ∧
  ∃ C, ∀ s : S, ∃ k ∈ P.completion_submodule, ‖(s : Completion S) - k‖ ≤ C * ‖(P.d + P.d') s‖

def matrix_continuity_condition_4 : Prop := operator_predicate fun _ _ _ P => P.commuting_lefschetz_and_bounded_operators → ∀ a ∈ P.completion_submoduleᗮ,
  ∀ X ∈ [(P.d, P.d'), (P.exists_real_invertible_intertwiner, P.complex_linear_endomorphism), (P.disjoint_average_norm_dist_bounds, P.complex_endomorphism)], tensor_subspace_condition X.2 a → ∃ u ∈ P.completion_submoduleᗮ, TwoPointTestFunction X.1 u a

def matrix_continuity_condition_1 : Prop := operator_predicate fun S _ _ P => P.commuting_lefschetz_and_bounded_operators → ∀ (r : ℕ) (b : Fin r → Completion S), P.IntegralDifferentialBasis b →
  r = Module.finrank ℂ P.completion_submodule ∧ completion_tuple b 1 = 1 ∧
  (∀ y ∈ P.hypersurface_bound_of_jacobian, (∀ x, completion_tuple b (y * x) = completion_tuple b y * completion_tuple b x ∧ completion_tuple b (x * y) = completion_tuple b x * completion_tuple b y) ∧
    ∀ u, co b (y.completion u) = completion_tuple b y *ᵥ co b u) ∧
  (∀ x x', SplitLieQuotient (zpow_mul_mem_padic_int_iff x) (zpow_mul_mem_padic_int_iff x') → completion_tuple b x' = (completion_tuple b x)ᴴ) ∧ analytic_order_condition P.n (completion_tuple b P.T) ∧ completion_tuple b P.σ = exists_combined_theta_data P.n (completion_tuple b P.T) ∧
  LefschetzTriple (completion_tuple b P.L) (completion_tuple b P.Λ) (completion_tuple b P.h) ∧
  (∀ u, exists_bounded_radical_certificate (co b u) ≤ ‖u‖ ^ 2 ∧ (u ∈ P.completion_submodule → exists_bounded_radical_certificate (co b u) = ‖u‖ ^ 2) ∧ (co b u = 0 ↔ u ∈ P.completion_submoduleᗮ)) ∧
  (∀ x β, exists_bounded_radical_certificate (completion_tuple b x *ᵥ β) ≤ ‖x‖ ^ 2 * exists_bounded_radical_certificate β) ∧
  (∀ X ∈ [P.d, P.exists_real_invertible_intertwiner, P.disjoint_average_norm_dist_bounds], (∀ s : S, co b (X s : S) = 0) ∧ (∀ y, operator_compatibility X y → completion_tuple b y = 0) ∧
    ∀ (x : S →L[ℂ] S) (s : S), Commute (zpow_mul_mem_padic_int_iff x) X → X s = 0 → co b (x s : S) = completion_tuple b x *ᵥ co b s) ∧
  ∀ s : S, P.d s = 0 → P.T s = (P.n : ℂ) • s → (s : Completion S) ∈ P.completion_submodule

def operator_comparison_condition (p : ∀ (S S₀ : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀]
    [InnerProductSpace ℂ S₀] (_P : ComplexOperatorData S) (h_arg_2812 : ComplexOperatorData S₀) (_e : S →L[ℂ] S₀) (h_arg_14645 : S₀ →L[ℂ] S) (r r₀ : ℕ)
    (_b : Fin r → Completion S) (h_arg_12759 : Fin r₀ → Completion S₀), Prop) : Prop :=
  operator_predicate fun S _ _ P => operator_predicate fun S₀ _ _ P₀ => ∀ e e' r r₀ b b₀, P.commuting_lefschetz_and_bounded_operators → P₀.commuting_lefschetz_and_bounded_operators → P.ContinuousOperatorIsomorphism P₀ e e' →
    P.IntegralDifferentialBasis b → P₀.IntegralDifferentialBasis b₀ → p S S₀ P P₀ e e' r r₀ b b₀

def matrix_family_continuity_condition : Prop := operator_comparison_condition fun S _ _ _ _ _ P P₀ e e' r r₀ b b₀ => r = r₀ ∧ operator_matrix_linear_map b₀ b e * operator_matrix_linear_map b b₀ e' = 1 ∧
  operator_matrix_linear_map b b₀ e' * operator_matrix_linear_map b₀ b e = 1 ∧ (operator_matrix_linear_map b b₀ e')ᴴ * completion_tuple b P.σ * operator_matrix_linear_map b b₀ e' = completion_tuple b₀ P₀.σ ∧
  (∀ s : S, P.d s = 0 → co b₀ (e s : _) = operator_matrix_linear_map b₀ b e *ᵥ co b s) ∧
  (∀ y i j, (completion_tuple b₀ P₀.σ * (operator_matrix_linear_map b₀ b e * completion_tuple b y * operator_matrix_linear_map b b₀ e')) i j =
    ⟪rep b₀ b e e' i, (P₀.σ * compare_local_sections e e' y).completion (rep b₀ b e e' j)⟫_ℂ) ∧
  (∀ j, (∃ u, TwoPointTestFunction P₀.d u (rep b₀ b e e' j - b₀ j)) ∧
    ∀ y ∈ P.hypersurface_bound_of_jacobian, TwoPointTestFunction P₀.d ((compare_local_sections e e' y).completion (rep b₀ b e e' j)) 0) ∧
  (operator_compatibility P₀.d (compare_local_sections e e' P.L - P₀.L) → operator_matrix_linear_map b₀ b e * completion_tuple b P.L * operator_matrix_linear_map b b₀ e' = completion_tuple b₀ P₀.L ∧
    operator_matrix_linear_map b₀ b e * completion_tuple b P.Λ * operator_matrix_linear_map b b₀ e' = completion_tuple b₀ P₀.Λ)

def operator_matrix_transport_and_adjoint : Prop := operator_comparison_condition fun S _ _ _ _ _ P P₀ e e' _ _ b b₀ => compare_local_sections e e' P.N = P₀.N →
  operator_matrix_linear_map b₀ b e * completion_tuple b P.N * operator_matrix_linear_map b b₀ e' = completion_tuple b₀ P₀.N ∧
  (∀ x, Commute (zpow_mul_mem_padic_int_iff x) P.disjoint_average_norm_dist_bounds → operator_matrix_linear_map b₀ b e * completion_tuple b x * operator_matrix_linear_map b b₀ e' = completion_tuple b₀ (compare_local_sections e e' x)) ∧
  (∀ s : S, P.disjoint_average_norm_dist_bounds s = 0 → co b₀ (e s : _) = operator_matrix_linear_map b₀ b e *ᵥ co b s) ∧
  (operator_compatibility P₀.d (compare_local_sections e e' P.L - P₀.L) → operator_matrix_linear_map b b₀ e' = (operator_matrix_linear_map b₀ b e)ᴴ)

structure HilbertFamilyComparison {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (O : Set B) {S : B → Type}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)] (P : ∀ t, ComplexOperatorData (S t))
    (x x' : ∀ t, B → S t →L[ℂ] S t) (P₀ : ComplexOperatorData S₀) (e : ∀ t, S t →L[ℂ] S₀) (e' : ∀ t, S₀ →L[ℂ] S t) : Prop where
  isOpen : IsOpen O
  matrix_continuity_2 : P₀.commuting_lefschetz_and_bounded_operators
  pack : ∀ t ∈ O, (P t).commuting_lefschetz_and_bounded_operators
  iso : ∀ t ∈ O, (P t).ContinuousOperatorIsomorphism P₀ (e t) (e' t)
  cls : ∀ t ∈ O, operator_compatibility P₀.d (compare_local_sections (e t) (e' t) (P t).L - P₀.L)
  cont : ContinuousOn (fun t => compare_local_sections (e t) (e' t) (P t).σ) O
  wt : ∀ t ∈ O, ∀ v, DifferentialHeightData (P t).N (x t v) (-2)
  adj : ∀ t ∈ O, ∀ v u w, (P t).Q (x t v u) w = (P t).Q u (x' t v w)
  deriv : ∀ s ∈ O, norm_condition_at (fun t => compare_local_sections (e t) (e' t) (P t).N - compare_local_sections (e s) (e' s) (P s).N -
    (2 : ℂ) • compare_local_sections (e s) (e' s) (x s (t - s) + x' s (t - s))) s

def operator_family_condition (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] (h_arg_10313 : Set B) (S : B → Type)
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)] (_P : ∀ t, ComplexOperatorData (S t))
    (_x : ∀ t, B → S t →L[ℂ] S t) (S₀ : Type) [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] (h_arg_2812 : ComplexOperatorData S₀)
    (_e : ∀ t, S t →L[ℂ] S₀) (h_arg_14645 : ∀ t, S₀ →L[ℂ] S t) (r : ℕ) (_b : ∀ t, Fin r → Completion (S t))
    (h_arg_12759 : Fin r → Completion S₀), Prop) : Prop :=
  finite_dimensional_space_principle fun B _ _ _ => operator_predicate fun S₀ _ _ P₀ => ∀ (O : Set B) (S : B → Type) [∀ t, NormedAddCommGroup (S t)]
    [∀ t, InnerProductSpace ℂ (S t)] (P : ∀ t, ComplexOperatorData (S t)) (x x' : ∀ t, B → S t →L[ℂ] S t) e e' r b b₀,
    HilbertFamilyComparison O P x x' P₀ e e' → (∀ t ∈ O, (P t).IntegralDifferentialBasis (b t)) → P₀.IntegralDifferentialBasis b₀ → p B O S P x S₀ P₀ e e' r b b₀

def continuous_on_rep_coordinates : Prop := operator_family_condition fun _ _ _ _ O _ _ _ _ _ _ _ _ _ e e' _ b b₀ =>
  ∀ j, ContinuousOn (fun t => rep b₀ (b t) (e t) (e' t) j) O

def flat_graded_frame_of_operator_bounds : Prop := operator_family_condition fun B _ _ _ O _ _ _ P x _ _ _ P₀ e e' r b b₀ =>
  ∀ θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ, (∀ t ∈ O, ∀ v, θ t v = completion_tuple (b t) (x t v)) →
    (∀ s ∈ O, ∃ C, ∀ v, ‖x s v‖ ≤ C * ‖v‖) →
    FlatGradedFrame entrywise_little_o_sub P₀.n O (fun t => completion_tuple (b t) (P t).T) θ (fun t => operator_matrix_linear_map b₀ (b t) (e t)) fun t => operator_matrix_linear_map (b t) b₀ (e' t)

end ProjectiveVarieties_1.centralizes_rational_vector

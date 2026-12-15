import Mathlib
import P.ExistsUniformValuationBoundOfIsAlgebra_M68187
import P.CoordinateFieldVariable_M20576
import P.ExistsIntegralCommutatorExpansion_M78230
import P.ChartDerivativeEq_M29894

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace differential_continuity_condition_7

open Filter NumberField IsDedekindDomain EllipticFunctionArithmetic residue_matrix_condition_6 differentiable_map_condition_3
open AnalyticFieldExtensions_1.Z (hyp analytic_on_complex_ball analytic_parameter_space analytic_field_bound_1)

noncomputable section

structure Base : Prop where
  evr_100 : vector_submodule_of_matrix
  blm_100 : differential_field_condition_11
  def_100 : block_matrix_data
  par_102 : coordinate_norm_bound_1
  auxiliary_height_bound : differential_field_condition_1
  polynomial_matrix_data_1 : number_field_dedekind_domain_condition_1
  ideal_polynomial_data : analytic_slice_decomposition
  ext : intermediate_field_matrix_condition_4
  res : analytic_map_differential_bound
  affine_relation_system_and : uniform_valuation_power_relation_condition
  p1 : scaled_corrections_mem_valuation_subring
  p2 : BinaryPolynomial_1
  projection_eq_of_bracket_eq_zero : finite_place_chordal_distance_properties
  transpose_mul_form_eq_form_mul : height_condition_finitely_generated_subfield
  meromorphic_data : log_discr_le_finrank_sq_mul_sum_log_primes
  mul_pow_add_sq_le : differentiable_map_condition_3.coordinate_valuation_1
  polynomial_comparison : differentiable_map_condition_3.residue_comparison_index_condition
  t2 : differentiable_map_condition_3.adjoint_translation_formula
  matrix_submodule_bound_combined : differentiable_map_condition_3.AdjointGeneratingTriple

open Classical in
def relation_submodule {α : Type} (subgroup_set_condition : α → Prop) (R : α → α → Prop) : Submodule ℤ (α → ℤ) :=
  Submodule.span ℤ ({v | ∃ i, subgroup_set_condition i ∧ v = Pi.single i 1} ∪
    {v | ∃ i k, R i k ∧ v = Pi.single i 1 - Pi.single k 1})

def supported_integer_submodule {α : Type} (T : Finset α) : Submodule ℤ (α → ℤ) := relation_submodule (fun i => i ∈ T) fun i k => i = k

def complex_integer_relation_submodule {α : Type} (x : α → ℂ) : Submodule ℤ (α → ℤ) :=
  relation_submodule (fun i => IsCM_1 (x i)) fun i k => ∃ N, complex_polynomial_relation N (x i) (x k)

def complex_integer_relation_lattice {α : Type} (x : α → ℂ) : Submodule ℤ (α → ℤ) :=
  relation_submodule (fun i => IsAlgebraic ℚ (x i)) fun i k => ∃ N, complex_polynomial_relation N (x i) (x k)

def eventually_related_coordinate_pair {α : Type} (x : ℕ → α → ℂ) (i k : α) : Prop := ∃ N, ∀ᶠ m in hyp, complex_polynomial_relation N (x m i) (x m k)

def eventual_cm_relation_submodule {α : Type} (x : ℕ → α → ℂ) : Submodule ℤ (α → ℤ) :=
  relation_submodule (fun i => ∃ c, IsCM_1 c ∧ ∀ᶠ m in hyp, x m i = c) (eventually_related_coordinate_pair x)

def eventual_algebraicity_relation_submodule {α : Type} (x : ℕ → α → ℂ) : Submodule ℤ (α → ℤ) :=
  relation_submodule (fun i => ∀ᶠ m in hyp, IsAlgebraic ℚ (x m i)) (eventually_related_coordinate_pair x)

def complex_of_rooted_direction_system {α : Type} (x : α → Alg_100) : α → ℂ := fun i => (x i : ℂ)

def thi_100 {F α ι : Type} (x : ℕ → α → F) (y : ℕ → ι → F) : ℕ → α ⊕ ι → F := fun m => Sum.elim (x m) (y m)

def log_product_ratio_le_matrix_bound {a n : ℕ} (x : ℕ → Fin a → Alg_100) (y : ℕ → Fin n → Alg_100) (m : ℕ) : ℕ := coefficient_bound_of_algebraic_independence (thi_100 x y m) + 2
def adjoint_intertwining {a n : ℕ} (x : ℕ → Fin a → Alg_100) (y : ℕ → Fin n → Alg_100) (m : ℕ) : ℝ := perfect_field_interpolant (x m) + perfect_field_interpolant (y m)

def relation_rank_condition (a n : ℕ) : Prop :=
  ∀ (x : ℕ → Fin a → Alg_100) (y : ℕ → Fin n → Alg_100), (∀ m, vanishes_on_lifts (y m)) → eventual_cm_relation_submodule (fun m => complex_of_rooted_direction_system (x m)) = ⊥ →
    valuation_subspace_1 y = ⊥ → ∀ᶠ m in hyp, lattice_index (complex_integer_relation_submodule (complex_of_rooted_direction_system (x m))) + lattice_index (CompatibleLieEmbedding (y m)) ≤ total_degree_aeval_le_sq ℚ (optional_place_transition (thi_100 x y))

def algebraic_sequence_condition_4 {a n : ℕ} (x : ℕ → Fin a → Alg_100) (y : ℕ → Fin n → Alg_100) : Prop :=
  ∀ (T : Finset (Fin a)) (k : ℕ) (b : Fin k → Fin n → ℤ), (T ≠ Finset.univ ∨ k < n) →
    LinearIndependent ℤ b → ∀ᶠ m in hyp, total_degree_aeval_le_sq ℚ (optional_place_transition (thi_100 x y)) + T.card + k <
      total_degree_aeval_le_sq ℚ (optional_place_transition (thi_100 (fun m (i : T) => x m i) fun m => exists_uniform_valuation_bound_of_is_algebraic b (y m))) + lattice_index (supported_integer_submodule T ⊔ complex_integer_relation_submodule (complex_of_rooted_direction_system (x m))) +
        lattice_index (Submodule.span ℤ (Set.range b) ⊔ CompatibleLieEmbedding (y m))

def algebraic_vector_sequence_pair_condition {a n : ℕ} (x : ℕ → Fin a → Alg_100) (y : ℕ → Fin n → Alg_100) : Prop :=
  0 < a + n ∧ (∀ m, vanishes_on_lifts (y m)) ∧ eventual_cm_relation_submodule (fun m => complex_of_rooted_direction_system (x m)) = ⊥ ∧ valuation_subspace_1 y = ⊥ ∧ algebraic_sequence_condition_4 x y

def exists_analytic_field_bound : Prop := ∃ c κ : ℝ, analytic_field_bound_1 c κ

open Classical in
def exists_symplectic_action_with_shift : Prop :=
  ∀ (α : Type) [Fintype α] (subgroup_set_condition : α → Prop) (R : α → α → Prop), Equivalence R →
    (∀ i k, R i k → subgroup_set_condition i → subgroup_set_condition k) →
    (∀ v : α → ℤ, v ∈ relation_submodule subgroup_set_condition R ↔ ∀ i, ¬ subgroup_set_condition i → ∑ k ∈ Finset.univ.filter (fun k => R i k), v k = 0) ∧
    (∃ T : Finset α, (∀ i ∈ T, ¬ subgroup_set_condition i) ∧ (∀ i ∈ T, ∀ k ∈ T, R i k → i = k) ∧
      ∀ i, ¬ subgroup_set_condition i → ∃ k ∈ T, R k i) ∧
    (∀ T : Finset α, (∀ i ∈ T, ¬ subgroup_set_condition i) → (∀ i ∈ T, ∀ k ∈ T, R i k → i = k) →
      T.card + lattice_index (relation_submodule subgroup_set_condition R) ≤ Fintype.card α) ∧
    (∀ T : Finset α, (∀ i, ¬ subgroup_set_condition i → ∃ k ∈ T, R k i) → Fintype.card α ≤ T.card + lattice_index (relation_submodule subgroup_set_condition R)) ∧
    ∀ T : Finset α, lattice_index (supported_integer_submodule T) = T.card ∧
      supported_integer_submodule T ⊔ relation_submodule subgroup_set_condition R = relation_submodule (fun i => subgroup_set_condition i ∨ ∃ k ∈ T, R k i) R ∧
      lattice_index (supported_integer_submodule T ⊓ relation_submodule subgroup_set_condition R) = lattice_index (relation_submodule (fun i : T => subgroup_set_condition i) fun i k : T => R i k)

def complex_binary_matrix : Prop :=
  (∀ x : ℂ, complex_polynomial_relation 1 x x) ∧ (∀ N x y, complex_polynomial_relation N x y → complex_polynomial_relation N y x ∧ 1 ≤ N ∧ (IsCM_1 x ↔ IsCM_1 y) ∧
    (IsAlgebraic ℚ x ↔ IsAlgebraic ℚ y)) ∧
  (∀ N M x y w, complex_polynomial_relation N x y → complex_polynomial_relation M y w → ∃ K ≤ N * M, complex_polynomial_relation K x w) ∧
  (∀ N x, {y | complex_polynomial_relation N x y}.Finite ∧ {y | complex_polynomial_relation N x y}.ncard ≤ N ^ 4) ∧
  (∀ x, (IsCM_1 x ↔ ∃ N, 2 ≤ N ∧ complex_polynomial_relation N x x) ∧ (IsCM_1 x → IsAlgebraic ℚ x)) ∧
  (∀ N, 2 ≤ N → {x | complex_polynomial_relation N x x}.Finite) ∧
  (∀ (σ : map_111) (x y : Alg_100) (N : ℕ), (complex_polynomial_relation N (σ x : Alg_100) (σ y : Alg_100) ↔ complex_polynomial_relation N x y) ∧
    (IsCM_1 (σ x : Alg_100) ↔ IsCM_1 x)) ∧
  ∀ (α : Type) [Fintype α] (x : ℕ → α → ℂ), Equivalence (eventually_related_coordinate_pair x) ∧
    (∀ i k, eventually_related_coordinate_pair x i k → (∃ c, IsCM_1 c ∧ ∀ᶠ m in hyp, x m i = c) → ∃ c, IsCM_1 c ∧ ∀ᶠ m in hyp, x m k = c) ∧
    (∀ᶠ m in hyp, eventual_cm_relation_submodule x ≤ complex_integer_relation_submodule (x m)) ∧ ∀ᶠ m in hyp, eventual_algebraicity_relation_submodule x ≤ complex_integer_relation_lattice (x m)

def even_theta_relations_compatibility : Prop :=
  ∃ (c : ℕ) (Φ : ℕ → MvPolynomial (Fin 2) ℤ), ∀ N, 1 ≤ N → residue_matrix_condition_6.G.BoundedCoefficientFamily (Φ N) ((N + 1) ^ c) ∧
    (∀ x y : ℂ, MvPolynomial.aeval ![x, y] (Φ N) = 0 ↔ complex_polynomial_relation N x y) ∧
    ∀ (E : Type) [Field E] [CharZero E] (u v : E), MvPolynomial.aeval ![u, v] (Φ N) = 0 →
      IsAlgebraic (IntermediateField.adjoin ℚ {u}) v

def integral_block_form : Prop :=
  (∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E] [Fintype ι]
    [Fintype κ] [Fintype π] (p : π → E) (P : ι → E) (c : κ → E),
    (∀ l, c l ∈ IntermediateField.adjoin ℚ (Set.range P)) →
    (∀ l, IsAlgebraic (IntermediateField.adjoin C (Set.range p)) (c l)) →
      total_degree_aeval_le_sq C (Sum.elim p P) + total_degree_aeval_le_sq ℚ c ≤ total_degree_aeval_le_sq C p + total_degree_aeval_le_sq ℚ P) ∧
  ∀ (E E' α ι τ κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype α] [Fintype ι]
    [Fintype τ] [Fintype κ] (x : α → E) (y : ι → E) (x' : α → E') (y' : ι → E') (f : τ → α)
    (b : κ → ι → ℤ), vanishes_on_lifts y → vanishes_on_lifts y' → (∀ G : MvPolynomial (α ⊕ ι) ℤ,
      MvPolynomial.aeval (Sum.elim x y) G = 0 ↔ MvPolynomial.aeval (Sum.elim x' y') G = 0) →
      total_degree_aeval_le_sq ℚ (Sum.elim (x ∘ f) (exists_uniform_valuation_bound_of_is_algebraic b y)) = total_degree_aeval_le_sq ℚ (Sum.elim (x' ∘ f) (exists_uniform_valuation_bound_of_is_algebraic b y')) ∧
        total_degree_aeval_le_sq ℚ (Sum.elim x y) = total_degree_aeval_le_sq ℚ (Sum.elim x' y')

def dedekind_model_condition_3 : Prop :=
  (exists_analytic_field_bound → ∃ j : ℕ, ∀ (ι : Type) [Fintype ι] (P : ι → Alg_100) (i k : ι),
    (∀ N, ¬ IsCM_1 (P i) → complex_polynomial_relation N (P i) (P k) → N ≤ (coefficient_bound_of_algebraic_independence P + 2) ^ j) ∧
    (IsCM_1 (P i) → affineHeight_1 (P i) ≤ ((coefficient_bound_of_algebraic_independence P : ℝ) + 2) ^ j ∧ ∃ N, 2 ≤ N ∧ N ≤ (coefficient_bound_of_algebraic_independence P + 2) ^ j ∧ complex_polynomial_relation N (P i) (P i))) ∧
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (l : F), l ≠ 0 → l ≠ 1 →
    affineHeight_1 (AnalyticFieldExtensions_1.S.symmetric_lift_of_box l) ≤ 20 * (affineHeight_1 l + 1) ∧ affineHeight_1 l ≤ 100 * (affineHeight_1 (AnalyticFieldExtensions_1.S.symmetric_lift_of_box l) + 1)

def threshold_subspace_1 : Prop := affine_height_ratio_bound → exists_analytic_field_bound

def arithmetic_sequence_hypothesis : Prop := Base → integral_block_form
def coordinate_sequence_hypothesis : Prop := Base → complex_binary_matrix → even_theta_relations_compatibility → dedekind_model_condition_3
def algebraic_point_condition : Prop := Base → threshold_subspace_1

def ramanujan_system_rank_or_dependence : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (τ ι L : Type) [Fintype τ] [Fintype ι] [Fintype L] (t P Q R : τ → F) (η : ι → F) (c : L → ι → C)
      (w : L → F), (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) → vanishes_on_lifts η →
      (∀ lam : L → C, (∑ l, lam l • c l) ∈ exists_polynomial_span_expansion C (integer_relation_lattice_over_base C η) → lam = 0) →
      (∀ l, D (w l) = ∑ i, c l i • (D (η i) / η i)) → (Nonempty τ ∨ ∃ i, D (η i) ≠ 0) →
      Fintype.card τ + Fintype.card L + 1 ≤ total_degree_aeval_le_sq C (Sum.elim t w) + total_degree_aeval_le_sq C (Sum.elim (AnalyticFieldExtensions_1.coordinate_combination Q R) η) ∨
        ∃ i k : τ, i ≠ k ∧ AnalyticFieldExtensions_1.exi_111 C ({t i, t k} : Set F) ≤ 1 ∧
          AnalyticFieldExtensions_1.exi_111 C ({AnalyticFieldExtensions_1.coordinate_combination Q R i, AnalyticFieldExtensions_1.coordinate_combination Q R k} : Set F) ≤ 1

instance is_domain_analytic_on_ball : IsDomain analytic_on_complex_ball := AnalyticFieldExtensions_1.Z.AnalyticPolynomial_4.analytic_zero_bound

abbrev intertwining_condition : Type := FractionRing analytic_on_complex_ball

def toM {κ : Type} (f : κ → analytic_on_complex_ball) : κ → intertwining_condition := fun i => algebraMap analytic_on_complex_ball intertwining_condition (f i)

def BoundedProjectionData (f : analytic_on_complex_ball) : Prop := ∃ c : ℂ, ∀ s : analytic_parameter_space, (f : analytic_parameter_space → ℂ) s = c

def siegel_uniformization_1 {α ι : Type} (z x : α → analytic_on_complex_ball) (w η : ι → analytic_on_complex_ball) : Prop :=
  (∀ i (s : analytic_parameter_space), 0 < ((z i : analytic_parameter_space → ℂ) s).im ∧ (x i : analytic_parameter_space → ℂ) s = AnalyticFieldExtensions_1.complex_differential_factor ((z i : analytic_parameter_space → ℂ) s)) ∧
    ∀ j (s : analytic_parameter_space), (η j : analytic_parameter_space → ℂ) s = AnalyticFieldExtensions_1.F.eval_product_coeff_relation ((w j : analytic_parameter_space → ℂ) s)

def relation_lattice_condition : Prop :=
  ∀ (τ ι L : Type) [Fintype τ] [Fintype ι] [Fintype L] (z x : ℕ → τ → analytic_on_complex_ball) (w η : ℕ → ι → analytic_on_complex_ball)
    (c : L → ι → ℤ), (∀ᶠ m in hyp, siegel_uniformization_1 (z m) (x m) (w m) (η m) ∧ ∀ i, ¬ BoundedProjectionData (z m i)) →
    (∀ i k N, i ≠ k → ¬ ∀ᶠ m in hyp, ∀ s : analytic_parameter_space, complex_polynomial_relation N ((x m i : analytic_parameter_space → ℂ) s) ((x m k : analytic_parameter_space → ℂ) s)) →
    (∀ lam : L → ℤ, (∀ᶠ m in hyp, BoundedProjectionData (∑ j, (∑ l, lam l * c l j) • w m j)) → lam = 0) →
    (Nonempty τ ∨ ∃ j, ∀ᶠ m in hyp, ¬ BoundedProjectionData (w m j)) →
      Fintype.card τ + Fintype.card L + 1 ≤
        sequence_adjoin_rank ℂ (fun m => toM (Sum.elim (z m) fun l => ∑ j, c l j • w m j)) +
          sequence_adjoin_rank ℂ (fun m => toM (Sum.elim (x m) (η m)))

def number_field_relation_condition_1 : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (ξ : α → ℂ) (y : ι → ℂ) (I : Finset (α ⊕ ι)), vanishes_on_lifts y →
    AlgebraicIndependent Alg_100 (fun i : I => Sum.elim ξ y i) →
    (∀ i, IsAlgebraic (IntermediateField.adjoin Alg_100 (Set.range fun i : I => Sum.elim ξ y i))
      (Sum.elim ξ y i)) →
    ∃ (z x : α → analytic_on_complex_ball) (w η : ι → analytic_on_complex_ball), siegel_uniformization_1 z x w η ∧
      (∀ G : MvPolynomial (α ⊕ ι) Alg_100, (∀ s : analytic_parameter_space, MvPolynomial.aeval
        (fun i => ((Sum.elim x η i : analytic_on_complex_ball) : analytic_parameter_space → ℂ) s) G = 0) ↔ MvPolynomial.aeval (Sum.elim ξ y) G = 0) ∧
      (∀ i ∈ I, ∃ u v : ℂ, ∀ s : analytic_parameter_space, ((Sum.elim z w i : analytic_on_complex_ball) : analytic_parameter_space → ℂ) s = u + v * ((s : ℝ) : ℂ)) ∧
      (∀ i, BoundedProjectionData (z i) ↔ IsAlgebraic ℚ (ξ i)) ∧ ∀ b : ι → ℤ, BoundedProjectionData (∑ j, b j • w j) ↔ b ∈ integer_relation_lattice_over_base Alg_100 y

def symplectic_action_integral_basis_condition : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (ξ : ℕ → α → ℂ) (η : ℕ → ι → ℂ), (∀ m, vanishes_on_lifts (η m)) →
    ∀ᶠ m in hyp, lattice_index (complex_integer_relation_lattice (ξ m)) + lattice_index (integer_relation_lattice_over_base Alg_100 (η m)) + total_degree_aeval_le_sq Alg_100 (thi_100 ξ η m) ≤
      lattice_index (eventual_algebraicity_relation_submodule ξ) + lattice_index (span_eventual_multiplicative_relations Alg_100 η) + sequence_adjoin_rank Alg_100 (thi_100 ξ η)

def number_field_sequence_condition_2 : Prop := Base → ramanujan_system_rank_or_dependence
def uniform_arithmetic_bound_2 : Prop := Base → ramanujan_system_rank_or_dependence → relation_lattice_condition
def arithmetic_approximation_condition : Prop := Base → number_field_relation_condition_1
def algebraic_coordinate_growth : Prop := Base → exists_symplectic_action_with_shift → complex_binary_matrix → even_theta_relations_compatibility → relation_lattice_condition → number_field_relation_condition_1 → symplectic_action_integral_basis_condition

def FreeGradedGenerators : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → Alg_100) (y : ℕ → Fin n → Alg_100), (∀ a' n', a' + n' < a + n → relation_rank_condition a' n') →
    (∀ m, vanishes_on_lifts (y m)) → eventual_cm_relation_submodule (fun m => complex_of_rooted_direction_system (x m)) = ⊥ → valuation_subspace_1 y = ⊥ →
    (∀ᶠ m in hyp, total_degree_aeval_le_sq ℚ (optional_place_transition (thi_100 x y)) < lattice_index (complex_integer_relation_submodule (complex_of_rooted_direction_system (x m))) + lattice_index (CompatibleLieEmbedding (y m))) → algebraic_vector_sequence_pair_condition x y

def lie_word_functionals : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → Alg_100) (y : ℕ → Fin n → Alg_100), algebraic_vector_sequence_pair_condition x y →
    (∀ σ : ℕ → map_111, algebraic_vector_sequence_pair_condition (fun m => exists_alg_equiv_of_fixed_values (σ m) (x m)) fun m => exists_alg_equiv_of_fixed_values (σ m) (y m)) ∧
    (∀ L : ℕ, ∀ᶠ m in hyp, bounded_relation (y m) L) ∧
    (∀ᶠ m in hyp, ∀ l, IsCM_1 (x m l) ∨ ∃ l', l' ≠ l ∧ ∃ N, complex_polynomial_relation N (x m l) (x m l')) ∧
    ∀ is_compatible_lie_extension : ℕ, ∀ᶠ m in hyp, ∀ l l' N, EllipticFunctionArithmetic.Bou_100 N (complex_of_rooted_direction_system (x m)) l l' → is_compatible_lie_extension < N

def lie_word_functional_list : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → Alg_100) (y : ℕ → Fin n → Alg_100), algebraic_vector_sequence_pair_condition x y →
    ∀ B : Submodule ℤ (Fin n → ℤ), lattice_index B < n →
    ∃ (k N : ℕ) (b : Fin k → Fin n → ℤ) (α : Fin (N + 1) → Fin n → ℤ)
      (g : Fin (N + 1) → MvPolynomial (Fin a ⊕ Fin k) ℤ), (∀ l, b l ∈ B) ∧
      (∀ i j, i ≠ j → α i - α j ∉ B) ∧
      ∀ᶠ m in hyp, (∀ i, MvPolynomial.aeval (Sum.elim (x m) (exists_uniform_valuation_bound_of_is_algebraic b (y m))) (g i) ≠ 0) ∧
        ∑ i, MvPolynomial.aeval (Sum.elim (x m) (exists_uniform_valuation_bound_of_is_algebraic b (y m))) (g i) * exi_136 (α i) (y m) = 0

def algebraic_approximation_condition : Prop := Base → exists_symplectic_action_with_shift → complex_binary_matrix → FreeGradedGenerators
def uniform_relation_bound : Prop := Base → exists_symplectic_action_with_shift → complex_binary_matrix → integral_block_form → lie_word_functionals
def linear_independence_condition_2 : Prop := Base → exists_symplectic_action_with_shift → integral_block_form → lie_word_functional_list

def WeightedSequenceRelations {a c : ℕ} (pp : Fin c → Fin a × Fin a) (T : Finset (Fin a)) (x : Fin a → ℂ) : Prop :=
  (∀ i ∈ T, ¬ IsCM_1 (x i)) ∧ (∀ i ∈ T, ∀ k ∈ T, (∃ N, complex_polynomial_relation N (x i) (x k)) → i = k) ∧
    (∀ e, ((pp e).1 = (pp e).2 ∧ IsCM_1 (x (pp e).1)) ∨
      ((pp e).1 ∈ T ∧ (pp e).2 ∉ T ∧ ∃ N, complex_polynomial_relation N (x (pp e).1) (x (pp e).2))) ∧
    ∀ l, l ∉ T → ∃ e, (pp e).2 = l

open Classical in
def algebraic_complex_pair_condition {a n : ℕ} (x : Fin a → Alg_100) (y : Fin n → Alg_100) (ξ : Fin a → ℂ) (η : Fin n → ℂ) : Prop :=
  (∀ G : MvPolynomial (Fin a ⊕ Fin n) Alg_100, MvPolynomial.aeval (Sum.elim ξ η) G = 0 →
    MvPolynomial.aeval (Sum.elim x y) G = 0) ∧ 0 < total_degree_aeval_le_sq Alg_100 (Sum.elim ξ η) ∧
  lattice_index (supported_integer_submodule (Finset.univ.filter fun i => IsAlgebraic ℚ (ξ i)) ⊔ complex_integer_relation_submodule (complex_of_rooted_direction_system x)) + lattice_index (integer_relation_lattice_over_base Alg_100 η ⊔ CompatibleLieEmbedding y) ≤
    lattice_index (complex_integer_relation_lattice ξ) + lattice_index (integer_relation_lattice_over_base Alg_100 η) + total_degree_aeval_le_sq Alg_100 (Sum.elim ξ η)

def card_common_zeros_le_of_not_dvd : Prop :=
  ∀ (a n c c' : ℕ) (pp : Fin c → Fin a × Fin a) (T : Finset (Fin a))
    (IndependentResidueFamily : Finset (MvPolynomial (AnalyticFieldExtensions_1.AnalyticFamilies.complex_embedding_condition a n) ℂ)) (b : Fin c' → Fin n → ℤ) (p : AnalyticFieldExtensions_1.AnalyticFamilies.complex_embedding_condition a n → ℂ)
    (x : Fin a → Alg_100) (y : Fin n → Alg_100), AnalyticFieldExtensions_1.AnalyticFamilies.complex_embedding_relation pp IndependentResidueFamily b p → AnalyticFieldExtensions_1.AnalyticFamilies.bounded_doubled_coordinates p = Sum.elim (complex_of_rooted_direction_system x) (complex_of_rooted_direction_system y) →
    WeightedSequenceRelations pp T (complex_of_rooted_direction_system x) → (∀ v ∈ CompatibleLieEmbedding y, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range b)) →
      ∃ (ξ : Fin a → ℂ) (η : Fin n → ℂ), vanishes_on_lifts η ∧ (∀ G ∈ IndependentResidueFamily, MvPolynomial.eval (Sum.elim ξ η) G = 0) ∧
        algebraic_complex_pair_condition x y ξ η

def exists_dvd_of_box_dimension : Prop :=
  ∀ a n : ℕ, ∃ j : ℕ, ∀ (c c' S : ℕ) (pp : Fin c → Fin a × Fin a)
    (IndependentResidueFamily : Finset (MvPolynomial (AnalyticFieldExtensions_1.AnalyticFamilies.complex_embedding_condition a n) ℂ)) (b : Fin c' → Fin n → ℤ) (x : Fin a → Alg_100)
    (y : Fin n → Alg_100), 2 ≤ S → vanishes_on_lifts y → coefficient_bound_of_algebraic_independence (Sum.elim x y) ≤ S → perfect_field_interpolant x + perfect_field_interpolant y ≤ S →
    (∀ e, ∃ N ≤ S, EllipticFunctionArithmetic.Bou_100 N (complex_of_rooted_direction_system x) (pp e).1 (pp e).2) → (∀ l, exi_136 (b l) y = 1 ∧ ∀ i, |b l i| ≤ (S : ℤ)) →
    (∀ G ∈ IndependentResidueFamily, MvPolynomial.eval (Sum.elim (complex_of_rooted_direction_system x) (complex_of_rooted_direction_system y)) G = 0) →
      ∃ ζ : AnalyticFieldExtensions_1.AnalyticFamilies.complex_embedding_condition a n → ℂ, AnalyticFieldExtensions_1.AnalyticFamilies.bounded_doubled_coordinates ζ = Sum.elim (complex_of_rooted_direction_system x) (complex_of_rooted_direction_system y) ∧
        ∃ d : AnalyticFieldExtensions_1.AnalyticFamilies.analytic_index_space_1 c c' → ℤ, AnalyticFieldExtensions_1.AnalyticFamilies.analytic_exponent_relation pp IndependentResidueFamily ((S : ℝ) ^ j) b d ζ

def paired_sequence_condition {a n : ℕ} (x : ℕ → Fin a → Alg_100) (y : ℕ → Fin n → Alg_100) : Prop :=
  ∃ (σ : ℕ → map_111) (ξ : ℕ → Fin a → ℂ) (η : ℕ → Fin n → ℂ), (∀ m, vanishes_on_lifts (η m)) ∧
    (∀ G : MvPolynomial (Fin a ⊕ Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (thi_100 x y m) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (thi_100 ξ η m) G = 0) ∧
    ∀ᶠ m in hyp, algebraic_complex_pair_condition (exists_alg_equiv_of_fixed_values (σ m) (x m)) (exists_alg_equiv_of_fixed_values (σ m) (y m)) (ξ m) (η m)

def vanishing_of_many_curve_points_2 : Prop :=
  exists_analytic_field_bound → ∀ (a n : ℕ) (x : ℕ → Fin a → Alg_100) (y : ℕ → Fin n → Alg_100), algebraic_vector_sequence_pair_condition x y →
    (∃ j : ℕ, ∀ᶠ m in hyp, adjoint_intertwining x y m ≤ (log_product_ratio_le_matrix_bound x y m : ℝ) ^ j) → paired_sequence_condition x y

def exists_small_kernel_vector_3 : Prop := ∀ (a n : ℕ) (x : ℕ → Fin a → Alg_100) (y : ℕ → Fin n → Alg_100), algebraic_vector_sequence_pair_condition x y → paired_sequence_condition x y → False

def arithmetic_specialization_condition_5 : Prop := Base → complex_binary_matrix → exists_dvd_of_box_dimension
def simultaneous_approximation_bound_1 : Prop := Base → exists_symplectic_action_with_shift → complex_binary_matrix → even_theta_relations_compatibility → relation_lattice_condition → card_common_zeros_le_of_not_dvd
def algebraic_height_condition_1 : Prop := Base → exists_symplectic_action_with_shift → complex_binary_matrix → dedekind_model_condition_3 → lie_word_functionals → exists_dvd_of_box_dimension → card_common_zeros_le_of_not_dvd → AnalyticFieldExtensions_1.AnalyticFamilies.affine_relation_analytic_polynomial_condition → vanishing_of_many_curve_points_2
def relation_height_bound : Prop := Base → exists_symplectic_action_with_shift → complex_binary_matrix → integral_block_form → even_theta_relations_compatibility → lie_word_functionals → symplectic_action_integral_basis_condition → exists_small_kernel_vector_3

def complex_tuple_condition : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (x : ℕ → α → Alg_100) (y : ℕ → ι → Alg_100) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    (∀ m, vanishes_on_lifts (y m)) → ∃ (ξ : ℕ → α → ℂ) (η : ℕ → ι → ℂ), (∀ m, vanishes_on_lifts (η m)) ∧
      (∀ G : MvPolynomial (α ⊕ ι) ℤ,
        MvPolynomial.aeval (optional_place_transition (thi_100 ξ η)) G = 0 ↔ MvPolynomial.aeval (optional_place_transition (thi_100 x y)) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, (∀ b : ι → ℤ, (∀ i, |b i| ≤ (X m : ℤ) ^ j) →
        (exi_136 b (y m) = 1 → exi_136 b (η m) = 1) ∧ (b ∈ integer_relation_lattice_over_base Alg_100 (η m) → affineHeight_1 (exi_136 b (y m)) ≤ (X m : ℝ) ^ j')) ∧
        (∀ i k N, N ≤ X m ^ j → (complex_polynomial_relation N (x m i) (x m k) ↔ complex_polynomial_relation N (ξ m i) (ξ m k))) ∧
        ∀ i, IsAlgebraic ℚ (ξ m i) → affineHeight_1 (x m i) ≤ (X m : ℝ) ^ j'

def indexed_polynomial_parameter_condition : Prop :=
  exists_analytic_field_bound → ∀ (a n : ℕ) (x : ℕ → Fin a → Alg_100) (y : ℕ → Fin n → Alg_100) (A : ℕ → Fin n → Fin n → ℤ)
    (σ : ℕ → ℕ → map_111), algebraic_vector_sequence_pair_condition x y → Proj y (log_product_ratio_le_matrix_bound x y) A →
    (∀ k m, exists_uniform_valuation_bound_of_is_algebraic (A m) (exists_alg_equiv_of_fixed_values (σ k m) (y m)) = exists_uniform_valuation_bound_of_is_algebraic (A m) (y m)) →
      ∃ i, 1 ≤ i ∧ i ≤ a + n + 1 ∧ ∃ r φ j, ∀ᶠ m in hyp,
        integer_transform_condition (log_product_ratio_le_matrix_bound x y) (fun k m => exists_alg_equiv_of_fixed_values (σ k m) (y m)) i r φ j m (exists_alg_equiv_of_fixed_values (σ i m) (y m)) ∧
        ∀ l, affineHeight_1 (x m l) ≤ (log_product_ratio_le_matrix_bound x y m : ℝ) ^ j ∨
          ∃ k < i, ∃ l', ∃ N ≤ r, complex_polynomial_relation N (σ k m (x m l') : Alg_100) (σ i m (x m l) : Alg_100)

def complex_tuple_integrality_condition : Prop :=
  exists_analytic_field_bound → ∀ (a n : ℕ) (x : ℕ → Fin a → Alg_100) (y : ℕ → Fin n → Alg_100) (A : ℕ → Fin n → Fin n → ℤ), algebraic_vector_sequence_pair_condition x y →
    Proj y (log_product_ratio_le_matrix_bound x y) A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : map_111 → Fin (t0 + 1), ∀ σ τ : map_111,
      exists_uniform_valuation_bound_of_is_algebraic (A m) (exists_alg_equiv_of_fixed_values σ (y m)) = exists_uniform_valuation_bound_of_is_algebraic (A m) (y m) → exists_uniform_valuation_bound_of_is_algebraic (A m) (exists_alg_equiv_of_fixed_values τ (y m)) = exists_uniform_valuation_bound_of_is_algebraic (A m) (y m) → cl σ = cl τ →
        (∀ l, affineHeight_1 (σ (y m l) / τ (y m l)) ≤ (log_product_ratio_le_matrix_bound x y m : ℝ) ^ j) ∧
          ∀ l, affineHeight_1 (x m l) ≤ (log_product_ratio_le_matrix_bound x y m : ℝ) ^ j ∨ σ (x m l) = τ (x m l)

def bounded_algebraic_assignments {a n : ℕ} (x : Fin a → Alg_100) (y u : Fin n → Alg_100) (Y : ℝ) : Set (Fin a ⊕ Fin n → Alg_100) :=
  (fun σ => exists_alg_equiv_of_fixed_values σ (Sum.elim x y)) ''
    {σ | σ ∈ bou_100 y u Y ∧ ∀ (τ : map_111) (l : Fin a), affineHeight_1 (x l) ≤ Y → σ (τ (x l)) = τ (x l)}

def finite_complex_tuple_condition : Prop :=
  exists_analytic_field_bound → ∀ (a n : ℕ) (x : ℕ → Fin a → Alg_100) (y : ℕ → Fin n → Alg_100) (A : ℕ → Fin n → Fin n → ℤ), algebraic_vector_sequence_pair_condition x y →
    Proj y (log_product_ratio_le_matrix_bound x y) A → ∃ μ eventually_eq_of_equal_invariants : ℕ, ∀ᶠ m in hyp, ∀ Y : ℝ, (log_product_ratio_le_matrix_bound x y m : ℝ) ^ eventually_eq_of_equal_invariants ≤ Y →
      (bounded_algebraic_assignments (x m) (y m) (exists_uniform_valuation_bound_of_is_algebraic (A m) (y m)) Y).ncard ≤ μ

def bounded_degree_condition : Prop := Base → complex_binary_matrix → even_theta_relations_compatibility → complex_tuple_condition
def integral_dependence_condition_3 : Prop := Base → exists_symplectic_action_with_shift → complex_binary_matrix → integral_block_form → dedekind_model_condition_3 → even_theta_relations_compatibility → symplectic_action_integral_basis_condition → lie_word_functionals → complex_tuple_condition → indexed_polynomial_parameter_condition
def small_relation_condition : Prop := Base → complex_binary_matrix → indexed_polynomial_parameter_condition → complex_tuple_integrality_condition
def asymptotic_relation_bound : Prop := Base → lie_word_functional_list → complex_tuple_integrality_condition → finite_complex_tuple_condition

def complex_sequence_estimate : Prop :=
  ∀ coordinate_bilinear_form : ℕ, 1024 ≤ coordinate_bilinear_form → ∃ M : ℕ, ∀ (lam x' : Alg_100) (N : ℕ), lam ≠ 0 → lam ≠ 1 →
    ¬ IsCM_1 (AnalyticFieldExtensions_1.S.symmetric_lift_of_box lam : Alg_100) → complex_polynomial_relation N (AnalyticFieldExtensions_1.S.symmetric_lift_of_box lam : Alg_100) x' → (M : ℝ) < affineHeight_1 lam → M < N →
    ∃ integral_matrix_candidates : Finset Alg_100, ∀ (characteristic_locus : Type) [Field characteristic_locus] [NumberField characteristic_locus] [IsGalois ℚ characteristic_locus] (φ : characteristic_locus →+* Alg_100)
      (K : IntermediateField ℚ characteristic_locus) (l l' : K) (μ : ℕ) (H : Subgroup (characteristic_locus ≃ₐ[ℚ] characteristic_locus)),
      (∀ z ∈ integral_matrix_candidates, z ∈ Set.range φ) → φ l = lam → φ l' = x' → K.fixingSubgroup ≤ H →
      K.fixingSubgroup.relIndex H ≤ μ → ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
        (∀ v ∈ T, v.valuation K l = 1 ∧ v.valuation K (1 - l) = 1 ∧
          (∃ p : ℕ, p.Prime ∧ M < p ∧ ¬ p ∣ 6 * N ∧ (p : 𝓞 K) ∈ v.asIdeal) ∧
          ∃ w : HeightOneSpectrum (𝓞 characteristic_locus), w.asIdeal.LiesOver v.asIdeal ∧
            ∃ σ ∈ H, σ ∈ Ideal.inertia (characteristic_locus ≃ₐ[ℚ] characteristic_locus) w.asIdeal ∧ σ (l : characteristic_locus) ≠ (l : characteristic_locus)) →
        ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ K : ℝ) * (μ : ℝ) ^ 2 *
          ((10 * (affineHeight_1 lam + 1) + 50 * Real.log (6 * N)) / coordinate_bilinear_form + M)

def mutual_dependence_and_separation_1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : K →+* ℂ) (l l' : K) (N : ℕ), l ≠ 0 → l ≠ 1 →
    ¬ IsCM_1 (φ (AnalyticFieldExtensions_1.S.symmetric_lift_of_box l)) → complex_polynomial_relation N (φ (AnalyticFieldExtensions_1.S.symmetric_lift_of_box l)) (φ l') →
      number_field_tuple_bound K ![l, 1 - l] (Real.log (2 * N) +
        24 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (2 * (affineHeight_1 l + 1) + 20 * Real.log (2 * N)))

def subfield_degree_and_field_constant_bounds : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [NumberField characteristic_locus] [IsGalois ℚ characteristic_locus] (K : IntermediateField ℚ characteristic_locus) (μ : ℕ)
    (Θ : ℝ) (H : Subgroup (characteristic_locus ≃ₐ[ℚ] characteristic_locus)) (Ps : Finset ℕ), K.fixingSubgroup ≤ H →
    K.fixingSubgroup.relIndex H ≤ μ →
    (∀ p : ℕ, p.Prime → p ∉ Ps → Module.finrank ℚ K < p ∧ ∀ w : HeightOneSpectrum (𝓞 characteristic_locus),
      (p : 𝓞 characteristic_locus) ∈ w.asIdeal → Ideal.inertia (characteristic_locus ≃ₐ[ℚ] characteristic_locus) w.asIdeal ≤ H) →
    (∀ T : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∈ T, (∃ p : ℕ, p.Prime ∧ p ∉ Ps ∧ (p : 𝓞 K) ∈ v.asIdeal) ∧
        ∃ w : HeightOneSpectrum (𝓞 characteristic_locus), w.asIdeal.LiesOver v.asIdeal ∧ ∃ σ ∈ H,
          σ ∈ Ideal.inertia (characteristic_locus ≃ₐ[ℚ] characteristic_locus) w.asIdeal ∧ σ ∉ K.fixingSubgroup) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ K : ℝ) * Θ) →
    ∃ K1 : IntermediateField ℚ K, Module.finrank K1 K ≤ μ ∧
      weierstrass_field_constant K1 ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p ∧
      weierstrass_field_constant K ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p + μ * Θ

def assignment_height_condition {a n : ℕ} (x : Fin a → Alg_100) (y : Fin n → Alg_100) (c : ℕ) (decode_assignment E : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* Alg_100) (x' : Fin a → K) (y' : Fin n → K)
    (K1 : IntermediateField ℚ K), (∀ i, φ (x' i) = x i) ∧ (∀ i, φ (y' i) = y i) ∧
      Module.finrank ℚ K ≤ c * coefficient_bound_of_algebraic_independence (Sum.elim x y) ∧ Module.finrank K1 K ≤ c ∧ weierstrass_field_constant K1 ≤ decode_assignment ∧
      weierstrass_field_constant K ≤ E ∧ number_field_tuple_bound K y' E ∧ ∀ l, affineHeight_1 (x l) ≤ E ∨
        ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1 ∧ AnalyticFieldExtensions_1.S.symmetric_lift_of_box lam = x' l ∧ number_field_tuple_bound K ![lam, 1 - lam] E

def is_admissible_complex_tuple : Prop :=
  ∀ a n μ : ℕ, ∃ c : ℕ, ∀ coordinate_bilinear_form : ℕ, 1024 ≤ coordinate_bilinear_form → ∃ M : ℕ, ∀ (has_maximal_galois_displacement weighted_value_condition h_arg_4901 h_arg_10010 : ℕ) (x : Fin a → Alg_100)
    (y : Fin n → Alg_100) (A : Fin n → Fin n → ℤ) (Y : ℝ), vanishes_on_lifts y → 1 ≤ has_maximal_galois_displacement → 1 ≤ weighted_value_condition → M ≤ h_arg_4901 → (M : ℝ) ≤ Y →
    bounded_relation y (has_maximal_galois_displacement ^ (n * n)) → bounded_relation (exists_uniform_valuation_bound_of_is_algebraic A y) (weighted_value_condition ^ (n * n)) → (bounded_algebraic_assignments x y (exists_uniform_valuation_bound_of_is_algebraic A y) Y).ncard ≤ μ →
    (∀ l, affineHeight_1 (x l) ≤ Y ∨ (¬ IsCM_1 (x l) ∧ ∃ l' N, h_arg_4901 ≤ N ∧ N ≤ h_arg_10010 ∧ complex_polynomial_relation N (x l) (x l'))) →
      assignment_height_condition x y c (((coefficient_bound_of_algebraic_independence (Sum.elim x y) : ℝ) + 2) ^ c * (Y + perfect_field_interpolant (exists_uniform_valuation_bound_of_is_algebraic A y) / weighted_value_condition + h_arg_10010 + 1))
        (((coefficient_bound_of_algebraic_independence (Sum.elim x y) : ℝ) + 2) ^ c * (Y + perfect_field_interpolant (exists_uniform_valuation_bound_of_is_algebraic A y) / weighted_value_condition + h_arg_10010 + 1) +
          c * (perfect_field_interpolant x + perfect_field_interpolant y) * (1 / has_maximal_galois_displacement + 1 / coordinate_bilinear_form + (h_arg_4901 : ℝ) ^ (-(1 / 6 : ℝ))))

def algebraic_tuple_sequence_pair_condition {a n : ℕ} (x : ℕ → Fin a → Alg_100) (y : ℕ → Fin n → Alg_100) : Prop :=
  ∀ j : ℕ, ∀ᶠ m in hyp, (log_product_ratio_le_matrix_bound x y m : ℝ) ^ j < adjoint_intertwining x y m

def paired_sequence_approximation {a n : ℕ} (x : ℕ → Fin a → Alg_100) (y : ℕ → Fin n → Alg_100) : Prop :=
  ∃ c : ℕ, ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ m in hyp,
    assignment_height_condition (x m) (y m) c (adjoint_intertwining x y m / (log_product_ratio_le_matrix_bound x y m : ℝ) ^ j) (ε * adjoint_intertwining x y m)

def decode_assignment : Prop :=
  exists_analytic_field_bound → ∀ (a n : ℕ) (x : ℕ → Fin a → Alg_100) (y : ℕ → Fin n → Alg_100), algebraic_vector_sequence_pair_condition x y → algebraic_tuple_sequence_pair_condition x y → paired_sequence_approximation x y
def double_block_equiv : Prop :=
  affine_height_ratio_bound → ∀ (a n : ℕ) (x : ℕ → Fin a → Alg_100) (y : ℕ → Fin n → Alg_100), algebraic_vector_sequence_pair_condition x y → algebraic_tuple_sequence_pair_condition x y → paired_sequence_approximation x y → False

def number_field_approximation_bound : Prop := Base → complex_binary_matrix → dedekind_model_condition_3 → complex_sequence_estimate → mutual_dependence_and_separation_1 → subfield_degree_and_field_constant_bounds → is_admissible_complex_tuple
def uniform_height_condition : Prop := Base → dedekind_model_condition_3 → lie_word_functionals → is_admissible_complex_tuple → finite_complex_tuple_condition → decode_assignment
def lattice_rank_bound : Prop := Base → dedekind_model_condition_3 → lie_word_functional_list → double_block_equiv

theorem polynomial_value_reconstruction_of_blocks (u0 : threshold_subspace_1) (m1 : FreeGradedGenerators) (curve_point_vanishing_of_fiber_hypotheses : vanishing_of_many_curve_points_2) (integer_ring_criterion_of_saturation : exists_small_kernel_vector_3) (e1 : decode_assignment) (e2 : double_block_equiv) (h : affine_height_ratio_bound) (s : ℕ) :
    ∀ a n, a + n = s → relation_rank_condition a n := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a n hs x y hy h0 h1
    by_contra hc
    have hb : algebraic_vector_sequence_pair_condition x y := m1 a n x y (fun a' n' hlt => ih _ (hs ▸ hlt) a' n' rfl) hy h0 h1
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases eval2_smul_of_is_homogeneous : ∃ j : ℕ, ∀ᶠ m in hyp, adjoint_intertwining x y m ≤ (log_product_ratio_le_matrix_bound x y m : ℝ) ^ j
    · exact integer_ring_criterion_of_saturation a n x y hb (curve_point_vanishing_of_fiber_hypotheses (u0 h) a n x y hb eval2_smul_of_is_homogeneous)
    · have hl : algebraic_tuple_sequence_pair_condition x y := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => eval2_smul_of_is_homogeneous ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      exact e2 h a n x y hb hl (e1 (u0 h) a n x y hb hl)

def algebraic_height_condition : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (x : ℕ → α → Alg_100) (y : ℕ → ι → Alg_100), (∀ m, vanishes_on_lifts (y m)) →
    ∀ᶠ m in hyp, lattice_index (complex_integer_relation_submodule (complex_of_rooted_direction_system (x m))) + lattice_index (CompatibleLieEmbedding (y m)) ≤
      lattice_index (eventual_cm_relation_submodule fun m => complex_of_rooted_direction_system (x m)) + lattice_index (valuation_subspace_1 y) + total_degree_aeval_le_sq ℚ (optional_place_transition (thi_100 x y))

def uniform_approximation_condition : Prop :=
  ∀ (α ι κ : Type) [Fintype α] [Fintype ι] [Fintype κ] (x : ℕ → α → ℂ) (y : ℕ → ι → ℂ) (T : ℕ → κ → ℂ),
    (∀ m, vanishes_on_lifts (y m)) → (∀ᶠ m in hyp, AlgebraicIndependent ℚ (T m)) → ∀ᶠ m in hyp,
      lattice_index (complex_integer_relation_submodule (x m)) + lattice_index (CompatibleLieEmbedding (y m)) + Fintype.card κ ≤
        lattice_index (eventual_cm_relation_submodule x) + lattice_index (valuation_subspace_1 y) + total_degree_aeval_le_sq ℚ (Sum.elim (optional_place_transition (thi_100 x y)) (optional_place_transition T))

def extend_with_witnesses : Prop :=
  ∀ (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n q → ∀ P ∈ complex_zero_locus_of_ideal q,
    (∀ F : MvPolynomial (Fin (a + n)) Alg_100, MvPolynomial.aeval P F = 0 →
      MvPolynomial.map (algebraMap Alg_100 ℂ) F ∈ q) →
      vanishes_on_lifts (pri_110 P) ∧ local_derivation_defect a n q = (a : ℤ) + n - lattice_index (complex_integer_relation_submodule (coordinate_field_variable P)) - lattice_index (CompatibleLieEmbedding (pri_110 P)) - AnalyticFieldExtensions_1.polynomial_ideal_complexity q

def finite_witnesses_for_derivation_defect_drop : Prop :=
  ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p →
    ∃ S : Finset (MvPolynomial (Fin (a + n)) ℂ), (∀ F ∈ S, F ∉ p) ∧
      ∀ q, Sub a n q → p ≤ q → local_derivation_defect a n q < local_derivation_defect a n p → ∃ F ∈ S, F ∈ q

def dedekind_sequence_condition_1 : Prop := Base → exists_symplectic_action_with_shift → complex_binary_matrix → (∀ a n, relation_rank_condition a n) → algebraic_height_condition
def algebraic_family_condition : Prop := Base → exists_symplectic_action_with_shift → complex_binary_matrix → even_theta_relations_compatibility → algebraic_height_condition → uniform_approximation_condition
def uniform_number_field_condition_4 : Prop := Base → exists_symplectic_action_with_shift → complex_binary_matrix → even_theta_relations_compatibility → extend_with_witnesses
def algebraic_separation_condition : Prop := Base → exists_symplectic_action_with_shift → complex_binary_matrix → even_theta_relations_compatibility → extend_with_witnesses → uniform_approximation_condition → finite_witnesses_for_derivation_defect_drop
def simultaneous_relation_condition : Prop := (affine_height_ratio_bound → finite_witnesses_for_derivation_defect_drop) → coordinate_field_polynomial_system_condition
def effective_relation_bound : Prop := coordinate_field_polynomial_system_condition → coordinate_field_polynomial_solution_condition

theorem arithmetic_growth_of_auxiliary_bounds (b : Base) (n1 : exists_symplectic_action_with_shift) (power_growth_estimate_of_le_pow : complex_binary_matrix) (phi : even_theta_relations_compatibility) (polynomial_bound_by_sixth_power : arithmetic_sequence_hypothesis) (eight_mul_sq_le_add_three_cube : coordinate_sequence_hypothesis) (u0 : algebraic_point_condition)
    (mul_assoc_of_mul_eq : number_field_sequence_condition_2) (h_arg_6575 : uniform_arithmetic_bound_2) (analytic_at_orbit_coordinates : arithmetic_approximation_condition) (wz : algebraic_coordinate_growth) (m1 : algebraic_approximation_condition) (dot_product_singleton_words : uniform_relation_bound) (ad_cube_apply_eq_ad_apply : linear_independence_condition_2)
    (c1 : arithmetic_specialization_condition_5) (c2 : simultaneous_approximation_bound_1) (curve_point_vanishing_of_fiber_hypotheses : algebraic_height_condition_1) (integer_ring_criterion_of_saturation : relation_height_bound) (h_arg_13137 : AnalyticFieldExtensions_1.AnalyticFamilies.affine_relation_analytic_polynomial_condition) (polynomial_condition_of_base_1 : bounded_degree_condition) (diff_integral_of_matrix_bounds : integral_dependence_condition_3)
    (differential_comparison : small_relation_condition) (valuation_data_of_base : asymptotic_relation_bound) (derivation_coordinate_eq_sum : complex_sequence_estimate) (deriv_eq_sub_base_value : mutual_dependence_and_separation_1) (closed_pair_orbit_bound : subfield_degree_and_field_constant_bounds) (mul_vec_mem : number_field_approximation_bound) (e1 : uniform_height_condition) (e2 : lattice_rank_bound)
    (com_109 : dedekind_sequence_condition_1) (dot_product_ad_eq : algebraic_family_condition) (g1 : uniform_number_field_condition_4) (def_101 : algebraic_separation_condition) (polynomial_criterion_of_uniformity : simultaneous_relation_condition) (opt : effective_relation_bound) : coordinate_field_polynomial_system_condition ∧ coordinate_field_polynomial_solution_condition := by
  have size_le_theta_pow := polynomial_bound_by_sixth_power b
  have polynomial_relations := eight_mul_sq_le_add_three_cube b power_growth_estimate_of_le_pow phi
  have h_loc_6537 := h_arg_6575 b (mul_assoc_of_mul_eq b)
  have matrix_field_condition := wz b n1 power_growth_estimate_of_le_pow phi h_loc_6537 (analytic_at_orbit_coordinates b)
  have hM2 := dot_product_singleton_words b n1 power_growth_estimate_of_le_pow size_le_theta_pow
  have hM3 := ad_cube_apply_eq_ad_apply b n1 size_le_theta_pow
  have h_le_8852 := valuation_data_of_base b hM3 (differential_comparison b power_growth_estimate_of_le_pow (diff_integral_of_matrix_bounds b n1 power_growth_estimate_of_le_pow size_le_theta_pow polynomial_relations phi matrix_field_condition hM2 (polynomial_condition_of_base_1 b power_growth_estimate_of_le_pow phi)))
  have hO : affine_height_ratio_bound → finite_witnesses_for_derivation_defect_drop := fun h => def_101 b n1 power_growth_estimate_of_le_pow phi (g1 b n1 power_growth_estimate_of_le_pow phi) (dot_product_ad_eq b n1 power_growth_estimate_of_le_pow phi (com_109 b n1 power_growth_estimate_of_le_pow
    fun a n => polynomial_value_reconstruction_of_blocks (u0 b) (m1 b n1 power_growth_estimate_of_le_pow) (curve_point_vanishing_of_fiber_hypotheses b n1 power_growth_estimate_of_le_pow polynomial_relations hM2 (c1 b power_growth_estimate_of_le_pow) (c2 b n1 power_growth_estimate_of_le_pow phi h_loc_6537) h_arg_13137)
      (integer_ring_criterion_of_saturation b n1 power_growth_estimate_of_le_pow size_le_theta_pow phi hM2 matrix_field_condition) (e1 b polynomial_relations hM2 (mul_vec_mem b power_growth_estimate_of_le_pow polynomial_relations derivation_coordinate_eq_sum deriv_eq_sub_base_value closed_pair_orbit_bound) h_le_8852) (e2 b polynomial_relations hM3) h _ a n rfl))
  exact ⟨polynomial_criterion_of_uniformity hO, opt (polynomial_criterion_of_uniformity hO)⟩

end

end differential_continuity_condition_7

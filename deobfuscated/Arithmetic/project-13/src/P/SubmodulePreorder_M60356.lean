import P.ExistsEquivariantResidueModels_M26685
import P.ExistsResidueOperatorLift_M90351
import P.TendstoOfFlatValuationTransfer_M24690
import P.AuxiliaryPolynomialBoundsPow_M95040
import P.ExistsRelationWithNonzeroConstant_M30539
import P.WeightedResidueSubobject_M74154

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

variable {p : ℕ} [Fact p.Prime]

def pam_100 (D : ℕ) (t : padic_matrix_set_transform p) : padic_matrix_set_transform p := (iterateFrobeniusEquiv (padic_matrix_set_transform p) p D).symm t
def transform_padic_unit (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) : (padic_matrix_set_transform p)ˣ :=
  Units.map (iterateFrobeniusEquiv (padic_matrix_set_transform p) p D).symm.toMonoidHom t

def filtration_converges_at_prime (p : ℕ) {L : Type} [CompleteValuedLattice L] (x : ℕ → Mri_100 L) (y : Mri_100 L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, SquareCornerBounds (x D) y (c / (p : ℝ) ^ D)

abbrev prime_residue_space_3 (p : ℕ) [Fact p.Prime] : Type := ℕ →₀ witt_vector_ring p
def prime_residue_space_3.admissible_residue (v : prime_residue_space_3 p) : Prop := ∃ l, IsUnit (v l)
def prime_residue_space_3.SubmodulePreorder (n : ℕ) (v v' : prime_residue_space_3 p) : Prop := ∀ l, (p : witt_vector_ring p) ^ n ∣ v l - v' l
def assemble_polynomial_family {m : ℕ} (a : weighted_polynomial_submodule_of_lattice_pairs p m) : prime_residue_space_3 p := a.mapRange (fun x => (x.val : witt_vector_ring p)) (by simp)
def fiber_action {m : ℕ} (g : fib_100 p m) (v : prime_residue_space_3 p) : prime_residue_space_3 p :=
  v.sum fun l x => x • assemble_polynomial_family (g.1 (lie_preservation_equations l))
def assemble_padic_terms {m : ℕ} (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : prime_residue_space_3 p :=
  (u.map fun l => WittVector.teichmuller p l.2 • assemble_polynomial_family l.1).sum
def transform_weighted_pairs {m : ℕ} (D : ℕ) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p) :=
  u.map fun l => (l.1, pam_100 D l.2)

section Abstract
variable {m : ℕ} {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ)

def submodule_prime_residue_condition : Prop := ∀ u u' : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p), (∀ l ∈ u, l.1 0 = 0) →
    (∀ l ∈ u', l.1 0 = 0) →
  (assemble_padic_terms u).SubmodulePreorder (m + 1) (assemble_padic_terms u') →
  ∃ c : ℝ, ∀ᶠ D in atTop, SquareCornerBounds (X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D u)) (X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D u')) (c / (p : ℝ) ^ D)

def submodule_prime_residue_hypothesis : Prop := ∀ u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p), ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
  SquareCornerBounds (X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D u)) (X.exists_uniform_valuation_bound_of_is_algebraic D' (transform_weighted_pairs D' u)) (c / (p : ℝ) ^ D)

structure PadicWordEvaluation where
  pt : prime_residue_space_3 p → Ω.F
  word : ∀ (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) w, (∀ l ∈ u, l.1 0 = 0) → (assemble_padic_terms u).SubmodulePreorder (m + 1) w →
    filtration_converges_at_prime p (fun D => X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D u)) (pt w)
  move : ∀ (g : fib_100 p m) (w : prime_residue_space_3 p), w 0 = 0 → g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 → aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 →
    X.a g • pt w = pt (fiber_action g w)
  witt_transform_of_linear_independent : ∀ a (t : (padic_matrix_set_transform p)ˣ) (w : prime_residue_space_3 p), a ≠ 0 → w 0 = 0 →
    filtration_converges_at_prime p (fun D => unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • pt w)
      (pt (w.update a (WittVector.teichmuller p (t : padic_matrix_set_transform p) * w a)))

structure CongruenceLineFamily extends PadicWordEvaluation X where
  line : prime_residue_space_3 p → ℕ → Ω.F
  congr : ∀ (v v' : prime_residue_space_3 p) j, v 0 = 0 → v' 0 = 0 → v.admissible_residue → j ≤ m + 1 →
      v.SubmodulePreorder (m + 1) v' →
    line v j = line v' j
  int : ∀ (a : weighted_polynomial_submodule_of_lattice_pairs p m) j, a 0 = 0 → matrix_absolute_value_condition_1 a → j ≤ m + 1 → line (assemble_polynomial_family a) j = X.ζ (homogeneous_gluing_base_change a j)
  finsupp_eq : ∀ (g : fib_100 p m) (v : prime_residue_space_3 p) j, v 0 = 0 → v.admissible_residue → j ≤ m + 1 →
      g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 →
    aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 → X.a g • line v j = line (fiber_action g v) j
  prime_component_eq_1 : ∀ a (t : (padic_matrix_set_transform p)ˣ) (v : prime_residue_space_3 p) j, a ≠ 0 → v 0 = 0 → v.admissible_residue → j ≤ m + 1 →
    filtration_converges_at_prime p (fun D => unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • line v j)
      (line (v.update a (WittVector.teichmuller p (t : padic_matrix_set_transform p) * v a)) j)
  swap : ∀ (g : fib_100 p m) (i : ℕ) (v : prime_residue_space_3 p) j, v 0 = 0 → v i = 0 → v.admissible_residue → j ≤ m + 1 →
    (∀ l, g.1 (lie_preservation_equations l) = lie_preservation_equations (Equiv.swap 0 i l)) → X.a g • line v j = line v j
  support_condition : ∀ (v : prime_residue_space_3 p) j, v 0 = 0 → v.admissible_residue → j ≤ m + 1 →
      X.Over {N | fiber_irreducibility_condition 1 0 N} (line v j)
  sym_101 : ∀ (v : prime_residue_space_3 p) j, v 0 = 0 → v.admissible_residue → j ≤ m + 1 →
    (line v j ⊞₂ X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1 - j))) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) =
        pt ((p : witt_vector_ring p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))
end Abstract

def equivariant_prime_family_principle (Q : ∀ {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ}, EquivariantPrimeFamily m Ω κ →
    Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : EquivariantPrimeFamily m Ω κ), p ≠ 2 → Q X

def prime_measure_square_corner_bounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fin_101.{0} (padic_matrix_set_transform p)) (x : ℕ → M.F),
  ((∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, SquareCornerBounds (x D) (x D') (c / (p : ℝ) ^ D)) → ∃ y, filtration_converges_at_prime p x y) ∧
  (∀ y y', filtration_converges_at_prime p x y → filtration_converges_at_prime p x y' → y = y') ∧
  ∀ (y y' : M.F) (c : ℝ), M.paired_integrals_eq_diagonal = 1 → 0 ≤ c → SquareCornerBounds y y' c → dist y y' ≤ c

def submodule_residue_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (A : Type) [Fintype A]
    [DecidableEq A]
  (Q : Matrix A A (witt_vector_ring p) → Prop), (∀ a b (c : ℤ), a ≠ b →
      Q (Matrix.transvection a b (c : witt_vector_ring p))) →
  (∀ a (t : (padic_matrix_set_transform p)ˣ), Q (Matrix.diagonal
      (Function.update 1 a (WittVector.teichmuller p (t : padic_matrix_set_transform p))))) → Q 1 →
  (∀ g h, Q g → Q h → Q (g * h)) → (∀ g h, (∀ a b, (p : witt_vector_ring p) ^ n ∣ g a b - h a b) → Q g → Q h) →
  (∀ a b (x : witt_vector_ring p), a ≠ b → Q (Matrix.transvection a b x)) ∧ ∀ g, g.det = 1 → Q g

def prime_residue_condition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A σ : Type) [Fintype A] [DecidableEq A]
    [Fintype σ]
  (w : Matrix σ A (witt_vector_ring p)), IntegralDifferentialBasis w → ∃ (i : σ ↪ A) (g : Matrix (Option A) (Option A) (witt_vector_ring p)),
      g.det = 1 ∧
    ∀ α, g (some (i α)) none = 0 ∧ ∀ l, g (some (i α)) (some l) = w α l

def prime_residue_condition_58 : Prop := prime_measure_square_corner_bounds → equivariant_prime_family_principle fun X => submodule_prime_residue_condition X → submodule_prime_residue_hypothesis X →
    Nonempty (PadicWordEvaluation X)
def congruence_lines_of_padic_word_evaluation : Prop := prime_measure_square_corner_bounds → submodule_residue_condition → prime_residue_condition_4 →
  equivariant_prime_family_principle fun X => Nonempty (PadicWordEvaluation X) → Nonempty (CongruenceLineFamily X)

section Rule
variable [NeZero p] {W : prime_measure_space_2 p} {n : ℕ}

def scale_witt_column {A σ : Type} [DecidableEq A] (l : A) (t : (padic_matrix_set_transform p)ˣ) (w : Matrix σ A (witt_vector_ring p)) :
    Matrix σ A (witt_vector_ring p) :=
  Matrix.of fun α k => if k = l then WittVector.teichmuller p (t : padic_matrix_set_transform p) * w α k else w α k

def level_set_compatibility (ζ : IndependentSum W n) (ξ : local_measure_index W n) {A : Type} [Fintype A] [DecidableEq A]
    (Z : A → characteristic_locus → ZMod (p ^ n))
    (l : A) (N : Sig_100 W.M) : Prop :=
  (∀ a, N.weighted_witt_matrix_condition (ζ Z a)) ∧ ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (witt_vector_ring p)) a (t : (padic_matrix_set_transform p)ˣ),
      IntegralDifferentialBasis w →
    filtration_converges_at_prime p (fun D => unit_action_hom (N.tor p D (transform_padic_unit D t)) • ξ Z w a) (ξ Z (scale_witt_column l t w) a)

structure SumUniformizationConditions (ζ : IndependentSum W n) (ξ : local_measure_index W n) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a,
      siegel_uniformization_1 (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → characteristic_locus → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (witt_vector_ring p)) a,
        siegel_uniformization_1 (fun ω α => Z α ω) →
    siegel_uniformization_1 (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → IntegralDifferentialBasis w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a =
        ξ Z (w * L.map (Int.cast : ℤ → witt_vector_ring p)) a
  modular_action_equivariance : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_ring p)) a
    (g : configuration_permutation_subgroup), siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → g • ξ Z w a = ξ (fun α => prime_power_lift_condition_reindex g (Z α)) w a
  congr : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n))
      (w w' : Matrix σ A (witt_vector_ring p)) a,
    siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → (∀ α l, (p : witt_vector_ring p) ^ n ∣ w α l - w' α l) → ξ Z w a =
        ξ Z w' a
  witt_transform_of_linear_independent : ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n)) (l : A),
      siegel_uniformization_1 (fun ω α => Z α ω) →
    ∃ N, level_set_compatibility ζ ξ Z l N
  scaled_box_comparison : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (Z Z' : A → characteristic_locus → ZMod (p ^ n)),
    siegel_uniformization_1 (fun ω α => Z α ω) → siegel_uniformization_1 (fun ω α => Z' α ω) → ∃ V : B → characteristic_locus → ZMod (p ^ n),
      siegel_uniformization_1 (fun ω α => Sum.elim Z V α ω) ∧ siegel_uniformization_1 (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, level_set_compatibility ζ ξ (Sum.elim Z V) (.inr b) N ∧
          level_set_compatibility ζ ξ (Sum.elim Z' V) (.inr b) N
  finite_polynomial_system_estimate : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
      (χ : ZMod (p ^ n)),
    α ≠ γ → siegel_uniformization_1 (fun ω α => E α ω) → (∀ k, norm_kronecker_eq_mul (fun j => a (α, j)) (k + i) ≤
        norm_kronecker_eq_mul (fun j => a (γ, j)) k) →
    ζ (Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * χ * E γ ω) a = ζ E a
end Rule

section System
variable [NeZero p] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ)

def local_index_condition_1 (ξ : local_measure_index W (m + 1)) : Prop :=
  SumUniformizationConditions (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) ξ ∧
      ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
    (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, level_set_compatibility (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) ξ
        (Function.update (fun k => exists_valuation_comparison_family ι (lie_preservation_equations (i k) : weighted_polynomial_submodule_of_lattice_pairs p m)) l
            (exists_valuation_comparison_family ι (∑ k, c k • lie_preservation_equations (i k) : weighted_polynomial_submodule_of_lattice_pairs p m))) l N ∧
      N.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (∑ k, c k • lie_preservation_equations (i k) : weighted_polynomial_submodule_of_lattice_pairs p m)) ∧ N.exi_145 =
          S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) (i l))

def local_index_and_sum_pullback (ξ : local_measure_index W (m + 1)) : Prop :=
  local_index_condition_1 S U lam m ξ ∧ SumPullbackCompatibility (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) ξ (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))

def witt_test_condition (ok : ∀ {A : Type}, (A → witt_vector_ring p) → Prop) : Prop :=
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : local_measure_index W (m + 1)) (coordinate_values : local_measure_index W (o + 1)),
      local_index_and_sum_pullback S U lam m ξ →
    local_index_and_sum_pullback S U lam o coordinate_values → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → characteristic_locus → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (witt_vector_ring p)), siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → ok (w ()) →
      coordinate_values (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
               ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def IndependentDerivationEstimates {A : Type} (w : A → witt_vector_ring p) : Prop := ∃ (a b : A) (c : ℕ) (t : padic_matrix_set_transform p), a ≠ b ∧ w a = 1 ∧
  w b = (p : witt_vector_ring p) ^ c * WittVector.teichmuller p t ∧ ∀ k, k ≠ a → k ≠ b → w k = 0
end System

def even_theta_bound_1 (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}, DerivationEmbeddingInvariance D →
    Set ℝ → ℝ≥0 → ℕ → Prop) :
    Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) [W.IsDense] (D : CommonMeasureFamily W) (S : DerivationEmbeddingInvariance D)
      (U : Set ℝ) (lam : ℝ≥0) (m : ℕ),
    IsOpen U → U ⊆ ima_100 p → AffineRelationSystem p (recursive_weight_bound U) lam → Q S U lam m

def residue_subgroup_condition : Prop := prime_measure_square_corner_bounds → even_theta_bound_1 fun {p} _ _ {W} _ S U lam m =>
  ∀ (ι : ℕ ↪ ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : EquivariantPrimeFamily m Ω κ) (φ : Ω.toint_102.Hom W.M.toint_102)
      (hφ : Fin_101.is_measure_preserving φ)
    (Λ : CongruenceLineFamily X) (h : configuration_permutation_subgroup) (g : fib_100 p m) (v : prime_residue_space_3 p) (j : ℕ),
    (∀ N, weighted_bound_condition N → induced_element_map hφ (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) → v 0 = 0 → v.admissible_residue → j ≤ m + 1 →
        g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 →
    aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 → (∀ l, v l ≠ 0 → prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) = exists_valuation_comparison_family ι (g.1 (lie_preservation_equations l))) →
    h • induced_element_map hφ (Λ.line v j) = induced_element_map hφ (Λ.line (fiber_action g v) j)

def local_index_witness_of_congruence_lines : Prop := prime_measure_square_corner_bounds → residue_subgroup_condition →
    (equivariant_prime_family_principle fun X => Nonempty (CongruenceLineFamily X)) →
  even_theta_bound_1 fun S U lam m => ∃ ξ, local_index_condition_1 S U lam m ξ

def independent_sum_bound (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ}, IndependentSum W n →
    local_measure_index W n → ℝ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (ξ : local_measure_index W n)
      (κ : ℝ), 0 < n → p ≠ 2 →
    BlockNormalForm ζ κ → SumUniformizationConditions ζ ξ → Q ζ ξ κ

def prime_congruence_condition_2 : Prop := submodule_residue_condition → prime_residue_condition_4 → independent_sum_bound fun _ ξ _ =>
    residue_independence_condition ξ
def modular_compatibility : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun ζ ξ κ => residue_independence_condition ξ → SumPullbackCompatibility ζ ξ κ
def modular_prime_condition_1 : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun ζ ξ κ => SumPullbackCompatibility ζ ξ κ → ∀ κ₁ l,
    IndependentSumAdditivity ζ κ κ₁ l → local_measure_distance_bound ξ l
def modular_prime_condition_14 : Prop := prime_measure_square_corner_bounds → even_theta_bound_1 fun S U lam m => witt_test_condition S U lam m IndependentDerivationEstimates
def witt_test_drop_derivation_estimates : Prop := even_theta_bound_1 fun S U lam m => witt_test_condition S U lam m IndependentDerivationEstimates →
    witt_test_condition S U lam m fun _ => True
def prime_residue_condition_8 : Prop := even_theta_bound_1 fun {p} _ _ _ _ S U lam m =>
    (∀ o, ∃ coordinate_values, local_index_and_sum_pullback S U lam o coordinate_values) →
  (witt_test_condition S U lam m fun _ => True) → ∀ ξ, local_index_and_sum_pullback S U lam m ξ →
    independent_sum_matrix_condition (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) ξ (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))
def local_measure_of_independent_sum_conditions : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun ζ ξ κ => residue_independence_condition ξ → SumPullbackCompatibility ζ ξ κ →
    independent_sum_matrix_condition ζ ξ κ →
  local_measure_threshold_condition ξ κ
def prime_reduction_property : Prop := independent_sum_bound fun ζ ξ κ => SumPullbackCompatibility ζ ξ κ → local_measure_threshold_condition ξ κ → local_measure_bound ξ κ
def prime_open_set_estimate : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (c : Core W) (n : ℕ)
    (ζ : IndependentSum c.W' n)
  (ξ : local_measure_index c.W' n) (κ : ℝ), (SumUniformizationConditions ζ ξ → SumUniformizationConditions (lift_independent_sum c ζ) fun Z w a =>
      c.exi_102 (ξ Z w a)) ∧
    (independent_sum_matrix_condition ζ ξ κ → independent_sum_matrix_condition (lift_independent_sum c ζ) (fun Z w a => c.exi_102 (ξ Z w a)) κ)
def prime_residue_condition_119 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (c : Core W)
    (D : CommonMeasureFamily c.W') (S : DerivationEmbeddingInvariance D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ), IsOpen U → U ⊆ ima_100 p → AffineRelationSystem p (recursive_weight_bound U) lam →
    ∃ ξ, ExactFibreBounds (lift_independent_sum c (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1))) ξ (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) lam
def modular_coefficient_condition : Prop := prime_residue_condition_119 → exists_equivariant_residue_models

theorem residue_transport_of_rule (lim : prime_measure_square_corner_bounds) (differential_membership_iff : submodule_residue_condition) (frame : prime_residue_condition_4)
    (congr : equivariant_prime_family_principle fun X => submodule_prime_residue_condition X) (analytic_bound_half_ball : equivariant_prime_family_principle fun X => submodule_prime_residue_hypothesis X)
    (orbit : prime_residue_condition_58)
    (line : congruence_lines_of_padic_word_evaluation) (exists_polynomial_lift_with_support : residue_subgroup_condition) (rule : local_index_witness_of_congruence_lines) (transport : prime_congruence_condition_2)
    (exists_bihomogeneous_coordinates : modular_compatibility)
    (modulus : modular_prime_condition_1) (leaf : modular_prime_condition_14) (relation_of_nonmembership : witt_test_drop_derivation_estimates) (action : prime_residue_condition_8)
    (has_100 : local_measure_of_independent_sum_conditions)
    (fibre : prime_reduction_property) (inc : prime_open_set_estimate) : prime_residue_condition_119 := by
  intro p _ _ W c D S U lam m hU hI ok
  have odd : p ≠ 2 := by have := S.meromorphic_data; omega
  have lines : equivariant_prime_family_principle fun X => Nonempty (CongruenceLineFamily X) := fun p _ m Ω κ X h =>
    line lim differential_membership_iff frame p m Ω κ X h (orbit lim p m Ω κ X h (congr p m Ω κ X h)
        (analytic_bound_half_ball p m Ω κ X h))
  have full : ∀ o, ∃ ξ, local_index_and_sum_pullback S U lam o ξ := fun o => by
    obtain ⟨ξ, hξ⟩ := rule lim exists_polynomial_lift_with_support lines p c.W' D S U lam o hU hI ok
    have ex := S.exact hU hI ok (o + 1)
    exact ⟨ξ, hξ, exists_bihomogeneous_coordinates lim p _ _ _ ξ _ o.succ_pos odd ex hξ.1
        (transport differential_membership_iff frame p _ _ _ ξ _ o.succ_pos odd ex hξ.1)⟩
  obtain ⟨ξ, hξ⟩ := full m
  have act : independent_sum_matrix_condition (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) ξ (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) :=
    action p c.W' D S U lam m hU hI ok full
      (relation_of_nonmembership p c.W' D S U lam m hU hI ok (leaf lim p c.W' D S U lam m hU hI ok)) ξ hξ
  have ex := (S.exact hU hI ok (m + 1)).exi_102 c
  have rule' := (inc p W c _ _ ξ (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))).1 hξ.1.1
  have act' : independent_sum_matrix_condition _ (fun Z w a => c.exi_102 (ξ Z w a)) _ := (inc p W c _ _ ξ _).2 act
  have tr : residue_independence_condition fun Z w a => c.exi_102 (ξ Z w a) :=
      transport differential_membership_iff frame p _ _ _ _ _ m.succ_pos odd ex rule'
  have fr := exists_bihomogeneous_coordinates lim p _ _ _ _ _ m.succ_pos odd ex rule' tr
  have eventually_one_le_weighted_norm_sq : local_measure_threshold_condition (fun Z w a => c.exi_102 (ξ Z w a)) _ :=
      has_100 lim p _ _ _ _ _ m.succ_pos odd ex rule' tr fr act'
  exact ⟨_, ex, fr, modulus lim p _ _ _ _ _ m.succ_pos odd ex rule' fr _ _
      (lift_independent_sum_additivity c (S.moment_bounds_of_normalization ok.pf ok.le)), eventually_one_le_weighted_norm_sq,
    fibre p _ _ _ _ _ m.succ_pos odd ex rule' fr eventually_one_le_weighted_norm_sq, tr, act'⟩

end w_arith.AllDegreesForm_1

import Mathlib
import P.SmallParameterValuation_M38332
import P.ArithmeticAction_M22590
import P.PolynomialAtlasHypotheses_M98368
import P.CoefficientBoundOfAlgebraicIndependenc_M37629
import P.CompatibleValuationFamily_M90262
import P.NumberFieldCoordinateConditions_M83901

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.E

noncomputable section

def complex_basic_locus {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (F : MvPolynomial (Fin n) K) : Set (Fin n → ℂ) :=
  {x | x ∈ complex_zero_locus_of_ideal p ∧ MvPolynomial.aeval x F = 0}

def toC {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K) : Fin n → ℂ :=
  fun k => algebraMap K ℂ (y k)

def pair_constraint_set {n : ℕ} (C : FixedPairDecomposition n) (i k i' k' : Fin n) (X : ℝ) : Set (Fin n → ℂ) :=
  {x | x ∈ C.V ∧ ∃ N N' : ℕ, (N : ℝ) ≤ X ∧ (N' : ℝ) ≤ X ∧ Bou_100 N x i k ∧ Bou_100 N' x i' k'}

def differential_system_local_valuation_condition : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ F : MvPolynomial (Fin n) K, F ∉ p →
          (complex_basic_locus p F).Finite ∧ ∀ x ∈ complex_basic_locus p F, ∃ y ∈ ideal_zero_locus p, x = toC y

def differential_system_valuation_condition : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∃ C : FixedPairDecomposition n, C.V = complex_zero_locus_of_ideal p ∧
          (∀ k : Fin n, k ∈ C.S ↔ ∀ a : K, MvPolynomial.X k - MvPolynomial.C a ∉ p) ∧
            ∀ k : Fin n, k ∉ C.S → ∃ a : K, C.c k = algebraMap K ℂ a

def decode_assignment : Prop := differential_system_local_valuation_condition ∧ differential_system_valuation_condition

def double_block_equiv : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ T : Finset (Fin n), coordinate_ideal_condition_1 T p →
          ∀ C : FixedPairDecomposition n, C.V = complex_zero_locus_of_ideal p → ∀ P : FinitePadicDifferentialData n, Over P C → Indep P (C.S ∩ T)

def pair_constraint_subpower_count : Prop :=
  ∀ (n : ℕ) (C : FixedPairDecomposition n) (i k i' k' : Fin n), s(i, k) ≠ s(i', k') →
    (∀ P : FinitePadicDifferentialData n, Over P C → Indep P (EllipticFunctionArithmetic.H.evaluation_pair_mem_relation C.S i k i' k')) →
    (∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∉ C.S → ¬ IsCM_1 (C.c a)) →
    (∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), ∀ b ∈ ({i, k, i', k'} : Finset (Fin n)),
      a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ complex_polynomial_relation N (C.c a) (C.c b)) →
    ∀ ε : ℝ, 0 < ε → ∃ C0 : ℝ, ∀ X : ℝ, 1 ≤ X →
      (pair_constraint_set C i k i' k' X).Finite ∧ ((pair_constraint_set C i k i' k' X).ncard : ℝ) ≤ C0 * X ^ ε

def indexed_polynomial_row : Prop := pair_constraint_subpower_count

def polynomial_zero_locus_condition : Prop := decode_assignment → double_block_equiv → pair_constraint_subpower_count → EllipticFunctionArithmetic.differential_field_condition_15

def fixed_pair_decomposition_condition : Prop := decode_assignment ∧ double_block_equiv ∧ indexed_polynomial_row

def polynomial_decomposition_condition : Prop :=
  EllipticFunctionArithmetic.I.holds_for_admissible_forms → EllipticFunctionArithmetic.J.coefficient_bound_polynomial_matrix_condition → EllipticFunctionArithmetic.J.matrix_polynomial_relation_1 → EllipticFunctionArithmetic.J.polynomial_symmetry_root_and_matrix_conditions → EllipticFunctionArithmetic.P.complex_sequence_estimate → EllipticFunctionArithmetic.P.mutual_dependence_and_separation_1 → differential_system_local_valuation_condition → double_block_equiv

def polynomial_relation_condition_74 : Prop :=
  EllipticFunctionArithmetic.P.exists_embedding_of_dvd_discr → EllipticFunctionArithmetic.J.matrix_polynomial_relation_1 → EllipticFunctionArithmetic.J.polynomial_symmetry_root_and_matrix_conditions → EllipticFunctionArithmetic.J.polynomial_normalization_condition_2 → EllipticFunctionArithmetic.H.polynomial_derivative_bound → pair_constraint_subpower_count

theorem locus_bound_eq_decomposition_bound {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : FixedPairDecomposition n) (hC : C.V = complex_zero_locus_of_ideal p)
    (i k i' k' : Fin n) (X : ℝ) : bounded_coordinate_locus p i k i' k' X = pair_constraint_set C i k i' k' X := by
  unfold bounded_coordinate_locus pair_constraint_set
  rw [hC]

theorem fixed_pair_set_mono {n : ℕ} (C : FixedPairDecomposition n) (i k i' k' : Fin n) {X X' : ℝ} (h : X ≤ X') :
    pair_constraint_set C i k i' k' X ⊆ pair_constraint_set C i k i' k' X' := by
  rintro x ⟨hx, N, N', hN, hN', hr, hr'⟩
  exact ⟨hx, N, N', hN.trans h, hN'.trans h, hr, hr'⟩

theorem fixed_pair_set_empty_of_lt_one {n : ℕ} (C : FixedPairDecomposition n) (i k i' k' : Fin n) {X : ℝ} (h : X < 1) :
    pair_constraint_set C i k i' k' X = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, N, N', hN, -, hr, -⟩
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hr.one_le_log_norm_discr_sum
  linarith

theorem to_complex_mem_decomposition {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : FixedPairDecomposition n) (hC : C.V = complex_zero_locus_of_ideal p)
    (y : Fin n → K) (hy : y ∈ ideal_zero_locus p) : toC y ∈ C.V := by
  rw [hC]
  exact map_mem_complex_zero_locus p y hy

theorem coordinate_eq_constant_outside_support {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : FixedPairDecomposition n) (hC : C.V = complex_zero_locus_of_ideal p)
    (y : Fin n → K) (hy : y ∈ ideal_zero_locus p) (a : Fin n) (ha : a ∉ C.S) :
    algebraMap K ℂ (y a) = C.c a :=
  C.const a ha (toC y) (to_complex_mem_decomposition p C hC y hy)

theorem multivariate_polynomial_estimate_8 : polynomial_zero_locus_condition := by
  intro number_field_polynomial_4 double_block_equiv_1 h_loc_12429 K h_loc_19442 h_loc_22761 iA n p hp hdim i k i' k' eva_108 h_le_7064 ε hε
  obtain ⟨C, h_loc_16063, -, -⟩ := number_field_polynomial_4.2 K n p hp hdim
  have h_loc_10636 : ∀ P : FinitePadicDifferentialData n, Over P C → Indep P (EllipticFunctionArithmetic.H.evaluation_pair_mem_relation C.S i k i' k') :=
    fun P hP => double_block_equiv_1 K n p hp hdim {i, k, i', k'} h_le_7064 C h_loc_16063 P hP
  have h_loc_15807 : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∉ C.S → ¬ IsCM_1 (C.c a) := by
    intro a ha haS commute_adjoin_of_commute_pow
    obtain ⟨y, hy, hy'⟩ := h_le_7064.1 a ha (C.c a) commute_adjoin_of_commute_pow
    exact hy' (coordinate_eq_constant_outside_support p C h_loc_16063 y hy a haS)
  have h_loc_3178 : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), ∀ b ∈ ({i, k, i', k'} : Finset (Fin n)),
      a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ complex_polynomial_relation N (C.c a) (C.c b) := by
    intro a ha b hb haS h_le_3715 hab N hN
    obtain ⟨y, hy, hy'⟩ := h_le_7064.2 a ha b hb N hab
    rw [coordinate_eq_constant_outside_support p C h_loc_16063 y hy a haS, coordinate_eq_constant_outside_support p C h_loc_16063 y hy b h_le_3715] at hy'
    exact hy' hN
  obtain ⟨C0, analytic_geometry⟩ := h_loc_12429 n C i k i' k' eva_108 h_loc_10636 h_loc_15807 h_loc_3178 ε hε
  refine ⟨C0, fun X hX => ?_⟩
  rw [locus_bound_eq_decomposition_bound p C h_loc_16063]
  exact analytic_geometry X hX

theorem exists_decomposition_dim_one : ∃ (C : FixedPairDecomposition 1) (P : FinitePadicDifferentialData 1), Over P C :=
  ⟨EllipticFunctionArithmetic.I.unit_pair_decomposition, EllipticFunctionArithmetic.I.univariate_padic_differential_data, EllipticFunctionArithmetic.I.polynomial_over_base⟩

end

end EllipticFunctionArithmetic.E

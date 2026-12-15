import P.HasAnalyticBound_M12227

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def hilbert_growth_and_card_bound (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (cast_int_matrix A.F t)) +
    A.B.local_component_lifting t S

def matrix_map_submodule_inclusion : Prop :=
  ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.disjoint_average_norm_dist_bounds ℓ (⊤ : A.M.Sub ι) = (A.exi_101 ℓ).T.o.pow ι ∧ A.B.disjoint_average_norm_dist_bounds ℓ (⊥ : A.M.Sub ι) = ⊥ ∧
    A.B.disjoint_average_norm_dist_bounds ℓ (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F t) (⊥ : A.M.Sub κ)) = A.B.disjoint_average_norm_dist_bounds ℓ S ⊓ int_102.Sub.exi_108 t ⊥ ∧
    (A.B.disjoint_average_norm_dist_bounds ℓ S).map t ≤ A.B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix A.F t))

def has_prescribed_residue_degree : Prop :=
  ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.local_matrix_error ℓ (s * t) S + A.B.local_matrix_error ℓ t (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.local_matrix_error ℓ s (S.map (cast_int_matrix A.F t)) + A.B.local_matrix_error ℓ t S

def local_pairing_int_smul : Prop :=
  ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (q : ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    q ≠ 0 → A.B.local_matrix_error ℓ (q • t) S =
      A.B.local_matrix_error ℓ t S + ENNReal.ofReal (padicValInt ℓ q * Fin_101.eta_100 (S.map (cast_int_matrix A.F t)))

def local_matrix_error_zero_of_left_inverse : Prop :=
  ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (t : Matrix κ ι ℤ)
    (s : Matrix ι κ ℤ) (S : A.M.Sub ι), s * t = 1 → A.B.local_matrix_error ℓ t S = 0

def is_inert_prime : Prop :=
  ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ int_102.Sub.exi_108 (cast_int_matrix A.F t - cast_int_matrix A.F t') (⊥ : A.M.Sub κ) → A.B.local_matrix_error ℓ t S = A.B.local_matrix_error ℓ t' S

def degree_bot_and_top_eq_zero : Prop :=
  ∀ (A : MaskedCoefficientBounds) {ι : Type} [Fintype ι], A.dg.deg (⊥ : A.M.Sub ι) = 0 ∧ A.dg.deg (⊤ : A.M.Sub ι) = 0

def arithmetic_prime_bound_3 : Prop :=
  ∀ (A : MaskedCoefficientBounds) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι), A.B.toNormalizedMeasureAction.GeneratedSublattice S →
    hilbert_growth_and_card_bound A S (s * t) + hilbert_growth_and_card_bound A (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (s * t)) (⊥ : A.M.Sub μ)) t =
      hilbert_growth_and_card_bound A S t + hilbert_growth_and_card_bound A (S.map (cast_int_matrix A.F t)) s

def has_prime_above : Prop :=
  ∀ (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (c : ℤ)
    (q : ℕ) (S : A.M.Sub ι), A.B.toNormalizedMeasureAction.GeneratedSublattice S → c ≠ 0 → s * g = c • 1 → (∀ k i, (g k i).natAbs ≤ q) →
    hilbert_growth_and_card_bound A S g ≤ Fin_101.eta_100 S * Real.log q + integer_matrix_height g

def sum_index_log_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)), A.B.toNormalizedMeasureAction.GeneratedSublattice X →
    hilbert_growth_and_card_bound A X (left_projection_matrix ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2

def hilbert_growth_at_scaled_inr : Prop :=
  ∀ (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ] (K : A.M.Sub ι) (q : ℤ), A.B.toNormalizedMeasureAction.GeneratedSublattice K → q ≠ 0 →
    hilbert_growth_and_card_bound A K (q • inr_matrix κ ι) = Fin_101.eta_100 K * Real.log |(q : ℝ)|

def prime_distribution_hypothesis : Prop :=
  ∀ (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ int_102.Sub.exi_108 (cast_int_matrix A.F t - cast_int_matrix A.F t') (⊥ : A.M.Sub κ) → hilbert_growth_and_card_bound A S t = hilbert_growth_and_card_bound A S t'

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1

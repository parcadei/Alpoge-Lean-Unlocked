import P.HasAnalyticBound_M56708

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def hilbert_growth_and_card_bound (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg
      (S.map (cast_int_matrix A.F t)) +
    A.B.local_component_lifting t S

def matrix_map_submodule_inclusion : Prop :=
  ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    A.B.disjoint_average_norm_dist_bounds ℓ (⊤ : A.M.Sub ι) = (A.exi_101 ℓ).T.o.pow ι ∧ A.B.disjoint_average_norm_dist_bounds ℓ (⊥ : A.M.Sub ι) = ⊥ ∧
    A.B.disjoint_average_norm_dist_bounds ℓ (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F t) (⊥ : A.M.Sub κ)) = A.B.disjoint_average_norm_dist_bounds ℓ S ⊓ int_102.Sub.exi_108 t ⊥ ∧
    (A.B.disjoint_average_norm_dist_bounds ℓ S).map t ≤ A.B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix A.F t))

def has_prescribed_residue_degree : Prop :=
  ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
      (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.local_matrix_error ℓ (s * t) S + A.B.local_matrix_error ℓ t (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.local_matrix_error ℓ s (S.map (cast_int_matrix A.F t)) + A.B.local_matrix_error ℓ t S

def local_pairing_int_smul : Prop :=
  ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (q : ℤ) (t : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    q ≠ 0 → A.B.local_matrix_error ℓ (q • t) S =
      A.B.local_matrix_error ℓ t S + ENNReal.ofReal (padicValInt ℓ q * Fin_101.eta_100 (S.map (cast_int_matrix A.F t)))

def local_matrix_error_zero_of_left_inverse : Prop :=
  ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
      (t : Matrix κ ι ℤ)
    (s : Matrix ι κ ℤ) (S : A.M.Sub ι), s * t = 1 → A.B.local_matrix_error ℓ t S = 0

def is_inert_prime : Prop :=
  ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    S ≤ int_102.Sub.exi_108 (cast_int_matrix A.F t - cast_int_matrix A.F t') (⊥ : A.M.Sub κ) → A.B.local_matrix_error ℓ t S =
        A.B.local_matrix_error ℓ t' S

def degree_bot_and_top_eq_zero : Prop :=
  ∀ (A : MaskedCoefficientBounds) {ι : Type} [Fintype ι], A.dg.deg (⊥ : A.M.Sub ι) = 0 ∧ A.dg.deg (⊤ : A.M.Sub ι) = 0

def arithmetic_prime_bound_3 : Prop :=
  ∀ (A : MaskedCoefficientBounds) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ)
      (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι), A.B.toNormalizedMeasureAction.GeneratedSublattice S →
    hilbert_growth_and_card_bound A S (s * t) + hilbert_growth_and_card_bound A (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (s * t)) (⊥ : A.M.Sub μ)) t =
      hilbert_growth_and_card_bound A S t + hilbert_growth_and_card_bound A (S.map (cast_int_matrix A.F t)) s

def has_prime_above : Prop :=
  ∀ (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : Matrix κ ι ℤ)
      (s : Matrix ι κ ℤ) (c : ℤ)
    (q : ℕ) (S : A.M.Sub ι), A.B.toNormalizedMeasureAction.GeneratedSublattice S → c ≠ 0 → s * g = c • 1 →
        (∀ k i, (g k i).natAbs ≤ q) →
    hilbert_growth_and_card_bound A S g ≤ Fin_101.eta_100 S * Real.log q + integer_matrix_height g

def sum_index_log_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)), A.B.toNormalizedMeasureAction.GeneratedSublattice X →
    hilbert_growth_and_card_bound A X (left_projection_matrix ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2

def hilbert_growth_at_scaled_inr : Prop :=
  ∀ (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ] (K : A.M.Sub ι) (q : ℤ),
      A.B.toNormalizedMeasureAction.GeneratedSublattice K → q ≠ 0 →
    hilbert_growth_and_card_bound A K (q • inr_matrix κ ι) = Fin_101.eta_100 K * Real.log |(q : ℝ)|

def prime_distribution_hypothesis : Prop :=
  ∀ (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ int_102.Sub.exi_108 (cast_int_matrix A.F t - cast_int_matrix A.F t') (⊥ : A.M.Sub κ) → hilbert_growth_and_card_bound A S t = hilbert_growth_and_card_bound A S t'

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1

end

end

section

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace has_prescribed_residue_degree
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem cast_int_matrix_mul (R : Type) [CommRing R] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    cast_int_matrix R (s * t) = cast_int_matrix R s * cast_int_matrix R t :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem inf_matrix_kernel_composition (A : MaskedCoefficientBounds) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (s * t)) (⊥ : A.M.Sub μ)).map (cast_int_matrix A.F t) =
      S.map (cast_int_matrix A.F t) ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F s) ⊥ := by
  rw [cast_int_matrix_mul, ← int_102.Sub.matrix_pullback_comp, int_102.Sub.map_inf_comap]

end has_prescribed_residue_degree

open has_prescribed_residue_degree in
theorem prescribed_residue_degree_of_prime_condition (disjoint_average_norm_dist_bounds : matrix_map_submodule_inclusion) : has_prescribed_residue_degree := by
  intro A ℓ ι κ μ _ _ _ s t S
  have hXY := (disjoint_average_norm_dist_bounds A ℓ t S).2.2.2
  have hK : A.B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix A.F t)) ⊓ int_102.Sub.exi_108 s ⊥ ⊓ (A.B.disjoint_average_norm_dist_bounds ℓ S).map t =
      (A.B.disjoint_average_norm_dist_bounds ℓ S ⊓ int_102.Sub.exi_108 (s * t) ⊥).map t := by
    rw [← int_102.Sub.matrix_pullback_comp, int_102.Sub.map_inf_comap, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.B.local_matrix_error ℓ (s * t) S = A.B.local_matrix_error ℓ s (S.map (cast_int_matrix A.F t)) +
      (A.B.pl ℓ).T.rel ((A.B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix A.F t))).map s) (((A.B.disjoint_average_norm_dist_bounds ℓ S).map t).map s) := by
    rw [PrimeLocalModels.local_matrix_error, cast_int_matrix_mul, ← int_102.Sub.ring_map_comp_compatible, ← int_102.Sub.ring_map_comp_compatible]
    exact (A.B.pl ℓ).T.rel_add (int_102.Sub.map_monomial_1 s hXY) (disjoint_average_norm_dist_bounds A ℓ s (S.map (cast_int_matrix A.F t))).2.2.2
  have h₂ := (A.B.pl ℓ).T.rel_eq_map_add_kernel s hXY
  rw [← (A.B.pl ℓ).T.rel_inf_right (_ ⊓ _), hK] at h₂
  have h₃ : A.B.local_matrix_error ℓ t (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (s * t)) (⊥ : A.M.Sub μ)) =
      (A.B.pl ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix A.F t)) ⊓ int_102.Sub.exi_108 s ⊥)
        ((A.B.disjoint_average_norm_dist_bounds ℓ S ⊓ int_102.Sub.exi_108 (s * t) ⊥).map t) := by
    rw [PrimeLocalModels.local_matrix_error, inf_matrix_kernel_composition, (disjoint_average_norm_dist_bounds A ℓ s (S.map (cast_int_matrix A.F t))).2.2.1,
        (disjoint_average_norm_dist_bounds A ℓ (s * t) S).2.2.1]
  rw [h₁, h₃, add_assoc, ← h₂]
  rfl

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1

end

end

section

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets int_102 int_102.Sub

namespace local_pairing_int_smul
variable (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem relative_value_map_bound (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (exists_det_difference_representation : A.B.disjoint_average_norm_dist_bounds ℓ (S ⊓ exi_108 (cast_int_matrix A.F t) (⊥ : A.M.Sub κ)) = A.B.disjoint_average_norm_dist_bounds ℓ S ⊓ exi_108 t ⊥)
    {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.exi_101 ℓ).T.rel ((A.B.disjoint_average_norm_dist_bounds ℓ S).map t) ((A.exi_101 ℓ).T.exists_uniform_valuation_bound_of_is_algebraic ϑ ((A.B.disjoint_average_norm_dist_bounds ℓ S).map t)) =
      ENNReal.ofReal (ϑ * Fin_101.eta_100 (S.map (cast_int_matrix A.F t))) := by
  have e := polynomial_matrix_compatibility.matrix_kernel_intersection_measure t (A.B.prime_congruence_1 ℓ S).1 (exists_det_difference_representation ▸ (A.B.prime_congruence_1 ℓ _).1) h
  rw [← exists_det_difference_representation, (A.B.prime_congruence_1 ℓ S).2, (A.B.prime_congruence_1 ℓ _).2, Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix A.F t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (Fin_101.subspace_measure_nonneg_1 _)) (mul_nonneg h (Fin_101.subspace_measure_nonneg_1 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e

end local_pairing_int_smul

theorem local_pairing_int_smul_of_prime (disjoint_average_norm_dist_bounds : matrix_map_submodule_inclusion) : local_pairing_int_smul := by
  intro A ℓ ι κ _ _ q t S hq
  classical
  have e : cast_int_matrix A.F (q • t) = (q : A.F) • cast_int_matrix A.F t := by
    ext
    simp [cast_int_matrix]
  have hC := (A.exi_101 ℓ).T.matrix_mem_1 t _ (A.B.prime_congruence_1 ℓ S).1.1
  have e' : (A.B.disjoint_average_norm_dist_bounds ℓ S).map (q • t) = (A.exi_101 ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ q) ((A.B.disjoint_average_norm_dist_bounds ℓ S).map t) := by
    rw [← A.B.exists_monic_annihilator_of_commute ℓ _ hC q hq, Sub.ring_map_comp_compatible, Matrix.smul_mul, Matrix.one_mul]
  rw [PrimeLocalModels.local_matrix_error, e, map_unit_smul (Int.cast_ne_zero.2 hq).isUnit,
    (A.exi_101 ℓ).T.rel_add (map_smul_le q t _) (disjoint_average_norm_dist_bounds A ℓ t S).2.2.2, e',
    local_pairing_int_smul.relative_value_map_bound A ℓ t S (disjoint_average_norm_dist_bounds A ℓ t S).2.2.1 (Nat.cast_nonneg _), PrimeLocalModels.local_matrix_error]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets int_102 int_102.Sub

theorem prime_matrix_bound_of_norm_estimate (disjoint_average_norm_dist_bounds : matrix_map_submodule_inclusion) : local_matrix_error_zero_of_left_inverse := by
  intro A ℓ ι κ _ _ _ t s S h
  classical
  have hc : cast_int_matrix A.F s * cast_int_matrix A.F t = 1 := by
    change s.map (Int.castRingHom A.F) * t.map (Int.castRingHom A.F) = 1
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - cast_int_matrix A.F t * cast_int_matrix A.F s = cast_int_matrix A.F (1 - t * s) := by
    ext i j
    simp [cast_int_matrix, Matrix.mul_apply, Matrix.one_apply]
  have h_loc_2541 : S.map (cast_int_matrix A.F t) = (⊤ ⊓ S.exi_108 (cast_int_matrix A.F s)) ⊓ Sub.exi_108
      (cast_int_matrix A.F (1 - t * s)) ⊥ := by
    rw [matrix_kernel_intersection_formula hc, top_inf_eq, inf_comm, e]
  have h_loc_16210 : A.B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix A.F t)) ≤ (A.B.disjoint_average_norm_dist_bounds ℓ S).map t := by
    rw [h_loc_2541, (disjoint_average_norm_dist_bounds A ℓ (1 - t * s) _).2.2.1, A.B.local_lattice_map_eq_inf, matrix_kernel_intersection_formula h]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact (A.exi_101 ℓ).T.ree_100 h_loc_16210

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1

end

end

section

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace is_inert_prime

theorem cast_int_matrix_sub (R : Type) [CommRing R] {ι κ : Type} (t t' : Matrix κ ι ℤ) :
    cast_int_matrix R (t - t') = cast_int_matrix R t - cast_int_matrix R t' :=
  Matrix.map_sub _ Int.cast_sub _ _

theorem disjoint_average_of_kernel_condition (disjoint_average_norm_dist_bounds : matrix_map_submodule_inclusion) (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι]
    [Fintype κ]
    {t t' : Matrix κ ι ℤ} {S : A.M.Sub ι}
    (h : S ≤ int_102.Sub.exi_108 (cast_int_matrix A.F t - cast_int_matrix A.F t') (⊥ : A.M.Sub κ)) :
    A.B.disjoint_average_norm_dist_bounds ℓ S ≤ int_102.Sub.exi_108 (t - t') ⊥ := by
  rw [← cast_int_matrix_sub] at h
  have exists_det_difference_representation := (disjoint_average_norm_dist_bounds A ℓ (t - t') S).2.2.1
  rw [inf_eq_left.2 h] at exists_det_difference_representation
  rw [exists_det_difference_representation]
  exact inf_le_right

end is_inert_prime

theorem inert_prime_of_arithmetic_condition (disjoint_average_norm_dist_bounds : matrix_map_submodule_inclusion) : is_inert_prime := by
  intro A ℓ ι κ _ _ t t' S h
  rw [PrimeLocalModels.local_matrix_error, PrimeLocalModels.local_matrix_error, has_hilbert_growth.submodule_map_congr h,
    has_hilbert_growth.submodule_map_congr (is_inert_prime.disjoint_average_of_kernel_condition disjoint_average_norm_dist_bounds A ℓ h)]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace degree_bot_and_top_eq_zero

variable (A : MaskedCoefficientBounds)

private theorem equiv_matrix_mul_symm {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    reindexing_matrix A.F e * reindexing_matrix A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [reindexing_matrix, Ne.symm hk])
    (by simp)]
  simp [reindexing_matrix, Matrix.one_apply, eq_comm]

theorem degree_bot_invariant_under_equivalence {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊥ : A.M.Sub ι) = A.dg.deg (⊥ : A.M.Sub κ) := by
  classical
  rw [← int_102.Sub.map_bot_1 (reindexing_matrix A.F e), A.dg.reindex e ⊥ (int_102.GeneratedSublattice.bot ι)]

theorem degree_top_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← int_102.Sub.map_top_of_right_inverse (equiv_matrix_mul_symm A e), A.dg.reindex e ⊤ (int_102.GeneratedSublattice.top ι)]

theorem degree_bot_sum_unit (ι : Type) [Fintype ι] :
    A.dg.deg (⊥ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊥ : A.M.Sub ι) := by
  rw [← int_102.Sub.sum_index_submodule_bot, A.dg.sum_index_submodule _ _ (int_102.GeneratedSublattice.bot ι) (int_102.GeneratedSublattice.bot Unit)]
  have unit : A.dg.deg (⊥ : A.M.Sub Unit) = 0 := A.degree_bound_of_coordinates_mem
  rw [unit, add_zero]

theorem degree_top_sum_unit (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← int_102.Sub.sum_index_top_top, A.dg.sum_index_submodule _ _ (int_102.GeneratedSublattice.top ι) (int_102.GeneratedSublattice.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.degree_top_1
  rw [unit, add_zero]

theorem degree_bot_top (n : ℕ) :
    A.dg.deg (⊥ : A.M.Sub (Fin n)) = 0 ∧ A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← degree_bot_sum_unit, degree_bot_invariant_under_equivalence A (Equiv.emptySum (Fin 0) Unit), ← degree_top_sum_unit,
      degree_top_equiv A (Equiv.emptySum (Fin 0) Unit)]
    exact ⟨A.degree_bound_of_coordinates_mem, A.degree_top_1⟩
  | succ n ih =>
    let e := (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
    rw [← degree_bot_invariant_under_equivalence A e, degree_bot_sum_unit, ← degree_top_equiv A e, degree_top_sum_unit]
    exact ih

end degree_bot_and_top_eq_zero

theorem prime_splitting_condition_holds : degree_bot_and_top_eq_zero := fun A ι _ => by
  rw [degree_bot_and_top_eq_zero.degree_bot_invariant_under_equivalence A (Fintype.equivFin ι),
      degree_bot_and_top_eq_zero.degree_top_equiv A (Fintype.equivFin ι)]
  exact degree_bot_and_top_eq_zero.degree_bot_top A _

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace arithmetic_prime_bound_3

variable {A : MaskedCoefficientBounds} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem cast_int_matrix_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : cast_int_matrix A.F (s * t) =
    cast_int_matrix A.F s * cast_int_matrix A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

theorem matrix_kernel_intersection (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (s * t)) (⊥ : A.M.Sub μ) ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F t)
        (⊥ : A.M.Sub κ) =
      S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F t) (⊥ : A.M.Sub κ) := by
  rw [cast_int_matrix_mul, ← int_102.Sub.matrix_pullback_comp, inf_assoc, ← int_102.Sub.comap_inf_1, inf_bot_eq]

theorem integer_matrix_image_bot (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (s * t)) (⊥ : A.M.Sub μ)).map (cast_int_matrix A.F t) =
      S.map (cast_int_matrix A.F t) ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F s) (⊥ : A.M.Sub μ) := by
  rw [cast_int_matrix_mul, ← int_102.Sub.matrix_pullback_comp, int_102.Sub.map_inf_comap]

theorem integer_matrix_image_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S.map (cast_int_matrix A.F (s * t)) = (S.map (cast_int_matrix A.F t)).map (cast_int_matrix A.F s) := by
  rw [cast_int_matrix_mul, int_102.Sub.ring_map_comp_compatible]

theorem local_component_eq_measure_to_real {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.matrix_subspace_measure t S ≠ ∞) :
    A.B.local_component_lifting t S = (A.B.matrix_subspace_measure t S).toReal := by
  rw [PrimeLocalModels.matrix_subspace_measure, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), PrimeLocalModels.local_component_lifting]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem local_lifting_add {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.B.toNormalizedMeasureAction.GeneratedSublattice S) (hS' : A.B.toNormalizedMeasureAction.GeneratedSublattice S') (t : Matrix κ ι ℤ)
    (t' : Matrix κ' ι' ℤ) :
    A.B.local_component_lifting t S + A.B.local_component_lifting t' S' =
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
          (A.B.local_matrix_error ℓ t S + A.B.local_matrix_error ℓ t' S')).toReal := by
  have h := A.dg.summable t S hS
  have h' := A.dg.summable t' S' hS'
  rw [local_component_eq_measure_to_real h, local_component_eq_measure_to_real h', ← ENNReal.toReal_add h h', PrimeLocalModels.matrix_subspace_measure, PrimeLocalModels.matrix_subspace_measure,
    ← ENNReal.tsum_add]
  simp only [mul_add]

theorem local_lifting_mul_add_kernel (mul : has_prescribed_residue_degree) {S : A.M.Sub ι} (hS : A.B.toNormalizedMeasureAction.GeneratedSublattice S) (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) :
    A.B.local_component_lifting (s * t) S + A.B.local_component_lifting t (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.local_component_lifting s (S.map (cast_int_matrix A.F t)) + A.B.local_component_lifting t S := by
  have hK : A.B.toNormalizedMeasureAction.GeneratedSublattice (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (s * t)) (⊥ : A.M.Sub μ)) :=
    int_102.GeneratedSublattice.inf hS (int_102.GeneratedSublattice.comap _ (int_102.GeneratedSublattice.bot μ))
  rw [local_lifting_add hS hK, local_lifting_add (int_102.GeneratedSublattice.map _ hS) hS]
  exact congrArg (fun f : Nat.Primes → ℝ≥0∞ =>
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ).toReal)
    (funext fun ℓ => mul A ℓ s t S)

end arithmetic_prime_bound_3

theorem arithmetic_prime_bound_of_residue_degree (mul : has_prescribed_residue_degree) : arithmetic_prime_bound_3 := by
  intro A ι κ μ _ _ _ s t S hS
  have := arithmetic_prime_bound_3.local_lifting_mul_add_kernel mul hS s t
  simp only [hilbert_growth_and_card_bound, arithmetic_prime_bound_3.matrix_kernel_intersection, arithmetic_prime_bound_3.integer_matrix_image_bot, arithmetic_prime_bound_3.integer_matrix_image_mul]
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

theorem finite_matrix_of_inert_prime : is_inert_prime → prime_distribution_hypothesis := by
  intro congr A ι κ _ _ t t' S h
  have h_loc_6126 : A.B.local_component_lifting t S = A.B.local_component_lifting t' S := by
    unfold PrimeLocalModels.local_component_lifting
    exact tsum_congr fun ℓ => by rw [congr A ℓ t t' S h]
  unfold hilbert_growth_and_card_bound
  rw [has_hilbert_growth.scheme_hom_ker_eq h, has_hilbert_growth.submodule_map_congr h, h_loc_6126]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1

end

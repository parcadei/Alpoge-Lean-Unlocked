import P.IntegralFiltrationAtInfty_M29951
import P.ExistsCommonExceptionalInteger_M13400
import P.HilbertGrowthAndCardBound_M63122
import P.HasAnalyticBound_M56708
import P.ImageTopEqPower_M80518
import P.CastIntMatrixMul_M33068
import P.LinearFormMatrixEntry_M89775
import P.HasSumLogPrimeMulValuation_M39212

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace PrimeRamification
variable {A : MaskedCoefficientBounds} {k : ℕ}

theorem local_matrix_error_ne_top (E : A.B.IntegralUnimodularTuple k) (ℓ : Nat.Primes) (e : ℕ) :
    A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 e) (E.map_111 e) ≠ ⊤ := by
  have sum := A.dg.summable (PolynomialMatrixMethods.ev 0 e) (E.map_111 e) (E.generated_polynomial_filtrations (fun v => (E.fin v).2) e e).2
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem prime_density_bound_of_unimodular_tuple (backward_orbit_weight : PrimeDistributions.has_density_bound) (E : A.B.IntegralUnimodularTuple k) {s u : A.Pol_101} {G : ℕ}
    (hk : 2 ≤ k)
    (hs : s ≠ 0) (hu : u ∣ s) (h0 : E.uniform_polynomial_criterion (0, 1)) (h1 : E.uniform_polynomial_criterion ((s : A.F), 1)) (ℓ : Nat.Primes)
    (W : Finset ℤ) :
    ∑ a ∈ W, A.B.prime_submodule_distance ℓ (u ^ G) ((E.exi_113 (0, 1)).step a)
        ((E.exi_113 ((s : A.F), 1)).step ((a : ℝ) - G * k)) ≤
      PrimeDistributions.local_tuple_weight A E ℓ := by
  set f : ℤ → ℝ := fun a => A.B.prime_submodule_distance ℓ (u ^ G) ((E.exi_113 (0, 1)).step a)
    ((E.exi_113 ((s : A.F), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : weighted_atlas_transform.is_bounded_integral_filtration (E.exi_113 (0, 1)) E.arithmetic_compatibility_of_three_comparisons := E.fiber_value_eq_of_criterion h0 ▸ E.integral_filtration_at_infty h0.1
  have hI1 : weighted_atlas_transform.is_bounded_integral_filtration (E.exi_113 ((s : A.F), 1)) E.arithmetic_compatibility_of_three_comparisons := E.fiber_value_eq_of_criterion h1 ▸ E.integral_filtration_at_infty h1.1
  have h_loc_16545 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons)).image (fun j : ℕ => (E.arithmetic_compatibility_of_three_comparisons : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.arithmetic_compatibility_of_three_comparisons : ℝ) := by exact_mod_cast h
      have e0 : (E.exi_113 (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.exi_113 (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.exi_113 ((s : A.F), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.exi_113 ((s : A.F), 1)).anti (show (a : ℝ) - G * k ≤ -(E.arithmetic_compatibility_of_three_comparisons : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, PrimeLocalModels.prime_submodule_distance, e0, e1]
      rw [(A.exi_101 ℓ).T.ree_100 le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.arithmetic_compatibility_of_three_comparisons : ℤ) < a := by
        by_contra h'
        rw [not_lt] at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.arithmetic_compatibility_of_three_comparisons - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.exi_113 (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.exi_113 (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, PrimeLocalModels.prime_submodule_distance, e0]
      rw [(A.exi_101 ℓ).T.ree_100 (((A.B.disjoint_average_norm_dist_bounds ℓ).mono bot_le).trans le_sup_left), ENNReal.toReal_zero]
  have combine_arithmetic_bounds : ∀ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
      f ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - j) ≤ (A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (j + 1)) (E.map_111 (j + 1))).toReal := by
    intro j _
    have exists_square_parameter_configuration := backward_orbit_weight A E ℓ s u j G hk hs hu h0 h1
    simp only [hf, PrimeLocalModels.prime_submodule_distance]
    push_cast
    exact ENNReal.toReal_mono (local_matrix_error_ne_top E ℓ (j + 1)) exists_square_parameter_configuration
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ =>
            ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), f ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (j + 1))
        (E.map_111 (j + 1))).toReal :=
        Finset.sum_le_sum combine_arithmetic_bounds
    _ = PrimeDistributions.local_tuple_weight A E ℓ := rfl

theorem sum_log_bounds_le (k R H : ℕ) :
    400 * ((k * R : ℕ) : ℝ) ^ 2 * Real.log (2 * (H : ℝ) * (k * R : ℕ)) ≤
        prime_counting_scale 2000 k R H := by
  have exh_100 : 0 ≤ Real.log (2 * (H : ℝ) * (k * R : ℕ)) := by
    have h := Real.log_natCast_nonneg (2 * H * (k * R))
    push_cast at h ⊢
    exact h
  have hsq : (0 : ℝ) ≤ ((k * R : ℕ) : ℝ) ^ 2 := by positivity
  unfold prime_counting_scale
  push_cast at exh_100 hsq ⊢
  nlinarith [mul_nonneg hsq exh_100]

end PrimeRamification

open PrimeRamification in
theorem prime_bound_of_log_weight (h_loc_2605 : PrimeDistributions.prime_log_weight_bound) (backward_orbit_weight : PrimeDistributions.has_density_bound) : prime_counting_condition := by
  intro A k R H N z C q s u G L a₀ hk hs hu hN hsN hL
  have h0 : C.E.uniform_polynomial_criterion (0, 1) := by
    have h := NumberFieldPrimeMeasures.finite_arithmetic_condition.exists_common_exceptional_integer C (s := 0) fun v e => hN v (by exact_mod_cast e.symm)
    simpa using h
  have h1 : C.E.uniform_polynomial_criterion ((s : A.F), 1) := NumberFieldPrimeMeasures.finite_arithmetic_condition.exists_common_exceptional_integer C hsN
  have h_loc_5339 : C.exi_113 0 = C.E.exi_113 (0, 1) := by simp [MaskedCoefficientBounds.FixedPairDecomposition.exi_113]
  have h_loc_4634 : C.E.arithmetic_compatibility_of_three_comparisons = k * R := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, C.range]
  set conjugate_point_condition : ℝ := ∑ v, A.D (z v) - A.D (C.exi_113 0) + prime_counting_scale 2000 k R H with h_mem_1889
  set f : ℤ → ℝ := fun a => A.B.prime_pair_weight_2 q (u ^ G) ((C.exi_113 0).step a)
      ((C.exi_113 s).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ conjugate_point_condition := by
    classical
    set S := (number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion (Algebra.norm ℤ (u ^ G)).natAbs).erase q with hS
    have hT := h_loc_2605 A C.E h0 S
    rw [h_loc_4634, C.bounded_weight_decomposition] at hT
    simp only [C.scaled_pair_sum] at hT
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ S, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            A.B.prime_submodule_distance ℓ (u ^ G) ((C.E.exi_113 (0, 1)).step a)
            ((C.E.exi_113 ((s : A.F), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, PrimeLocalModels.prime_pair_weight_2, Finset.mul_sum, MaskedCoefficientBounds.FixedPairDecomposition.exi_113, hS]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ S, Real.log ℓ * PrimeDistributions.local_tuple_weight A C.E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (prime_density_bound_of_unimodular_tuple backward_orbit_weight C.E hk hs hu h0 h1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ S, PrimeDistributions.local_tuple_weight A C.E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ conjugate_point_condition := by
          rw [h_mem_1889, h_loc_5339]
          linarith [sum_log_bounds_le k R H]
  have eva_108 : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le eva_108 (f := fun a => (L : ℝ) * f a)
    (g := fun _ => conjugate_point_condition) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end w_arith.AllDegreesForm_1.EquivariantRadialContraction

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace PrimeEmbeddings

theorem nat_abs_eval_zero_le_one (e : ℕ) (k : Unit) (i : Fin e) : (PolynomialMatrixMethods.ev 0 e k i).natAbs ≤ 1 := by
  rw [PolynomialMatrixMethods.ev_apply_eq_ev_proj]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · simp [zero_pow h.ne']

end PrimeEmbeddings

theorem finite_index_condition_of_analytic_bound : ∀ (_ : w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.has_analytic_bound), number_field_prime_hypothesis := by
  intro h_arg_12820 A e S hS
  have h := h_arg_12820 A (PolynomialMatrixMethods.ev 0 e) S 1 hS one_ne_zero (PrimeEmbeddings.nat_abs_eval_zero_le_one e)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Fintype.card_unit,
      Fintype.card_fin] at h
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace FinitePrimeFamily

theorem generated_sublattice_of_unimodular (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (e : ℕ) : A.B.toNormalizedMeasureAction.GeneratedSublattice (E.map_111 e) :=
  (E.generated_polynomial_filtrations (fun v => (E.fin v).2) e e).2

theorem one_le_valuation_max_coordinate {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem binary_monomial_row_nat_abs_le (p : ℤ × ℤ) (j : ℕ) (u : Unit) (i : Fin (j + 1)) :
    (binary_monomial_row p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [binary_monomial_row, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
      (Nat.pow_le_pow_left (le_max_right _ _) _)

theorem fiber_step_eq (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {p : ℤ × ℤ}
    (hp : E.uniform_polynomial_criterion ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : (E.map_111 (j + 1)).map (cast_int_matrix A.F (binary_monomial_row p (j + 1))) =
      (E.exi_113 ((p.1 : A.F), (p.2 : A.F))).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) := by
  have hidx : E.exists_common_coordinate_indexing ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) = j + 1 := by
    show ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - ⌈(E.arithmetic_compatibility_of_three_comparisons : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.arithmetic_compatibility_of_three_comparisons : ℝ) - j⌉ = (E.arithmetic_compatibility_of_three_comparisons : ℤ) - j := by
      rw [show (E.arithmetic_compatibility_of_three_comparisons : ℝ) - j = (((E.arithmetic_compatibility_of_three_comparisons : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.step_eq_map_binary_monomial hp, hidx]
  exact congrArg (fun t => (E.map_111 (j + 1)).map t) (map_binary_monomial_row (Int.castRingHom A.F) p (j + 1))

end FinitePrimeFamily

open FinitePrimeFamily in
theorem prime_condition_of_analytic_bound : ∀ (_ : w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.has_analytic_bound), prime_place_condition_2 := by
  intro h_arg_12820 A k E p j hcop hp hj
  have pos := one_le_valuation_max_coordinate hcop
  have K := h_arg_12820 A (binary_monomial_row p (j + 1)) (E.map_111 (j + 1)) (max p.1.natAbs p.2.natAbs ^ j)
    (generated_sublattice_of_unimodular A E (j + 1)) (pow_ne_zero j (by omega)) (binary_monomial_row_nat_abs_le p j)
  rw [fiber_step_eq A E hp j, Fintype.card_fin, Fintype.card_unit, Nat.cast_pow, Real.log_pow] at K
  have hm : scaled_observable_preserves_invariant_tensors (j + 1 + 1) ≤ scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons + 1) := integral_bound_mono_1 (by omega)
  have h₀ := reciprocal_integral_bound_nonneg (4 * E.arithmetic_compatibility_of_three_comparisons + 1)
  have hK : hilbert_growth_and_card_bound A (E.map_111 (j + 1)) (binary_monomial_row p (j + 1)) ≤
      Fin_101.eta_100 ((E.exi_113 ((p.1 : A.F), (p.2 : A.F))).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j)) * (j * ht p) + 2 * scaled_observable_preserves_invariant_tensors
          (j + 1 + 1) := by
    unfold hilbert_growth_and_card_bound
    rw [ht, fiber_step_eq A E hp j]
    exact K
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace PrimeDecomposition_1
open w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1

theorem nat_abs_pow_mul_le {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (a b : ℕ) :
    ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hβ a) (Nat.pow_le_pow_left hα b)

theorem first_transform_entry_bound {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (weighted_atlas_transform.bidiagonal_matrix α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold weighted_atlas_transform.bidiagonal_matrix
  split_ifs with h
  · have hm := m.2
    have hj := j.2
    calc _ ≤ M ^ ((m - j - 1 : ℕ) + (e - (m - j) : ℕ)) := nat_abs_pow_mul_le hα hβ _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

theorem second_transform_entry_bound {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (weighted_atlas_transform.reverse_bidiagonal_matrix α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold weighted_atlas_transform.reverse_bidiagonal_matrix
  split_ifs with h
  · have hj := j.2
    calc _ ≤ M ^ ((j - m : ℕ) + (e - 1 - (j - m) : ℕ)) := nat_abs_pow_mul_le hβ hα _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

variable (A : MaskedCoefficientBounds) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem cast_int_matrix_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : cast_int_matrix A.F (s * t) =
    cast_int_matrix A.F s * cast_int_matrix A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

omit [Fintype ι] [Fintype κ] in
theorem cast_smul_one_matrix [DecidableEq ι] (q : ℤ) : cast_int_matrix A.F (q • (1 : Matrix ι ι ℤ)) =
    (q : A.F) • 1 := by
  ext i j
  simp only [cast_int_matrix, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem map_integer_matrix_comp [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : (S.map (cast_int_matrix A.F l)).map (cast_int_matrix A.F t) = S := by
  rw [int_102.Sub.ring_map_comp_compatible, ← cast_int_matrix_mul, h, cast_smul_one_matrix,
    int_102.Sub.map_unit_smul (Int.cast_ne_zero.2 hq).isUnit, int_102.Sub.map_one_1]

theorem map_matrix_inf [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) :
    S.map (cast_int_matrix A.F l) ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F t) (⊥ : A.M.Sub ι) = ⊥ := by
  rw [← int_102.Sub.map_inf_comap, int_102.Sub.matrix_pullback_comp, ← cast_int_matrix_mul, h, cast_smul_one_matrix,
    int_102.Sub.matrix_map_unit_smul (Int.cast_ne_zero.2 hq).isUnit, int_102.Sub.comap_valuation_eq_one_iff_3, inf_bot_eq,
        int_102.Sub.map_bot_1]

theorem matrix_difference_preimage_bottom [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (h : t * l = q • 1) (hs : s * l = 1) (S : A.M.Sub ι) :
    S.map (cast_int_matrix A.F l) ≤ int_102.Sub.exi_108 (cast_int_matrix A.F t - cast_int_matrix A.F (q • s)) (⊥ : A.M.Sub ι) := by
  rw [int_102.Sub.map_le_iff_le_comap_1, int_102.Sub.matrix_pullback_comp, ← is_inert_prime.cast_int_matrix_sub, ← cast_int_matrix_mul,
      Matrix.sub_mul, h,
    Matrix.smul_mul, hs, sub_self, show cast_int_matrix A.F (0 : Matrix ι ι ℤ) =
        0 from Matrix.map_zero _ Int.cast_zero,
    int_102.Sub.matrix_preimage_zero]
  exact le_top

theorem generated_sublattice_valuation_bound [DecidableEq ι] (ℓ : Nat.Primes) {l : Matrix κ ι ℤ}
    {t s : Matrix ι κ ℤ} {q : ℤ}
    (hq : q ≠ 0) (h : t * l = q • 1) (hs : s * l = 1) {S : A.M.Sub ι}
    (hX : A.B.toNormalizedMeasureAction.GeneratedSublattice (S.map (cast_int_matrix A.F l))) :
    padicValInt ℓ q * Fin_101.eta_100 S ≤ (A.B.local_matrix_error ℓ t (S.map (cast_int_matrix A.F l))).toReal := by
  have eva_108 : A.B.local_matrix_error ℓ t (S.map (cast_int_matrix A.F l)) ≠ ∞ := by
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top (A.dg.summable t _ hX) ℓ (by
      rw [htop, ENNReal.mul_top hℓ])
  have exists_bounded_automorphy_factor_1 : (S.map (cast_int_matrix A.F l)).map (cast_int_matrix A.F s) = S := by
    simpa using map_integer_matrix_comp A one_ne_zero (by rw [hs, one_smul]) S
  have e := inert_prime_of_arithmetic_condition arithmetic_prime_property A ℓ t (q • s) (S.map (cast_int_matrix A.F l)) (matrix_difference_preimage_bottom A h hs S)
  rw [e, local_pairing_int_smul_of_prime arithmetic_prime_property A ℓ q s _ hq, exists_bounded_automorphy_factor_1] at eva_108 ⊢
  rw [ENNReal.toReal_add (fun h' => eva_108 (by rw [h', top_add])) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (Fin_101.subspace_measure_nonneg_1 _))]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem rank_log_scalar_bound [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1)
    (hs : s * l = 1) {S : A.M.Sub ι} (hX : A.B.toNormalizedMeasureAction.GeneratedSublattice (S.map (cast_int_matrix A.F l))) :
    Fin_101.eta_100 S * Real.log |(q : ℝ)| ≤ A.B.local_component_lifting t (S.map (cast_int_matrix A.F l)) := by
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (A.B.local_matrix_error ℓ t (S.map (cast_int_matrix A.F l))).toReal := by
    refine (ENNReal.summable_toReal (A.dg.summable t _ hX)).congr fun ℓ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  refine hasSum_le (fun ℓ => ?_) ((has_sum_log_prime_mul_valuation q).mul_left (Fin_101.eta_100 S)) hsum.hasSum
  have := mul_le_mul_of_nonneg_left (generated_sublattice_valuation_bound A ℓ hq h hs hX) (Real.log_natCast_nonneg ℓ)
  linarith

theorem mul_le_successive_difference (e : ℕ) {L m : ℝ} (hL : e = 0 → L = 0) :
    L * m ≤ L * (e * m) - L * (((e - 1 : ℕ) : ℝ) * m) := by
  rcases e with _ | e
  · simp [hL rfl]
  · rw [Nat.add_sub_cancel]
    push_cast
    linarith

theorem matrix_entry_bound_of_scaled_inverse (h_arg_12820 : w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.has_analytic_bound) {e : ℕ}
    {l : Matrix (Fin (e + 1)) (Fin e) ℤ}
    {s t : Matrix (Fin e) (Fin (e + 1)) ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * l = 1)
    (h : t * l = c ^ e • 1)
    (hb : ∀ k i, (t k i).natAbs ≤ c.natAbs ^ (e - 1)) {S : A.M.Sub (Fin e)}
    (hS : A.B.toNormalizedMeasureAction.GeneratedSublattice S) :
    A.dg.deg (S.map (cast_int_matrix A.F l)) ≤ A.dg.deg S - Fin_101.eta_100 S * Real.log (c.natAbs : ℝ) + 2 * scaled_observable_preserves_invariant_tensors
        (2 * e + 1) := by
  have hX : A.B.toNormalizedMeasureAction.GeneratedSublattice (S.map (cast_int_matrix A.F l)) := int_102.GeneratedSublattice.map _ hS
  have hq : c ^ e ≠ 0 := pow_ne_zero e hc
  have K := h_arg_12820 A t (S.map (cast_int_matrix A.F l)) (c.natAbs ^ (e - 1)) hX
      (pow_ne_zero _ (Int.natAbs_ne_zero.2 hc)) hb
  rw [map_matrix_inf A hq h, map_integer_matrix_comp A hq h, (prime_splitting_condition_holds A).1, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow] at K
  have T := rank_log_scalar_bound A hq h hs hX
  rw [Int.cast_pow, abs_pow, Real.log_pow, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast] at T
  have hm := mul_le_successive_difference e (L := Fin_101.eta_100 S) (m := Real.log (c.natAbs : ℝ)) fun he => by
    subst he
    rw [int_102.Sub.sub_eq_of_is_empty S ⊥, Fin_101.bottom_weight_eq_zero]
  have card : e + 1 + e = 2 * e + 1 := by omega
  rw [card] at K
  nlinarith

end PrimeDecomposition_1

open PrimeDecomposition_1 in
theorem finite_analytic_estimate : ∀ (_ : w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.has_analytic_bound), arithmetic_prime_hypothesis := by
  intro h_arg_12820 A p e S hcop hS
  obtain ⟨s, hs⟩ := weighted_atlas_transform.exists_left_inverse_linear_form_mul hcop.symm.neg_right e
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have hc : p.2 ≠ 0 := fun h₀ => by
      have : p.1 = 0 := by rw [h₀] at h; omega
      rw [this, h₀] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := matrix_entry_bound_of_scaled_inverse A h_arg_12820 hc hs (weighted_atlas_transform.left_inverse_mul_linear_form_eq_alpha_power _ _ e)
      (first_transform_entry_bound le_rfl (by rw [Int.natAbs_neg]; exact h) e) hS
    rw [ht, max_eq_right h]
    exact K
  · have hc : -p.1 ≠ 0 := fun h₀ => by
      have h₁ : p.1 = 0 := neg_eq_zero.1 h₀
      have : p.2 = 0 := by rw [h₁] at h; omega
      rw [h₁, this] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := matrix_entry_bound_of_scaled_inverse A h_arg_12820 hc hs (weighted_atlas_transform.right_minor_mul_linear_form_eq_beta_power _ _ e)
      (second_transform_entry_bound (M := (-p.1).natAbs) (by rw [Int.natAbs_neg]; exact h) le_rfl e) hS
    rw [ht, max_eq_left h]
    rwa [Int.natAbs_neg] at K

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions

end

end

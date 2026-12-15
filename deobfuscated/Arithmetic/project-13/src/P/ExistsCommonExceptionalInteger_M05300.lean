import P.HasAnalyticBound_M56708
import P.LocalDegreeErrorBound_M17792
import P.FinitePointModificationCongr_M12300
import P.LocalizedIndicatorWeightSubEq_M07097

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform int_102.Sub

namespace degree_eq_neg_sum
variable (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem degree_reindex (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.B.toNormalizedMeasureAction.GeneratedSublattice S) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) : A.dg.deg T = A.dg.deg S := by
  rw [← A.dg.reindex e S hS]
  have act : ∀ x : ι → A.M.W, arithmeticAction_1 A.M.W (reindexing_matrix A.F e) x = fun k => x (e.symm k) :=
    matrix_action_eq_reindex e.symm _ (fun k => by simp [reindexing_matrix]) fun k i hi => by
      simp only [reindexing_matrix, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  refine congrArg _ (ext_apply_of_mem fun x => (h x).trans ?_)
  constructor
  · exact fun hx => ⟨_, hx, by simp [act]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [act] using hy

theorem degree_eq_zero_of_empty [IsEmpty ι] (S : A.M.Sub ι) : A.dg.deg S = 0 := by
  have eq : ∀ S' : A.M.Sub ι, S' = ⊥ := fun S' => ext_apply_of_mem fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S'.1.zero_mem⟩
  have hS : A.B.toNormalizedMeasureAction.GeneratedSublattice S := eq S ▸ int_102.GeneratedSublattice.bot ι
  have h := A.dg.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (int_102.GeneratedSublattice.sum_index_submodule hS hS)
  rw [eq (int_102.Sub.map _ _), ← eq S, A.dg.sum_index_submodule S S hS hS] at h
  linarith

theorem degree_product_eq_sum (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.B.toNormalizedMeasureAction.GeneratedSublattice (S j)) →
    A.dg.deg (int_102.Sub.wei_100 S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι,
    (∀ j, A.B.toNormalizedMeasureAction.GeneratedSublattice (S j)) → A.dg.deg (int_102.Sub.wei_100 S : A.M.Sub (ι × J)) = ∑ j,
        A.dg.deg (S j))
    ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine degree_reindex A ((Equiv.refl ι).prodCongr e) (int_102.GeneratedSublattice.wei_100 fun j => hS (e j)) fun x => ?_
    rw [mem_weighted_product_iff, mem_weighted_product_iff]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (degree_eq_zero_of_empty A _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.B.toNormalizedMeasureAction.GeneratedSublattice (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← A.dg.sum_index_submodule _ _ (hS none) (int_102.GeneratedSublattice.wei_100 hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine degree_reindex A e (int_102.GeneratedSublattice.sum_index_submodule (hS none) (int_102.GeneratedSublattice.wei_100 hS')) fun x => ?_
    rw [mem_weighted_product_iff, mem_sum_index_submodule_iff, mem_weighted_product_iff, Option.forall]
    rfl

theorem sum_transform_degree {U : ι → A.M.Sub Unit} (h : ∀ j, A.B.toNormalizedMeasureAction.GeneratedSublattice (U j)) :
    A.dg.deg (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = ∑ j, A.dg.deg (U j) := by
  rw [← degree_product_eq_sum A ι U h]
  refine degree_reindex A (Equiv.uniqueProd ι Unit) (int_102.GeneratedSublattice.wei_100 h) fun x => ?_
  rw [mem_weighted_product_iff, weighted_atlas_transform.mem_coordinate_product_iff]
  rfl

theorem derivation_of_differential_mem_span (y : A.M.F) {R : ℕ} (hy : is_bounded_integral_filtration y R) :
    A.D y = -∑ j ∈ Finset.range (2 * R), A.finrank_adjoin_le_card_of_galois_labels (y.step ((R : ℝ) - j)) := by
  rw [MaskedCoefficientBounds.D, hy.integral_step_eq_sum_1 A.finrank_adjoin_le_card_of_galois_labels A.degree_bound_of_coordinates_mem A.degree_top_1,
    PrimeMatrixMethods.sum_int_ioc_eq_sum_range_reverse R fun a => A.finrank_adjoin_le_card_of_galois_labels (y.step a)]

end degree_eq_neg_sum

open degree_eq_neg_sum in
theorem degree_eq_neg_sum_holds : degree_eq_neg_sum := by
  intro A k E
  rw [PrimeMatrixMethods.lam, sum_transform_degree A (U :=
      fun i : PrimeMatrixMethods.ObservableFiltrationHypotheses E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [derivation_of_differential_mem_span A (E.z v) (E.int v), neg_neg, Finset.sum_range]
  rfl

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace ideal_counting_bound

theorem one_le_valued_linear_size {t : Matrix (Fin 2) (Fin 2) ℤ} (h : t.det = 1) : 1 ≤ valued_linear_size t := by
  by_contra hlt
  have h0 : ∀ i j, t i j = 0 := fun i j => by
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs)
        (Finset.mem_univ (i, j))
    unfold valued_linear_size at hlt
    exact Int.natAbs_eq_zero.1 (by simp only at hle; omega)
  rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at h
  simp at h

theorem exists_common_exceptional_integer {A : MaskedCoefficientBounds} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.FixedPairDecomposition k R H N z)
    {s : A.Pol_101}
    (hs : ∀ v, s ≠ N v) : C.E.uniform_polynomial_criterion ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.polynomial_expression_bound_map_of_monomials v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, C.E.cast v, C.exists_factorial_unit_threshold_of_std v, cast_int_matrix, PrimeResidues_4.prime_ideal_extension_step, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem binary_monomial_row_degree_bound (step : NumberFieldPrimeMeasures.has_prime_divisor) (zero : NumberFieldPrimeMeasures.degree_eq_zero_fin_empty) {A : MaskedCoefficientBounds} {k : ℕ}
    (E : A.B.IntegralUnimodularTuple k)
    (s : A.Pol_101) (hp : E.uniform_polynomial_criterion ((s : A.F), 1)) (n : ℕ) :
    -∑ j ∈ Finset.range n, A.finrank_adjoin_le_card_of_galois_labels ((E.map_111 (j + 1)).map (binary_monomial_row ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (NumberFieldPrimeMeasures.unimodular_atlas_subspace E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem log_one_add_le_sq_3 {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith

end ideal_counting_bound

open ideal_counting_bound in
theorem ideal_counting_of_split : NumberFieldPrimeMeasures.finite_arithmetic_condition → NumberFieldPrimeMeasures.finite_place_set_condition → NumberFieldPrimeMeasures.degree_eq_zero_fin_empty →
    NumberFieldPrimeMeasures.has_prime_divisor →
    NumberFieldPrimeMeasures.is_split_prime → NumberFieldPrimeMeasures.number_field_prime_condition_8 → ideal_counting_bound := by
  intro fiber sum zero step taylor recursive_weight_bound A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := exists_common_exceptional_integer C hs
  have hR : C.E.arithmetic_compatibility_of_three_comparisons = k * R := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, C.range]
  have hx : (C.E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := by exact_mod_cast hR
  rw [MaskedCoefficientBounds.FixedPairDecomposition.exi_113, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) :=
    Finset.sum_nonneg fun v _ => A.degree_nonneg_of_rank_zero (C.scaled_pair_sum v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.arithmetic_compatibility_of_three_comparisons with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, prime_counting_scale, hk]
    simpa using hD
  · have exists_derivative_valuation_step := binary_monomial_row_degree_bound step zero C.E s hp (2 * C.E.arithmetic_compatibility_of_three_comparisons)
    have hw : A.B.toNormalizedMeasureAction.GeneratedSublattice (C.E.map_111 (2 * C.E.arithmetic_compatibility_of_three_comparisons)) :=
      (C.E.generated_polynomial_filtrations (fun v => (C.E.fin v).2) (2 * C.E.arithmetic_compatibility_of_three_comparisons) (2 * C.E.arithmetic_compatibility_of_three_comparisons)).2
    have exists_unique_power_series_lift := taylor A s (2 * C.E.arithmetic_compatibility_of_three_comparisons) (C.E.map_111 (2 * C.E.arithmetic_compatibility_of_three_comparisons)) hw
    have exists_congruent_lift_of_small_coordinates := recursive_weight_bound A C.E (2 * C.E.arithmetic_compatibility_of_three_comparisons) ∅ h1 (by omega)
    simp only [C.scaled_pair_sum, C.bounded_weight_decomposition, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at exists_congruent_lift_of_small_coordinates
    unfold NumberFieldPrimeMeasures.unimodular_atlas_subspace at exists_derivative_valuation_step
    push_cast at exists_derivative_valuation_step exists_unique_power_series_lift exists_congruent_lift_of_small_coordinates
    rw [hx] at exists_derivative_valuation_step exists_unique_power_series_lift exists_congruent_lift_of_small_coordinates
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra eva_108
      rw [not_nonempty_iff] at eva_108
      simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (one_le_valued_linear_size (C.E.one v)).trans (C.bounded_weight_decomposition ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) :=
      Real.log_le_log two_pos (by nlinarith)
    have exc_100 := Real.log_two_gt_d9
    have exh_100 := log_one_add_le_sq_3 (by linarith : (0 : ℝ) ≤ k * R)
    set x : ℝ := k * R
    set L := Real.log (2 * H * x)
    have h2 : x ^ 2 * Real.log 2 ≤ x ^ 2 * L := by gcongr
    have h3 : x * Real.log (1 + 2 * x) ≤ x * (2 * x) := by gcongr
    have h4 : x ^ 2 ≤ x ^ 2 * (3 / 2 * L) := by
      have : (1 : ℝ) ≤ 3 / 2 * L := by linarith
      nlinarith
    unfold prime_counting_scale
    nlinarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 Ari_102.number_field_zeta_condition NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace exists_injective_reduction

theorem not_dvd_sub_of_twice_bound_lt {P H : ℕ} {a b : ℤ} (hab : a ≠ b) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hP : 2 * H < P) :
    ¬ (P : ℤ) ∣ a - b := by
  intro h
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hle : (P : ℤ) ≤ |a - b| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h)
  have hPz : 2 * (H : ℤ) < P := by exact_mod_cast hP
  linarith [abs_sub a b]

theorem injective_mod_of_twice_bound_lt {P H k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) (hle : ∀ v, |N v| ≤ H)
    (hP : 2 * H < P) : Function.Injective (fun v => (N v : ZMod P)) := by
  intro v w h
  by_contra hvw
  refine not_dvd_sub_of_twice_bound_lt (fun e => hvw (hN e)) (hle v) (hle w) hP ?_
  rw [← CharP.intCast_eq_zero_iff (ZMod P) P]
  push_cast
  exact sub_eq_zero.2 h

end exists_injective_reduction

open exists_injective_reduction in
theorem exists_injective_reduction_1 : exists_injective_reduction := by
  intro A k R H N z C π hP
  have eva_108 : Pairwise fun v w => ¬ ((π.1 : ℕ) : ℤ) ∣ N v - N w := fun v w hvw =>
    not_dvd_sub_of_twice_bound_lt (fun e => hvw (C.inj e)) (C.le v) (C.le w) hP
  refine ⟨⟨⟨fun v => cast_int_matrix _ (C.E.exists_factorial_unit_threshold_of_std v), fun v => ?_, fun v w hvw e => eva_108 hvw ?_,
    fun v => A.map_105 π (C.E.z v), C.E.R, fun v => A.bounded_filtration_map_residue π (C.E.int v)⟩, fun _ => rfl,
        fun _ => rfl, rfl⟩,
    injective_mod_of_twice_bound_lt C.inj C.le hP⟩
  · rw [← Int.cast_det, C.E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (prime_field_alg_closure π.1) (π.1 : ℕ)]
    simp only [cast_int_matrix, Matrix.map_apply, C.exists_factorial_unit_threshold_of_std, PrimeResidues_4.prime_ideal_extension_step] at e
    simp at e
    push_cast
    exact sub_eq_zero.2 e.symm

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures

end

end

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 Ari_102.number_field_zeta_condition NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace is_totally_split
variable {A : MaskedCoefficientBounds}

theorem bound_after_specialization (π : A.IntegralFieldRealization) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.Pol_101)
    (S : A.M.Sub κ) :
    A.B.red π (S.exi_108 (integer_matrix_to_field t)) ≤ (A.B.red π S).exi_108 (t.map π.exists_residue_specialization) := by
  rw [← int_102.Sub.map_le_iff_le_comap_1]
  exact (A.B.prime_family_compatibility π t _).trans ((A.B.red π).monotone (int_102.Sub.map_comap_le_1 _ _))

theorem reduction_lam_le (π : A.IntegralFieldRealization) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (PrimeMatrixMethods.lam z R) ≤ PrimeMatrixMethods.lam (fun v => A.map_105 π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := bound_after_specialization π (fun (_ : Unit) i => if i = j then (1 : A.Pol_101) else 0)
      ((z j.1).step (R j.1 - j.2))
  have e₁ : integer_matrix_to_field (fun (_ : Unit) i => if i = j then (1 : A.Pol_101) else 0) = fun _ i => if i =
      j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [integer_matrix_to_field, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.Pol_101) else 0) π.exists_residue_specialization =
      fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr

theorem reduction_filtration_le {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {π : A.IntegralFieldRealization} {E' : weighted_atlas_transform.Data_1 (A.exists_residue_specialization π).M k}
    (h : E.IsValuationRingSpecialization π E') (e : ℕ) :
    A.B.red π (E.map_111 e) ≤ E'.map_111 e := by
  rw [PrimeMatrixMethods.degree_filtration_eq_matrix_image E.toData_1 E.cast E.one, PrimeMatrixMethods.degree_filtration_eq_matrix_image E' h.1 E.one, h.2.2,
      funext h.2.1]
  have h₁ := bound_after_specialization π (cast_int_matrix A.Pol_101 (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e)) (PrimeMatrixMethods.lam E.z E.R)
  have e₁ : integer_matrix_to_field (cast_int_matrix A.Pol_101 (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e)) =
      cast_int_matrix A.F (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e) := by
    ext i j
    simp [integer_matrix_to_field, cast_int_matrix]
  have e₂ : (cast_int_matrix A.Pol_101 (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e)).map π.exists_residue_specialization =
      cast_int_matrix _ (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e) := by
    ext i j
    simp [cast_int_matrix]
  rw [e₁, e₂] at h₁
  exact h₁.trans (int_102.Sub.monotone_setoid_comap _ (reduction_lam_le π E.z E.R))

theorem integral_matrix_average_bound {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {π : A.IntegralFieldRealization} {E' : weighted_atlas_transform.Data_1 (A.exists_residue_specialization π).M k}
    (h : E.IsValuationRingSpecialization π E') (s : A.Pol_101)
    (e : ℕ) :
    Con_101.rel ((E'.map_111 e).map (binary_monomial_row (π.exists_residue_specialization s, 1) e) : (A.exists_residue_specialization π).M.Sub Unit)
      (A.dist_le_of_rare_residue_error π ((E.map_111 e).map (binary_monomial_row ((s : A.F), 1) e))) ≤
          Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e) := by
  have low := A.B.prime_family_compatibility π (binary_monomial_row (s, 1) e) (E.map_111 e)
  rw [weighted_atlas_transform.map_binary_monomial_row, integer_matrix_to_field, weighted_atlas_transform.map_binary_monomial_row, map_one, map_one] at low
  refine (Con_101.rel_antitone_right_1 _ low).trans ?_
  rw [← Fin_101.rel_to_real_eq_sub, ← A.B.eventually_exists_bounded_ratio_multiplier_1 π (E.map_111 e), ← Fin_101.relative_rank_eq_sub (reduction_filtration_le E h e)]
  exact ENNReal.toReal_mono (Fin_101.rel_ne_top_of_generic_fiberwise _ _) (RelativeSubmoduleMeasure.rel_map_le _ _ _ _)

theorem exists_common_exceptional_integer {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {π : A.IntegralFieldRealization} {E' : weighted_atlas_transform.Data_1 (A.exists_residue_specialization π).M k} (h : E.IsValuationRingSpecialization π E')
    {s : A.Pol_101}
    (hs : E'.uniform_polynomial_criterion (π.exists_residue_specialization s, 1)) : E.uniform_polynomial_criterion ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.exists_factorial_unit_threshold_of_std v 0 0 : A.Pol_101) * s + (E.exists_factorial_unit_threshold_of_std v 0 1 : A.Pol_101) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, E.cast v, cast_int_matrix] using h₀
  simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, h.1 v, cast_int_matrix] using congrArg π.exists_residue_specialization int

end is_totally_split

open is_totally_split in
theorem residue_map_distance_bound : is_totally_split := by
  intro A k E π E' s h hs'
  have hp := exists_common_exceptional_integer E h hs'
  have h_loc_4634 : E'.arithmetic_compatibility_of_three_comparisons = E.arithmetic_compatibility_of_three_comparisons := by rw [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, h.2.2, weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons]
  have hx : scale_radius_condition_1 (E'.exi_113 (π.exists_residue_specialization s, 1)) 1 E.arithmetic_compatibility_of_three_comparisons :=
    scale_radius_one_iff.2 (h_loc_4634 ▸ E'.fiber_value_eq_of_criterion hs' ▸ E'.integral_filtration_at_infty hs'.1)
  have hy : scale_radius_condition_1 (A.map_105 π (E.exi_113 ((s : A.F), 1))) 1 E.arithmetic_compatibility_of_three_comparisons :=
    scale_radius_one_iff.2 (MaskedCoefficientBounds.bounded_filtration_map_residue π (E.fiber_value_eq_of_criterion hp ▸ E.integral_filtration_at_infty hp.1))
  have mean : (E'.exi_113 (π.exists_residue_specialization s, 1)).mul_volume_ball_le_lintegral_of_circle_average = (A.map_105 π (E.exi_113 ((s : A.F), 1))).mul_volume_ball_le_lintegral_of_circle_average := by
    rw [MaskedCoefficientBounds.residue_map_preserves_invariants, ← E.fiber_value_eq_of_criterion hp, ← E'.fiber_value_eq_of_criterion hs', E.projection_weight_eq_sum_1 hp.1, E'.projection_weight_eq_sum_1 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact MaskedCoefficientBounds.residue_map_preserves_invariants π (E.z v)
  have l1 : ∫ a, Con_101.rel ((E'.exi_113 (π.exists_residue_specialization s, 1)).step a)
      ((A.map_105 π (E.exi_113 ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 (E'.map_111 (j + 1)) - Fin_101.eta_100 (E.map_111 (j + 1))) := by
    rw [integral_step_eq_sum one_pos (r := E.arithmetic_compatibility_of_three_comparisons) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => Con_101.ree_100 (by rw [hy.exists_computable_growth_exponent.low a (mul_one (E.arithmetic_compatibility_of_three_comparisons : ℝ) ▸ ha)]; exact
                                          le_top))
      (fun a ha => Con_101.ree_100 (by rw [hx.2.2 a (mul_one (E.arithmetic_compatibility_of_three_comparisons : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [PrimeMatrixMethods.sum_int_ioc_eq_sum_range_reverse _
      fun a => Con_101.rel ((E'.exi_113 (π.exists_residue_specialization s, 1)).step a) ((A.map_105 π (E.exi_113 ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [MaskedCoefficientBounds.map_to_residue_field_step, PrimeMatrixMethods.filtration_map_binary_row E.toData_1 hp, ← h_loc_4634,
        PrimeMatrixMethods.filtration_map_binary_row E' hs']
    exact integral_matrix_average_bound E h s _
  have law := (Mri_100.second_moment_sub_le_integral_dist hx.exists_computable_growth_exponent hy.exists_computable_growth_exponent).1
  rw [Mri_100.integral_abs_sub_eq_twice_rel mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.arithmetic_compatibility_of_three_comparisons.cast_nonneg (α := ℝ))]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 Ari_102.number_field_zeta_condition NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace reduction_evaluation_identity_1

theorem projective_point_affine_coordinates {A : MaskedCoefficientBounds} (π : A.IntegralFieldRealization) (s : A.Pol_101) : field_range_le_of_ratios_generate (witt_to_projective_point (π.2 s)) =
    (Pair.exists_residue_specialization π s, 1) := by
  simp [witt_to_projective_point, field_range_le_of_ratios_generate, Pair.exists_residue_specialization, WittVector.constantCoeff_apply]

end reduction_evaluation_identity_1

open reduction_evaluation_identity_1 in
theorem reduction_evaluation_identity : reduction_evaluation_identity_1 := by
  intro A k R H N z C π E' s h_loc_10644 hinj hoff
  have inj : Function.Injective (fun v => residue_point_over_closure (N v : ZMod π.1)) :=
    number_field_zeta_condition.PrimeResidues_4.injective_of_injective_mod.comp hinj
  unfold perfect_field_interpolant
  rw [PrimeLocalAnalysis.finite_point_modification_eq_data π.1 _ _ _ E' (fun v => residue_point_over_closure (N v : ZMod π.1)) (fun v => by simp)
      (fun v => ?_)
    (fun v => ?_), projective_point_affine_coordinates, E'.fiber_value_eq_of_criterion hoff]
  · simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, h_loc_10644.1 v, C.exists_factorial_unit_threshold_of_std v, cast_int_matrix, residue_point_over_closure, field_range_le_of_ratios_generate]
  · rw [inj.extend_apply, h_loc_10644.2.1 v, C.scaled_pair_sum v]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures

end

end

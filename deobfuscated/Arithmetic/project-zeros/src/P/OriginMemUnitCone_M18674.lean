module
public import P.TrivialPolynomialReduction_M33264
import P.PowUnit_M38715
import P.LogQuadraticBound_M09312
import P.RelTriangle_M51352

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.FiniteIntegration_2

open Ari_102 ExtendedRiemannHypothesis_1.Sub_100

variable {T : Closed_1} {ι : Type} [Fintype ι]

namespace ExtendedWeights

theorem origin_mem_unit_cone : T.o ∈ T.C Unit := by
  have h := T.matrix_card_le Unit (T.mem_valuation_subring_of_is_integral_2 Unit)
  rwa [Ari_102.Closed_1.pow_unit_1] at h

theorem standard_power_le_lattice {Λ : T.Sub Unit} (hΛ : Λ ∈ T.C Unit) {E : ℝ} (hb : T.Bounded_1 Λ E) (a : ℝ) :
    T.exists_uniform_valuation_bound_of_is_algebraic (a + E) (T.o.pow ι) ≤ T.exists_uniform_valuation_bound_of_is_algebraic a (Λ.pow ι) := by
  have h_mem_1701 : T.o.pow ι ∈ T.C ι := T.matrix_card_le ι (T.mem_valuation_subring_of_is_integral_2 ι)
  have h_mem_1912 : Λ.pow ι ∈ T.C ι := Ari_102.Closed_1.pow_mem_witt_evaluation_submodule hΛ
  rw [Ari_102.Closed_1.matrix_pow_prod_add_single a E h_mem_1701]
  refine (Ari_102.Closed_1.transform_le_transform_iff a (T.iterate_mem_ratio_closure E _ h_mem_1701) h_mem_1912).mpr ?_
  rw [Ari_102.Closed_1.transform_pow E origin_mem_unit_cone]
  exact Ari_102.int_102.Sub.span_insert_one_pow_mono hb.1

theorem lattice_le_standard_power {Λ : T.Sub Unit} (hΛ : Λ ∈ T.C Unit) {E : ℝ} (hb : T.Bounded_1 Λ E) (a : ℝ) :
    T.exists_uniform_valuation_bound_of_is_algebraic a (Λ.pow ι) ≤ T.exists_uniform_valuation_bound_of_is_algebraic (a + -E) (T.o.pow ι) := by
  have h_mem_1701 : T.o.pow ι ∈ T.C ι := T.matrix_card_le ι (T.mem_valuation_subring_of_is_integral_2 ι)
  have h_mem_1912 : Λ.pow ι ∈ T.C ι := Ari_102.Closed_1.pow_mem_witt_evaluation_submodule hΛ
  rw [Ari_102.Closed_1.matrix_pow_prod_add_single a (-E) h_mem_1701]
  refine (Ari_102.Closed_1.transform_le_transform_iff a h_mem_1912 (T.iterate_mem_ratio_closure (-E) _ h_mem_1701)).mpr ?_
  rw [Ari_102.Closed_1.transform_pow (-E) origin_mem_unit_cone]
  exact Ari_102.int_102.Sub.span_insert_one_pow_mono hb.2

theorem relative_shift_eq {A B : T.Sub ι} (hA : A ∈ T.C ι) (hB : B ∈ T.C ι) {c : ℝ} (hc : 0 ≤ c)
    (hBA : B ≤ A) (hAB : T.exists_uniform_valuation_bound_of_is_algebraic c A ≤ B) (hfA : T.rel A (T.exists_uniform_valuation_bound_of_is_algebraic c A) ≠ ∞) (hfB : T.rel B (T.exists_uniform_valuation_bound_of_is_algebraic c B) ≠ ∞) :
    (T.rel B (T.exists_uniform_valuation_bound_of_is_algebraic c B)).toReal = (T.rel A (T.exists_uniform_valuation_bound_of_is_algebraic c A)).toReal := by
  have h_le_8575 : T.exists_uniform_valuation_bound_of_is_algebraic c B ≤ T.exists_uniform_valuation_bound_of_is_algebraic c A := (Ari_102.Closed_1.transform_le_transform_iff c hB hA).mpr hBA
  have h_loc_22652 : T.exists_uniform_valuation_bound_of_is_algebraic c B ≤ B := T.ackermann_iterate_bound c hc B hB
  have h_loc_241 : T.exists_uniform_valuation_bound_of_is_algebraic c A ≤ A := T.ackermann_iterate_bound c hc A hA
  have hAB' : T.rel A B ≠ ∞ := ne_top_of_le_ne_top hfA (MatrixSubspaces_1.rel_antitone_right_1 _ A hAB)
  have map_zeta_ratio_inv_action : T.rel B A = 0 := T.ree_100 hBA
  have determinant_product_equations_of_fintype : T.rel (T.exists_uniform_valuation_bound_of_is_algebraic c B) B = 0 := T.ree_100 h_loc_22652
  have unit_equation_ratio_height_le : T.rel (T.exists_uniform_valuation_bound_of_is_algebraic c A) A = 0 := T.ree_100 h_loc_241
  have four_tuple_coordinates : T.rel (T.exists_uniform_valuation_bound_of_is_algebraic c B) (T.exists_uniform_valuation_bound_of_is_algebraic c A) = 0 := T.ree_100 h_le_8575
  have r1 : T.rel (T.exists_uniform_valuation_bound_of_is_algebraic c A) (T.exists_uniform_valuation_bound_of_is_algebraic c B) = T.rel A B := Ari_102.Closed_1.rel_transform_eq c hA hB
  have e1 := Ari_102.Closed_1.relative_index_add (S := A) (S' := B) (U := T.exists_uniform_valuation_bound_of_is_algebraic c B) hAB' (by rw [map_zeta_ratio_inv_action]; exact ENNReal.zero_ne_top)
    hfB (by rw [determinant_product_equations_of_fintype]; exact ENNReal.zero_ne_top)
  have e2 := Ari_102.Closed_1.relative_index_add (S := A) (S' := T.exists_uniform_valuation_bound_of_is_algebraic c A) (U := T.exists_uniform_valuation_bound_of_is_algebraic c B) hfA
    (by rw [unit_equation_ratio_height_le]; exact ENNReal.zero_ne_top) (by rw [r1]; exact hAB') (by rw [four_tuple_coordinates]; exact ENNReal.zero_ne_top)
  simp only [Ari_102.Closed_1.exists_common_coordinate_indexing, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates, r1, ENNReal.toReal_zero, sub_zero] at e1 e2
  linarith

end ExtendedWeights

open ExtendedWeights

variable {Λ : T.Sub Unit}

theorem lattice_inf_negative_power_eq (h : TrivialPolynomialReduction T Λ) {E : ℝ} (hE : 0 ≤ E) (hb : T.Bounded_1 Λ E) {S : T.Sub ι}
    (hS : T.PrincipalPartBasis S) :
    (T.prime_condition_change_point Λ h).PrincipalPartBasis (Λ.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-E) S) ∧ (T.prime_condition_change_point Λ h).exi_111 (Λ.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-E) S) = T.exi_111 S := by
  obtain ⟨hSC, hSo, hSt⟩ := hS
  have h_loc_4813 : T.o.pow ι ∈ T.C ι := T.matrix_card_le ι (T.mem_valuation_subring_of_is_integral_2 ι)
  have h_loc_24903 : Λ ∈ T.C Unit := T.matrix_card_le Unit h.1
  have hQ : Λ.pow ι ∈ T.C ι := Ari_102.Closed_1.pow_mem_witt_evaluation_submodule h_loc_24903
  have int_109 : T.exists_uniform_valuation_bound_of_is_algebraic (-E) S ∈ T.C ι := T.iterate_mem_ratio_closure (-E) S hSC
  have hX : Λ.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-E) S ∈ T.C ι := (T.C ι).inf_mem hQ int_109
  have hpure : (T.prime_condition_change_point Λ h).PrincipalPartBasis (Λ.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-E) S) := by
    refine ⟨hX, inf_le_left, fun t ht => ?_⟩
    show Λ.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-E) S ⊓ T.exists_uniform_valuation_bound_of_is_algebraic t (Λ.pow ι) = T.exists_uniform_valuation_bound_of_is_algebraic t (Λ.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-E) S)
    have key := congrArg (T.exists_uniform_valuation_bound_of_is_algebraic (-E)) (hSt t ht)
    rw [Ari_102.Closed_1.shift_inf (-E) hSC (T.iterate_mem_ratio_closure t _ h_loc_4813), ← Ari_102.Closed_1.matrix_pow_prod_add_single (-E) t h_loc_4813,
      ← Ari_102.Closed_1.matrix_pow_prod_add_single (-E) t hSC, show -E + t = t + -E by ring] at key
    have h_mem_608 : T.exists_uniform_valuation_bound_of_is_algebraic t (Λ.pow ι) ≤ Λ.pow ι := T.ackermann_iterate_bound t ht _ hQ
    have height_linear_forms_le : T.exists_uniform_valuation_bound_of_is_algebraic t (Λ.pow ι) ≤ T.exists_uniform_valuation_bound_of_is_algebraic (t + -E) (T.o.pow ι) := lattice_le_standard_power h_loc_24903 hb t
    rw [Ari_102.Closed_1.shift_inf t hQ int_109, ← Ari_102.Closed_1.matrix_pow_prod_add_single t (-E) hSC, ← key]
    apply le_antisymm
    · exact le_inf inf_le_right (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans height_linear_forms_le))
    · exact le_inf (le_inf (inf_le_left.trans h_mem_608) (inf_le_right.trans inf_le_left)) inf_le_left
  refine ⟨hpure, ?_⟩
  set c : ℝ := 2 * E + 1 with h_arg_12545
  have hc : 0 ≤ c := by rw [h_arg_12545]; linarith
  have hcpos : 0 < c := by rw [h_arg_12545]; linarith
  have h_loc_24704 : T.rel (Λ.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-E) S) (T.exists_uniform_valuation_bound_of_is_algebraic c (Λ.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-E) S)) =
      ENNReal.ofReal (c * (T.prime_condition_change_point Λ h).exi_111 (Λ.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-E) S)) :=
    Ari_102.Closed_1.PrincipalPartBasis.rel_transform_eq hpure hc
  have h_loc_15499 : T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic c S) = ENNReal.ofReal (c * T.exi_111 S) :=
    Ari_102.Closed_1.PrincipalPartBasis.rel_transform_eq ⟨hSC, hSo, hSt⟩ hc
  have h_loc_12931 : T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-E) S) (T.exists_uniform_valuation_bound_of_is_algebraic c (T.exists_uniform_valuation_bound_of_is_algebraic (-E) S)) = T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic c S) := by
    rw [← Ari_102.Closed_1.matrix_pow_prod_add_single c (-E) hSC, add_comm c (-E), Ari_102.Closed_1.matrix_pow_prod_add_single (-E) c hSC,
      Ari_102.Closed_1.rel_transform_eq (-E) hSC (T.iterate_mem_ratio_closure c S hSC)]
  have hsq : T.exists_uniform_valuation_bound_of_is_algebraic c (T.exists_uniform_valuation_bound_of_is_algebraic (-E) S) ≤ Λ.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-E) S := by
    refine le_inf ?_ (T.ackermann_iterate_bound c hc _ int_109)
    rw [← Ari_102.Closed_1.matrix_pow_prod_add_single c (-E) hSC]
    calc T.exists_uniform_valuation_bound_of_is_algebraic (c + -E) S ≤ T.exists_uniform_valuation_bound_of_is_algebraic (c + -E) (T.o.pow ι) := (Ari_102.Closed_1.transform_le_transform_iff _ hSC h_loc_4813).mpr hSo
      _ ≤ T.exists_uniform_valuation_bound_of_is_algebraic (0 + E) (T.o.pow ι) := Ari_102.Closed_1.span_power_bound_antitone_1 (by rw [h_arg_12545]; linarith) h_loc_4813
      _ ≤ T.exists_uniform_valuation_bound_of_is_algebraic 0 (Λ.pow ι) := standard_power_le_lattice h_loc_24903 hb 0
      _ = Λ.pow ι := Ari_102.Closed_1.zero_stage_eq_self hQ
  have heq := relative_shift_eq int_109 hX hc inf_le_right hsq
    (by rw [h_loc_12931, h_loc_15499]; exact ENNReal.ofReal_ne_top) (by rw [h_loc_24704]; exact ENNReal.ofReal_ne_top)
  rw [h_loc_24704, h_loc_12931, h_loc_15499] at heq
  have h0 : 0 ≤ (T.prime_condition_change_point Λ h).exi_111 (Λ.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-E) S) := ENNReal.toReal_nonneg
  have h1 : 0 ≤ T.exi_111 S := ENNReal.toReal_nonneg
  rw [ENNReal.toReal_ofReal (mul_nonneg hc h0), ENNReal.toReal_ofReal (mul_nonneg hc h1)] at heq
  exact mul_left_cancel₀ hcpos.ne' heq

end ExtendedRiemannHypothesis_1.Sub_100.FiniteIntegration_2

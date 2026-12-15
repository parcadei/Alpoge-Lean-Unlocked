module
public import P.RegularAwayFromPoleCriterion_M80922
public import P.ComparisonGeneratorsEq_M90485
public import P.WeightedBasisChangeBound_M67234
public import P.SmallSectionOfPrimePowerWindow_M55288
public import P.WeightedLatticeBasisMono_M48828
public import P.UniformBasisBound_M24525
import all P.WeightedLatticeBasisMono_M48828

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace LocalPolynomialData

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} {C : LocalPolynomialData la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}
  (hG : Num_100 G) (hs : s.UniformBasisBound b) (h : C.ArithmeticChartSizeBound J b)
include hG hs h

theorem ArithmeticChartSizeBound.exists_scaled_basis_bound (hT : FramePoleHypotheses) (hd : d ≤ b) (he : X.BoundedSectionGenerators J e) (blo_104 : X.size ≤ J)
    (k : ValuationUnitChart s.σ.g) :
    ∃ (f : Fin (two_mul_sub_one_mul_pred s.σ.g k.1) → X.K) (lam : Fin (two_mul_sub_one_mul_pred s.σ.g k.1) → ℝ),
      WeightedLatticeBasis (X.exists_etale_factorization_1 k.1) ((C.presentation_relation hT).dis_101 (X.exists_etale_factorization_1 k.1) k.1) ((C.presentation_relation hT).norm s.unimodular_tuple_pair_height_weight k.1)
        ((jump_1^[5] G b : ℕ) * ((discr X.F).natAbs : ℝ) ^ jump_1^[5] G b) f lam ∧
      ∀ a, X.SmallSectionCondition J e (la s.σ.subfield_degree_condition_holds_1) k.1 (jump_1^[5] G b) (f a) ∧ 0 < lam a ∧
        |Real.log (lam a)| ≤ (jump_1^[5] G b : ℕ) * J := by
  classical
  have hg : 2 ≤ s.σ.g := s.σ.two_le
  have hk := Finset.mem_Icc.1 k.2
  set H := jump_1^[4] G with h_arg_11003
  have hH : Num_100 H := hG.prime_power_window_iterate_jump_1 4
  have height_linear_forms_le : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ H^[n] b → x ≤ jump_1^[5] G b := fun n hn hx =>
    hG.le_jump_succ_of_le_iterate (k := 4) hn hx
  have hGH : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ H b := fun n hn hx =>
    hG.le_jump_iterate_of_le (k := 1) (hG.le_jump_of_le_iterate hn hx) (by norm_num)
  have h_loc_20275 : ∀ {i j : ℕ}, i ≤ j → H^[i] b ≤ H^[j] b := fun hij => hH.iterate_le_size_add_mul hij le_rfl
  have hle_101 : ∀ {j : ℕ}, 1 ≤ j → H b ≤ H^[j] b := fun hj => hH.iterate_le_size_add_mul (i := 1) hj le_rfl
  have hg0 : s.σ.g ≤ G^[0] b := hs.model.prime_matrix_condition_of_siegel_geometry
  have hgb : s.σ.g ≤ G^[5] b := hG.hei_100 5 hs.model.prime_matrix_condition_of_siegel_geometry
  have hdb : d ≤ G^[5] b := hG.hei_100 5 hd
  have hcb : genus_dimension s.σ.g ≤ G^[5] b := genus_dimension_le_iterate_add_five hG (i := 0) hg0
  have residue_matrix_finset_property : k.1 ≤ G^[5] b := exponent_le_sum_exponent_of_injective hG (i := 0) hg0 k
  obtain ⟨u, hu, hli, hlo_136⟩ : ∃ u : Fin (two_mul_sub_one_mul_pred s.σ.g k.1) → X.K,
      (∀ a, X.SmallSectionCondition J e (la s.σ.subfield_degree_condition_holds_1) k.1 (G^[5 + 140] b) (u a)) ∧
      LinearIndependent X.F u ∧ Submodule.span X.F (Set.range u) = X.exists_etale_factorization_1 k.1 :=
    ApproximateRootTranslations.labelled_polynomial_condition.exists_pluricanonical_section_family hG hg hgb hdb hcb he (C.smooth_coordinates_of_affine_open (s.σ.base 0)) (C.smooth_coordinates_of_affine_open (s.σ.base 1))
      C.covers (by omega) residue_matrix_finset_property
  have hs0 : s.UniformBasisBound (G^[0] b) := hs
  have hm : two_mul_sub_one_mul_pred s.σ.g k.1 ≤ H b := hGH 9 (by norm_num) (polynomial_index_le_iterate hG hgb residue_matrix_finset_property)
  have hΦ : Nat.card s.polynomial_family_index_1 ≤ H b := hGH 4 (by norm_num) (hs0.card_polynomial_index_le_2 hG)
  have hB : s.unimodular_tuple_pair_height_weight ≤ H b := hGH 20 (by norm_num) (hs0.pair_weight_le_iterate hG)
  have hn : s.σ.eight_times_genus_sub_one * s.β.d ≤ H b :=
    hGH 4 (by norm_num) (hG.mat_101 (hs.model.genus_expression_le_iterate_add_three hG (i := 0)) (hG.hei_100 3 hs.branch.degree))
  have h_loc_3057 : k.1 ≤ H b := hGH 5 (by norm_num) residue_matrix_finset_property
  have h_mem_1670 : b ≤ H b := hH.le_iterate_of_growth 1 b
  have h_le_3980 : s.σ.eight_times_genus_sub_one * s.β.d * (k.1 * s.j_invariant_height_bound) ≤ s.unimodular_tuple_pair_height_weight := by
    have hk' : k.1 ≤ 8 * s.σ.eight_times_genus_sub_one + 2 := by
      unfold ValuativeRankOneBounds.eight_times_genus_sub_one
      omega
    have hF : 0 < Fintype.card (dimension_indexed_polynomial_indices s.σ.g) := Fintype.card_pos
    unfold WeightedBasisData.unimodular_tuple_pair_height_weight WeightedBasisData.scaled_genus_degree_succ
    calc s.σ.eight_times_genus_sub_one * s.β.d * (k.1 * s.j_invariant_height_bound)
        ≤ (s.σ.eight_times_genus_sub_one * s.β.d + 1) * ((8 * s.σ.eight_times_genus_sub_one + 2) * s.j_invariant_height_bound) :=
          Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_right _ hk')
      _ ≤ Fintype.card (dimension_indexed_polynomial_indices s.σ.g) * (s.σ.eight_times_genus_sub_one * s.β.d + 1) *
          ((8 * s.σ.eight_times_genus_sub_one + 2) * s.j_invariant_height_bound) := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ hF
  have hdisc : Real.log ((discr X.F).natAbs : ℝ) ≤ max 1 J := by
    have h1 := X.number_field_log_bound_le_size
    simp only [w_arith.translated_modular_norm.number_field_log_bound] at h1
    rw [Nat.cast_natAbs]
    push_cast
    linarith [le_max_right 1 J]
  have h1 : C.ArithmeticChartSizeBound J (H^[2] b) := h.mono (h_mem_1670.trans (hle_101 (by norm_num)))
  have hu1 : ∀ a, X.SmallSectionCondition J e (la s.σ.subfield_degree_condition_holds_1) k.1 (H b) (u a) := fun a =>
    (hu a).mono (hGH 145 (by norm_num) le_rfl)
  have standard_coordinate_data : ∀ (η : s.polynomial_family_index_1) a,
      C.valuation_level J (s.standard_chart η) (H^[2] b) (((C.presentation_relation hT).frame η).triv k.1 (u a)) :=
    fun η a => ((h.mono h_mem_1670).triv hG (hs.mono h_mem_1670) (s.standard_chart η) η h_loc_3057 (hu1 a)).mono
      (hG.le_iterate_jump_succ (k := 3) (l := 4) (i := 1) (by norm_num) le_rfl)
  have h_le_1152 : ∀ h_arg_7219 : s.polynomial_family_index_1, Nat.card (Fin (two_mul_sub_one_mul_pred s.σ.g k.1)) ≤ H^[2] b := fun _ => by
    rw [Nat.card_fin]; exact hm.trans (hle_101 (by norm_num))
  have trace_bound_of_entry_bounds : ∀ η (γ : Fin (two_mul_sub_one_mul_pred s.σ.g k.1) → ℕ), ∑ a, γ a ≤ s.σ.eight_times_genus_sub_one * s.β.d →
      (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.size (((C.presentation_relation hT).frame η).polynomial_of_adjoin_element
        (∏ a, ((C.presentation_relation hT).frame η).triv k.1 (u a) ^ γ a)) ≤ H^[3] b := fun η γ hγ =>
    (h1.weight_filtration_bound hG η (κ := Fin (two_mul_sub_one_mul_pred s.σ.g k.1)) (h_le_1152 η)
      (standard_coordinate_data η) (fun a => ((C.genus_height_bound_3 hT k.1).isBounded η (u a) (hu a).mem).1)
      fun a => ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hγ).trans
        (hn.trans (hle_101 (by norm_num)))).trans
      (hG.le_iterate_jump_succ (k := 2) (l := 4) (i := 2) (by norm_num) le_rfl)
  have h3 : ∀ {x : ℕ}, x ≤ H b → x ≤ H^[3] b := fun hx => hx.trans (hle_101 (by norm_num))
  obtain ⟨f, lam, P, h_loc_10644, hf, hP, homogeneous_pred⟩ := LocalFrameFamily.local_frame_dimension_bound hG (b := H^[3] b)
    (Φ := s.polynomial_family_index_1) (S := C.presentation_relation hT) (E := X.exists_etale_factorization_1 k.1) (k := k.1) (u := u) (B := s.unimodular_tuple_pair_height_weight)
    (h3 hΦ) (h3 hm) (h3 hn) (h3 hB) (h3 (by rw [X.finrank_eq]; exact hd.trans h_mem_1670)) h_le_3980 hdisc (C.genus_height_bound_3 hT k.1) hli hlo_136 trace_bound_of_entry_bounds
  have hQ : jump_1^[2] G (H^[3] b) ≤ jump_1^[5] G b :=
    height_linear_forms_le 4 (by norm_num) (hG.le_iterate_jump_succ (k := 2) (l := 4) (i := 3) (by norm_num) le_rfl)
  have hJ1 : 1 ≤ J := X.one_le_prod_max_abs_1.trans blo_104
  have hD1 : (1 : ℝ) ≤ ((discr X.F).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero X.F)
  refine ⟨f, lam, weighted_lattice_basis_mono h_loc_10644 ?_ fun v x => LocalFrameFamily.place_norm_nonneg x, fun a => ⟨?_, ?_⟩⟩
  · exact mul_le_mul (by exact_mod_cast hQ) (pow_le_pow_right₀ hD1 hQ)
      (pow_nonneg (zero_le_one.trans hD1) _) (Nat.cast_nonneg _)
  · rw [hf a]
    have h_le_3288 : ∀ c, (field_weight_filtration X.F J).size (P a c) ≤ H^[4] b := fun c =>
      (hP a c).trans (hG.le_iterate_jump_succ (k := 2) (l := 4) (i := 3) (by norm_num) le_rfl)
    refine (ApproximateRootTranslations.SmallSectionCondition.small_section_of_prime_power_window hG (i := 0) (b := H^[4] b)
      (by rw [Nat.card_fin]; exact hm.trans (hle_101 (by norm_num))) h_le_3288 fun c => (hu1 c).mono (hle_101 (by norm_num))).mono ?_
    refine height_linear_forms_le 5 (by norm_num) ?_
    rw [Function.iterate_succ_apply']
    exact (hG.le_jump_of_le_iterate (n := 2) (by norm_num) le_rfl).trans (hG.iterate_jump_le_add 1 3 _)
  · obtain ⟨hpos, exh_100⟩ := homogeneous_pred a
    refine ⟨hpos, exh_100.trans ?_⟩
    rw [max_eq_right hJ1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (zero_le_one.trans hJ1)

end LocalPolynomialData

end w_arith.scalar_extension_condition_1

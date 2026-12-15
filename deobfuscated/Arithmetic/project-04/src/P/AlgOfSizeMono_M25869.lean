import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.InvariantSiegelFamily_M53115

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

namespace fixed_degree_log_reduction_holds

theorem alg_111 {g g' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {x : K}
    (h : Alg_102 g y x) (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem arithmetic_chart_size_mono {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : ArithmeticChartSizeBound s τ O) (hs : s ≤ s') : ArithmeticChartSizeBound s' τ O := by
  obtain ⟨z, hz, hs', hP⟩ := h
  exact ⟨z, hz, fun i => alg_111 (hs' i) hs, hP⟩

theorem invariant_siegel_family_mono_2 {n r s s' : ℕ} {X : Mie_100 n} {e : Fin r → X.K} (h : X.Inv_100 s e) (hs : s ≤ s') :
    X.Inv_100 s' e :=
  ⟨h.1.trans hs, fun i => alg_111 (h.2 i) hs⟩

theorem system_condition_mono {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K}
    (h : polynomial_direction_condition_1 g z) (hg : g ≤ g') : polynomial_direction_condition_1 g' z := by
  obtain ⟨hi, hn, s', hs', w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s', hs'.trans hg, w, fun l => alg_111 (hw l) hg, hgen⟩

theorem int_mul_mem_lattice {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (a : ℤ)
    (i : Fin N) : (a : K) * e i ∈ is_unit_of_specialized_block_matrix e := by
  have : (a : K) * e i = (a : ℚ) • e i := by rw [Rat.smul_def, Rat.cast_intCast]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

abbrev reconstruction_field {n : ℕ} (X : Mie_100 n) : FinitelyIndexedField :=
  { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }

theorem mul_embedding_sum_smul {n N : ℕ} {B : Mie_100 n} (C : AnalyticLocalSection B) (y : B.K) (e : Fin N → B.K)
    (q : Fin N → ℚ) (c : C.Y.K) :
    C.a * C.ι (y * ∑ j, q j • e j) * c = ∑ j, q j • (C.a * C.ι (y * e j) * c) := by
  simp only [Rat.smul_def, Finset.mul_sum, map_sum, map_mul, map_ratCast, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem specialized_span_mul {n N : ℕ} {B : Mie_100 n} (C : AnalyticLocalSection B) (y : B.K) (e : Fin N → B.K)
    (f : B.K) (hf : f ∈ is_unit_of_specialized_block_matrix e) : C.a * C.ι (y * f) ∈ is_unit_of_specialized_block_matrix (fun j => C.a * C.ι (y * e j)) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
  obtain ⟨q, rfl⟩ := hf
  exact ⟨q, by simpa using (mul_embedding_sum_smul C y e q 1).symm⟩

theorem large_degree_power_bounds {G : ℕ → ℕ} (hG : Num_100 G) (hML : valuation_extension_property_3) (hS : Pol_100.EquivariantRadialContraction G) {s n N : ℕ}
    {P : LieWordEvaluationData n} {e : Fin N → P.B.K} (hP : P.Pol_100 s) (he : P.B.Inv_100 s e) :
    ∀ C ∈ P.log, ∀ i j, Alg_102 (G^[2] s) C.Y.τ (C.a * C.ι (P.y i * e j)) := by
  intro C hC i j
  have hs : s ≤ G s := (hG.weight_lt_of_boundary_bound s).le
  have h1 : Alg_102 (G s) P.B.τ (P.y i * e j) :=
    (hS.1 (reconstruction_field P.B) s _ _ (hP.2.1.2 i) (he.2 j)).2.1
  have h2 : Alg_102 (G s) C.Y.τ (C.ι (P.y i * e j)) :=
    (((hML n C.Y).1 P.B C.ι C.map).2.2.1 (G s) _).2 h1
  exact (hS.1 (reconstruction_field C.Y) (G s) _ _ (alg_111 (hP.2.2.2 C hC).2.2 hs) h2).2.1

theorem exists_index_of_distinct_coordinates {G : ℕ → ℕ} (hG : Num_100 G) (hML : valuation_extension_property_3) (hS : Pol_100.EquivariantRadialContraction G)
    (h_loc_3728 : valuation_agreement_on_derivation_locus G) (hRS : local_bound_or_frame_valuation_agreement G) {s n L N : ℕ} {P : LieWordEvaluationData n}
    {e : Fin N → P.B.K} (hP : P.Pol_100 s) (he : P.B.Inv_100 s e) (hL : L ≤ s) {l : Fin N}
    (hl : ¬ P.uniform_extension_property L (e l)) :
    ∃ C ∈ P.log, ∃ (i : Fin P.N) (O : ValuationSubring C.Y.K) (l' : C.Y.K),
      ArithmeticChartSizeBound (G^[3] s) C.Y.τ O ∧ Alg_102 (G^[3] s) C.Y.τ l' ∧
      C.a * C.ι (P.y i * e l) * l' ∉ O ∧
      ∀ f ∈ is_unit_of_specialized_block_matrix e, (∀ k, P.pair_decomposition_compatible_1 1 (P.y k * f)) → C.a * C.ι (P.y i * f) * l' ∈ O := by
  have hs0 : s ≤ G^[0] s := le_rfl
  have h2 : s ≤ G^[2] s := hG.up hs0 (by norm_num)
  have h3 : G (G^[2] s) ≤ G^[3] s := hG.apply_le_iterate_succ le_rfl
  have hw := large_degree_power_bounds hG hML hS hP he
  obtain ⟨i, hi⟩ := not_forall.mp hl
  by_cases exh_100 : ∀ C ∈ P.log, C.Y.valuation_subring_derivation_condition C.t P.m (C.a * C.ι (P.y i * e l))
  · have h_loc_9509 : ∃ C ∈ P.reg, ∃ O, rationals_and_tuple_mem_valuation_subring O C.t ∧
        ¬ C.Y.local_function_bound_2 O L P.m (C.a * C.ι (P.y i * e l)) := by
      by_contra h
      push Not at h
      exact hi ⟨exh_100, h⟩
    obtain ⟨C, hC, O, hO, hnot⟩ := h_loc_9509
    have hCs := hP.2.2.2 C (P.sub hC)
    rcases hRS (G^[2] s) n L P.m C.r C.Y C.t _ O (system_condition_mono hCs.1 h2) (invariant_siegel_family_mono_2 hCs.2.1 h2)
      (hL.trans h2) (hP.2.2.1.trans h2) (hw C (P.sub hC) i l) hO with h | h
    · exact absurd h hnot
    obtain ⟨O', l', eval2_smul_of_is_homogeneous, hl', hout, combine_arithmetic_bounds⟩ := h
    refine ⟨C, P.sub hC, i, O', l', arithmetic_chart_size_mono eval2_smul_of_is_homogeneous h3, alg_111 hl' h3, hout, ?_⟩
    intro f _ hme_100
    exact combine_arithmetic_bounds _ (by simpa using (hme_100 i).2 C hC)
  · push Not at exh_100
    obtain ⟨C, hC, hnot⟩ := exh_100
    have hCs := hP.2.2.2 C hC
    obtain ⟨O', l', eval2_smul_of_is_homogeneous, hl', hout, combine_arithmetic_bounds⟩ := h_loc_3728 (G^[2] s) n P.m N C.r C.Y
      (fun j => C.a * C.ι (P.y i * e j)) C.t _ (system_condition_mono hCs.1 h2)
      ⟨he.1.trans h2, fun j => hw C hC i j⟩ (invariant_siegel_family_mono_2 hCs.2.1 h2) (hP.2.2.1.trans h2) hnot
    refine ⟨C, hC, i, O', l', arithmetic_chart_size_mono eval2_smul_of_is_homogeneous h3, alg_111 hl' h3, hout, ?_⟩
    intro f hf hme_100
    exact combine_arithmetic_bounds _ ⟨specialized_span_mul C _ e f hf, by simpa using (hme_100 i).1 C hC⟩

end fixed_degree_log_reduction_holds

open fixed_degree_log_reduction_holds in
theorem fixed_degree_log_reduction_holds : fixed_degree_log_reduction := by
  intro hML G G' h_le_8207 hS h_loc_12207 h_loc_3728 hRS s n L N P e hP he hL hex
  obtain ⟨l, hl⟩ := hex
  have hG := h_le_8207.1
  have h_mem_1466 := hS.1
  have up : ∀ {x i k : ℕ}, x ≤ G^[i] s → i ≤ k → x ≤ G^[k] s := fun hx hik => hG.up hx hik
  have hs0 : s ≤ G^[0] s := le_rfl
  obtain ⟨C, hC, i, O, l', hO, hl', hout, combine_arithmetic_bounds⟩ := exists_index_of_distinct_coordinates hG hML hS h_loc_3728 hRS hP he hL hl
  have hCs := hP.2.2.2 C hC
  have hw := large_degree_power_bounds hG hML hS hP he C hC i
  have hφ : ∀ j, Alg_102 (G^[4] s) C.Y.τ (C.a * C.ι (P.y i * e j) * l') := fun j =>
    (h_mem_1466 (reconstruction_field C.Y) (G^[3] s) _ _ (alg_111 (hw j) (up le_rfl (by norm_num))) hl').2.1
  obtain ⟨A, h_ne_zero_861, h_loc_23078, h_arg_4661⟩ := ((h_loc_12207 (G^[4] s) n C.Y
    (system_condition_mono hCs.1 (up hs0 (by norm_num)))).2.2 (N + 1)
    (fun j => C.a * C.ι (P.y i * e j) * l') O
    ⟨he.1.trans (up hs0 (by norm_num)), hφ⟩).2
    (arithmetic_chart_size_mono hO (up le_rfl (by norm_num))) ⟨l, hout⟩
  obtain ⟨i0, mul_vec_mem_kernel⟩ := Function.ne_iff.mp h_ne_zero_861
  have h_loc_1735 : A i0 ≠ 0 := mul_vec_mem_kernel
  have hAK : ∀ j, Alg_102 (G^[7] s) P.B.τ ((A j : ℤ) : P.B.K) := fun j =>
    (h_mem_1466 (reconstruction_field P.B) (G^[6] s) (e l) (e l) (alg_111 (he.2 l) (up hs0 (by norm_num)))
      (alg_111 (he.2 l) (up hs0 (by norm_num)))).2.2.2.2.2 (A j)
      ((h_loc_23078 j).trans (Nat.pow_le_pow_right (by norm_num)
        (hG.apply_le_iterate_succ (up le_rfl (by norm_num) : G^[4] s ≤ G^[5] s))))
  refine ⟨fun k => (A i0 : P.B.K) * e (i0.succAbove k) - (A (i0.succAbove k) : P.B.K) * e i0,
    ⟨(Nat.le_succ N).trans (he.1.trans (h_le_8207.le hs0 (by norm_num))), fun k => ?_⟩,
    fun k => sub_mem (int_mul_mem_lattice e _ _) (int_mul_mem_lattice e _ _), ?_⟩
  · have hp : ∀ (j j' : Fin (N + 1)), Alg_102 (G^[8] s) P.B.τ ((A j : P.B.K) * e j') :=
      fun j j' => (h_mem_1466 (reconstruction_field P.B) (G^[7] s) _ _ (hAK j)
        (alg_111 (he.2 j') (up hs0 (by norm_num)))).2.1
    have hn : Alg_102 (G^[9] s) P.B.τ (-((A (i0.succAbove k) : P.B.K) * e i0)) :=
      (h_mem_1466 (reconstruction_field P.B) (G^[8] s) _ _ (hp (i0.succAbove k) i0) (hp (i0.succAbove k) i0)).2.2.1
    have hsum := (h_mem_1466 (reconstruction_field P.B) (G^[9] s) _ _
      (alg_111 (hp i0 (i0.succAbove k)) (up le_rfl (by norm_num))) hn).1
    rw [← sub_eq_add_neg] at hsum
    exact alg_111 hsum (h_le_8207.le (hG.apply_le_iterate_succ (i := 9) le_rfl) (by norm_num))
  · intro f hf h_loc_17562
    have h_mem_1140 := combine_arithmetic_bounds f hf h_loc_17562
    rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
    obtain ⟨q, rfl⟩ := hf
    have hmem : ∑ j, q j • (C.a * C.ι (P.y i * e j) * l') ∈ O := by
      rw [← mul_embedding_sum_smul]; exact h_mem_1140
    have hq := h_arg_4661 q hmem
    have hK : ∑ j, (q j : P.B.K) * (A j : P.B.K) = 0 := by
      have := congrArg (Rat.cast : ℚ → P.B.K) hq
      push_cast at this
      exact this
    have hA : (A i0 : P.B.K) ≠ 0 := Int.cast_ne_zero.mpr h_loc_1735
    rw [Fin.sum_univ_succAbove _ i0] at hK
    refine ⟨fun k => q (i0.succAbove k) / A i0, ?_⟩
    rw [Fin.sum_univ_succAbove _ i0]
    simp only [Rat.smul_def]
    push_cast
    have hrel : ∑ k, (q (i0.succAbove k) : P.B.K) * (A (i0.succAbove k) : P.B.K) =
        -((q i0 : P.B.K) * (A i0 : P.B.K)) := by linear_combination hK
    calc ∑ k, (q (i0.succAbove k) : P.B.K) / (A i0 : P.B.K) *
          ((A i0 : P.B.K) * e (i0.succAbove k) - (A (i0.succAbove k) : P.B.K) * e i0)
        = ∑ k, (q (i0.succAbove k) : P.B.K) * e (i0.succAbove k) -
          (∑ k, (q (i0.succAbove k) : P.B.K) * (A (i0.succAbove k) : P.B.K)) /
            (A i0 : P.B.K) * e i0 := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp
      _ = (q i0 : P.B.K) * e i0 + ∑ k, (q (i0.succAbove k) : P.B.K) * e (i0.succAbove k) := by
          rw [hrel]
          field_simp
          ring

end w_arith.PolynomialLinearAlgebra_1.Cone

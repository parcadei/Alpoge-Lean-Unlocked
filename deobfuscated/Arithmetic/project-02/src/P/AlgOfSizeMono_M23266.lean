import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.InvariantSiegelFamily_M40294

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1

namespace valuation_property_of_finite_bounds

theorem alg_111 {g g' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {x : K}
    (h : Alg_102 g y x) (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem arithmetic_chart_size_mono {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : ArithmeticChartSizeBound s τ O) (hs : s ≤ s') : ArithmeticChartSizeBound s' τ O := by
  obtain ⟨z, hz, hs', hP⟩ := h
  exact ⟨z, hz, fun i => alg_111 (hs' i) hs, hP⟩

theorem invariant_siegel_family_mono_2 {d s s' N : ℕ} {X : CharZeroCoordinateData d} {e : Fin N → X.K} (h : X.Inv_100 s e) (hs : s ≤ s') :
    X.Inv_100 s' e :=
  ⟨h.1.trans hs, fun i => alg_111 (h.2 i) hs⟩

theorem valuation_derivation_of_form {d m : ℕ} {X : CharZeroCoordinateData d} {f : X.K} (h : X.IsForm_1 m f) : X.valuation_subring_derivation_condition m f :=
  fun O hO => (h O hO).imp fun _ hu => hu.2

theorem mul_mono_mem_span {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (c f : K)
    (hf : f ∈ is_unit_of_specialized_block_matrix e) : c * f ∈ is_unit_of_specialized_block_matrix (fun i => c * e i) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
  obtain ⟨q, rfl⟩ := hf
  exact ⟨q, by rw [Finset.mul_sum]; simp⟩

theorem int_mul_mem_lattice {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (a : ℤ)
    (i : Fin N) : (a : K) * e i ∈ is_unit_of_specialized_block_matrix e := by
  have : (a : K) * e i = (a : ℚ) • e i := by rw [Rat.smul_def, Rat.cast_intCast]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

abbrev reconstruction_field {d : ℕ} (X : CharZeroCoordinateData d) : FinitelyIndexedField :=
  { K := X.K, τ := Fin X.n, y := X.τ, indep := X.basis.1 }

end valuation_property_of_finite_bounds

open valuation_property_of_finite_bounds in
theorem valuation_property_of_finite_bounds : cone_tangent_specialization_condition := by
  intro G G' h_le_8207 hS h_loc_2340 residue_constant_3 h_loc_13004 s d L m j N X e hy he h_lt_325 hs hex
  obtain ⟨l, hl⟩ := hex
  have hG := h_le_8207.1
  have h_mem_1466 := hS.1
  have h_loc_22492 := hS.2.1
  have up : ∀ {x i k : ℕ}, x ≤ G^[i] s → i ≤ k → x ≤ G^[k] s := fun hx hik => hG.up hx hik
  have hs0 : s ≤ G^[0] s := le_rfl
  obtain ⟨c, O, l', hc, hO, hl', hout, combine_arithmetic_bounds⟩ : ∃ (c : X.K) (O : ValuationSubring X.K) (l' : X.K),
      Alg_102 (G^[3] s) X.τ c ∧ ArithmeticChartSizeBound (G^[3] s) X.τ O ∧ Alg_102 (G^[3] s) X.τ l' ∧
      c * e l * l' ∉ O ∧ ∀ f ∈ is_unit_of_specialized_block_matrix e, (∀ a, X.IsForm_1 m (X.y a ^ j * f)) → c * f * l' ∈ O := by
    by_cases exh_100 : ∀ a, X.valuation_subring_derivation_condition m (X.y a ^ j * e l)
    · have h_loc_9509 : ∃ O, X.Num_100 O ∧ ¬ X.local_function_bound_2 O L m (e l) := by
        by_contra h
        push Not at h
        exact hl ⟨exh_100, h⟩
      obtain ⟨O, hlo_168, hreg⟩ := h_loc_9509
      rcases h_loc_13004 s d L m X (e l) O hy h_lt_325 (by omega) (by omega) (he.2 l) hlo_168 with h | h
      · exact absurd h hreg
      obtain ⟨O', l', eval2_smul_of_is_homogeneous, hl', hout, combine_arithmetic_bounds⟩ := h
      have h1 : Alg_102 (G s) X.τ ((1 : ℤ) : X.K) :=
        ((h_mem_1466 (reconstruction_field X) s (e l) (e l) (he.2 l) (he.2 l)).2.2.2.2.2 1
          (by simpa using Nat.one_le_two_pow))
      have h_le_3485 : G s ≤ G^[3] s := up (hG.apply_le_iterate_succ hs0) (by norm_num)
      refine ⟨1, O', l', ?_, arithmetic_chart_size_mono eval2_smul_of_is_homogeneous h_le_3485, alg_111 hl' h_le_3485, by simpa using hout, ?_⟩
      · simpa using alg_111 h1 h_le_3485
      · intro f _ hf
        have := combine_arithmetic_bounds f (by simpa [X.one] using hf 1)
        simpa using this
    · push Not at exh_100
      obtain ⟨a, ha⟩ := exh_100
      have hq : Quo_100 s X.y (X.y a ^ j) := by
        refine ⟨MvPolynomial.X a ^ j, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp, by simp⟩
        · rw [totalDegree_X_pow]; omega
        · rw [X_pow_eq_monomial, support_monomial]; simpa using Nat.one_le_two_pow
        · simp
        · simpa [support_one] using Nat.one_le_two_pow
      have hc : Alg_102 (G s) X.τ (X.y a ^ j) := (h_loc_22492 (reconstruction_field X) s (Fin (d + 2))).1 X.y _
        (fun i => hy.2 i) hq
      have hc1 : Alg_102 (G^[1] s) X.τ (X.y a ^ j) := hc
      have he1 : ∀ i, Alg_102 (G^[2] s) X.τ (X.y a ^ j * e i) := fun i =>
        alg_111 ((h_mem_1466 (reconstruction_field X) (G^[1] s) _ _ hc1
          (alg_111 (he.2 i) (up hs0 (by norm_num)))).2.1) (hG.apply_le_iterate_succ le_rfl)
      have hF := residue_constant_3 (G^[2] s) d m (N + 1) X (fun i => X.y a ^ j * e i) (X.y a ^ j * e l)
        (invariant_siegel_family_mono_2 hy (up hs0 (by norm_num)))
        ⟨he.1.trans (up hs0 (by norm_num)), he1⟩
        (by have := up hs0 (k := 2) (by norm_num); omega) ha
      obtain ⟨O', l', eval2_smul_of_is_homogeneous, hl', hout, combine_arithmetic_bounds⟩ := hF
      have h3 : G (G^[2] s) ≤ G^[3] s := hG.apply_le_iterate_succ le_rfl
      refine ⟨X.y a ^ j, O', l', alg_111 hc1 (up le_rfl (by norm_num)),
        arithmetic_chart_size_mono eval2_smul_of_is_homogeneous h3, alg_111 hl' h3, hout, ?_⟩
      intro f hf h_loc_17562
      exact combine_arithmetic_bounds _ ⟨mul_mono_mem_span e _ f hf, valuation_derivation_of_form (h_loc_17562 a)⟩
  have hφ : ∀ i, Alg_102 (G^[5] s) X.τ (c * e i * l') := fun i => by
    have h4 : Alg_102 (G^[4] s) X.τ (c * e i) :=
      (h_mem_1466 (reconstruction_field X) (G^[3] s) _ _ hc (alg_111 (he.2 i) (up hs0 (by norm_num)))).2.1
    exact (h_mem_1466 (reconstruction_field X) (G^[4] s) _ _ h4 (alg_111 hl' (up le_rfl (by norm_num)))).2.1
  obtain ⟨A, h_ne_zero_861, h_loc_23078, h_arg_4661⟩ := h_loc_2340 (G^[5] s) d (N + 1) X (fun i => c * e i * l') O
    (invariant_siegel_family_mono_2 hy (up hs0 (by norm_num))) ⟨he.1.trans (up hs0 (by norm_num)), hφ⟩
    (arithmetic_chart_size_mono hO (up le_rfl (by norm_num))) ⟨l, hout⟩
  obtain ⟨i0, mul_vec_mem_kernel⟩ := Function.ne_iff.mp h_ne_zero_861
  have h_loc_1735 : A i0 ≠ 0 := mul_vec_mem_kernel
  have hAK : ∀ i, Alg_102 (G^[7] s) X.τ ((A i : ℤ) : X.K) := fun i =>
    (h_mem_1466 (reconstruction_field X) (G^[6] s) (e l) (e l) (alg_111 (he.2 l) (up hs0 (by norm_num)))
      (alg_111 (he.2 l) (up hs0 (by norm_num)))).2.2.2.2.2 (A i)
      ((h_loc_23078 i).trans (Nat.pow_le_pow_right (by norm_num) (hG.apply_le_iterate_succ le_rfl)))
  refine ⟨fun k => (A i0 : X.K) * e (i0.succAbove k) - (A (i0.succAbove k) : X.K) * e i0,
    ⟨(Nat.le_succ N).trans (he.1.trans (h_le_8207.le hs0 (by norm_num))), fun k => ?_⟩,
    fun k => sub_mem (int_mul_mem_lattice e _ _) (int_mul_mem_lattice e _ _), ?_⟩
  · have hp : ∀ (i i' : Fin (N + 1)), Alg_102 (G^[8] s) X.τ ((A i : X.K) * e i') := fun i i' =>
      (h_mem_1466 (reconstruction_field X) (G^[7] s) _ _ (hAK i) (alg_111 (he.2 i') (up hs0 (by norm_num)))).2.1
    have hn : Alg_102 (G^[9] s) X.τ (-((A (i0.succAbove k) : X.K) * e i0)) :=
      (h_mem_1466 (reconstruction_field X) (G^[8] s) _ _ (hp (i0.succAbove k) i0) (hp (i0.succAbove k) i0)).2.2.1
    have hsum := (h_mem_1466 (reconstruction_field X) (G^[9] s) _ _
      (alg_111 (hp i0 (i0.succAbove k)) (up le_rfl (by norm_num))) hn).1
    rw [← sub_eq_add_neg] at hsum
    exact alg_111 hsum (h_le_8207.le (hG.apply_le_iterate_succ (i := 9) le_rfl) (by norm_num))
  · intro f hf h_loc_17562
    have h_mem_1140 := combine_arithmetic_bounds f hf h_loc_17562
    rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
    obtain ⟨q, rfl⟩ := hf
    have hmem : ∑ i, q i • (c * e i * l') ∈ O := by
      convert h_mem_1140 using 1
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Rat.smul_def, Rat.smul_def]; ring
    have hq := h_arg_4661 q hmem
    have hK : ∑ i, (q i : X.K) * (A i : X.K) = 0 := by
      have := congrArg (Rat.cast : ℚ → X.K) hq
      push_cast at this
      exact this
    have hA : (A i0 : X.K) ≠ 0 := Int.cast_ne_zero.mpr h_loc_1735
    rw [Fin.sum_univ_succAbove _ i0] at hK
    refine ⟨fun k => q (i0.succAbove k) / A i0, ?_⟩
    rw [Fin.sum_univ_succAbove _ i0]
    simp only [Rat.smul_def]
    push_cast
    have hrel : ∑ k, (q (i0.succAbove k) : X.K) * (A (i0.succAbove k) : X.K) =
        -((q i0 : X.K) * (A i0 : X.K)) := by linear_combination hK
    calc ∑ k, (q (i0.succAbove k) : X.K) / (A i0 : X.K) *
          ((A i0 : X.K) * e (i0.succAbove k) - (A (i0.succAbove k) : X.K) * e i0)
        = ∑ k, (q (i0.succAbove k) : X.K) * e (i0.succAbove k) -
          (∑ k, (q (i0.succAbove k) : X.K) * (A (i0.succAbove k) : X.K)) / (A i0 : X.K) * e i0 := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp
      _ = (q i0 : X.K) * e i0 + ∑ k, (q (i0.succAbove k) : X.K) * e (i0.succAbove k) := by
          rw [hrel]
          field_simp
          ring

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

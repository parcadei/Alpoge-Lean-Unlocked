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

namespace integral_valuation_finiteness_holds

def reconstruction_field {d : ℕ} (X : CharZeroCoordinateData d) : FinitelyIndexedField where
  K := X.K
  τ := Fin X.n
  y := X.τ
  indep := X.basis.1

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (bombieri_lang_height_conjecture_holds_1 _ Unit g g' H H).1 h hb, he⟩

theorem scale_error_le_fourth_pow {d : ℕ} (X : CharZeroCoordinateData d) : X.n ≤ d + 2 := by
  have hT : Function.Injective X.T := (X.basis.1.injective).of_comp
  simpa using Fintype.card_le_of_injective X.T hT

theorem invariant_siegel_family_mono_2 {d N : ℕ} (X : CharZeroCoordinateData d) {e : Fin N → X.K} {s s' : ℕ} (h : s ≤ s') (he : X.Inv_100 s e) :
    X.Inv_100 s' e :=
  ⟨he.1.trans h, fun i => alg_111 h (he.2 i)⟩

theorem aeval_mem_of_integral_coeffs {d : ℕ} (X : CharZeroCoordinateData d) (p : MvPolynomial (Fin (d + 2)) ℤ) :
    aeval X.y p ∈ Algebra.adjoin ℚ (Set.range X.y) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem finite_dimensional_of_algebraic_subextension {d : ℕ} (X : CharZeroCoordinateData d) :
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range X.y)) X.K := by
  have h1 : Module.finrank (IntermediateField.adjoin ℚ (Set.range X.y)) X.K = 1 :=
    by rw [show IntermediateField.adjoin ℚ (Set.range X.y) = ⊤ from X.top]
       exact IntermediateField.finrank_top
  exact Module.finite_of_finrank_pos (by rw [h1]; norm_num)

end integral_valuation_finiteness_holds

theorem integral_valuation_finiteness_holds : integral_valuation_finiteness := by
  intro h_loc_18499 hPow G G' hGG' h_loc_2020 h_mem_2241 h_arg_266 g d X hX
  have hG : Num_100 G := hGG'.1
  obtain ⟨-, h_loc_22492, -, -, har_101, -⟩ := h_loc_2020
  have hn : X.n ≤ d + 2 := integral_valuation_finiteness_holds.scale_error_le_fourth_pow X
  have con_105 : d + 2 ≤ g := hX.1
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ : ∃ eventually_eq_of_equal_invariants, eventually_eq_of_equal_invariants = g * (X.n + 4) := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = eventually_eq_of_equal_invariants + X.n + 4 := ⟨_, rfl⟩
  have h_le_1386 : g ≤ m0 := by
    have : g ≤ g * (X.n + 4) := Nat.le_mul_of_pos_right g (by omega)
    omega
  obtain ⟨pair_eq_code_of_equality, eq_zero_of_rat_mul_integral, h_arg_8472⟩ := h_loc_18499 ℚ X.K X.n d X.D X.y X.injective X.zero X.one
    (integral_valuation_finiteness_holds.finite_dimensional_of_algebraic_subextension X) (eventually_eq_of_equal_invariants + 1)
  have complex_function_pairing : ∀ a, X.IsForm_1 m0 (X.y a ^ (eventually_eq_of_equal_invariants + 1) * pair_eq_code_of_equality) := by
    intro a O hO
    obtain ⟨u, hu1, hu2⟩ := h_arg_8472 O hO.1
    refine ⟨u, fun hg => hu1 hg.2, ?_⟩
    have e : eventually_eq_of_equal_invariants + 1 + X.n + 3 = m0 := by omega
    have := hu2 a
    rw [e] at this
    exact this
  have h_loc_9571 : X.IsForm_1 m0 pair_eq_code_of_equality := by simpa [X.one] using complex_function_pairing 1
  obtain ⟨N, e, h_monic_44, hlo_136⟩ := h_mem_2241 m0 d m0 X (integral_valuation_finiteness_holds.invariant_siegel_family_mono_2 X h_le_1386 hX) le_rfl
  have h_mem_59 : pair_eq_code_of_equality ∈ is_unit_of_specialized_block_matrix e := hlo_136 _ h_loc_9571
  obtain ⟨t, ht⟩ : ∃ t, t = G m0 := ⟨_, rfl⟩
  have h_loc_2112 : m0 ≤ t := ht ▸ (hG.weight_lt_of_boundary_bound m0).le
  have h_loc_18819 : N ≤ t := ht ▸ h_monic_44.1
  have h_loc_8879 : (integral_valuation_finiteness_holds.reconstruction_field X).Inv_100 t X.y :=
    ⟨by show Fintype.card (Fin X.n) ≤ t; simp; omega, by simp; omega,
      fun l => integral_valuation_finiteness_holds.alg_111 (by omega) (hX.2 l)⟩
  have hq : ∀ i, Quo_100 (G t) X.y (e i) := fun i =>
    har_101 (integral_valuation_finiteness_holds.reconstruction_field X) t (Fin (d + 2)) X.y (e i) h_loc_8879 (ht ▸ h_monic_44.2 i)
      (by show e i ∈ (gen X.y : IntermediateField ℚ X.K); rw [X.top]; trivial)
  choose a b ha hb analytic_polynomial_condition_of_special_linear hab using hq
  obtain ⟨P, hP⟩ : ∃ P, P = N * G t := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = P + 1 := ⟨_, rfl⟩
  obtain ⟨Δ, h_loc_24320⟩ : ∃ Δ : MvPolynomial (Fin (d + 2)) ℤ, Δ = ∏ i, b i := ⟨_, rfl⟩
  obtain ⟨hmono, -, h_le_6741, hC, -, -, hmul, ten_101, -, h_loc_25116, -, -, commuting_matrix_polynomial_relation, -⟩ :=
    bombieri_lang_height_conjecture_holds_1 (Fin (d + 2)) (Fin N) 0 0 0 0
  have hΔ : Bounded_1 P Δ := by
    have := ((bombieri_lang_height_conjecture_holds_1 (Fin (d + 2)) (Fin N) (G t) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ b (fun i _ => hb i)).2
    simpa [h_loc_24320, hP] using this
  have h_le_6955 : Δ.totalDegree ≤ L := hΔ.1.trans (by omega)
  have h_ne_zero_1261 : aeval X.y Δ ≠ 0 := by
    rw [h_loc_24320, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => analytic_polynomial_condition_of_special_linear i
  have h_mem_1382 : ∀ x ∈ is_unit_of_specialized_block_matrix e, aeval X.y Δ * x ∈ Algebra.adjoin ℚ (Set.range X.y) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [h_loc_24320, map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc, hab i]
      exact Subalgebra.mul_mem _
        (Subalgebra.prod_mem _ fun k _ => integral_valuation_finiteness_holds.aeval_mem_of_integral_coeffs X _)
        (integral_valuation_finiteness_holds.aeval_mem_of_integral_coeffs X _)
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul q x _ hx => rw [mul_smul_comm]; exact Subalgebra.smul_mem _ hx q
  obtain ⟨s2, det_eq_weight_two_minor⟩ : ∃ s2, s2 = L + m0 + (eventually_eq_of_equal_invariants + 1) + t := ⟨_, rfl⟩
  obtain ⟨map_polynomial_family_comp, h_arg_1951, h_ne_zero_1275, h_arg_3710, h_arg_10738⟩ :=
    h_arg_266 s2 d L m0 (eventually_eq_of_equal_invariants + 1) N X e (integral_valuation_finiteness_holds.invariant_siegel_family_mono_2 X (by omega) hX)
      (integral_valuation_finiteness_holds.invariant_siegel_family_mono_2 X (by omega) (ht ▸ h_monic_44)) (by omega) (by omega) pair_eq_code_of_equality h_mem_59 eq_zero_of_rat_mul_integral complex_function_pairing
  have hres := hPow d L m0 eventually_eq_of_equal_invariants X map_polynomial_family_comp Δ h_arg_10738 h_le_6955 (h_mem_1382 map_polynomial_family_comp h_arg_1951)
  obtain ⟨mul_vec_eq_zero_of_det_ne_zero, h_le_7763⟩ : ∃ mul_vec_eq_zero_of_det_ne_zero, mul_vec_eq_zero_of_det_ne_zero = G s2 + 2 * L := ⟨_, rfl⟩
  have h_lt_440 : s2 < G s2 := hG.weight_lt_of_boundary_bound s2
  have hsize : Alg_102 (G mul_vec_eq_zero_of_det_ne_zero) X.τ (map_polynomial_family_comp ^ L * aeval X.y Δ) := by
    let w : Option (Fin (d + 2)) → X.K := fun o => o.elim map_polynomial_family_comp X.y
    have hw : ∀ l, Alg_102 mul_vec_eq_zero_of_det_ne_zero (integral_valuation_finiteness_holds.reconstruction_field X).y (w l) := by
      intro l
      cases l with
      | none => exact integral_valuation_finiteness_holds.alg_111 (by omega) h_arg_3710
      | some i => exact integral_valuation_finiteness_holds.alg_111 (by omega) (hX.2 i)
    have hquot : Quo_100 mul_vec_eq_zero_of_det_ne_zero w (map_polynomial_family_comp ^ L * aeval X.y Δ) := by
      refine ⟨MvPolynomial.X none ^ L * rename some Δ, 1, ?_, ?_, by simp, ?_⟩
      · have h_le_3843 := bombieri_lang_height_conjecture_holds_1 (Option (Fin (d + 2))) (Fin (d + 2)) 1 0 (MvPolynomial.X none) 0
        have h1 := h_le_3843.2.2.2.2.2.2.2.1 (h_le_3843.2.2.1 none) L
        have h2 := (bombieri_lang_height_conjecture_holds_1 (Fin (d + 2)) (Option (Fin (d + 2))) P 0 Δ 0).2.2.2.2.2.2.2.2.2.1
          hΔ some
        have h3 := (bombieri_lang_height_conjecture_holds_1 (Option (Fin (d + 2))) (Fin (d + 2)) (L * 1) P
          (MvPolynomial.X none ^ L) (rename some Δ)).2.2.2.2.2.2.1 h1 h2
        exact (bombieri_lang_height_conjecture_holds_1 (Option (Fin (d + 2))) (Fin (d + 2)) (L * 1 + P) mul_vec_eq_zero_of_det_ne_zero _ 0).1
          (by omega) h3
      · have := (bombieri_lang_height_conjecture_holds_1 (Option (Fin (d + 2))) (Fin (d + 2)) mul_vec_eq_zero_of_det_ne_zero 0 0 0).2.2.2.1 1
          (by simp; exact Nat.one_le_two_pow)
        simpa using this
      · simp [w, aeval_rename, Function.comp_def]
    exact (h_loc_22492 (integral_valuation_finiteness_holds.reconstruction_field X) mul_vec_eq_zero_of_det_ne_zero (Option (Fin (d + 2)))).1 w _ hw hquot
  have h2g : g ≤ G^[2] g := hG.le_iterate_of_growth 2 g
  have hn2 : X.n ≤ G^[2] g := by omega
  have nor_101 : 4 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_majorant g)
  have hn3 : X.n + 4 ≤ G^[3] g := hG.lev_100 hn2 nor_101
  have h_le_7365 : eventually_eq_of_equal_invariants ≤ G^[4] g := hj0 ▸ hG.mat_101 (hG.up h2g (by norm_num)) hn3
  have h_loc_9908 : m0 ≤ G^[5] g := by
    have : eventually_eq_of_equal_invariants + (X.n + 4) ≤ G^[5] g := hG.lev_100 h_le_7365 (hG.up hn3 (by norm_num))
    rw [hm0]; omega
  have h_le_409 : t ≤ G^[6] g := ht ▸ hG.apply_le_iterate_succ h_loc_9908
  have h_le_908 : G t ≤ G^[7] g := hG.apply_le_iterate_succ h_le_409
  have hle_109 : P ≤ G^[8] g := hP ▸ hG.mat_101 (hG.up (h_loc_18819.trans h_le_409) (by norm_num)) h_le_908
  have h_le_1215 : 2 ≤ G^[8] g := le_trans (by norm_num) (hG.up (hG.thousand_le_majorant g) (by norm_num))
  have polynomial_continuity_10 : L ≤ G^[9] g := by
    have : P + 2 ≤ G^[9] g := hG.lev_100 hle_109 h_le_1215
    omega
  have h_loc_2198 : s2 ≤ G^[12] g := by
    have hlo_156 := hG.lev_100 polynomial_continuity_10 (hG.up h_loc_9908 (by norm_num))
    have h_loc_5274 := hG.lev_100 hlo_156 (hG.up (show eventually_eq_of_equal_invariants + 1 ≤ G^[10] g by
      have : eventually_eq_of_equal_invariants + 2 ≤ G^[10] g :=
        hG.lev_100 (hG.up h_le_7365 (show 4 ≤ 9 by norm_num)) (hG.up h_le_1215 (by norm_num))
      omega)
      (by norm_num))
    have h12 := hG.lev_100 h_loc_5274 (hG.up h_le_409 (by norm_num))
    rw [det_eq_weight_two_minor]; exact h12
  have h_le_4633 : mul_vec_eq_zero_of_det_ne_zero ≤ G^[14] g := by
    have h13 := hG.apply_le_iterate_succ h_loc_2198
    have hlo_156 := hG.mat_101 (hG.up h_le_1215 (by norm_num)) polynomial_continuity_10
    have := hG.lev_100 h13 (hG.up hlo_156 (by norm_num))
    rw [h_le_7763]; exact this
  have h_le_5676 : G mul_vec_eq_zero_of_det_ne_zero ≤ G' g := hGG'.le (hG.apply_le_iterate_succ h_le_4633) (by norm_num)
  have h_le_2117 : m0 * L + eventually_eq_of_equal_invariants * L ≤ G' g := by
    have h1 := hG.mat_101 (hG.up h_loc_9908 (by norm_num)) polynomial_continuity_10
    have h2 := hG.mat_101 (hG.up h_le_7365 (by norm_num)) polynomial_continuity_10
    exact hGG'.le (hG.lev_100 h1 h2) (by norm_num)
  refine ⟨m0 * L, eventually_eq_of_equal_invariants * L, map_polynomial_family_comp ^ L * aeval X.y Δ, Nat.mul_pos (by omega) (by omega), h_le_2117, ?_,
    mul_ne_zero (pow_ne_zero _ h_ne_zero_1275) h_ne_zero_1261, integral_valuation_finiteness_holds.alg_111 h_le_5676 hsize, hres⟩
  apply le_of_eq
  rw [hm0, hj0]; ring

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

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

namespace polynomial_valuation_restriction_1

def reconstruction_field {n : ℕ} (X : Mie_100 n) : FinitelyIndexedField where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (bombieri_lang_height_conjecture_holds_1 _ Unit g g' H H).1 h hb, he⟩

theorem invariant_siegel_family_mono_2 {n r : ℕ} (X : Mie_100 n) {e : Fin r → X.K} {s s' : ℕ} (h : s ≤ s') (he : X.Inv_100 s e) :
    X.Inv_100 s' e :=
  ⟨he.1.trans h, fun i => alg_111 h (he.2 i)⟩

theorem system_condition_mono {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K} {s s' : ℕ} (h : s ≤ s')
    (hs : polynomial_direction_condition_1 s τ) : polynomial_direction_condition_1 s' τ := by
  obtain ⟨hi, hn, r, hr, w, hw, hg⟩ := hs
  exact ⟨hi, hn.trans h, r, hr.trans h, w, fun l => alg_111 h (hw l), hg⟩

theorem polynomial_size_bounds_mono_2 {n : ℕ} (P : LieWordEvaluationData n) {s s' : ℕ} (h : s ≤ s') (hP : P.Pol_100 s) : P.Pol_100 s' := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨system_condition_mono h h1, invariant_siegel_family_mono_2 _ h h2, h3.trans h, fun C hC => ?_⟩
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := h4 C hC
  exact ⟨system_condition_mono h c1, invariant_siegel_family_mono_2 _ h c2, alg_111 h curve_point_vanishing_of_fiber_hypotheses⟩

theorem derivation_aeval_eq_sum {n : ℕ} {X Y : Mie_100 n} (ι : X.K →+* Y.K) (hι : ι ∘ X.τ = Y.τ)
    (H : MvPolynomial (Fin n) ℤ) : ι (aeval X.τ H) = aeval Y.τ H := by
  rw [← hι]
  induction H using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, hp, Function.comp_apply]

theorem rational_eval_of_projective_valuation {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval τ H ≠ 0 := by
  intro h0
  have hm : MvPolynomial.map (algebraMap ℤ ℚ) H ≠ 0 := by
    intro h
    apply hH
    have hinj : Function.Injective (MvPolynomial.map (σ := Fin n) (algebraMap ℤ ℚ)) :=
      MvPolynomial.map_injective _ (RingHom.injective_int _)
    exact hinj (by rw [h, map_zero])
  apply hm
  apply hτ
  rw [map_zero, MvPolynomial.aeval_map_algebraMap]
  exact h0

theorem derivation_place_condition_span {n N : ℕ} (X : Mie_100 n) (O : ValuationSubring X.K)
    (hO : ∀ q : ℚ, (q : X.K) ∈ O) (k : ℕ) (z : Fin N → X.K) (hz : ∀ j, X.derivation_place_condition O k (z j)) :
    ∀ x ∈ Submodule.span ℚ (Set.range z), X.derivation_place_condition O k x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact hz j
  | zero =>
    intro B _ _
    simp
  | add x y _ _ hx hy =>
    intro B hB hl
    exact (Valuation.map_add _ _ _).trans (max_le (hx B hB hl) (hy B hB hl))
  | smul q x _ hx =>
    intro B hB hl
    rw [Rat.smul_def, map_mul]
    have hq : O.valuation (q : X.K) ≤ 1 := (O.valuation_le_one_iff _).mpr (hO q)
    calc O.valuation (q : X.K) * O.valuation x ≤ 1 * B ^ k :=
          mul_le_mul' hq (hx B hB hl)
      _ = B ^ k := one_mul _

end polynomial_valuation_restriction_1

theorem polynomial_valuation_restriction_1 : valuation_tower_lifting := by
  intro h_arg_6218 hPow G G' hGG' h_loc_2020 relative_integrality_2 analytic_condition_12 projective_residue_value_3 s n P f hPs hf hme_100
  have hG : Num_100 G := hGG'.1
  obtain ⟨h_mem_1466, h_loc_22492, -⟩ := h_loc_2020
  have hf1 : P.pair_decomposition_compatible_1 1 f := by
    obtain ⟨i, hi⟩ := P.one
    simpa [hi] using hme_100 i
  obtain ⟨N, e, h_monic_44, hlo_136⟩ := analytic_condition_12 s n P hPs
  have h_loc_2246 : f ∈ is_unit_of_specialized_block_matrix e := hlo_136 f hf1
  have hns : n ≤ s := hPs.1.2.1
  have hms : P.m ≤ s := hPs.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = G (G s) := ⟨_, rfl⟩
  have h_le_252 : s ≤ s1 := by
    have := hG.le_iterate_of_growth 2 s
    simpa [hs1] using this
  have h_le_2717 : G s ≤ s1 := by rw [hs1]; exact (hG.weight_lt_of_boundary_bound (G s)).le
  obtain ⟨H, h_ne_zero_173, h_loc_24104, -, hHp⟩ := relative_integrality_2 s1 n (hns.trans h_le_252)
  have h_loc_10327 : ∀ C ∈ P.log, Alg_102 s1 C.Y.τ 1 ∧ ∀ j, Alg_102 s1 C.Y.τ (C.a * C.ι (e j)) := by
    intro C hC
    have ha : Alg_102 s C.Y.τ C.a := (hPs.2.2.2 C hC).2.2
    have is_unit_of_matrix_base_change := ((h_arg_6218 n C.Y).1 P.B C.ι C.map).2.2.1
    have h_loc_7203 : ∀ j, Alg_102 (G s) C.Y.τ (C.ι (e j)) := fun j => (is_unit_of_matrix_base_change (G s) (e j)).mpr (h_monic_44.2 j)
    have ha' : Alg_102 (G s) C.Y.τ C.a := polynomial_valuation_restriction_1.alg_111 (hG.weight_lt_of_boundary_bound s).le ha
    refine ⟨?_, fun j => ?_⟩
    · have := (h_mem_1466 (polynomial_valuation_restriction_1.reconstruction_field C.Y) s C.a C.a ha ha).2.2.2.2.2 1
        (by simpa using Nat.one_le_two_pow)
      have h1 := polynomial_valuation_restriction_1.alg_111 h_le_2717 this
      rw [Int.cast_one] at h1
      exact h1
    · have := (h_mem_1466 (polynomial_valuation_restriction_1.reconstruction_field C.Y) (G s) C.a (C.ι (e j)) ha' (h_loc_7203 j)).2.1
      rw [hs1]
      exact this
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = aeval P.B.τ H := ⟨_, rfl⟩
  have h_ne_zero_829 : Δ ≠ 0 := hΔ ▸ polynomial_valuation_restriction_1.rational_eval_of_projective_valuation P.B.basis.1 h_ne_zero_173
  obtain ⟨L, hL⟩ : ∃ L, L = G s1 + 2 * n * P.m + 1 := ⟨_, rfl⟩
  have h_mem_573 : ∀ b ∈ is_unit_of_specialized_block_matrix e, ∀ C ∈ P.log, ∀ O, rationals_and_tuple_mem_valuation_subring O C.t →
      C.Y.derivation_place_condition O (G s1) (C.ι Δ) ∧ C.Y.derivation_place_condition O (G s1) (C.a * C.ι (Δ * b)) := by
    intro b hb C hC O hO
    have h_loc_1289 : C.ι Δ = aeval C.Y.τ H := hΔ ▸ polynomial_valuation_restriction_1.derivation_aeval_eq_sum C.ι C.map H
    refine ⟨?_, ?_⟩
    · have := hHp C.Y O 1 (h_loc_10327 C hC).1
      simpa [h_loc_1289] using this
    · have hz : ∀ j, C.Y.derivation_place_condition O (G s1) (aeval C.Y.τ H * (C.a * C.ι (e j))) :=
        fun j => hHp C.Y O _ ((h_loc_10327 C hC).2 j)
      have coefficient_linear_map_3 : ∀ x ∈ is_unit_of_specialized_block_matrix e, aeval C.Y.τ H * (C.a * C.ι x) ∈
          Submodule.span ℚ (Set.range fun j => aeval C.Y.τ H * (C.a * C.ι (e j))) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          exact Submodule.subset_span ⟨j, rfl⟩
        | zero => simp
        | add x y _ _ hx hy =>
          rw [map_add, mul_add, mul_add]
          exact add_mem hx hy
        | smul q x _ hx =>
          have : aeval C.Y.τ H * (C.a * C.ι (q • x)) = q • (aeval C.Y.τ H * (C.a * C.ι x)) := by
            rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast]
            ring
          rw [this]
          exact Submodule.smul_mem _ q hx
      have := polynomial_valuation_restriction_1.derivation_place_condition_span C.Y O hO.1 (G s1) _ hz _ (coefficient_linear_map_3 b hb)
      have e2 : C.a * C.ι (Δ * b) = aeval C.Y.τ H * (C.a * C.ι b) := by
        rw [map_mul, h_loc_1289]
        ring
      rw [e2]
      exact this
  obtain ⟨s2, det_eq_weight_two_minor⟩ : ∃ s2, s2 = L + G s := ⟨_, rfl⟩
  obtain ⟨b, h_loc_21399, analytic_polynomial_condition_of_special_linear, h_loc_7402, h_arg_11971⟩ :=
    projective_residue_value_3 s2 n L N P e (polynomial_valuation_restriction_1.polynomial_size_bounds_mono_2 P (by have := (hG.weight_lt_of_boundary_bound s).le; omega) hPs)
      (polynomial_valuation_restriction_1.invariant_siegel_family_mono_2 _ (by omega) h_monic_44) (by omega) f h_loc_2246 hf hme_100
  have hres : P.pair_decomposition_compatible_1 L (b ^ L * Δ) := by
    have := hPow n (G s1) P b Δ (hL ▸ h_arg_11971) (h_mem_573 b h_loc_21399)
    rw [hL]
    exact this
  obtain ⟨mul_vec_eq_zero_of_det_ne_zero, h_le_7763⟩ : ∃ mul_vec_eq_zero_of_det_ne_zero, mul_vec_eq_zero_of_det_ne_zero = G s2 + L + G s1 := ⟨_, rfl⟩
  have hsize : Alg_102 (G mul_vec_eq_zero_of_det_ne_zero) P.B.τ (b ^ L * Δ) := by
    obtain ⟨i0, -⟩ := P.one
    have hy0 : Alg_102 s P.B.τ (P.y i0) := hPs.2.1.2 i0
    have hτ : ∀ l, Alg_102 (G s) P.B.τ (P.B.τ l) :=
      (h_mem_1466 (polynomial_valuation_restriction_1.reconstruction_field P.B) s (P.y i0) (P.y i0) hy0 hy0).2.2.2.2.1
    have h_le_8427 : G s ≤ s2 := by omega
    have h_le_1873 : G s2 ≤ mul_vec_eq_zero_of_det_ne_zero := by omega
    have h_le_6764 : s2 ≤ G s2 := (hG.weight_lt_of_boundary_bound s2).le
    let w : Option (Fin n) → P.B.K := fun o => o.elim b P.B.τ
    have hw : ∀ l, Alg_102 mul_vec_eq_zero_of_det_ne_zero (polynomial_valuation_restriction_1.reconstruction_field P.B).y (w l) := by
      intro l
      cases l with
      | none => exact polynomial_valuation_restriction_1.alg_111 h_le_1873 h_loc_7402
      | some i => exact polynomial_valuation_restriction_1.alg_111 (by omega) (hτ i)
    have hquot : Quo_100 mul_vec_eq_zero_of_det_ne_zero w (b ^ L * Δ) := by
      refine ⟨MvPolynomial.X none ^ L * rename some H, 1, ?_, ?_, by simp, ?_⟩
      · have h_le_3843 := bombieri_lang_height_conjecture_holds_1 (Option (Fin n)) (Fin n) 1 0 (MvPolynomial.X none) 0
        have h1 := h_le_3843.2.2.2.2.2.2.2.1 (h_le_3843.2.2.1 none) L
        have h2 := (bombieri_lang_height_conjecture_holds_1 (Fin n) (Option (Fin n)) (G s1) 0 H 0).2.2.2.2.2.2.2.2.2.1 h_loc_24104 some
        have h3 := (bombieri_lang_height_conjecture_holds_1 (Option (Fin n)) (Fin n) (L * 1) (G s1)
          (MvPolynomial.X none ^ L) (rename some H)).2.2.2.2.2.2.1 h1 h2
        exact (bombieri_lang_height_conjecture_holds_1 (Option (Fin n)) (Fin n) (L * 1 + G s1) mul_vec_eq_zero_of_det_ne_zero _ 0).1 (by omega) h3
      · have := (bombieri_lang_height_conjecture_holds_1 (Option (Fin n)) (Fin n) mul_vec_eq_zero_of_det_ne_zero 0 0 0).2.2.2.1 1
          (by simpa using Nat.one_le_two_pow)
        simpa using this
      · simp [w, hΔ, aeval_rename, Function.comp_def]
    exact (h_loc_22492 (polynomial_valuation_restriction_1.reconstruction_field P.B) mul_vec_eq_zero_of_det_ne_zero (Option (Fin n))).1 w _ hw hquot
  have continuous_matrix_eq : G s ≤ G^[1] s := by simp
  have h_ne_zero_630 : s1 ≤ G^[2] s := hs1 ▸ hG.apply_le_iterate_succ continuous_matrix_eq
  have h_le_1724 : G s1 ≤ G^[3] s := hG.apply_le_iterate_succ h_ne_zero_630
  have hn3 : n ≤ G^[3] s := hns.trans (hG.le_iterate_of_growth 3 s)
  have thr_100 : P.m ≤ G^[3] s := hms.trans (hG.le_iterate_of_growth 3 s)
  have h23 : 2 ≤ G^[3] s := le_trans (by norm_num) (hG.up (hG.thousand_le_majorant s) (by norm_num))
  have h4 : 2 * n ≤ G^[4] s := hG.mat_101 h23 hn3
  have h5 : 2 * n * P.m ≤ G^[5] s := hG.mat_101 h4 (hG.up thr_100 (by norm_num))
  have abv_100 : G s1 + 2 * n * P.m ≤ G^[6] s := hG.lev_100 (hG.up h_le_1724 (by norm_num)) h5
  have bounded_field_representation_one : 1 ≤ G^[6] s := le_trans (by norm_num) (hG.up h23 (by norm_num))
  have padic_lie_comparison_2 : L ≤ G^[7] s := hL ▸ hG.lev_100 abv_100 bounded_field_representation_one
  have h_loc_2198 : s2 ≤ G^[8] s := det_eq_weight_two_minor ▸ hG.lev_100 padic_lie_comparison_2 (hG.up continuous_matrix_eq (by norm_num))
  have h_le_286 : G s2 ≤ G^[9] s := hG.apply_le_iterate_succ h_loc_2198
  have hlo_156 : G s2 + L ≤ G^[10] s := hG.lev_100 h_le_286 (hG.up padic_lie_comparison_2 (by norm_num))
  have h_le_4633 : mul_vec_eq_zero_of_det_ne_zero ≤ G^[11] s := h_le_7763 ▸ hG.lev_100 hlo_156 (hG.up h_le_1724 (by norm_num))
  have h_le_5676 : G mul_vec_eq_zero_of_det_ne_zero ≤ G' s := hGG'.le (hG.apply_le_iterate_succ h_le_4633) (by norm_num)
  have h_loc_10339 : L ≤ G' s := hGG'.le padic_lie_comparison_2 (by norm_num)
  exact ⟨L, b ^ L * Δ, by omega, h_loc_10339, mul_ne_zero (pow_ne_zero _ analytic_polynomial_condition_of_special_linear) h_ne_zero_829,
    polynomial_valuation_restriction_1.alg_111 h_le_5676 hsize, hres⟩

end w_arith.PolynomialLinearAlgebra_1.Cone

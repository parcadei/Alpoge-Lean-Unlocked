module
public import P.DifferentialPointConfiguration_M63776
public import P.Jump_M35996
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field MvPolynomial

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, bombieri_lang_height_conjecture_1.effective_form_bound_mono h hb, he⟩

private theorem aeval_eq_eval_option_equiv {γ K : Type} [CommRing K] (c : Option γ → K) (P : MvPolynomial (Option γ) ℤ) :
    aeval c P = ((optionEquivLeft ℤ γ P).map (aeval (c ∘ some)).toRingHom).eval (c none) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem eval_eq_prod_pow_roots_count {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K] (p : Polynomial K) (x : K)
    (S : Finset K) (hS : p.roots.toFinset ⊆ S) :
    p.eval x = p.leadingCoeff * ∏ b ∈ S, (x - b) ^ p.roots.count b := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.prod_multiset_map_count p.roots (fun b => x - b)]
  congr 1
  refine Finset.prod_subset hS fun b _ hb => ?_
  rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hb
  simp [hb]

theorem number_field_abs_estimate_1 : local_absolute_value_condition_3 := by
  intro G G' hL hS hR E _ g γ _ c f hc hf eq_zero_of_rat_mul_integral pairing_sub_left
  classical
  have hG := hL.1
  obtain ⟨h_mem_1466, h_loc_22492, -, -, hQ, -⟩ := hS
  obtain ⟨A, B, hA, hB, h_exists_12, hAB⟩ := hQ E g (Option γ) c f hc pairing_sub_left hf
  set L := gen (c ∘ some)
  let ψ : MvPolynomial γ ℤ →+* L :=
    eval₂Hom (Int.castRingHom L) fun i => ⟨c (some i), IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hψ : ∀ q, algebraMap L E.K (ψ q) = aeval (c ∘ some) q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C n => simp [ψ]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp [ψ]
  have hw : ∀ l, Alg_102 (G g) E.y ((c ∘ some) l) := fun l => alg_111 (hG.weight_lt_of_boundary_bound g).le (hc.2.2 (some l))
  have key : ∀ P : MvPolynomial (Option γ) ℤ, Bounded_1 (G g) P → aeval c P ≠ 0 →
      ∃ p : Polynomial E.K, p.eval (c none) = aeval c P ∧ p ≠ 0 ∧ p.natDegree ≤ G g ∧
        Alg_102 (G (G g)) E.y p.leadingCoeff ∧ p.leadingCoeff ∈ L ∧
        ∀ b ∈ p.roots, Alg_102 (G (G (G g))) E.y b ∧ IsAlgebraic L b := by
    intro P hP hP0
    have hPb := bombieri_lang_height_conjecture_1.height_bound_option_equiv_left_1 hP
    set q := (optionEquivLeft ℤ γ P).map ψ
    have is_unit_of_matrix_base_change : q.map (algebraMap L E.K) = (optionEquivLeft ℤ γ P).map (aeval (c ∘ some)).toRingHom := by
      rw [Polynomial.map_map]
      congr 1
      exact RingHom.ext hψ
    have hcoeff : ∀ k, (q.map (algebraMap L E.K)).coeff k = aeval (c ∘ some) ((optionEquivLeft ℤ γ P).coeff k) := by
      intro k
      rw [is_unit_of_matrix_base_change, Polynomial.coeff_map]
      rfl
    have hsize : ∀ k, Alg_102 (G (G g)) E.y ((q.map (algebraMap L E.K)).coeff k) := by
      intro k
      refine (h_loc_22492 E (G g) γ).1 (c ∘ some) _ hw ⟨_, 1, hPb.2 k, ?_, by simp, by rw [hcoeff]; simp⟩
      simpa using bombieri_lang_height_conjecture_1.bounded_int_const (σ := γ) (g := G g) (m := 1) (by simp [Nat.one_le_two_pow])
    have exi_115 : (q.map (algebraMap L E.K)).eval (c none) = aeval c P := by
      rw [is_unit_of_matrix_base_change, aeval_eq_eval_option_equiv]
    have hp0 : q.map (algebraMap L E.K) ≠ 0 := fun h => hP0 (by rw [← exi_115, h, Polynomial.eval_zero])
    have exists_weighted_homogeneous_monic_relation : (q.map (algebraMap L E.K)).natDegree ≤ G g :=
      (Polynomial.natDegree_map_le).trans (Polynomial.natDegree_map_le.trans hPb.1)
    refine ⟨q.map (algebraMap L E.K), exi_115, hp0, exists_weighted_homogeneous_monic_relation, hsize _, ?_, fun b hb => ⟨?_, ?_⟩⟩
    · rw [Polynomial.leadingCoeff, Polynomial.coeff_map]
      exact (q.coeff _).2
    · have scaled_root_bound := (Polynomial.mem_roots hp0).1 hb
      exact hR E (G (G g)) _ b (hc.1.trans ((hG.weight_lt_of_boundary_bound g).le.trans (hG.weight_lt_of_boundary_bound _).le)) hp0
        (exists_weighted_homogeneous_monic_relation.trans (hG.weight_lt_of_boundary_bound _).le) hsize scaled_root_bound
    · refine ⟨q, fun h => hp0 (by rw [h, Polynomial.map_zero]), ?_⟩
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hp0).1 hb
  have h_ne_zero_421 : aeval c A ≠ 0 := by rw [← hAB]; exact mul_ne_zero h_exists_12 eq_zero_of_rat_mul_integral
  obtain ⟨is_term_of_coordinate_selection, eval_mv_power_series, h_arg_12869, dA, legendre_parameter, h_arg_13347, valuation_algebra_map⟩ := key A hA h_ne_zero_421
  obtain ⟨pB, normalized_residue_map, constant_zero_holds, h_le_1636, h_le_5680, h_arg_12862, degree_weight_3⟩ := key B hB h_exists_12
  set x := c none
  set R := is_term_of_coordinate_selection.roots.toFinset ∪ pB.roots.toFinset
  have eva_108 : ∀ b ∈ R, x - b ≠ 0 := by
    intro b hb h
    rw [sub_eq_zero] at h
    rcases Finset.mem_union.1 hb with hb | hb
    · have scaled_root_bound := (Polynomial.mem_roots h_arg_12869).1 (Multiset.mem_toFinset.1 hb)
      rw [Polynomial.IsRoot.def, ← h, eval_mv_power_series] at scaled_root_bound
      exact h_ne_zero_421 scaled_root_bound
    · have scaled_root_bound := (Polynomial.mem_roots constant_zero_holds).1 (Multiset.mem_toFinset.1 hb)
      rw [Polynomial.IsRoot.def, ← h, normalized_residue_map] at scaled_root_bound
      exact h_exists_12 scaled_root_bound
  have h_loc_18314 : ∀ p : Polynomial E.K, p.natDegree ≤ G g → ∀ b, p.roots.count b ≤ G g := fun p hp b =>
    (Multiset.count_le_card _ _).trans ((Polynomial.card_roots' _).trans hp)
  have hcard : ∀ p : Polynomial E.K, p.natDegree ≤ G g → p.roots.toFinset.card ≤ G g := fun p hp =>
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hp)
  refine ⟨is_term_of_coordinate_selection.leadingCoeff * pB.leadingCoeff⁻¹, R, fun b => (is_term_of_coordinate_selection.roots.count b : ℤ) - pB.roots.count b, ?_,
    ⟨?_, fun b hb => ?_⟩, ?_, ?_, fun b hb => ⟨?_, ?_⟩⟩
  · have hf' : f = aeval c A / aeval c B := eq_div_of_mul_eq h_exists_12 (by rw [mul_comm]; exact hAB)
    rw [hf', ← eval_mv_power_series, ← normalized_residue_map, eval_eq_prod_pow_roots_count is_term_of_coordinate_selection x R Finset.subset_union_left,
      eval_eq_prod_pow_roots_count pB x R Finset.subset_union_right, mul_div_mul_comm, div_eq_mul_inv is_term_of_coordinate_selection.leadingCoeff,
      ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun b hb => ?_
    rw [zpow_sub₀ (eva_108 b hb), zpow_natCast, zpow_natCast]
  · calc R.card ≤ is_term_of_coordinate_selection.roots.toFinset.card + pB.roots.toFinset.card := Finset.card_union_le _ _
      _ ≤ G g + G g := add_le_add (hcard is_term_of_coordinate_selection dA) (hcard pB h_le_1636)
      _ ≤ G' g := hL.le (hG.lev_100 (i := 1) le_rfl le_rfl) (by norm_num)
  · have log_height_le_of_size_bound : Alg_102 (G (G (G g))) E.y b := by
      rcases Finset.mem_union.1 hb with hb | hb
      · exact (valuation_algebra_map b (Multiset.mem_toFinset.1 hb)).1
      · exact (degree_weight_3 b (Multiset.mem_toFinset.1 hb)).1
    exact alg_111 (hL.le (i := 3) le_rfl (by norm_num)) log_height_le_of_size_bound
  · have hinv := (h_mem_1466 E _ _ _ h_le_5680 h_le_5680).2.2.2.1
    have hlead := alg_111 (hG.weight_lt_of_boundary_bound _).le legendre_parameter
    exact alg_111 (hL.le (i := 4) le_rfl (by norm_num)) (h_mem_1466 E _ _ _ hlead hinv).2.1
  · exact isAlgebraic_algebraMap (⟨_, mul_mem h_arg_13347 (inv_mem h_arg_12862)⟩ : L)
  · rcases Finset.mem_union.1 hb with hb | hb
    · exact (valuation_algebra_map b (Multiset.mem_toFinset.1 hb)).2
    · exact (degree_weight_3 b (Multiset.mem_toFinset.1 hb)).2
  · have h1 := h_loc_18314 is_term_of_coordinate_selection dA b
    have h2 := h_loc_18314 pB h_le_1636 b
    have h3 : G g ≤ G' g := hL.le (i := 1) le_rfl (by norm_num)
    simp only
    omega

end w_arith.V.EffectiveHeightBounds.HeightTransfer_1

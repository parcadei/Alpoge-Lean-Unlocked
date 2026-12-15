module
public import P.Positivity_M36938
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.Jump_M35996

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion

open MvPolynomial w_arith.V.EffectiveForm_1 Fintype

private theorem weighted_polynomial_bound_mono_1 {σ : Type} {g g' : ℕ} (h : g ≤ g') {I : Ideal (MvPolynomial σ ℤ)}
    (hI : number_field_absolute_value_condition_33.WeightedPolynomialBound g I) : number_field_absolute_value_condition_33.WeightedPolynomialBound g' I := by
  obtain ⟨f, hf, hlo_136⟩ := hI
  refine ⟨fun j => if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < g
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, (bombieri_lang_height_conjecture_holds_1 σ σ g g' _ 0).1 h (hf _).2⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [Bounded_1]⟩
  · obtain ⟨a, ha⟩ := hlo_136 F hF
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
    have hle : Ideal.span (Set.range f) ≤ Ideal.span (Set.range fun j : Fin g' =>
        if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0) := by
      refine Ideal.span_mono ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨j, j.2.trans_le h⟩, ?_⟩
      simp [j.2]
    refine ⟨a, ?_⟩
    have : Nat.factorial g' ^ a • F = ((q ^ a : ℕ) : MvPolynomial σ ℤ) * (Nat.factorial g ^ a • F) := by
      rw [nsmul_eq_mul, nsmul_eq_mul, hq, mul_pow]
      push_cast
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (hle ha)

public theorem arithmetic_polynomial_condition_21 : positivity_arithmetic_degree_bound := by
  classical
  intro G G' hG g M s T R U hL hT hR hU
  have h := hG.1
  obtain ⟨_, _, _, _, -, hι, -⟩ := hT.sized
  have h_le_37 : card (T.cone.θ ⊕ T.cone.η) + card (Der_100 g M) ≤ s := by
    simpa only [Fintype.card_sum] using hι
  have hΦ : card T.cone.Φ ≤ s := by
    rw [Fintype.card_congr T.frame_equiv]
    have := hT.level
    omega
  have hgs : g ≤ s := by
    have := hT.level
    omega
  have hE : card (rank_condition_space g M) ≤ card (Der_100 g M) := Fintype.card_subtype_le _
  have hk : T.cone.k₁ ≤ s * s + 3 * s + 3 := by
    rw [T.k₁_eq, matrix_size_bound_3]
    have h1 := Nat.div_le_self (g * (g + 1)) 2
    have h2 : g * (g + 1) ≤ s * s + s := by nlinarith
    linarith
  have h1 : s ≤ G^[2] s := h.le_iterate_of_growth 2 s
  have hsG : s ≤ G' s := hG.le h1 (by norm_num)
  have hsq : (s + 3) * (s + 3) ≤ G' s := hG.le (h.mat_101 (h.add_le_iterate_succ_of_le_iterate_2 3 s) (h.add_le_iterate_succ_of_le_iterate_2 3 s)) (by norm_num)
  have hss : s + s * s ≤ G' s := hG.le (h.lev_100 (h.up h1 (by norm_num)) (h.mat_101 h1 h1)) (by norm_num)
  have mono : ∀ {σ : Type} {P : MvPolynomial σ ℤ} {t : ℕ}, t ≤ G' s → Bounded_1 t P → Bounded_1 (G' s) P :=
    fun {σ} {P} {t} ht hP => (bombieri_lang_height_conjecture_holds_1 σ σ t (G' s) P 0).1 ht hP
  refine ⟨?_, ⟨fun f => mono hsG (hT.filtered_piece_le_homogeneous_image.1 f), fun E => mono hsG (hT.filtered_piece_le_homogeneous_image.2.1 _), fun a e e' c => ?_,
    fun α => mono hsG (hU α).1⟩, ?_, fun y => ?_⟩
  · show card (T.cone.θ ⊕ T.cone.η) + card T.cone.Φ + card (rank_condition_space g M) + g + T.cone.k₁ ≤ G' s
    nlinarith
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hA, -⟩ :=
      bombieri_lang_height_conjecture_holds_1 (Option (Der_100 g M)) (T.cone.θ ⊕ T.cone.η) s s (R (T.index_equiv_3 a) e e' (T.index_equiv_3 c)) 0
    obtain ⟨-, -, hX, -⟩ := bombieri_lang_height_conjecture_holds_1 (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) 1 s 0 0
    refine mono hss (hA ((hR (T.index_equiv_3 a) e e').1 (T.index_equiv_3 c)).1 _ fun o => ?_)
    cases o with
    | none => exact hT.filtered_piece_le_homogeneous_image.2.2.2
    | some b => exact (bombieri_lang_height_conjecture_holds_1 (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) 1 s (X (Sum.inl (T.index_equiv_3.symm b))) 0).1 (by have := hL.1; omega) (hX _)
  · obtain ⟨f, hf, h_exists_135, -⟩ := hT.exists_curve_derivation_bound
    exact weighted_polynomial_bound_mono_1 hsG ⟨f, fun j => ⟨(hf j).1, (hf j).2.1⟩, h_exists_135⟩
  · obtain ⟨f, hf, -, hint, -⟩ := hT.exists_curve_derivation_bound
    obtain ⟨q, hq, hqb, hmem⟩ := hint y
    refine ⟨q, hq, ⟨hqb.1.trans hsG, fun k => mono hsG (hqb.2 k)⟩, Ideal.span_le.2 ?_ hmem⟩
    rintro _ ⟨j, rfl⟩
    exact (hf j).1

end w_arith.AbelianHeights_1.GradedOperatorExpansion

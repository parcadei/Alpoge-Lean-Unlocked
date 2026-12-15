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

namespace valuation_extension_for_polynomials

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

theorem variable_degree_and_coeff_sum_le {σ : Type} (i : σ) : Bounded_1 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 i

theorem bounded_constant {σ : Type} {g : ℕ} (c : ℤ) (h : c.natAbs ≤ 2 ^ g) :
    Bounded_1 g (MvPolynomial.C c : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 c h

theorem bounded_neg_2 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) : Bounded_1 g (-P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.1 h

theorem bounded_add_succ {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g Q) :
    Bounded_1 (g + 1) (P + Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P Q).2.2.2.2.2.1 hP hQ

theorem matrix_bound_mul_1 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem alg_111 {ι K : Type} [CommRing K] {y : ι → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  unfold Alg_102 Exceptional_1 at *
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

theorem invariant_siegel_family_mono_2 {n r : ℕ} (F : Mie_100 n) {s s' : ℕ} {e : Fin r → F.K} (h : s ≤ s') (he : F.Inv_100 s e) :
    F.Inv_100 s' e := by
  unfold Mie_100.Inv_100 at *
  exact ⟨he.1.trans h, fun i => alg_111 h (he.2 i)⟩

theorem system_condition_mono {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : residue_model_polynomial_vector_condition.polynomial_direction_condition_1 g z) : residue_model_polynomial_vector_condition.polynomial_direction_condition_1 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hg⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => alg_111 h (hw l), hg⟩

theorem arithmetic_chart_size_mono {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : s ≤ s') (hO : ArithmeticChartSizeBound s τ O) : ArithmeticChartSizeBound s' τ O := by
  unfold ArithmeticChartSizeBound at *
  obtain ⟨z, hz, hs, hu⟩ := hO
  exact ⟨z, hz, fun i => alg_111 h (hs i), hu⟩

theorem valuation_subrings_agree_mono {n : ℕ} (F : Mie_100 n) {s s' : ℕ} {b : F.K} {S : Set F.K} (h : s ≤ s')
    (hb : F.valuation_subrings_agree_at s b S) : F.valuation_subrings_agree_at s' b S := by
  unfold Mie_100.valuation_subrings_agree_at at *
  obtain ⟨O, l, hO, hl, hbl, hS⟩ := hb
  exact ⟨O, l, arithmetic_chart_size_mono h hO, alg_111 h hl, hbl, hS⟩

theorem exists_diagonal_derivative_element {n : ℕ} (F : Mie_100 n) (O : ValuationSubring F.K) (i : Fin n) :
    ∃ u d : F.K, O.valuation u = 1 ∧ Alg_102 4 F.τ u ∧ d ≠ 0 ∧
      (∀ a, F.D a u = if a = i then d else 0) ∧
      ∀ B, 1 ≤ B → O.valuation (F.τ i) ≤ B → (O.valuation d)⁻¹ ≤ B ^ 2 := by
  have h_le_4907 : F.τ i ≠ 0 := F.basis.1.ne_zero i
  rcases lt_trichotomy (O.valuation (F.τ i)) 1 with h | h | h
  · refine ⟨1 + F.τ i, 1, Valuation.map_one_add_of_lt _ h, ?_, one_ne_zero, ?_, ?_⟩
    · refine ⟨(MvPolynomial.X none + -MvPolynomial.X (some i)) + MvPolynomial.C (-1), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h0
        simp at this
      · exact effective_form_bound_mono (by norm_num)
          (bounded_add_succ (bounded_add_succ (variable_degree_and_coeff_sum_le _) (bounded_neg_2 (variable_degree_and_coeff_sum_le _))) (bounded_constant (-1) (by norm_num)))
      · simp
    · intro a
      rw [map_add, Derivation.map_one_eq_zero, F.dual a i, zero_add]
    · intro B hB _
      rw [map_one, inv_one]
      exact one_le_pow_of_one_le' hB 2
  · refine ⟨F.τ i, 1, h, ?_, one_ne_zero, fun a => F.dual a i, ?_⟩
    · refine ⟨MvPolynomial.X none + -MvPolynomial.X (some i), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun o : Option (Fin n) => o.elim (1 : ℤ) 0)) h0
        simp at this
      · exact effective_form_bound_mono (by norm_num) (bounded_add_succ (variable_degree_and_coeff_sum_le _) (bounded_neg_2 (variable_degree_and_coeff_sum_le _)))
      · simp
    · intro B hB _
      rw [map_one, inv_one]
      exact one_le_pow_of_one_le' hB 2
  · have wed_100 : O.valuation (F.τ i)⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
    refine ⟨1 + (F.τ i)⁻¹, -((F.τ i)⁻¹ ^ 2), Valuation.map_one_add_of_lt _ wed_100, ?_,
      neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero h_le_4907)), ?_, ?_⟩
    · refine ⟨(MvPolynomial.X none * MvPolynomial.X (some i) + -MvPolynomial.X (some i)) +
        MvPolynomial.C (-1), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h0
        simp at this
      · exact effective_form_bound_mono (by norm_num)
          (bounded_add_succ (bounded_add_succ (matrix_bound_mul_1 (variable_degree_and_coeff_sum_le _) (variable_degree_and_coeff_sum_le _)) (effective_form_bound_mono (by norm_num) (bounded_neg_2 (variable_degree_and_coeff_sum_le _))))
            (bounded_constant (-1) (by norm_num)))
      · simp
        field_simp
        ring
    · intro a
      rw [map_add, Derivation.map_one_eq_zero, Derivation.leibniz_inv, F.dual a i, zero_add]
      split_ifs <;> simp
    · intro B _ hB
      rw [Valuation.map_neg, map_pow, map_inv₀, inv_pow, inv_inv]
      exact pow_le_pow_left' hB 2

theorem derivation_height_of_diagonal {n : ℕ} (F : Mie_100 n) (u d : Fin n → F.K)
    (hD : ∀ i a, F.D a (u i) = if a = i then d i else 0) :
    derivation_height F.D u = ∏ i, d i / u i := by
  unfold derivation_height
  have : (Matrix.of fun a i => F.D a (u i) / u i) = Matrix.diagonal fun i => d i / u i := by
    ext a i
    rw [Matrix.of_apply, hD i a, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; rfl
    · simp
  rw [this, Matrix.det_diagonal]

theorem exists_nonzero_generators_with_one {n : ℕ} (F : Mie_100 n) (O : ValuationSubring F.K) {s : ℕ} (hn : n ≤ s) (h4 : 4 ≤ s) :
    ∃ u : Fin n → F.K, F.Inv_100 s u ∧ (∀ i, O.valuation (u i) = 1) ∧ derivation_height F.D u ≠ 0 ∧
      F.derivation_place_condition O (2 * n) (derivation_height F.D u)⁻¹ := by
  choose u d hu hs hd hD hB using exists_diagonal_derivative_element F O
  have hlv := derivation_height_of_diagonal F u d hD
  have hu0 : ∀ i, u i ≠ 0 := fun i h0 => by
    have := hu i
    rw [h0, map_zero] at this
    exact zero_ne_one this
  refine ⟨u, ⟨by simpa using hn, fun i => alg_111 h4 (hs i)⟩, hu, ?_, ?_⟩
  · rw [hlv]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (hd i) (hu0 i)
  · intro B hB1 hτ
    rw [hlv, map_inv₀, map_prod]
    simp only [map_div₀, hu, div_one]
    rw [← Finset.prod_inv_distrib]
    calc ∏ i, (O.valuation (d i))⁻¹ ≤ ∏ _i : Fin n, B ^ 2 :=
          Finset.prod_le_prod fun i _ => hB i B hB1 (hτ i)
      _ = B ^ (2 * n) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

theorem uniformizer_power_comparison {K : Type} [Field K] {O : ValuationSubring K} {k : ℕ} {π a a' : K}
    (h_loc_6046 : O.valuation π < 1) (hk : π ^ k * a ≠ 0) (ha' : a' ≠ 0)
    (hlt : O.valuation a < O.valuation a') :
    ∃ π' : K, O.valuation π' < 1 ∧ π' ^ (k + 1) * a' ≠ 0 ∧
      O.valuation (π ^ k * a) ≤ O.valuation (π' ^ (k + 1) * a') := by
  have ha : a ≠ 0 := right_ne_zero_of_mul hk
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = a / a' := ⟨_, rfl⟩
  have h_loc_21011 : a = ρ * a' := by rw [hρ, div_mul_cancel₀ _ ha']
  have h_lt_505 : ρ ≠ 0 := by rw [hρ]; exact div_ne_zero ha ha'
  have h_le_5827 : O.valuation ρ < 1 := by
    by_contra hc
    rw [not_lt] at hc
    apply (not_le.mpr hlt)
    rw [h_loc_21011, map_mul]
    calc O.valuation a' = 1 * O.valuation a' := (one_mul _).symm
      _ ≤ O.valuation ρ * O.valuation a' := mul_le_mul_left hc _
  rw [h_loc_21011]
  rcases lt_or_ge (O.valuation ρ) (O.valuation π) with h | h
  · have hπ : π ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact not_lt_zero h
    refine ⟨π, h_loc_6046, mul_ne_zero (pow_ne_zero _ hπ) ha', ?_⟩
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, pow_succ, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_left h.le _) _
  · refine ⟨ρ, h_le_5827, mul_ne_zero (pow_ne_zero _ h_lt_505) ha', ?_⟩
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, pow_succ, mul_assoc]
    exact mul_le_mul_left (pow_le_pow_left' h k) _

theorem derivation_place_condition_inv_transfer {n : ℕ} (F : Mie_100 n) {O : ValuationSubring F.K} {e : ℕ} {x x' : F.K}
    (hx : x ≠ 0) (hle : O.valuation x ≤ O.valuation x') (hP : F.derivation_place_condition O e x⁻¹) :
    F.derivation_place_condition O e x'⁻¹ := by
  intro B hB hτ
  refine le_trans ?_ (hP B hB hτ)
  rw [map_inv₀, map_inv₀]
  exact inv_anti₀ ((Valuation.pos_iff _).mpr hx) hle

end valuation_extension_for_polynomials

open valuation_extension_for_polynomials in
theorem valuation_extension_for_polynomials : intermediate_valuation_compatibility_3 := by
  intro G G' blo_104 hR s n L m r X t b O commuting_matrix_polynomial_relation ht h_le_610 hms hb hO
  have hG := blo_104.1
  have hsG : ∀ k ≤ L + 1, G^[k + 1] s ≤ G' s := fun k hk =>
    (hG.iterate_le_jump_2 (by have := hG.add_le_iterate_succ_of_le_iterate_2 99 s; omega)).trans (by simpa using blo_104.2 s)
  have h4 : 4 ≤ G s := by
    refine le_trans ?_ (hG.2 s)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hn : n ≤ G s := commuting_matrix_polynomial_relation.2.1.trans (hG.le_iterate_of_growth 1 s)
  have key : ∀ k ≤ L, X.local_function_bound_2 O L m b ∨ X.valuation_subrings_agree_at (G' s) b {f | X.bounded_frame_representation t m f} ∨
      ∃ u : Fin n → X.K, X.Inv_100 (G^[k + 1] s) u ∧ (∀ i, O.valuation (u i) = 1) ∧
        ∃ π : X.K, O.valuation π < 1 ∧ π ^ k * derivation_height X.D u ≠ 0 ∧
          X.derivation_place_condition O (2 * n) (π ^ k * derivation_height X.D u)⁻¹ := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨u, hu, hu1, hu0, hP⟩ := exists_nonzero_generators_with_one X O hn h4
      refine Or.inr (Or.inr ⟨u, by simpa using hu, hu1, 0, by rw [map_zero]; exact zero_lt_one,
        by simpa using hu0, by simpa using hP⟩)
    | succ k ih =>
      rcases ih (by omega) with h | h | ⟨u, hu, hu1, π, h_loc_6046, uniformizer_ne_zero_1, hP⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      have hsk : s ≤ G^[k + 1] s := hG.le_iterate_of_growth (k + 1) s
      have hu0 : derivation_height X.D u ≠ 0 := right_ne_zero_of_mul uniformizer_ne_zero_1
      rcases hR (G^[k + 1] s) n m r X t b O u (system_condition_mono hsk commuting_matrix_polynomial_relation) (invariant_siegel_family_mono_2 X hsk ht)
          (hms.trans hsk) (alg_111 hsk hb) hO hu hu1 hu0 with
        hle | ⟨u', hu', h_loc_6528, hlt⟩ | hsep
      · exact Or.inl ⟨u, hu1, Or.inl hle⟩
      · have h_ne_zero_415 : derivation_height X.D u' ≠ 0 := by
          intro h
          rw [h, map_zero] at hlt
          exact not_lt_zero hlt
        obtain ⟨π', h1, h2, h3⟩ := uniformizer_power_comparison h_loc_6046 uniformizer_ne_zero_1 h_ne_zero_415 hlt
        refine Or.inr (Or.inr ⟨u', ?_, h_loc_6528, π', h1, h2, derivation_place_condition_inv_transfer X uniformizer_ne_zero_1 h3 hP⟩)
        rw [Function.iterate_succ_apply']
        exact hu'
      · refine Or.inr (Or.inl (valuation_subrings_agree_mono X ?_ hsep))
        rw [← Function.iterate_succ_apply' G (k + 1) s]
        exact hsG (k + 1) (by omega)
  rcases key L le_rfl with h | h | ⟨u, -, hu1, π, h_loc_6046, uniformizer_ne_zero_1, hP⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl ⟨u, hu1, Or.inr ⟨π, h_loc_6046, uniformizer_ne_zero_1, hP⟩⟩

end w_arith.PolynomialLinearAlgebra_1.Cone

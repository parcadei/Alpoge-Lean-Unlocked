import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace measure_integral_identity

open w_arith.V.SchemeSetting_1

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem exists_countable_compatible_extension {n k : ℕ} (hn : HasTrdeg_1 L K n) (s : Fin k → K) (hs : AlgebraicIndependent L s) :
    ∃ (z : Fin n → K) (f : Fin k → Fin n), IsTranscendenceBasis L z ∧ Function.Injective f ∧
      ∀ i, z (f i) = s i := by
  obtain ⟨b, hb⟩ := hn
  obtain ⟨T, h_loc_23778, hT⟩ := exists_isTranscendenceBasis_superset (R := L) (A := K)
    (s := Set.range s) hs.to_subtype_range
  obtain ⟨e⟩ := Cardinal.eq.1 (hb.cardinalMk_eq hT)
  refine ⟨fun i => (e i : K), fun i => e.symm ⟨s i, h_loc_23778 ⟨i, rfl⟩⟩, ?_, ?_, ?_⟩
  · exact (isTranscendenceBasis_equiv e).2 hT
  · intro i j h
    have h' := congrArg (fun w => ((e w : T) : K)) h
    simp only [Equiv.apply_symm_apply] at h'
    exact hs.injective h'
  · intro i
    simp

theorem derivation_det_cons {n p : ℕ} (D : Fin n → Derivation L K K) (z : Fin n → K)
    (hD : ∀ a i, D a (z i) = if a = i then 1 else 0) (i : Fin n) (J : Fin p → Fin n)
    (blo_104 : ∀ k, J k ≠ i) (y : Fin p → K) :
    row_100 (D ∘ Fin.cons i J) (Fin.cons (z i) y : Fin (p + 1) → K) = row_100 (D ∘ J) y := by
  unfold row_100
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, Function.comp_apply, Fin.cons_zero, Fin.cons_succ, hD, blo_104,
    ite_true, ite_false, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
    pow_zero, one_mul, Fin.succAbove_zero]
  congr 1

variable [CharZero L]

theorem sum_derivation_det_eq_zero (matrix_submodule_structure : explicit_finite_place_condition) {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K)
    (h : gram_form_eq_quadratic_of_sum L c y = 0) (D : Fin p → Derivation L K K) : ∑ a, c a * row_100 D (y a) = 0 := by
  have h' := ((matrix_submodule_structure L K p).2 t 0 c y Fin.elim0 (fun a => Fin.elim0 a)).1
    (by rw [h]; simp [gram_form_eq_quadratic_of_sum]) D
  simpa using h'

end measure_integral_identity

theorem measure_integral_identity : valuation_comparison_of_weighted_integral := by
  intro trdeg matrix_submodule_structure dual L K _ _ _ _ p t c y hX
  obtain ⟨n, hn⟩ := trdeg L K hX
  have key : ∀ {k : ℕ} (s : Fin k → K) (z : Fin n → K) (f : Fin k → Fin n)
      (D : Fin n → Derivation L K K), derivation_coordinate_condition D z → (∀ i, z (f i) = s i) →
      (∀ i, gram_form_eq_quadratic_of_sum L c (fun a => (Fin.cons (s i) (y a) : Fin (p + 1) → K)) = 0) →
      ∀ (J : Fin p → Fin n) i, (∀ k, J k ≠ f i) → ∑ a, c a * row_100 (D ∘ J) (y a) = 0 := by
    intro k s z f D hD hzs hs J i blo_104
    have h := measure_integral_identity.sum_derivation_det_eq_zero matrix_submodule_structure _ _ (hs i) (D ∘ Fin.cons (f i) J)
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hzs i, measure_integral_identity.derivation_det_cons D z hD.1 (f i) J blo_104]
  refine ⟨fun s hs hω => ?_, fun s hs hω => ?_⟩
  · obtain ⟨z, f, hz, hf, hzs⟩ := measure_integral_identity.exists_countable_compatible_extension hn s hs
    obtain ⟨D, hD⟩ := (dual L K n z).1 hz
    refine ⟨∑ a, c a * row_100 (D ∘ f) (y a), ?_⟩
    have hr : (∑ a, c a * row_100 (D ∘ f) (y a)) • w_arith.V.SchemeSetting_1.wedgeD_1 L p s =
        gram_form_eq_quadratic_of_sum L (fun _ : Fin 1 => ∑ a, c a * row_100 (D ∘ f) (y a)) (fun _ => s) := by
      simp [gram_form_eq_quadratic_of_sum]
    rw [hr]
    refine ((matrix_submodule_structure L K p).2 t 1 c y _ _).2 n D z hD fun J blo_104 => ?_
    simp only [Finset.univ_unique, Finset.sum_singleton]
    by_cases hc : ∃ i, ∀ k, J k ≠ f i
    · obtain ⟨i, hi⟩ := hc
      have hm : row_100 (D ∘ J) s = 0 := Matrix.det_eq_zero_of_column_eq_zero i fun k => by
        simp [← hzs i, hD.1, hi k]
      rw [key s z f D hD hzs hω J i hi, hm, mul_zero]
    · push Not at hc
      choose σ hσ using hc
      have hσi : Function.Injective σ := fun i j h => hf (by rw [← hσ i, ← hσ j, h])
      let e : Equiv.Perm (Fin p) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi)
      have h_le_562 : ∀ w : Fin p → K,
          row_100 (D ∘ f) w = ((Equiv.Perm.sign e : ℤ) : K) * row_100 (D ∘ J) w := by
        intro w
        unfold row_100
        rw [← Matrix.det_permute]
        congr 1
        ext k l
        simp [e, hσ]
      have hsq : ((Equiv.Perm.sign e : ℤ) : K) * ((Equiv.Perm.sign e : ℤ) : K) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
        simp
      have h_ne_zero_1153 : ∀ w : Fin p → K,
          row_100 (D ∘ J) w = ((Equiv.Perm.sign e : ℤ) : K) * row_100 (D ∘ f) w := by
        intro w
        rw [h_le_562, ← mul_assoc, hsq, one_mul]
      have bounded_field_representation_one : row_100 (D ∘ f) s = 1 := by
        have : (Matrix.of fun k l => (D ∘ f) k (s l)) = 1 := by
          ext k l
          simp [Matrix.one_apply, ← hzs, hD.1, hf.eq_iff]
        unfold row_100
        rw [this, Matrix.det_one]
      simp only [h_ne_zero_1153, bounded_field_representation_one]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
  · obtain ⟨z, f, hz, hf, hzs⟩ := measure_integral_identity.exists_countable_compatible_extension hn s hs
    obtain ⟨D, hD⟩ := (dual L K n z).1 hz
    have h0 : (0 : ⋀[K]^p Ω[K⁄L]) = gram_form_eq_quadratic_of_sum L (Fin.elim0 : Fin 0 → K) (fun a => Fin.elim0 a) := by
      simp [gram_form_eq_quadratic_of_sum]
    rw [h0]
    refine ((matrix_submodule_structure L K p).2 t 0 c y _ _).2 n D z hD fun J blo_104 => ?_
    obtain ⟨i, hi⟩ : ∃ i, ∀ k, J k ≠ f i := by
      by_contra h
      push Not at h
      choose g hg using h
      have hg' : Function.Injective g := fun i j e => hf (by rw [← hg i, ← hg j, e])
      simpa using Fintype.card_le_of_injective g hg'
    rw [key s z f D hD hzs hω J i hi]
    simp

end w_arith.uniform_bombieri_lang

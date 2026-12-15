module
public import P.GradedCoefficientSystem_M36717

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.power_nonresonance
open Module
open scoped NNReal

variable {F : Type} [Field F]

theorem prime_local_projector_eq_zero_iff (v : Valuation F ℝ≥0) (x : F) (hx : v x ≤ 1) :
    prime_local_projector v x hx = 0 ↔ v x < 1 := by
  rw [prime_local_projector, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one]

variable [Algebra base_field F] {g : ℕ}

theorem valuation_bound_of_differential_expansion (h_le_6850 : intermediate_valuation_restriction) {v : Valuation F ℝ≥0} {T : Fin g → F} {u : F}
    (hT : IntegralDifferentialBasis v T) (hu : v u ≤ 1) {a : Fin g → F} (ha : ∀ j, v (a j) ≤ 1)
    (hdu : KaehlerDifferential.D base_field F u = ∑ j, a j • KaehlerDifferential.D base_field F (T j)) {i : Fin g}
    (hi : v (a i) = 1) : IntegralDifferentialBasis v (Function.update T i u) := by
  classical
  have h_ne_zero_1055 : a i ≠ 0 := by
    intro h
    rw [h, map_zero] at hi
    exact zero_ne_one hi
  have h_loc_22305 := h_le_6850 base_field F g
  refine ⟨?_, fun j => ?_, fun f hf => ?_⟩
  · have hind : AlgebraicIndependent base_field (Function.update T i u) := by
      rw [(h_loc_22305 (Function.update T i u)).2.1]
      have height_bihomogeneous_le : ∀ j, KaehlerDifferential.D base_field F (Function.update T i u j) =
          ∑ k, ((1 : Matrix (Fin g) (Fin g) F).updateRow i a) j k • KaehlerDifferential.D base_field F (T k) := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp [hdu, Matrix.updateRow_self]
        · simp [Function.update_of_ne hj, Matrix.updateRow_ne hj, Matrix.one_apply]
      rw [(h_loc_22305 T).1 1 _ _ height_bihomogeneous_le, one_mul]
      have dif_105 : ((1 : Matrix (Fin g) (Fin g) F).updateRow i a).det = a i := by
        have h := Matrix.det_updateRow_sum (1 : Matrix (Fin g) (Fin g) F) i a
        rw [Matrix.det_one, smul_eq_mul, mul_one] at h
        rw [← h]
        congr 2
        ext k
        simp [Matrix.one_apply]
      rw [dif_105]
      have h1 : gram_form_eq_quadratic_of_sum base_field (1 : F) T ≠ 0 := (h_loc_22305 T).2.1.1 hT.basis.1
      have e : gram_form_eq_quadratic_of_sum base_field (a i) T = a i • gram_form_eq_quadratic_of_sum base_field 1 T := by simp [gram_form_eq_quadratic_of_sum, smul_smul]
      rw [e]
      exact smul_ne_zero h_ne_zero_1055 h1
    exact ((h_loc_22305 T).2.2 hT.basis).2.1 _ hind
  · by_cases hj : j = i
    · subst hj
      simpa using hu
    · simpa [Function.update_of_ne hj] using hT.mem j
  · obtain ⟨b, hb, transformed_vector_eigenvalue⟩ := hT.span f hf
    refine ⟨fun j => if j = i then b i / a i else b j - b i / a i * a j, fun j => ?_, ?_⟩
    · have pri_105 : v (b i / a i) ≤ 1 := by rw [map_div₀, hi, div_one]; exact hb i
      by_cases hj : j = i
      · simpa [hj] using pri_105
      · simp only [hj, if_false]
        refine (Valuation.map_sub v _ _).trans (max_le (hb j) ?_)
        rw [map_mul]
        exact mul_le_one' pri_105 (ha j)
    · have h_loc_12675 : ∀ j, (if j = i then b i / a i else b j - b i / a i * a j) •
          KaehlerDifferential.D base_field F (Function.update T i u j) =
          Function.update (fun j => (b j - b i / a i * a j) • KaehlerDifferential.D base_field F (T j)) i
            ((b i / a i) • KaehlerDifferential.D base_field F u) j := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hj]
      rw [Finset.sum_congr rfl fun j _ => h_loc_12675 j, Finset.sum_update_of_mem (Finset.mem_univ i), transformed_vector_eigenvalue, hdu,
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) (fun j => b j • _),
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) (fun j => a j • _)]
      simp only [smul_add, Finset.smul_sum, smul_smul, div_mul_cancel₀ _ h_ne_zero_1055, sub_smul,
        Finset.sum_sub_distrib]
      abel

theorem logarithmic_scale_bounds_1 (hA : valuation_invariance_2) (hB : closure_powers_and_projectors_eq_top) (hC : graded_coefficient_valued_extension_condition) : extension_compatibility_condition_2 := by
  intro h_le_6850 h_le_822 F _ _ s v g T u hT hu ten_101
  classical
  obtain ⟨a, ha, hdu⟩ := hT.frame.span u hu
  suffices h : ∃ i, v (a i) = 1 by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, valuation_bound_of_differential_expansion h_le_6850 hT.frame hu ha hdu hi⟩
  by_contra hno
  push_neg at hno
  have hlt : ∀ j, v (a j) < 1 := fun j => lt_of_le_of_ne (ha j) (hno j)
  obtain ⟨D, h_loc_10976, hDf⟩ := hC h_le_6850 F s v g T hT.frame hT.place
  have h_loc_17970 : v (s.p : F) < 1 := by
    have h := hT.place.const (s.p : base_field)
    rw [map_natCast] at h
    rw [h]
    exact s.lt
  have hp : ((s.p : ℕ) : GradedCoefficientSystem v) = 0 := by
    have e : ((s.p : ℕ) : GradedCoefficientSystem v) = prime_local_projector v (s.p : F) h_loc_17970.le := by
      rw [prime_local_projector, ← map_natCast (IsLocalRing.residue v.valuationSubring)]
      congr 1
    rw [e, prime_local_projector_eq_zero_iff]
    exact h_loc_17970
  haveI : Fact s.p.Prime := ⟨s.prime⟩
  haveI : CharP (GradedCoefficientSystem v) s.p := (CharP.charP_iff_prime_eq_zero s.prime).2 hp
  obtain ⟨y, hy⟩ := hA (GradedCoefficientSystem v) s.p g (fun i => prime_local_projector v (T i) (hT.frame.mem i)) D h_loc_10976
    (hB h_le_822 F s v g T hT) (prime_local_projector v u hu) fun j =>
      (hDf u hu a ha hdu j).trans ((prime_local_projector_eq_zero_iff v _ _).2 (hlt j))
  obtain ⟨⟨t, ht⟩, rfl⟩ := IsLocalRing.residue_surjective y
  have ht' : v t ≤ 1 := ht
  have h1 : v (u - t ^ s.p) ≤ 1 :=
    (Valuation.map_sub v _ _).trans (max_le hu (by rw [map_pow]; exact pow_le_one' ht' _))
  have e : prime_local_projector v (u - t ^ s.p) h1 = 0 := by
    have hs : (⟨u - t ^ s.p, (v.mem_valuationSubring_iff _).2 h1⟩ : v.valuationSubring) =
        ⟨u, (v.mem_valuationSubring_iff _).2 hu⟩ - ⟨t, ht⟩ ^ s.p := Subtype.ext (by simp)
    rw [prime_local_projector, hs, map_sub, map_pow, hy, prime_local_projector, sub_self]
  exact absurd ((prime_local_projector_eq_zero_iff v _ h1).1 e) (not_lt.2 (ten_101 t))

end w_arith.AbelianHeights_1.Dual.power_nonresonance

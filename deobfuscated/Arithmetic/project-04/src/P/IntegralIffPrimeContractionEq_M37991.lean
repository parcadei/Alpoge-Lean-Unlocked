import P.ModelLiftingPrinciples_M90662

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Curves_1

open NumberField Height Module Polynomial
open DenseRationalPlaceSystem
open w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

namespace dedekind_log_property

open IsDedekindDomain

theorem abs_norm_le_finite_place {K : Type} [Field K] [NumberField K] (w : FinitePlace K) (x : K)
    (h : 1 < w x) : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ w x := by
  rw [← FinitePlace.norm_embedding_eq] at h ⊢
  have hk := Valued.toNormedField.one_lt_norm_iff.1 h
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero _)
    (by aesop)]
  push_cast
  conv_lhs => rw [← zpow_one ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))]
  apply zpow_le_zpow_right₀ (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm _).le)
  simpa [← Int.sub_one_lt_iff, sub_self, ← toAdd_one, Multiplicative.toAdd_lt,
    WithZero.lt_unzero_iff] using hk

theorem finite_place_algebra_map_1 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (w : FinitePlace F) (v : FinitePlace E)
    (h : v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal) (x : F) :
    v (algebraMap F E x) = w x ^ (v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)) := by
  have : v.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := ⟨h.symm⟩
  have := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap w.maximalIdeal v.maximalIdeal x
  simpa [FinitePlace.equivHeightOneSpectrum, FinitePlace.mk_maximalIdeal] using this

def finite_place_above {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (q : w.maximalIdeal.asIdeal.primesOver (𝓞 E)) : FinitePlace E :=
  FinitePlace.mk ⟨q.1, q.2.1, by
    have := q.2.2
    exact Ideal.ne_bot_of_liesOver_of_ne_bot w.maximalIdeal.ne_bot q.1⟩

theorem integral_iff_prime_contraction_eq {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (v : FinitePlace E) :
    v ∈ exists_field_extension_of_integral E {w} ↔ v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal := by
  simp [exists_field_extension_of_integral]

open Classical in
theorem finite_place_weight_estimate {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (t : F) (exc_101 : t ≠ 0) (hlo_166 : w t < 1) (u : FinitePlace E → ℝ)
    (T : Finset (FinitePlace E)) (hT : ∀ v, u v ≠ 0 → v ∈ T)
    (hu : ∀ v ∈ exists_field_extension_of_integral E {w}, -Real.log (v (algebraMap F E t)) ≤ u v) :
    (finrank F E : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      ∑ v ∈ T.filter (· ∈ exists_field_extension_of_integral E {w}), u v := by
  classical
  set p := w.maximalIdeal.asIdeal with hp
  set L := Real.log (Ideal.absNorm p) with hL
  have hN1 : (1 : ℝ) < Ideal.absNorm p := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have h_loc_11313 : 0 < L := Real.log_pos hN1
  have h_le_1465 : 0 < w t := FinitePlace.pos_iff.mpr exc_101
  have hinv : (Ideal.absNorm p : ℝ) ≤ w t⁻¹ :=
    abs_norm_le_finite_place w t⁻¹ (by rw [map_inv₀]; exact one_lt_inv₀ h_le_1465 |>.mpr hlo_166)
  have h_loc_6864 : L ≤ -Real.log (w t) := by
    rw [← Real.log_inv, ← map_inv₀]
    exact Real.log_le_log (by linarith) hinv
  have hbound : ∀ v ∈ exists_field_extension_of_integral E {w}, ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L ≤ u v := by
    intro v wed_100
    refine le_trans ?_ (hu v wed_100)
    rw [finite_place_algebra_map_1 w v ((integral_iff_prime_contraction_eq w v).mp wed_100) t, Real.log_pow]
    have : (0 : ℝ) ≤ ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpos : ∀ v ∈ exists_field_extension_of_integral E {w}, 0 < v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) := by
    intro v wed_100
    have : v.maximalIdeal.asIdeal.LiesOver p := ⟨((integral_iff_prime_contraction_eq w v).mp wed_100).symm⟩
    exact Nat.mul_pos (v.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 F))
      (v.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 F))
  have : Fintype (p.primesOver (𝓞 E)) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 E)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E] at hsum
  have h_mem_2350 : ∀ v ∈ exists_field_extension_of_integral E {w}, v ∈ T := fun v wed_100 ↦ hT v (by
    have h1 := hbound v wed_100
    have h2 : (0 : ℝ) < ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := by exact_mod_cast hpos v wed_100
    have := mul_pos h2 h_loc_11313
    linarith)
  have uniform_intermediate_valuation_condition_1 : ∀ q : p.primesOver (𝓞 E), (finite_place_above w q).maximalIdeal.asIdeal = q.1 := by
    intro q
    simp [finite_place_above, FinitePlace.maximalIdeal_mk]
  have hcast : (finrank F E : ℝ) * L = ∑ q : p.primesOver (𝓞 E),
      ((q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L := by
    rw [← Finset.sum_mul, ← hsum]
    push_cast
    rfl
  rw [hcast]
  calc ∑ q : p.primesOver (𝓞 E), ((q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L
      = ∑ v ∈ T.filter (· ∈ exists_field_extension_of_integral E {w}), ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
          v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L := by
        refine Finset.sum_bij (fun q _ ↦ finite_place_above w q) ?_ ?_ ?_ ?_
        · intro q _
          have wed_100 : finite_place_above w q ∈ exists_field_extension_of_integral E {w} := by
            rw [integral_iff_prime_contraction_eq, uniform_intermediate_valuation_condition_1]
            exact q.2.2.over.symm
          exact Finset.mem_filter.mpr ⟨h_mem_2350 _ wed_100, wed_100⟩
        · intro q₁ _ q₂ _ h
          apply Subtype.ext
          rw [← uniform_intermediate_valuation_condition_1 q₁, ← uniform_intermediate_valuation_condition_1 q₂, h]
        · intro v wed_100
          have hv' := (integral_iff_prime_contraction_eq w v).mp (Finset.mem_filter.mp wed_100).2
          refine ⟨⟨v.maximalIdeal.asIdeal, v.maximalIdeal.isPrime, ⟨hv'.symm⟩⟩,
            Finset.mem_univ _, ?_⟩
          simp only [finite_place_above]
          exact FinitePlace.mk_maximalIdeal v
        · intro q _
          rw [uniform_intermediate_valuation_condition_1]
    _ ≤ ∑ v ∈ T.filter (· ∈ exists_field_extension_of_integral E {w}), u v :=
        Finset.sum_le_sum fun v wed_100 ↦ hbound v (Finset.mem_filter.mp wed_100).2

end dedekind_log_property

theorem dedekind_log_property : number_field_polynomial_degree_condition_2 := by
  intro F E _ _ _ _ _ S u hS hu0 hsupp ht
  classical
  set T := hsupp.toFinset with h_arg_14208
  have hT : ∀ v, u v ≠ 0 → v ∈ T := fun v h ↦ hsupp.mem_toFinset.mpr h
  have hfin : ∑ᶠ v, u v = ∑ v ∈ T, u v :=
    finsum_eq_sum_of_support_subset u (by simp [h_arg_14208])
  rw [hfin, finite_place_set_weight, finsum_mem_eq_finite_toFinset_sum _ hS, Finset.mul_sum]
  calc ∑ w ∈ hS.toFinset, (finrank F E : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
      ≤ ∑ w ∈ hS.toFinset, ∑ v ∈ T.filter (· ∈ exists_field_extension_of_integral E {w}), u v := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        obtain ⟨t, exc_101, hlo_166, htu⟩ := ht w (hS.mem_toFinset.mp hw)
        exact dedekind_log_property.finite_place_weight_estimate w t exc_101 hlo_166 u T hT htu
    _ = ∑ v ∈ hS.toFinset.biUnion (fun w ↦ T.filter (· ∈ exists_field_extension_of_integral E {w})), u v := by
        rw [Finset.sum_biUnion]
        intro w₁ _ w₂ _ eva_108
        simp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro v _ h₁ h₂
        apply eva_108
        rw [dedekind_log_property.integral_iff_prime_contraction_eq] at h₁ h₂
        exact FinitePlace.maximalIdeal_injective
          (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective (h₁.symm.trans h₂))
    _ ≤ ∑ v ∈ T, u v := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ ↦ hu0 v
        intro v wed_100
        obtain ⟨w, -, wed_100⟩ := Finset.mem_biUnion.mp wed_100
        exact (Finset.mem_filter.mp wed_100).1

end w_arith.PolynomialLinearAlgebra_1.Curves_1

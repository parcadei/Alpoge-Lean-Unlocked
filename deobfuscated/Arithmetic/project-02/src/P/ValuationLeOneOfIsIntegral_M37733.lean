import P.EquivariantRadialContraction_M76444

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.RingExpr.NumberFieldAbsoluteValue_5

open Module IntermediateField DynamicalSetting_1

theorem valuation_le_one_of_is_integral {L : Type} [Field L] (v : AbsoluteValue L ℝ) (wed_100 : IsNonarchimedean v)
    {y : L} (hy : IsIntegral ℤ y) : v y ≤ 1 := by
  by_contra! h
  obtain ⟨q, hq, h_loc_14388⟩ := hy
  have hint : ∀ z : ℤ, v (z : L) ≤ 1 := fun z =>
    wed_100.apply_intCast_le_one (by simp) (map_one v) (map_neg_eq_map v)
  have hn : q.natDegree ≠ 0 := by
    intro h0
    rw [hq.natDegree_eq_zero] at h0
    simp [h0] at h_loc_14388
  rw [hq.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at h_loc_14388
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at h_loc_14388
  have key : y ^ q.natDegree = -∑ i ∈ Finset.range q.natDegree, (q.coeff i : L) * y ^ i := by
    rw [eq_neg_iff_add_eq_zero, ← h_loc_14388]
    simp
  obtain ⟨i, hi, hle⟩ := wed_100.finset_image_add_of_nonempty (fun i => (q.coeff i : L) * y ^ i)
    (Finset.nonempty_range_iff.mpr hn)
  have hi' : i ≤ q.natDegree - 1 := by simp at hi; omega
  have h1 : v y ^ q.natDegree ≤ v y ^ (q.natDegree - 1) := by
    rw [← map_pow, key, map_neg_eq_map]
    refine hle.trans ?_
    rw [map_mul, map_pow]
    calc v (q.coeff i : L) * v y ^ i ≤ 1 * v y ^ (q.natDegree - 1) := by
          gcongr
          · exact hint _
          · exact h.le
      _ = v y ^ (q.natDegree - 1) := one_mul _
  have h2 : v y ^ (q.natDegree - 1) < v y ^ q.natDegree := pow_lt_pow_right₀ h (by omega)
  linarith

end w_arith.ValuedFieldExtensions_5.RingExpr.NumberFieldAbsoluteValue_5

namespace w_arith.ValuedFieldExtensions_5.RingExpr

open Module IntermediateField DynamicalSetting_1 w_arith.ValuedFieldExtensions_5.RingExpr.NumberFieldAbsoluteValue_5

theorem valuation_continuity_condition_holds : valuation_continuity_condition_2 := by
  intro hP F _ _ _ c p hp hc
  have hint : IsIntegral F c := (show IsAlgebraic F c from ⟨p, hp, hc⟩).isIntegral
  have : FiniteDimensional F F⟮c⟯ := adjoin.finiteDimensional hint
  have : FiniteDimensional ℚ F⟮c⟯ := Module.Finite.trans F F⟮c⟯
  have : NumberField F⟮c⟯ := {}
  have exists_weighted_homogeneous_monic_relation : finrank F F⟮c⟯ ≤ p.natDegree := by
    rw [adjoin.finrank hint]
    exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F c hp hc)
  have h_loc_3154 : finrank ℚ F⟮c⟯ = finrank ℚ F * finrank F F⟮c⟯ :=
    (Module.finrank_mul_finrank ℚ F F⟮c⟯).symm
  set x : F⟮c⟯ := AdjoinSimple.gen F c with hx
  have height_linear_forms_le : up x = c := AdjoinSimple.algebraMap_gen F c
  obtain ⟨M, first_period_eq, h_le_5587, h_loc_18702⟩ := NumberField.exists_nat_le_mulHeight₁ x
  have h_lt_1269 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero first_period_eq
  have exh_100 : Real.log M ≤ Height.logHeight₁ x := Real.log_le_log h_lt_1269 h_le_5587
  have shear_error_le_max := hP.part.2 F⟮c⟯ (Fin 1) ![x] 0
  have h_loc_24996 : (fun i => up (![x] i)) = ![c] := by
    funext i
    fin_cases i
    simpa using height_linear_forms_le
  rw [h_loc_24996] at shear_error_le_max
  have h0 : 0 ≤ ht ![c] :=
    (hP.part.1 (Fin 1) (Fin 1) ![c] ![c] fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  refine ⟨M, first_period_eq, ?_, ?_⟩
  · have hle : (finrank ℚ F⟮c⟯ : ℝ) ≤ p.natDegree * finrank ℚ F := by
      rw [h_loc_3154, mul_comm]
      exact_mod_cast Nat.mul_le_mul_right _ exists_weighted_homogeneous_monic_relation
    calc Real.log M ≤ Height.logHeight₁ x := exh_100
      _ ≤ finrank ℚ F⟮c⟯ * ht ![c] := by simpa using shear_error_le_max
      _ ≤ p.natDegree * finrank ℚ F * ht ![c] := mul_le_mul_of_nonneg_right hle h0
  · intro v wed_100
    have hI : IsIntegral ℤ (up ((M : F⟮c⟯) * x)) :=
      h_loc_18702.map (algebraMap F⟮c⟯ base_field).toIntAlgHom
    have he : up ((M : F⟮c⟯) * x) = (M : base_field) * c := by
      show algebraMap F⟮c⟯ base_field ((M : F⟮c⟯) * x) = _
      rw [map_mul, map_natCast]
      exact congrArg _ height_linear_forms_le
    rw [he] at hI
    rw [← map_mul]
    exact valuation_le_one_of_is_integral v wed_100 hI

end w_arith.ValuedFieldExtensions_5.RingExpr

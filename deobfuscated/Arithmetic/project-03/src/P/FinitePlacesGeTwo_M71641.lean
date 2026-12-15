import P.SpecializationComparison_M48759

namespace PairedCoreHypotheses.polynomial_elimination_condition_11

open NumberField int_106
variable {K : Equ_100} [NumberField K]

theorem finite_lifts_with_norm_lt_one {c : Alg_100} (hc : IsIntegral ℤ c) (h0 : c ≠ 0) :
    {w : Pad_200 K | ∃ E : TaggedMatrixPreservation w, ‖E.e c‖ < 1}.Finite := by
  obtain ⟨c, rfl⟩ : ∃ x : 𝓞 Alg_100, (x : Alg_100) = c := ⟨⟨c, hc⟩, rfl⟩
  have h1 : c ≠ 0 := fun h => h0 (by rw [h]; rfl)
  obtain ⟨r, hr, d, hd⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) c).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero h1)
  obtain ⟨T, hT, -⟩ := specialization_comparison (K := K) (Int.natAbs_ne_zero.2 hr)
  refine T.finite_toSet.subset fun w ⟨E, hE⟩ => (hT w).2 ?_
  rw [E.sub_is_relative_derivation_iff, Int.dvd_natAbs, ← Padic.norm_intCast_lt_one_iff, ← Int_102.padic_int_norm_lt_one_iff,
    ← map_intCast E.e, ← map_intCast (algebraMap (𝓞 Alg_100) Alg_100), ← eq_intCast (algebraMap ℤ (𝓞 Alg_100)),
    hd, map_mul, map_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hE (Int_102.abs_le_one_of_is_integral E.e d)

theorem finite_lifts_moving_element (z : Alg_100) : {w : Pad_200 K | ∃ g, preserves_valuation_subring w g ∧ g.1 z ≠ z}.Finite := by
  have alg : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Alg_100).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨m, hm, ha⟩ := alg.exists_integral_multiple
  rw [zsmul_eq_mul] at ha
  obtain ⟨P, hP, hPa⟩ := id ha
  have fin : {b : Alg_100 | (IsIntegral ℤ b ∧ b ≠ m * z) ∧ Polynomial.aeval b P = 0}.Finite :=
    (P.rootSet_finite Alg_100).subset fun b hb => (hP.mem_rootSet).2 hb.2
  refine (fin.biUnion fun b hb =>
    finite_lifts_with_norm_lt_one (K := K) (hb.1.1.sub ha) (sub_ne_zero.2 hb.1.2)).subset ?_
  rintro w ⟨g, ⟨E, hg⟩, hz⟩
  refine Set.mem_biUnion (x := g.1 (m * z)) ⟨⟨ha.map (g.1 : Alg_100 →+* Alg_100).toIntAlgHom, ?_⟩, ?_⟩
    ⟨E, by simpa using hg _ (Int_102.norm_le_one_of_integral_3 (ha.map E.e.toIntAlgHom))⟩
  · rw [map_mul, map_intCast]
    exact fun h => hz (mul_left_cancel₀ (Int.cast_ne_zero.2 hm) h)
  · exact (Polynomial.aeval_algHom_apply (g.1 : Alg_100 →+* Alg_100).toIntAlgHom _ P).trans
      ((congrArg _ hPa).trans (map_zero _))

theorem finite_places_ge_two {N : Subgroup (compatible_group_actions K)} (ho : subgroup_action_condition N) :
    {w : Pad_200 K | ∃ g, preserves_valuation_subring w g ∧ g ∉ N}.Finite := by
  obtain ⟨S, hS⟩ := ho
  refine (S.finite_toSet.biUnion fun z _ => finite_lifts_moving_element (K := K) z).subset ?_
  rintro w ⟨g, hg, hN⟩
  by_contra h
  exact hN (hS g fun z hz => by_contra fun e => h (Set.mem_biUnion hz ⟨g, hg, e⟩))

end PairedCoreHypotheses.polynomial_elimination_condition_11

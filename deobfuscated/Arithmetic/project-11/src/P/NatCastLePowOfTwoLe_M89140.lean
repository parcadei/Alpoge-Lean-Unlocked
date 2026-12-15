import P.IsFractionFieldImage_M77875

section

noncomputable section
namespace ExplicitBounds_1.IntegralPolynomialModel
open Polynomial
variable {s : ℕ}

private theorem nat_cast_le_pow_of_two_le_2 {u : ℝ} (hu : 2 ≤ u) (N : ℕ) : (N : ℝ) ≤ u ^ N :=
  calc (N : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ u ^ N := by gcongr

private theorem exists_alg_equiv_of_root {y a : integral_index_type s} (hy : IsIntegral (integral_parameter_space s) y)
    (ha : aeval a (minpoly (integral_parameter_space s) y) = 0) :
    ∃ φ : integral_index_type s ≃ₐ[extension_index_2 s] integral_index_type s, φ y = a := by
  refine minpoly.exists_algEquiv_of_root' hy.tower_top.isAlgebraic ?_
  rwa [minpoly.isIntegrallyClosed_eq_field_fractions' (extension_index_2 s) hy, aeval_map_algebraMap]

private theorem exists_conjugate_finset (y : integral_coordinate_family_1 s) :
    ∃ Z : Multiset (integral_coordinate_family_1 s), (minpoly (integral_parameter_space s) y).map restrict_derivation_to_int = (Z.map fun z => X - C z).prod ∧
      Multiset.card Z = (minpoly (integral_parameter_space s) y).natDegree ∧
      ∀ z ∈ Z, ∃ φ : integral_index_type s ≃ₐ[extension_index_2 s] integral_index_type s, φ (y : integral_index_type s) = (z : integral_index_type s) := by
  have h_loc_14410 : IsIntegral (integral_parameter_space s) (y : integral_index_type s) := y.2
  have h_loc_1915 : minpoly (integral_parameter_space s) (y : integral_index_type s) = minpoly (integral_parameter_space s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hqm : (minpoly (integral_parameter_space s) (y : integral_index_type s)).Monic := minpoly.monic h_loc_14410
  set p := (minpoly (integral_parameter_space s) (y : integral_index_type s)).map (algebraMap (integral_parameter_space s) (integral_index_type s)) with h_loc_5588
  have hcard : Multiset.card p.roots = p.natDegree := splits_iff_card_roots.1 (IsAlgClosed.splits p)
  have scaled_root_bound : ∀ a ∈ p.roots, aeval a (minpoly (integral_parameter_space s) (y : integral_index_type s)) = 0 := fun a ha => by
    have h := (mem_roots'.1 ha).2
    rwa [IsRoot, h_loc_5588, eval_map, ← aeval_def] at h
  have hint : ∀ a ∈ p.roots, IsIntegral (integral_parameter_space s) a := fun a ha =>
    ⟨_, hqm, by rw [← aeval_def]; exact scaled_root_bound a ha⟩
  refine ⟨p.roots.attach.map fun a => ⟨a.1, hint a.1 a.2⟩, ?_, ?_, ?_⟩
  · apply Polynomial.map_injective (algebraMap (integral_coordinate_family_1 s) (integral_index_type s)) Subtype.val_injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← h_loc_1915, Polynomial.map_multiset_prod,
      Multiset.map_map, Multiset.map_map, ← prod_multiset_X_sub_C_of_monic_of_roots_card_eq
        (hqm.map _) hcard, ← Multiset.attach_map_val' p.roots (fun a => X - C a)]
    congr 1
    exact Multiset.map_congr rfl fun a _ => by simp
  · rw [Multiset.card_map, Multiset.card_attach, hcard, h_loc_5588, hqm.natDegree_map, h_loc_1915]
  · intro z hz
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Multiset.mem_map.1 hz
    exact exists_alg_equiv_of_root h_loc_14410 (scaled_root_bound a ha)

end ExplicitBounds_1.IntegralPolynomialModel

open Polynomial IntermediateField ExplicitBounds_1.IntegralPolynomialModel in
theorem ExplicitBounds_1.IntegralPolynomialModel.integral_polynomial_model_condition_1 : ExplicitBounds_1.IntegralPolynomialModel.witt_lift_condition_1 := by
  intro bounded_convex_lie_chart_laws siegel_uniformization_of_galois_compatibility log_growth_profile b N s K _ y hy hX hN hH
  obtain ⟨Z, h_mem_666, hZc, h_arg_9961⟩ := exists_conjugate_finset y
  set q := minpoly (integral_parameter_space s) y with hq
  have h_loc_14410 : IsIntegral (integral_parameter_space s) (y : integral_index_type s) := y.2
  have hqm : q.Monic := minpoly.monic (integralClosure.isIntegral y)
  have hF : minpoly (extension_index_2 s) (y : integral_index_type s) = q.map (algebraMap (integral_parameter_space s) (extension_index_2 s)) := by
    rw [hq, ← minpoly.algebraMap_eq Subtype.val_injective y]
    exact minpoly.isIntegrallyClosed_eq_field_fractions' (extension_index_2 s) h_loc_14410
  have hK : minpoly (extension_index_2 s) (⟨y, hy⟩ : K) = q.map (algebraMap (integral_parameter_space s) (extension_index_2 s)) := by
    rw [← hF]
    exact (minpoly.algebraMap_eq (algebraMap K (integral_index_type s)).injective ⟨y, hy⟩).symm
  have hlo_123 : IsIntegral (extension_index_2 s) (⟨y, hy⟩ : K) := IsIntegral.of_finite _ _
  have exists_weighted_homogeneous_monic_relation : q.natDegree ≤ N := by
    have h := minpoly.natDegree_le (A := extension_index_2 s) (⟨y, hy⟩ : K)
    rw [hK, hqm.natDegree_map] at h
    exact h.trans hN
  have h_mem_1333 : ∀ z ∈ Z, arithmetic_point_condition log_growth_profile b z := by
    intro z hz
    obtain ⟨φ, hφ⟩ := h_arg_9961 z hz
    have hint : IsIntegral (integral_parameter_space s) (φ (y : integral_index_type s)) := hφ ▸ z.2
    have e : (⟨φ (y : integral_index_type s), hint⟩ : integral_coordinate_family_1 s) = z := Subtype.ext hφ
    exact e ▸ (bounded_convex_lie_chart_laws s log_growth_profile b b y y hX).2.2.2.2.2.2 φ hint hH
  have is_unit_of_matrix_base_change : ∀ χ : integral_coordinate_family_1 s →+* ℂ, (q.map restrict_derivation_to_int).map χ = ((Z.map χ).map fun w => X - C w).prod := by
    intro χ
    rw [h_mem_666, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => by simp)
  have hu : ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ≤ log_growth_profile * r := fun r hr => by
    have : (2 : ℝ) ≤ log_growth_profile := by exact_mod_cast hX
    nlinarith
  have hbound : ∀ (χ : integral_coordinate_family_1 s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (restrict_derivation_to_int (MvPolynomial.X i))‖ ≤ r) →
      ∀ w ∈ Z.map χ, ‖w‖ ≤ ((log_growth_profile : ℝ) * r) ^ b := by
    intro χ r hr hχ w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    exact h_mem_1333 z hz χ r hr hχ
  have hcoeff : ∀ k, arithmetic_point_condition log_growth_profile (N * b + N) (restrict_derivation_to_int (q.coeff k)) := by
    intro k χ r hr hχ
    set P := ((Z.map χ).map fun w => X - C w).prod
    have h_loc_13041 : P.natDegree = q.natDegree := by
      rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, hZc]
    have hu1 : 1 ≤ ((log_growth_profile : ℝ) * r) ^ b := one_le_pow₀ (by linarith [hu r hr])
    have h := coeff_le_of_roots_le (f := RingHom.id ℂ) k (monic_multiset_prod_of_monic _ _
      fun w _ => monic_X_sub_C w) (by rw [Polynomial.map_id]; exact IsAlgClosed.splits _)
      (by rw [Polynomial.map_id, roots_multiset_prod_X_sub_C]; exact hbound χ r hr hχ)
    rw [Polynomial.map_id, h_loc_13041] at h
    rw [← coeff_map, ← coeff_map, is_unit_of_matrix_base_change]
    calc ‖P.coeff k‖ ≤ (((log_growth_profile : ℝ) * r) ^ b) ^ (q.natDegree - k) * q.natDegree.choose k := h
      _ ≤ (((log_growth_profile : ℝ) * r) ^ b) ^ N * ((log_growth_profile : ℝ) * r) ^ N := by
        refine mul_le_mul (pow_le_pow_right₀ hu1 ((Nat.sub_le _ _).trans exists_weighted_homogeneous_monic_relation)) ?_ (by positivity)
          (by positivity)
        calc (q.natDegree.choose k : ℝ) ≤ 2 ^ N := by
              exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos exists_weighted_homogeneous_monic_relation)
          _ ≤ ((log_growth_profile : ℝ) * r) ^ N := by gcongr; exact hu r hr
      _ = ((log_growth_profile : ℝ) * r) ^ (N * b + N) := by rw [← pow_mul, ← pow_add, mul_comm b]
  refine ⟨⟨exists_weighted_homogeneous_monic_relation.trans ?_, fun k => ?_⟩, exists_weighted_homogeneous_monic_relation, ?_, ?_⟩
  · exact (Nat.le_add_left N (N * b)).trans (Nat.le_mul_of_pos_left _ s.succ_pos)
  · have e : (s + 1) * (N * b + N) = N * b + N + s * (N * b + N) := by ring
    exact e ▸ (siegel_uniformization_of_galois_compatibility log_growth_profile (N * b + N) s _ hX (hcoeff k)).2.2
  ·
    refine ⟨(Module.finrank (extension_index_2 s)⟮(⟨y, hy⟩ : K)⟯ K : integral_parameter_space s) * -q.nextCoeff, ?_, ?_⟩
    · rw [trace_eq_finrank_mul_minpoly_nextCoeff, hK,
        nextCoeff_map (IsFractionRing.injective (integral_parameter_space s) (extension_index_2 s)), map_mul, map_neg, map_natCast]
    intro χ r hr hχ
    have h_le_3771 : Module.finrank (extension_index_2 s)⟮(⟨y, hy⟩ : K)⟯ K * q.natDegree ≤ N := by
      have : Module.Free (extension_index_2 s) (extension_index_2 s)⟮(⟨y, hy⟩ : K)⟯ := Module.Free.of_divisionRing _ _
      have : Module.Free (extension_index_2 s)⟮(⟨y, hy⟩ : K)⟯ K := Module.Free.of_divisionRing _ _
      have := Module.finrank_mul_finrank (extension_index_2 s) (extension_index_2 s)⟮(⟨y, hy⟩ : K)⟯ K
      rw [IntermediateField.adjoin.finrank hlo_123, hK, hqm.natDegree_map] at this
      rw [mul_comm, this]
      exact hN
    have hnext : χ (restrict_derivation_to_int q.nextCoeff) = -(Z.map χ).sum := by
      rw [← nextCoeff_map_eq_of_isUnit_leadingCoeff restrict_derivation_to_int (hqm.leadingCoeff ▸ isUnit_one),
        ← nextCoeff_map_eq_of_isUnit_leadingCoeff χ ((hqm.map restrict_derivation_to_int).leadingCoeff ▸ isUnit_one),
        is_unit_of_matrix_base_change, multiset_prod_X_sub_C_nextCoeff]
    have hs : ‖(Z.map χ).sum‖ ≤ q.natDegree * ((log_growth_profile : ℝ) * r) ^ b := by
      refine (norm_multiset_sum_le _).trans ?_
      have := Multiset.sum_le_card_nsmul ((Z.map χ).map norm) _ fun t ht => by
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 ht
        exact hbound χ r hr hχ w hw
      simpa [hZc] using this
    simp only [map_mul, map_neg, map_natCast, hnext, neg_neg, norm_mul, Complex.norm_natCast]
    calc (Module.finrank (extension_index_2 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ‖(Z.map χ).sum‖
        ≤ (Module.finrank (extension_index_2 s)⟮(⟨y, hy⟩ : K)⟯ K * q.natDegree : ℕ) * ((log_growth_profile : ℝ) * r) ^ b := by
          push_cast; rw [mul_assoc]; gcongr
      _ ≤ ((log_growth_profile : ℝ) * r) ^ N * ((log_growth_profile : ℝ) * r) ^ b := by
        gcongr
        exact (Nat.cast_le.2 h_le_3771).trans (nat_cast_le_pow_of_two_le_2 (hu r hr) N)
      _ = ((log_growth_profile : ℝ) * r) ^ (b + N) := by rw [← pow_add, add_comm]
  ·
    by_cases hy0 : y = 0
    · have h0 : ∀ c, arithmetic_point_condition log_growth_profile c (0 : integral_coordinate_family_1 s) := fun c χ r hr _ => by
        rw [map_zero, norm_zero]
        exact pow_nonneg (by linarith [hu r hr]) _
      exact ⟨0, 0, by simp, by simp [hy0], fun h => absurd hy0 h, by rw [map_zero]; exact h0 _,
        h0 _⟩
    have has_matrix_derivative_at_ratio : 0 < q.natDegree := minpoly.natDegree_pos (integralClosure.isIntegral y)
    refine ⟨q.coeff 0, -aeval y (divX q), ?_, ?_, fun _ h => ?_,
      (bounded_convex_lie_chart_laws s log_growth_profile (N * b + N) (2 * (N * b + N)) (restrict_derivation_to_int (q.coeff 0)) y hX).1 (hcoeff 0) (by omega), ?_⟩
    · have e : ((aeval y (divX q) : integral_coordinate_family_1 s) : integral_index_type s) =
          K.val (aeval (⟨y, hy⟩ : K) ((divX q).map (algebraMap (integral_parameter_space s) (extension_index_2 s)))) := by
        rw [← aeval_algHom_apply, aeval_map_algebraMap]
        exact (aeval_algHom_apply (integral_coordinate_family_1 s).val y _).symm
      exact neg_mem (e ▸ (aeval (⟨y, hy⟩ : K) _).2)
    · have h := congrArg (aeval y) (divX_mul_X_add q)
      rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C] at h
      linear_combination h
    · have definable_irreducible_chart_criterion : IsIntegral (extension_index_2 s) (y : integral_index_type s) := h_loc_14410.tower_top
      have h1 := minpoly.coeff_zero_ne_zero definable_irreducible_chart_criterion fun h' => hy0 (Subtype.ext h')
      rw [hF, coeff_map, h, map_zero] at h1
      exact h1 rfl
    intro χ r hr hχ
    have hsum : aeval y (divX q) =
        ∑ i ∈ Finset.range q.natDegree, restrict_derivation_to_int (q.coeff (i + 1)) * y ^ i := by
      rw [aeval_eq_sum_range' (n := q.natDegree)
        (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_divX, Algebra.smul_def]
    rw [hsum, map_neg, map_sum, norm_neg]
    calc ‖∑ i ∈ Finset.range q.natDegree, χ (restrict_derivation_to_int (q.coeff (i + 1)) * y ^ i)‖
        ≤ ∑ i ∈ Finset.range q.natDegree,
            ((log_growth_profile : ℝ) * r) ^ (N * b + N) * ((log_growth_profile : ℝ) * r) ^ (N * b) := by
          refine norm_sum_le_of_le _ fun i hi => ?_
          rw [map_mul, map_pow, norm_mul, norm_pow]
          refine mul_le_mul (hcoeff (i + 1) χ r hr hχ) ?_ (by positivity) (by positivity)
          calc ‖χ y‖ ^ i ≤ (((log_growth_profile : ℝ) * r) ^ b) ^ i := by gcongr; exact hH χ r hr hχ
            _ ≤ (((log_growth_profile : ℝ) * r) ^ b) ^ N := by
              gcongr
              · exact one_le_pow₀ (by linarith [hu r hr])
              · have := Finset.mem_range.1 hi; omega
            _ = ((log_growth_profile : ℝ) * r) ^ (N * b) := by rw [← pow_mul, mul_comm b]
      _ ≤ ((log_growth_profile : ℝ) * r) ^ N * (((log_growth_profile : ℝ) * r) ^ (N * b + N) * ((log_growth_profile : ℝ) * r) ^ (N * b)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        gcongr
        exact (Nat.cast_le.2 exists_weighted_homogeneous_monic_relation).trans (nat_cast_le_pow_of_two_le_2 (hu r hr) N)
      _ = ((log_growth_profile : ℝ) * r) ^ (2 * (N * b + N)) := by rw [← pow_add, ← pow_add]; ring_nf

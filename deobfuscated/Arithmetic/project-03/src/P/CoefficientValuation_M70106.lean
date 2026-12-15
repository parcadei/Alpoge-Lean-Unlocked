module
public import P.MapAevalInt_M07055

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.valuation_growth_bound
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype coefficient_valuation_condition_2

public theorem coefficient_valuation : coefficient_valuation_condition_2 := by
  intro hIJ blo_104 hR ι α β γ K _ _ _ _ s ρ b n w θ u v π p _ hp ha c hc S _ _ O t y f hf i j a
  obtain ⟨hinj, hfp, h_loc_19515, com_102, hF⟩ := hf
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
  have h_loc_9456 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ,
      aeval (R := Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) t (map (Int.castRingHom _) g) = aeval t g := fun g => by
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  have h_ne_zero_255 : (map (Int.castRingHom (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) π.Δ).coeff (Finsupp.single 0 π.Δ.totalDegree) ≠ 0 :=
    coeff_map_ne_zero_of_height_lt_char p π.size.2.2.1 hp π.ne_zero.2.2.1
  have h_ne_zero_81 : map (Int.castRingHom (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) π.Δ ≠ 0 := fun h => h_ne_zero_255 (by rw [h]; simp)
  have h_ne_zero_918 : aeval t π.Δ ≠ 0 := by
    rw [← h_loc_9456]
    exact (map_ne_zero_iff _ hinj).2 h_ne_zero_81
  have h_loc_11521 := π.homogeneous.1.map (Int.castRingHom (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p))
  have exists_weighted_homogeneous_monic_relation := h_loc_11521.totalDegree h_ne_zero_81
  have hres : ∀ g : MvPolynomial (Fin (n + 1)) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p), g ≠ 0 → ¬ f ∣ rename Fin.succ g :=
    fun g hg => hR _ (n + 1) _ f g (by rw [exists_weighted_homogeneous_monic_relation]; exact h_loc_11521) (by rw [exists_weighted_homogeneous_monic_relation]; exact h_ne_zero_255) hg hfp h_loc_19515
  have h_loc_11190 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ, aeval t g ∈ O := fun g => by
    rw [← h_loc_9456]; exact (com_102 _).1
  have hsep : ∃ (p₁ p₂ : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (e : ℕ), Polynomial.derivative π.F * p₁ + π.F * p₂ = Polynomial.C π.Δ ^ e := by
    obtain ⟨a₁, a₂, h⟩ := Ideal.mem_span_pair.mp π.separable
    exact ⟨a₂, a₁, 1, by rw [pow_one, ← h]; ring⟩
  let scale_growth_condition : StandardEtalePair (MvPolynomial (Fin (n + 2)) ℤ) := ⟨π.F, π.monic.1, Polynomial.C π.Δ, hsep⟩
  letI : Algebra (MvPolynomial (Fin (n + 2)) ℤ) S := (aeval (R := ℤ) t).toRingHom.toAlgebra
  have is_unit_of_matrix_base_change : scale_growth_condition.HasMap y := ⟨by rw [Polynomial.aeval_def]; exact hF, by
    rw [Polynomial.aeval_C]; exact h_ne_zero_918.isUnit⟩
  let ev : scale_growth_condition.Ring →+* S := (scale_growth_condition.lift y is_unit_of_matrix_base_change).toRingHom
  have h_loc_7788 : ∀ g, ev (algebraMap _ scale_growth_condition.Ring g) = aeval t g := fun g => (scale_growth_condition.lift y is_unit_of_matrix_base_change).commutes g
  have h_loc_2719 : ev scale_growth_condition.X = y := scale_growth_condition.lift_X y is_unit_of_matrix_base_change
  set packing_polynomial_bound : Fin (n + 2) → scale_growth_condition.Ring := fun j => algebraMap (MvPolynomial (Fin (n + 2)) ℤ) scale_growth_condition.Ring (X j) with h_arg_1700
  have h_loc_16331 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ, aeval packing_polynomial_bound g = algebraMap _ scale_growth_condition.Ring g := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => first | simp | rw [aeval_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    | add f g hf hg => simp [hf, hg]
    | mul_X f i hf => simp [hf, packing_polynomial_bound]
  have h_loc_10828 : (aeval packing_polynomial_bound).toRingHom = algebraMap _ scale_growth_condition.Ring := RingHom.ext h_loc_16331
  have h_loc_20087 : IsUnit (aeval packing_polynomial_bound π.Δ) := by
    rw [h_loc_16331]
    have h2 : IsUnit (Polynomial.aeval scale_growth_condition.X (Polynomial.C π.Δ)) := StandardEtalePair.hasMap_X.2
    rwa [Polynomial.aeval_C] at h2
  have hFH : π.F.eval₂ (aeval packing_polynomial_bound).toRingHom scale_growth_condition.X = 0 := by
    rw [h_loc_10828, ← Polynomial.aeval_def]
    exact (StandardEtalePair.hasMap_X (P := scale_growth_condition)).1
  obtain ⟨i₀, j₀, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := π.point
  have hP := exists_ad_nilpotent_eigenvector_of_row_pairings scale_growth_condition.Ring packing_polynomial_bound scale_growth_condition.X h_loc_20087.unit h_loc_20087.unit_spec.symm hFH
  set xH : Option ι → scale_growth_condition.Ring := fun o => h_loc_20087.unit⁻¹.1 * (π.num o).eval₂ (aeval packing_polynomial_bound).toRingHom scale_growth_condition.X with hxH
  set int_coordinate_cast : Fin π.N → scale_growth_condition.Ring := fun k => h_loc_20087.unit⁻¹.1 * (π.exists_finite_bihomogeneous_relations k).eval₂ (aeval packing_polynomial_bound).toRingHom scale_growth_condition.X with h_mem_2001
  have h_loc_17271 : Specialises_1 w (xH ∘ some) := hP.1
  have h_le_1525 : ∀ j, packing_polynomial_bound j = ∑ q, (π.ℓ j q : scale_growth_condition.Ring) * exists_homogeneous_tensor_poly ρ θ u xH q := hP.2.2.1
  have h_loc_14144 : int_coordinate_cast ∘ π.base = packing_polynomial_bound := hP.2.2.2.1
  have h_loc_24779 : ∀ q, int_coordinate_cast (π.product q) = π.lead * exists_homogeneous_tensor_poly ρ θ u xH q := hP.2.2.2.2.1
  have h_loc_4939 : ∀ i, aeval int_coordinate_cast (π.rel i) = 0 := hP.2.2.2.2.2.1
  have h_loc_24135 : ∀ k, (π.eqn k).eval₂ (aeval packing_polynomial_bound).toRingHom (int_coordinate_cast k) = 0 := hP.2.2.2.2.2.2
  have h_loc_15633 : ev.comp (aeval packing_polynomial_bound).toRingHom = (aeval (R := ℤ) t).toRingHom := by
    rw [h_loc_10828]; exact RingHom.ext h_loc_7788
  have h_loc_15864 : ev (h_loc_20087.unit⁻¹.1) = (aeval t π.Δ)⁻¹ := by
    rw [map_units_inv, IsUnit.unit_spec]
    exact congrArg _ (RingHom.congr_fun h_loc_15633 π.Δ)
  have h_loc_16565 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      ev (P.eval₂ (aeval packing_polynomial_bound).toRingHom scale_growth_condition.X) = P.eval₂ (aeval (R := ℤ) t).toRingHom y := fun P => by
    rw [Polynomial.hom_eval₂, h_loc_15633, h_loc_2719]
  have hL : ∀ o, ev (xH o) = derivation_minor_term π t y o := fun o => by
    simp only [xH, derivation_minor_term, map_mul, h_loc_15864, h_loc_16565]
  have h_loc_799 : ∀ j, ev (packing_polynomial_bound j) = t j := fun j => by
    show ev (algebraMap (MvPolynomial (Fin (n + 2)) ℤ) scale_growth_condition.Ring (X j)) = t j
    rw [h_loc_7788, aeval_X]
  have h_loc_8700 : ∀ j, ev (int_coordinate_cast (π.base j)) = t j := fun j => by
    rw [show int_coordinate_cast (π.base j) = packing_polynomial_bound j from congrFun h_loc_14144 j, h_loc_799]
  have h_loc_8273 : Specialises_1 w (derivation_minor_term π t y ∘ some) := fun g hg => by
    have := congrArg ev (h_loc_17271 g hg)
    rw [map_aeval_int, map_zero] at this
    simpa [Function.comp_def, hL] using this
  have hint : ∀ k, ev (int_coordinate_cast k) ∈ O := fun k => by
    refine mem_valuation_subring_of_monic_root O ((π.monic.2 k).map (aeval (R := ℤ) t).toRingHom) (fun l => ?_) (r := ev (int_coordinate_cast k)) ?_
    · rw [Polynomial.coeff_map]; exact h_loc_11190 _
    · rw [Polynomial.eval_map, ← h_loc_15633, ← Polynomial.hom_eval₂, h_loc_24135, map_zero]
  set matrix_entry_mem_valuation_ring : Fin π.N → O := fun k => ⟨ev (int_coordinate_cast k), hint k⟩ with h_arg_970
  have h_mem_1253 : ∀ g : MvPolynomial (Fin π.N) ℤ, ((aeval matrix_entry_mem_valuation_ring g : O) : S) = ev (aeval int_coordinate_cast g) := fun g => by
    show algebraMap O S _ = _
    rw [map_aeval_int, map_aeval_int]
    rfl
  have h_loc_3186 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ,
      ((aeval (fun j => matrix_entry_mem_valuation_ring (π.base j)) g : O) : S) = aeval t g := fun g => by
    show algebraMap O S _ = _
    rw [map_aeval_int]
    exact congrArg (fun x => aeval x g) (funext h_loc_8700)
  have eval2_smul_of_is_homogeneous := π.smooth (IsLocalRing.ResidueField O) (fun k => IsLocalRing.residue O (matrix_entry_mem_valuation_ring k))
    (fun i => by
      rw [← map_aeval_int, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, h_mem_1253, h_loc_4939, map_zero,
        map_zero]
      exact zero_lt_one)
    (by
      rw [show ((fun k => IsLocalRing.residue O (matrix_entry_mem_valuation_ring k)) ∘ π.base) =
          (fun j => IsLocalRing.residue O (matrix_entry_mem_valuation_ring (π.base j))) from rfl, ← map_aeval_int,
        IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, h_loc_3186, ← h_loc_9456]
      exact ((com_102 _).2).2 h_loc_19515)
    (by
      intro h0
      rw [show ((fun k => IsLocalRing.residue O (matrix_entry_mem_valuation_ring k)) ∘ π.base ∘ Fin.succ) =
          (fun j => IsLocalRing.residue O (matrix_entry_mem_valuation_ring (π.base j))) ∘ Fin.succ from rfl, ← aeval_rename, ← map_aeval_int,
        IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, h_loc_3186, ← h_loc_9456, map_rename] at h0
      exact hres _ (bounded_polynomial_map_ne_zero p π.size.2.2.2.2.2.1 hp π.ne_zero.2.2.2.1) (((com_102 _).2).1 h0))
  have h_loc_8800 : integer_polynomial_relations_at_tuple (card (Fin (n + 2))) π.rel (ev ∘ int_coordinate_cast) (O.valuation · = 1) := by
    rw [Fintype.card_fin]
    exact polynomial_relation_of_residue_condition O (n + 2) π.rel matrix_entry_mem_valuation_ring eval2_smul_of_is_homogeneous
  have h_loc_15574 : ∀ ξ : Fin (n + 2) → S, ∃ δ, valuation_level_condition.FrobeniusDerivation p ev 1 δ ∧ ∀ j, δ (int_coordinate_cast (π.base j)) = ξ j := fun ξ => by
    obtain ⟨δ, hδ, h_arg_2986⟩ := blo_104 p (Fin (n + 2)) S scale_growth_condition ev ξ
    exact ⟨δ, hδ, fun j => by rw [show int_coordinate_cast (π.base j) = packing_polynomial_bound j from congrFun h_loc_14144 j]; exact h_arg_2986 j⟩
  obtain ⟨h_loc_15450, h_le_2353, h_loc_873⟩ := hIJ p scale_growth_condition.Ring S (Fin π.N) ℕ (Fin (n + 2)) O ev int_coordinate_cast π.base π.rel h_loc_4939 hint h_loc_8800 h_loc_15574
  set δ : MvPolynomial ι ℤ → S := fun g => h_loc_15450 (aeval (xH ∘ some) g) with h_arg_13908
  have h_loc_11066 : ev.comp (aeval (R := ℤ) (xH ∘ some)).toRingHom = (aeval (R := ℤ) (derivation_minor_term π t y ∘ some)).toRingHom :=
    RingHom.ext fun g => by
      show ev (aeval (xH ∘ some) g) = aeval (derivation_minor_term π t y ∘ some) g
      rw [map_aeval_int]
      simp [Function.comp_def, hL]
  have h_loc_19937 : ideal_derivation_condition p (number_field_absolute_value_condition_33.witt_constraint_polynomials w) (derivation_minor_term π t y ∘ some) δ := by
    refine ⟨?_, fun G hG => ?_⟩
    · have := h_le_2353.comp (aeval (R := ℤ) (xH ∘ some)).toRingHom
      rwa [h_loc_11066] at this
    · have hG' : aeval w G = 0 := by simpa [number_field_absolute_value_condition_33.witt_constraint_polynomials] using hG
      show h_loc_15450 (aeval (xH ∘ some) G) = 0
      rw [h_loc_17271 G hG', h_le_2353.map_zero_1]
  set complex_transform : β × α × α → S := exists_homogeneous_tensor_poly ρ θ u (derivation_minor_term π t y) with h_arg_13247
  have h_loc_23952 : ∀ q, ev (exists_homogeneous_tensor_poly ρ θ u xH q) = complex_transform q := fun q => by
    simp only [exists_homogeneous_tensor_poly, complex_transform, map_mul, map_pow, hL]
  have hlo_154 : (π.lead : S) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff S p]
    intro hd
    have h1 : π.lead ≤ s := by have := π.size.1; omega
    have h2 : s < 2 ^ s := Nat.lt_two_pow_self
    exact absurd (Nat.le_of_dvd π.ne_zero.2.1 hd) (by omega)
  have h_loc_7349 : ∀ q, complex_transform q ∈ O := fun q => by
    have h := hint (π.product q)
    rw [h_loc_24779, map_mul, map_natCast, h_loc_23952] at h
    rw [← inv_mul_cancel_left₀ hlo_154 (complex_transform q)]
    exact mul_mem (inv_nat_cast_mem_valuation_subring_1 p O _) h
  have h_mem_1567 : ∀ q, h_loc_15450 (exists_homogeneous_tensor_poly ρ θ u xH q) ∈ O := fun q => by
    refine frobenius_derivation_mem_of_multiple p O h_le_2353 π.lead _ hlo_154 (by rw [h_loc_23952]; exact h_loc_7349 q) ?_
    rw [← h_loc_24779]
    exact h_loc_873 _
  have htS : ∀ j, t j = ∑ q, (π.ℓ j q : S) * complex_transform q := fun j => by
    rw [← h_loc_799, h_le_1525 j, map_sum]
    simp only [map_mul, map_intCast, h_loc_23952]
  have mem_base_of_mem_dvr_localizations : ¬ O.valuation (t 1) < 1 := by
    intro h
    rw [← aeval_X (R := Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) t 1] at h
    refine hres (X 0) (X_ne_zero _) ?_
    rw [rename_X, Fin.succ_zero_eq_one]
    exact ((com_102 _).2).1 h
  obtain ⟨qs, hqs⟩ := exists_unit_term_of_weighted_sum O complex_transform (π.ℓ 1) h_loc_7349 (by rw [← htS]; exact mem_base_of_mem_dvr_localizations)
  obtain ⟨a₀, ha₀⟩ := ha
  have hθ₀ : derivation_minor_term π t y (some (θ a₀)) = 1 := by
    have h := h_loc_8273 (X (θ a₀) - 1) (by simp [ha₀])
    simpa [sub_eq_zero] using h
  haveI : Nonempty α := ⟨a₀⟩
  obtain ⟨a', ha'⟩ := Finite.exists_max fun a => O.valuation (derivation_minor_term π t y (some (θ a)))
  have h1 : 1 ≤ O.valuation (derivation_minor_term π t y (some (θ a'))) := by
    simpa [hθ₀] using ha' a₀
  have hM : O.valuation (complex_transform (qs.1, a', a')) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (h_loc_7349 _)) ?_
    rw [← hqs]
    simp only [complex_transform, exists_homogeneous_tensor_poly, map_mul, map_pow]
    exact mul_le_mul' (mul_le_mul_right (pow_le_pow_left' (ha' _) ρ) _) (ha' _)
  have h_ne_zero_950 : derivation_minor_term π t y (some (θ a')) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h1
    exact not_le.mpr zero_lt_one h1
  have h_loc_14339 : integral_coordinate_ratios_and_cross_terms p O (derivation_minor_term π t y ∘ some ∘ θ) (fun b => δ (X (θ b))) a' := by
    refine ⟨h_ne_zero_950, fun b' => ⟨?_, ?_⟩⟩
    · simp only [Function.comp_apply]
      rw [← O.valuation_le_one_iff, map_div₀]
      exact (div_le_one₀ (zero_lt_iff.2 (by rwa [Ne, map_eq_zero]))).2 (ha' b')
    · simp only [δ, aeval_X, Function.comp_apply]
      set mem_iff_mul_vec_eq := xH none * xH (some (u qs.1)) * xH (some (θ a')) ^ ρ with h_loc_17746
      have h_loc_8607 : ∀ b'', exists_homogeneous_tensor_poly ρ θ u xH (qs.1, a', b'') = mem_iff_mul_vec_eq * xH (some (θ b'')) := fun _ => rfl
      have hE : ∀ b'', ev mem_iff_mul_vec_eq ^ p * h_loc_15450 (xH (some (θ b''))) + derivation_minor_term π t y (some (θ b'')) ^ p * h_loc_15450 mem_iff_mul_vec_eq ∈ O :=
        fun b'' => by
          rw [← hL, ← h_le_2353.map_mul, ← h_loc_8607]
          exact h_mem_1567 _
      have h_loc_5847 : ∀ b'', ev mem_iff_mul_vec_eq * derivation_minor_term π t y (some (θ b'')) = complex_transform (qs.1, a', b'') := fun b'' => by
        rw [← hL, ← map_mul, ← h_loc_8607, h_loc_23952]
      exact integrality_of_power_relations O p (by rw [h_loc_5847]; exact hM) (hE a') (hE b') (by rw [h_loc_5847]; exact h_loc_7349 _)
  obtain ⟨i', hi'⟩ := hc S O (derivation_minor_term π t y ∘ some) δ a' h_loc_8273 h_loc_19937 h_loc_14339 j
  exact valuation_bound_of_power_comparison O p ρ b hi' (ha' a) h1 (h_loc_7349 (i', a', a')) (h_loc_7349 (i, a', a'))

end w_arith.AbelianHeights_1.GradedOperatorExpansion.valuation_growth_bound

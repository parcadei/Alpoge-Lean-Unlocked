import P.ValuationSubringNeTop_M60366
import P.NumberFieldConstant_M78892

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.subgroup_growth_condition

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain SmoothCurve_1

theorem threshold_of_scheme_condition {F : Type} [Field F] {C : SmoothCurve_1 F} {O : ValuationSubring F} {ν : ℕ}
    (h : exists_integral_model_at_level C O ν) : valuation_threshold_condition C O ν := by
  obtain ⟨𝒳, _, t, i, h⟩ := h
  refine ⟨ν, 𝒳, ‹_›, t, i, fun _ => 1, h, fun _ => one_pos, fun y => ?_, fun k _ o T hT => ?_⟩
  · obtain ⟨U, θ, h1, h2⟩ := h.2.2.2.1 y
    exact ⟨U, θ, h1, h2, fun _ _ => Or.inl rfl⟩
  · have := (Set.encard_le_encard (s := (T : Set _)) fun p hp => hT p hp).trans (h.2.2.2.2 k o)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    simpa using this

theorem valuation_threshold_nonneg {F : Type} [Field F] {C : SmoothCurve_1 F} {O : ValuationSubring F} {s : ℝ}
    (h : valuation_threshold_condition C O s) : 0 ≤ s := by
  obtain ⟨_, 𝒳, _, t, i, m, -, -, -, h⟩ := h
  simpa using h F (Spec.map (CommRingCat.ofHom O.subtype)) ∅ (by simp)

theorem weighted_product_bounds {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ weighted_product_le_of_bounds g s ∧ weighted_product_le_of_bounds g s ≤ 3 * s := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold weighted_product_le_of_bounds
  split_ifs with h
  · exact ⟨by linarith, le_rfl⟩
  · have h0 : 0 < 12 * s := by linarith
    rw [sub_nonneg, div_le_iff₀ h0, sub_le_comm, le_div_iff₀ h0]
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (2 * g - 2 - 6 * s)]⟩

theorem height_one_place_bound_2 : curve_local_constant_bound := fun F _ _ C l hg => by
  have : (2 : ℝ) ≤ C.prime_matrix_condition_of_siegel_geometry := by exact_mod_cast hg
  have b : ∀ x ∈ insert (2 * C.prime_matrix_condition_of_siegel_geometry - 2 : ℝ)
      (weighted_product_le_of_bounds C.prime_matrix_condition_of_siegel_geometry '' {s | valuation_threshold_condition C (l.valuation F).valuationSubring s}), 0 ≤ x := by
    rintro _ (rfl | ⟨s, hs, rfl⟩)
    exacts [by linarith, (weighted_product_bounds hg (valuation_threshold_nonneg hs)).1]
  have h1 : number_field_constant_2 C l ≤ (2 * C.prime_matrix_condition_of_siegel_geometry - 2 : ℕ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    exact csInf_le ⟨0, b⟩ (Or.inl rfl)
  have h2 : ∀ s, valuation_threshold_condition C (l.valuation F).valuationSubring s → number_field_constant_2 C l ≤ weighted_product_le_of_bounds C.prime_matrix_condition_of_siegel_geometry s := fun s hs =>
    csInf_le ⟨0, b⟩ (Or.inr ⟨s, hs, rfl⟩)
  refine ⟨Real.sInf_nonneg b, ?_, h2⟩
  obtain t | ⟨ν, hν, t⟩ := weighted_minor_eq_det_mul_prod_or_zero C l
  · rwa [submodule_dimension_bound_of_span, t, ENat.mul_top (by simp), min_eq_left le_top, ENat.toNat_coe]
  · rw [show submodule_dimension_bound_of_span C l = min (2 * C.prime_matrix_condition_of_siegel_geometry - 2) (3 * ν) by
      rw [submodule_dimension_bound_of_span, t, ← ENat.toNat_coe (min _ _), Nat.mono_cast.map_min, Nat.cast_mul, Nat.cast_ofNat], Nat.cast_min]
    exact le_min h1 ((h2 ν (threshold_of_scheme_condition hν)).trans (by exact_mod_cast (weighted_product_bounds hg ν.cast_nonneg).2))

theorem exists_residue_degree_bound (f : finite_support_and_local_vanishing) (h : weighted_log_norm_discriminant_estimate) : dedekind_field_hypothesis_1 := fun g d ε hg hε => by
  obtain ⟨A, hA⟩ := h g d 2 (ε / 2) hg le_rfl (half_pos hε)
  refine ⟨A, fun F _ _ C hd e => ?_⟩
  obtain ⟨f1, f2⟩ := f F C
  choose r hr hr' using fun l : HeightOneSpectrum (𝓞 F) => Real.lt_sInf_add_pos (Set.insert_nonempty
    (2 * C.prime_matrix_condition_of_siegel_geometry - 2 : ℝ) (weighted_product_le_of_bounds C.prime_matrix_condition_of_siegel_geometry '' {s | valuation_threshold_condition C (l.valuation F).valuationSubring s})) (half_pos hε)
  have h1 := hA F C f1.toFinset r hd e (fun l hl => (f2 l).1 (by simpa using hl)) fun l _ =>
    e ▸ (hr l).imp Eq.ge fun ⟨s, hs, t⟩ => ⟨s, hs, t.le⟩
  have h2 : ∑ l ∈ f1.toFinset, (r l + ε / 2) * Real.log (Ideal.absNorm l.asIdeal) ≤
      ∑ l ∈ f1.toFinset, (number_field_constant_2 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (by linarith [show r l < number_field_constant_2 C l + ε / 2 from hr' l]) (Real.log_natCast_nonneg _)
  have h3 : 0 ≤ ε * Real.log |(discr F : ℝ)| :=
    mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  rw [← finsum_mem_eq_finite_toFinset_sum (fun l => (number_field_constant_2 C l + ε) * Real.log (Ideal.absNorm l.asIdeal)) f1] at h2
  push_cast at h1
  change _ ≤ _ + ∑ᶠ l ∈ {l | filtration_data_of_injective_cast C l ≠ 0}, _ + _
  linarith

end w_arith.ValuedFieldExtensions_5.subgroup_growth_condition

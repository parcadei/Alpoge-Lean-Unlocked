module
public import P.HeightOneBoundScaled_M88427
public import P.GaloisExtensionProperty_M79074

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain Module

private lemma unramified_outside_finset (D : ℕ) (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (hD : finrank F L ≤ D)
    (S : Finset (Ideal (𝓞 F)))
    (hS : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S → Algebra.IsUnramifiedIn (𝓞 L) w) :
    Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      Real.log |(discr F : ℝ)| / finrank ℚ F +
        (1 / (finrank ℚ F : ℝ)) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + Real.log D := by
  classical
  have h : log_norm_different_bound := galois_integer_ring_property (dedekind_galois_property
    (dedekind_galois_estimate integer_ring_galois_estimate number_field_galois_condition_holds
      galois_descent_condition_holds galois_extension_condition_holds))
  have h_ne_191 : ∀ w ∈ S.filter (· ≠ ⊥), w ≠ ⊥ := fun w hw => (Finset.mem_filter.mp hw).2
  have h_loc_11721 : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S.filter (· ≠ ⊥) →
      Algebra.IsUnramifiedIn (𝓞 L) w := fun w hw eva_108 hnot =>
    hS w hw eva_108 (fun hmem => hnot (Finset.mem_filter.mpr ⟨hmem, eva_108⟩))
  have key := h F L (S.filter (· ≠ ⊥)) h_ne_191 h_loc_11721
  have hsum : ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun w _ _ => Real.log_natCast_nonneg _)
  have h_loc_3154 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hn : 0 < finrank F L := Module.finrank_pos
  have h_loc_10630 : 0 < finrank ℚ F := Module.finrank_pos
  have hN : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot))
  have hDF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h_loc_21774 : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have h_loc_16514 : |(discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) * |(discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, h_loc_3154]
    push_cast
    ring
  have h_loc_8655 : Real.log |(discr L : ℝ)| = Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      + finrank F L * Real.log |(discr F : ℝ)| := by
    rw [h_loc_16514, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h_le_4945 : Real.log (finrank F L) ≤ Real.log D :=
    Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hD)
  rw [h_loc_21774] at key
  push_cast at key
  rw [h_loc_8655, h_loc_21774]
  push_cast
  have h_loc_7831 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast h_loc_10630
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (Real.log |(discr F : ℝ)| / finrank ℚ F +
      1 / (finrank ℚ F : ℝ) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + Real.log D) *
        ((finrank ℚ F : ℝ) * finrank F L) =
      finrank F L * Real.log |(discr F : ℝ)| + finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w)
        + (finrank ℚ F : ℝ) * finrank F L * Real.log D := by
    field_simp
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  have h1 : (finrank ℚ F : ℝ) * finrank F L * Real.log (finrank F L) ≤
      (finrank ℚ F : ℝ) * finrank F L * Real.log D :=
    mul_le_mul_of_nonneg_left h_le_4945 (by positivity)
  have h2 : (finrank F L : ℝ) * ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    mul_le_mul_of_nonneg_left hsum hn'.le
  linarith

theorem real_polynomial_coordinate_bound : RealPolynomialCoordinates.uniform_ideal_degree_constant_bound := by
  intro D d K L _ _ hKL _ hL S hS
  change _ ≤ _ + RealPolynomialCoordinates.ideal_degree_constant D
  rw [RealPolynomialCoordinates.ideal_degree_constant]
  obtain ⟨L', h_mem_1872, _, h_le_2070, hstab, hfix⟩ := height_one_extension_criterion K L hKL
  have : NumberField L' := { }
  have h_le_7045 : K ≤ L' := hKL.trans h_mem_1872
  obtain ⟨T, hT, h_loc_14135⟩ := archimedean_height_condition_holds K D.factorial D.factorial_ne_zero
  let : Algebra K L' := (IntermediateField.inclusion h_le_7045).toRingHom.toAlgebra
  have : IsGalois K L' := intermediate_field_galois_criterion K L' h_le_7045 hstab
  have : IsScalarTower ℚ K L' := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h_loc_13761 : 0 < finrank ℚ K := Module.finrank_pos
  have h_le_6696 : finrank K L' ≤ D.factorial := by
    have h := Module.finrank_mul_finrank ℚ K L'
    have h1 : finrank K L' ≤ finrank ℚ L' := by
      rw [← h]
      exact Nat.le_mul_of_pos_left _ h_loc_13761
    exact h1.trans (h_le_2070.trans (Nat.factorial_le hL))
  classical
  have hunr : ∀ w : Ideal (𝓞 K), w.IsPrime → w ≠ ⊥ → w ∉ (S ∪ T).image (·.asIdeal) →
      Algebra.IsUnramifiedIn (𝓞 L') w := by
    intro w hw eva_108 hnot
    let v : HeightOneSpectrum (𝓞 K) := ⟨w, hw, eva_108⟩
    have h_mem_1658 : v ∉ S := fun wed_100 => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_left _ wed_100, rfl⟩)
    have h_loc_17048 : v ∉ T := fun wed_100 => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_right _ wed_100, rfl⟩)
    have h_loc_22464 : ((D.factorial : ℕ) : 𝓞 K) ∉ v.asIdeal := fun h => h_loc_17048 (hT v h)
    exact finite_place_bound_holds K L' h_le_7045 hstab v (hfix v (hS v h_mem_1658 h_loc_22464))
  have key := unramified_outside_finset D.factorial K L' h_le_6696 ((S ∪ T).image (·.asIdeal)) hunr
  have h_le_1926 : ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) :=
    Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _
  have h_le_1830 : ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_union_inter]
    have : 0 ≤ ∑ v ∈ S ∩ T, Real.log (Ideal.absNorm v.asIdeal) :=
      Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    linarith
  have hmono : Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      Real.log |(discr L' : ℝ)| / finrank ℚ L' := by
    let : Algebra L L' := (IntermediateField.inclusion h_mem_1872).toRingHom.toAlgebra
    exact dedekind_extension_condition_holds_7 L L'
  have hKr : (0 : ℝ) < finrank ℚ K := by exact_mod_cast h_loc_13761
  have hT' : (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      Real.log D.factorial := by
    rw [one_div_mul_eq_div, div_le_iff₀ hKr]
    linarith
  have hsplit : (1 / (finrank ℚ K : ℝ)) *
      ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h_le_1926.trans h_le_1830) (by positivity)
  have hlo_148 : prime_set_height K S = Real.log |(discr K : ℝ)| / finrank ℚ K +
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [prime_set_height]
    field_simp
    ring
  linarith

end w_arith.AbelianHeights_1

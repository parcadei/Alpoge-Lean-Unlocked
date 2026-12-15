module
public import P.NormalizedPlaceMeasure_M38663

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain Module Height

theorem log_root_discriminant_estimate (h₁ : ideal_height_condition_9) (h₂ : integral_model_condition)
    (h₃ : finite_place_bound_3) (h₄ : archimedean_height_condition_1) (h₅ : dedekind_extension_condition_7)
    (h₆ : galois_extension_condition_1) : log_root_discriminant_bound := by
  intro D d
  choose C₆ h_loc_16794 using fun k : ℕ => h₆ D.factorial k
  refine ⟨∑ k ∈ Finset.range (d + 1), |C₆ k| + Real.log D.factorial, ?_⟩
  intro K L _ _ hKL hK hL S hS
  obtain ⟨L', h_mem_1872, hfin, h_le_2070, hstab, hfix⟩ := h₁ K L hKL
  have : NumberField L' := { }
  have h_le_7045 : K ≤ L' := hKL.trans h_mem_1872
  obtain ⟨T, hT, h_loc_14135⟩ := h₄ K D.factorial D.factorial_ne_zero
  let : Algebra K L' := (IntermediateField.inclusion h_le_7045).toRingHom.toAlgebra
  have : IsGalois K L' := h₂ K L' h_le_7045 hstab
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
    exact h₃ K L' h_le_7045 hstab v (hfix v (hS v h_mem_1658 h_loc_22464))
  have key := h_loc_16794 (finrank ℚ K) K L' rfl h_le_6696 ((S ∪ T).image (·.asIdeal)) hunr
  have h_le_1926 : ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) :=
    Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _
  have h_le_1830 : ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_union_inter]
    have : 0 ≤ ∑ v ∈ S ∩ T, Real.log (Ideal.absNorm v.asIdeal) :=
      Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    linarith
  have hmono : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ Real.log |(discr L' : ℝ)| / finrank ℚ L' := by
    let : Algebra L L' := (IntermediateField.inclusion h_mem_1872).toRingHom.toAlgebra
    exact h₅ L L'
  have hC : C₆ (finrank ℚ K) ≤ ∑ k ∈ Finset.range (d + 1), |C₆ k| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |C₆ k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hK)))
  have hKr : (0 : ℝ) < finrank ℚ K := by exact_mod_cast h_loc_13761
  have hT' : (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      Real.log D.factorial := by
    rw [one_div_mul_eq_div, div_le_iff₀ hKr]
    linarith
  have hsplit : (1 / (finrank ℚ K : ℝ)) * ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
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

theorem dedekind_of_discriminant_bound (hT : number_field_arithmetic_condition_5) (hA : normalized_place_dedekind_condition)
    (hB : log_root_discriminant_bound) : theta_height_bound_by_prime_set_height := by
  intro g ε hε
  obtain ⟨M₁, hM₁, h_le_1198⟩ := hT (8 * g) ε hε
  refine ⟨8 * M₁, by positivity, dvd_mul_right 8 M₁, fun M hM hdvd d => ?_⟩
  have h_loc_9582 : 8 ∣ M := (dvd_mul_right 8 M₁).trans hdvd
  have h1 : M₁ ∣ M := (dvd_mul_left M₁ 8).trans hdvd
  obtain ⟨D, hD⟩ := hA g M hM h_loc_9582 d
  obtain ⟨finite_size_condition_1, hCB⟩ := hB D d
  choose differential_continuity_condition_35 h_le_3236 using h_le_1198 M hM h1
  refine ⟨D, (8 * g + ε) * finite_size_condition_1 + ∑ k ∈ Finset.range (D + 1), |differential_continuity_condition_35 k|, ?_⟩
  intro K _ X S σ U t u hK hX hlo_168 parabolic_lie_automorphism_exp_of_nilpotent_ad
  obtain ⟨L, _, i, τ, y, N, R, hKL, hτ, hy, h_le_986, hfac, combine_arithmetic_bounds⟩ := hD K X S σ U t u hK hX hlo_168 parabolic_lie_automorphism_exp_of_nilpotent_ad
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, h_le_986, hfac, ?_⟩
  have hθ := h_le_3236 (finrank ℚ L) τ hτ L i y rfl hy
  have hdisc := hCB K L hKL hK h_le_986 S combine_arithmetic_bounds
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have bounded_field_representation_one : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_le_7483 : differential_continuity_condition_35 (finrank ℚ L) / finrank ℚ L ≤ ∑ k ∈ Finset.range (D + 1), |differential_continuity_condition_35 k| := by
    have a : differential_continuity_condition_35 (finrank ℚ L) / finrank ℚ L ≤ |differential_continuity_condition_35 (finrank ℚ L)| / finrank ℚ L :=
      div_le_div_of_nonneg_right (le_abs_self _) hpos.le
    have b : |differential_continuity_condition_35 (finrank ℚ L)| / finrank ℚ L ≤ |differential_continuity_condition_35 (finrank ℚ L)| := div_le_self (abs_nonneg _) bounded_field_representation_one
    have c : |differential_continuity_condition_35 (finrank ℚ L)| ≤ ∑ k ∈ Finset.range (D + 1), |differential_continuity_condition_35 k| :=
      Finset.single_le_sum (f := fun k => |differential_continuity_condition_35 k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le h_le_986))
    linarith
  have has_independent_restrictions : (0 : ℝ) ≤ 8 * g + ε := by positivity
  have h_loc_10794 : 2 * logHeight y / finrank ℚ L ≤
      (8 * g + ε) * (Real.log |(discr L : ℝ)| / finrank ℚ L) + differential_continuity_condition_35 (finrank ℚ L) / finrank ℚ L := by
    rw [mul_div_assoc', ← add_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    push_cast at hθ
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdisc has_independent_restrictions
  nlinarith

theorem dedekind_condition_of_galois_extension (hT : number_field_arithmetic_condition_5) (hA : normalized_place_dedekind_condition)
    (h₁ : ideal_height_condition_9) (h₂ : integral_model_condition) (h₃ : finite_place_bound_3)
    (h₄ : archimedean_height_condition_1) (h₅ : dedekind_extension_condition_7) (h₆ : galois_extension_condition_1) :
    theta_height_bound_by_prime_set_height :=
  dedekind_of_discriminant_bound hT hA (log_root_discriminant_estimate h₁ h₂ h₃ h₄ h₅ h₆)

end w_arith.AbelianHeights_1

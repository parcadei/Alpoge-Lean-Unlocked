import P.ExistsSectionDerivativeMatrix_M83343
import P.SumSmulDivPowMem_M70738
import P.LocalizedIndicatorWeightSubEq_M02111

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

theorem finite_valuation_bound_of_independence : number_field_valuation_condition_204 → Closed_1 → number_field_absolute_value_condition_9 → number_field_absolute_value_bound_6 → finite_place_coordinate_condition_3 := by
  intro h_loc_17789 h_arg_7377 h_loc_13832 h_arg_4195 F K₀ _ _ _ _ h_mem_1663 K _ _ _ _ _ _ _ _ X d hadj hx hD n' C l O _ n B θ ch s h_ne_111 hd hg hO h_loc_22492 hA
  obtain ⟨ν, m, minpoly_estimate, hν, hm, hs, h_loc_1919, h_mem_816, co_mul_vec_eq_map_of_real_mul_vec⟩ := h_loc_17789 F K₀ h_mem_1663 O d h_ne_111 hd n B θ ch s _ hA
    fun w hw => (h_loc_13832 F K₀ h_mem_1663 K X d hadj hx hD w).2.2 hw hg
  have deep : ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → ∀ (q : F) (v : AbsoluteValue base_field ℝ), valued_extension_condition.UniformSectionFrameBounds v l → l q < 1 →
      (∀ a, l a < 1 → l a ≤ l q) → Wro_100 v X n₀ n₁ (fun w j => algebraMap K₀ K (minpoly_estimate w j)) (up q) ν m := by
    intro n₀ n₁ h₀ h₁ h₂ q v wed_100 _ hq
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have def_101 : ∀ a : O, v (up (a : F)) ≤ 1 := fun a => (wed_100.finite_place_le_one_of_mem _).2 ((hO _).1 a.2)
    have p1 : v (up (π : F)) ≤ v (up q) := (wed_100.valuation_le_iff_inv_mul_mem_comap _ _).2 (hq _ (lt_of_not_ge fun h => hπ.not_isUnit
      (IsUnit.of_mul_eq_one (⟨(π : F)⁻¹, (hO _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩ : O)
        (Subtype.ext (mul_inv_cancel₀ fun e => hπ.ne_zero (Subtype.ext e))))))
    have p2 : ∀ (k : ℕ) (a : O), a ∈ maximalIdeal O ^ k → v (up (a : F)) ≤ v (up q) ^ k := fun k a ha => by
      rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
      obtain ⟨b, rfl⟩ := ha
      push_cast
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_right (by positivity) (def_101 b)).trans (pow_le_pow_left₀ (v.nonneg _) p1 k)
    have cont_diff_at_smul_fderiv_apply : ∀ (a : F) (φ : K₀), algebraMap K₀ K (a • φ) = up a • algebraMap K₀ K φ := fun a φ => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    refine ⟨fun i i' k => ?_, fun i k => ?_⟩
    · obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := (co_mul_vec_eq_map_of_real_mul_vec n₀ n₁ h₀ h₁ h₂).1 i i' k
      refine ⟨fun j => up (y j : F), ?_, fun j _ => ?_⟩
      · simp only [hD, ← map_mul, ← map_sub, mixed_anticommutator_eq_scaled_delta, map_sum, cont_diff_at_smul_fderiv_apply]
      · dsimp only
        split_ifs with h
        exacts [p2 _ _ (y2 j h), def_101 _]
    · obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := (co_mul_vec_eq_map_of_real_mul_vec n₀ n₁ h₀ h₁ h₂).2 i k
      refine ⟨fun j => up (y j : F), ?_, fun j _ => ?_⟩
      · simp only [← map_mul, mixed_anticommutator_eq_scaled_delta, map_sum, cont_diff_at_smul_fderiv_apply]
      · dsimp only
        split_ifs with h
        exacts [by simpa using p2 1 _ (by simpa only [pow_one] using y2 j h.1 h.2), def_101 _]
  choose relation_witness_compatible hme_102 using fun i => h_arg_7377 F K₀ h_mem_1663 O d h_ne_111 hd (B i) (θ i) (hA.1 i)
  refine ⟨ν, m, hν, hm, hs, fun w j => algebraMap K₀ K (minpoly_estimate w j), ?_, deep⟩
  refine ⟨(Finset.univ.biUnion relation_witness_compatible).image
      (fun W : ValuationSubring K₀ => (algebraMap K₀ K '' (W : Set K₀))),
    ?_, ?_⟩
  · intro w hw
    refine ⟨?_, fun j => (h_loc_22492 _).2 ⟨_, rfl⟩⟩
    rw [(h_loc_13832 F K₀ h_mem_1663 K X d hadj hx hD w).1]
    have h_loc_4613 : {φ | EquivariantDomainMap d w φ} = (Submodule.span F (Set.range (minpoly_estimate w)) : Set K₀) := by
      ext φ; exact (h_loc_1919 w hw).2.1 φ
    rw [h_loc_4613, conjugate_bound_holds.span_scalar_extension]; rfl
  intro v wed_100
  have h_iff_47 : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (wed_100 a).trans (hO a).symm
  refine ⟨fun w hw a U harnack_imaginary_part polynomial_differentiation => h_arg_4195 F K₀ h_mem_1663 K X d hadj hx hD O n B θ h_ne_111 hA.1 w _ (minpoly_estimate w)
    (h_loc_1919 w hw) v h_iff_47 a U harnack_imaginary_part polynomial_differentiation, ?_⟩
  intro V hV
  set W := V.comap (algebraMap K₀ K) with h_loc_14994
  have h_iff_27 : ∀ f, f ∈ W ↔ algebraMap K₀ K f ∈ V := fun f => ValuationSubring.mem_comap
  have h_le_6571 : ∀ a : F, algebraMap F K a ∈ V ↔ a ∈ O := by
    intro a; rw [IsScalarTower.algebraMap_apply F base_field K, hV]; exact h_iff_47 a
  have h_mem_566 : UniformSectionFrameBounds O W := by
    intro a; rw [h_iff_27, ← IsScalarTower.algebraMap_apply]; exact h_le_6571 a
  set i := ch W with hi
  have h_mem_1894 : (B i : Set K₀) ⊆ W := hA.2.1 W h_mem_566
  have P := hA.1 i
  obtain ⟨c, h_loc_17032, u, hθ⟩ := P.log W h_mem_1894
  have h_loc_16114 : algebraMap K₀ K (θ i) =
      algebraMap K₀ K c * (X.D (algebraMap K₀ K u) / algebraMap K₀ K u) := by
    rw [hθ, map_mul, map_div₀, hD]
  have h_ne_zero_749 : algebraMap K₀ K (θ i) ≠ 0 := (map_ne_zero _).2 P.ne
  have h_mem_389 : ∀ w, 2 ≤ w → ∀ j, minpoly_estimate w j / θ i ^ w ∈ B i := fun w hw j =>
    conjugate_bound_holds.dual_tangent_ratio_mem O d B θ (h_loc_1919 w hw) j i
  have is_unit_of_matrix_base_change : ∀ w j, algebraMap K₀ K (minpoly_estimate w j) / algebraMap K₀ K (θ i) ^ w =
      algebraMap K₀ K (minpoly_estimate w j / θ i ^ w) := by
    intro w j; rw [map_div₀, map_pow]
  refine ⟨algebraMap K₀ K (θ i), h_ne_zero_749,
    ⟨algebraMap K₀ K c, (h_iff_27 c).1 h_loc_17032, algebraMap K₀ K u, by rw [pow_one]; exact h_loc_16114⟩, ?_, ?_⟩
  · intro w hw j
    rw [is_unit_of_matrix_base_change]; exact (h_iff_27 _).1 (h_mem_1894 (h_mem_389 w hw j))
  intro hT
  have h_le_8599 : W ∉ relation_witness_compatible i := by
    intro h_integrable_60
    apply hT
    have h_loc_4613 : {φ ∈ V | C.cartier_image_condition F φ} = algebraMap K₀ K '' (W : Set K₀) := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, h_loc_22492]
      constructor
      · rintro ⟨hφ, f, rfl⟩; exact ⟨f, (h_iff_27 f).2 hφ, rfl⟩
      · rintro ⟨f, hf, rfl⟩; exact ⟨(h_iff_27 f).1 hf, f, rfl⟩
    rw [h_loc_4613]
    exact Finset.mem_image.2 ⟨W, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h_integrable_60⟩, rfl⟩
  have nonvanishing_on_closed_ball_of_frequently := hme_102 i W h_le_8599 h_mem_566 h_mem_1894
  have h_loc_19040 : ∀ b ∈ B i, ∃ a : base_field, algebraMap K₀ K b - algebraMap base_field K a ∈ V.nonunits := by
    intro b hb
    obtain ⟨p, projection_intertwines_matrix, hpb⟩ := nonvanishing_on_closed_ball_of_frequently b hb
    refine conjugate_bound_holds.valuation_tower_membership O V (fun a => (h_le_6571 a).2 a.2) _ ((h_iff_27 b).1 (h_mem_1894 hb)) p projection_intertwines_matrix ?_
    rw [h_loc_14994, conjugate_bound_holds.mem_comap_nonunits_iff] at hpb
    have heq : Polynomial.eval₂ ((algebraMap F K).comp O.subtype) (algebraMap K₀ K b) p =
        algebraMap K₀ K (Polynomial.aeval b p) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      ext a
      simp [IsScalarTower.algebraMap_apply F K₀ K]
      rfl
    rw [heq]; exact hpb
  refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
  · obtain ⟨a, ha⟩ := h_loc_19040 _ (h_mem_389 w hw j)
    exact ⟨a, by rw [is_unit_of_matrix_base_change]; exact ha⟩
  have h_loc_7428 : algebraMap K₀ K (minpoly_estimate 2 j) =
      algebraMap K₀ K (minpoly_estimate 2 j / θ i ^ 2) * algebraMap K₀ K (θ i) ^ 2 := by
    rw [← is_unit_of_matrix_base_change, div_mul_cancel₀ _ (pow_ne_zero _ h_ne_zero_749)]
  have hq : algebraMap K₀ K (minpoly_estimate 2 j / θ i ^ 2) ∈ V := (h_iff_27 _).1 (h_mem_1894 (h_mem_389 2 le_rfl j))
  by_cases h_loc_13305 : ∀ b ∈ B i, d b / θ i ∈ W.nonunits
  ·
    have h_mem_816 : minpoly_estimate 2 j / θ i ^ 2 ∈ W.nonunits := h_mem_816 j hj W h_mem_566 h_loc_13305
    rw [h_loc_14994, conjugate_bound_holds.mem_comap_nonunits_iff] at h_mem_816
    have h2 := conjugate_bound_holds.mul_mem_nonunits V (V.pow_mem ((h_iff_27 c).1 h_loc_17032) 2) h_mem_816
    refine ⟨algebraMap K₀ K (minpoly_estimate 2 j / θ i ^ 2) * algebraMap K₀ K c ^ 2, ?_, algebraMap K₀ K u, ?_⟩
    · rw [mul_comm]; exact h2
    · beta_reduce; rw [h_loc_7428, h_loc_16114]; ring
  ·
    push Not at h_loc_13305
    obtain ⟨b, hb, admissible_forms_criterion⟩ := h_loc_13305
    obtain ⟨a, ha⟩ := h_loc_19040 b hb
    set u' := algebraMap K₀ K b - algebraMap base_field K a with hu'
    have h_loc_14607 : X.D u' = algebraMap K₀ K (d b) := by
      rw [hu', map_sub, hD, Derivation.map_algebraMap, sub_zero]
    rw [h_loc_14994, conjugate_bound_holds.mem_comap_nonunits_iff] at admissible_forms_criterion
    obtain ⟨hs0, h_mem_1493⟩ := conjugate_bound_holds.inv_mem_of_not_mem_nonunits V admissible_forms_criterion
    have hs : algebraMap K₀ K (d b / θ i) = X.D u' / algebraMap K₀ K (θ i) := by
      rw [map_div₀, h_loc_14607]
    have h_ne_zero_393 : X.D u' ≠ 0 := by intro h0; apply hs0; rw [hs, h0, zero_div]
    have hu0 : u' ≠ 0 := by intro h0; apply h_ne_zero_393; rw [h0, map_zero]
    have hc' : u' * (algebraMap K₀ K (d b / θ i))⁻¹ ∈ V.nonunits := by
      rw [mul_comm]; exact conjugate_bound_holds.mul_mem_nonunits V h_mem_1493 ha
    have h_loc_10794 : algebraMap K₀ K (θ i) =
        u' * (algebraMap K₀ K (d b / θ i))⁻¹ * (X.D u' / u') := by
      rw [hs]; field_simp
    have h1 := conjugate_bound_holds.mul_mem_nonunits V hq hc'
    have h2 := conjugate_bound_holds.mul_mem_nonunits V (ValuationSubring.nonunits_subset hc') h1
    refine ⟨algebraMap K₀ K (minpoly_estimate 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2, ?_,
      u', ?_⟩
    · have e : algebraMap K₀ K (minpoly_estimate 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2 =
          u' * (algebraMap K₀ K (d b / θ i))⁻¹ *
            (algebraMap K₀ K (minpoly_estimate 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹)) := by
        ring
      rw [e]; exact h2
    · beta_reduce; rw [h_loc_7428, h_loc_10794]; ring

end w_arith.ValuedFieldExtensions_5.Scheme

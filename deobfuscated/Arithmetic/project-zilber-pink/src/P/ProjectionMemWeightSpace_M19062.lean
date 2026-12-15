import Mathlib
import P.SquareCornerBounds_M61624
import P.ArithmeticFunctionFamilyMono_M29294
import P.SeparatingLevelOfSubOne_M31529

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix

section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem mul_vec_finset_sum {ι : Type} (A : transform_compatible n K) (s : Finset ι) (x : ι → complex_coordinate_condition n K) :
    A *ᵥ (∑ i ∈ s, x i) = ∑ i ∈ s, A *ᵥ x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mulVec_add, ih]

theorem ad_sub_smul_mem_lower {H x : complex_coordinate_condition n K} {j : ℤ} (hx : x ∈ lo L H j) : ad L K H *ᵥ x - (j : K) • x ∈ lo L H (j - 1) := by
  have key : lo L H j ≤ (lo L H (j - 1)).comap ((ad L K H).mulVecLin - (j : K) • LinearMap.id) := by
    refine iSup₂_le fun k hk y hy => ?_
    simp only [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Matrix.mulVecLin_apply]
    rw [(mem_wt_iff_ad_mul_vec_eq_smul L).1 hy, ← sub_smul]
    rcases hk.lt_or_eq with hk | hk
    · exact (lo L H (j - 1)).smul_mem _ (lower_bound_mono L H (by omega) (weight_le_lower_order L H k hy))
    · subst hk; simp
  have := key hx
  simpa using this

theorem mul_vec_mem_transformed_weight {g : transform_compatible n K} (hg : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L g) {H x : complex_coordinate_condition n K} {j : ℤ} (hx : x ∈ wt L H j) :
    g *ᵥ x ∈ wt L (g *ᵥ H) j := by
  rw [mem_wt_iff_ad_mul_vec_eq_smul] at *
  rw [mulVec_mulVec, ← hg H, ← mulVec_mulVec, hx, mulVec_smul]

theorem lower_le_comap {g : transform_compatible n K} (hg : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L g) (H : complex_coordinate_condition n K) (i : ℤ) :
    lo L H i ≤ (lo L (g *ᵥ H) i).comap g.mulVecLin :=
  iSup₂_le fun k hk y hy => lower_bound_mono L _ hk (weight_le_lower_order L _ k (mul_vec_mem_transformed_weight L hg hy))

theorem lower_eq_map {g : GL (Fin n) K} (hg : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L g.1) (H : complex_coordinate_condition n K) (i : ℤ) :
    lo L (g.1 *ᵥ H) i = (lo L H i).map g.1.mulVecLin := by
  refine le_antisymm (fun x hx => ?_) (Submodule.map_le_iff_le_comap.2 (lower_le_comap L hg H i))
  have hg' : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L (g⁻¹).1 := hg.exi_104 (Units.mul_inv g)
  have := lower_le_comap L hg' (g.1 *ᵥ H) i hx
  simp only [Submodule.mem_comap, Matrix.mulVecLin_apply, mulVec_mulVec, Units.inv_mul, one_mulVec] at this
  exact Submodule.mem_map.2 ⟨_, this, by simp [mulVec_mulVec]⟩

theorem projection_mem_weight_space {c : ℕ} {h : complex_coordinate_condition n K} {π : transform_compatible n K} {k : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ ({k} : Set ℤ) → π *ᵥ y = y) ∧ (j ∉ ({k} : Set ℤ) → π *ᵥ y = 0))
    (hz : IntegralMatrixRealization L c h) (x : complex_coordinate_condition n K) : π *ᵥ x ∈ wt L h k := by
  have key : (⊤ : Submodule K (complex_coordinate_condition n K)) ≤ (wt L h k).comap π.mulVecLin := by
    refine hz.symm.le.trans (iSup₂_le fun j _ y hy => ?_)
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    by_cases hj : j = k
    · subst hj; rw [(hπ j y hy).1 rfl]; exact hy
    · rw [(hπ j y hy).2 hj]; exact Submodule.zero_mem _
  exact key Submodule.mem_top

theorem projection_vanishes_below {h : complex_coordinate_condition n K} {π : transform_compatible n K} {k : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ ({k} : Set ℤ) → π *ᵥ y = y) ∧ (j ∉ ({k} : Set ℤ) → π *ᵥ y = 0))
    {l : ℤ} (hl : l < k) {x : complex_coordinate_condition n K} (hx : x ∈ lo L h l) : π *ᵥ x = 0 := by
  have key : lo L h l ≤ LinearMap.ker π.mulVecLin :=
    iSup₂_le fun j hj y hy => by
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact (hπ j y hy).2 (by simp only [Set.mem_singleton_iff]; omega)
  simpa using key hx

theorem sum_weight_projections_apply {c : ℕ} {h : complex_coordinate_condition n K} {h_arg_4792 : ℤ → transform_compatible n K}
    (hπ : ∀ k, ∀ j, ∀ y ∈ wt L h j, (j ∈ ({k} : Set ℤ) → h_arg_4792 k *ᵥ y = y) ∧ (j ∉ ({k} : Set ℤ) → h_arg_4792 k *ᵥ y = 0))
    (hz : IntegralMatrixRealization L c h) (x : complex_coordinate_condition n K) : ∑ k ∈ Finset.Icc (-(c : ℤ)) c, h_arg_4792 k *ᵥ x = x := by
  have key : (⊤ : Submodule K (complex_coordinate_condition n K)) ≤ LinearMap.ker ((∑ k ∈ Finset.Icc (-(c : ℤ)) c, h_arg_4792 k) - 1).mulVecLin := by
    refine hz.symm.le.trans (iSup₂_le fun j hj y hy => ?_)
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec, sum_mul_vec, sub_eq_zero]
    rw [Finset.sum_eq_single j (fun k _ hk => (hπ k j y hy).2 (by simpa using Ne.symm hk))
      (fun hj' => absurd (Finset.mem_Icc.2 hj) hj'), (hπ j j y hy).1 rfl]
  have := key (Submodule.mem_top (x := x))
  simpa [sub_mulVec, sum_mul_vec, sub_eq_zero] using this

theorem projection_ad_compatibility {c : ℕ} {h : complex_coordinate_condition n K} {π π' : transform_compatible n K} {j k : ℤ}
    (hπ : ∀ i, ∀ y ∈ wt L h i, (i ∈ ({k} : Set ℤ) → π *ᵥ y = y) ∧ (i ∉ ({k} : Set ℤ) → π *ᵥ y = 0))
    (hπ' : ∀ i, ∀ y ∈ wt L h i, (i ∈ ({j + k} : Set ℤ) → π' *ᵥ y = y) ∧ (i ∉ ({j + k} : Set ℤ) → π' *ᵥ y = 0))
    (hz : IntegralMatrixRealization L c h) {y : complex_coordinate_condition n K} (hy : y ∈ wt L h j) (d : complex_coordinate_condition n K) :
    π' *ᵥ (ad L K d *ᵥ y) = ad L K (π *ᵥ d) *ᵥ y := by
  let T : complex_coordinate_condition n K →ₗ[K] complex_coordinate_condition n K := π'.mulVecLin ∘ₗ coordinate_endomorphism_3 L y - coordinate_endomorphism_3 L y ∘ₗ π.mulVecLin
  have key : (⊤ : Submodule K (complex_coordinate_condition n K)) ≤ LinearMap.ker T := by
    refine hz.symm.le.trans (iSup₂_le fun l _ x hx => ?_)
    simp only [T, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply, coordinate_endomorphism_3,
      LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]
    have hb := ad_mem_weight_add L hx hy
    by_cases hl : l = k
    · subst hl; rw [(hπ' _ _ hb).1 (by simp; ring), (hπ l x hx).1 rfl]
    · rw [(hπ' _ _ hb).2 (by simp; omega), (hπ l x hx).2 hl, finite_scale_index.L.ad_zero_2, zero_mulVec]
  have := key (Submodule.mem_top (x := d))
  simpa [T, coordinate_endomorphism_3, sub_eq_zero] using this
end

theorem complex_matrix_of_differential_data (hG : exists_adjoint_weight_projector) (hE : polynomial_methods_intermediate_field_condition) (hU : polynomial_scale_condition_1) (hF : differential_coordinate_value) : ComplexMatrixHypotheses := by
  intro c
  obtain ⟨prime_weight_condition_4, h_le_7729⟩ := hG c
  obtain ⟨extend_local_section, hCE⟩ := hE c
  obtain ⟨reduction_fiber_set, h_loc_19445⟩ := hU c
  obtain ⟨polynomial_index_type_3, hCF⟩ := hF c
  refine ⟨(reduction_fiber_set + polynomial_index_type_3 + 2) * (reduction_fiber_set + 1) + prime_weight_condition_4, ?_⟩
  intro n L K _ _ v b h_loc_2816 V h h' r s hz hh hV h_loc_5717 h0 hrs qua_113
  have hb := one_le_relation_bound L v h_loc_2816
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have h_le_5179 : ∀ k ≤ (reduction_fiber_set + polynomial_index_type_3 + 2) * (reduction_fiber_set + 1) + prime_weight_condition_4, b ^ k * r ≤ b ^ ((reduction_fiber_set + polynomial_index_type_3 + 2) * (reduction_fiber_set + 1) + prime_weight_condition_4) * r :=
    fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) h0
  obtain ⟨h_loc_17460, -, -⟩ := hCE n L K v b h_loc_2816
  have hz' := integral_matrix_realization_neg_1 L hz
  have h_mem_1441 : -h ∈ V := V.neg_mem h_loc_5717
  have hs0 : 0 ≤ s := h0.trans hrs
  have h_le_6811 : ∀ g : GL (Fin n) K, g ∈ arithmetic_matrix_subgroup L K → finite_scale_index.L.SurjectiveParabolicLieEndomorphism L g.1 := fun g hg =>
    ((Submonoid.mem_units_iff _ _).1 (h_loc_17460 hg).1).1
  constructor
  · intro hcf hz2 h_arg_5533 hs eval2_smul_of_is_homogeneous h_loc_19040
    have h_ne_zero_1014 := hCF n L K v b h_loc_2816 V h r (fun i => V ⊓ lo L h' i) Set.univ hz hh hV h_loc_5717 h0
      (lt_of_le_of_lt (h_le_5179 polynomial_index_type_3 (by nlinarith)) eval2_smul_of_is_homogeneous) trivial
      (fun i _ => ⟨inf_le_left, fun x hx y hy => ⟨hV x hx.1 y hy.1, by simpa using bracket_mem_lower_weight_add L hx.2 hy.2⟩,
        (h_loc_19040 i).1, (h_loc_19040 i).2⟩)
    obtain ⟨u, hu, h_loc_14360⟩ := h_ne_zero_1014
    have hr1 : b ^ polynomial_index_type_3 * r < 1 := lt_of_le_of_lt (h_le_5179 polynomial_index_type_3 (by nlinarith)) eval2_smul_of_is_homogeneous
    have hB := (h_loc_19445 n L K v b h_loc_2816 V h (b ^ polynomial_index_type_3 * r) hz hh hV h_loc_5717 (mul_nonneg (hp0 _) h0) (by linarith)).2
    obtain ⟨huG, -, h_loc_11579, -, -, -⟩ := hB u hu
    obtain ⟨-, h_loc_3070, -, -, -, -⟩ := hB u⁻¹ h_loc_11579
    have hδ : b ^ reduction_fiber_set * (b ^ polynomial_index_type_3 * r) = b ^ (reduction_fiber_set + polynomial_index_type_3) * r := by ring
    have hδ1 : b ^ reduction_fiber_set * (b ^ polynomial_index_type_3 * r) ≤ 1 := by
      rw [hδ]; linarith [h_le_5179 (reduction_fiber_set + polynomial_index_type_3) (by nlinarith)]
    have h_loc_13325 : SeparatingLevelCoordinates v 1 (u⁻¹).1 := separating_level_of_sub_one v h_loc_3070 hδ1
    have h_loc_24055 : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L (u⁻¹).1 := h_le_6811 _ ((arithmetic_matrix_subgroup L K).inv_mem huG)
    have h_mem_847 : ∀ i y, y ∈ V ⊓ lo L h i → u.1 *ᵥ y ∈ V ⊓ lo L h' i := fun i y hy => by
      rw [← h_loc_14360 i trivial]; exact Submodule.mem_map_of_mem hy
    have hlo_120 : ∀ i w, w ∈ V ⊓ lo L h' i → (u⁻¹).1 *ᵥ w ∈ V ⊓ lo L h i := fun i w hw => by
      rw [← h_loc_14360 i trivial] at hw
      obtain ⟨z, coordinate_height_bound_one, rfl⟩ := hw
      simpa [mulVec_mulVec] using coordinate_height_bound_one
    obtain ⟨h2, h_loc_110⟩ : ∃ h2, h2 = (u⁻¹).1 *ᵥ h' := ⟨_, rfl⟩
    have h_mem_237 : h' ∈ V ⊓ lo L h' 0 :=
      ⟨h_arg_5533, weight_le_lower_order L h' 0 ((mem_wt_iff_ad_mul_vec_eq_smul L).2 (by rw [finite_scale_index.L.ad_mul_vec_self_1]; simp))⟩
    have h_mem_1523 : h2 ∈ V := by rw [h_loc_110]; exact (hlo_120 0 h' h_mem_237).1
    have h_mem_1413 : h2 - h ∈ V := V.sub_mem h_mem_1523 h_loc_5717
    have number_field_polynomial_4 : ∀ j y, y ∈ V → y ∈ wt L h j → ad L K (h2 - h) *ᵥ y ∈ lo L h (j - 1) := by
      intro j y hy hyw
      have huy := h_mem_847 j y ⟨hy, weight_le_lower_order L h j hyw⟩
      have hw : ad L K h' *ᵥ (u.1 *ᵥ y) - (j : K) • (u.1 *ᵥ y) ∈ V ⊓ lo L h' (j - 1) :=
        ⟨V.sub_mem (hV h' h_arg_5533 _ huy.1) (V.smul_mem _ huy.1), ad_sub_smul_mem_lower L huy.2⟩
      have := (hlo_120 (j - 1) _ hw).2
      have e1 : (u⁻¹).1 *ᵥ (ad L K h' *ᵥ (u.1 *ᵥ y)) = ad L K h2 *ᵥ y := by
        rw [mulVec_mulVec, h_loc_24055 h', ← mulVec_mulVec, mulVec_mulVec y (u⁻¹).1 u.1, h_loc_110]; simp
      have e2 : (u⁻¹).1 *ᵥ ((j : K) • (u.1 *ᵥ y)) = (j : K) • y := by
        rw [mulVec_smul, mulVec_mulVec]; simp
      rw [mulVec_sub, e1, e2] at this
      rw [finite_scale_index.L.ad_sub_1, sub_mulVec, (mem_wt_iff_ad_mul_vec_eq_smul L).1 hyw]
      exact this
    have h_loc_11927 := h_le_7729 n L K v b h_loc_2816 h hz hh
    choose h_arg_4792 h_loc_7372 h_arg_2151 h_loc_17325 using fun k : ℤ => h_loc_11927 {k}
    have h_mem_1311 : ∀ x ∈ V, ad L K h *ᵥ x ∈ V := fun x hx => hV h h_loc_5717 x hx
    have center_eq_comap_1 : ∀ k : ℤ, 0 ≤ k → ∀ y ∈ V, ad L K (h_arg_4792 k *ᵥ (h2 - h)) *ᵥ y = 0 := by
      intro k hk y hy
      rw [← sum_weight_projections_apply L h_loc_17325 hz y, mul_vec_finset_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h_mem_541 : h_arg_4792 j *ᵥ y ∈ V := mul_vec_mem_of_mem_adjoin_2 h_mem_1311 (h_loc_7372 j) hy
      have h_mem_2139 : h_arg_4792 j *ᵥ y ∈ wt L h j := projection_mem_weight_space L (h_loc_17325 j) hz y
      rw [← projection_ad_compatibility L (h_loc_17325 k) (h_loc_17325 (j + k)) hz h_mem_2139]
      exact projection_vanishes_below L (h_loc_17325 (j + k)) (by omega : j - 1 < j + k) (number_field_polynomial_4 j _ h_mem_541 h_mem_2139)
    have matrix_comparison_of_local_data : ∀ k : ℤ, 0 ≤ k → h_arg_4792 k *ᵥ (h2 - h) = 0 := fun k hk =>
      hcf _ (mul_vec_mem_of_mem_adjoin_2 h_mem_1311 (h_loc_7372 k) h_mem_1413) (center_eq_comap_1 k hk)
    have h_loc_14929 : h2 - h ∈ lo L h (-1) := by
      rw [← sum_weight_projections_apply L h_loc_17325 hz (h2 - h)]
      refine Submodule.sum_mem _ fun k _ => ?_
      by_cases hk : 0 ≤ k
      · rw [matrix_comparison_of_local_data k hk]; exact Submodule.zero_mem _
      · exact lower_bound_mono L h (by omega) (weight_le_lower_order L h k (projection_mem_weight_space L (h_loc_17325 k) hz _))
    set matrix_map_mul_1 := b ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * s with hrm
    have h_le_1309 : 0 ≤ matrix_map_mul_1 := mul_nonneg (hp0 _) hs0
    have hdb : Ari_100 v matrix_map_mul_1 (h2 - h) := by
      have e : h2 - h = (u⁻¹).1 *ᵥ (h' - h) + ((u⁻¹).1 - 1) *ᵥ h := by
        rw [h_loc_110, mulVec_sub, sub_mulVec, one_mulVec]; abel
      rw [e]
      refine Ari_100.add (arithmetic_function_family_mono v (h_loc_13325.exi_110 hs zero_le_one hs0) ?_)
        (arithmetic_function_family_mono v (h_loc_3070.exi_110 hh (mul_nonneg (hp0 _) (mul_nonneg (hp0 _) h0)) (by linarith)) ?_)
      · rw [hrm, one_mul]; nlinarith [hp (reduction_fiber_set + polynomial_index_type_3 + 1)]
      · rw [hδ, hrm]
        calc b ^ (reduction_fiber_set + polynomial_index_type_3) * r * b ≤ b ^ (reduction_fiber_set + polynomial_index_type_3) * s * b :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs (hp0 _)) (by linarith)
          _ = b ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * s := by ring
    set b' := b ^ (reduction_fiber_set + polynomial_index_type_3 + 2) with hb'
    have hbb' : b ≤ b' := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b' := pow_le_pow_right₀ hb (by omega)
    have h_loc_12685 : AffineRelationSystem L v c b' := ⟨h_loc_2816.1, le_trans h_loc_2816.2 (mul_le_mul_of_nonneg_right hbb' (v.ν.nonneg _))⟩
    have h_le_4624 : matrix_map_mul_1 ≤ b' := by
      rw [hrm, hb']
      calc b ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * s ≤ b ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * b := mul_le_mul_of_nonneg_left qua_113 (hp0 _)
        _ = b ^ (reduction_fiber_set + polynomial_index_type_3 + 2) := by ring
    have hmem : -(h2 - h) ∈ V ⊓ lo L (-(-h)) (-1) := by
      rw [neg_neg]; exact ⟨V.neg_mem h_mem_1413, (lo L h (-1)).neg_mem h_loc_14929⟩
    obtain ⟨u', hu', h_arg_3030⟩ := (h_loc_19445 n L K v b' h_loc_12685 V (-h) matrix_map_mul_1 hz' (arithmetic_function_family_mono v (arithmetic_family_neg_1 v hh) hbb') hV h_mem_1441
      h_le_1309 h_le_4624).1 _ hmem (arithmetic_family_neg_1 v hdb)
    refine ⟨u, u', period_isogeny_mono L v hu (h_le_5179 polynomial_index_type_3 (by nlinarith)), period_isogeny_mono L v hu' ?_, ?_⟩
    · rw [hb', hrm, ← mul_assoc, ← pow_mul, ← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by nlinarith)) hs0
    · have e : u'.1 *ᵥ h = h2 := by
        have := congrArg Neg.neg h_arg_3030
        rw [Matrix.mulVec_neg, neg_neg] at this
        rw [this]; abel
      rw [Units.val_mul, ← mulVec_mulVec, e, h_loc_110, mulVec_mulVec]; simp
  · intro u u' hu hu' hh' i
    by_cases h_loc_15676 : 1 ≤ b ^ ((reduction_fiber_set + polynomial_index_type_3 + 2) * (reduction_fiber_set + 1) + prime_weight_condition_4) * r
    · have triv : ∀ P Q : Submodule K (complex_coordinate_condition n K), SquareCornerBounds v (b ^ ((reduction_fiber_set + polynomial_index_type_3 + 2) * (reduction_fiber_set + 1) + prime_weight_condition_4) * r) P Q :=
        fun P Q x _ t t0 ht => ⟨0, Q.zero_mem, fun k => by simpa using t0, fun k => by
          simpa using (ht k).trans (by nlinarith)⟩
      exact ⟨triv _ _, triv _ _⟩
    push_neg at h_loc_15676
    have h_subset_119 := (h_loc_19445 n L K v b h_loc_2816 V h r hz hh hV h_loc_5717 h0 (hrs.trans qua_113)).2
    have hBs := (h_loc_19445 n L K v b h_loc_2816 V (-h) s hz' (arithmetic_family_neg_1 v hh) hV h_mem_1441 hs0 qua_113).2
    obtain ⟨huG, valuation_polynomial_data, h_loc_11579, -, -, -⟩ := h_subset_119 u hu
    obtain ⟨-, h_loc_3070, -, -, -, -⟩ := h_subset_119 u⁻¹ h_loc_11579
    obtain ⟨h_mem_2335, -, h_arg_216, -, h_loc_22215, -⟩ := hBs u' hu'
    obtain ⟨-, -, -, -, h_arg_9112, -⟩ := hBs u'⁻¹ h_arg_216
    simp only [neg_neg] at h_loc_22215 h_arg_9112
    have hcu : b ^ reduction_fiber_set * r ≤ b ^ ((reduction_fiber_set + polynomial_index_type_3 + 2) * (reduction_fiber_set + 1) + prime_weight_condition_4) * r := h_le_5179 reduction_fiber_set (by nlinarith)
    have h_le_4615 : 0 ≤ b ^ reduction_fiber_set * r := mul_nonneg (hp0 _) h0
    have hu1 : SeparatingLevelCoordinates v 1 u.1 := separating_level_of_sub_one v valuation_polynomial_data (by linarith)
    have h_lt_1125 : SeparatingLevelCoordinates v 1 (u⁻¹).1 := separating_level_of_sub_one v h_loc_3070 (by linarith)
    have hg : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L (u * u').1 := h_le_6811 _ ((arithmetic_matrix_subgroup L K).mul_mem huG h_mem_2335)
    have hlo : lo L h' i = (lo L h i).map (u * u').1.mulVecLin := by rw [hh']; exact lower_eq_map L hg h i
    have keep : ∀ (w : GL (Fin n) K), (∀ i, ∀ y ∈ lo L h i, w.1 *ᵥ y - y ∈ lo L h (i - 1)) →
        ∀ y ∈ lo L h i, w.1 *ᵥ y ∈ lo L h i := fun w hw y hy => by
      have := (lo L h i).add_mem hy (lower_bound_mono L h (by omega) (hw i y hy))
      simpa using this
    refine ⟨fun x hx t t0 ht => ?_, fun x hx t t0 ht => ?_⟩
    · rw [hlo] at hx
      obtain ⟨z', hz', rfl⟩ := hx
      refine ⟨u'.1 *ᵥ z', keep u' h_loc_22215 z' hz', ?_, ?_⟩
      · have := h_lt_1125.exi_110 ht zero_le_one t0
        simpa [mulVec_mulVec] using this
      · have hzt : Ari_100 v t (u'.1 *ᵥ z') := by
          have := h_lt_1125.exi_110 ht zero_le_one t0
          simpa [mulVec_mulVec] using this
        have e : (u * u').1.mulVecLin z' - u'.1 *ᵥ z' = (u.1 - 1) *ᵥ (u'.1 *ᵥ z') := by
          rw [Matrix.mulVecLin_apply, Units.val_mul, sub_mulVec, one_mulVec, mulVec_mulVec]
        rw [e]
        exact arithmetic_function_family_mono v (valuation_polynomial_data.exi_110 hzt h_le_4615 t0) (mul_le_mul_of_nonneg_right hcu t0)
    · have hy : u.1 *ᵥ x ∈ lo L h' i := by
        rw [hlo]
        refine Submodule.mem_map.2 ⟨(u'⁻¹).1 *ᵥ x, keep u'⁻¹ h_arg_9112 x hx, ?_⟩
        simp [mulVec_mulVec]
      refine ⟨u.1 *ᵥ x, hy, by simpa using hu1.exi_110 ht zero_le_one t0, ?_⟩
      have e : x - u.1 *ᵥ x = -((u.1 - 1) *ᵥ x) := by rw [sub_mulVec, one_mulVec]; abel
      rw [e]
      exact arithmetic_family_neg_1 v (arithmetic_function_family_mono v (valuation_polynomial_data.exi_110 ht h_le_4615 t0) (mul_le_mul_of_nonneg_right hcu t0))

theorem complex_matrix_hypotheses_1 : ComplexMatrixHypotheses := complex_matrix_of_differential_data number_field_extension_condition_holds_7 determinant_product_equations_of_nilpotent_ad number_field_subextension_criterion_1 differential_coordinate_formula

end finite_scale_index.finitary_prime_condition

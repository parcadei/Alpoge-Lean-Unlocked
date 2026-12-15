import Mathlib
import P.SquareCornerBounds_M61624
import P.ArithmeticFunctionFamilyMono_M29294

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix

section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem exists_least_nonnegative_parameter (x : complex_coordinate_condition n K) : ∃ s, 0 ≤ s ∧ Ari_100 v s x ∧ ∀ t, 0 ≤ t → Ari_100 v t x → s ≤ t := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨0, le_rfl, fun i => isEmptyElim i, fun t ht _ => ht⟩
  · obtain ⟨k, hk⟩ := Finite.exists_max (fun i => v.ν (x i))
    exact ⟨v.ν (x k), v.ν.nonneg _, hk, fun t _ h => h k⟩

theorem eq_zero_of_arbitrarily_small {z : complex_coordinate_condition n K} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1) (h : ∀ s, 0 ≤ s → Ari_100 v s z → Ari_100 v (ε * s) z) :
    z = 0 := by
  obtain ⟨s, s0, hs, stable_subspace_of_commuting_span⟩ := exists_least_nonnegative_parameter v z
  have hs0 : s = 0 := by
    have := stable_subspace_of_commuting_span _ (mul_nonneg hε0 s0) (h s s0 hs); nlinarith
  funext i
  have := hs i
  rw [hs0] at this
  exact v.ν.eq_zero.1 (le_antisymm this (v.ν.nonneg _))

theorem projection_fixes_lower_weight {h : complex_coordinate_condition n K} {π : transform_compatible n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    {y : complex_coordinate_condition n K} (hy : y ∈ lo L h i) : π *ᵥ y = y := by
  have key : lo L h i ≤ LinearMap.ker (π.mulVecLin - LinearMap.id) :=
    iSup₂_le fun j hj x hx => by simp [LinearMap.mem_ker, sub_eq_zero, (hπ j x hx).1 hj]
  have := key hy
  simpa [sub_eq_zero] using this

theorem projection_mul_vec_mem {c : ℕ} {h : complex_coordinate_condition n K} {π : transform_compatible n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    (hz : IntegralMatrixRealization L c h) (x : complex_coordinate_condition n K) : π *ᵥ x ∈ lo L h i := by
  have key : (⊤ : Submodule K (complex_coordinate_condition n K)) ≤ (lo L h i).comap π.mulVecLin := by
    refine hz.symm.le.trans (iSup₂_le fun j _ y hy => ?_)
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    by_cases hj : j ≤ i
    · rw [(hπ j y hy).1 hj]; exact lower_bound_mono L h hj (weight_le_lower_order L h j hy)
    · rw [(hπ j y hy).2 hj]; exact Submodule.zero_mem _
  exact key Submodule.mem_top

theorem sub_projection_mem_lower {c : ℕ} {h : complex_coordinate_condition n K} {π : transform_compatible n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    (hz : IntegralMatrixRealization L c h) (x : complex_coordinate_condition n K) : x - π *ᵥ x ∈ lo L (-h) (-i - 1) := by
  have key : (⊤ : Submodule K (complex_coordinate_condition n K)) ≤ (lo L (-h) (-i - 1)).comap (LinearMap.id - π.mulVecLin) := by
    refine hz.symm.le.trans (iSup₂_le fun j _ y hy => ?_)
    simp only [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply, Matrix.mulVecLin_apply]
    by_cases hj : j ≤ i
    · rw [(hπ j y hy).1 hj, sub_self]; exact Submodule.zero_mem _
    · rw [(hπ j y hy).2 hj, sub_zero]
      have : y ∈ wt L (-h) (-j) := by rw [weight_space_neg, neg_neg]; exact hy
      exact lower_bound_mono L (-h) (by omega) (weight_le_lower_order L (-h) _ this)
  have := key (Submodule.mem_top (x := x))
  simpa using this

theorem projection_mul_vec_idempotent_1 {c : ℕ} {h : complex_coordinate_condition n K} {π : transform_compatible n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    (hz : IntegralMatrixRealization L c h) (x : complex_coordinate_condition n K) : π *ᵥ (π *ᵥ x) = π *ᵥ x := projection_fixes_lower_weight L hπ (projection_mul_vec_mem L hπ hz x)

omit [CharZero K] in
theorem separating_coordinates_one_sub {π : transform_compatible n K} {B : ℝ} (hb : SeparatingLevelCoordinates v B π) (hB : 1 ≤ B) : SeparatingLevelCoordinates v B (1 - π) := by
  rw [sub_eq_add_neg]
  exact SeparatingLevelCoordinates.add (separating_level_coordinates_mono v separating_identity hB) (fun j k => by simpa [AbsoluteValue.map_neg] using hb j k)

theorem projection_kernel_estimate {h : complex_coordinate_condition n K} {π : transform_compatible n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    {B : ℝ} (hb : SeparatingLevelCoordinates v B π) (hB : 1 ≤ B) {z : complex_coordinate_condition n K} (h_loc_8439 : π *ᵥ z = 0) {ρ : ℝ} (h_lt_505 : 0 ≤ ρ) (hρ : B * ρ < 1)
    (hn : ∀ s, 0 ≤ s → Ari_100 v s z → ∃ y ∈ lo L h i, Ari_100 v (ρ * s) (z - y)) : z = 0 :=
  eq_zero_of_arbitrarily_small v (mul_nonneg (by linarith) h_lt_505) hρ fun s s0 hs => by
    obtain ⟨y, hy, h2⟩ := hn s s0 hs
    have e : (1 - π) *ᵥ (z - y) = z := by
      rw [sub_mulVec, one_mulVec, mulVec_sub, h_loc_8439, projection_fixes_lower_weight L hπ hy]; abel
    have := (separating_coordinates_one_sub v hb hB).exi_110 h2 (by linarith) (mul_nonneg h_lt_505 s0)
    rw [e, ← mul_assoc] at this; exact this

omit [CharZero K] in
theorem separating_level_of_sub_one {u : transform_compatible n K} {δ : ℝ} (h : SeparatingLevelCoordinates v δ (u - 1)) (hδ : δ ≤ 1) : SeparatingLevelCoordinates v 1 u := by
  have : u = (u - 1) + 1 := by abel
  rw [this]; exact SeparatingLevelCoordinates.add (separating_level_coordinates_mono v h hδ) separating_identity

theorem period_isogeny_mono {c : ℕ} {V : Submodule K (complex_coordinate_condition n K)} {h : complex_coordinate_condition n K} {r r' : ℝ} {u : GL (Fin n) K}
    (hu : PeriodIsogenyData L v c V h r u) (hr : r ≤ r') : PeriodIsogenyData L v c V h r' u := by
  obtain ⟨s, h1, h2, h3⟩ := hu; exact ⟨s, h1, h2, radius_condition_mono L v h3 hr⟩
end

theorem differential_coordinate_of_field_bounds (hG : exists_adjoint_weight_projector) (hE : polynomial_methods_intermediate_field_condition) (hU : polynomial_scale_condition_1) : differential_coordinate_value := by
  intro c
  obtain ⟨prime_weight_condition_4, h_le_7729⟩ := hG c
  obtain ⟨extend_local_section, hCE⟩ := hE c
  obtain ⟨reduction_fiber_set, h_loc_19445⟩ := hU c
  refine ⟨2 * reduction_fiber_set + 2 * prime_weight_condition_4 + 2, ?_⟩
  intro n L K _ _ v b h_loc_2816 V h r Q I hz hh hV h_loc_5717 h0 eval2_smul_of_is_homogeneous h_arg_2321 hQ
  have hb := one_le_relation_bound L v h_loc_2816
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have hle : ∀ k ≤ 2 * reduction_fiber_set + 2 * prime_weight_condition_4 + 2, b ^ k * r < 1 := fun k hk =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) h0) eval2_smul_of_is_homogeneous
  have h_loc_11927 := h_le_7729 n L K v b h_loc_2816 h hz hh
  obtain ⟨h_loc_17460, -, -⟩ := hCE n L K v b h_loc_2816
  have h_mem_1441 : ∀ x ∈ V, ad L K h *ᵥ x ∈ V := fun x hx => hV h h_loc_5717 x hx
  obtain ⟨h_loc_21154, h_arg_8210, h_arg_3778, h_arg_4530⟩ := h_loc_11927 (Set.Iic 0)
  obtain ⟨h_arg_8839, -, h_arg_10725, h_mem_447⟩ := hQ 0 h_arg_2321
  let f : Q 0 →ₗ[K] (V ⊓ lo L h 0 : Submodule K (complex_coordinate_condition n K)) :=
    { toFun := fun x => ⟨h_loc_21154 *ᵥ x.1, mul_vec_mem_of_mem_adjoin_2 h_mem_1441 h_arg_8210 (h_arg_8839 x.2), projection_mul_vec_mem L h_arg_4530 hz _⟩
      map_add' := fun x y => by ext1; simp [mulVec_add]
      map_smul' := fun a x => by ext1; simp [mulVec_smul] }
  have finj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : h_loc_21154 *ᵥ x.1 = 0 := congrArg Subtype.val hx
    have : x.1 = 0 := projection_kernel_estimate L v h_arg_4530 h_arg_3778 (hp prime_weight_condition_4) hx' h0 (hle prime_weight_condition_4 (by omega))
      (fun s s0 hs => by obtain ⟨y, hy, -, hy2⟩ := h_arg_10725 x.1 x.2 s s0 hs; exact ⟨y, hy, hy2⟩)
    exact Subtype.ext this
  have h_loc_11047 : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective finj) h_mem_447)).1 finj
  have log_height_linear_family : h ∈ V ⊓ lo L h 0 := ⟨h_loc_5717, weight_le_lower_order L h 0 ((mem_wt_iff_ad_mul_vec_eq_smul L).2 (by rw [finite_scale_index.L.ad_mul_vec_self_1]; simp))⟩
  obtain ⟨q0, tan_101⟩ := h_loc_11047 ⟨h, log_height_linear_family⟩
  have h_ne_zero_449 : h_loc_21154 *ᵥ q0.1 = h := congrArg Subtype.val tan_101
  set m := q0.1 - h with hm
  have h_subset_68 : m ∈ V := V.sub_mem (h_arg_8839 q0.2) h_loc_5717
  have h_lt_203 : m ∈ lo L (-h) (-1) := by
    have := sub_projection_mem_lower L h_arg_4530 hz q0.1; rw [h_ne_zero_449] at this; simpa using this
  have hmb : Ari_100 v (b ^ (prime_weight_condition_4 + 1) * r) m := by
    obtain ⟨s, s0, hs, stable_subspace_of_commuting_span⟩ := exists_least_nonnegative_parameter v q0.1
    obtain ⟨y, hy, -, hy2⟩ := h_arg_10725 q0.1 q0.2 s s0 hs
    have h_loc_12911 : m = (1 - h_loc_21154) *ᵥ (q0.1 - y) := by
      rw [sub_mulVec, one_mulVec, mulVec_sub, h_ne_zero_449, projection_fixes_lower_weight L h_arg_4530 hy, hm]; abel
    have hm1 : Ari_100 v (b ^ prime_weight_condition_4 * (r * s)) m := by
      rw [h_loc_12911]; exact (separating_coordinates_one_sub v h_arg_3778 (hp prime_weight_condition_4)).exi_110 hy2 (hp0 _) (mul_nonneg h0 s0)
    have qua_113 : s ≤ b := by
      have hq : Ari_100 v (max b (b ^ prime_weight_condition_4 * (r * s))) q0.1 := by
        have : q0.1 = h + m := by rw [hm]; abel
        rw [this]
        exact Ari_100.add (arithmetic_function_family_mono v hh (le_max_left _ _)) (arithmetic_function_family_mono v hm1 (le_max_right _ _))
      have := stable_subspace_of_commuting_span _ (le_trans (by linarith) (le_max_left _ _)) hq
      rcases le_total b (b ^ prime_weight_condition_4 * (r * s)) with hc | hc
      · rw [max_eq_right hc] at this
        have hlt := hle prime_weight_condition_4 (by omega)
        nlinarith
      · rw [max_eq_left hc] at this; exact this
    refine arithmetic_function_family_mono v hm1 ?_
    calc b ^ prime_weight_condition_4 * (r * s) ≤ b ^ prime_weight_condition_4 * (r * b) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left qua_113 h0) (hp0 prime_weight_condition_4)
      _ = b ^ (prime_weight_condition_4 + 1) * r := by ring
  set matrix_map_mul_1 := b ^ (prime_weight_condition_4 + 1) * r with hrm
  have h_le_1309 : 0 ≤ matrix_map_mul_1 := mul_nonneg (hp0 _) h0
  have h_le_4624 : ∀ k ≤ 2 * reduction_fiber_set + prime_weight_condition_4 + 1, b ^ k * matrix_map_mul_1 ≤ b := by
    intro k hk
    have : b ^ k * matrix_map_mul_1 = b ^ (k + prime_weight_condition_4 + 1) * r := by rw [hrm]; ring
    rw [this]; linarith [hle (k + prime_weight_condition_4 + 1) (by omega)]
  obtain ⟨hA, -⟩ := h_loc_19445 n L K v b h_loc_2816 V h matrix_map_mul_1 hz hh hV h_loc_5717 h_le_1309 (by simpa using h_le_4624 0 (by omega))
  obtain ⟨u, hu1, hu2⟩ := hA m ⟨h_subset_68, h_lt_203⟩ hmb
  have hB := (h_loc_19445 n L K v b h_loc_2816 V h (b ^ reduction_fiber_set * matrix_map_mul_1) hz hh hV h_loc_5717 (mul_nonneg (hp0 _) h_le_1309) (h_le_4624 reduction_fiber_set (by omega))).2
  obtain ⟨huG, valuation_polynomial_data, h_loc_11579, -, -, -⟩ := hB u hu1
  obtain ⟨-, h_loc_3070, -, h_arg_7220, -, -⟩ := hB u⁻¹ h_loc_11579
  set δ := b ^ reduction_fiber_set * (b ^ reduction_fiber_set * matrix_map_mul_1) with hδ
  have h_loc_21446 : δ = b ^ (2 * reduction_fiber_set + prime_weight_condition_4 + 1) * r := by rw [hδ, hrm]; ring
  have prime_bound_le : 0 ≤ δ := by rw [h_loc_21446]; exact mul_nonneg (hp0 _) h0
  have hδ1 : δ ≤ 1 := by rw [h_loc_21446]; linarith [hle (2 * reduction_fiber_set + prime_weight_condition_4 + 1) (by omega)]
  have h_loc_5041 : r ≤ δ := by rw [h_loc_21446]; nlinarith [hp (2 * reduction_fiber_set + prime_weight_condition_4 + 1)]
  have h_le_337 : b ^ prime_weight_condition_4 * δ < 1 := by
    rw [h_loc_21446, ← mul_assoc, ← pow_add]; exact hle _ (by omega)
  have h_loc_8664 : SeparatingLevelCoordinates v 1 u.1 := separating_level_of_sub_one v valuation_polynomial_data hδ1
  have h_loc_13325 : SeparatingLevelCoordinates v 1 (u⁻¹).1 := separating_level_of_sub_one v h_loc_3070 hδ1
  have h_loc_24055 : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L (u⁻¹).1 := ((Submonoid.mem_units_iff _ _).1 (h_loc_17460 ((arithmetic_matrix_subgroup L K).inv_mem huG)).1).1
  refine ⟨u, period_isogeny_mono L v hu1 ?_, fun i hi => ?_⟩
  · have : b ^ reduction_fiber_set * matrix_map_mul_1 = b ^ (reduction_fiber_set + prime_weight_condition_4 + 1) * r := by rw [hrm]; ring
    rw [this]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀        hb (by omega)) h0
  obtain ⟨h_le_5864, h_arg_12823, h_loc_10099, h_loc_7783⟩ := hQ i hi
  obtain ⟨πi, h_arg_7425, h_arg_4009, h_arg_12702⟩ := h_loc_11927 (Set.Iic i)
  set W := (Q i).map (u⁻¹).1.mulVecLin with hW
  have h_loc_281 : ∀ x, x ∈ W ↔ u.1 *ᵥ x ∈ Q i := by
    intro x; constructor
    · rintro ⟨q, hq, rfl⟩; simpa [mulVec_mulVec] using hq
    · intro hx; exact ⟨u.1 *ᵥ x, hx, by simp [mulVec_mulVec]⟩
  have hWV : W ≤ V := by
    intro x hx
    rw [h_loc_281] at hx
    have : x = (u⁻¹).1 *ᵥ (u.1 *ᵥ x) := by simp [mulVec_mulVec]
    rw [this, ← h_arg_7220]
    exact Submodule.mem_map_of_mem (h_le_5864 hx)
  have h_loc_16036 : (u⁻¹).1 *ᵥ q0.1 = h := by
    have : q0.1 = u.1 *ᵥ h := by rw [hu2, hm]; abel
    rw [this, mulVec_mulVec]; simp
  have h_mem_1294 : ∀ x ∈ W, ad L K h *ᵥ x ∈ W := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := hx
    refine ⟨ad L K q0.1 *ᵥ q, h_arg_12823 q0.1 q0.2 q hq, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    rw [← h_loc_16036, mulVec_mulVec, h_loc_24055 q0.1, ← mulVec_mulVec]
  have h_le_1835 : W ≤ lo L h i := by
    intro x hx
    have hpx : πi *ᵥ x ∈ W := mul_vec_mem_of_mem_adjoin_2 h_mem_1294 h_arg_7425 hx
    have h_mem_2367 : x - πi *ᵥ x ∈ W := W.sub_mem hx hpx
    have h_loc_8439 : πi *ᵥ (x - πi *ᵥ x) = 0 := by rw [mulVec_sub, projection_mul_vec_idempotent_1 L h_arg_12702 hz, sub_self]
    have h_loc_20426 : x - πi *ᵥ x = 0 := by
      refine projection_kernel_estimate L v h_arg_12702 h_arg_4009 (hp prime_weight_condition_4) h_loc_8439 prime_bound_le h_le_337 (fun s s0 hs => ?_)
      have hq := (h_loc_281 _).1 h_mem_2367
      have hsq : Ari_100 v s (u.1 *ᵥ (x - πi *ᵥ x)) := by simpa using h_loc_8664.exi_110 hs zero_le_one s0
      obtain ⟨y, hy, uniform_points_of_torsion_orbit_sum, hy2⟩ := h_loc_10099 _ hq s s0 hsq
      refine ⟨y, hy, ?_⟩
      have e : x - πi *ᵥ x - y = (u⁻¹).1 *ᵥ (u.1 *ᵥ (x - πi *ᵥ x) - y) + ((u⁻¹).1 - 1) *ᵥ y := by
        rw [mulVec_sub, mulVec_mulVec, sub_mulVec, one_mulVec]
        simp only [Units.inv_mul, one_mulVec]; abel
      rw [e]
      refine Ari_100.add (arithmetic_function_family_mono v (h_loc_13325.exi_110 hy2 zero_le_one (mul_nonneg h0 s0)) ?_) (h_loc_3070.exi_110 uniform_points_of_torsion_orbit_sum prime_bound_le s0)
      nlinarith
    have : x = πi *ᵥ x := by rw [← sub_eq_zero]; exact h_loc_20426
    rw [this]; exact projection_mul_vec_mem L h_arg_12702 hz _
  have hinj : Function.Injective (u⁻¹).1.mulVecLin := fun a b hab => by
    have := congrArg (u.1 *ᵥ ·) hab
    simpa [mulVec_mulVec] using this
  have hfin : Module.finrank K W = Module.finrank K (Q i) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (Q i))).symm
  have h_loc_15393 : W = V ⊓ lo L h i := Submodule.eq_of_le_of_finrank_le (le_inf hWV h_le_1835) (h_loc_7783.trans hfin.ge)
  rw [← h_loc_15393, hW, ← Submodule.map_comp]
  have : u.1.mulVecLin ∘ₗ (u⁻¹).1.mulVecLin = LinearMap.id := LinearMap.ext fun x => by simp [mulVec_mulVec]
  rw [this, Submodule.map_id]

theorem differential_coordinate_formula : differential_coordinate_value := differential_coordinate_of_field_bounds number_field_extension_condition_holds_7 determinant_product_equations_of_nilpotent_ad number_field_subextension_criterion_1

end finite_scale_index.finitary_prime_condition

module
public import P.AevalSumVariables_M30340
public import P.IterateLeMajorant_M64495

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1

open polynomial_bound_of_field_lift core_hypothesis_2 valued_point_condition in
theorem polynomial_bound_of_extension : polynomial_bound_of_field_lift := by
  intro G G' blo_104 hT h_loc_7162 h_mem_603 torsion_points S g θ hA L _ _ _ _ δ h_arg_5312 b T H hδ hH o e he h0
  classical
  obtain ⟨Ω, _, _, _, _, Z, Φ, ζ, n, N, f, V, int_109, h_loc_7612, h_loc_8499, hn, h_ne_zero_496, hV, h_loc_1837, hfh, hfe, h_loc_7081, nonvanishing_on_closed_ball_of_frequently, hinv⟩ :=
    field_condition_of_scalar_extension blo_104.1 hT h_loc_7162 h_mem_603 torsion_points S hA hδ hH he h0
  have h_le_6587 : G^[5] g + 15 ≤ G^[20] g := by
    have := blo_104.1.add_le_iterate_succ_of_le_iterate_2 15 (G^[5] g)
    rwa [← Function.iterate_add_apply] at this
  have hbound : 3 * n + 30 ≤ G^[99] g := by
    have := iterate_growth_absorb_linear blo_104.1 g
    omega
  have h5 : 5 ≤ G^[99] g := by omega
  refine ⟨n, f, V, hn.ne', h_ne_zero_496.trans (iterate_le_majorant blo_104 h5), hV.mono (iterate_le_majorant blo_104 hbound), h_loc_1837, hfe,
    fun p x hx hxo h_arg_1241 => ?_⟩
  have h_loc_22801 : Z.Specialises_1 S.E p := by
    have : p ∈ S.binary_witt_polynomials Z := by rw [h_loc_8499]; trivial
    exact this
  obtain ⟨J, hJ1, -, complex_real_data⟩ := exists_specialization_chart S int_109 h_loc_7612 hx hxo h_loc_22801
  obtain ⟨p', hp', h_arg_6985⟩ := hJ1 Φ f h_loc_7081 o he.1 h_arg_1241
  refine ⟨p', hp', ?_, fun s hs y hy hyo h_arg_13790 => ?_⟩
  · have h_loc_19782 := exists_compatible_field_point_1 hJ1 int_109 hx he.1 hxo
    have := J.sub_mem h_arg_6985 (J.nsmul_mem h_loc_19782 n)
    rw [Prod.smul_mk, Prod.mk_sub_mk] at this
    exact specialization_of_field_point hH nonvanishing_on_closed_ball_of_frequently (complex_real_data _ _ this)
  · obtain ⟨σ, h_loc_12784, h_loc_5656⟩ := hinv s hs
    obtain ⟨w', h_arg_11935, h_arg_3041⟩ := specialization_coordinate_compatibility S int_109 h_loc_7612 hx hxo h_loc_22801 s
    have h_cont_111 := base_change_restrict_scalars S int_109 (σ : Ω →ₐ[S.E] Ω) (by rw [h_loc_12784]; exact h_arg_11935) hfh h_loc_7081
    rw [h_loc_5656] at h_cont_111
    obtain ⟨v, wed_100, hvy⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image hy h_arg_3041
    have exi_115 : ∀ l, eval x (bind₁ w' (f l)) = v ^ N * eval y (f l) := fun l => homogeneous_eval_bind_smul hvy (hfh l)
    obtain ⟨q, hq, h_le_8361⟩ := hJ1 Φ _ h_cont_111 o he.1 (by rw [exi_115]; exact mul_ne_zero (pow_ne_zero _ wed_100) h_arg_13790)
    have h0q := J.sub_mem h_le_8361 h_arg_6985
    rw [Prod.mk_sub_mk, sub_self] at h0q
    have hqp : q = p' := sub_eq_zero.1 (eq_zero_of_specializes_zero S (complex_real_data _ _ h0q))
    have hq' := hq.smul (inv_ne_zero (pow_ne_zero N wed_100))
    have h_loc_24996 : (fun l => eval y (f l)) = (v ^ N)⁻¹ • fun l => eval x (bind₁ w' (f l)) := by
      funext l
      simp only [exi_115, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero N wed_100)]
    rw [← hqp, h_loc_24996]
    exact hq'

end Corollaries_1.LogCotangent_1

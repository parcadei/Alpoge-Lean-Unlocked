import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

private theorem relative_valuation_mem_unit_interval_1 (A : DenseRationalPlaceSystem) (q : Nat.Primes) (S T : A.M.Sub Unit) :
    0 ≤ Con_101.rel S T ∧ Con_101.rel S T ≤ 1 := by
  have hm := (A.pl q).pairing_singleton_eq_integral
  refine ⟨sub_nonneg.2 (Con_101.strict.monotone inf_le_left), ?_⟩
  exact (sub_le_self _ (Mri_100.padic_val_rat_nonneg_of_abs_le_one _)).trans ((Mri_100.val_le_total _).trans_eq hm)

private theorem residual_ideal_bound_le_one (A : DenseRationalPlaceSystem) (q : Nat.Primes) (T : A.M.Sub Unit) :
    isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation ≤ 1 := by
  have hm := (A.pl q).pairing_singleton_eq_integral
  have h₁ := Mri_100.size_le_of_bounded_filtration hm (Mri_100.algebraic_independent_of_adjoin_eq_top T)
  have h₂ : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T) ^ 2 ≤ 1 := (Mri_100.sq_eq_val T).trans_le ((Mri_100.val_le_total T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (matrix_norm_nonneg _)).1 h₂)

private theorem masked_coefficient_bound {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {K : BlockMatrixModel d n} (hK : K.ScaleSeparationBounds_1) :
    4 + 2 * (K.eval_append_rename_right 3 * K.J) + 2 * (K.eval_append_rename_right 10 * K.J) + K.eval_append_rename_right 10 * K.J +
      K.J * (2 * K.eval_append_rename_right 60 + 1 + 2 * K.eval_append_rename_right 10) + 2 * K.eval_append_rename_right 4 * K.J ≤ K.eval_append_rename_right 2 * K.J := by
  have blo_104 := hK.eventually_one_le_scale
  have h_le_2297 := hK.one_le_eval_append_rename_right_of_le_sixty (i := 60) (by norm_num)
  have a₁ := hK.hundred_mul_later_le_earlier (i := 2) (j := 3) (by norm_num)
  have a₂ := hK.hundred_mul_later_le_earlier (i := 3) (j := 4) (by norm_num)
  have a₃ := hK.hundred_mul_later_le_earlier (i := 4) (j := 10) (by norm_num)
  have a₄ := hK.hundred_mul_later_le_earlier (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.eval_append_rename_right 3 + 2 * K.eval_append_rename_right 4 + 5 * K.eval_append_rename_right 10 + 7 * K.eval_append_rename_right 60 ≤ K.eval_append_rename_right 2 := by
    linarith [hK.scale_function_pos 60]
  have hJ' := mul_le_mul_of_nonneg_right hsum (zero_le_one.trans blo_104)
  have height_bound_prod := mul_nonneg (sub_nonneg.2 h_le_2297) (zero_le_one.trans blo_104)
  nlinarith

theorem arithmetic_core_property : disjoint_index_blocks_hypothesis := by
  intro logarithmic_bound_data finite_family_eq measure_independence_eq finite_set_identity log_scale_condition real_identity matrix_norm_cutoff real_bound_identity log_bound_spec corner
  intro A d n ι _ _ K dep τ a hK hS V
  intro z ω γ x x' hz h_lt_44 hω h_arg_10944 hx hx' log_height_le_of_size_bound h_loc_2140 h_loc_11894
  obtain ⟨p, h_arg_10148, h_arg_9652, h_arg_13779⟩ := h_lt_44
  have h_loc_16021 : 0 ≤ K.J := hK.scale_j_pos.le
  obtain ⟨y', h_le_5361, hsub⟩ := corner a hK hS V (fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) (fun β => hω _)
  have h_le_3118 : matrix_list_prod_bound x ≤ K.Q := le_trans (Nat.le_add_right _ _) log_height_le_of_size_bound
  have h_le_5863 : matrix_list_prod_bound x' ≤ K.Q := le_trans (Nat.le_add_left _ _) log_height_le_of_size_bound
  have h_loc_8291 := (real_bound_identity a hK hS V x hx h_le_3118).1
  have h_loc_22224 := (real_bound_identity a hK hS V x' hx' h_le_5863).1
  have hrep := (V.rep 0 (fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) (fun β => ⟨by simp, hω _⟩)).2.1
  have h_loc_1125 := measure_independence_eq K hK (NormalizedWeightCoordinates dep)
  have h_loc_21376 := h_loc_1125.mono a.F _ _ _ (K.eval_append_rename_right 50) _ 10 _ (K.Q ^ 10) hrep (hK.weighted_valuation_bound (by norm_num : 50 ≤ 60))
    (by norm_num) (hK.one_le_q_pow 10)
  have h_mem_2089 := h_arg_9652 _ h_loc_21376
  have hme_113 : ∀ T, projective_residue_value d a.q a.Λ T + K.J * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation (V.x 0 fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).exists_maximal_ideal_of_valuation -
      K.eval_append_rename_right 10 * K.J ≤ projective_residue_value d a.q p T := by
    intro T
    have hΛ := (logarithmic_bound_data.exact.matrix_submodule_bound_combined A d a.q a.Λ a.compact_chart_density_gluing).1 T 1
    have hp := (logarithmic_bound_data.exact.matrix_submodule_bound_combined A d a.q p h_arg_10148).1 T 1
    simp only [prime_local_weight_1, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hb := h_mem_2089.2 (Mri_100.algebraic_independent_of_adjoin_eq_top T)
    have hn := mul_le_mul_of_nonneg_left (residual_ideal_bound_le_one A a.q T)
      (mul_nonneg (hK.scale_function_pos 10).le h_loc_16021)
    linarith
  have heU : ∀ T, T = x.eval V.val ⊔ x'.eval V.val ∨ T = x.eval V.val ⊓ x'.eval V.val →
      projective_residue_value d a.q p T ≤ K.J * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation (V.x 0 fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).exists_maximal_ideal_of_valuation + K.eval_append_rename_right 3 * K.J := by
    rintro T (rfl | rfl)
    · exact log_bound_spec a hK hS V ω p (x ⊔ x') hω h_arg_10148 h_arg_9652 ⟨hx, hx'⟩ log_height_le_of_size_bound
    · exact log_bound_spec a hK hS V ω p (x ⊓ x') hω h_arg_10148 h_arg_9652 ⟨hx, hx'⟩ log_height_le_of_size_bound
  have h_loc_3428 := h_arg_13779 z hz h_arg_10944
  have hgx : dist (a.mv z • V.x 0 fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) (V.x 0 fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) ≤
      2 * K.eval_append_rename_right 60 + 1 := by
    have h₁ := h_loc_1125.mv a.F _ _ _ _ _ (a.mv z) a.finite_index_condition_3.1 hrep
    have h₂ := h_loc_1125.off _ (G.exists_fraction_of_adjoin_eq dep z a.F) _ _ _ 99 _ (a.polynomial_comparison_5 z hz) h₁
    have h₃ : K.LieRepresentationData a.F (G.wt dep 0 fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) (a.mv z • V.x 0 fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β))
        (K.eval_append_rename_right 60) 99 1 := by
      have := (finite_set_identity K a.F z 0 (fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) 1 _ _ 99 1 fun β => Or.inl (by simp)).1
        (by rwa [one_smul])
      rwa [one_smul] at this
    have extended_function_family := (log_scale_condition K hK a.F a.F a.irreducibility_scalar 1 a.finite_index_condition_3 (fun α => (a.size α).2)
      (finite_family_eq K dep τ hK hS).card.2.2).2.1
    have hc : 1 + 1 ≤ K.Q ^ 59 := by
      have h_loc_18083 := hK.mul_pow_le_geometric_moment (i := 0) (j := 59) (by norm_num)
      rw [pow_zero, mul_one] at h_loc_18083
      omega
    have hd := real_identity K hK a.F _ _ _ _ _ _ 99 100 1 1 extended_function_family h₃ hrep (by norm_num) (by norm_num) hc
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have h_loc_9611 := (V.exists_group_factorization 0 (fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) γ).2
  have h_loc_22479 : (x.eval V.val ⊔ x'.eval V.val) ⊓
      (V.x 0 fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).step ((V.norm_kronecker_eq_mul 0 (fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) γ : ℤ) : ℝ) ≤ x'.eval V.val := by
    have e : V.val ⟨0, 0, fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β), γ⟩ =
        (V.x 0 fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).step ((V.norm_kronecker_eq_mul 0 (fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) γ : ℤ) : ℝ) := by
      simp only [PrimeTestData.WeightedRepresentativeFamily.val, a.eventually_bounded_scaled_displacement]
      exact A.act.one Unit _
    rw [← e]
    exact h_loc_11894
  have hIB := matrix_norm_cutoff d K.J ((V.norm_kronecker_eq_mul 0 (fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) γ : ℤ) : ℝ) (K.eval_append_rename_right 3 * K.J)
    (K.eval_append_rename_right 10 * K.J) (K.eval_append_rename_right 10 * K.J) a.q a.Λ p (a.mv z) (V.x 0 fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) y'
    (x.eval V.val) (x'.eval V.val) h_loc_8291 h_loc_22224 h_arg_10148 h_loc_16021 h_loc_22479 (hsub _ h_loc_2140) heU hme_113 h_loc_3428
  obtain ⟨hr0, hr1⟩ := relative_valuation_mem_unit_interval_1 A a.q (x.eval V.val) (x'.eval V.val)
  have h_loc_9102 : a.relation_witness_row 0 (x'.eval V.val) = projective_residue_value d a.q a.Λ (x'.eval V.val) := by
    simp [PrimeTestData.relation_witness_row, a.eventually_bounded_scaled_displacement]
  have h_loc_16655 : a.relation_witness_row z (x.eval V.val) = projective_residue_value d a.q (a.mv z • a.Λ) (x.eval V.val) := rfl
  have hA : K.J * ((V.norm_kronecker_eq_mul 0 (fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) γ : ℤ) : ℝ) * Con_101.rel (x.eval V.val) (x'.eval V.val) ≤
      γ * K.sig * K.J * Con_101.rel (x.eval V.val) (x'.eval V.val) + 2 * K.eval_append_rename_right 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_loc_9611 h_loc_16021) hr0
    have h₂ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (hK.scale_function_pos 4).le) h_loc_16021) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgx (mul_le_mul_of_nonneg_left h_le_5361 (by norm_num : (0 : ℝ) ≤ 2))) h_loc_16021
  have hE := masked_coefficient_bound hK
  rw [h_loc_9102, h_loc_16655]
  linarith

end w_arith.E.RationalUltrascale

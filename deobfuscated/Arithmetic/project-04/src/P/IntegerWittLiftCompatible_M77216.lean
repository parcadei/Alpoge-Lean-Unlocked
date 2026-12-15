import P.MeasureBoundOfPrimeDecomposition_M57609
import P.FilteredSpanBound_M60705

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (preserves_product_and_polynomial HomogeneousEliminationData ModularDivisibilityData transform_germ_unique exists_field_extension_of_integral exists_bounded_eliminant_of_invariant_family matrix_list_prod_bound list_prod_bound_map)
open Ari_102.Pri_101.PolynomialElimination_2 (RelationTerm Pol_101 uniform_projective_property integer_witt_lift weight_filtration_1 weight_filtration weight_filtration_submodule coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ev mem_iff_support_weight_le mem_weighted_submodule_iff_support mem_weight_submodule_iff)

section Spaces
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem weight_filtration_le_of_lt {ω : ι → ℝ} {γ γ' : ℝ} (h : γ < γ') :
    weight_filtration_1 p dep (preserves_product_and_polynomial p) ω γ ≤ weight_filtration p dep (preserves_product_and_polynomial p) ω γ' :=
  fun _ hQ => mem_weighted_submodule_iff_support.2 fun a ha => lt_of_le_of_lt (mem_iff_support_weight_le.1 hQ a ha) h

private theorem weight_filtration_mono_11 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_filtration p dep (preserves_product_and_polynomial p) ω γ ≤ weight_filtration p dep (preserves_product_and_polynomial p) ω γ' :=
  fun _ hQ => mem_weighted_submodule_iff_support.2 fun a ha => lt_of_lt_of_le (mem_weighted_submodule_iff_support.1 hQ a ha) h

private theorem weight_filtration_submodule_antitone {y : Pri_101.PolynomialElimination_2.WittCoordinateLift p ι (preserves_product_and_polynomial p)} {ω : ι → ℝ} {θ θ' : ℝ}
    (h : θ' ≤ θ) :
    weight_filtration_submodule dep (preserves_product_and_polynomial p) y ω θ ≤ weight_filtration_submodule dep (preserves_product_and_polynomial p) y ω θ' :=
  fun _ hQ => mem_weight_submodule_iff.2 fun a ha => lt_of_le_of_lt h (mem_weight_submodule_iff.1 hQ a ha)

private theorem integer_witt_lift_compatible {n : ℕ} (h_linIndep_45 : ∀ l, dep l ≤ n) (z : ι → ℤ) :
    ev (preserves_product_and_polynomial p) dep (integer_witt_lift p (preserves_product_and_polynomial p) fun l => (((z l : ZMod (p ^ n))).val : ℤ)) =
      ev (preserves_product_and_polynomial p) dep (integer_witt_lift p (preserves_product_and_polynomial p) z) :=
  Pri_101.PolynomialElimination_2.ev_eq_of_truncate_eq fun l =>
    Pri_101.PolynomialElimination_2.witt_lift_truncate_congr (G.PrimeResidueFields.zmod_val_mod_eq_of_le (h_linIndep_45 l) _)

private theorem observable_inf_bound [DecidableEq ι] (N N' : ℝ) :
    ∀ x : BoundedLatticePairs (SevenIndexConstraint ι (ι → ℤ)), weighted_lattice_constraint p dep N N' x ≤ weight_filtration p dep (preserves_product_and_polynomial p) 1 N'
  | .atom (.t _ _ _) => inf_le_right
  | .atom (.c _ _) => inf_le_right
  | .sup x _ => inf_le_left.trans (observable_inf_bound N N' x)
  | .inf x y => sup_le (observable_inf_bound N N' x) (observable_inf_bound N N' y)
end Spaces

section CMFieldProperties_1
variable {ι : Type}

private theorem map_perturb_lattice_pairs {V V' : Type} (e : ℝ) (g : V → V') (w : V) (ws : List V)
    (T : Finset ι) (c : ℝ) :
    ((seven_index_lattice_pairs w ws T c).map (perturb_constraint e)).map (G.map_weierstrass_point g) =
      seven_index_lattice_pairs (g w) (ws.map g) T ((1 - e) * c - e) := by
  induction ws with
  | nil => rfl
  | cons v ws ih =>
    simp only [seven_index_lattice_pairs, BoundedLatticePairs.fold_lattice_pairs, List.map_cons, List.foldr_cons] at ih ⊢
    exact congrArg (BoundedLatticePairs.sup _) ih

private theorem box_parametrization_map_perturb {V : Type} (e : ℝ) (g : V → ι → ℤ) {k : ℕ} {K : BoundedLatticePairs (SevenIndexConstraint ι V)}
    (hK : K.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k)) : ((K.map (perturb_constraint e)).map (G.map_weierstrass_point g)).box_parametrization_principle BoundedAdjointLattice := by
  have h : (K.map (perturb_constraint e)).box_parametrization_principle fun a => BoundedAdjointLattice (G.map_weierstrass_point g a) :=
    BoundedLatticePairs.box_parametrization_principle.is_homogeneous_bind_bihomogeneous (fun a ha => by
      cases a with
      | t z T θ => exact ha.1
      | c ω γ => exact ha.1) hK
  exact BoundedLatticePairs.box_parametrization_principle.is_homogeneous_bind_bihomogeneous (fun _ ha => ha) h
end CMFieldProperties_1

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ : ℝ}
  {X : G.NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)}

private theorem scaled_elimination_criterion (d : ModularDivisibilityData ζ κ (transform_germ_unique dep) X) (Y : CompatibleThresholdExtension p W.M (transform_germ_unique dep) κ)
    (hY : Y.toTranslatedThresholdFamily = d.exists_iterate_stable_prime_subset) {s : RationalUltrascale} {P : HomogeneousEliminationData} {σ : ℝ} (eva_108 : Nonempty (G.FilteredNilpotentGenerators dep))
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {V : Type} (y : V → ι → ℤ)
    (x : BoundedLatticePairs (SevenIndexConstraint ι V)) :
    G.residue_weighted_subobject s ζ X σ y x =
      (x.map (G.map_weierstrass_point fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))).eval (thr_101 Y.toTranslatedThresholdFamily P) := by
  unfold G.residue_weighted_subobject
  rw [BoundedLatticePairs.eval_bind_2, BoundedLatticePairs.ring_expr_eval_map, hY]
  congr 1
  funext a
  cases a with
  | t z T θ => exact G.prime_residue_principles.eva_107 d eva_108 hA hN hΔ _ T θ
  | c ω γ => exact G.prime_residue_principles.eval_weighted_constraint d eva_108 hA hN hΔ ω γ
end Prime

theorem prime_power_bound_of_measure_conditions : prime_power_bound_of_measure_uniformity := by
  intro scale exists_iterate_stable_prime_subset eventually_filtration_succ_eq cells upper lower unit prime_indexed_submodule_theorem bound ι _ _ dep n c E eva_108 h_linIndep_45 hc hE
  obtain ⟨analytic_germ_condition_holds, parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_18941, h_ne_zero_193⟩ := bound ι dep n c E (local_log_prime_level_bound (c * n))
    (Fintype.card (RelationTerm dep)) (prime_power_bound_1 c n E) eva_108 h_linIndep_45 hc hE rfl rfl rfl
  set b : ℝ := (Fintype.card (RelationTerm dep) : ℝ) with hb
  set a : ℝ := (local_log_prime_level_bound (c * n) : ℝ) with ha
  set F : ℝ := (prime_power_bound_1 c n E : ℝ) with hF
  have h_loc_5829 : Nonempty (G.FilteredNilpotentGenerators dep) := ⟨⟨(eva_108.some, 0), (h_linIndep_45 eva_108.some).1⟩⟩
  have hb1 : 1 ≤ Fintype.card (RelationTerm dep) := Fintype.card_pos_iff.2 h_loc_5829
  have h_loc_12395 : (1 : ℝ) ≤ b := by rw [hb]; exact_mod_cast hb1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (h_linIndep_45 eva_108.some).1.trans_le (h_linIndep_45 eva_108.some).2
  have submodule_criterion_eq : (4 : ℝ) ≤ E := by exact_mod_cast hE
  set e : ℝ := 1 / (E : ℝ) with he
  have he0 : 0 < e := by positivity
  have h_lt_1240 : e ≤ 1 / 4 := by rw [he]; exact one_div_le_one_div_of_le (by norm_num) submodule_criterion_eq
  have h_loc_18923 : (E : ℝ) = 1 / e := by rw [he, one_div_one_div]
  have hna : 0 < (n : ℝ) * a := by positivity
  let s : RationalUltrascale := ⟨n * a, e / (2 * b), hna, by positivity⟩
  have hsN : s.N = e / (2 * b) / (n * a) := rfl
  have h_mem_2364 : b ≤ b ^ 3 := le_self_pow₀ h_loc_12395 (by norm_num)
  have h_le_1640 : 3 ≤ (n : ℝ) * a := by nlinarith only [hn1, analytic_germ_condition_holds]
  have double_block_equiv_1 : (E : ℝ) ≤ (E : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have h_le_6624 : 0 ≤ b ^ 3 * ((n : ℝ) * a) * (E : ℝ) := by positivity
  have h_le_4484 : 5 * b ≤ F := by
    have h_lt_382 : (16 : ℝ) ≤ (E : ℝ) ^ 2 := by nlinarith only [submodule_criterion_eq]
    have h1 := mul_le_mul h_le_1640 h_lt_382 (by norm_num) hna.le
    have hx := mul_le_mul h_mem_2364 h1 (by norm_num) (by positivity)
    linarith only [hx, h_ne_zero_193, h_loc_12395]
  have dimension_eq : 1 ≤ F := by linarith
  have h_le_3536 : 2 * b * (n * a) ≤ F * e := by
    rw [he, mul_one_div, le_div_iff₀ (by positivity)]
    have h_loc_16184 :=
      mul_le_mul_of_nonneg_left (mul_le_mul h_mem_2364 double_block_equiv_1 (by positivity) (by positivity)) hna.le
    have h0 : 0 ≤ (n : ℝ) * a * (b * E) := by positivity
    linarith only [h_loc_16184, h0, h_ne_zero_193]
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · change (n : ℝ) * a ≤ F
    linarith only [h_le_3536, mul_nonneg hna.le (by linarith : 0 ≤ 2 * b - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ F) (by linarith : 0 ≤ 1 - e)]
  · change e / (2 * b) ≤ 1
    rw [div_le_one (by positivity)]
    linarith
  · change e / (2 * b) / (n * a) ≤ 1
    rw [div_le_one hna, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul h_le_1640 h_loc_12395 zero_le_one hna.le, h_lt_1240]
  · change 1 ≤ F * (e / (2 * b) / (n * a))
    rw [← mul_div_assoc, ← mul_div_assoc, div_div, le_div_iff₀ (by positivity)]
    linarith
  intro p _ _ W ζ σ X V y k hk ex eventually_norm_sub_fderiv_le_second_variable hσ hp
  have hσ' : ((k : ℝ) + 1) * F ^ 2 ≤ σ := by rw [hF]; exact_mod_cast hσ
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_loc_48 : (k : ℝ) * F * F ≤ σ := by linarith only [hσ', sq_nonneg F]
  have h_mem_1663 : F ≤ k * F * F := by
    have := mul_le_mul val_151 (le_mul_of_one_le_left (by linarith) dimension_eq : F ≤ F * F) (by linarith)
      (by linarith)
    linarith only [this]
  have h_le_8113 : 5 ≤ σ := by linarith only [h_mem_1663, h_loc_48, h_le_4484, h_loc_12395]
  have h_le_6533 : 0 < σ := by linarith
  have h_loc_16619 : 320 * b ^ 3 * n * a / e ^ 2 ≤ σ := by
    have intertwine_transformed_operator : e ^ 2 = 1 / (E : ℝ) ^ 2 := by rw [he, div_pow, one_pow]
    rw [intertwine_transformed_operator, div_div_eq_mul_div, div_one]
    linarith only [h_ne_zero_193, h_mem_1663, h_loc_48]
  have sizes : CommonModulusApproximation_1 (Fintype.card (RelationTerm dep)) n a e σ :=
    ⟨hb1, (h_linIndep_45 eva_108.some).1.trans_le (h_linIndep_45 eva_108.some).2, ⟨he0, h_lt_1240⟩, ⟨analytic_germ_condition_holds, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩, h_loc_16619⟩
  set P := idempotent_glue_mul (Fintype.card (RelationTerm dep)) n a e σ with hP
  obtain ⟨h80, -, -, -, -, -, -, h_loc_11894⟩ := scale _ n a e σ P sizes rfl
  have h_loc_7125 : (125 : ℝ) ≤ p := by
    have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) h_le_8113 3
    norm_num at h5
    linarith only [h5, hp]
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at h_loc_7125
  have h_le_739 : ∀ l, dep l ≤ n := fun l => (h_linIndep_45 l).2
  have lt : ∀ β : RelationTerm dep, transform_germ_unique dep β < n := fun β => lt_of_lt_of_le β.2 (h_linIndep_45 β.1.1).2
  obtain ⟨block_diagonal_adjoint⟩ := ex.blocks (transform_germ_unique dep) X lt eventually_norm_sub_fderiv_le_second_variable
  let d : ModularDivisibilityData ζ (σ ^ 2) (transform_germ_unique dep) X := ⟨ex, lt, eventually_norm_sub_fderiv_le_second_variable, block_diagonal_adjoint⟩
  obtain ⟨Y, hY⟩ := exists_iterate_stable_prime_subset p W n ζ (σ ^ 2) (RelationTerm dep) (transform_germ_unique dep) X d
  obtain ⟨bounded_weighted_family_estimate, h_loc_8932⟩ := d.eventually_nonempty_witt_unit_family hp2
  obtain ⟨D, ⟨wd⟩, hD⟩ :=
    (h_loc_8932.and (eventually_filtration_succ_eq p (RelationTerm dep) (transform_germ_unique dep) W.M (σ ^ 2) Y.toTranslatedThresholdFamily P bounded_weighted_family_estimate (1 / (4 * σ))
      (by positivity))).exists
  obtain ⟨M⟩ := hD (by rw [hY]; exact wd)
  obtain ⟨π, component_mul_projection_apply, hdist, hcell⟩ := cells p ι dep
  have h_le_3125 : 0 ≤ P.R + P.Δ := by
    have hR : P.R = σ ^ 2 := rfl
    rw [hR]
    linarith only [sq_nonneg σ, h80, h_loc_12395]
  obtain ⟨Z⟩ := hcell W.M (σ ^ 2) Y.toTranslatedThresholdFamily P D (1 / (4 * σ)) h_le_3125 (h_loc_11894.trans_le hp) M
  let S : PrimeDepthApproximation p dep n a e σ := ⟨h_linIndep_45, sizes, hp, W.M, Y, component_mul_projection_apply, ⟨π, hdist⟩, Z⟩
  have h_loc_6093 : P.A = s.A * σ := rfl
  have hPN : P.N = s.N * σ := rfl
  have h_loc_10157 : P.Δ = s.ε * P.N := rfl
  have h_lt_538 : 0 < P.N := by rw [hPN]; exact mul_pos s.period_index_pos h_le_6533
  have exi_115 := scaled_elimination_criterion d Y hY h_loc_5829 h_loc_6093 hPN h_loc_10157 y
  have hF0 : 0 ≤ F := by linarith
  refine ⟨fun _ _ => mul_nonneg hF0 (Con_101.rel_nonneg _ _), fun _ _ _ => ?_,
    fun _ _ _ => ?_, ?_, ?_⟩
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (Con_101.rel_triangle_1 _ _ _) hF0
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (Con_101.rel_inf_le_add_1 _ _ _) hF0
  · intro z w ws T T' a' c' hT hTT' hyp
    rw [exi_115, exi_115, map_perturb_lattice_pairs]
    have key := upper p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ))
      (fun l => (((y w l : ZMod (p ^ n))).val : ℤ))
      (ws.map fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
      T T' ((1 - e) * (c' - a') - e) ((1 - e) * a' - e) hT hTT' (fun Q hQ wed_100 => ?_)
    · rw [show (1 - e) * (c' - a') - e + ((1 - e) * a' - e) + e = (1 - e) * c' - e by ring] at key
      calc F * Con_101.rel _ _ ≤ F * (5 * b / σ) := mul_le_mul_of_nonneg_left key hF0
        _ ≤ 1 / k := by
          rw [mul_div_assoc', div_le_div_iff₀ h_le_6533 (by positivity)]
          have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_4484 hF0)
            (by linarith : (0 : ℝ) ≤ k)
          linarith only [h5, h_loc_48]
    · have hQ' : Q ∈ weight_filtration p dep (preserves_product_and_polynomial p) 1 ((1 + 3 * e) * ((1 - e) * (s.N * σ))) := by
        refine weight_filtration_mono_11 ?_ hQ
        rw [← hPN]
        linarith only [mul_nonneg (mul_nonneg he0.le h_lt_538.le) (by linarith : 0 ≤ 1 - 3 * e)]
      have h0 := hyp Q hQ' fun v hv' => by
        refine weight_filtration_submodule_antitone (θ := ((1 - e) * (c' - a') - e) * P.N) ?_ ?_
        · rw [← hPN]
          linarith only [mul_nonneg (mul_nonneg he0.le h_lt_538.le) (by linarith : 0 ≤ 1 - 2 * e)]
        · rw [G.prime_residue_principles.elimination_submodule_eq h_le_739]
          refine wed_100 _ ?_
          rcases List.mem_cons.1 hv' with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)
      rw [← integer_witt_lift_compatible h_le_739] at h0
      exact h0
  · intro z T a' K Q hT ha' hK hwK hQ hA
    rw [exi_115, exi_115]
    have hx : e ≤ (1 - e) * a' - e := by
      linarith only [mul_nonneg (by linarith : 0 ≤ 1 - e) (by linarith : 0 ≤ a' - 3 * e),
        mul_nonneg he0.le (by linarith : 0 ≤ 1 - 3 * e)]
    have key := lower p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) T
      ((1 - e) * a' - e)
      ((K.map (perturb_constraint e)).map (G.map_weierstrass_point fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))) hT hx
      (box_parametrization_map_perturb e _ hK) (fun G' hG' => ?_)
    · set K' := (K.map (perturb_constraint e)).map (G.map_weierstrass_point fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
        with hK'
      have hw : (matrix_list_prod_bound K' : ℝ) ≤ k := by
        rw [hK', list_prod_bound_map, list_prod_bound_map]
        exact_mod_cast hwK
      have hlo_101 : F * ((matrix_list_prod_bound K' + 1) * (5 * b / σ)) ≤ 1 := by
        rw [← mul_div_assoc, mul_div_assoc', div_le_one h_le_6533]
        have h1 : ((matrix_list_prod_bound K' : ℝ) + 1) * (5 * b) ≤ ((k : ℝ) + 1) * F :=
          mul_le_mul (by linarith) h_le_4484 (by positivity) (by positivity)
        linarith only [mul_le_mul_of_nonneg_left h1 hF0, hσ']
      calc (1 : ℝ) ≤ F * weighted_depth_bound dep n a e - F * ((matrix_list_prod_bound K' + 1) * (5 * b / σ)) := by linarith
        _ = F * (weighted_depth_bound dep n a e - (matrix_list_prod_bound K' + 1) * (5 * b / σ)) := by ring
        _ ≤ F * Con_101.rel _ _ := mul_le_mul_of_nonneg_left key hF0
    · have hQ' :
          ev (preserves_product_and_polynomial p) dep (integer_witt_lift p (preserves_product_and_polynomial p) fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) Q ≠ 0 := by
        rw [integer_witt_lift_compatible h_le_739]
        exact hQ
      obtain ⟨H, hH, hGH⟩ := unit p ι dep _ Q G' (2 * e * P.N) hQ'
      obtain ⟨h, hmem⟩ := hA H (weight_filtration_le_of_lt (by
        rw [← hPN]
        linarith only [mul_pos (mul_pos he0 h_lt_538) (show 0 < 1 - 3 * e by linarith)]) hH)
      have hFH := prime_indexed_submodule_theorem p ι V dep (s.N * σ) e y
        (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) K
        (fun v l => (G.PrimeResidueFields.zmod_val_mod_eq_of_le (h_linIndep_45 l).2 _).symm) ⟨Q * H, h⟩ hmem
      rw [show G' = Q * H + (G' - Q * H) by ring]
      exact Submodule.add_mem_sup hFH ⟨hGH, Submodule.sub_mem _ hG' (observable_inf_bound _ _ _ hFH)⟩

end w_arith.PrimeSumEstimates

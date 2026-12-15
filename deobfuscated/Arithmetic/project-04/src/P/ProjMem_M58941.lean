import Mathlib
import P.PeriodCurveEqMarkedCurve_M98554
import P.SmallRangeSequence_M45041

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassCoordinates

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z

noncomputable section

def coordinate_subspace_equiv (J : Finset (Fin 4)) : coordinate_subspace J ≃ₗ[ℂ] (J → ℂ) where
  toFun v := fun i => (v : Fin 4 → ℂ) i
  invFun g := ⟨fun i => if h : i ∈ J then g ⟨i, h⟩ else 0, fun i hi => dif_neg hi⟩
  map_add' v w := rfl
  map_smul' c v := rfl
  left_inv v := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · simp [hi]
    · simp [hi, v.2 i hi]
  right_inv g := by
    funext i
    simp [i.2]

theorem coordinate_subspace_finrank (J : Finset (Fin 4)) : Module.finrank ℂ (coordinate_subspace J) = J.card := by
  rw [(coordinate_subspace_equiv J).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem exists_coordinate_subspace_family (J : Finset (Fin 4)) (P : Submodule ℂ (Fin 4 → ℂ)) (hP : P ≤ coordinate_subspace J) :
    ∃ u : Fin J.card → Fin 4 → ℂ, Module.finrank ℂ P ≤ J.card ∧ LinearIndependent ℂ u ∧
      (∀ j, u j ∈ coordinate_subspace J) ∧ ∀ j : Fin J.card, (j : ℕ) < Module.finrank ℂ P → u j ∈ P := by
  set P' : Submodule ℂ (coordinate_subspace J) := P.comap (coordinate_subspace J).subtype with hP'
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P'
  have ha : Module.finrank ℂ P' = Module.finrank ℂ P :=
    (Submodule.comapSubtypeEquivOfLe hP).finrank_eq
  let transform_root_certificate := Module.finBasis ℂ P'
  let bQ := Module.finBasis ℂ Q
  let B := (transform_root_certificate.prod bQ).map (Submodule.prodEquivOfIsCompl P' Q hQ)
  have hab : Module.finrank ℂ P' + Module.finrank ℂ Q = J.card := by
    rw [← coordinate_subspace_finrank J, Module.finrank_eq_card_basis B]
    simp
  let B' := B.reindex (finSumFinEquiv.trans (finCongr hab))
  refine ⟨fun j => ((B' j : coordinate_subspace J) : Fin 4 → ℂ), ?_, ?_, fun j => (B' j).2, ?_⟩
  · rw [← ha, ← hab]
    exact Nat.le_add_right _ _
  · exact B'.linearIndependent.map' (coordinate_subspace J).subtype (Submodule.ker_subtype _)
  · intro j hj
    rw [← ha] at hj
    have hj' : (finSumFinEquiv.trans (finCongr hab)).symm j = Sum.inl ⟨j, hj⟩ := by
      rw [Equiv.symm_apply_eq]
      ext
      simp
    have hmem : (B' j : coordinate_subspace J) ∈ P' := by
      simp only [B', Module.Basis.reindex_apply, hj', B, Module.Basis.map_apply, Module.Basis.prod_apply,
        Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, Submodule.coe_prodEquivOfIsCompl',
        Submodule.coe_zero, add_zero]
      exact (transform_root_certificate ⟨j, hj⟩).2
    exact hmem

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassCoordinates

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassCoordinates

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z

theorem map_projection_le_coordinate_subspace {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (coordinate_subspace J) V)
    (W : Submodule ℂ (Fin 4 → ℂ)) : W.map (proj h) ≤ coordinate_subspace J := by
  rintro _ ⟨w, -, rfl⟩
  exact (Submodule.projectionOnto (coordinate_subspace J) V h w).2

theorem proj_mem {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (coordinate_subspace J) V)
    (w : Fin 4 → ℂ) : proj h w ∈ coordinate_subspace J :=
  (Submodule.projectionOnto (coordinate_subspace J) V h w).2

theorem relation_ideal_le_eval_ker (h_arg_6239 : polynomial_differentiation_property_1) {l : ℂ} (Λ : PeriodPairCorrespondence l) :
    derivation_commutator_identity Λ ≤ RingHom.ker (MvPolynomial.aeval Λ.ad_sq_sub_two_i_smul_ad_eq_zero) := by
  intro b hb
  rw [RingHom.mem_ker]
  exact h_arg_6239 l Λ _ (half_constants_admissible Λ) b hb

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassCoordinates

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open residue_matrix_condition_6.WeierstrassPolynomials_1.Z residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassCoordinates

theorem weierstrass_substitution_bound : residue_matrix_condition_6.WeierstrassPolynomials_1.Z.polynomial_extension_bound := by
  intro h_arg_9621 h_arg_6239 h_arg_857 h_arg_10072 h_arg_5974 h_arg_4056 h_arg_3610 h_arg_7250 h_le_6563 h_lt_1105 hinj log_height_add_le_of_finrank_le h_loc_462 l Λ D T hT F hF exists_weighted_homogeneous_monic_relation h_mem_816 hβ
  obtain ⟨r, -, p, hp, hIp, hpq, e, he, c, normalized_weight_parameter_eq⟩ :=
    h_arg_9621 (fun r => polynomial_level_ideal Λ F (r * ((144 * D) ^ 2 + 1))) (RingHom.ker (MvPolynomial.aeval Λ.ad_sq_sub_two_i_smul_ad_eq_zero))
      (RingHom.ker_isPrime _)
      (fun r _ => polynomial_level_ideal_mono Λ F (Nat.mul_le_mul_right _ (Nat.le_succ r)))
      (by
        refine sup_le (relation_ideal_le_eval_ker h_arg_6239 Λ) ?_
        rw [Ideal.span_le]
        rintro b ⟨κ, hκ, rfl⟩
        exact RingHom.mem_ker.mpr (h_mem_816 κ (hκ.trans_lt hT)))
  have h_le_8767 : polynomial_level_ideal Λ F (r * ((144 * D) ^ 2 + 1)) ≤ p :=
    (polynomial_level_ideal_mono Λ F (Nat.mul_le_mul_right _ (Nat.le_succ r))).trans hIp
  have h_le_2740 : derivation_commutator_identity Λ ≤ p := le_sup_left.trans h_le_8767
  have h_loc_15404 : weierstrass_coordinate_hom F ∈ p :=
    hIp (Ideal.mem_sup_right (Ideal.subset_span ⟨fun _ => 0, by simp, rfl⟩))
  have eva_108 : (integral_matrix_candidates Λ p).Nonempty :=
    ⟨fun i => Λ.weierstrass_constants i / 2, half_constants_admissible Λ, fun b hb => RingHom.mem_ker.mp (hpq hb)⟩
  refine h_lt_1105 l Λ D (Stab Λ p) (h_arg_857 l Λ p F hF h_loc_15404 eva_108) hβ ?_
  intro J h Γ hΓ hdist
  obtain ⟨p1, hgen⟩ := h_arg_4056 l Λ p hp J Γ
  obtain ⟨u, h_loc_19032, h_linIndep_25, h_arg_7735, h_arg_606⟩ := exists_coordinate_subspace_family J _ (map_projection_le_coordinate_subspace h Λ.adic_unit_subgroup)
  have h_mem_2483 : ∀ γ ∈ Γ, γ ∈ coordinate_subspace J := by
    intro γ hγ
    obtain ⟨la, -, rfl⟩ := hΓ γ hγ
    exact proj_mem h la
  refine h_le_6563 hinj l Λ D ((144 * D) ^ 2 + 1) c (sig Λ h) J u Γ p1
    (generated_degree_set Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1) (Nat.le_add_left _ _) rfl h_loc_19032 h_arg_7735 h_linIndep_25
    h_mem_2483 hdist hgen.1 (fun γ hγ i hi => (hgen.2 i hi).1 γ hγ)
    (h_arg_10072 l Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1 exists_weighted_homogeneous_monic_relation) ?_
  intro γ hγ
  rw [h_arg_5974 log_height_add_le_of_finrank_le l Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1 u exists_weighted_homogeneous_monic_relation h_arg_7735 h_mem_2483 hgen γ hγ]
  exact ⟨fun f hf => h_arg_3610 l Λ F ((144 * D) ^ 2 + 1) r p J h Γ p1 u hIp h_arg_606 hΓ γ hγ f hf,
    fun k => h_arg_7250 h_loc_462 hinj l Λ F (r * ((144 * D) ^ 2 + 1)) c p e J h Γ p1 u hp h_le_2740 h_le_8767 he normalized_weight_parameter_eq
      eva_108 rfl h_arg_7735 h_linIndep_25 hΓ hgen γ hγ k⟩

end residue_matrix_condition_6.WeierstrassPolynomials_1

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassCoordinates

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.U

theorem shifted_weierstrass_point_nonsingular (L : PeriodPair) (c z : ℂ) (h : point_of_period_pair L c (period_weierstrass_curve L c) z ≠ 0) :
    z ∉ L.lattice ∧ (period_weierstrass_curve L c).toAffine.Nonsingular (shifted_weierstrass_value L c z) (period_pair_function L z) := by
  by_contra hc
  apply h
  simp only [point_of_period_pair, dif_neg hc]

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassCoordinates

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open residue_matrix_condition_6.WeierstrassPolynomials_1.U residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassCoordinates WeierstrassCurve.Affine

theorem weierstrass_expansion_bound (h : zeta_curve_condition) : residue_matrix_condition_6.WeierstrassPolynomials_1.Z.small_range_polynomial_system_hypothesis := h

theorem weierstrass_polynomial_estimate (h : weierstrass_p_surjectivity_outside_lattice) : residue_matrix_condition_6.WeierstrassPolynomials_1.Z.period_growth_condition := by
  intro L x y hxy
  obtain ⟨z, hz, hx⟩ := h L x
  have hsq := L.derivWeierstrassP_sq z hz
  rw [hx] at hsq
  have hfac : (PeriodPair.derivWeierstrassP L z - y) * (PeriodPair.derivWeierstrassP L z + y) = 0 := by
    linear_combination hsq - hxy
  rcases mul_eq_zero.mp hfac with h1 | h1
  · exact ⟨z, hz, hx, by linear_combination h1⟩
  · refine ⟨-z, by simpa using hz, by rw [L.weierstrassP_neg, hx], ?_⟩
    rw [L.derivWeierstrassP_neg]
    linear_combination -h1

theorem weierstrass_evaluation_bound (h : matrix_inv_and_det_derivative_formulas) : residue_matrix_condition_6.WeierstrassPolynomials_1.Z.weierstrass_p_addition_formula := by
  intro L a b ha hb hab eva_108
  obtain ⟨h_loc_6181, exists_det_difference_representation, -⟩ := h L 0
  have key := h_loc_6181 a b
  have Ha := shifted_weierstrass_point_nonsingular L 0 a (fun h0 => ha ((exists_det_difference_representation a).mp h0))
  have finite_feature_condition := shifted_weierstrass_point_nonsingular L 0 b (fun h0 => hb ((exists_det_difference_representation b).mp h0))
  have Hab := shifted_weierstrass_point_nonsingular L 0 (a + b) (fun h0 => hab ((exists_det_difference_representation (a + b)).mp h0))
  have hx : shifted_weierstrass_value L 0 a ≠ shifted_weierstrass_value L 0 b := by simpa [shifted_weierstrass_value] using eva_108
  simp only [point_of_period_pair, dif_pos Ha, dif_pos finite_feature_condition, dif_pos Hab] at key
  rw [Point.add_of_X_ne hx] at key
  simp only [Point.some.injEq] at key
  have shifted_commutator_sandwich_eq_zero := key.1
  rw [slope_of_X_ne hx] at shifted_commutator_sandwich_eq_zero
  simp only [addX, shifted_weierstrass_value, period_pair_function, period_weierstrass_curve] at shifted_commutator_sandwich_eq_zero
  have hd : PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b ≠ 0 := sub_ne_zero.mpr eva_108
  simp only [zero_div, sub_zero, zero_mul, add_zero] at shifted_commutator_sandwich_eq_zero
  rw [shifted_commutator_sandwich_eq_zero]
  field_simp
  ring

end residue_matrix_condition_6.WeierstrassPolynomials_1

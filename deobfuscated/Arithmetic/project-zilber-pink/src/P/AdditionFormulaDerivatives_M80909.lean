import Mathlib
import P.ContainsSpecialLinear_M76433
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms

namespace AnalyticMatrixForms
variable {g : ℕ}

lemma matrix_inv_neg {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, nonsing_inv_mul _ h]
  · have h' : ¬ IsUnit (-A).det := by
      rw [det_neg]; intro hu; apply h
      rw [isUnit_iff_ne_zero] at hu ⊢; exact right_ne_zero_of_mul hu
    rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', neg_zero]

def transform_germ_bound (γ : GermExpressionBound g) : GermExpressionBound g :=
  ⟨-γ.1, by
    have h := γ.2
    rw [SymplecticGroup.mem_iff] at h ⊢
    simp only [transpose_neg, neg_mul, mul_neg, neg_neg]; exact h⟩

lemma cast_matrix_neg (A : upper_half_plane_relation g ℤ) : (-A).map (Int.cast : ℤ → ℂ) = -(A.map (Int.cast : ℤ → ℂ)) := by
  ext i j; simp

lemma den_neg_1 (A : upper_half_plane_relation g ℤ) (τ : WittCoordinateLift g) : den (-A) τ = -den A τ := by
  unfold den; rw [cast_matrix_neg]
  have h1 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₂₁ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ := by
    ext i j; rfl
  have h2 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₂₂ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₂₂ := by
    ext i j; rfl
  rw [h1, h2, neg_mul, neg_add]

lemma arithmetic_action_neg_1 (A : upper_half_plane_relation g ℤ) (τ : WittCoordinateLift g) : arithmeticAction_1 (-A) τ = arithmeticAction_1 A τ := by
  unfold arithmeticAction_1; rw [den_neg_1, matrix_inv_neg, cast_matrix_neg]
  have h1 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₁₁ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ := by
    ext i j; rfl
  have h2 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₁₂ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ := by
    ext i j; rfl
  rw [h1, h2, neg_mul, ← neg_add, neg_mul_neg]

lemma congruent_of_dvd {N d : ℕ} {A B : upper_half_plane_relation g ℤ} (h : congruent_at_prime N A B) (hd : d ∣ N) : congruent_at_prime d A B :=
  fun i j => (Int.natCast_dvd_natCast.2 hd).trans (h i j)

lemma shift (M : ℕ) (hM : 0 < M) (A : upper_half_plane_relation g ℤ) (hA : congruent_at_prime (2 * M ^ 2) A 1) (c : FiniteRelationWitnesses g M) :
    ∃ k : coordinate_linear_map_2 g → ℤ, A.map (Int.cast : ℤ → ℂ) *ᵥ (fun i => (((c i : ℕ) : ℤ) : ℂ) / M) =
      fun i => (((c i : ℕ) : ℤ) : ℂ) / M + 2 * M * k i := by
  choose q hq using hA
  have first_period_eq : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA' : ∀ i j, (A i j : ℂ) = (((1 : upper_half_plane_relation g ℤ) i j : ℤ) : ℂ) + 2 * (M : ℂ) ^ 2 * (q i j : ℂ) := by
    intro i j
    have h := hq i j
    rw [Matrix.sub_apply] at h
    have h' : A i j = (1 : upper_half_plane_relation g ℤ) i j + 2 * (M : ℤ) ^ 2 * q i j := by push_cast at h; linarith
    rw [h']; push_cast; ring
  refine ⟨fun i => ∑ j, q i j * ((c j : ℕ) : ℤ), ?_⟩
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, hA', add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j, (((1 : upper_half_plane_relation g ℤ) i j : ℤ) : ℂ) * ((((c j : ℕ) : ℤ) : ℂ) / M) = (((c i : ℕ) : ℤ) : ℂ) / M := by
    simp [Matrix.one_apply]
  rw [h1]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

end AnalyticMatrixForms

open AnalyticMatrixForms in
theorem common_theta_scalar_exists (analytic_matrix_condition_8 : equivariant_analytic_independence_condition) (coordinate_independence : analytic_independence_hypothesis) (family_independence_1 : lifted_coordinate_equivariance_up_to_scalar) {g M : ℕ} (hM : 0 < M) (h_ne_209 : 2 ∣ M)
    (γ : GermExpressionBound g) (hγ : congruent_at_prime (2 * M ^ 2) γ.1 1) (v : invariant_forms_submodule g) (wed_100 : v ∈ weight_submonoid g) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c : FiniteRelationWitnesses g M,
      period_point_functional (sym v) (fun i => ((c i : ℕ) : ℂ) / M) = κ * period_point_functional (sym (act_on_analytic_coordinates γ v)) (fun i => ((c i : ℕ) : ℂ) / M) ∧
      den γ.1 (sym v) *ᵥ lifted_complex_coordinate (sym v) (fun i => ((c i : ℕ) : ℂ) / M) =
        κ • lifted_complex_coordinate (sym (act_on_analytic_coordinates γ v)) (fun i => ((c i : ℕ) : ℂ) / M) := by
  have h4 : (4 : ℕ) ∣ 2 * M ^ 2 := by
    obtain ⟨k, rfl⟩ := h_ne_209; exact ⟨2 * k ^ 2, by ring⟩
  obtain ⟨κ, hκ, h⟩ := family_independence_1 g γ (congruent_of_dvd hγ h4) v wed_100
  refine ⟨κ, hκ, fun c => ?_⟩
  have hx : (fun i => ((c i : ℕ) : ℂ) / M) = fun i => (((c i : ℕ) : ℤ) : ℂ) / M := by
    funext i; simp
  obtain ⟨k, hk⟩ := shift M hM γ.1 hγ c
  obtain ⟨h1, h2⟩ := h (fun i => ((c i : ℕ) : ℂ) / M)
  obtain ⟨e1, e2⟩ := coordinate_independence g M (sym (act_on_analytic_coordinates γ v)) (fun i => ((c i : ℕ) : ℤ)) k hM
  have hs : integral_matrix_over_ring ℂ γ *ᵥ (fun i => ((c i : ℕ) : ℂ) / M) = fun i => (((c i : ℕ) : ℤ) : ℂ) / M + 2 * M * k i := by
    rw [hx]; exact hk
  rw [hs] at h1 h2
  rw [e1, ← hx] at h1
  rw [e2, ← hx] at h2
  exact ⟨h1, h2⟩

namespace AnalyticMatrixForms
variable {g : ℕ}

lemma exists_nonzero_det_of_span_top {ι : Type} (w : ι → Fin g → ℂ)
    (hw : Submodule.span ℂ (Set.range w) = ⊤) : ∃ y : Fin g → ι, (of fun j a => w (y a) j).det ≠ 0 := by
  obtain ⟨κ, a, -, commuting_matrix_polynomial_relation, hli⟩ := exists_linearIndependent' ℂ w
  rw [hw] at commuting_matrix_polynomial_relation
  let b := Module.Basis.mk hli commuting_matrix_polynomial_relation.ge
  let e : κ ≃ Fin g := b.indexEquiv (Pi.basisFun ℂ (Fin g))
  refine ⟨a ∘ e.symm, ?_⟩
  have h_linIndep_29 : LinearIndependent ℂ (fun i => w (a (e.symm i))) := hli.comp e.symm e.symm.injective
  have hu : IsUnit (of fun i => w (a (e.symm i))) := linearIndependent_rows_iff_isUnit.1 h_linIndep_29
  have h : (of fun j a' => w ((a ∘ e.symm) a') j) = (of fun i => w (a (e.symm i)))ᵀ := by ext; rfl
  rw [h, det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

lemma span_top_or_exists_orthogonal {ι : Type} (w : ι → Fin g → ℂ) :
    Submodule.span ℂ (Set.range w) = ⊤ ∨ ∃ ξ : Fin g → ℂ, ξ ≠ 0 ∧ ∀ i, w i ⬝ᵥ ξ = 0 := by
  rcases eq_or_ne (Submodule.span ℂ (Set.range w)) ⊤ with h | h
  · exact Or.inl h
  · right
    obtain ⟨f, eq_zero_of_rat_mul_integral, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have hfx : ∀ x, f x = x ⬝ᵥ fun j => f fun k => if j = k then 1 else 0 := by
      intro x; rw [LinearMap.pi_apply_eq_sum_univ f x]; simp [dotProduct, smul_eq_mul]
    refine ⟨fun j => f fun k => if j = k then 1 else 0, ?_, fun i => ?_⟩
    · intro h0; apply eq_zero_of_rat_mul_integral
      refine LinearMap.ext fun x => ?_
      rw [hfx, h0, dotProduct_zero]; rfl
    · rw [← hfx]; exact hf (Submodule.subset_span ⟨i, rfl⟩)

lemma exists_real_period_decomposition (τ : WittCoordinateLift g) (hτ : τ ∈ exi_130 g) (ξ : Fin g → ℂ) :
    ∃ η₁ η₂ : Fin g → ℝ, ∀ j, ((η₁ j : ℝ) : ℂ) - (τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j = ξ j := by
  set Y := τ.map im
  set X := τ.map re
  have hY : IsUnit Y.det := isUnit_iff_ne_zero.2 hτ.2.det_pos.ne'
  set η₂ : Fin g → ℝ := -(Y⁻¹ *ᵥ fun j => (ξ j).im)
  have h_loc_7458 : Y *ᵥ η₂ = -(fun j => (ξ j).im) := by
    simp only [η₂, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hY, one_mulVec]
  refine ⟨fun j => (ξ j).re + (X *ᵥ η₂) j, η₂, fun j => ?_⟩
  have twisted_real_part_cosine_bound : ((τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j).re = (X *ᵥ η₂) j := by
    simp [mulVec, dotProduct, Complex.re_sum, X]
  have has_fderiv_at_im_of_has_deriv_at : ((τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j).im = (Y *ᵥ η₂) j := by
    simp [mulVec, dotProduct, Complex.im_sum, Y]
  apply Complex.ext
  · rw [sub_re, twisted_real_part_cosine_bound, ofReal_re]; ring
  · rw [sub_im, has_fderiv_at_im_of_has_deriv_at, h_loc_7458, ofReal_im]; simp

lemma symplectic_matrix_mul_vec {R : Type} [CommRing R] (u : Fin g ⊕ Fin g → R) :
    Matrix.J (Fin g) R *ᵥ u = Sum.elim (fun j => -u (.inr j)) (fun j => u (.inl j)) := by
  funext i
  cases i <;> simp [Matrix.J, mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type, Matrix.one_apply]

lemma complex_transform_eq_cast (τ : WittCoordinateLift g) (z : power_series_order_ideal g → ℝ) : complex_series_value τ z = period_point_functional τ (fun i => ((z i : ℝ) : ℂ)) := by
  unfold complex_series_value period_point_functional lattice_theta_summand
  dsimp only
  congr 1; funext n
  congr 1
  have hu : (fun j => ((n j : ℤ) : ℂ) + -((z (.inr j) : ℝ) : ℂ)) = fun j => ((n j : ℤ) : ℂ) - ((z (.inr j) : ℝ) : ℂ) := by
    funext j; ring
  rw [hu]
  have h2 : (fun j => -((z (.inr j) : ℝ) : ℂ)) ⬝ᵥ (fun j => ((z (.inl j) : ℝ) : ℂ)) =
      -((fun j => ((z (.inr j) : ℝ) : ℂ)) ⬝ᵥ (fun j => ((z (.inl j) : ℝ) : ℂ))) := by
    simp [dotProduct]
  rw [h2]; ring

end AnalyticMatrixForms

namespace AnalyticMatrixForms
variable {g : ℕ}

lemma theta_directional_derivative (analytic_matrix_condition_8 : equivariant_analytic_independence_condition) (M : ℕ) (v : invariant_forms_submodule g) (wed_100 : v ∈ weight_submonoid g) (c : FiniteRelationWitnesses g M) (η : power_series_order_ideal g → ℝ) :
    HasDerivAt (fun t : ℝ => exi_113 M (sym v) (0 + t • η) c)
      (-(2 * Real.pi * I) * ((fun i => ((η i : ℝ) : ℂ)) ⬝ᵥ J (Fin g) ℂ *ᵥ
        (fromRows (sym v) (1 : WittCoordinateLift g) *ᵥ lifted_complex_coordinate (sym v) (fun i => ((c i : ℕ) : ℂ) / M)))) 0 := by
  set τ := sym v
  set real_coordinates : power_series_order_ideal g → ℝ := fun i => ((c i : ℕ) : ℝ) / M with hxr
  set definable_exists_of_reindexing : coordinate_linear_map_2 g → ℂ := fun i => ((c i : ℕ) : ℂ) / M with hxc
  set lift_coordinate_factor : coordinate_linear_map_2 g → ℂ := fun i => ((η i : ℝ) : ℂ) with h_cont_70
  set a : ℝ := real_coordinates ⬝ᵥ J (Fin g) ℝ *ᵥ η with ha
  set K : ℂ := 2 * Real.pi * I * (-(a : ℂ) / 2) with hK
  obtain ⟨-, hv'⟩ := analytic_matrix_condition_8 g
  obtain ⟨hA, -, hD, -⟩ := hv' v wed_100 definable_exists_of_reindexing
  have hd : DifferentiableAt ℂ (period_point_functional τ) definable_exists_of_reindexing :=
    (hA.comp (analyticAt_const.prod analyticAt_id) : AnalyticAt ℂ (fun y => period_point_functional τ y) definable_exists_of_reindexing).differentiableAt
  have hme_108 : HasDerivAt (fun t : ℝ => definable_exists_of_reindexing + t • lift_coordinate_factor) lift_coordinate_factor 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const lift_coordinate_factor).const_add definable_exists_of_reindexing
  have h_loc_3150 : HasDerivAt (fun t : ℝ => period_point_functional τ (definable_exists_of_reindexing + t • lift_coordinate_factor)) (fderiv ℂ (period_point_functional τ) definable_exists_of_reindexing lift_coordinate_factor) 0 :=
    (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hme_108 (by simp)
  have hph : HasDerivAt (fun t : ℝ => exp ((t : ℂ) * K)) K 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const K).cexp
  have H := hph.mul h_loc_3150
  have h_loc_24996 : (fun t : ℝ => exi_113 M τ (0 + t • η) c) =
      fun t : ℝ => exp ((t : ℂ) * K) * period_point_functional τ (definable_exists_of_reindexing + t • lift_coordinate_factor) := by
    funext t
    simp only [exi_113, weight_lt_of_boundary_bound, complex_transform_eq_cast]
    congr 1
    · unfold ex; congr 1
      rw [zero_add, mulVec_smul, dotProduct_smul, smul_eq_mul, ← hxr, ← ha, hK]
      push_cast; ring
    · congr 1; funext i
      simp [hxc, h_cont_70]
  rw [h_loc_24996]
  convert H using 1
  rw [hD]
  have hB : lift_coordinate_factor ⬝ᵥ J (Fin g) ℂ *ᵥ definable_exists_of_reindexing = -(a : ℂ) := by
    rw [ha, symplectic_matrix_mul_vec, symplectic_matrix_mul_vec]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h_cont_70, hxc, hxr]
    push_cast
    rw [← sub_eq_zero]
    simp only [mul_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro j _; ring
  rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hB]
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, zero_smul, add_zero, smul_eq_mul, hK]
  ring

lemma addition_formula_derivatives (τ : WittCoordinateLift g) (hτ : τ.IsSymm) (η₁ η₂ : Fin g → ℝ) (w : Fin g → ℂ) :
    (fun i => ((Sum.elim η₁ η₂ i : ℝ) : ℂ)) ⬝ᵥ J (Fin g) ℂ *ᵥ (fromRows τ (1 : WittCoordinateLift g) *ᵥ w) =
      -(w ⬝ᵥ fun j => ((η₁ j : ℝ) : ℂ) - (τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j) := by
  have e : (fun i => ((Sum.elim η₁ η₂ i : ℝ) : ℂ)) =
      Sum.elim (fun j => ((η₁ j : ℝ) : ℂ)) (fun j => ((η₂ j : ℝ) : ℂ)) := by
    funext i; cases i <;> rfl
  have hf : fromRows τ (1 : WittCoordinateLift g) *ᵥ w = Sum.elim (τ *ᵥ w) w := by
    funext i; cases i <;> simp [mulVec, dotProduct, Matrix.one_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  rw [e, hf, symplectic_matrix_mul_vec]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hd : ∀ p q r s : Fin g → ℂ, Sum.elim p q ⬝ᵥ Sum.elim r s = p ⬝ᵥ r + q ⬝ᵥ s := by
    intro p q r s; simp [dotProduct, Fintype.sum_sum_type]
  rw [hd, dotProduct_mulVec, ← mulVec_transpose, hτ.eq]
  simp only [dotProduct]
  rw [← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero; intro j _; ring

lemma exists_nonzero_coordinate_determinant (integral_polynomial_condition_33 : analytic_continuation_hypothesis_1) (analytic_matrix_condition_8 : equivariant_analytic_independence_condition) {M : ℕ} (hM : 0 < M) (h_ne_209 : 2 ∣ M) (v : invariant_forms_submodule g) (wed_100 : v ∈ weight_submonoid g) :
    ∃ y : Fin g → FiniteRelationWitnesses g M, (of fun j a => lifted_complex_coordinate (sym v) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0 := by
  rcases span_top_or_exists_orthogonal (fun c : FiniteRelationWitnesses g M => lifted_complex_coordinate (sym v) (fun i => ((c i : ℕ) : ℂ) / M)) with h | ⟨ξ, hξ, hw⟩
  · exact exists_nonzero_det_of_span_top _ h
  · exfalso
    have hτ : sym v ∈ exi_130 g := wed_100
    obtain ⟨η₁, η₂, hη⟩ := exists_real_period_decomposition (sym v) hτ ξ
    have h_loc_11991 : (fun j => ((η₁ j : ℝ) : ℂ) - (sym v *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j) = ξ := funext hη
    have hF := (integral_polynomial_condition_33 g M hM h_ne_209 (sym v) hτ).2.2.1 0 (Sum.elim η₁ η₂) 0 (fun c => by
      have := theta_directional_derivative analytic_matrix_condition_8 M v wed_100 c (Sum.elim η₁ η₂)
      rw [addition_formula_derivatives (sym v) hτ.1, h_loc_11991, hw c] at this
      simpa using this)
    apply hξ
    funext j
    rw [← hη j]
    have h1 : η₁ = 0 := funext fun k => by simpa using congrFun hF (.inl k)
    have h2 : η₂ = 0 := funext fun k => by simpa using congrFun hF (.inr k)
    subst h1 h2
    simp [mulVec, dotProduct]

end AnalyticMatrixForms

theorem analytic_differentiability_9 : differential_rank_condition_2 := by
  intro integral_polynomial_condition_33 analytic_matrix_condition_8 coordinate_independence family_independence_1 g M hM h_ne_209
  refine ⟨fun v wed_100 => AnalyticMatrixForms.exists_nonzero_coordinate_determinant integral_polynomial_condition_33 analytic_matrix_condition_8 hM h_ne_209 v wed_100, ?_⟩
  intro γ ε hε hγ v wed_100 c₀ c
  have h_loc_21932 : ∀ τ : WittCoordinateLift g, number_field_evaluation_estimate M τ c₀ = period_point_functional τ (fun i => ((c₀ i : ℕ) : ℂ) / M) := by
    intro τ; unfold number_field_evaluation_estimate; rw [(analytic_matrix_condition_8 g).1]; congr 1; funext i; push_cast; rfl
  rcases hε with rfl | rfl
  · have hγ' : congruent_at_prime (2 * M ^ 2) γ.1 1 := by simpa using hγ
    obtain ⟨κ, -, h⟩ := common_theta_scalar_exists analytic_matrix_condition_8 coordinate_independence family_independence_1 hM h_ne_209 γ hγ' v wed_100
    rw [h_loc_21932, h_loc_21932, (h c₀).1, (h c).2, smul_smul]
    congr 1; push_cast; ring
  · have hγ' : congruent_at_prime (2 * M ^ 2) (AnalyticMatrixForms.transform_germ_bound γ).1 1 := by
      intro i j
      have h0 := hγ i j
      have e : ((AnalyticMatrixForms.transform_germ_bound γ).1 - 1) i j = -((γ.1 - (-1 : ℤ) • 1) i j) := by
        simp [AnalyticMatrixForms.transform_germ_bound, Matrix.sub_apply]; ring
      rw [e]; exact (dvd_neg).2 h0
    obtain ⟨κ, -, h⟩ := common_theta_scalar_exists analytic_matrix_condition_8 coordinate_independence family_independence_1 hM h_ne_209 (AnalyticMatrixForms.transform_germ_bound γ) hγ' v wed_100
    have hact : act_on_analytic_coordinates (AnalyticMatrixForms.transform_germ_bound γ) v = act_on_analytic_coordinates γ v := by
      unfold act_on_analytic_coordinates; show scalar_tower_polynomial_comparison (arithmeticAction_1 (-γ.1) (sym v)) = scalar_tower_polynomial_comparison (arithmeticAction_1 γ.1 (sym v)); rw [AnalyticMatrixForms.arithmetic_action_neg_1]
    have hden : den (AnalyticMatrixForms.transform_germ_bound γ).1 (sym v) = -den γ.1 (sym v) := AnalyticMatrixForms.den_neg_1 γ.1 (sym v)
    rw [hact, hden] at h
    have h2 := (h c).2
    rw [neg_mulVec] at h2
    have h3 : den γ.1 (sym v) *ᵥ lifted_complex_coordinate (sym v) (fun i => ((c i : ℕ) : ℂ) / M) =
        -(κ • lifted_complex_coordinate (sym (act_on_analytic_coordinates γ v)) (fun i => ((c i : ℕ) : ℂ) / M)) := by rw [← h2, neg_neg]
    rw [h_loc_21932, h_loc_21932, (h c₀).1, h3, smul_neg, smul_smul, ← neg_smul]
    congr 1; push_cast; ring

end is_admissible_matrix.holds_for_admissible_forms

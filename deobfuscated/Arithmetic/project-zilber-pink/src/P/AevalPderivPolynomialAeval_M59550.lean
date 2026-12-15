import P.RationalAdjointSpan_M57200
import P.ExistsPositiveTraceRatio_M58780
import P.ScaledMulMemFiltration_M32929

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.holds_after_finite_extension
open Matrix Complex SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms finite_scale_index.L

namespace rational_subspace_weight_condition
variable {n : ℕ} {L : IntegralLieBracket n}

theorem mem_real_span_of_rational_duals {U : RootCorootAxioms n} {x : complex_coordinate_condition n ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, (fun i => f (x i)) ∈ U) : x ∈ derivation_residue_set U := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  have : x = ∑ j ∈ Finset.univ.biUnion fun i => (b.repr (x i)).support, b j • cartier_operator_of_perfect_field fun i => b.coord j (x i) :=
    funext fun i => by
      conv_lhs => rw [← b.linearCombination_repr (x i), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (x i)).support) (Finset.mem_univ i)) _ (by simp)]
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => (Rat.smul_def _ _).trans (mul_comm _ _)
  rw [this]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)

def map_mod_principal (K : Type) [Field K] [CharZero K] : transform_compatible n ℚ →+* transform_compatible n K := (Rat.castHom K).mapMatrix
section
variable {K : Type} [Field K] [CharZero K]
theorem map_mod_int_cast (A : transform_compatible n ℤ) : map_mod_principal K (A.map Int.cast) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem map_mod_smul (t : ℚ) (A : transform_compatible n ℚ) : map_mod_principal K (t • A) = (t : K) • map_mod_principal K A := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem map_adjoint (x : complex_coordinate_condition n ℚ) : map_mod_principal K (ad L ℚ x) = ad L K fun i => (x i : K) := by
  simp only [ad, map_sum, map_mod_smul, map_mod_int_cast]
end
theorem is_form_mul (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : ℚ) : f (a * t) = a * f t := by
  rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem linear_map_commutes_with_mul_vec (f : ℝ →ₗ[ℚ] ℚ) (A : transform_compatible n ℚ) (y : complex_coordinate_condition n ℝ) : (fun i => f ((map_mod_principal ℝ A *ᵥ y) i)) = A *ᵥ fun i => f (y i) :=
  funext fun i => (map_sum f _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => is_form_mul f (y j) (A i j))
theorem map_matrix_smul_rational (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (A : transform_compatible n ℚ) : f.mapMatrix (t • map_mod_principal ℝ A) = f t • A :=
  Matrix.ext fun i j => (congrArg f (mul_comm t (A i j))).trans ((is_form_mul f t _).trans (mul_comm _ _))

theorem bounded_orbit_reduction (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (D : IsHypersurfacePresentation) {B : Set (complex_coordinate_condition D.n ℝ)} {Γ : Set (matrix_transformation_group D.n)} {ι : Type} (π : ι → matrix_transformation_group D.n)
    (h0 : B.Nonempty) (h1 : B ⊆ D.X) (h2 : ∀ γ ∈ Γ, real_matrix_condition D.L D.y₀ γ ∧ (∀ δ ∈ Γ, γ * δ ∈ Γ) ∧ ∀ y ∈ B, arithmeticAction_1 γ y ∈ B)
    (h3 : ∀ y ∈ B, ∀ y' ∈ B, ∃ (s : Finset ι) (c : ι → ℝ), (∀ i ∈ s, π i ∈ Γ) ∧ ∀ b,
      ad D.L ℝ (y - y') * b - b * ad D.L ℝ (y - y') = ∑ i ∈ s, c i • (projective_line_zero_count (π i).1 * b * projective_line_zero_count (π i)⁻¹.1 - b)) :
    ∃ U, Mat_100 D B Γ U := by
  let exists_alg_equiv_of_fixed_values : matrix_transformation_group D.n → Module.End ℚ (transform_compatible D.n ℚ) := fun γ => LinearMap.mulLeftRight ℚ (exists_congruent_lift_of_small_coordinates ℚ γ, exists_congruent_lift_of_small_coordinates ℚ γ⁻¹)
  let T : complex_coordinate_condition D.n ℚ →ₗ[ℚ] Module.End ℚ (transform_compatible D.n ℚ) := (LinearMap.mul ℚ _ - (LinearMap.mul ℚ _).flip) ∘ₗ matrix_to_derivation_polynomial D.L ℚ
  have hT : ∀ x b, T x b = ad D.L ℚ x * b - b * ad D.L ℚ x := fun _ _ => rfl
  have hc : ∀ γ b, (exists_alg_equiv_of_fixed_values γ - 1) b = exists_congruent_lift_of_small_coordinates ℚ γ * b * exists_congruent_lift_of_small_coordinates ℚ γ⁻¹ - b := fun _ _ => rfl
  have c1 : ∀ γ δ, exists_alg_equiv_of_fixed_values (γ * δ) = exists_alg_equiv_of_fixed_values γ * exists_alg_equiv_of_fixed_values δ := fun γ δ => LinearMap.ext fun b => by
    show exists_congruent_lift_of_small_coordinates ℚ (γ * δ) * b * exists_congruent_lift_of_small_coordinates ℚ (γ * δ)⁻¹ = exists_congruent_lift_of_small_coordinates ℚ γ * (exists_congruent_lift_of_small_coordinates ℚ δ * b * exists_congruent_lift_of_small_coordinates ℚ δ⁻¹) * exists_congruent_lift_of_small_coordinates ℚ γ⁻¹
    simp only [_root_.mul_inv_rev, lift_mul_eq_lift_add, mul_assoc]
  obtain ⟨𝒜, hA⟩ : ∃ 𝒜, 𝒜 = Submodule.span ℚ ((fun γ => exists_alg_equiv_of_fixed_values γ - 1) '' Γ) := ⟨_, rfl⟩
  have a0 : ∀ γ ∈ Γ, exists_alg_equiv_of_fixed_values γ - 1 ∈ 𝒜 := fun γ h => hA ▸ Submodule.subset_span ⟨γ, h, rfl⟩
  have a1 : 𝒜 * 𝒜 ≤ 𝒜 := by
    conv_lhs => rw [hA, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, _, ⟨δ, hδ, rfl⟩, rfl⟩
    have := sub_mem (sub_mem (a0 _ ((h2 γ hγ).2.1 δ hδ)) (a0 γ hγ)) (a0 δ hδ)
    rw [c1, show exists_alg_equiv_of_fixed_values γ * exists_alg_equiv_of_fixed_values δ - 1 - (exists_alg_equiv_of_fixed_values γ - 1) - (exists_alg_equiv_of_fixed_values δ - 1) = (exists_alg_equiv_of_fixed_values γ - 1) * (exists_alg_equiv_of_fixed_values δ - 1) by noncomm_ring] at this
    exact this
  have v1 : ∀ y ∈ B, ∀ y' ∈ B, ∀ f : ℝ →ₗ[ℚ] ℚ, (fun i => f ((y - y') i)) ∈ 𝒜.comap T := fun y hy y' hy' f => by
    obtain ⟨s, c, evr_100, blm_100⟩ := h3 y hy y' hy'
    have : T (fun i => f ((y - y') i)) = ∑ i ∈ s, f (c i) • (exists_alg_equiv_of_fixed_values (π i) - 1) := LinearMap.ext fun b => by
      have e := congrArg f.mapMatrix (blm_100 (map_mod_principal ℝ b))
      simp only [ad, projective_line_zero_count, ← map_mod_int_cast (K := ℝ), Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul,
        smul_sub, map_sub f.mapMatrix, map_sum, map_matrix_smul_rational] at e
      simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply, hc, ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
        mul_smul_comm]
      simp only [smul_sub]
      exact e
    rw [Submodule.mem_comap, this]
    exact sum_mem fun i hi => 𝒜.smul_mem _ (a0 _ (evr_100 i hi))
  obtain ⟨y, hy⟩ := h0
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := (lie_normalizer_reduction_1 D (𝒜.comap T) y).1 ⟨h1 hy, fun x hx x' hx' => by
    rw [Submodule.mem_comap, show T (ad D.L ℚ x *ᵥ x') = T x * T x' - T x' * T x from LinearMap.ext fun b => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, hT, ad_mul_vec_eq_commutator]
      noncomm_ring]
    exact sub_mem (a1 (Submodule.mul_mem_mul hx hx')) (a1 (Submodule.mul_mem_mul hx' hx)), fun x hx => by
    rw [ad_mul_vec_eq_neg_swap]
    refine neg_mem (mem_real_span_of_rational_duals fun f => ?_)
    rw [show ad D.L ℝ (cartier_operator_of_perfect_field x) = _ from (map_adjoint x).symm, linear_map_commutes_with_mul_vec]
    obtain ⟨w, evr_100, blm_100⟩ := (hA.le.trans (Submodule.span_le.2 (by
      rintro _ ⟨γ, hγ, rfl⟩
      refine ⟨_, v1 _ ((h2 γ hγ).2.2 y hy) y hy f, ?_⟩
      have e := linear_map_commutes_with_mul_vec f (exists_congruent_lift_of_small_coordinates ℚ γ) y
      rw [show map_mod_principal ℝ (exists_congruent_lift_of_small_coordinates ℚ γ) *ᵥ y = arithmeticAction_1 γ y from congrArg (· *ᵥ y) (map_mod_int_cast _)] at e
      show ad D.L ℚ _ = exists_congruent_lift_of_small_coordinates ℚ γ * _ * exists_congruent_lift_of_small_coordinates ℚ γ⁻¹ - ad D.L ℚ _
      rw [← congruent_lift_transformation (h2 γ hγ).1, ← ad_sub_1, ← e]
      exact congrArg _ (funext fun i => map_sub f _ _))) : 𝒜 ≤ ((𝒜.comap T).map (matrix_to_derivation_polynomial D.L ℚ)).comap
        (LinearMap.applyₗ (ad D.L ℚ fun i => f (y i)))) hx
    exact ad_injective_1 D.mem (blm_100.trans ((hT x _).trans (ad_mul_vec_eq_commutator x _).symm)) ▸ evr_100⟩
  have tez_100 : B ⊆ D.analytic_sequence_of_auxiliary_hypotheses U y := fun x hx => triple_sub_one_mul_eq_zero.ge ⟨h1 hx, mem_real_span_of_rational_duals (v1 x hx y hy)⟩
  refine ⟨U, fun x hx => ⟨((lie_normalizer_reduction_1 D U y).2 mem_subfield_of_algebraic_sequence).1 x (tez_100 hx), fun x' hx' =>
    ⟨h1 hx', sub_sub_sub_cancel_right x' x y ▸ sub_mem (tez_100 hx').2 (tez_100 hx).2⟩⟩, fun x hx => ?_⟩
  obtain ⟨m, c, t, ht⟩ := Submodule.mem_span_set'.1 (hA.le (u1 hx))
  choose γ g1 g2 using fun i => (t i).2
  refine ⟨m, c, γ, g1, fun b => ?_⟩
  rw [← hT, ← ht, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← g2]; rfl

theorem aev_100 {R : Type} [CommRing R] (y u w : complex_coordinate_condition n R) :
    ad L R y *ᵥ ad L R u *ᵥ w = ad L R (ad L R y *ᵥ u) *ᵥ w + ad L R u *ᵥ ad L R y *ᵥ w := by
  rw [ad_mul_vec_eq_commutator, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]

theorem fixed_iff_imaginary_eigenvector (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (h : y ∈ homogeneous_system_of_integral_extension D.L) (u : complex_coordinate_condition D.n ℂ) : D.exi_101 y *ᵥ u = u ↔ D.complex_structure_intertwine y *ᵥ u = I • u := by
  have h3 : D.complex_structure_intertwine y ^ 3 = -D.complex_structure_intertwine y := ad_cube_eq_neg h
  rw [IsHypersurfacePresentation.exi_101]
  generalize D.complex_structure_intertwine y = A at h3
  constructor
  · intro e
    have : A * -((2 : ℂ)⁻¹ • (I • A + A ^ 2)) = I • -((2 : ℂ)⁻¹ • (I • A + A ^ 2)) := by
      rw [mul_neg, mul_smul_comm, mul_add, mul_smul_comm, ← pow_succ', h3, ← sq, smul_neg, smul_comm I, smul_add I,
        smul_smul I, I_mul_I, neg_one_smul, add_comm]
    rw [← e, mulVec_mulVec, this, smul_mulVec]
  · intro e
    rw [neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_smul, e, smul_smul I, I_mul_I]
    module

theorem hypersurface_adjoint_relation (D : IsHypersurfacePresentation) {y z : complex_coordinate_condition D.n ℝ} {ξ : complex_coordinate_condition D.n ℂ} {T' : transform_compatible D.n ℂ} (h1 : SurjectiveParabolicLieEndomorphism D.L (D.e2 ξ)) (h2 : D.PeriodUniformization ξ D.y₀ y)
    (h3 : T' * D.e2 ξ = 1) (hz : z ∈ D.pp y)
    (h : (1 - D.exi_101 D.y₀) * T' * ad D.L ℂ (block_mem_lie_algebra_iff z) * D.e2 ξ * D.exi_101 D.y₀ = 0) : z = 0 := by
  have hy : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ h2.1
  have tez_100 := (fixed_iff_imaginary_eigenvector D hy _).1 h2.2
  have curve_point_vanishing_of_fiber_hypotheses : D.complex_structure_intertwine y ^ 3 = -D.complex_structure_intertwine y := ad_cube_eq_neg hy
  generalize D.e2 ξ = T at *
  have h4 := mul_eq_one_comm.1 h3
  obtain ⟨w, hw⟩ : ∃ w, w = block_mem_lie_algebra_iff y - T *ᵥ block_mem_lie_algebra_iff D.y₀ := ⟨_, rfl⟩
  have t1 : T * D.complex_structure_intertwine D.y₀ * T' = D.complex_structure_intertwine y - ad D.L ℂ w := by
    rw [IsHypersurfacePresentation.complex_structure_intertwine, IsHypersurfacePresentation.complex_structure_intertwine, ← ad_sub_1, hw, sub_sub_cancel, h1.adjoint_matrix_eq h4]
  rw [← hw] at tez_100
  have map_zeta_ratio_inv_action : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ z = -z := by
    obtain ⟨x, rfl⟩ := hz
    rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← pow_three', hy.1, neg_mulVec]
  have isa_101 : ∀ a b, ad D.L ℂ (block_mem_lie_algebra_iff a) *ᵥ block_mem_lie_algebra_iff b = block_mem_lie_algebra_iff (ad D.L ℝ a *ᵥ b) := fun a b => by rw [ad_complexification, complexify_mul_vec_1]
  obtain ⟨u, hu⟩ : ∃ u, u = block_mem_lie_algebra_iff z - I • block_mem_lie_algebra_iff (ad D.L ℝ y *ᵥ z) := ⟨_, rfl⟩
  have u1 : D.complex_structure_intertwine y *ᵥ u = I • u := by
    rw [hu, mulVec_sub, mulVec_smul, IsHypersurfacePresentation.complex_structure_intertwine, isa_101, isa_101, map_zeta_ratio_inv_action, show block_mem_lie_algebra_iff (-z) = -block_mem_lie_algebra_iff z from funext fun _ => ofReal_neg _,
      smul_sub, smul_smul, I_mul_I]
    module
  have mem_subfield_of_algebraic_sequence : ad D.L ℂ w *ᵥ u = 0 := by
    have e : D.complex_structure_intertwine y *ᵥ ad D.L ℂ w *ᵥ u = (2 * I) • ad D.L ℂ w *ᵥ u := by
      refine (aev_100 _ _ _).trans ?_
      rw [show ad D.L ℂ (block_mem_lie_algebra_iff y) = D.complex_structure_intertwine y from rfl, tez_100, u1, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul]
      module
    generalize ad D.L ℂ w *ᵥ u = s at e
    have e2 := congrArg (· *ᵥ s) curve_point_vanishing_of_fiber_hypotheses
    simp only [pow_three, ← mulVec_mulVec, e, mulVec_smul, neg_mulVec, smul_smul] at e2
    rw [← neg_smul, ← sub_eq_zero, ← sub_smul,
      show 2 * I * (2 * I) * (2 * I) - -(2 * I) = -6 * I by linear_combination 8 * I * I_mul_I] at e2
    exact (smul_eq_zero.1 e2).resolve_left (by simp)
  have triple_sub_one_mul_eq_zero : D.exi_101 D.y₀ *ᵥ T' *ᵥ u = T' *ᵥ u := (fixed_iff_imaginary_eigenvector D D.mem _).2 (by
    rw [← mulVec_smul, ← u1, ← sub_zero (D.complex_structure_intertwine y *ᵥ u), ← mem_subfield_of_algebraic_sequence, ← sub_mulVec, ← t1, mulVec_mulVec, mulVec_mulVec,
      ← mul_assoc, ← mul_assoc, h3, one_mul])
  have u4 := congrArg (· *ᵥ T' *ᵥ u) h
  simp only [← mulVec_mulVec, triple_sub_one_mul_eq_zero, zero_mulVec] at u4
  rw [mulVec_mulVec u T, h4, one_mulVec, sub_mulVec, one_mulVec, sub_eq_zero] at u4
  have h_loc_20248 := congrArg (T *ᵥ ·) ((fixed_iff_imaginary_eigenvector D D.mem _).1 u4.symm)
  have shifted_commutator_sandwich_eq_zero : ad D.L ℂ (block_mem_lie_algebra_iff z) *ᵥ u = -I • block_mem_lie_algebra_iff (ad D.L ℝ z *ᵥ ad D.L ℝ y *ᵥ z) := by
    rw [hu, mulVec_sub, ad_mul_vec_self_1, mulVec_smul, isa_101, zero_sub, neg_smul]
  have mul_106 : D.complex_structure_intertwine y *ᵥ ad D.L ℂ (block_mem_lie_algebra_iff z) *ᵥ u = 0 := by
    rw [shifted_commutator_sandwich_eq_zero, mulVec_smul, IsHypersurfacePresentation.complex_structure_intertwine, isa_101, aev_100, ad_mul_vec_self_1, map_zeta_ratio_inv_action, mulVec_neg, ad_mul_vec_self_1, neg_zero, add_zero]
    exact smul_eq_zero_of_right _ (funext fun _ => ofReal_zero)
  generalize ad D.L ℂ (block_mem_lie_algebra_iff z) *ᵥ u = k at h_loc_20248 shifted_commutator_sandwich_eq_zero mul_106
  simp only [mulVec_smul, mulVec_mulVec, h4, ← mul_assoc, t1, one_mulVec, sub_mulVec, mul_106, zero_sub] at h_loc_20248
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := aev_100 (L := D.L) (block_mem_lie_algebra_iff y) w k
  rw [show ad D.L ℂ (block_mem_lie_algebra_iff y) = D.complex_structure_intertwine y from rfl, tez_100, mul_106, ad_smul_of_comm_ring, smul_mulVec, mulVec_zero, add_zero,
    neg_eq_iff_eq_neg.1 h_loc_20248, mulVec_neg, mulVec_smul, mul_106, smul_zero, neg_zero, smul_neg, smul_smul, I_mul_I, neg_one_smul,
    neg_neg, shifted_commutator_sandwich_eq_zero] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have scaled_product_le_scaled_sq : ad D.L ℝ z *ᵥ ad D.L ℝ y *ᵥ z = 0 := funext fun i =>
    ofReal_eq_zero.1 (congrFun ((smul_eq_zero.1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection.symm).resolve_left (by simp)) i)
  have connected_invariant_open_comparison : ad D.L ℝ y *ᵥ z = 0 := by
    by_contra h0
    have := hy.2.dotProduct_mulVec_pos h0
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, map_zeta_ratio_inv_action,
      mulVec_neg, show ∀ a : complex_coordinate_condition D.n ℝ, a + (2 : ℝ) • -a = -a from fun a => by module, mulVec_neg, neg_neg] at this
    nth_rewrite 1 [ad_mul_vec_eq_neg_swap] at this
    rw [neg_dotProduct, ad_skew_adjoint, scaled_product_le_scaled_sq] at this
    simp at this
  rw [connected_invariant_open_comparison, mulVec_zero] at map_zeta_ratio_inv_action
  exact neg_eq_zero.1 map_zeta_ratio_inv_action.symm

theorem lie_submodule_of_normalizer_reduction (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (D : IsHypersurfacePresentation) {B : Set (complex_coordinate_condition D.n ℝ)} {Γ : Set (matrix_transformation_group D.n)} {U : RootCorootAxioms D.n} (h : Mat_100 D B Γ U) {y : complex_coordinate_condition D.n ℝ}
    (hy : y ∈ B) {𝔥 : Submodule ℂ (transform_compatible D.n ℂ)} (h1 : is_matrix_lie_algebra 𝔥)
    (h2 : ∀ γ ∈ Γ, matrix_subspace_map_condition 𝔥 fun b => γ.1.map Int.cast * b * γ⁻¹.1.map Int.cast) {z : complex_coordinate_condition D.n ℝ} (hz : z ∈ derivation_residue_set U) :
    ad D.L ℂ (block_mem_lie_algebra_iff z) ∈ 𝔥 := by
  have a1 : ∀ x ∈ U, ∀ b, (∀ a ∈ 𝔥, a * b - b * a ∈ 𝔥) → map_mod_principal ℂ (ad D.L ℚ x) * b - b * map_mod_principal ℂ (ad D.L ℚ x) ∈ 𝔥 := by
    intro x hx b hb
    obtain ⟨m, c, γ, g1, g2⟩ := h.span x hx
    have : map_mod_principal ℂ (ad D.L ℚ x) * b - b * map_mod_principal ℂ (ad D.L ℚ x) =
        ∑ i, (c i : ℂ) • ((γ i).1.map Int.cast * b * (γ i)⁻¹.1.map Int.cast - b) := by
      clear hb
      induction b using Matrix.induction_on' with
      | h_zero => simp
      | h_add a b ha hb =>
        simp only [mul_add, add_mul, add_sub_add_comm, smul_add, Finset.sum_add_distrib, ha, hb]
      | h_std_basis i j t =>
        have e := congrArg (fun M => t • map_mod_principal ℂ M) (g2 (single i j 1))
        have e1 : t • map_mod_principal ℂ (single i j 1) = single i j t := Matrix.ext fun k l => by
          simp [map_mod_principal, single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
        simp only [map_sub, map_mul, map_sum, map_mod_smul, map_mod_int_cast] at e
        simp only [← e1, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm _ t, ← Finset.smul_sum]
        exact e
    rw [this]
    exact sum_mem fun i _ => 𝔥.smul_mem _ (h2 _ (g1 i) 𝔥 b h1 hb)
  have a2 : ∀ x ∈ D.aev_100 U, map_mod_principal ℂ (ad D.L ℚ x) ∈ 𝔥 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rw [ad_mul_vec_eq_commutator, map_sub, map_mul, map_mul]
      exact a1 a ha _ fun s hs => neg_sub (map_mod_principal ℂ (ad D.L ℚ b) * s) _ ▸ neg_mem (a1 b hb s fun t ht => h1 t ht s hs)
    | zero => rw [ad_zero_2, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [ad_add_3, map_add]; exact add_mem ha hb
    | smul t a _ ha => rw [ad_smul_of_comm_ring, map_mod_smul]; exact 𝔥.smul_mem _ ha
  rw [((lie_normalizer_reduction_1 D U y).2 (h.eq_zero_of_mem_kernel y hy).1).2.1] at a2
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    rw [show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) = fun i => (x i : ℂ) from funext fun _ => ofReal_ratCast _, ← map_adjoint]
    exact a2 x hx
  | zero => rw [show block_mem_lie_algebra_iff (0 : complex_coordinate_condition D.n ℝ) = 0 from funext fun _ => ofReal_zero, ad_zero_2]; exact zero_mem _
  | add a b _ _ ha hb =>
    rw [show block_mem_lie_algebra_iff (a + b) = block_mem_lie_algebra_iff a + block_mem_lie_algebra_iff b from funext fun _ => ofReal_add _ _, ad_add_3]; exact add_mem ha hb
  | smul t a _ ha =>
    rw [show block_mem_lie_algebra_iff (t • a) = (t : ℂ) • block_mem_lie_algebra_iff a from funext fun _ => ofReal_mul _ _, ad_smul_of_comm_ring]; exact 𝔥.smul_mem _ ha

theorem sandwiched_adjoint_mem (D : IsHypersurfacePresentation) (U : RootCorootAxioms D.n) (y : complex_coordinate_condition D.n ℝ) (P Q : transform_compatible D.n ℂ) (E : Submodule ℂ (transform_compatible D.n ℂ))
    (h1 : ∀ z ∈ derivation_residue_set U, P * ad D.L ℂ (block_mem_lie_algebra_iff z) * Q ∈ E) (h2 : ∀ z ∈ D.pp y, P * ad D.L ℂ (block_mem_lie_algebra_iff z) * Q = 0 → z = 0) :
    D.dyadic_quadratic_valuation_bound U y ≤ Module.finrank ℂ E := by
  let φ : ↥(derivation_residue_set U ⊓ D.pp y) →ₗ[ℝ] E := ⟨⟨fun z => ⟨_, h1 z z.2.1⟩, fun a b => Subtype.ext (by
    show P * ad D.L ℂ (block_mem_lie_algebra_iff (a.1 + b.1)) * Q = _ + _
    rw [show block_mem_lie_algebra_iff (a.1 + b.1) = block_mem_lie_algebra_iff a.1 + block_mem_lie_algebra_iff b.1 from funext fun _ => ofReal_add _ _, ad_add_3, mul_add, add_mul])⟩,
    fun t a => Subtype.ext (by
      show P * ad D.L ℂ (block_mem_lie_algebra_iff (t • a.1)) * Q = t • (P * ad D.L ℂ (block_mem_lie_algebra_iff a.1) * Q)
      rw [show block_mem_lie_algebra_iff (t • a.1) = (t : ℂ) • block_mem_lie_algebra_iff a.1 from funext fun _ => ofReal_mul _ _, ad_smul_of_comm_ring, mul_smul_comm,
        smul_mul_assoc, Complex.coe_smul])⟩
  have := LinearMap.finrank_le_finrank_of_injective (f := φ) ((injective_iff_map_eq_zero φ).2 fun z hz =>
    Subtype.ext (h2 z z.2.2 (congrArg Subtype.val hz)))
  rw [finrank_real_of_complex] at this
  exact Nat.div_le_of_le_mul this
end rational_subspace_weight_condition

open rational_subspace_weight_condition in
theorem compare_compatible_matrix_images (lv : F.CanonicalHeights_1) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (comp_add_vector : commutator_in_span_conjugate_differences) (finite_criterion_of_specialization : adjoint_span_continuity_condition) : lattice_pair_integral_polynomial_condition := by
  intro D c M a ρ LocalConjugateCompatibility IsTerm h₁ h₂ hg d e _ _ h S Γ hcov hconn
  obtain ⟨R, r1, r2⟩ := finite_criterion_of_specialization D c M a ρ LocalConjugateCompatibility IsTerm h₁ h₂ hg
  have hX : ∀ x ∈ S, c.pt x.2.1 ∈ D.X := fun x hx => (c.bij.1 _ ((hcov.mem x hx).2 1 (one_mem _))).1
  refine bounded_orbit_reduction lie_normalizer_reduction_1 D (fun γ : D.norm_kronecker_eq_mul M => γ.1) (hconn.1.image _) (Set.image_subset_iff.2 hX) ?_ ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    have h1 := (((lv D M).1 _).1 γ.2).1
    refine ⟨h1, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact ⟨γ * δ, mul_mem hγ hδ, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hcov.der_100 γ hγ x hx, (congrArg c.pt ((if_pos ((hcov.mem x hx).2 1 (one_mem _))).trans
        (hg.1 γ x.2.1).1)).trans (c.bij.2 _ (h1.2.le ⟨_, hX x hx, rfl⟩)).2.1⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    obtain ⟨s, t, evr_100, blm_100⟩ := comp_add_vector _ d e h S Γ hcov hconn _ R x hx x' hx'
    refine ⟨s, fun i => 2⁻¹ * t i, fun i hi => ⟨i, evr_100 i hi, rfl⟩, fun b => ?_⟩
    have := congrArg ((2 : ℝ)⁻¹ • ·) (blm_100 b)
    simp only [r1, r2, ← smul_sub, ← ad_sub_1, smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ (two_ne_zero' ℝ),
      Finset.smul_sum] at this
    exact this.trans (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)

open rational_subspace_weight_condition in
theorem top (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (hc : Lie.bounded_convex_lie_chart_laws) (coe : Lie.matrix_extension_property) : polynomial_filtration_condition_2 := by
  intro D c M a ρ LocalConjugateCompatibility IsTerm h₁ h₂ hg B Γ U 𝔥 E v wed_100 hB hm h1 h2 h3 _
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := c.bij.1 v wed_100
  obtain ⟨a1, -, -, -, -, -, a2⟩ := hc _ D.L _ D.mem
  obtain ⟨b, evr_100, blm_100⟩ := a1.surjOn mixed_anticommutator_eq_scaled_delta
  obtain ⟨def_100, par_102⟩ := (coe D _ (mem_connectedComponentIn D.mem)).2.2 b evr_100
  have auxiliary_height_bound := (c.bij.2 _ mixed_anticommutator_eq_scaled_delta).2.2
  rw [blm_100] at def_100 par_102
  rw [y2, def_100] at auxiliary_height_bound
  have e1 := (hg.2 v).1
  have e2 : IsTerm.map (MvPolynomial.eval v) * LocalConjugateCompatibility.map (MvPolynomial.eval v) = 1 :=
    Matrix.map_mul.symm.trans (by rw [h₂.1]; exact Matrix.map_one _ (map_zero _) (map_one _))
  rw [auxiliary_height_bound] at e1
  refine sandwiched_adjoint_mem D U _ ((1 - D.exi_101 D.y₀) * IsTerm.map (MvPolynomial.eval v)) (LocalConjugateCompatibility.map (MvPolynomial.eval v) * D.exi_101 D.y₀) E
    (fun z hz => ?_) fun z hz h0 => ?_
  · rw [← mul_assoc]
    refine h3 _ (lie_submodule_of_normalizer_reduction lie_normalizer_reduction_1 D hm hB h1 ?_ hz)
    rintro _ ⟨γ, hγ, rfl⟩
    have := h2 γ hγ
    have spe_100 : ρ γ = γ.1.1 := (hg.1 γ v).2
    have finite_prime_condition_of_max_valuation_diff : ρ γ⁻¹ = γ.1⁻¹.1 := (hg.1 γ⁻¹ v).2
    show matrix_subspace_map_condition 𝔥 fun b => γ.1.1.map Int.cast * b * γ.1⁻¹.1.map Int.cast
    rw [← spe_100, ← finite_prime_condition_of_max_valuation_diff]
    exact this
  · rw [← mul_assoc, e1] at h0
    exact hypersurface_adjoint_relation D (a2 b evr_100).1.2 par_102 (e1 ▸ e2) hz h0

end finite_scale_index.holds_after_finite_extension

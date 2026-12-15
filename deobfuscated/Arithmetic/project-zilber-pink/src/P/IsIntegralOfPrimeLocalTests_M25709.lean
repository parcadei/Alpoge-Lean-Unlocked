import P.CompatibleLevelOperators_M07053
import P.IntegralMatrixHypotheses_M13252
import P.HomogeneousSumEqModIffAevalEq_M31669
import P.ExpMulExpNeg_M62028
import P.HomIntertwinesAd_M13423
import P.ExistsUniformResidueBound_M58449
import P.FactorialMemPrimeOfLogNormBound_M72858

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.AdmissibleHeightParameters
open Matrix Complex finite_scale_index.L
open NormedSpace (exp)
open W (BoundedCentralizerWitness bifiltration_and_deriv_compatibility_of_over)
open polynomial_differentiation_condition_1 (prime_power_residue_ring deriv_div_sub_of_eigenvectors quadratic_forms_eq_sum_embeddings)
open analytic_on_complex_ball (differential_height_family_condition)
open scoped ComplexOrder

section
variable {n : ℕ} {L : IntegralLieBracket n} {y : complex_coordinate_condition n ℝ} {g : transform_compatible n ℝ}
theorem det_pairing_change_frame {R : Type} [CommRing R] {g g' : transform_compatible n R} (h : SurjectiveParabolicLieEndomorphism L g) (e : g * g' = 1) (u v : complex_coordinate_condition n R) :
    (g *ᵥ u) ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ g *ᵥ v = u ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ v := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.scaled_mul_mem_filtration e]
abbrev complex_of_rooted_direction_system : transform_compatible n ℝ →+* transform_compatible n ℂ := ofRealHom.mapMatrix
theorem valuation_estimate_injective : Function.Injective (complex_of_rooted_direction_system (n := n)) := Matrix.map_injective ofReal_injective
theorem complex_cast_conj_transpose (A : transform_compatible n ℝ) : (complex_of_rooted_direction_system A)ᴴ = complex_of_rooted_direction_system Aᵀ := Matrix.ext fun _ _ => conj_ofReal _
theorem map_conj_eq_self (A : transform_compatible n ℝ) : (complex_of_rooted_direction_system A).map (starRingEnd ℂ) = complex_of_rooted_direction_system A := Matrix.ext fun _ _ => conj_ofReal _
theorem star_mul_vec (A : transform_compatible n ℂ) (v : complex_coordinate_condition n ℂ) : star (A *ᵥ v) = A.map (starRingEnd ℂ) *ᵥ star v := by
  ext i; simp [mulVec, dotProduct]
theorem star_ad_mul_vec_1 (x : complex_coordinate_condition n ℂ) : (ad L ℂ x).map (starRingEnd ℂ) = ad L ℂ (star x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem logarithmic_size_estimate {x : complex_coordinate_condition n ℂ} (h : star x = x) : ∃ a, x = block_mem_lie_algebra_iff a := ⟨fun i => (x i).re, funext fun i => (conj_eq_iff_re.1 (congrFun h i)).symm⟩
theorem complex_cast_exp_ad (a : complex_coordinate_condition n ℝ) : complex_of_rooted_direction_system (exp (ad L ℝ a)) = exp (ad L ℂ (block_mem_lie_algebra_iff a)) := by
  rw [ad_complexification]; exact map_matrix_exp ofRealHom continuous_ofReal _
theorem parabolic_lie_automorphism_transform (h : SurjectiveParabolicLieEndomorphism L g) : SurjectiveParabolicLieEndomorphism L (complex_of_rooted_direction_system g) := fun x => by
  have e : ∀ a, complex_of_rooted_direction_system g * ad L ℂ (block_mem_lie_algebra_iff a) = ad L ℂ (complex_of_rooted_direction_system g *ᵥ block_mem_lie_algebra_iff a) * complex_of_rooted_direction_system g := fun a => by
    rw [show complex_of_rooted_direction_system g *ᵥ block_mem_lie_algebra_iff a = _ from (complexify_mul_vec_1 g a).symm, ad_complexification, ad_complexification]
    exact (map_mul complex_of_rooted_direction_system _ _).symm.trans ((congrArg complex_of_rooted_direction_system (h a)).trans (map_mul complex_of_rooted_direction_system _ _))
  have : x = block_mem_lie_algebra_iff (fun i => (x i).re) + I • block_mem_lie_algebra_iff fun i => (x i).im := funext fun i => by simp [block_mem_lie_algebra_iff, mul_comm I]
  rw [this, mulVec_add, mulVec_smul, ad_add_3, ad_add_3, ad_smul_of_comm_ring, ad_smul_of_comm_ring, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e, e]
theorem conjugate_bracket_action (h : SurjectiveParabolicLieEndomorphism L g) (a b : complex_coordinate_condition n ℂ) : complex_of_rooted_direction_system g *ᵥ star (ad L ℂ a *ᵥ b) = ad L ℂ (complex_of_rooted_direction_system g *ᵥ star a) *ᵥ complex_of_rooted_direction_system g *ᵥ star b := by
  rw [star_mul_vec, star_ad_mul_vec_1, (parabolic_lie_automorphism_transform h).exists_integral_commutator_expansion]
theorem conjugate_matrix_action_involutive (e : g * g = 1) (v : complex_coordinate_condition n ℂ) : complex_of_rooted_direction_system g *ᵥ star (complex_of_rooted_direction_system g *ᵥ star v) = v := by
  rw [star_mul_vec, map_conj_eq_self, star_star, mulVec_mulVec, ← map_mul, e, map_one, one_mulVec]
theorem intertwine_conjugate_exp_ad (h : SurjectiveParabolicLieEndomorphism L g) {w : complex_coordinate_condition n ℂ} (e : complex_of_rooted_direction_system g *ᵥ star w = w) :
    complex_of_rooted_direction_system g * (exp (ad L ℂ w)).map (starRingEnd ℂ) = exp (ad L ℂ w) * complex_of_rooted_direction_system g := by
  rw [map_matrix_exp _ continuous_conj, star_ad_mul_vec_1]
  exact intertwines_matrix_exp (by rw [parabolic_lie_automorphism_transform h, e])
variable (h : y ∈ homogeneous_system_of_integral_extension L)
include h
theorem pos_of_finite_size : (complex_of_rooted_direction_system (finite_type_of_open_fiber_point L y)).PosDef := by
  obtain ⟨P, P', -, e, q, -⟩ := exists_quadratic_lie_separator (fiber_matrix_pos_def h) (T := 1) (by simp)
  rw [q, map_mul, ← complex_cast_conj_transpose]
  exact PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 ((IsUnit.of_mul_eq_one_right P e).map complex_of_rooted_direction_system))
theorem aev_100 {c : transform_compatible n ℂ} (a : SurjectiveParabolicLieEndomorphism L c) (d : ideal_tuple_condition c) {ψ : ℂ → ℂ} (p : ∀ a ∈ IntegralMatrixHypotheses c, ∀ b ∈ IntegralMatrixHypotheses c, ψ (a * b) = ψ a + ψ b) (m : SurjectiveParabolicLieEndomorphism L g)
    (e : g * g = 1) (t : ∀ a ∈ IntegralMatrixHypotheses c, ∃ b, ψ b = star (ψ a) ∧ ∀ v, c *ᵥ v = a • v → c *ᵥ complex_of_rooted_direction_system g *ᵥ star v = b • complex_of_rooted_direction_system g *ᵥ star v) :
    ∃ Z, complex_of_rooted_direction_system g *ᵥ star Z = Z ∧ ∀ a v, c *ᵥ v = a • v → exp (ad L ℂ Z) *ᵥ v = Complex.exp (ψ a) • v := by
  obtain ⟨δ, q⟩ := trace_mul_nilpotent_eq_zero c ψ
  obtain ⟨Z, rfl⟩ := exists_ad_eq_of_derivation h (δ := δ) (d _ _ (fun u v => by rw [mulVec_add, ad_add_3])
    (fun u v => by rw [ad_add_3]; noncomm_ring) fun s hs x ex => d.ext fun b hb v ev => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, q _ _ ex, q _ _ ev, q (s * b) _ (by
        rw [a.exists_integral_commutator_expansion, ex, ev, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, mul_smul]), p s hs b hb, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul]
      module)
  refine ⟨Z, ad_injective_1 h (mulVec_injective (funext fun v => ?_)), fun s v ev => exp_mul_vec_of_eigenvector (q s v ev)⟩
  rw [← conjugate_matrix_action_involutive e v, ← conjugate_bracket_action m]
  refine d (fun v => complex_of_rooted_direction_system g *ᵥ star (ad L ℂ Z *ᵥ v)) (fun v => ad L ℂ Z *ᵥ complex_of_rooted_direction_system g *ᵥ star v) (fun u v => by
    rw [mulVec_add, star_add, mulVec_add]) (fun u v => by rw [star_add, mulVec_add, mulVec_add]) (fun s hs v ev => ?_) _
  obtain ⟨b, evr_100, blm_100⟩ := t s hs
  rw [q _ _ ev, q _ _ (blm_100 v ev), evr_100, star_smul, mulVec_smul]
theorem exists_real_adjoint_exponential {Z₀ : complex_coordinate_condition n ℂ} (t : complex_of_rooted_direction_system (affine_map_intertwines L y) *ᵥ star Z₀ = Z₀) (f : exp (ad L ℂ Z₀) *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff y) :
    ∃ x, exp (ad L ℂ Z₀) = complex_of_rooted_direction_system (exp (ad L ℝ x)) := by
  have m := parabolic_lie_automorphism_affine h.1
  have H : ∀ Z, complex_of_rooted_direction_system (affine_map_intertwines L y) *ᵥ star Z = Z → star Z ⬝ᵥ complex_of_rooted_direction_system (finite_type_of_open_fiber_point L y) *ᵥ Z = -(Z ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ Z) := fun Z e => by
    rw [finite_type_of_open_fiber_point, ← transpose_intertwining_identity h, map_neg, map_mul, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec,
      show complex_of_rooted_direction_system (affine_map_intertwines L y)ᵀ = (complex_of_rooted_direction_system (affine_map_intertwines L y))ᵀ from rfl, vecMul_transpose, e, complex_filtration_equals_real_image]
    rfl
  obtain ⟨Z, ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩, exi_136⟩ := (is_compact_of_quadratic_bound (pos_of_finite_size h) (-(Z₀ ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ Z₀)).re (S := {Z | complex_of_rooted_direction_system (affine_map_intertwines L y) *ᵥ star Z = Z ∧
      exp (ad L ℂ Z) = exp (ad L ℂ Z₀) ∧ Z ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ Z = Z₀ ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ Z₀})
    ((isClosed_eq (continuous_const.matrix_mulVec continuous_star) continuous_id).inter ((isClosed_eq
      (map_of_real_matrix_exp.comp (matrix_to_derivation_polynomial L ℂ).continuous_of_finiteDimensional) continuous_const).inter (isClosed_eq
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)) continuous_const)))
    fun Z z => by rw [H Z z.1, z.2.2]).exists_isMinOn ⟨Z₀, t, rfl, rfl⟩ (f := fun Z => (block_mem_lie_algebra_iff y ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ Z).re)
    (continuous_re.comp (continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id))).continuousOn
  obtain ⟨w, hw⟩ : ∃ w, w = ad L ℂ Z *ᵥ block_mem_lie_algebra_iff y := ⟨_, rfl⟩
  have tez_100 : complex_of_rooted_direction_system (affine_map_intertwines L y) *ᵥ star w = w := by
    rw [hw, conjugate_bracket_action m, map_zeta_ratio_inv_action, show star (block_mem_lie_algebra_iff y) = block_mem_lie_algebra_iff y from funext fun _ => conj_ofReal _,
      show complex_of_rooted_direction_system _ *ᵥ block_mem_lie_algebra_iff y = _ from (complexify_mul_vec_1 _ y).symm, affine_matrix_mul_vec_self]
  have twm_100 : exp (ad L ℂ Z) *ᵥ w = w := by
    rw [hw, (map_exp_ad_eq_conj Z).exists_integral_commutator_expansion, exp_mul_vec_of_eigenvector (a := 0) (by rw [ad_mul_vec_self_1, zero_smul]), determinant_product_equations_of_fintype, f, Complex.exp_zero, one_smul]
  have := trace_minimizer_condition (ad L ℂ w) 0 1 ⟨⟨fun M => (block_mem_lie_algebra_iff y ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ M *ᵥ Z).re, fun A B => by
    rw [add_mulVec, mulVec_add, dotProduct_add, add_re]⟩, fun r A => by
      simp only [smul_mulVec, mulVec_smul, dotProduct_smul, smul_re, RingHom.id_apply]⟩ fun s => by
    rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← coe_smul, ← ad_smul_of_comm_ring]
    have i := exp_mul_exp_neg (ad L ℂ ((s : ℂ) • w))
    have a := map_exp_ad_eq_conj (L := L) ((s : ℂ) • w)
    refine (congrArg (fun v => (block_mem_lie_algebra_iff y ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ v).re) (one_mulVec Z)).trans_le (exi_136 ⟨?_, ?_, (det_pairing_change_frame a i _ _).trans unit_equation_ratio_height_le⟩)
    · rw [star_mul_vec, mulVec_mulVec, intertwine_conjugate_exp_ad m (by rw [star_smul, mulVec_smul, tez_100]; simp), ← mulVec_mulVec, map_zeta_ratio_inv_action]
    · rw [← mul_one (exp (ad L ℂ (_ *ᵥ Z))), ← i, ← mul_assoc, ← intertwines_matrix_exp (a Z), ← intertwines_matrix_exp (g := exp (ad L ℂ Z))
        (A := ad L ℂ ((s : ℂ) • w)) (by rw [map_exp_ad_eq_conj Z, mulVec_smul, twm_100]), mul_assoc, i, mul_one, determinant_product_equations_of_fintype]
  have wei_121 : w = 0 := by_contra fun o => by
    have p := (pos_iff.1 ((pos_of_finite_size h).dotProduct_mulVec_pos o)).1
    change (block_mem_lie_algebra_iff y ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ _ *ᵥ Z).re = 0 at this
    rw [mul_one, mul_zero, add_zero, ad_mul_vec_eq_neg_swap, mulVec_neg, dotProduct_neg, ← ad_skew_adjoint, ← hw] at this
    rw [H w tez_100, neg_re, this] at p
    simp at p
  have four_tuple_coordinates : complex_of_rooted_direction_system (affine_map_intertwines L y) *ᵥ Z = Z := by
    have : complex_of_rooted_direction_system (ad L ℝ y) *ᵥ Z = 0 := by rw [show complex_of_rooted_direction_system _ = _ from (ad_complexification y).symm, ad_mul_vec_eq_neg_swap, ← hw, wei_121, neg_zero]
    simp only [affine_map_intertwines, two_smul, sq, map_add, map_mul, map_one, add_mulVec, one_mulVec, ← mulVec_mulVec, this, mulVec_zero, add_zero]
  obtain ⟨x, rfl⟩ := logarithmic_size_estimate (x := Z) (by have := conjugate_matrix_action_involutive (intertwiner_mul_self h.1) (star Z); rwa [star_star, four_tuple_coordinates, map_zeta_ratio_inv_action, eq_comm] at this)
  exact ⟨x, determinant_product_equations_of_fintype.symm.trans (complex_cast_exp_ad x).symm⟩
end

variable {D : IsHypersurfacePresentation} (gp : prime_power_residue_ring) {x x' : complex_coordinate_condition D.n ℝ} {g : transform_compatible D.n ℝ}
theorem field_range_le_of_ratios_generate (h : x ∈ D.X) : x ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ h
theorem quadratic_form_eq_neg_dot_product (x v : complex_coordinate_condition D.n ℝ) : quadratic_forms_eq_sum_embeddings D x v = -(v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ affine_map_intertwines D.L x *ᵥ v) := by
  rw [mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
theorem eq_zero_of_quadratic_form_nonpos (h : x ∈ D.X) {v : complex_coordinate_condition D.n ℝ} (l : quadratic_forms_eq_sum_embeddings D x v ≤ 0) : v = 0 :=
  by_contra fun o => ((fiber_matrix_pos_def (field_range_le_of_ratios_generate h)).dotProduct_mulVec_pos o).not_ge l
theorem finite_family_condition_mul {g' : transform_compatible D.n ℝ} (a : differential_height_family_condition D g) (b : differential_height_family_condition D g') : differential_height_family_condition D (g * g') :=
  ⟨⟨det_mul g g' ▸ a.1.1.mul b.1.1, SurjectiveParabolicLieEndomorphism.mul a.1.2 b.1.2⟩, fun y m => mulVec_mulVec y g g' ▸ a.2 _ (b.2 _ m)⟩
theorem symmetry_exp_ad (h : x ∈ D.X) {v : complex_coordinate_condition D.n ℝ} (p : v ∈ D.pp x) : affine_map_intertwines D.L x *ᵥ exp (ad D.L ℝ v) *ᵥ x = exp (-ad D.L ℝ v) *ᵥ x := by
  obtain ⟨w, rfl⟩ := p
  rw [mulVecLin_apply, mulVec_mulVec, intertwines_matrix_exp (((adjoint_mul_vec_condition (field_range_le_of_ratios_generate h) w).dist_le_of_approximates_linear (field_range_le_of_ratios_generate h)).trans (neg_mul _ _).symm), ← mulVec_mulVec, affine_matrix_mul_vec_self]
include gp
theorem symmetry_preserves_domain (h : x ∈ D.X) : differential_height_family_condition D (affine_map_intertwines D.L x) := ⟨⟨isUnit_det_of_right_inverse (intertwiner_mul_self (field_range_le_of_ratios_generate h).1), parabolic_lie_automorphism_affine (field_range_le_of_ratios_generate h).1⟩, fun z m => by
  obtain ⟨v, p, rfl, -⟩ := ((gp D).2.2.2.2 x h).2.2.1 z m
  rw [symmetry_exp_ad h p, ← ad_neg_2]; exact exp_ad_mem _ h⟩
theorem exists_base_coordinates_of_galois_stable_line (h : x ∈ D.X) (h' : x' ∈ D.X) (e : affine_map_intertwines D.L x *ᵥ x' = x') : x' = x := by
  obtain ⟨_, ⟨w, rfl⟩, q, u⟩ := ((gp D).2.2.2.2 x h).2.2.1 x' h'
  rw [q, mat_110 ((u _ (symmetry_preserves_domain gp h) e affine_matrix_mul_vec_self).symm.trans (adjoint_mul_vec_condition (field_range_le_of_ratios_generate h) w)), ad_zero_2, NormedSpace.exp_zero, one_mulVec]
theorem mid (h : x ∈ D.X) (h' : x' ∈ D.X) : ∃ v, x' = exp (ad D.L ℝ v) *ᵥ exp (ad D.L ℝ v) *ᵥ x ∧
    quadratic_forms_eq_sum_embeddings D x (exp (ad D.L ℝ v) *ᵥ x) = -(x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x') := by
  obtain ⟨v, p, q, -⟩ := ((gp D).2.2.2.2 x h).2.2.1 x' h'
  have e : x' = exp (ad D.L ℝ ((2⁻¹ : ℝ) • v)) *ᵥ exp (ad D.L ℝ ((2⁻¹ : ℝ) • v)) *ᵥ x := by
    rw [mulVec_mulVec, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← ad_add_3, ← add_smul, q]; norm_num
  refine ⟨_, e, ?_⟩
  rw [quadratic_form_eq_neg_dot_product, symmetry_exp_ad h (Submodule.smul_mem _ _ p), ← det_pairing_change_frame (map_exp_ad_eq_conj ((2⁻¹ : ℝ) • v)) (exp_mul_exp_neg _), ← e, mulVec_mulVec x, exp_mul_exp_neg,
    one_mulVec, scaled_pairing_comm]
theorem coefficient_property_of_finite_expansion (h : x ∈ D.X) (h' : x' ∈ D.X) (l : (x - x') ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ (x - x') ≤ 0) : x = x' := by
  obtain ⟨v, e, q⟩ := mid gp h h'
  have k := det_pairing_change_frame (map_exp_ad_eq_conj (L := D.L) v) (exp_mul_exp_neg _)
  have shifted_commutator_sandwich_eq_zero := k x x
  have hm : exp (ad D.L ℝ v) *ᵥ x ∈ D.X := exp_ad_mem v h
  generalize hm' : exp (ad D.L ℝ v) *ᵥ x = m at *
  have mul_106 := k m m
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := det_pairing_change_frame (parabolic_lie_automorphism_affine (field_range_le_of_ratios_generate h).1) (intertwiner_mul_self (field_range_le_of_ratios_generate h).1) m m
  rw [← e] at mul_106
  rw [quadratic_form_eq_neg_dot_product] at q
  have := exists_base_coordinates_of_galois_stable_line gp h hm (sub_eq_zero.1 (eq_zero_of_quadratic_form_nonpos h (by
    simp only [quadratic_form_eq_neg_dot_product, mulVec_sub, sub_dotProduct, dotProduct_sub, hom_200 (field_range_le_of_ratios_generate h)] at l ⊢
    linarith [scaled_pairing_comm (L := D.L) x x', scaled_pairing_comm (L := D.L) m (affine_map_intertwines D.L x *ᵥ m)])))
  rw [e, this, hm', this]

theorem isi_100 {P : Set (transform_compatible D.n ℝ)} (cl : IsClosed P) (exists_alg_equiv_of_fixed_values : ∀ c ∈ P, ∀ u u', u * u' = 1 → u * c * u' ∈ P) (a : differential_height_family_condition D g) (definable_formula_forall_of_reindex : differential_height_family_condition D g⁻¹)
    (m : g ∈ P) : ∃ c ∈ P, ∃ c', differential_height_family_condition D c ∧ c * c' = 1 ∧ (c ∈ BoundedCentralizerWitness D → g ∈ BoundedCentralizerWitness D) ∧
      c * (affine_map_intertwines D.L D.y₀ * c' * affine_map_intertwines D.L D.y₀) = affine_map_intertwines D.L D.y₀ * c' * affine_map_intertwines D.L D.y₀ * c := by
  have h : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨g1, g2, lift_compatibility_of_intertwining, -, level_subgroup_of_matrix_and_polynomial⟩ := gp D
  obtain ⟨level_subgroup_of_matrix_and_polynomial, -, polynomial_bound_of_joint_filtration, -⟩ := level_subgroup_of_matrix_and_polynomial _ h
  obtain ⟨v, -, q, -⟩ := polynomial_bound_of_joint_filtration _ (a.2 _ h)
  obtain ⟨k, hk⟩ : ∃ k, k = exp (-ad D.L ℝ v) * g := ⟨_, rfl⟩
  have com_109 : exp (ad D.L ℝ v) * k = g := by rw [hk, ← mul_assoc, exp_mul_exp_neg, one_mul]
  have shifted_commutator_sandwich_eq_zero : differential_height_family_condition D k := hk ▸ finite_family_condition_mul (ad_neg_2 (L := D.L) v ▸ exp_ad_preserves_locus D _) a
  have mul_106 : k *ᵥ D.y₀ = D.y₀ := by rw [hk, ← mulVec_mulVec, q, mulVec_mulVec, mul_eq_one_comm.1 (exp_mul_exp_neg _), one_mulVec]
  let l : transform_compatible D.n ℝ →ₗ[ℝ] ℝ := ⟨⟨fun M => -(D.y₀ ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ M *ᵥ D.y₀), fun A B => by
    rw [add_mulVec, mulVec_add, dotProduct_add, neg_add]⟩, fun r A => by
      simp only [smul_mulVec, mulVec_smul, dotProduct_smul, smul_neg, RingHom.id_apply]⟩
  have cartier_operator_of_perfect_field : Continuous (deriv_div_sub_of_eigenvectors D D.y₀) := (continuous_sub_right _).dotProduct (continuous_const.matrix_mulVec (continuous_sub_right _))
  obtain ⟨R, hR⟩ := (exists_finite_valuation_cover_2 (fiber_matrix_pos_def D.mem) (l g) (S := {u | quadratic_forms_eq_sum_embeddings D D.y₀ u ≤ l g}) (isClosed_le (continuous_id.dotProduct
    (continuous_const.matrix_mulVec continuous_id)) continuous_const) fun _ => id).bddAbove_image cartier_operator_of_perfect_field.continuousOn
  obtain ⟨R', hR'⟩ := (level_subgroup_of_matrix_and_polynomial R).bddAbove_image (f := fun u => deriv_div_sub_of_eigenvectors D D.y₀ (u *ᵥ u *ᵥ D.y₀))
    (cartier_operator_of_perfect_field.comp (continuous_id.matrix_mulVec (continuous_id.matrix_mulVec continuous_const))).continuousOn
  have h_loc_25144 : Continuous fun s => l (s * k) := l.continuous_of_finiteDimensional.comp (continuous_mul_const k)
  obtain ⟨s, ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩, exi_136⟩ := ((level_subgroup_of_matrix_and_polynomial R').of_isClosed_subset (t := {s | s ∈ BoundedCentralizerWitness D ∧ s * k ∈ P ∧ l (s * k) ≤ l g})
    (g1.inter ((cl.preimage (continuous_mul_const k)).inter (isClosed_le h_loc_25144 continuous_const))) fun s ⟨s1, _, mul_vec_eq_zero_of_det_ne_zero⟩ => ⟨s1, by
      obtain ⟨u, e, q⟩ := mid gp h ((lift_compatibility_of_intertwining s s1).1.2 _ h)
      change -(_ ⬝ᵥ _ *ᵥ _ *ᵥ _) ≤ _ at mul_vec_eq_zero_of_det_ne_zero
      rw [← mulVec_mulVec D.y₀ s, mul_106, ← q] at mul_vec_eq_zero_of_det_ne_zero
      rw [e]; exact hR' ⟨_, ⟨g2 u, hR ⟨_, mul_vec_eq_zero_of_det_ne_zero, rfl⟩⟩, rfl⟩⟩).exists_isMinOn ⟨_, g2 v, com_109.symm ▸ m, com_109.symm ▸ le_rfl⟩ h_loc_25144.continuousOn
  obtain ⟨r1, r2, -⟩ := lift_compatibility_of_intertwining s s1
  have c1 := finite_family_condition_mul r1 shifted_commutator_sandwich_eq_zero
  have c2 := finite_family_condition_mul (finite_family_condition_mul definable_formula_forall_of_reindex (exp_ad_preserves_locus D v)) (lift_compatibility_of_intertwining _ r2).1
  have curve_point_vanishing_of_fiber_hypotheses : s * k * (g⁻¹ * exp (ad D.L ℝ v) * s⁻¹) = 1 := mul_eq_one_comm.1 (by
    rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ r1.1.1, mul_assoc, com_109, nonsing_inv_mul _ a.1.1])
  refine ⟨_, s2, _, c1, curve_point_vanishing_of_fiber_hypotheses, fun o => ?_, ?_⟩
  · rw [← com_109, ← nonsing_inv_mul_cancel_left s k r1.1.1]
    exact (lift_compatibility_of_intertwining _ (g2 v)).2.2 _ ((lift_compatibility_of_intertwining _ r2).2.2 _ o)
  have cr : ∀ w, l (ad D.L ℝ w * (s * k) + s * k * -ad D.L ℝ w) = 0 := fun w => trace_minimizer_condition _ _ _ l fun t => by
    rw [smul_neg, ← ad_smul_of_comm_ring]
    have p := exists_alg_equiv_of_fixed_values _ s2 _ _ (exp_mul_exp_neg (ad D.L ℝ (t • w)))
    rw [← ad_neg_2, mul_assoc, mul_assoc, intertwines_matrix_exp (shifted_commutator_sandwich_eq_zero.1.2 _), ← mul_assoc, ← mul_assoc] at p ⊢
    exact (le_total _ (l g)).elim (fun o => exi_136 ⟨(lift_compatibility_of_intertwining _ ((lift_compatibility_of_intertwining _ (g2 _)).2.2 _ s1)).2.2 _ (g2 _), p, o⟩) mul_vec_eq_zero_of_det_ne_zero.trans
  clear * - cr c1 c2 curve_point_vanishing_of_fiber_hypotheses gp h
  generalize s * k = c, g⁻¹ * exp (ad D.L ℝ v) * s⁻¹ = c' at *
  have t1 := symmetry_preserves_domain gp h
  have t2 := intertwiner_mul_self D.mem.1
  have integer_ring_criterion_of_saturation := mul_eq_one_comm.1 curve_point_vanishing_of_fiber_hypotheses
  have z : ad D.L ℝ D.y₀ *ᵥ (c *ᵥ D.y₀ + c' *ᵥ D.y₀) = 0 := eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) (dotProduct_eq_zero _ fun w => by
    have e : -(D.y₀ ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ (ad D.L ℝ w * c + c * -ad D.L ℝ w) *ᵥ D.y₀) = 0 := cr w
    have e1 := det_pairing_change_frame c1.1.2 curve_point_vanishing_of_fiber_hypotheses (c' *ᵥ D.y₀) (ad D.L ℝ w *ᵥ D.y₀)
    have e2 := ad_skew_adjoint (L := D.L) D.y₀ w (c *ᵥ D.y₀ + c' *ᵥ D.y₀)
    rw [mulVec_mulVec D.y₀ c c', curve_point_vanishing_of_fiber_hypotheses, one_mulVec, scaled_pairing_comm (c' *ᵥ _)] at e1
    rw [ad_mul_vec_eq_neg_swap, neg_dotProduct, mulVec_add (scaled_mul_mem_filtration _ _), dotProduct_add, ad_skew_adjoint w D.y₀ (c *ᵥ _)] at e2
    rw [mul_neg, add_mulVec, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_neg, dotProduct_add,
      dotProduct_neg] at e
    rw [dotProduct_comm]; linarith)
  have map_zeta_ratio_inv_action : affine_map_intertwines D.L D.y₀ *ᵥ (c *ᵥ D.y₀ + c' *ᵥ D.y₀) = c *ᵥ D.y₀ + c' *ᵥ D.y₀ := by
    rw [affine_map_intertwines, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z, mulVec_zero, smul_zero, add_zero, one_mulVec]
  have determinant_product_equations_of_fintype := coefficient_property_of_finite_expansion gp (c1.2 _ h) (t1.2 _ (c2.2 _ h)) (by
    have e : 0 ≤ quadratic_forms_eq_sum_embeddings D D.y₀ (c *ᵥ D.y₀ - affine_map_intertwines D.L D.y₀ *ᵥ c' *ᵥ D.y₀) := (fiber_matrix_pos_def D.mem).posSemidef.dotProduct_mulVec_nonneg _
    rw [mulVec_add] at map_zeta_ratio_inv_action
    rwa [quadratic_form_eq_neg_dot_product, mulVec_sub (affine_map_intertwines _ _), hom_200 D.mem, sub_eq_sub_iff_add_eq_add.2 map_zeta_ratio_inv_action, neg_nonneg] at e)
  have unit_equation_ratio_height_le := congrArg (affine_map_intertwines D.L) determinant_product_equations_of_fintype
  rw [SurjectiveParabolicLieEndomorphism.affine_map_intertwines c1.1.2 curve_point_vanishing_of_fiber_hypotheses, SurjectiveParabolicLieEndomorphism.affine_map_intertwines t1.1.2 t2, SurjectiveParabolicLieEndomorphism.affine_map_intertwines c2.1.2 integer_ring_criterion_of_saturation] at unit_equation_ratio_height_le
  linear_combination (norm := noncomm_ring) unit_equation_ratio_height_le * affine_map_intertwines D.L D.y₀ + affine_map_intertwines D.L D.y₀ * c' * affine_map_intertwines D.L D.y₀ * c * t2

theorem idempotent_fixed_of_congruence (T : Subgroup ℂˣ) (hT : ∀ u ∈ T, ∀ d, 0 < d → u ^ d = 1 → u = 1) {P : Set (transform_compatible D.n ℝ)} (cl : IsClosed P)
    (exists_alg_equiv_of_fixed_values : ∀ c ∈ P, ∀ u u', u * u' = 1 → u * c * u' ∈ P) (ev : ∀ c ∈ P, ∀ a ∈ IntegralMatrixHypotheses (complex_of_rooted_direction_system c), ∃ u ∈ T, ↑u = a) (a : differential_height_family_condition D g)
    (definable_formula_forall_of_reindex : differential_height_family_condition D g⁻¹) (m : g ∈ P) : g ∈ BoundedCentralizerWitness D := by
  obtain ⟨c, m, c', r, i, o, k⟩ := isi_100 gp cl exists_alg_equiv_of_fixed_values a definable_formula_forall_of_reindex m
  have t1 := parabolic_lie_automorphism_affine D.mem.1
  have t2 := intertwiner_mul_self D.mem.1
  obtain ⟨n1, d⟩ := exists_invertible_matrix_of_composition (pos_of_finite_size D.mem) (c := complex_of_rooted_direction_system c) (c' := complex_of_rooted_direction_system (affine_map_intertwines D.L D.y₀ * c' * affine_map_intertwines D.L D.y₀)) (by
    rw [complex_cast_conj_transpose, ← map_mul, ← map_mul, finite_type_of_open_fiber_point]
    congr 1
    linear_combination (norm := noncomm_ring) scaled_mul_mem_filtration D.L ℝ * t2 * c' * affine_map_intertwines D.L D.y₀ + cᵀ * scaled_mul_mem_filtration D.L ℝ * i * affine_map_intertwines D.L D.y₀ -
      SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration r.1.2 i * c' * affine_map_intertwines D.L D.y₀) (by rw [← map_mul, k, map_mul _ _ c])
  obtain ⟨φ, hφ⟩ := exists_valuation_unit_family T hT (eval_eq_sum_bounded_exponents (complex_of_rooted_direction_system c)) (ev c m)
  have z : ∀ a ∈ IntegralMatrixHypotheses (complex_of_rooted_direction_system c), a ≠ 0 := fun a ha => (hφ a ha).1 ▸ exp_ne_zero _
  have eta_100 : ∀ a ∈ IntegralMatrixHypotheses (complex_of_rooted_direction_system c), ∀ b ∈ IntegralMatrixHypotheses (complex_of_rooted_direction_system c), (Real.log ‖a * b‖ : ℂ) = Real.log ‖a‖ + Real.log ‖b‖ := fun a ha b hb => by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (z a ha)) (norm_ne_zero_iff.2 (z b hb)), ofReal_add]
  have st : ∀ (a : ℂ) v, complex_of_rooted_direction_system c *ᵥ v = a • v → complex_of_rooted_direction_system c *ᵥ star v = star a • star v := fun a v e => by
    rw [← star_smul, ← e, star_mul_vec, map_conj_eq_self]
  obtain ⟨A, a1, a2⟩ := aev_100 D.mem (parabolic_lie_automorphism_transform r.1.2) d (ψ := fun a => Real.log ‖a‖) eta_100 (g := 1) (fun x => by simp) (mul_one _) fun a _ =>
    ⟨star a, by rw [norm_star]; exact (conj_ofReal _).symm, fun v e => by rw [map_one, one_mulVec, st a v e]⟩
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := aev_100 D.mem (parabolic_lie_automorphism_transform r.1.2) d (ψ := fun a => φ a - Real.log ‖a‖) (fun a ha b hb => by
    rw [(hφ a ha).2.2 b hb, eta_100 a ha b hb]; ring) t1 t2 fun a ha => ⟨a⁻¹, by
      have : Real.log ‖a‖ = (φ a).re := by rw [← Real.log_exp (φ a).re, ← norm_exp, (hφ a ha).1]
      rw [(hφ a ha).2.1, norm_inv, Real.log_inv, this]
      apply Complex.ext <;> simp, fun v e => by
      have := congrArg (complex_of_rooted_direction_system (c * affine_map_intertwines D.L D.y₀) *ᵥ ·) (n1 _ _ (st a v e))
      simp only [mulVec_mulVec, ← map_mul, star_star, mulVec_smul] at this ⊢
      rw [show c * affine_map_intertwines D.L D.y₀ * (affine_map_intertwines D.L D.y₀ * c' * affine_map_intertwines D.L D.y₀) = affine_map_intertwines D.L D.y₀ by
        linear_combination (norm := noncomm_ring) c * t2 * c' * affine_map_intertwines D.L D.y₀ + i * affine_map_intertwines D.L D.y₀] at this
      rw [this, inv_smul_smul₀ (z a ha)]⟩
  rw [map_one, one_mulVec] at a1
  obtain ⟨A, rfl⟩ := logarithmic_size_estimate a1
  have e : complex_of_rooted_direction_system c = complex_of_rooted_direction_system (exp (ad D.L ℝ A)) * exp (ad D.L ℂ Z) := d.ext fun a ha v ev => by
    rw [← mulVec_mulVec, determinant_product_equations_of_fintype a v ev, mulVec_smul, complex_cast_exp_ad, a2 a v ev, smul_smul, ← Complex.exp_add, sub_add_cancel, (hφ a ha).1, ev]
  have e' : exp (ad D.L ℂ Z) = complex_of_rooted_direction_system (exp (-ad D.L ℝ A) * c) := by
    rw [map_mul, e, ← mul_assoc, ← map_mul, mul_eq_one_comm.1 (exp_mul_exp_neg (ad D.L ℝ A)), map_one, one_mul]
  have h : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have cm := intertwine_conjugate_exp_ad t1 map_zeta_ratio_inv_action
  rw [e', map_conj_eq_self, ← map_mul, ← map_mul] at cm
  obtain ⟨x, hx⟩ := exists_real_adjoint_exponential D.mem map_zeta_ratio_inv_action (e' ▸ (complexify_mul_vec_1 _ _).symm.trans (congrArg block_mem_lie_algebra_iff (exists_base_coordinates_of_galois_stable_line gp h
    ((finite_family_condition_mul (ad_neg_2 (L := D.L) A ▸ exp_ad_preserves_locus D _) r).2 _ h) (by rw [mulVec_mulVec, valuation_estimate_injective cm, ← mulVec_mulVec, affine_matrix_mul_vec_self]))))
  rw [hx, ← map_mul] at e
  exact o (valuation_estimate_injective e ▸ ((gp D).2.2.1 _ ((gp D).2.1 A)).2.2 _ ((gp D).2.1 x))

theorem exists_idempotent_decomposition {α : transform_compatible D.n ℚ} {q : ℕ} (i : D.OrderedFamilyIso D α) (c : q.Coprime 3) (h : IsIntegral ℤ (((q : ℚ) / 3) • (α - 1))) :
    bifiltration_and_deriv_compatibility_of_over α ∈ BoundedCentralizerWitness D := by
  obtain ⟨p, p1, p2⟩ := h
  have triple_sub_one_mul_eq_zero : ∀ b : ℂ, IsIntegral ℤ b → 1 + 3 * b ≠ 0 := fun b hb => by
    simpa using (analytic_matrix_data.IntegralPolynomial_3.is_unit_of_three_not_dvd 1 (by norm_num) b hb).ne_zero
  have ite_102 : IsIntegral ℤ (3 : ℂ) := by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := 3)
  let T : Subgroup ℂˣ := {
    carrier := {u | ∃ a b : ℂ, IsIntegral ℤ a ∧ IsIntegral ℤ b ∧ u * (1 + 3 * b) = 1 + 3 * a}
    one_mem' := ⟨0, 0, isIntegral_zero, isIntegral_zero, one_mul _⟩
    mul_mem' := fun {u v} ⟨a, b, ha, hb, e⟩ ⟨a', b', ha', hb', e'⟩ => ⟨_, _, (ha.add ha').add (ite_102.mul (ha.mul ha')),
      (hb.add hb').add (ite_102.mul (hb.mul hb')), by
        rw [Units.val_mul]; linear_combination (v * (1 + 3 * b')) * e + (1 + 3 * a) * e'⟩
    inv_mem' := fun ⟨a, b, ha, hb, e⟩ => ⟨b, a, hb, ha, by rw [← e, Units.inv_mul_cancel_left]⟩ }
  obtain ⟨m, hm⟩ : ∃ m : ℕ, q ^ 2 = 1 + 3 * m := ⟨q ^ 2 / 3, by
    have := (Nat.coprime_comm.trans Nat.prime_three.coprime_iff_not_dvd).1 c
    have : q % 3 = 1 ∨ q % 3 = 2 := by omega
    have : q ^ 2 % 3 = 1 := by rcases this with h | h <;> simp [Nat.pow_mod, h]
    omega⟩
  have hm' : (q : ℂ) ^ 2 = 1 + 3 * m := by exact_mod_cast hm
  have r : differential_height_family_condition D (bifiltration_and_deriv_compatibility_of_over α) := ⟨⟨by
    have : α.det ≠ 0 := ((isUnit_iff_isUnit_det α).1 (linearIndependent_rows_iff_isUnit.1 (by
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
      exact i.1.symm.trans (rank_eq_finrank_span_row α)))).ne_zero
    exact IsUnit.mk0 _ fun z => this (Rat.cast_eq_zero.1 (((Rat.castHom ℝ).map_det α).trans z)), hom_intertwines_ad i.2.2⟩, i.2.2.2⟩
  refine idempotent_fixed_of_congruence gp T (fun u ⟨a, b, ha, hb, e⟩ d d0 o => ?_) (P := {c | Polynomial.aeval (((q : ℝ) / 3) • (c - 1)) p = 0})
    (isClosed_eq (p.continuous_aeval.comp ((continuous_sub_right 1).const_smul ((q : ℝ) / 3))) continuous_const)
    (fun c (hc : _ = _) u u' e => ?_) (fun c (hc : _ = _) a ⟨v, z, e⟩ => ?_) r (analytic_on_complex_ball.P.finite_family_inv r) ?_
  · obtain rfl := analytic_matrix_data.IntegralPolynomial_3.leading_term_eq_neg_sum_of_root_1 d d0 a b ha hb (by rw [← e, mul_pow, ← Units.val_pow_eq_pow_val, o, Units.val_one, one_mul])
    exact Units.ext (mul_right_cancel₀ (triple_sub_one_mul_eq_zero a ha) (e.trans (one_mul _).symm))
  · have e' := mul_eq_one_comm.1 e
    let f : transform_compatible D.n ℝ →+* transform_compatible D.n ℝ := ⟨⟨⟨fun A => u * A * u', by rw [mul_one, e]⟩, fun A B => by
      linear_combination (norm := noncomm_ring) -u * A * e' * B * u'⟩, by simp, fun A B => by noncomm_ring⟩
    have := Polynomial.aeval_algHom_apply f.toIntAlgHom (((q : ℝ) / 3) • (c - 1)) p
    rw [hc, map_zero] at this
    refine Eq.trans (congrArg (Polynomial.aeval · p) ?_) this
    change _ = u * _ * u'
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, e]
  · have := Polynomial.aeval_algHom_apply (complex_of_rooted_direction_system (n := D.n)).toIntAlgHom (((q : ℝ) / 3) • (c - 1)) p
    rw [hc, map_zero] at this
    have e2 := polynomial_intertwine_of_linear (c := complex_of_rooted_direction_system (((q : ℝ) / 3) • (c - 1))) (a := q / 3 * (a - 1)) (v := v) (by
      rw [show complex_of_rooted_direction_system (((q : ℝ) / 3) • (c - 1)) = ((q : ℂ) / 3) • complex_of_rooted_direction_system (c - 1) from Matrix.ext fun _ _ => by simp, map_sub, map_one,
        smul_mulVec, sub_mulVec, one_mulVec, e, mul_smul, sub_smul, one_smul]) p
    have b : IsIntegral ℤ ((q : ℂ) / 3 * (a - 1)) := ⟨p, p1, (smul_eq_zero.1 (e2.symm.trans
      ((congrArg (· *ᵥ v) this).trans (zero_mulVec v)))).resolve_right z⟩
    have b' := (isIntegral_natCast (R := ℤ) (B := ℂ) m).add ((isIntegral_natCast q).mul b)
    have spe_100 : a * (1 + 3 * m) = 1 + 3 * (m + q * (q / 3 * (a - 1))) := by linear_combination (1 - a) * hm'
    exact ⟨Units.mk0 a (left_ne_zero_of_mul (spe_100 ▸ triple_sub_one_mul_eq_zero _ b')), ⟨_, _, b', isIntegral_natCast m, spe_100⟩, rfl⟩
  · have := Polynomial.aeval_algHom_apply (Rat.castHom ℝ).mapMatrix.toIntAlgHom (((q : ℚ) / 3) • (α - 1)) p
    rw [(Polynomial.aeval_def _ p).trans p2, map_zero] at this
    refine Eq.trans (congrArg (Polynomial.aeval · p) (Matrix.ext fun i j => ?_)) this
    by_cases h : i = j <;> simp [bifiltration_and_deriv_compatibility_of_over, h]

theorem exists_period_isogeny_data_1 : polynomial_differentiation_condition_1.ideal_factorization_condition_1 := fun _ _ _ i c h _ _ w => w _ (exists_idempotent_decomposition gp i c h)
theorem split_frame_polynomial_bound : is_adjoint_weight_basis.differential_integrality_property ∧ polynomial_differentiation_condition_1.differential_integrality_property := ⟨fun _ _ _ _ => exists_idempotent_decomposition gp, fun D α q _ _ i c h => exists_idempotent_decomposition gp i c (by
  choose k hk using h
  have := (Algebra.IsIntegral.isIntegral (R := ℤ) (of fun i j => ((α - 1) i j / 3).num * k i j : transform_compatible D.n ℤ)).map
    (Int.castRingHom ℚ).mapMatrix.toIntAlgHom
  convert this using 1
  ext i j
  have e := Rat.mul_den_eq_num ((α - 1) i j / 3)
  have e' : (q : ℚ) = _ * _ := (congrArg Nat.cast (hk i j)).trans (Nat.cast_mul _ _)
  change _ * _ = ((_ * _ : ℤ) : ℚ)
  push_cast
  rw [← e]
  linear_combination (α - 1) i j / 3 * e')⟩
end finite_scale_index.AdmissibleHeightParameters

import Mathlib
import P.LieRepresentationOfAdjointGeneration_M35830
set_option autoImplicit false

noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix Complex
open W hiding has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open MeasureTheory Metric

theorem ad_bracket_eq_commutator_4 {n : ℕ} (L : IntegralLieBracket n) (R : Type) [CommRing R] (x y : Fin n → R) :
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have hj : ∀ i j a b, (∑ l, ((L.c i a l : ℤ) : R) * ((L.c j l b : ℤ) : R)) -
      ∑ l, ((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R) = ∑ k, ((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R) := by
    intro i j a b
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => ((M a b : ℤ) : R)) (L.jac i j)
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
    push_cast at h
    exact h
  ext a b
  simp only [ad, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]
  have e1 : ∀ l, (∑ i, x i * ((L.c i a l : ℤ) : R)) * (∑ j, y j * ((L.c j l b : ℤ) : R)) =
      ∑ i, ∑ j, x i * y j * (((L.c i a l : ℤ) : R) * ((L.c j l b : ℤ) : R)) := by
    intro l; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∀ l, (∑ j, y j * ((L.c j a l : ℤ) : R)) * (∑ i, x i * ((L.c i l b : ℤ) : R)) =
      ∑ i, ∑ j, x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R)) := by
    intro l; rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e1, e2]
  rw [Finset.sum_comm (f := fun l i => ∑ j, x i * y j * _), Finset.sum_comm (f := fun l i => ∑ j, x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R)))]
  rw [← Finset.sum_sub_distrib]
  have spe_100 : ∀ i, (∑ l, ∑ j, x i * y j * (((L.c i a l : ℤ) : R) * ((L.c j l b : ℤ) : R))) -
      ∑ l, ∑ j, x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R)) =
      ∑ j, x i * y j * ∑ k, ((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R) := by
    intro i
    rw [Finset.sum_comm, Finset.sum_comm (f := fun l j => x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R))),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, hj]
  simp only [spe_100]
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc (∑ k, ∑ j, ∑ i, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R))
      = ∑ k, ∑ i, ∑ j, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring

section h_arg_1737
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)

theorem projector_mem_i_eigenspace (hA : A ^ 3 = -A) (v : Fin n → ℂ) :
    A *ᵥ ((-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v) = I • ((-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v) := by
  have h3 : A *ᵥ (A *ᵥ (A *ᵥ v)) = -(A *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← neg_mulVec, ← hA, pow_succ, pow_two]
  ext j
  simp only [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_neg, mulVec_smul, mulVec_add, h3,
    Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination ((A *ᵥ v) j / 2) * I_sq

theorem mul_vec_neg_imaginary_projection (hA : A ^ 3 = -A) (v : Fin n → ℂ) :
    A *ᵥ (((2 : ℂ)⁻¹ • (I • A - A ^ 2)) *ᵥ v) = -I • (((2 : ℂ)⁻¹ • (I • A - A ^ 2)) *ᵥ v) := by
  have h3 : A *ᵥ (A *ᵥ (A *ᵥ v)) = -(A *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← neg_mulVec, ← hA, pow_succ, pow_two]
  ext j
  simp only [sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_sub, mulVec_smul, h3,
    Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_smul]
  linear_combination ((A *ᵥ v) j / 2) * I_sq

theorem projector_fix_i_eigenvector (v : Fin n → ℂ) (h : A *ᵥ v = I • v) : (-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v = v := by
  have h2 : A *ᵥ (A *ᵥ v) = (I * I) • v := by rw [h, mulVec_smul, h, smul_smul]
  ext j
  simp only [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, mulVec_neg, h, Pi.neg_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination (-v j) * I_sq

theorem neg_projector_fix_neg_i_eigenvector (v : Fin n → ℂ) (h : A *ᵥ v = -I • v) : ((2 : ℂ)⁻¹ • (I • A - A ^ 2)) *ᵥ v = v := by
  have h2 : A *ᵥ (A *ᵥ v) = (I * I) • v := by rw [h, mulVec_smul, h, smul_smul]; ring_nf
  ext j
  simp only [sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, mulVec_neg, h, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, neg_smul, Pi.neg_apply]
  linear_combination (-v j) * I_sq

theorem projector_kill_kernel (v : Fin n → ℂ) (h : A *ᵥ v = 0) : (-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v = 0 := by
  simp [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h]

theorem projector_kill_neg_i_eigenvector (v : Fin n → ℂ) (h : A *ᵥ v = -I • v) : (-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v = 0 := by
  have h2 : A *ᵥ (A *ᵥ v) = (I * I) • v := by rw [h, mulVec_smul, h, smul_smul]; ring_nf
  ext j
  simp only [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, mulVec_neg, h, Pi.neg_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, neg_smul, Pi.zero_apply]
  ring

end h_arg_1737

section h_arg_13524
variable (D : IsHypersurfacePresentation)

theorem ad_complexify (y : complex_coordinate_condition D.n ℝ) : ad D.L ℂ (block_mem_lie_algebra_iff y) = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := by
  ext a b
  simp [ad, Matrix.sum_apply, block_mem_lie_algebra_iff]

theorem complex_structure_cube_eq_neg {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ homogeneous_system_of_integral_extension D.L) : D.complex_structure_intertwine y ^ 3 = -D.complex_structure_intertwine y := by
  have h : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := hy.1
  show ad D.L ℂ (block_mem_lie_algebra_iff y) ^ 3 = -ad D.L ℂ (block_mem_lie_algebra_iff y)
  rw [ad_complexify, ← map_pow, h, map_neg]

theorem ad_smul_2 {n : ℕ} (L : IntegralLieBracket n) (c : ℂ) (x : Fin n → ℂ) : ad L ℂ (c • x) = c • ad L ℂ x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem ad_mul_vec_self_3 {n : ℕ} (L : IntegralLieBracket n) (x : Fin n → ℂ) : ad L ℂ x *ᵥ x = 0 := by
  ext k
  simp only [ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Pi.zero_apply]
  have e : ∑ j, (∑ i, x i * ((L.c i k j : ℤ) : ℂ)) * x j = ∑ j, ∑ i, x i * x j * ((L.c i k j : ℤ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have hS : (∑ j, ∑ i, x i * x j * ((L.c i k j : ℤ) : ℂ)) = -∑ j, ∑ i, x i * x j * ((L.c i k j : ℤ) : ℂ) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt j i k]; push_cast; ring
  linear_combination hS / 2

theorem pm_mul_vec_idempotent {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ homogeneous_system_of_integral_extension D.L) (v : complex_coordinate_condition D.n ℂ) :
    D.pm y *ᵥ (D.pm y *ᵥ v) = D.pm y *ᵥ v :=
  neg_projector_fix_neg_i_eigenvector (D.complex_structure_intertwine y) _ (mul_vec_neg_imaginary_projection (D.complex_structure_intertwine y) (complex_structure_cube_eq_neg D hy) v)

theorem pm_co_basepoint {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ homogeneous_system_of_integral_extension D.L) : D.pm D.y₀ *ᵥ D.co D.y₀ x = D.co D.y₀ x := by
  have i0 := pm_mul_vec_idempotent D D.mem
  have reindex_sigma_of_admissible := pm_mul_vec_idempotent D hx
  set entry_condition := D.pm D.y₀ with h_ne_zero_368
  set h_loc_10924 := D.pm x with hQx
  set T := h_loc_10924 * entry_condition + (1 - h_loc_10924) * (1 - entry_condition) with hT
  set c := block_mem_lie_algebra_iff D.y₀
  set u := T⁻¹ *ᵥ (h_loc_10924 *ᵥ c) with hu
  suffices hu' : entry_condition *ᵥ u = u by
    show entry_condition *ᵥ (I • u) = I • u
    rw [mulVec_smul, hu']
  by_cases h_loc_10579 : IsUnit T.det
  · have h_loc_23 : T *ᵥ u = h_loc_10924 *ᵥ c := by
      rw [hu, mulVec_mulVec, mul_nonsing_inv _ h_loc_10579, one_mulVec]
    set a := entry_condition *ᵥ u with ha
    set w := u - a with hw
    have h_loc_6190 : h_loc_10924 *ᵥ a + (w - h_loc_10924 *ᵥ w) = h_loc_10924 *ᵥ c := by
      rw [← h_loc_23, hT, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]
    have hQa : h_loc_10924 *ᵥ a = h_loc_10924 *ᵥ c := by
      have := congrArg (h_loc_10924 *ᵥ ·) h_loc_6190
      simp only [mulVec_add, mulVec_sub, reindex_sigma_of_admissible] at this
      simpa using this
    have h1 : w - h_loc_10924 *ᵥ w = 0 := by
      have := h_loc_6190; rw [hQa] at this; simpa using this
    have h_mem_1677 : entry_condition *ᵥ w = 0 := by rw [hw, mulVec_sub, ha, i0, sub_self]
    have h_loc_15221 : T *ᵥ w = 0 := by
      rw [hT, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, h_mem_1677,
        mulVec_zero, zero_add, sub_zero, h1]
    have hw0 : w = 0 := by
      have := congrArg (T⁻¹ *ᵥ ·) h_loc_15221
      simpa [mulVec_mulVec, nonsing_inv_mul _ h_loc_10579] using this
    exact (sub_eq_zero.1 hw0).symm
  · rw [hu, nonsing_inv_apply_not_isUnit _ h_loc_10579, zero_mulVec, mulVec_zero]

theorem complex_structure_co_basepoint {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ homogeneous_system_of_integral_extension D.L) :
    D.complex_structure_intertwine D.y₀ *ᵥ D.co D.y₀ x = -I • D.co D.y₀ x := by
  have h := mul_vec_neg_imaginary_projection (D.complex_structure_intertwine D.y₀) (complex_structure_cube_eq_neg D D.mem) (D.co D.y₀ x)
  have hc := pm_co_basepoint D hx
  change D.complex_structure_intertwine D.y₀ *ᵥ (D.pm D.y₀ *ᵥ D.co D.y₀ x) = -I • (D.pm D.y₀ *ᵥ D.co D.y₀ x) at h
  rwa [hc] at h

theorem basepoint_annihilator_invariant {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ homogeneous_system_of_integral_extension D.L) :
    D.exi_101 D.y₀ * D.e2 (D.co D.y₀ x) * D.exi_101 D.y₀ = D.exi_101 D.y₀ := by
  set A := D.complex_structure_intertwine D.y₀ with hA
  set Z := D.co D.y₀ x
  set P := D.exi_101 D.y₀ with hP
  have complex_derivative_eq := complex_structure_cube_eq_neg D D.mem
  have h_le_1240 : A *ᵥ Z = -I • Z := complex_structure_co_basepoint D hx
  have hcomm : A * ad D.L ℂ Z = -I • ad D.L ℂ Z + ad D.L ℂ Z * A := by
    have hj := ad_bracket_eq_commutator_4 D.L ℂ (block_mem_lie_algebra_iff D.y₀) Z
    change ad D.L ℂ (A *ᵥ Z) = A * ad D.L ℂ Z - ad D.L ℂ Z * A at hj
    rw [h_le_1240, ad_smul_2] at hj
    rw [hj]; abel
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [Matrix.toLin'_apply]
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  set u := P *ᵥ v with hu
  have h_loc_504 : A *ᵥ u = I • u := projector_mem_i_eigenspace A complex_derivative_eq v
  have h_loc_14659 : P *ᵥ u = u := projector_fix_i_eigenvector A u h_loc_504
  set t := ad D.L ℂ Z *ᵥ u with ht
  have h_loc_14065 : A *ᵥ t = 0 := by
    rw [ht, mulVec_mulVec, hcomm, add_mulVec, smul_mulVec, ← mulVec_mulVec, h_loc_504, mulVec_smul]
    simp
  have h_loc_11712 : P *ᵥ t = 0 := projector_kill_kernel A t h_loc_14065
  set s := ad D.L ℂ Z *ᵥ t with hs
  have hAs : A *ᵥ s = -I • s := by
    rw [hs, mulVec_mulVec, hcomm, add_mulVec, smul_mulVec, ← mulVec_mulVec, h_loc_14065, mulVec_zero, add_zero]
  have hPs : P *ᵥ s = 0 := projector_kill_neg_i_eigenvector A s hAs
  have hE : D.e2 Z *ᵥ u = u + t + (2 : ℂ)⁻¹ • s := by
    simp only [IsHypersurfacePresentation.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    rfl
  rw [hE, mulVec_add, mulVec_add, mulVec_smul, h_loc_14659, h_loc_11712, hPs, smul_zero, add_zero, add_zero]

theorem kernel_generator_basepoint_eq_one : exists_bounded_integer_kernel_generators D D.y₀ = 1 := by
  have h0 : D.pm D.y₀ *ᵥ block_mem_lie_algebra_iff D.y₀ = 0 := by
    simp only [IsHypersurfacePresentation.pm, IsHypersurfacePresentation.complex_structure_intertwine, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_mul_vec_self_3, mulVec_zero,
      smul_zero, sub_zero]
  have hc : D.co D.y₀ D.y₀ = 0 := by
    simp only [IsHypersurfacePresentation.co, h0, mulVec_zero, smul_zero]
  simp only [analytic_on_complex_ball.exists_bounded_integer_kernel_generators, hc, star_zero, neg_zero, IsHypersurfacePresentation.e2]
  simp [ad]

theorem automorphy_factor_at_base_eq_one {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ homogeneous_system_of_integral_extension D.L) : D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D D.y₀) x = 1 := by
  simp only [IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, kernel_generator_basepoint_eq_one, Matrix.mul_one, basepoint_annihilator_invariant D hx, add_sub_cancel, det_one]

theorem inner_product_basepoint_eq_one : sum_100 D D.y₀ = 1 := by
  simp only [analytic_on_complex_ball.sum_100, automorphy_factor_at_base_eq_one D D.mem, norm_one]

theorem adjoint_generation_at_basepoint {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ homogeneous_system_of_integral_extension D.L) : lie_representation_of_adjoint_generation D x D.y₀ = sum_100 D x := by
  simp only [lie_representation_of_adjoint_generation, inner_product_basepoint_eq_one, automorphy_factor_at_base_eq_one D hx, norm_one, one_pow, div_one, mul_one]

end h_arg_13524

section h_arg_10616
variable (D : IsHypersurfacePresentation)

theorem mem_integral_system_of_mem_domain {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) : x ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hx

theorem basepoint_mem_domain : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem

theorem finite_family_of_centralizer {g : transform_compatible D.n ℝ} (hg : g ∈ BoundedCentralizerWitness D) : differential_height_family_condition D g :=
  connectedComponentIn_subset {g : transform_compatible D.n ℝ | differential_height_family_condition D g} 1 hg

theorem inner_product_bound_pos (finite_fiber_closure_1 : finite_fiber_closure) {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) : 0 < sum_100 D x := by
  obtain ⟨c, -, h⟩ := finite_fiber_closure_1 D.n
  have := (h D le_rfl x hx D.y₀ (basepoint_mem_domain D)).1
  rwa [adjoint_generation_at_basepoint D (mem_integral_system_of_mem_domain D hx)] at this

theorem adjoint_pairing_invariant (h_loc_5254 : zilber_pink_height_conjecture) (finite_fiber_closure_1 : finite_fiber_closure) {g : transform_compatible D.n ℝ} (hg : differential_height_family_condition D g) {x y : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X)
    (hy : y ∈ D.X) : lie_representation_of_adjoint_generation D (g *ᵥ x) (g *ᵥ y) = lie_representation_of_adjoint_generation D x y := by
  have e1 := ((h_loc_5254 D y hy).2.2.1 x hx).2.2.2 g hg
  have e2 := ((h_loc_5254 D x hx).2.2.1 x hx).2.2.2 g hg
  have h_loc_9570 := ((h_loc_5254 D y hy).2.2.1 y hy).2.2.2 g hg
  have spe_100 := (h_loc_5254 D x hx).2.1
  have h_loc_11365 := (h_loc_5254 D y hy).2.1
  have finite_prime_condition_of_max_valuation_diff := (h_loc_5254 D (g *ᵥ x) (hg.2 x hx)).2.1
  have h_loc_12115 := (h_loc_5254 D (g *ᵥ y) (hg.2 y hy)).2.1
  rw [finite_prime_condition_of_max_valuation_diff, spe_100] at e2
  rw [h_loc_12115, h_loc_11365] at h_loc_9570
  have power_growth_estimate_of_le_pow := congrArg (‖·‖) e2
  have h_loc_19741 := congrArg (‖·‖) h_loc_9570
  have n1 := congrArg (‖·‖) e1
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs] at n1 power_growth_estimate_of_le_pow h_loc_19741
  have exists_uniform_factorial_threshold := inner_product_bound_pos D finite_fiber_closure_1 hx
  have gy := inner_product_bound_pos D finite_fiber_closure_1 hy
  have h_loc_14510 := (inner_product_bound_pos D finite_fiber_closure_1 (hg.2 x hx)).le
  have h_loc_17992 := (inner_product_bound_pos D finite_fiber_closure_1 (hg.2 y hy)).le
  rw [abs_of_nonneg h_loc_14510, abs_of_pos exists_uniform_factorial_threshold] at power_growth_estimate_of_le_pow
  rw [abs_of_nonneg h_loc_17992, abs_of_pos gy] at h_loc_19741
  set a := ‖ad_intertwine_mul_vec D g x‖
  set b := ‖ad_intertwine_mul_vec D g y‖
  have ha : a ≠ 0 := by rintro h; rw [h] at power_growth_estimate_of_le_pow; simp at power_growth_estimate_of_le_pow; linarith
  have hb : b ≠ 0 := by rintro h; rw [h] at h_loc_19741; simp at h_loc_19741; linarith
  simp only [lie_representation_of_adjoint_generation]
  rw [← power_growth_estimate_of_le_pow, ← h_loc_19741, ← n1]
  have hab : (a * b) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero ha hb)
  rw [show sum_100 D (g *ᵥ x) * a * a * (sum_100 D (g *ᵥ y) * b * b) = sum_100 D (g *ᵥ x) * sum_100 D (g *ᵥ y) * (a * b) ^ 2 by ring,
    show (‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D (g *ᵥ y)) (g *ᵥ x)‖ * a * b) ^ 2 = ‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D (g *ᵥ y)) (g *ᵥ x)‖ ^ 2 * (a * b) ^ 2 by ring,
    mul_div_mul_right _ _ hab]

theorem one_add_pow_le_linear (m : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 + t) ^ m ≤ 1 + 2 ^ m * t := by
  have : (1 + t) ^ m ≤ 1 + (2 ^ m - 1) * t := by
    induction m with
    | zero => simp
    | succ k ih =>
      have h2 : (0 : ℝ) ≤ 2 ^ k - 1 := by have := one_le_pow₀ (M₀ := ℝ) (a := 2) (n := k) (by norm_num); linarith
      calc (1 + t) ^ (k + 1) = (1 + t) ^ k * (1 + t) := pow_succ _ _
        _ ≤ (1 + (2 ^ k - 1) * t) * (1 + t) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ ≤ 1 + (2 ^ (k + 1) - 1) * t := by
          rw [pow_succ]; nlinarith [mul_nonneg h2 (mul_nonneg h0 (sub_nonneg.2 h1))]
  linarith

end h_arg_10616

section h_arg_10660
variable (D : IsHypersurfacePresentation)

def lie_word_norm (g : Mie_100 D.n) : ℝ := deriv_div_sub_of_eigenvectors D D.y₀ (of g *ᵥ D.y₀)

theorem continuous_lie_word_norm : Continuous (lie_word_norm D) := by
  have wed_100 : Continuous fun g : Mie_100 D.n => (of g *ᵥ D.y₀ - D.y₀) :=
    ((continuous_id (X := Mie_100 D.n)).matrix_mulVec continuous_const).sub continuous_const
  exact wed_100.dotProduct (continuous_const.matrix_mulVec wed_100)

theorem quadratic_forms_eq_sum_embeddings_nonneg {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ homogeneous_system_of_integral_extension D.L) (v : complex_coordinate_condition D.n ℝ) : 0 ≤ quadratic_forms_eq_sum_embeddings D y v := by
  have h : (D.exists_exponential_summability y).PosDef := hy.2
  have := h.posSemidef.dotProduct_mulVec_nonneg v
  simpa [quadratic_forms_eq_sum_embeddings] using this

noncomputable def measure_index_2 (finite_fiber_closure_1 : finite_fiber_closure) : ℕ := Classical.choose (finite_fiber_closure_1 D.n)

theorem measure_index_pos (finite_fiber_closure_1 : finite_fiber_closure) : 0 < measure_index_2 D finite_fiber_closure_1 := (Classical.choose_spec (finite_fiber_closure_1 D.n)).1

theorem adjoint_pairing_pos (finite_fiber_closure_1 : finite_fiber_closure) {x y : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) : 0 < lie_representation_of_adjoint_generation D x y :=
  ((Classical.choose_spec (finite_fiber_closure_1 D.n)).2 D le_rfl x hx y hy).1

theorem pairing_mul_scaled_dist_le_one (finite_fiber_closure_1 : finite_fiber_closure) {x y : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x / measure_index_2 D finite_fiber_closure_1) ≤ 1 :=
  ((Classical.choose_spec (finite_fiber_closure_1 D.n)).2 D le_rfl x hx y hy).2.1

theorem one_le_pairing_mul_dist_pow (finite_fiber_closure_1 : finite_fiber_closure) {x y : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    1 ≤ lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x) ^ measure_index_2 D finite_fiber_closure_1 :=
  ((Classical.choose_spec (finite_fiber_closure_1 D.n)).2 D le_rfl x hx y hy).2.2.1

theorem quadratic_form_comparison_1 (finite_fiber_closure_1 : finite_fiber_closure) {x y : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) (v : complex_coordinate_condition D.n ℝ) :
    quadratic_forms_eq_sum_embeddings D x v ≤ (1 + √(deriv_div_sub_of_eigenvectors D y x)) ^ measure_index_2 D finite_fiber_closure_1 * quadratic_forms_eq_sum_embeddings D y v :=
  ((Classical.choose_spec (finite_fiber_closure_1 D.n)).2 D le_rfl x hx y hy).2.2.2.1 v

theorem measure_lie_word_sublevel_le {ν : Measure (Mie_100 D.n)} (hH : lie_word_measure_condition D ν) (h_loc_5254 : zilber_pink_height_conjecture) (h_loc_7162 : prime_power_residue_ring) (finite_fiber_closure_1 : finite_fiber_closure) (h_arg_10455 : differential_measure_condition)
    {r s : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hs : 0 ≤ s) :
    ν {g | lie_word_norm D g ≤ s} ≤ (⌊(2 * √s / √(r / (measure_index_2 D finite_fiber_closure_1 * 2 ^ measure_index_2 D finite_fiber_closure_1 *
      (1 + √s) ^ measure_index_2 D finite_fiber_closure_1)) + 1) ^ D.n⌋₊ : ENNReal) * ν {g | lie_word_norm D g ≤ r} := by
  set c := measure_index_2 D finite_fiber_closure_1 with h_arg_12545
  have hc : 0 < c := measure_index_pos D finite_fiber_closure_1
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK1 : 1 ≤ K := by
    have h2 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (1 + √s) ^ c := one_le_pow₀ (by linarith [Real.sqrt_nonneg s])
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ K := by rw [hK]; gcongr
  have hpos : 0 < r / K := div_pos hr0 (by linarith)
  set δ := √(r / K) with h_arg_13908
  have hδ : 0 < δ := Real.sqrt_pos.2 hpos
  have hδ2 : δ ^ 2 = r / K := Real.sq_sqrt hpos.le
  set B := (2 * √s / δ + 1) ^ D.n with hB
  have hQ : (D.exists_exponential_summability D.y₀).PosDef := D.mem.2
  have hy0 := basepoint_mem_domain D
  have hnq := quadratic_forms_eq_sum_embeddings_nonneg D D.mem
  have h_loc_20440 : ∀ v, quadratic_forms_eq_sum_embeddings D D.y₀ (-v) = quadratic_forms_eq_sum_embeddings D D.y₀ v := by intro v; simp [quadratic_forms_eq_sum_embeddings, Matrix.mulVec_neg]
  let O : Set (complex_coordinate_condition D.n ℝ) := {x | (∃ h ∈ BoundedCentralizerWitness D, x = h *ᵥ D.y₀) ∧ quadratic_forms_eq_sum_embeddings D D.y₀ (x - D.y₀) ≤ s}
  let Sep : Finset (complex_coordinate_condition D.n ℝ) → Prop := fun F =>
    (↑F ⊆ O) ∧ ∀ x ∈ F, ∀ x' ∈ F, x ≠ x' → δ ^ 2 ≤ quadratic_forms_eq_sum_embeddings D D.y₀ (x - x')
  have hbound : ∀ F, Sep F → (F.card : ℝ) ≤ B := by
    intro F hF
    have hP := h_arg_10455 D.n ((δ ^ 2)⁻¹ • D.exists_exponential_summability D.y₀) (√s / δ) (F.image (· - D.y₀))
      (hQ.smul (by positivity)) (by positivity) ?_
    · rw [Finset.card_image_of_injective _ (sub_left_injective)] at hP
      rw [hB, mul_div_assoc]; exact hP
    · intro v wed_100
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 wed_100
      refine ⟨?_, ?_⟩
      · have h1 : quadratic_forms_eq_sum_embeddings D D.y₀ (x - D.y₀) ≤ s := (hF.1 hx).2
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, div_pow, Real.sq_sqrt hs]
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      · intro w hw hvw
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hw
        have hxx : x ≠ x' := fun h => hvw (by rw [h])
        have h1 := hF.2 x hx x' hx' hxx
        rw [sub_sub_sub_cancel_right, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_eq_div,
          le_div_iff₀ (by positivity), one_mul]
        exact h1
  have hex : ∃ F, Sep F ∧ ∀ F', Sep F' → F'.card ≤ F.card := by
    let S : Set ℕ := {k | ∃ F, Sep F ∧ F.card = k}
    have hbdd : BddAbove S := ⟨⌊B⌋₊, fun k ⟨F, hF, hk⟩ => hk ▸ Nat.le_floor (hbound F hF)⟩
    have eva_108 : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    obtain ⟨F, hF, hk⟩ := Nat.sSup_mem eva_108 hbdd
    exact ⟨F, hF, fun F' hF' => hk ▸ le_csSup hbdd ⟨F', hF', rfl⟩⟩
  obtain ⟨F, hF, hmax⟩ := hex
  have h_loc_19040 : ∀ x ∈ O, ∃ x' ∈ F, quadratic_forms_eq_sum_embeddings D D.y₀ (x - x') < δ ^ 2 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxF : x ∉ F := fun h => by
      have := hcon x h
      simp [quadratic_forms_eq_sum_embeddings] at this
      linarith [pow_pos hδ 2]
    have hsep : Sep (insert x F) := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with h | h
        · rw [h]; exact hx
        · exact hF.1 h
      · intro z hz z' hz' eva_108
        rcases Finset.mem_insert.1 hz with h | h <;> rcases Finset.mem_insert.1 hz' with h' | h'
        · exact absurd (h.trans h'.symm) eva_108
        · rw [h]; exact hcon z' h'
        · rw [h', ← h_loc_20440, neg_sub]; exact hcon z h
        · exact hF.2 z h z' h' eva_108
    have := hmax _ hsep
    rw [Finset.card_insert_of_notMem hxF] at this
    omega
  have h_loc_577 : ∀ x' ∈ F, ∃ h ∈ BoundedCentralizerWitness D, x' = h *ᵥ D.y₀ := fun x' hx' => (hF.1 hx').1
  choose! hh h_le_6588 hhx using h_loc_577
  have hsub : {g : Mie_100 D.n | lie_word_norm D g ≤ s} ⊆ (BoundedCentralizerWitness D : Set (Mie_100 D.n))ᶜ ∪
      ⋃ x' ∈ F, {g : Mie_100 D.n | lie_word_norm D (of ((hh x')⁻¹ * of g)) ≤ r} := by
    intro g hg
    by_cases h_le_7478 : g ∈ (BoundedCentralizerWitness D : Set (Mie_100 D.n))
    · right
      set x := of g *ᵥ D.y₀ with h_arg_1444
      have h_loc_13692 : x ∈ O := ⟨⟨of g, h_le_7478, rfl⟩, hg⟩
      obtain ⟨x', h_loc_22620, hlt⟩ := h_loc_19040 x h_loc_13692
      refine Set.mem_iUnion₂.2 ⟨x', h_loc_22620, ?_⟩
      set h := hh x' with h_arg_10915
      have h_mem_2203 : h ∈ BoundedCentralizerWitness D := h_le_6588 x' h_loc_22620
      have h_loc_954 : x' = h *ᵥ D.y₀ := hhx x' h_loc_22620
      have h_loc_25083 := finite_family_of_centralizer D h_mem_2203
      have h_mem_1928 : h⁻¹ ∈ BoundedCentralizerWitness D := ((h_loc_7162 D).2.2.1 h h_mem_2203).2.1
      have h_loc_22343 := finite_family_of_centralizer D h_mem_1928
      have h_loc_23044 : x ∈ D.X := (finite_family_of_centralizer D h_le_7478).2 D.y₀ hy0
      have hpX : x' ∈ D.X := h_loc_954 ▸ h_loc_25083.2 D.y₀ hy0
      have hix : h⁻¹ *ᵥ x ∈ D.X := h_loc_22343.2 x h_loc_23044
      have hip : h⁻¹ *ᵥ x' = D.y₀ := by
        rw [h_loc_954, mulVec_mulVec, nonsing_inv_mul _ h_loc_25083.1.1, one_mulVec]
      show deriv_div_sub_of_eigenvectors D D.y₀ (of ((hh x')⁻¹ * of g) *ᵥ D.y₀) ≤ r
      have h_cont_63 : of ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x := by
        show ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x
        rw [← mulVec_mulVec]
      rw [h_cont_63]
      have ha : deriv_div_sub_of_eigenvectors D x' x ≤ (1 + √s) ^ c * δ ^ 2 := by
        have h4 := quadratic_form_comparison_1 D finite_fiber_closure_1 hpX hy0 (x - x')
        have hs' : deriv_div_sub_of_eigenvectors D D.y₀ x' ≤ s := (hF.1 h_loc_22620).2
        calc deriv_div_sub_of_eigenvectors D x' x = quadratic_forms_eq_sum_embeddings D x' (x - x') := rfl
          _ ≤ (1 + √(deriv_div_sub_of_eigenvectors D D.y₀ x')) ^ c * quadratic_forms_eq_sum_embeddings D D.y₀ (x - x') := h4
          _ ≤ (1 + √s) ^ c * δ ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) c) hlt.le (hnq _) (by positivity)
      have polynomial_height_condition_holds_8 : (1 + √s) ^ c * δ ^ 2 = r / (c * 2 ^ c) := by
        rw [hδ2, hK]; field_simp
      have exc_101 : 0 ≤ deriv_div_sub_of_eigenvectors D x' x := quadratic_forms_eq_sum_embeddings_nonneg D (mem_integral_system_of_mem_domain D hpX) _
      have mem_base_of_mem_dvr_localizations : deriv_div_sub_of_eigenvectors D x' x ≤ r / (c * 2 ^ c) := ha.trans polynomial_height_condition_holds_8.le
      have nor_101 : (1 : ℝ) ≤ c * 2 ^ c := by
        have : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
        nlinarith
      have h_loc_21032 : deriv_div_sub_of_eigenvectors D x' x ≤ 1 := mem_base_of_mem_dvr_localizations.trans ((div_le_one (by linarith)).2 (hr1.trans nor_101))
      have hb1 := pairing_mul_scaled_dist_le_one D finite_fiber_closure_1 hix hy0
      rw [← hip, adjoint_pairing_invariant D h_loc_5254 finite_fiber_closure_1 h_loc_22343 h_loc_23044 hpX] at hb1
      rw [hip] at hb1
      have hb2 := one_le_pairing_mul_dist_pow D finite_fiber_closure_1 h_loc_23044 hpX
      have analytic_polynomial_condition_of_special_linear := adjoint_pairing_pos D finite_fiber_closure_1 h_loc_23044 hpX
      have hle : 1 + deriv_div_sub_of_eigenvectors D D.y₀ (h⁻¹ *ᵥ x) / c ≤ (1 + deriv_div_sub_of_eigenvectors D x' x) ^ c :=
        le_of_mul_le_mul_left (hb1.trans hb2) analytic_polynomial_condition_of_special_linear
      have hbe := one_add_pow_le_linear c exc_101 h_loc_21032
      have h_lt_1297 : (2 : ℝ) ^ c * deriv_div_sub_of_eigenvectors D x' x ≤ r / c := by
        calc (2 : ℝ) ^ c * deriv_div_sub_of_eigenvectors D x' x ≤ 2 ^ c * (r / (c * 2 ^ c)) := by gcongr
          _ = r / c := by field_simp
      have hfin : deriv_div_sub_of_eigenvectors D D.y₀ (h⁻¹ *ᵥ x) / c ≤ r / c := by linarith
      have hcpos : (0 : ℝ) < c := by linarith
      exact (div_le_div_iff_of_pos_right hcpos).1 hfin
    · left; exact h_le_7478
  have hqm : Measurable (lie_word_norm D) := (continuous_lie_word_norm D).measurable
  have hU : ∀ x' ∈ F, ν {g : Mie_100 D.n | lie_word_norm D (of ((hh x')⁻¹ * of g)) ≤ r} = ν {g | lie_word_norm D g ≤ r} := by
    intro x' hx'
    have hinv := ((h_loc_7162 D).2.2.1 _ (h_le_6588 x' hx')).2.1
    have hm : @Measure.map (Mie_100 D.n) (Mie_100 D.n) _ _ (fun g : Mie_100 D.n => ((hh x')⁻¹ * of g : transform_compatible D.n ℝ)) ν = ν :=
      hH.2.1 _ hinv
    have hL : @Measurable (Mie_100 D.n) (Mie_100 D.n) _ _ fun g : Mie_100 D.n => ((hh x')⁻¹ * of g : transform_compatible D.n ℝ) :=
      (continuous_const.matrix_mul (continuous_id (X := Mie_100 D.n))).measurable
    have weight_le : MeasurableSet {g : Mie_100 D.n | lie_word_norm D g ≤ r} := measurableSet_le hqm measurable_const
    calc ν {g : Mie_100 D.n | lie_word_norm D (of ((hh x')⁻¹ * of g)) ≤ r}
        = (@Measure.map (Mie_100 D.n) (Mie_100 D.n) _ _ (fun g : Mie_100 D.n => ((hh x')⁻¹ * of g : transform_compatible D.n ℝ)) ν)
          {g | lie_word_norm D g ≤ r} := (Measure.map_apply hL weight_le).symm
      _ = ν {g | lie_word_norm D g ≤ r} := by rw [hm]
  have hne_106 : ν (BoundedCentralizerWitness D : Set (Mie_100 D.n))ᶜ = 0 := hH.1
  calc ν {g | lie_word_norm D g ≤ s}
      ≤ ν ((BoundedCentralizerWitness D : Set (Mie_100 D.n))ᶜ ∪ ⋃ x' ∈ F, {g : Mie_100 D.n | lie_word_norm D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_mono hsub
    _ ≤ ν (BoundedCentralizerWitness D : Set (Mie_100 D.n))ᶜ + ν (⋃ x' ∈ F, {g : Mie_100 D.n | lie_word_norm D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_union_le _ _
    _ ≤ 0 + ∑ x' ∈ F, ν {g : Mie_100 D.n | lie_word_norm D (of ((hh x')⁻¹ * of g)) ≤ r} :=
        add_le_add (le_of_eq hne_106) (measure_biUnion_finset_le _ _)
    _ = F.card * ν {g | lie_word_norm D g ≤ r} := by
        rw [zero_add, Finset.sum_congr rfl hU, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (⌊B⌋₊ : ENNReal) * ν {g | lie_word_norm D g ≤ r} := by
        gcongr
        exact_mod_cast Nat.le_floor (hbound F hF)

end h_arg_10660

section h_arg_4281
variable (D : IsHypersurfacePresentation)

theorem continuous_ad_complex {n : ℕ} (L : IntegralLieBracket n) : Continuous fun Z : Fin n → ℂ => ad L ℂ Z := by
  unfold ad
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

theorem measurable_inner_product_bound : Measurable (sum_100 D) := by
  set P0 := D.exi_101 D.y₀
  set entry_condition := D.pm D.y₀
  have hA : Continuous fun y : complex_coordinate_condition D.n ℝ => D.complex_structure_intertwine y :=
    (continuous_ad_complex D.L).comp (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))
  have projection_intertwines_matrix : Continuous fun y : complex_coordinate_condition D.n ℝ => D.pm y := by
    show Continuous fun y : complex_coordinate_condition D.n ℝ => (2 : ℂ)⁻¹ • (I • D.complex_structure_intertwine y - D.complex_structure_intertwine y ^ 2)
    exact (continuous_const (y := (2 : ℂ)⁻¹)).smul (((continuous_const (y := I)).smul hA).sub (hA.pow 2))
  have hT : Continuous fun y : complex_coordinate_condition D.n ℝ => D.pm y * entry_condition + (1 - D.pm y) * (1 - entry_condition) :=
    (projection_intertwines_matrix.mul continuous_const).add ((continuous_const.sub projection_intertwines_matrix).mul continuous_const)
  have wed_100 : Continuous fun y : complex_coordinate_condition D.n ℝ => D.pm y *ᵥ block_mem_lie_algebra_iff D.y₀ := projection_intertwines_matrix.matrix_mulVec continuous_const
  have dif_105 : Measurable fun y : complex_coordinate_condition D.n ℝ => I * ((D.pm y * entry_condition + (1 - D.pm y) * (1 - entry_condition)).det)⁻¹ :=
    measurable_const.mul (hT.matrix_det.measurable.inv)
  have hadj : Continuous fun y : complex_coordinate_condition D.n ℝ => (D.pm y * entry_condition + (1 - D.pm y) * (1 - entry_condition)).adjugate *ᵥ (D.pm y *ᵥ block_mem_lie_algebra_iff D.y₀) :=
    hT.matrix_adjugate.matrix_mulVec wed_100
  have co_mul_vec_eq_map_of_real_mul_vec : Measurable fun y : complex_coordinate_condition D.n ℝ => D.co D.y₀ y := by
    have e : (fun y : complex_coordinate_condition D.n ℝ => D.co D.y₀ y) = fun y => fun i =>
        (I * ((D.pm y * entry_condition + (1 - D.pm y) * (1 - entry_condition)).det)⁻¹) *
          ((D.pm y * entry_condition + (1 - D.pm y) * (1 - entry_condition)).adjugate *ᵥ (D.pm y *ᵥ block_mem_lie_algebra_iff D.y₀)) i := by
      funext y i
      simp only [IsHypersurfacePresentation.co, Matrix.inv_def, Ring.inverse_eq_inv, smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rfl
    rw [e]
    exact measurable_pi_iff.2 fun i => dif_105.mul ((continuous_apply i).comp hadj).measurable
  have intertwine_transformed_operator : Continuous fun Z : complex_coordinate_condition D.n ℂ => D.e2 Z := by
    unfold IsHypersurfacePresentation.e2
    exact (continuous_const.add (continuous_ad_complex D.L)).add
      ((continuous_const (y := (2 : ℂ)⁻¹)).smul ((continuous_ad_complex D.L).pow 2))
  have hH : Continuous fun Z : complex_coordinate_condition D.n ℂ =>
      ‖(P0 * D.e2 (-star Z) * D.e2 Z * P0 + (1 - P0)).det‖ :=
    continuous_norm.comp (((((continuous_const.mul (intertwine_transformed_operator.comp (continuous_star.neg))).mul intertwine_transformed_operator).mul
      continuous_const).add continuous_const).matrix_det)
  exact hH.measurable.comp co_mul_vec_eq_map_of_real_mul_vec

end h_arg_4281

section h_arg_11565

theorem factorial_term_le_one_add_pow (N m : ℕ) (hm : m ≤ N) {u : ℝ} (hu : 0 ≤ u) :
    ((N + 1 - m : ℕ) : ℝ) ^ m / m.factorial * u ^ m ≤ (1 + u) ^ N := by
  have h1 : (N.choose m : ℝ) * u ^ m ≤ (1 + u) ^ N := by
    rw [add_comm, add_pow]
    have := Finset.single_le_sum (f := fun i => u ^ i * 1 ^ (N - i) * (N.choose i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
    simpa [mul_comm] using this
  exact (mul_le_mul_of_nonneg_right (Nat.pow_le_choose m N) (by positivity)).trans h1

theorem exists_uniform_power_majorant (c P : ℕ) (hc : 1 ≤ c) : ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
    (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (c * k)) ^ (k / 2) := by
  set m := P + 1
  refine ⟨3 ^ P * (8 * c) ^ m * m.factorial, by positivity, fun k hk X hX => ?_⟩
  set N := k / 2
  have h_loc_4948 : 2 * m ≤ N := by omega
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h_loc_23798 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  set u := X / (c * k)
  have hu : 0 ≤ u := by positivity
  have hb := factorial_term_le_one_add_pow N m (by omega) hu
  have hN1 : (N : ℝ) / 2 ≤ ((N + 1 - m : ℕ) : ℝ) := by
    have : N / 2 ≤ N + 1 - m := by omega
    have h2 : ((N : ℝ) / 2) ≤ ((N / 2 : ℕ) : ℝ) + 1 / 2 := by
      have := Nat.div_add_mod N 2
      have hlt := Nat.mod_lt N (by norm_num : 0 < 2)
      rw [div_le_iff₀ (by norm_num)]
      have : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
      have par_101 : ((N % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : N % 2 ≤ 1)
      linarith
    have h3 : ((N / 2 : ℕ) : ℝ) + 1 ≤ ((N + 1 - m : ℕ) : ℝ) := by exact_mod_cast (by omega : N / 2 + 1 ≤ N + 1 - m)
    linarith
  have h_loc_15795 : (k : ℝ) / 4 ≤ N := by
    have := Nat.div_add_mod k 2
    have : (k : ℝ) = 2 * (N : ℝ) + ((k % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
    have par_101 : ((k % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : k % 2 ≤ 1)
    linarith
  have hlo_102 : X / (8 * c) ≤ ((N + 1 - m : ℕ) : ℝ) * u := by
    have h_loc_24255 : (0 : ℝ) < c * k := by positivity
    calc X / (8 * c) = ((k : ℝ) / 4 / 2) * (X / (c * k)) := by field_simp; ring
      _ ≤ ((N : ℝ) / 2) * u := by gcongr
      _ ≤ _ := by gcongr
  have hei_109 : (X / (8 * c)) ^ m / m.factorial ≤ (1 + u) ^ N := by
    refine le_trans ?_ hb
    rw [div_mul_eq_mul_div, ← mul_pow]
    gcongr
  have h_loc_24386 : 0 < X := by linarith
  calc (1 + 2 * X) ^ P ≤ (3 * X) ^ P := by gcongr; linarith
    _ = 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial) := by
        have e1 : (8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m = X ^ m := by
          rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
        have hf : (m.factorial : ℝ) ≠ 0 := by positivity
        symm
        calc 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial)
            = 3 ^ P * ((8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m) * ((m.factorial : ℝ) / m.factorial) / X := by ring
          _ = 3 ^ P * X ^ m / X := by rw [e1, div_self hf, mul_one]
          _ = (3 * X) ^ P := by
            rw [show m = P + 1 from rfl, pow_succ, mul_pow]; field_simp
    _ ≤ _ := by gcongr

end h_arg_11565

section h_arg_11650
variable (D : IsHypersurfacePresentation)

theorem exists_polynomial_sublevel_bound {ν : Measure (Mie_100 D.n)} (hH : lie_word_measure_condition D ν) (h_loc_5254 : zilber_pink_height_conjecture) (h_loc_7162 : prime_power_residue_ring) (finite_fiber_closure_1 : finite_fiber_closure) (h_arg_10455 : differential_measure_condition) :
    ∃ A : ℝ, 0 < A ∧ ∃ P : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | lie_word_norm D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | lie_word_norm D g ≤ 1 / k} := by
  set c := measure_index_2 D finite_fiber_closure_1
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast measure_index_pos D finite_fiber_closure_1
  refine ⟨2 ^ D.n * (4 * c * 4 ^ c + 1) ^ D.n, by positivity, (c + 1) * D.n, fun k hk s hs => ?_⟩
  have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) < 1 / k := by positivity
  have hr1 : (1 : ℝ) / k ≤ 1 := by rw [div_le_one (by linarith)]; exact h_loc_23798
  refine (measure_lie_word_sublevel_le D hH h_loc_5254 h_loc_7162 finite_fiber_closure_1 h_arg_10455 hr0 hr1 hs).trans ?_
  gcongr
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK0 : 0 < K := by positivity
  set Z := 2 * √s / √(1 / k / K) with int_109
  have h_diff : 0 ≤ Z := by positivity
  have hZ2 : Z ^ 2 = 4 * (k * s) * K := by
    rw [int_109, div_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hsq : √s ≤ 1 + k * s := by
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s, sq_nonneg (√s - 1)]
  have h1s : 1 + √s ≤ 2 * (1 + k * s) := by nlinarith
  have h_le_5319 : K ≤ c * 4 ^ c * (1 + k * s) ^ c := by
    have h2 : (1 + √s) ^ c ≤ 2 ^ c * (1 + k * s) ^ c := by
      rw [← mul_pow]; gcongr
    calc K = c * 2 ^ c * (1 + √s) ^ c := hK
      _ ≤ c * 2 ^ c * (2 ^ c * (1 + k * s) ^ c) := by gcongr
      _ = c * 4 ^ c * (1 + k * s) ^ c := by
        rw [show (4 : ℝ) ^ c = 2 ^ c * 2 ^ c by rw [← mul_pow]; norm_num]; ring
  have galois_compatibility_of_surjective_hom : 0 ≤ k * s := by positivity
  have h_le_8397 : Z ^ 2 + 1 ≤ (4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1) := by
    have h1 : (1 : ℝ) ≤ (1 + k * s) ^ (c + 1) := one_le_pow₀ (by linarith)
    have h2 : k * s * (1 + k * s) ^ c ≤ (1 + k * s) ^ (c + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 1 + k * s) c]
    rw [hZ2]
    calc 4 * (k * s) * K + 1 ≤ 4 * (k * s) * (c * 4 ^ c * (1 + k * s) ^ c) + 1 := by gcongr
      _ = 4 * c * 4 ^ c * (k * s * (1 + k * s) ^ c) + 1 := by ring
      _ ≤ 4 * c * 4 ^ c * (1 + k * s) ^ (c + 1) + (1 + k * s) ^ (c + 1) := by gcongr
      _ = _ := by ring
  have map_zeta_ratio : Z + 1 ≤ 2 * (Z ^ 2 + 1) := by nlinarith
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((Nat.floor_le (by positivity)).trans ?_)
  calc (Z + 1) ^ D.n ≤ (2 * (Z ^ 2 + 1)) ^ D.n := by gcongr
    _ ≤ (2 * ((4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1))) ^ D.n := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]; ring

end h_arg_11650

section h_arg_1054
variable (D : IsHypersurfacePresentation)

theorem orbit_pairing_bounds (finite_fiber_closure_1 : finite_fiber_closure) {g : Mie_100 D.n} (hg : g ∈ (BoundedCentralizerWitness D : Set (Mie_100 D.n))) :
    0 < sum_100 D (of g *ᵥ D.y₀) ∧ sum_100 D (of g *ᵥ D.y₀) * (1 + lie_word_norm D g / measure_index_2 D finite_fiber_closure_1) ≤ 1 ∧
      1 ≤ sum_100 D (of g *ᵥ D.y₀) * (1 + lie_word_norm D g) ^ measure_index_2 D finite_fiber_closure_1 ∧ 0 ≤ lie_word_norm D g := by
  have hy0 := basepoint_mem_domain D
  have hx : of g *ᵥ D.y₀ ∈ D.X := (finite_family_of_centralizer D hg).2 D.y₀ hy0
  have hr := adjoint_generation_at_basepoint D (mem_integral_system_of_mem_domain D hx)
  refine ⟨?_, ?_, ?_, quadratic_forms_eq_sum_embeddings_nonneg D D.mem _⟩
  · rw [← hr]; exact adjoint_pairing_pos D finite_fiber_closure_1 hx hy0
  · rw [← hr]; exact pairing_mul_scaled_dist_le_one D finite_fiber_closure_1 hx hy0
  · rw [← hr]; exact one_le_pairing_mul_dist_pow D finite_fiber_closure_1 hx hy0

theorem sqrt_pow_le_pow_half {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (k : ℕ) : √(a ^ k) ≤ a ^ (k / 2) := by
  have : a ^ k ≤ (a ^ (k / 2)) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one h0 h1 (by omega)
  calc √(a ^ k) ≤ √((a ^ (k / 2)) ^ 2) := Real.sqrt_le_sqrt this
    _ = a ^ (k / 2) := Real.sqrt_sq (by positivity)

theorem ae_mem_bounded_centralizer {ν : Measure (Mie_100 D.n)} (hH : lie_word_measure_condition D ν) : ∀ᵐ g ∂ν, g ∈ (BoundedCentralizerWitness D : Set (Mie_100 D.n)) :=
  ae_iff.2 hH.1

theorem exists_polynomial_ball_bound {ν : Measure (Mie_100 D.n)} (hH : lie_word_measure_condition D ν) (finite_fiber_closure_1 : finite_fiber_closure) {A A₁ : ℝ} (hA : 0 < A) (hA₁ : 0 < A₁)
    {P : ℕ} (h_le_7551 : ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | lie_word_norm D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | lie_word_norm D g ≤ 1 / k})
    (hlo_102 : ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
      (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (measure_index_2 D finite_fiber_closure_1 * k)) ^ (k / 2))
    {k : ℕ} (hk : 4 * (P + 1) + 2 ≤ k) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ g in {g | R ≤ k * lie_word_norm D g}, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      2 * ENNReal.ofReal (A * A₁ / R) * ν {g | lie_word_norm D g ≤ 1 / k} := by
  set c := measure_index_2 D finite_fiber_closure_1
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast measure_index_pos D finite_fiber_closure_1
  have val_151 : 1 ≤ k := by omega
  have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast val_151
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by linarith
  set ρ := R / k with hρ
  have h_lt_505 : 0 < ρ := by positivity
  have hqm : Measurable (lie_word_norm D) := (continuous_lie_word_norm D).measurable
  set S : ℕ → Set (Mie_100 D.n) := fun j => {g | ρ * 2 ^ j ≤ lie_word_norm D g ∧ lie_word_norm D g ≤ ρ * 2 ^ (j + 1)}
  set m := ν {g | lie_word_norm D g ≤ 1 / k}
  have hsub : {g : Mie_100 D.n | R ≤ k * lie_word_norm D g} ⊆ ⋃ j, S j := by
    intro g hg
    have h_loc_4894 : ρ ≤ lie_word_norm D g := by
      rw [hρ, div_le_iff₀ matrix_comparison_of_local_data, mul_comm]; exact hg
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (lie_word_norm D g / ρ) (by norm_num : (1 : ℝ) < 2)
    have hex : ∃ j, lie_word_norm D g ≤ ρ * 2 ^ (j + 1) := by
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ h_lt_505] at hn
      have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    classical
    refine Set.mem_iUnion.2 ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero, mul_one]; exact h_loc_4894
    · have h := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [e] at h
      exact (not_le.1 h).le
  have hG := ae_mem_bounded_centralizer D hH
  have h_loc_5629 : ∀ j, ∫⁻ g in S j, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
    intro j
    set X := R * 2 ^ j with hX
    have hX1 : 1 ≤ X := by
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have h_loc_24386 : 0 < X := by linarith
    set F := ((1 + ρ * 2 ^ j / c) ^ (k / 2))⁻¹ with hF
    have h_monic_44 : 1 + ρ * 2 ^ j / c = 1 + X / (c * k) := by rw [hρ, hX]; field_simp
    have hbase : 0 < 1 + ρ * 2 ^ j / c := by positivity
    have h_loc_22687 : MeasurableSet (S j) :=
      (measurableSet_le measurable_const hqm).inter (measurableSet_le hqm measurable_const)
    have hae : ∀ᵐ g ∂(ν.restrict (S j)), ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ≤ ENNReal.ofReal F := by
      filter_upwards [ae_restrict_mem h_loc_22687, ae_restrict_of_ae hG] with g h_le_396 h_le_7478
      obtain ⟨h0, h1, -, tan_101⟩ := orbit_pairing_bounds D finite_fiber_closure_1 h_le_7478
      refine ENNReal.ofReal_le_ofReal ?_
      have tangent_size_one_of_height_axioms : 1 ≤ 1 + lie_word_norm D g / c := le_add_of_nonneg_right (by positivity)
      have h_le_3549 : sum_100 D (of g *ᵥ D.y₀) ≤ 1 := by nlinarith
      have hgi : sum_100 D (of g *ᵥ D.y₀) ≤ (1 + lie_word_norm D g / c)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by linarith)]; exact h1
      calc √(sum_100 D (of g *ᵥ D.y₀) ^ k) ≤ sum_100 D (of g *ᵥ D.y₀) ^ (k / 2) := sqrt_pow_le_pow_half h0.le h_le_3549 k
        _ ≤ ((1 + lie_word_norm D g / c)⁻¹) ^ (k / 2) := by gcongr
        _ = ((1 + lie_word_norm D g / c) ^ (k / 2))⁻¹ := inv_pow _ _
        _ ≤ F := by
          rw [hF]
          apply inv_anti₀ (by positivity)
          gcongr
          exact h_le_396.1
    calc ∫⁻ g in S j, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν
        ≤ ∫⁻ _ in S j, ENNReal.ofReal F ∂ν := lintegral_mono_ae hae
      _ = ENNReal.ofReal F * ν (S j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal F * ν {g | lie_word_norm D g ≤ ρ * 2 ^ (j + 1)} := by
          gcongr; exact fun g hg => hg.2
      _ ≤ ENNReal.ofReal F * (ENNReal.ofReal (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P) * m) := by
          gcongr; exact h_le_7551 k val_151 _ (by positivity)
      _ = ENNReal.ofReal (F * (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P)) * m := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
          gcongr ENNReal.ofReal ?_ * m
          have h_le_511 : k * (ρ * 2 ^ (j + 1)) = 2 * X := by rw [hρ, hX, pow_succ]; field_simp
          rw [h_le_511]
          have hk' := hlo_102 k hk X hX1
          have hpos : 0 < (1 + X / (c * k)) ^ (k / 2) := by positivity
          calc F * (A * (1 + 2 * X) ^ P) ≤ F * (A * (A₁ / X * (1 + X / (c * k)) ^ (k / 2))) := by
                gcongr
            _ = A * A₁ / X := by
                rw [hF, h_monic_44]; field_simp
            _ = A * A₁ / R * (2⁻¹) ^ j := by rw [hX, inv_pow]; field_simp
  have h_loc_24468 : ∑' j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = 2 * ENNReal.ofReal (A * A₁ / R) := by
    have e : ∀ j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = ENNReal.ofReal (A * A₁ / R) * (2⁻¹) ^ j := by
      intro j
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    simp only [e]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]
  calc ∫⁻ g in {g | R ≤ k * lie_word_norm D g}, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν
      ≤ ∫⁻ g in ⋃ j, S j, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_mono_set hsub
    _ ≤ ∑' j, ∫⁻ g in S j, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := ENNReal.tsum_le_tsum h_loc_5629
    _ = 2 * ENNReal.ofReal (A * A₁ / R) * m := by rw [ENNReal.tsum_mul_right, h_loc_24468]

end h_arg_1054

theorem integral_degree_bound_of_height_and_fiber_data : integral_degree_of_finite_fiber_closure := by
  intro h_loc_5254 h_loc_7162 finite_fiber_closure_1 h_arg_10455 D ν hH
  obtain ⟨A, hA, P, h_le_7551⟩ := exists_polynomial_sublevel_bound D hH h_loc_5254 h_loc_7162 finite_fiber_closure_1 h_arg_10455
  obtain ⟨A₁, hA₁, hlo_102⟩ := exists_uniform_power_majorant (measure_index_2 D finite_fiber_closure_1) P (measure_index_pos D finite_fiber_closure_1)
  set c := measure_index_2 D finite_fiber_closure_1 with h_arg_12545
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast measure_index_pos D finite_fiber_closure_1
  set E := Real.exp c with hE
  have h_loc_1940 : 0 < E := Real.exp_pos _
  refine ⟨(1 + 2 * (A * A₁)) * E, fun ε hε => ⟨2 * (A * A₁) * E / ε + 1, 4 * (P + 1) + 2, fun k hk => ?_⟩⟩
  dsimp only
  have val_151 : 1 ≤ k := by omega
  have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast val_151
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by linarith
  set m := ν {g | lie_word_norm D g ≤ 1 / k} with h_arg_5314
  have hm : 0 < m ∧ m < ⊤ := hH.2.2 (1 / k) (by positivity)
  have hG := ae_mem_bounded_centralizer D hH
  have hqm : Measurable (lie_word_norm D) := (continuous_lie_word_norm D).measurable
  have hcont : Continuous fun g : Mie_100 D.n => of g *ᵥ D.y₀ :=
    (continuous_id (X := Mie_100 D.n)).matrix_mulVec continuous_const
  have hgm : Measurable fun g : Mie_100 D.n => sum_100 D (of g *ᵥ D.y₀) := (measurable_inner_product_bound D).comp hcont.measurable
  have h_lt_729 : Measurable fun g : Mie_100 D.n => sum_100 D (of g *ᵥ D.y₀) ^ k := hgm.pow_const k
  have eval2_smul_of_is_homogeneous : Measurable fun g : Mie_100 D.n => √(sum_100 D (of g *ᵥ D.y₀) ^ k) := h_lt_729.sqrt
  have h_le_7055 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / k)) ^ k := by
          gcongr; linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; field_simp
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ᵐ g ∂ν, 0 ≤ sum_100 D (of g *ᵥ D.y₀) ^ k ∧
      sum_100 D (of g *ᵥ D.y₀) ^ k ≤ √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∧ √(sum_100 D (of g *ᵥ D.y₀) ^ k) ≤ 1 ∧
        (lie_word_norm D g ≤ 1 / k → E⁻¹ ≤ sum_100 D (of g *ᵥ D.y₀) ^ k) := by
    filter_upwards [hG] with g hg
    obtain ⟨h0, h1, h2, tan_101⟩ := orbit_pairing_bounds D finite_fiber_closure_1 hg
    set a := sum_100 D (of g *ᵥ D.y₀)
    have harnack_imaginary_part : a ≤ 1 := by
      have : 1 ≤ 1 + lie_word_norm D g / c := le_add_of_nonneg_right (by positivity)
      nlinarith
    have hak : a ^ k ≤ 1 := pow_le_one₀ h0.le harnack_imaginary_part
    have h_le_7732 : 0 ≤ a ^ k := by positivity
    refine ⟨h_le_7732, ?_, ?_, ?_⟩
    · calc a ^ k = √((a ^ k) ^ 2) := (Real.sqrt_sq h_le_7732).symm
        _ ≤ √(a ^ k) := Real.sqrt_le_sqrt (by nlinarith)
    · calc √(a ^ k) ≤ √1 := Real.sqrt_le_sqrt hak
        _ = 1 := Real.sqrt_one
    · intro hq
      have hb : ((1 + lie_word_norm D g) ^ c)⁻¹ ≤ a := by
        rw [inv_le_comm₀ (by positivity) h0, ← one_div, div_le_iff₀ h0]; linarith [mul_comm a ((1 + lie_word_norm D g) ^ c)]
      have hb2 : ((1 + lie_word_norm D g) ^ c) ^ k ≤ E := by
        calc ((1 + lie_word_norm D g) ^ c) ^ k ≤ ((1 + 1 / (k : ℝ)) ^ c) ^ k := by gcongr
          _ = ((1 + 1 / (k : ℝ)) ^ k) ^ c := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (Real.exp 1) ^ c := by gcongr
          _ = E := by rw [hE, ← Real.exp_nat_mul, mul_one]
      calc E⁻¹ ≤ (((1 + lie_word_norm D g) ^ c) ^ k)⁻¹ := inv_anti₀ (by positivity) hb2
        _ = (((1 + lie_word_norm D g) ^ c)⁻¹) ^ k := (inv_pow _ _).symm
        _ ≤ a ^ k := by gcongr
  have hS : MeasurableSet {g : Mie_100 D.n | 1 ≤ k * lie_word_norm D g} :=
    measurableSet_le measurable_const (measurable_const.mul hqm)
  have weight_le : MeasurableSet {g : Mie_100 D.n | lie_word_norm D g ≤ 1 / k} := measurableSet_le hqm measurable_const
  have h_loc_7126 := exists_polynomial_ball_bound D hH finite_fiber_closure_1 hA hA₁ h_le_7551 hlo_102 hk (le_refl (1 : ℝ))
  have hIs : ∫⁻ g, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
    rw [← lintegral_add_compl _ hS]
    have h_loc_9143 : ∫⁻ g in {g : Mie_100 D.n | 1 ≤ k * lie_word_norm D g}ᶜ, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ m := by
      calc _ ≤ ∫⁻ _ in {g : Mie_100 D.n | 1 ≤ k * lie_word_norm D g}ᶜ, 1 ∂ν :=
            lintegral_mono_ae (ae_restrict_of_ae (exists_ad_nilpotent_eigenvector_of_row_pairings.mono fun g h => ENNReal.ofReal_le_one.2 h.2.2.1))
        _ = ν {g : Mie_100 D.n | 1 ≤ k * lie_word_norm D g}ᶜ := by rw [setLIntegral_const, one_mul]
        _ ≤ m := by
          refine measure_mono fun g hg => ?_
          have h : k * lie_word_norm D g < 1 := not_le.1 hg
          show lie_word_norm D g ≤ 1 / k
          rw [le_div_iff₀ matrix_comparison_of_local_data]; linarith [mul_comm (lie_word_norm D g) (k : ℝ)]
    calc _ ≤ 2 * ENNReal.ofReal (A * A₁ / 1) * m + m := add_le_add h_loc_7126 h_loc_9143
      _ = ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
        have e : ENNReal.ofReal (1 + 2 * (A * A₁)) = 1 + 2 * ENNReal.ofReal (A * A₁) := by
          rw [ENNReal.ofReal_add zero_le_one (mul_nonneg zero_le_two (mul_pos hA hA₁).le), ENNReal.ofReal_one,
            ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        rw [div_one, e]
        ring
  have h_mem_1954 : ∫⁻ g, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν < ⊤ :=
    hIs.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2)
  have hint : Integrable (fun g : Mie_100 D.n => √(sum_100 D (of g *ᵥ D.y₀) ^ k)) ν :=
    ⟨eval2_smul_of_is_homogeneous.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g => Real.sqrt_nonneg _)).2 h_mem_1954⟩
  have h_le_815 : ∫⁻ g, ENNReal.ofReal (sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ∫⁻ g, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν :=
    lintegral_mono_ae (exists_ad_nilpotent_eigenvector_of_row_pairings.mono fun g h => ENNReal.ofReal_le_ofReal h.2.1)
  have h_le_2462 : ENNReal.ofReal E⁻¹ * m ≤ ∫⁻ g, ENNReal.ofReal (sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν := by
    calc ENNReal.ofReal E⁻¹ * m = ∫⁻ _ in {g : Mie_100 D.n | lie_word_norm D g ≤ 1 / k}, ENNReal.ofReal E⁻¹ ∂ν :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ g in {g : Mie_100 D.n | lie_word_norm D g ≤ 1 / k}, ENNReal.ofReal (sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem weight_le, ae_restrict_of_ae exists_ad_nilpotent_eigenvector_of_row_pairings] with g hg h
          exact ENNReal.ofReal_le_ofReal (h.2.2.2 hg)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hW : ∫ g, sum_100 D (of g *ᵥ D.y₀) ^ k ∂ν = (∫⁻ g, ENNReal.ofReal (sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (exists_ad_nilpotent_eigenvector_of_row_pairings.mono fun g h => h.1) h_lt_729.aestronglyMeasurable
  have h_loc_16225 : ∫ g, √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν = (∫⁻ g, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) eval2_smul_of_is_homogeneous.aestronglyMeasurable
  have h_loc_16122 := h_le_815.trans_lt h_mem_1954
  have h_loc_16964 : 0 < m.toReal := ENNReal.toReal_pos hm.1.ne' hm.2.ne
  have h_le_1835 : E⁻¹ * m.toReal ≤ ∫ g, sum_100 D (of g *ᵥ D.y₀) ^ k ∂ν := by
    rw [hW]
    have := ENNReal.toReal_mono h_loc_16122.ne h_le_2462
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  refine ⟨hint, lt_of_lt_of_le (by positivity) h_le_1835, ?_, ?_⟩
  · rw [h_loc_16225]
    have h1 := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2).ne hIs
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    calc _ ≤ (1 + 2 * (A * A₁)) * m.toReal := h1
      _ = (1 + 2 * (A * A₁)) * E * (E⁻¹ * m.toReal) := by field_simp
      _ ≤ (1 + 2 * (A * A₁)) * E * ∫ g, sum_100 D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr
  · set R := 2 * (A * A₁) * E / ε + 1 with h_loc_18331
    have hR1 : 1 ≤ R := by have : 0 ≤ 2 * (A * A₁) * E / ε := by positivity
                           linarith
    have hlo_118 : 0 < R := by linarith
    have ht := exists_polynomial_ball_bound D hH finite_fiber_closure_1 hA hA₁ h_le_7551 hlo_102 hk hR1
    have hT : MeasurableSet {g : Mie_100 D.n | R ≤ k * lie_word_norm D g} :=
      measurableSet_le measurable_const (measurable_const.mul hqm)
    have h_loc_17865 : ∫ g in {g : Mie_100 D.n | R ≤ k * lie_word_norm D g}, √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν =
        (∫⁻ g in {g : Mie_100 D.n | R ≤ k * lie_word_norm D g}, ENNReal.ofReal √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) eval2_smul_of_is_homogeneous.aestronglyMeasurable
    show ∫ g in {g : Mie_100 D.n | R ≤ k * lie_word_norm D g}, √(sum_100 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ε * ∫ g, sum_100 D (of g *ᵥ D.y₀) ^ k ∂ν
    rw [h_loc_17865]
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top) hm.2).ne ht
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at h1
    have h_loc_1654 : 2 * (A * A₁ / R) ≤ ε * E⁻¹ := by
      rw [← mul_div_assoc, div_le_iff₀ hlo_118, h_loc_18331]
      have : ε * E⁻¹ * (2 * (A * A₁) * E / ε + 1) = 2 * (A * A₁) + ε * E⁻¹ := by field_simp
      rw [this]
      have : 0 ≤ ε * E⁻¹ := by positivity
      linarith
    calc _ ≤ 2 * (A * A₁ / R) * m.toReal := h1
      _ ≤ ε * E⁻¹ * m.toReal := by gcongr
      _ = ε * (E⁻¹ * m.toReal) := by ring
      _ ≤ ε * ∫ g, sum_100 D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr

end finite_scale_index.polynomial_differentiation_condition_1

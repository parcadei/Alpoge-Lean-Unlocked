import P.IsIntegralOfPrimeLocalTests_M14108
import P.SumPullbackEqOfBilinearFormEq_M47845
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.G
open Matrix Complex Filter Topology Metric
open finite_scale_index.L
section
variable {m : Type} [Fintype m] [DecidableEq m] {a U Z W : Matrix m m ℂ} {c : ℂ}
theorem mul_list_prod_eq_zero_of_mem (h : a ^ 3 = -a) (e : a * W = c • W) (hc : c ^ 3 + c ≠ 0) : W = 0 := by
  have := congrArg (· * W) h
  simp only [pow_three, mul_assoc, e, mul_smul_comm, neg_mul] at this
  exact (smul_eq_zero.1 (show (c ^ 3 + c) • W = 0 by linear_combination (norm := module) this)).resolve_left hc
theorem reverse_prod_mul_eq_zero_of_mem (h : a ^ 3 = -a) (e : W * a = c • W) (hc : c ^ 3 + c ≠ 0) : W = 0 := by
  have := congrArg (W * ·) h
  simp only [pow_three, ← mul_assoc, e, smul_mul_assoc, mul_neg] at this
  exact (smul_eq_zero.1 (show (c ^ 3 + c) • W = 0 by linear_combination (norm := module) this)).resolve_left hc
def weighted_derivative_sequence (s : ℂ) (a : Matrix m m ℂ) : Matrix m m ℂ := -((2 : ℂ)⁻¹ • (s • a + a ^ 2))
theorem weighted_sequence_eigenvector (h : a ^ 3 = -a) {s : ℂ} (hs : s ^ 2 = -1) : weighted_derivative_sequence s a * a = s • weighted_derivative_sequence s a ∧ a * weighted_derivative_sequence s a = s • weighted_derivative_sequence s a := by
  have h1 : a * (a * a) = -a := (pow_three a).symm.trans h
  simp only [weighted_derivative_sequence, sq a, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, h1, and_self]
  linear_combination (norm := module) ((2 : ℂ)⁻¹ * hs) • a
theorem spectral_projector_mul_vec {s : ℂ} (hs : s ^ 2 = -1) (e : a * W = s • W) : weighted_derivative_sequence s a * W = W := by
  simp only [weighted_derivative_sequence, sq a, neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_assoc, e]
  linear_combination (norm := module) (-hs) • W
theorem double_imaginary_cube_add_ne_zero {s : ℂ} (hs : s ^ 2 = -1) : (2 * s) ^ 3 + 2 * s ≠ 0 := fun h => by
  have : s = 0 := by linear_combination (-1 / 6 : ℂ) * h + (4 / 3 : ℂ) * s * hs
  simp [this] at hs
theorem weighted_derivative_products_eq_zero (h : a ^ 3 = -a) {s : ℂ} (hs : s ^ 2 = -1) (e : a * U - U * a = s • U) : U * weighted_derivative_sequence s a = 0 ∧ weighted_derivative_sequence (-s) a * U = 0 := by
  have hs' : (-s) ^ 2 = -1 := by rw [neg_sq, hs]
  refine ⟨mul_list_prod_eq_zero_of_mem h ?_ (double_imaginary_cube_add_ne_zero hs), reverse_prod_mul_eq_zero_of_mem h ?_ (double_imaginary_cube_add_ne_zero hs')⟩
  · rw [← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc, (weighted_sequence_eigenvector h hs).2, smul_mul_assoc, mul_smul_comm]
    module
  · rw [mul_assoc, show U * a = a * U - s • U by rw [← e, sub_sub_cancel], mul_sub, ← mul_assoc, (weighted_sequence_eigenvector h hs').1,
      smul_mul_assoc, mul_smul_comm]
    module
theorem projected_commutator (h : a ^ 3 = -a) (e : a * U - U * a = -I • U) (g1 : a ^ 2 * Z * a = a * Z * a ^ 2)
    (g2 : a ^ 2 * Z * a ^ 2 = -(a * Z * a)) : weighted_derivative_sequence I a * (U * Z - Z * U) = weighted_derivative_sequence I a * (U * Z - Z * U) * weighted_derivative_sequence I a := by
  have hs : (-I) ^ 2 = -1 := by rw [neg_sq, I_sq]
  obtain ⟨h1, h2⟩ := weighted_derivative_products_eq_zero h hs e
  rw [neg_neg] at h2
  have h3 : a * (1 - weighted_derivative_sequence I a) = -I • weighted_derivative_sequence (-I) a := by
    rw [mul_sub, mul_one, (weighted_sequence_eigenvector h I_sq).2, weighted_derivative_sequence, weighted_derivative_sequence]
    linear_combination (norm := module) I_sq • a
  have h4 := spectral_projector_mul_vec (W := U * (1 - weighted_derivative_sequence I a)) hs (by
    rw [← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc U a, h3, mul_smul_comm, h1, smul_zero, add_zero,
      smul_mul_assoc])
  have h5 : weighted_derivative_sequence I a * Z * weighted_derivative_sequence (-I) a = 0 := by
    simp only [weighted_derivative_sequence, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, g1, g2]
    linear_combination (norm := module) ((-4⁻¹ : ℂ) * I_sq) • (a * Z * a)
  rw [← sub_eq_zero, ← mul_one_sub, mul_sub (weighted_derivative_sequence I a), ← mul_assoc, h2, zero_mul, zero_sub, neg_mul, ← mul_assoc, mul_assoc _ U,
    ← h4, ← mul_assoc, h5, zero_mul, neg_zero]
end
variable {n : ℕ} {L : IntegralLieBracket n} {κ : Type} [Fintype κ] [DecidableEq κ]
theorem trace_add_pairing_eq_zero {x : Fin n → ℝ} (hx : x ∈ homogeneous_system_of_integral_extension L) {T u : Fin n → ℂ} (e : ad L ℂ T *ᵥ u = -I • u) (z : Fin n → ℂ) :
    2 * (weighted_derivative_sequence I (ad L ℂ T) * ad L ℂ (ad L ℂ u *ᵥ z)).trace + u ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ z = 0 := by
  have h1 := ad_skew_adjoint (L := L) u T z
  rw [ad_mul_vec_eq_neg_swap u T, e, dot_killing_mul_vec_eq_trace_2 T] at h1
  generalize ad L ℂ u *ᵥ z = y at h1 ⊢
  have h2 : (ad L ℂ T ^ 2 * ad L ℂ y)ᵀ * scaled_mul_mem_filtration L ℂ = -(scaled_mul_mem_filtration L ℂ * (ad L ℂ y * ad L ℂ T ^ 2)) := by
    simp only [sq, transpose_mul, mul_assoc, transpose_ad_mul_eq_neg_mul_ad, mul_neg]
    simp only [← mul_assoc, transpose_ad_mul_eq_neg_mul_ad, neg_mul, mul_neg, neg_neg]
  have hk : IsUnit (scaled_mul_mem_filtration L ℂ).det := (killing_det_ne_zero hx).isUnit
  have h3 := congrArg (fun M => (M * (scaled_mul_mem_filtration L ℂ)⁻¹).trace) h2
  simp only [mul_nonsing_inv_cancel_right _ _ hk, trace_transpose, neg_mul, trace_neg] at h3
  rw [trace_mul_cycle, nonsing_inv_mul _ hk, one_mul, trace_mul_comm (ad L ℂ y)] at h3
  simp only [weighted_derivative_sequence, neg_mul, smul_mul_assoc, add_mul, trace_neg, trace_smul, trace_add, smul_eq_mul, neg_smul, neg_neg,
    smul_dotProduct] at h1 ⊢
  linear_combination (-I) * h1 - 2⁻¹ * h3 + (u ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ z) * I_sq
variable (L κ) in
def bilinear_indexed_matrix (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] Matrix (κ → Fin n) (κ → Fin n) R :=
  LinearMap.mk₂ R (fun u z => (2 : R) • tensor_action κ (ad L R (ad L R u *ᵥ z)) + (u ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ z) • 1)
    (fun _ _ _ => by simp only [ad_add_3, add_mulVec, map_add, add_dotProduct]; module)
    (fun _ _ _ => by simp only [ad_smul_of_comm_ring, smul_mulVec, map_smul, smul_dotProduct, smul_eq_mul]; module)
    (fun _ _ _ => by simp only [ad_add_3, mulVec_add, map_add, dotProduct_add]; module)
    (fun _ _ _ => by simp only [ad_smul_of_comm_ring, mulVec_smul, map_smul, dotProduct_smul, smul_eq_mul]; module)
theorem map_matrix_ad {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin n → R) :
    (ad L R u).map f = ad L S (f ∘ u) := by
  ext i j
  simp [ad, Matrix.sum_apply]
theorem map_bilinear_indexed_matrix {S : Type} [CommRing S] (f : ℤ →+* S) (u z : Fin n → ℤ) :
    (bilinear_indexed_matrix L κ ℤ u z).map f = bilinear_indexed_matrix L κ S (f ∘ u) (f ∘ z) := by
  have h1 : f ∘ (ad L ℤ u *ᵥ z) = ad L S (f ∘ u) *ᵥ (f ∘ z) := funext fun i => by
    rw [← map_matrix_ad]; exact RingHom.map_mulVec f _ _ i
  have h2 : f (u ⬝ᵥ scaled_mul_mem_filtration L ℤ *ᵥ z) = (f ∘ u) ⬝ᵥ scaled_mul_mem_filtration L S *ᵥ (f ∘ z) := by simp [dotProduct, mulVec, scaled_mul_mem_filtration]
  rw [bilinear_indexed_matrix, bilinear_indexed_matrix, LinearMap.mk₂_apply, LinearMap.mk₂_apply, ← h1, ← h2, ← map_matrix_ad, ← map_tensor_action]
  ext I J
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_ofNat, one_apply,
    apply_ite f, map_one, map_zero]
theorem bilinear_matrix_equivariant {R : Type} [CommRing R] {g g' : Matrix (Fin n) (Fin n) R} (h : SurjectiveParabolicLieEndomorphism L g) (e : g * g' = 1) (u z : Fin n → R) :
    lie_representation_of_adjoint_generation κ g * bilinear_indexed_matrix L κ R u z = bilinear_indexed_matrix L κ R (g *ᵥ u) (g *ᵥ z) * lie_representation_of_adjoint_generation κ g := by
  have h1 : (g *ᵥ u) ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ g *ᵥ z = u ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ z := by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.scaled_mul_mem_filtration e]
  simp only [bilinear_indexed_matrix, LinearMap.mk₂_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h1, ← h.exists_integral_commutator_expansion,
    tensor_action_intertwining (h _)]
theorem mul_bilinear_matrix_eq_zero {R p : Type} [CommRing R] {W : Matrix p (κ → Fin n) R} {u : Fin n → R}
    (h : ∀ i, W * bilinear_indexed_matrix L κ R u (Pi.single i 1) = 0) (z : Fin n → R) : W * bilinear_indexed_matrix L κ R u z = 0 := by
  rw [pi_eq_sum_univ' z, map_sum, Matrix.mul_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, Matrix.mul_smul, h, smul_zero]

theorem e_neg_mul_of_eigenvector (D : IsHypersurfacePresentation) {Z : complex_coordinate_condition D.n ℂ} (h : ad D.L ℂ Z ^ 3 = 0) : D.e2 Z * D.e2 (-Z) = 1 := by
  have h1 : ad D.L ℂ Z * (ad D.L ℂ Z * ad D.L ℂ Z) = 0 := (pow_three _).symm.trans h
  simp only [IsHypersurfacePresentation.e2, ad_neg_2, sq, neg_mul, mul_neg, neg_neg, add_mul, mul_add, mul_one, one_mul, smul_mul_assoc,
    mul_smul_comm, mul_assoc, h1, mul_zero, smul_zero]
  module
theorem complexification_add (u v : Fin n → ℝ) : block_mem_lie_algebra_iff (u + v) = block_mem_lie_algebra_iff u + block_mem_lie_algebra_iff v := funext fun _ => ofReal_add _ _
theorem complexify_ad_mul_vec_1 (u v : Fin n → ℝ) : ad L ℂ (block_mem_lie_algebra_iff u) *ᵥ block_mem_lie_algebra_iff v = block_mem_lie_algebra_iff (ad L ℝ u *ᵥ v) := by rw [ad_complexification, complexify_mul_vec_1]
theorem parabolic_lie_automorphism_transform {g : Matrix (Fin n) (Fin n) ℝ} (h : SurjectiveParabolicLieEndomorphism L g) : SurjectiveParabolicLieEndomorphism L (g.map ofRealHom) := fun x => by
  have h1 : ∀ v, g.map ofRealHom * ad L ℂ (block_mem_lie_algebra_iff v) = ad L ℂ (g.map ofRealHom *ᵥ block_mem_lie_algebra_iff v) * g.map ofRealHom := fun v => by
    have := congrArg (·.map ofRealHom) (h v)
    simp only [Matrix.map_mul] at this
    rw [show g.map ofRealHom *ᵥ block_mem_lie_algebra_iff v = _ from (complexify_mul_vec_1 g v).symm, ad_complexification, ad_complexification]
    exact this
  rw [show x = block_mem_lie_algebra_iff (fun i => (x i).re) + I • block_mem_lie_algebra_iff fun i => (x i).im from funext fun i => by simp [block_mem_lie_algebra_iff, mul_comm I]]
  simp only [ad_add_3, ad_smul_of_comm_ring, mulVec_add, mulVec_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1]

theorem exists_nilpotent_stabilizer (aut : N.zilber_pink_height_bound_13) (D : IsHypersurfacePresentation) {x h : complex_coordinate_condition D.n ℝ} (t : IndicatorDecomposition D.L x h) : ∃ η : complex_coordinate_condition D.n ℂ, ad D.L ℂ η ^ 3 = 0 ∧
    D.e2 (-η) * D.exi_101 x = D.exi_101 x ∧ η = block_mem_lie_algebra_iff h + I • block_mem_lie_algebra_iff (ad D.L ℝ h *ᵥ x) ∧
    ∀ u ∈ DifferentialHeightData D.L h 1, ad D.L ℂ (D.e2 η *ᵥ block_mem_lie_algebra_iff x) *ᵥ block_mem_lie_algebra_iff u = -I • block_mem_lie_algebra_iff u := by
  obtain ⟨η, hη⟩ : ∃ η, η = block_mem_lie_algebra_iff h + I • block_mem_lie_algebra_iff (ad D.L ℝ h *ᵥ x) := ⟨_, rfl⟩
  have cn : ∀ v : complex_coordinate_condition D.n ℝ, block_mem_lie_algebra_iff (-v) = -block_mem_lie_algebra_iff v := fun v => funext fun _ => ofReal_neg _
  have h1 : ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ η = I • η := by
    rw [hη, mulVec_add, mulVec_smul, complexify_ad_mul_vec_1, complexify_ad_mul_vec_1, t.sq_le_sum_norm_pow_sq, ad_mul_vec_eq_neg_swap x h, cn]
    linear_combination (norm := module) (-I_sq) • block_mem_lie_algebra_iff (ad D.L ℝ h *ᵥ x)
  have hm : -x ∈ homogeneous_system_of_integral_extension D.L := ⟨by rw [ad_neg_2, Odd.neg_pow (n := 3) ⟨1, rfl⟩, t.mem.1], by rw [ad_neg_2, neg_sq]; exact t.mem.2⟩
  have h2 : ad D.L ℂ η ^ 3 = 0 := ((aut ⟨D.n, D.L, -x, hm⟩).2.2 _ (mem_connectedComponentIn hm)).2.1 η (by
    simp only [IsHypersurfacePresentation.pm, IsHypersurfacePresentation.complex_structure_intertwine, cn, ad_neg_2, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, neg_mulVec, h1, mulVec_neg,
      mulVec_smul]
    linear_combination (norm := module) (-I_sq) • η)
  have h3 := (weighted_derivative_products_eq_zero (ad_cube_eq_neg t.mem) I_sq (U := ad D.L ℂ η) (by rw [← ad_mul_vec_eq_commutator, h1, ad_smul_of_comm_ring])).1
  refine ⟨η, h2, ?_, hη, ?_⟩
  · show _ * weighted_derivative_sequence I _ = weighted_derivative_sequence I _
    simp only [IsHypersurfacePresentation.e2, IsHypersurfacePresentation.complex_structure_intertwine, ad_neg_2, sq, add_mul, one_mul, neg_mul, smul_mul_assoc, mul_assoc, h3, neg_zero, mul_zero,
      smul_zero, add_zero]
  have h4 : D.e2 η *ᵥ block_mem_lie_algebra_iff x = block_mem_lie_algebra_iff (x + ad D.L ℝ h *ᵥ x) - I • block_mem_lie_algebra_iff h := by
    rw [IsHypersurfacePresentation.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap η, h1, mulVec_neg,
      mulVec_smul, ad_mul_vec_self_1, complexification_add, hη]
    linear_combination (norm := module) (-I_sq) • block_mem_lie_algebra_iff (ad D.L ℝ h *ᵥ x)
  have e := e_neg_mul_of_eigenvector D h2
  have h5 : ad D.L ℂ (D.e2 η *ᵥ block_mem_lie_algebra_iff x) ^ 3 = -ad D.L ℂ (D.e2 η *ᵥ block_mem_lie_algebra_iff x) := by
    rw [SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq ((aut D).1 η h2).2 e, ← neg_mul, ← mul_neg, ← ad_cube_eq_neg t.mem]
    simp only [pow_three, mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), mul_eq_one_comm.1 e, one_mul]
  rw [h4] at h5 ⊢
  obtain ⟨p, hp, q, hq, e1, -⟩ := t.commute_or_bounded_common_multiple
  have abv_100 : ∀ u ∈ DifferentialHeightData D.L h 1, ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) *ᵥ u ∈ DifferentialHeightData D.L h 1 ∧
      ad D.L ℂ (block_mem_lie_algebra_iff (x + ad D.L ℝ h *ᵥ x) - I • block_mem_lie_algebra_iff h) *ᵥ block_mem_lie_algebra_iff u = block_mem_lie_algebra_iff (ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) *ᵥ u) - I • block_mem_lie_algebra_iff u :=
    fun u hu => ⟨by
      rw [fixed_or_fixed_iff_ad_eigenvalue, exists_section_derivative_matrix, fixed_or_fixed_iff_ad_eigenvalue.1 hu, mulVec_smul, mulVec_add (ad D.L ℝ h), add_eq_right, e1, mulVec_add, fixed_or_fixed_iff_ad_eigenvalue.1 hp,
        fixed_or_fixed_iff_ad_eigenvalue.1 hq, show p + q + ((1 : ℝ) • p + (-1 : ℝ) • q) = (2 : ℝ) • p by module, ad_smul_of_comm_ring, smul_mulVec,
        t.exi_138 (mul_vec_mem_of_weight_add hp hu) (by norm_num), smul_zero], by
      rw [ad_sub_1, ad_smul_of_comm_ring, sub_mulVec, smul_mulVec, complexify_ad_mul_vec_1, complexify_ad_mul_vec_1, fixed_or_fixed_iff_ad_eigenvalue.1 hu, one_smul]⟩
  intro u hu
  have h7 := congrArg (· *ᵥ block_mem_lie_algebra_iff u) h5
  obtain ⟨a1, evr_100⟩ := abv_100 u hu
  obtain ⟨a2, blm_100⟩ := abv_100 _ a1
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec, mulVec_sub, mulVec_smul, evr_100, blm_100, (abv_100 _ a2).2] at h7
  generalize ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) = S at *
  have h_loc_9582 : S *ᵥ S *ᵥ u = 0 := funext fun i => by
    have := congrArg im (congrFun h7 i)
    simp only [block_mem_lie_algebra_iff, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, sub_im, mul_im, neg_im, sub_re, mul_re, I_re,
      I_im, ofReal_re, ofReal_im] at this
    show _ = (0 : ℝ)
    linarith
  have h_loc_102 : S *ᵥ u = 0 := funext fun i => by
    have := congrArg re (congrFun h7 i)
    simp only [h_loc_9582, mulVec_zero, Pi.zero_apply, block_mem_lie_algebra_iff, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, sub_im, mul_im,
      neg_re, sub_re, mul_re, I_re, I_im, ofReal_re, ofReal_im] at this
    show _ = (0 : ℝ)
    linarith
  rw [evr_100, h_loc_102, show block_mem_lie_algebra_iff (0 : complex_coordinate_condition D.n ℝ) = 0 from funext fun _ => ofReal_zero, zero_sub, neg_smul]

end finite_scale_index.analytic_on_complex_ball.G

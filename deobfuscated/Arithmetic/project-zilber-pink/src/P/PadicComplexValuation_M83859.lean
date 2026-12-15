import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.A
open Matrix finite_scale_index.L finite_scale_index.Lie Complex
variable {n m r : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket m} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}

abbrev InvariantTensorStabilizer := ℂ ≃+* ℂ
def exists_alg_equiv_of_fixed_values : InvariantTensorStabilizer := starRingAut
theorem mem_even_theta (a : ℂ) : exists_alg_equiv_of_fixed_values a = star a := rfl
variable (L) in
def B : complex_coordinate_condition n ℂ →ₗ[ℂ] complex_coordinate_condition n ℂ →ₗ[ℂ] complex_coordinate_condition n ℂ := LinearMap.mk₂ ℂ (fun x y => ad L ℂ x *ᵥ y) (fun x y z => by rw [ad_add_3, add_mulVec])
  (fun c x y => by rw [ad_smul_of_comm_ring, smul_mulVec]) (fun _ _ _ => mulVec_add _ _ _) fun _ _ _ => mulVec_smul _ _ _
def S (σ : InvariantTensorStabilizer) : complex_coordinate_condition n ℂ →ₛₗ[σ.toRingHom] complex_coordinate_condition n ℂ :=
  ⟨⟨fun x => σ ∘ x, fun _ _ => funext fun _ => map_add σ _ _⟩, fun _ _ => funext fun _ => map_mul σ _ _⟩
def GeneratedFunctionAlgebra (E : IntermediateField ℚ ℂ) (x : complex_coordinate_condition n ℂ) : Prop := ∀ k, x k ∈ E
def PadicComplexValuation (E : IntermediateField ℚ ℂ) (σ ρ : InvariantTensorStabilizer) : Prop := ∀ a ∈ E, star a = a → σ a = ρ a
section
variable (σ ρ : InvariantTensorStabilizer) (x y z : complex_coordinate_condition n ℂ)
theorem bracket_eq_ad_mul_vec_1 : B L x y = ad L ℂ x *ᵥ y := rfl
theorem prod_linear_combinations_eq_det_smul : B L x y = -B L y x := ad_mul_vec_eq_neg_swap x y
theorem fderiv_chart_comp_symm : B L x x = 0 := ad_mul_vec_self_1 x
theorem eval_complexity_bound : B L x (B L y z) = B L (B L x y) z + B L y (B L x z) := exists_section_derivative_matrix x y z
theorem map_smul_semilinear (c : ℂ) : S σ (c • x) = σ c • S σ x := funext fun _ => map_mul σ _ _
theorem action_map_binary_operation : S σ (B L x y) = B L (S σ x) (S σ y) := funext fun i =>
  show σ ((ad L ℂ x *ᵥ y) i) = (ad L ℂ (σ ∘ x) *ᵥ σ ∘ y) i by simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem apply_mul_vec (M : Matrix (Fin m) (Fin n) ℂ) : S σ (M *ᵥ x) = M.map σ *ᵥ S σ x := funext fun i =>
  show σ ((M *ᵥ x) i) = (M.map σ *ᵥ σ ∘ x) i by simp [mulVec, dotProduct]
theorem reindex_reindex_1 : S σ (S ρ x) = S (ρ.trans σ) x := rfl
theorem symm_action_action : S σ.symm (S σ x) = x := funext fun _ => σ.symm_apply_apply _
theorem action_symm_cancel : S σ (S σ.symm x) = x := funext fun _ => σ.apply_symm_apply _
theorem subspace_image_involution : S exists_alg_equiv_of_fixed_values (S exists_alg_equiv_of_fixed_values x) = x := funext fun _ => star_star _
theorem scalar_action_fixes_real (y : complex_coordinate_condition n ℝ) : S exists_alg_equiv_of_fixed_values (block_mem_lie_algebra_iff y) = block_mem_lie_algebra_iff y := funext fun _ => conj_ofReal _
theorem coordinates_ad_mul_vec (u v : complex_coordinate_condition n ℝ) : block_mem_lie_algebra_iff (ad L ℝ u *ᵥ v) = B L (block_mem_lie_algebra_iff u) (block_mem_lie_algebra_iff v) := by rw [bracket_eq_ad_mul_vec_1, ad_complexification, complexify_mul_vec_1]
theorem block_map_injective : Function.Injective (block_mem_lie_algebra_iff (n := n)) := fun _ _ e => funext fun i => ofReal_injective (congrFun e i)
variable {σ ρ x y z}
theorem stabilizer_map_ne_zero (h : x ≠ 0) : S σ x ≠ 0 := fun e => h (by rw [← symm_action_action σ x, e, map_zero])
theorem logarithmic_size_estimate (h : S exists_alg_equiv_of_fixed_values x = x) : ∃ y, block_mem_lie_algebra_iff y = x := ⟨fun i => (x i).re, funext fun i => conj_eq_iff_re.1 (congrFun h i)⟩
theorem GeneratedFunctionAlgebra.congr (h : GeneratedFunctionAlgebra E x) (a : ∀ a ∈ E, ρ a = σ a) : S ρ x = S σ x := funext fun k => a _ (h k)
theorem GeneratedFunctionAlgebra.conj (h : GeneratedFunctionAlgebra E x) (a : ∀ a ∈ E, ρ a = star (σ a)) : S ρ x = S exists_alg_equiv_of_fixed_values (S σ x) := funext fun k => a _ (h k)
theorem GeneratedFunctionAlgebra.ope_100 (h : GeneratedFunctionAlgebra E x) (cm : complex_matrix_function_condition E) (σ : InvariantTensorStabilizer) : S exists_alg_equiv_of_fixed_values (S σ x) = S σ (S exists_alg_equiv_of_fixed_values x) := funext fun k => (cm.2.2 σ _ (h k)).2.symm
theorem GeneratedFunctionAlgebra.add (h : GeneratedFunctionAlgebra E x) (h' : GeneratedFunctionAlgebra E y) : GeneratedFunctionAlgebra E (x + y) := fun k => add_mem (h k) (h' k)
theorem GeneratedFunctionAlgebra.smul {c : ℂ} (a : c ∈ E) (h : GeneratedFunctionAlgebra E x) : GeneratedFunctionAlgebra E (c • x) := fun k => mul_mem a (h k)
theorem GeneratedFunctionAlgebra.exists_integral_commutator_expansion (h : GeneratedFunctionAlgebra E x) (h' : GeneratedFunctionAlgebra E y) : GeneratedFunctionAlgebra E (B L x y) := fun i =>
  show ∑ k, ad L ℂ x i k * y k ∈ E from sum_mem fun k _ => mul_mem (by
    rw [ad, Matrix.sum_apply]
    exact sum_mem fun l _ => mul_mem (h l) (intCast_mem E _)) (h' k)
theorem negative_weight_eigenvalue {J : complex_coordinate_condition n ℝ} {μ : ℤ} (h : B L (block_mem_lie_algebra_iff J) x = (I * μ) • x) : B L (block_mem_lie_algebra_iff J) (S exists_alg_equiv_of_fixed_values x) = (I * (-μ : ℤ)) • S exists_alg_equiv_of_fixed_values x := by
  rw [← scalar_action_fixes_real J, ← action_map_binary_operation, h, map_smul_semilinear, mem_even_theta]; simp
theorem weight_space_eq_iinf {μ ν : ℤ} (h : (I * μ) • x = (I * ν) • x) (d : x ≠ 0) : μ = ν :=
  Int.cast_injective (mul_left_cancel₀ I_ne_zero (smul_left_injective ℂ d h))
theorem mem_extended_matrix_subspace_1 (cm : complex_matrix_function_condition E) {a : ℂ} (h : a ∈ E) : star a ∈ E := (cm.2.2 exists_alg_equiv_of_fixed_values a h).1
theorem PadicComplexValuation.symm (h : PadicComplexValuation E σ ρ) : PadicComplexValuation E ρ σ := fun u v w => (h u v w).symm
theorem PadicComplexValuation.exists_rescaled_parameter_bounds (cm : complex_matrix_function_condition E) (h : PadicComplexValuation E σ ρ) : (∀ a ∈ E, ρ a = σ a) ∨ ∀ a ∈ E, ρ a = star (σ a) := by
  obtain ⟨b, evr_100, blm_100⟩ := cm.2.1
  obtain ⟨d, d1, d2, d3⟩ : ∃ d ∈ E, d ≠ 0 ∧ star d = -d := ⟨b - star b, sub_mem evr_100 (mem_extended_matrix_subspace_1 cm evr_100),
    fun e => blm_100 (conj_eq_iff_im.1 (sub_eq_zero.1 e).symm), by simp⟩
  have k := h (d * d) (mul_mem d1 d1) (by simp [d3])
  have u : ∀ a ∈ E, σ a + star (σ a) = ρ a + ρ (star a) ∧ σ d * (σ a - star (σ a)) = ρ d * (ρ a - ρ (star a)) := fun a m => by
    rw [← (cm.2.2 σ a m).2, ← map_add, ← map_add, ← map_sub, ← map_sub, ← map_mul, ← map_mul]
    exact ⟨h _ (add_mem m (mem_extended_matrix_subspace_1 cm m)) (by simp [add_comm]), h _ (mul_mem d1 (sub_mem m (mem_extended_matrix_subspace_1 cm m))) (by
      rw [star_mul', d3, star_sub, star_star]; ring)⟩
  have z : (2 : ℂ) * ρ d ≠ 0 := mul_ne_zero two_ne_zero ((map_ne_zero ρ).2 d2)
  rw [map_mul, map_mul] at k
  refine (mul_self_eq_mul_self_iff.1 k).imp (fun e a m => mul_left_cancel₀ z ?_) fun e a m => mul_left_cancel₀ z ?_
  · linear_combination -(ρ d * (u a m).1) - (u a m).2 + (σ a - star (σ a)) * e
  · linear_combination -(ρ d * (u a m).1) - (u a m).2 + (σ a - star (σ a)) * e
end

theorem height_data_reindex (cm : complex_matrix_function_condition E) : ∃ θ ∈ E, IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : InvariantTensorStabilizer, σ θ = ρ θ → PadicComplexValuation E σ ρ) ∧
    ∃ T : Finset InvariantTensorStabilizer, (∀ ρ : InvariantTensorStabilizer, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ := by
  have := cm.1
  let K : IntermediateField ℚ ℂ := E ⊓ (exists_alg_equiv_of_fixed_values.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField
    fun q => map_ratCast exists_alg_equiv_of_fixed_values q
  have : FiniteDimensional ℚ K := .of_injective (IntermediateField.inclusion (inf_le_left : K ≤ E)).toLinearMap
    (IntermediateField.inclusion_injective inf_le_left)
  obtain ⟨t, ht⟩ := Field.exists_primitive_element ℚ K
  have al : IsAlgebraic ℤ (t : ℂ) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) t).algebraMap (A := ℂ))
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := al.exists_integral_multiple
  have t2 : star (t : ℂ) = t := t.2.2
  refine ⟨N • t, zsmul_mem t.2.1 N, hN, by rw [star_zsmul, t2], fun σ ρ e a a1 a2 => ?_, ?_⟩
  · rw [map_zsmul, map_zsmul] at e
    have : K ≤ (σ.toRingHom.eqLocusField ρ.toRingHom).toIntermediateField fun q =>
        (map_ratCast σ q).trans (map_ratCast ρ q).symm := by
      rw [← IntermediateField.lift_top ℚ K, ← ht, IntermediateField.lift_adjoin_simple, IntermediateField.adjoin_simple_le_iff]
      exact smul_right_injective ℂ is_compatible_lie_extension e
    exact this ⟨a1, a2⟩
  · obtain ⟨p, p1, p2⟩ := hN
    generalize N • (t : ℂ) = θ at *
    have f : (Set.range fun σ : InvariantTensorStabilizer => σ θ).Finite := (p.rootSet_finite ℂ).subset (by
      rintro _ ⟨σ, rfl⟩
      exact (Polynomial.mem_rootSet_of_ne p1.ne_zero).2 ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom θ p).trans
        ((congrArg _ p2).trans (map_zero _))))
    obtain ⟨s, hs⟩ := (Set.surjOn_image (fun σ : InvariantTensorStabilizer => σ θ) Set.univ).exists_bijOn_subset
    have g := (f.subset (Set.image_subset_range _ s)).of_finite_image hs.2.injOn
    exact ⟨g.toFinset, fun ρ => (hs.2.surjOn ⟨ρ, trivial, rfl⟩).imp fun σ a => ⟨g.mem_toFinset.2 a.1, a.2⟩,
      fun σ a ρ b => hs.2.injOn (g.mem_toFinset.1 a) (g.mem_toFinset.1 b)⟩

section
variable {V W : Submodule ℂ (complex_coordinate_condition n ℂ)} {e f : Fin r → complex_coordinate_condition n ℂ} {c : Fin r → ℂ} {x y : complex_coordinate_condition n ℂ} {σ ρ : InvariantTensorStabilizer}
variable (L V W) in
def trdeg_of_independent_coordinate_polynomials : Submodule ℂ (complex_coordinate_condition n ℂ) := ⨅ v ∈ V, W.comap ((B L).flip v)
theorem mem_bilinear_preimage_iff : x ∈ trdeg_of_independent_coordinate_polynomials L V W ↔ ∀ v ∈ V, B L x v ∈ W := by simp [trdeg_of_independent_coordinate_polynomials, Submodule.mem_iInf]
theorem transcendental_parameter_sub_const (h : W ≤ V) : Lie.Sub L (trdeg_of_independent_coordinate_polynomials L V W) := fun x a y b => mem_bilinear_preimage_iff.2 fun v m => by
  rw [show B L (exists_integral_commutator_expansion L ℂ x y) v = _ from eq_sub_of_add_eq (eval_complexity_bound x y v).symm]
  exact sub_mem (mem_bilinear_preimage_iff.1 a _ (h (mem_bilinear_preimage_iff.1 b v m))) (mem_bilinear_preimage_iff.1 b _ (h (mem_bilinear_preimage_iff.1 a v m)))
theorem aev_100 (s : Lie.Sub L V) (h : ∀ v ∈ V, ∀ w ∈ W, B L v w ∈ W) (x : complex_coordinate_condition n ℂ) : Lie.Sub L (V ⊓ W.comap (B L x)) :=
  fun u a v b => ⟨s u a.1 v b.1, show B L x (B L u v) ∈ W by
    rw [eval_complexity_bound, prod_linear_combinations_eq_det_smul]; exact add_mem (neg_mem (h v b.1 _ a.2)) (h u a.1 _ b.2)⟩
theorem lie_sub_comap (s : Lie.Sub L V) (σ : InvariantTensorStabilizer) : Lie.Sub L (V.comap (S σ)) := fun u a v b =>
  show S σ (B L u v) ∈ V by rw [action_map_binary_operation]; exact s _ a _ b
theorem lie_submodule_comap {g : complex_coordinate_condition m ℂ →ₗ[ℂ] complex_coordinate_condition n ℂ} (h : ∀ u v, g (B L' u v) = B L (g u) (g v)) (s : Lie.Sub L V) :
    Lie.Sub L' (V.comap g) := fun u a v b => show g (B L' u v) ∈ V by rw [h]; exact s _ a _ b
variable (L e f) in
def eventually_zero_of_wronskian_eq_zero : Submodule ℂ (complex_coordinate_condition n ℂ) := sInf {W | Lie.Sub L W ∧ ∀ i, e i ∈ W ∧ f i ∈ W}
theorem mem_span_pow_mono : Lie.Sub L (eventually_zero_of_wronskian_eq_zero L e f) := fun x a y b => Submodule.mem_sInf.2 fun W h =>
  h.1 x (Submodule.mem_sInf.1 a W h) y (Submodule.mem_sInf.1 b W h)
theorem bracket_mem (a : x ∈ eventually_zero_of_wronskian_eq_zero L e f) (b : y ∈ eventually_zero_of_wronskian_eq_zero L e f) : B L x y ∈ eventually_zero_of_wronskian_eq_zero L e f := mem_span_pow_mono x a y b
theorem basis_vector_mem (i : Fin r) : e i ∈ eventually_zero_of_wronskian_eq_zero L e f := Submodule.mem_sInf.2 fun _ h => (h.2 i).1
theorem coordinate_mem_generated_set (i : Fin r) : f i ∈ eventually_zero_of_wronskian_eq_zero L e f := Submodule.mem_sInf.2 fun _ h => (h.2 i).2
theorem valuation_mixed_terms_le (s : Lie.Sub L W) (h : ∀ i, e i ∈ W ∧ f i ∈ W) : eventually_zero_of_wronskian_eq_zero L e f ≤ W := sInf_le ⟨s, h⟩
theorem mem_comap_height_bound (h : ∀ v ∈ eventually_zero_of_wronskian_eq_zero L e f, ∀ w ∈ W, B L v w ∈ W) (a : ∀ i, B L x (e i) ∈ W ∧ B L x (f i) ∈ W) : x ∈ trdeg_of_independent_coordinate_polynomials L (eventually_zero_of_wronskian_eq_zero L e f) W :=
  mem_bilinear_preimage_iff.2 fun _ m => (valuation_mixed_terms_le (aev_100 mem_span_pow_mono h x) (fun i => ⟨⟨basis_vector_mem i, (a i).1⟩, coordinate_mem_generated_set i, (a i).2⟩) m).2
theorem generated_lie_image_mem (s : Lie.Sub L W) (h : ∀ i, S σ (e i) ∈ W ∧ S σ (f i) ∈ W) (a : x ∈ eventually_zero_of_wronskian_eq_zero L e f) : S σ x ∈ W := valuation_mixed_terms_le (lie_sub_comap s σ) h a
theorem bracket_mem_bot_right : ∀ v ∈ V, ∀ w ∈ (⊥ : Submodule ℂ (complex_coordinate_condition n ℂ)), B L v w ∈ (⊥ : Submodule ℂ (complex_coordinate_condition n ℂ)) := fun v _ w z => by
  rw [show w = 0 from z, map_zero]; exact zero_mem _

variable (L E A e f c) in
structure IndicatorDecomposition : Prop where
  two : ∀ i, A i i = 2
  e0 : ∀ i, e i ≠ 0
  mul_idempotent_both : ∀ i, GeneratedFunctionAlgebra E (e i)
  matrix_coordinate_polynomial_of_nondegenerate : ∀ i, GeneratedFunctionAlgebra E (f i)
  matrix_transform_bound_mono_1 : ∀ i, S exists_alg_equiv_of_fixed_values (e i) = c i • f i
  he : ∀ i j, B L (B L (e j) (f j)) (e i) = (A i j : ℂ) • e i
  lie_generators_eq_smul : ∀ i j, i ≠ j → B L (e i) (f j) = 0
variable (L E e f) in
def ProjectiveThetaUniformization : Prop := ∀ σ : InvariantTensorStabilizer, PadicComplexValuation E σ (.refl ℂ) ∨ ∀ i j, B L (S σ (e i)) (e j) = 0 ∧ B L (S σ (e i)) (f j) = 0
namespace IndicatorDecomposition
variable (t : IndicatorDecomposition L E A e f c) (i j : Fin r)
include t
theorem annihilate_creation_prod_of_vanish : c i ≠ 0 := left_ne_zero_of_smul (t.matrix_transform_bound_mono_1 i ▸ stabilizer_map_ne_zero (t.e0 i))
theorem pair_eq_code_of_equality : f i ≠ 0 := right_ne_zero_of_smul (t.matrix_transform_bound_mono_1 i ▸ stabilizer_map_ne_zero (t.e0 i))
theorem adjoint_intertwining : B L (B L (e i) (f i)) (e i) = (2 : ℂ) • e i := by rw [t.he, t.two]; simp
theorem lie_residual_commutes : B L (e i) (f i) ≠ 0 := fun z => smul_ne_zero two_ne_zero (t.e0 i) ((t.adjoint_intertwining i).symm.trans (by rw [z]; simp))
theorem siegel_lattice_integrality : star (c i) = c i := by
  have a : star (c i) • S exists_alg_equiv_of_fixed_values (f i) = e i := by rw [← mem_even_theta, ← map_smul_semilinear, ← t.matrix_transform_bound_mono_1, subspace_image_involution]
  have b : star (c i) • S exists_alg_equiv_of_fixed_values (B L (e i) (f i)) = -c i • B L (e i) (f i) := by
    rw [action_map_binary_operation, ← map_smul, a, t.matrix_transform_bound_mono_1, map_smul, LinearMap.smul_apply, prod_linear_combinations_eq_det_smul, smul_neg, neg_smul]
  have d := congrArg (fun v => star (c i) • B L (e i) (S exists_alg_equiv_of_fixed_values v)) (t.adjoint_intertwining i)
  have k := eval_complexity_bound (L := L) (B L (e i) (f i)) (e i) (f i)
  rw [fderiv_chart_comp_symm, t.adjoint_intertwining, map_smul, LinearMap.smul_apply] at k
  beta_reduce at d
  rw [action_map_binary_operation, ← map_smul, ← LinearMap.smul_apply, ← map_smul, b, map_smul_semilinear, t.matrix_transform_bound_mono_1, map_ofNat] at d
  simp only [map_smul, LinearMap.smul_apply] at d
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (t.annihilate_creation_prod_of_vanish i)) (smul_left_injective ℂ (t.lie_residual_commutes i) (by
    beta_reduce; linear_combination (norm := module) (c i * c i) • k - d))
theorem sf : S exists_alg_equiv_of_fixed_values (f i) = (c i)⁻¹ • e i := by
  rw [eq_inv_smul_iff₀ (t.annihilate_creation_prod_of_vanish i), ← t.siegel_lattice_integrality, ← mem_even_theta, ← map_smul_semilinear, ← t.matrix_transform_bound_mono_1, subspace_image_involution]
theorem valuation_of_directional_difference : S exists_alg_equiv_of_fixed_values (B L (e i) (f i)) = -B L (e i) (f i) := by
  rw [action_map_binary_operation, t.matrix_transform_bound_mono_1, t.sf, map_smul, map_smul, LinearMap.smul_apply, inv_smul_smul₀ (t.annihilate_creation_prod_of_vanish i), prod_linear_combinations_eq_det_smul]
theorem weighted_product_bound : B L (B L (e j) (f j)) (f i) = -(A i j : ℂ) • f i := by
  have d := congrArg (S exists_alg_equiv_of_fixed_values) (t.he i j)
  rw [action_map_binary_operation, t.valuation_of_directional_difference, map_smul_semilinear, t.matrix_transform_bound_mono_1, map_intCast, map_smul, map_neg, LinearMap.neg_apply, smul_comm] at d
  rw [neg_smul, ← smul_right_injective _ (t.annihilate_creation_prod_of_vanish i) d, neg_neg]
theorem transfer_derivation_bounds : B L (B L (e i) (f i)) (B L (e j) (f j)) = 0 := by rw [eval_complexity_bound, t.he, t.weighted_product_bound]; simp
theorem block_matrix_complexity_bound (cm : complex_matrix_function_condition E) : c i ∈ E := by
  obtain ⟨k, a⟩ := Function.ne_iff.1 (t.pair_eq_code_of_equality i)
  rw [(eq_div_iff a).2 (congrFun (t.matrix_transform_bound_mono_1 i) k).symm]
  exact div_mem (mem_extended_matrix_subspace_1 cm (t.mul_idempotent_both i k)) (t.matrix_coordinate_polynomial_of_nondegenerate i k)
theorem lowering_eq_inv_smul_raising (σ : InvariantTensorStabilizer) : S σ (f i) = (σ (c i))⁻¹ • S (exists_alg_equiv_of_fixed_values.trans σ) (e i) := by
  rw [← reindex_reindex_1, t.matrix_transform_bound_mono_1, map_smul_semilinear, inv_smul_smul₀ ((map_ne_zero σ).2 (t.annihilate_creation_prod_of_vanish i))]
theorem specialization_mem_wronskian_locus (a : x ∈ eventually_zero_of_wronskian_eq_zero L e f) : S exists_alg_equiv_of_fixed_values x ∈ eventually_zero_of_wronskian_eq_zero L e f := generated_lie_image_mem mem_span_pow_mono (fun i =>
  ⟨by rw [t.matrix_transform_bound_mono_1]; exact Submodule.smul_mem _ _ (coordinate_mem_generated_set i), by rw [t.sf]; exact Submodule.smul_mem _ _ (basis_vector_mem i)⟩) a
theorem wronskian_locus_stable (cm : complex_matrix_function_condition E) (p : PadicComplexValuation E σ (.refl ℂ)) (a : x ∈ eventually_zero_of_wronskian_eq_zero L e f) : S σ x ∈ eventually_zero_of_wronskian_eq_zero L e f := by
  have : ∀ v ∈ eventually_zero_of_wronskian_eq_zero L e f, GeneratedFunctionAlgebra E v → S σ v ∈ eventually_zero_of_wronskian_eq_zero L e f := fun v a b => (PadicComplexValuation.exists_rescaled_parameter_bounds cm p.symm).elim
    (fun k => by rw [b.congr k]; exact a) fun k => by rw [b.conj k]; exact t.specialization_mem_wronskian_locus a
  exact generated_lie_image_mem mem_span_pow_mono (fun i => ⟨this _ (basis_vector_mem i) (t.mul_idempotent_both i), this _ (coordinate_mem_generated_set i) (t.matrix_coordinate_polynomial_of_nondegenerate i)⟩) a
theorem adjoint_commutator_estimate (F : ProjectiveThetaUniformization L E e f) (p : ¬ PadicComplexValuation E σ ρ) (a : x ∈ eventually_zero_of_wronskian_eq_zero L e f) (b : y ∈ eventually_zero_of_wronskian_eq_zero L e f) : B L (S σ x) (S ρ y) = 0 := by
  have k : ∀ τ : InvariantTensorStabilizer, PadicComplexValuation E τ (σ.trans ρ.symm) → ∀ i, S τ (e i) ∈ trdeg_of_independent_coordinate_polynomials L (eventually_zero_of_wronskian_eq_zero L e f) ⊥ := fun τ q i =>
    mem_comap_height_bound bracket_mem_bot_right ((F τ).resolve_left (fun s => p fun u v w =>
      ρ.symm_apply_eq.1 ((q u v w).symm.trans (s u v w))) i)
  have := mem_bilinear_preimage_iff.1 (generated_lie_image_mem (σ := σ.trans ρ.symm) (transcendental_parameter_sub_const bot_le) (fun i => ⟨k _ (fun _ _ _ => rfl) i, by
    rw [t.lowering_eq_inv_smul_raising]; exact Submodule.smul_mem _ _ (k _ (fun u _ w => (congrArg (σ.trans ρ.symm) w :)) i)⟩) a) y b
  rw [← action_symm_cancel ρ (S σ x), ← action_map_binary_operation, reindex_reindex_1, show B L _ y = 0 from this, map_zero]
theorem mk' (cm : complex_matrix_function_condition E) (operator_relations_of_anticommutation : PairedAnticommutationRelations A ∧ 0 < r) (F : ProjectiveThetaUniformization L E e f) {J : complex_coordinate_condition n ℝ} {μ : InvariantTensorStabilizer → Fin r → ℤ}
    (h : ∀ σ i, B L (block_mem_lie_algebra_iff J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ eventually_zero_of_wronskian_eq_zero L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : ComplexVectorPairData L J E A ⊤, P.Full_1 ∧ P.μ = μ := by
  have sum_vanishes_iff_on_uniqueness_sets : ∀ x, x ∈ exists_uniform_bound_of_small_sq_integral (⊤ : RootCorootAxioms n) := fun x => mem_cell_iff_scaled_bounds.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, operator_relations_of_anticommutation, fun i => ⟨t.e0 i, fun k => ⟨t.mul_idempotent_both i k, t.matrix_coordinate_polynomial_of_nondegenerate i k⟩, t.matrix_transform_bound_mono_1 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.lie_generators_eq_smul i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => sum_vanishes_iff_on_uniqueness_sets _, fun _ _ => sum_vanishes_iff_on_uniqueness_sets _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => generated_lie_image_mem w.1 (fun i => ⟨w.2 σ i, by
      rw [t.lowering_eq_inv_smul_raising]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W tez_100 twm_100 σ i j => (F σ).elim
    (fun p => valuation_mixed_terms_le tez_100 twm_100 (bracket_mem (t.wronskian_locus_stable cm p (basis_vector_mem i)) (basis_vector_mem j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : PadicComplexValuation E σ (.refl ℂ)
  · rcases PadicComplexValuation.exists_rescaled_parameter_bounds cm p.symm with k | k
    · rw [((t.mul_idempotent_both i).exists_integral_commutator_expansion (t.matrix_coordinate_polynomial_of_nondegenerate i)).congr k]; exact t.transfer_derivation_bounds i j
    · rw [((t.mul_idempotent_both i).exists_integral_commutator_expansion (t.matrix_coordinate_polynomial_of_nondegenerate i)).conj k, show S exists_alg_equiv_of_fixed_values (S (.refl ℂ) (B L (e i) (f i))) = _ from t.valuation_of_directional_difference i, map_neg, LinearMap.neg_apply, t.transfer_derivation_bounds, neg_zero]
  · exact t.adjoint_commutator_estimate F p (bracket_mem (basis_vector_mem i) (coordinate_mem_generated_set i)) (bracket_mem (basis_vector_mem j) (coordinate_mem_generated_set j))
end IndicatorDecomposition
end

variable {J : complex_coordinate_condition n ℝ} {U : RootCorootAxioms n} (P : ComplexVectorPairData L J E A U) {σ ρ : InvariantTensorStabilizer}
theorem exi_200 : IndicatorDecomposition L E A P.e P.f P.c := ⟨P.operator_relations_of_anticommutation.1.two, fun i => (P.mem i).1, fun i k => ((P.mem i).2.1 k).1,
  fun i k => ((P.mem i).2.1 k).2, fun i => (P.mem i).2.2, fun i j => (P.rel i j).1.trans (Int.cast_smul_eq_zsmul ℂ _ _).symm,
  fun i j => (P.rel i j).2⟩
theorem con_105 (σ : InvariantTensorStabilizer) (i : Fin r) : B L (block_mem_lie_algebra_iff J) (S σ (P.e i)) = (I * P.μ σ i) • S σ (P.e i) := P.con_105 σ i
theorem theta_ratio_product_eq (h : ∀ a ∈ E, ρ a = σ a) : P.μ ρ = P.μ σ := funext fun i => weight_space_eq_iinf
  (by rw [← con_105, ((exi_200 P).mul_idempotent_both i).congr h, con_105]) (stabilizer_map_ne_zero (σ := ρ) ((exi_200 P).e0 i))
theorem mu_conjugate_eq_neg (h : ∀ a ∈ E, ρ a = star (σ a)) : P.μ ρ = -P.μ σ := funext fun i => weight_space_eq_iinf
  (by rw [← con_105, ((exi_200 P).mul_idempotent_both i).conj h, negative_weight_eigenvalue (con_105 P σ i)]; rfl) (stabilizer_map_ne_zero (σ := ρ) ((exi_200 P).e0 i))
theorem transformed_vector_eigenvalue (cm : complex_matrix_function_condition E) (σ : InvariantTensorStabilizer) (i : Fin r) : B L (block_mem_lie_algebra_iff J) (S σ (P.f i)) = -(I * P.μ σ i) • S σ (P.f i) := by
  rw [(exi_200 P).lowering_eq_inv_smul_raising, map_smul, con_105, mu_conjugate_eq_neg P (σ := σ) fun a m => (cm.2.2 σ a m).2, smul_comm]; simp
theorem gen {W : Submodule ℂ (complex_coordinate_condition n ℂ)} (s : Lie.Sub L W) (h : ∀ σ i, S σ (P.e i) ∈ W) : exists_uniform_bound_of_small_sq_integral U ≤ W := P.gen.2 ⟨s, h⟩
theorem wronskian_index_le_integral_bound : eventually_zero_of_wronskian_eq_zero L P.e P.f ≤ exists_uniform_bound_of_small_sq_integral U := valuation_mixed_terms_le P.gen.1.1 fun i => ⟨P.gen.1.2 (.refl ℂ) i,
  show S (.refl ℂ) _ ∈ _ from (exi_200 P).lowering_eq_inv_smul_raising i _ ▸ Submodule.smul_mem _ _ (P.gen.1.2 _ i)⟩
theorem eval_eq_zero_of_mapped_theta_vanishing {x y : complex_coordinate_condition n ℂ} (a : x ∈ exists_uniform_bound_of_small_sq_integral U) (b : y ∈ eventually_zero_of_wronskian_eq_zero L P.e P.f) : B L x y ∈ eventually_zero_of_wronskian_eq_zero L P.e P.f := by
  have k : ∀ σ i j, B L (S σ (P.e i)) (P.e j) ∈ eventually_zero_of_wronskian_eq_zero L P.e P.f := P.eval_eq_zero_of_mapped_theta_vanishing _ mem_span_pow_mono fun i => ⟨basis_vector_mem i, coordinate_mem_generated_set i⟩
  refine mem_bilinear_preimage_iff.1 (gen P (transcendental_parameter_sub_const le_rfl) (fun σ i => mem_comap_height_bound mem_span_pow_mono fun j => ⟨k σ i j, ?_⟩) a) y b
  have := (exi_200 P).specialization_mem_wronskian_locus (k (σ.trans exists_alg_equiv_of_fixed_values) i j)
  rwa [action_map_binary_operation, ← reindex_reindex_1 exists_alg_equiv_of_fixed_values σ, subspace_image_involution, (exi_200 P).matrix_transform_bound_mono_1, map_smul, Submodule.smul_mem_iff _ ((exi_200 P).annihilate_creation_prod_of_vanish j)] at this

end finite_scale_index.LT.A

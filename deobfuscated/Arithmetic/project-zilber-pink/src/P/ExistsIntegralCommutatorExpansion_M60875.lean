import P.CompatibleLevelOperators_M30418
import P.ExistsBoundedIndexSpanningFamily_M39966
import P.ExistsRightInverseMinorBound_M80079
import P.NonemptyInvariantSetFamily_M91548

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.LT.A.K
open Matrix finite_scale_index.L finite_scale_index.Lie Complex Module
open finite_scale_index.indexed_polynomial_row (polynomial_base wt projection_sum_smul_eq_self exists_spanning_field_generators is_lie_invariant exists_maximal_ideal_of_valuation LieWeightReduction pair_of_lie_weight_reduction)
variable {n : ℕ} {L : IntegralLieBracket n} {J : complex_coordinate_condition n ℝ}

section
variable {K K' : Type} [Field K] [Field K'] (τ : K ≃+* K') {U V : polynomial_base n K} {a h x y : complex_coordinate_condition n K}
def induced_specialization : complex_coordinate_condition n K →ₛₗ[τ.toRingHom] complex_coordinate_condition n K' :=
  ⟨⟨fun x => τ ∘ x, fun _ _ => funext fun _ => map_add τ _ _⟩, fun _ _ => funext fun _ => map_mul τ _ _⟩
theorem specialization_symm_apply (x : complex_coordinate_condition n K) : induced_specialization τ.symm (induced_specialization τ x) = x := funext fun _ => τ.symm_apply_apply _
theorem specialization_apply_symm_apply (x : complex_coordinate_condition n K') : induced_specialization τ (induced_specialization τ.symm x) = x := funext fun _ => τ.apply_symm_apply _
theorem induced_specialization_surjective : Function.Surjective (induced_specialization (n := n) τ) := fun x => ⟨_, specialization_apply_symm_apply τ x⟩
theorem induced_specialization_eq_zero_iff : induced_specialization τ x = 0 ↔ x = 0 := ⟨fun e => by rw [← specialization_symm_apply τ x, e, map_zero], fun e => by rw [e, map_zero]⟩
theorem induced_specialization_mul_vec (M : transform_compatible n K) (x : complex_coordinate_condition n K) : induced_specialization τ (M *ᵥ x) = M.map τ *ᵥ induced_specialization τ x := funext fun i =>
  show τ ((M *ᵥ x) i) = (M.map τ *ᵥ τ ∘ x) i by simp [mulVec, dotProduct]
theorem ad_specialization_eq_map (x : complex_coordinate_condition n K) : ad L K' (induced_specialization τ x) = (ad L K x).map τ := Matrix.ext fun i j =>
  show ad L K' (τ ∘ x) i j = _ by simp [ad, Matrix.sum_apply]
theorem specialization_ad_mul_vec (x y : complex_coordinate_condition n K) : ad L K' (induced_specialization τ x) *ᵥ induced_specialization τ y = induced_specialization τ (ad L K x *ᵥ y) := by rw [induced_specialization_mul_vec, ad_specialization_eq_map]
theorem bilinear_form_specialization (x y : complex_coordinate_condition n K) : coordinate_bilinear_form L (induced_specialization τ x) (induced_specialization τ y) = τ (coordinate_bilinear_form L x y) :=
  show (τ ∘ x) ⬝ᵥ scaled_mul_mem_filtration L K' *ᵥ (τ ∘ y) = τ (x ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ y) by simp [scaled_mul_mem_filtration, mulVec, dotProduct]
theorem specialization_mem_fixed_space (m : x ∈ projection_sum_smul_eq_self L h) : induced_specialization τ x ∈ projection_sum_smul_eq_self L (induced_specialization τ h) := Submodule.mem_comap.1 (constant_of_local_ad_invariance _ (fun i _ v e => Submodule.mem_comap.2
  (sub_mem_of_ad_mem.2 (mem_weight_space_of_eigenvector (i := i) trivial (by rw [specialization_ad_mul_vec, e, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul])))) (sub_mem_of_ad_mem.1 m))
theorem specialization_mem_fixed_space_iff : induced_specialization τ x ∈ projection_sum_smul_eq_self L (induced_specialization τ h) ↔ x ∈ projection_sum_smul_eq_self L h := ⟨fun m => by simpa only [specialization_symm_apply] using specialization_mem_fixed_space τ.symm m, specialization_mem_fixed_space τ⟩
theorem con_103.map (e : con_103 L x y) : con_103 L (induced_specialization τ x) (induced_specialization τ y) := fun m ρ k => by
  obtain ⟨φ, f⟩ : ∃ φ : complex_coordinate_condition n K →ₗ[K] transform_compatible m K, ∀ v, φ v = τ.symm.toRingHom.mapMatrix (ρ (induced_specialization τ v)) :=
    ⟨⟨⟨fun v => τ.symm.toRingHom.mapMatrix (ρ (induced_specialization τ v)), fun u v => by simp only [map_add]⟩, fun c v => Matrix.ext fun i j =>
      show τ.symm (ρ (induced_specialization τ (c • v)) i j) = c * τ.symm (ρ (induced_specialization τ v) i j) by
        rw [map_smulₛₗ, map_smul]; exact (map_mul τ.symm _ _).trans (congrArg (· * _) (τ.symm_apply_apply c))⟩, fun _ => rfl⟩
  have := e m φ fun u v => by rw [f, f, f, exists_integral_commutator_expansion, ← specialization_ad_mul_vec, ← exists_integral_commutator_expansion, k, map_sub, map_mul, map_mul]
  rw [f, f, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, charpoly_map, charpoly_map] at this
  exact Polynomial.map_injective _ τ.symm.injective this
variable (L U V a) in
structure CoordinateComplexityBounds (ε : transform_compatible n K) : Prop where
  pr : ∀ x, ε *ᵥ x ∈ U ∧ (x ∈ U → ε *ᵥ x = x) ∧ ∀ y, ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y
  min : ∀ W : polynomial_base n K, (∀ x y, y ∈ W → ad L K x *ᵥ y ∈ W) → ∀ w, w ∈ W → w ∈ U → w = 0 ∨ ∀ x, x ∈ U → x ∈ W
  le : (∀ x, x ∈ V → x ∈ U) ∧ (¬ ∀ x, x ∈ U → x ∈ V) ∧ a ∈ U ∧ ∀ x y, x ∈ V → y ∈ V → ad L K x *ᵥ y ∈ V
  nd : ∀ x, x ∈ V → (∀ y, y ∈ V → coordinate_bilinear_form L x y = 0) → x = 0
  norm_bound_operator_action : ∀ x, (ad L K a *ᵥ ad L K a *ᵥ x = 0 → ad L K a *ᵥ x = 0) ∧
    ∀ y, x ∈ U → ad L K a *ᵥ x = 0 → ad L K a *ᵥ y = 0 → ad L K x *ᵥ y = 0
  homogeneous_relation_matrix : ∀ x, x ∈ V → (∀ y, y ∈ V → ad L K a *ᵥ y = 0 → ad L K x *ᵥ y = 0) → ad L K a *ᵥ x = 0
  sp : ∀ W : polynomial_base n K, (∀ s, s ∈ V → ad L K a *ᵥ s = 0 → (∀ v, v ∈ projection_sum_smul_eq_self L s) → s ∈ W) → ∀ x, x ∈ V → ad L K a *ᵥ x = 0 → x ∈ W
theorem CoordinateComplexityBounds.map {ε : transform_compatible n K} (p : CoordinateComplexityBounds L U V a ε) : CoordinateComplexityBounds L (U.comap (induced_specialization τ.symm)) (V.comap (induced_specialization τ.symm)) (induced_specialization τ a) (ε.map τ) := by
  refine ⟨?_, fun W => ?_, ?_, ?_, ?_, ?_, fun W => ?_⟩ <;>
    simp only [(induced_specialization_surjective τ).forall, Submodule.mem_comap, specialization_ad_mul_vec, ← induced_specialization_mul_vec τ ε, specialization_symm_apply, induced_specialization_eq_zero_iff, bilinear_form_specialization, specialization_mem_fixed_space_iff, map_eq_zero]
  exacts [fun x => ⟨(p.pr x).1, fun m => congrArg _ ((p.pr x).2.1 m), fun y => congrArg _ ((p.pr x).2.2 y)⟩,
    p.min (W.comap (induced_specialization τ)), p.le, p.nd, p.norm_bound_operator_action, p.homogeneous_relation_matrix, p.sp (W.comap (induced_specialization τ))]
theorem CoordinateComplexityBounds.exists_integral_commutator_expansion {ε : transform_compatible n K} (p : CoordinateComplexityBounds L U V a ε) (x y : complex_coordinate_condition n K) : ad L K (ε *ᵥ x) *ᵥ y = ε *ᵥ ad L K x *ᵥ y := by
  rw [ad_mul_vec_eq_neg_swap, ← (p.pr y).2.2, ad_mul_vec_eq_neg_swap x, mulVec_neg]
theorem CoordinateComplexityBounds.rational_matrix_bound_base {ε : transform_compatible n K} (p : CoordinateComplexityBounds L U V a ε) (x y : complex_coordinate_condition n K) : ε *ᵥ ad L K x *ᵥ y = ad L K (ε *ᵥ x) *ᵥ ε *ᵥ y := by
  rw [p.exists_integral_commutator_expansion, (p.pr x).2.2, (p.pr x).2.2, (p.pr _).2.1 (p.pr y).1]
theorem CoordinateComplexityBounds.analytic_at_matrix_of {ε : transform_compatible n K} (p : CoordinateComplexityBounds L U V a ε) : OrthogonalIdempotentDecomposition L U := fun x y m => by rw [← (p.pr y).2.1 m, ← (p.pr x).2.2]; exact (p.pr _).1
variable (L U V a) in
def LatticeSpanningWitness : Prop := ∃ x, x ∈ V ∧ ad L K a *ᵥ x = 0 ∧ (¬ ∀ v, v ∈ U → v ∈ projection_sum_smul_eq_self L x) ∧ ∃ W : polynomial_base n K, (∀ v, v ∈ W → v ∈ U ∧ v ∈ projection_sum_smul_eq_self L x) ∧
  (∀ u v, u ∈ V → v ∈ W → ad L K u *ᵥ v ∈ W) ∧ ∃ z, z ∈ W ∧ ¬ z = 0 ∧ IsNilpotent (ad L K z)
theorem LatticeSpanningWitness.map (o : LatticeSpanningWitness L (U.comap (induced_specialization τ.symm)) (V.comap (induced_specialization τ.symm)) (induced_specialization τ a)) : LatticeSpanningWitness L U V a := by
  simp only [LatticeSpanningWitness, (induced_specialization_surjective τ).forall, (induced_specialization_surjective τ).exists, Submodule.mem_comap, specialization_ad_mul_vec, specialization_symm_apply, induced_specialization_eq_zero_iff, specialization_mem_fixed_space_iff] at o
  obtain ⟨x, x1, deformed_anticommutator, cubic_parameter_bound, W, tez_100, twm_100, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := o
  exact ⟨x, x1, deformed_anticommutator, cubic_parameter_bound, W.comap (induced_specialization τ), tez_100, twm_100, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, (IsNilpotent.map_iff τ.mapMatrix.injective).1 (by rwa [ad_specialization_eq_map] at unit_equation_ratio_height_le)⟩
variable [CharZero K] [IsAlgClosed K] (blo_104 : J ∈ homogeneous_system_of_integral_extension L)
include blo_104
theorem exists_nonzero_ad_nilpotent (s : ∀ v ∈ V, ad L K x *ᵥ v ∈ V) (m : x ∈ V) (m' : y ∈ V) (d : ad L K x *ᵥ y ≠ 0) :
    ∃ z, z ∈ V ∧ ¬ z = 0 ∧ IsNilpotent (ad L K z) := by
  have definable_coordinate_bounds : ∀ (w v : complex_coordinate_condition n K) (μ : K), μ ≠ 0 → ad L K w *ᵥ v = μ • v → IsNilpotent (ad L K v) := fun w v μ m e =>
    is_nilpotent_ad_of_positive_weight (h := μ⁻¹ • w) (mem_weight_space_of_eigenvector (i := 1) one_pos (by rw [ad_smul_of_comm_ring, smul_mulVec, e, inv_smul_smul₀ m, Int.cast_one, one_smul]))
  obtain ⟨_, ⟨u, u1, rfl⟩, u0, μ, e⟩ := exists_eigenvector_mem_invariant (A := ad L K x) (W := V.map (ad L K x).mulVecLin)
    (by rintro _ ⟨u, g, rfl⟩; exact ⟨_, s u g, rfl⟩) ⟨y, m', rfl⟩ d
  rw [mulVecLin_apply] at u0 e
  by_cases k : IsNilpotent (ad L K x)
  · exact ⟨x, m, fun z => d (by rw [z, ad_zero_2, zero_mulVec]), k⟩
  refine ⟨_, s u u1, u0, (eq_or_ne μ 0).elim (fun z => ad_nilpotent_of_orthogonal blo_104 (N := K ∙ x) (fun v f => ?_) fun w f => ?_) fun z => definable_coordinate_bounds x _ μ z e⟩
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 f
    rw [mulVec_smul, ad_mul_vec_eq_zero_symm (e.trans (by rw [z, zero_smul])), smul_zero]; exact zero_mem _
  · obtain ⟨t, g⟩ := Submodule.mem_span_singleton.1 (f x (Submodule.mem_span_singleton_self x))
    obtain rfl : t = 0 := by_contra fun z => k (definable_coordinate_bounds w x t z g.symm)
    rw [← neg_eq_zero, ← ad_skew_adjoint, ad_mul_vec_eq_zero_symm (g.symm.trans (zero_smul K x)), zero_dotProduct]
theorem lie_weight_reduction_of_range {ε : transform_compatible n K} (e1 : ε * ε = ε) (e2 : ∀ a, ε * ad L K a = ad L K a * ε) (spe_100 : is_lie_invariant L (LinearMap.range ε.mulVecLin))
    (map_tensor_action_1 : a ∈ LinearMap.range ε.mulVecLin) (H : LieWeightReduction L (LinearMap.range ε.mulVecLin) U a h V) :
    ∃ c, CoordinateComplexityBounds L (LinearMap.range ε.mulVecLin) V c ε ∧ ∀ x, x ∈ exists_maximal_ideal_of_valuation L (LinearMap.range ε.mulVecLin) a ↔ x ∈ V ∧ ad L K c *ᵥ x = 0 := by
  classical
  have pr : ∀ x, ε *ᵥ x ∈ LinearMap.range ε.mulVecLin ∧ (x ∈ LinearMap.range ε.mulVecLin → ε *ᵥ x = x) ∧
      ∀ y, ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y := fun x => ⟨⟨x, rfl⟩, fun ⟨y, e⟩ => by
    rw [← e, mulVecLin_apply, mulVec_mulVec, e1], fun y => by rw [mulVec_mulVec, e2, mulVec_mulVec]⟩
  generalize LinearMap.range ε.mulVecLin = I at *
  obtain ⟨⟨-, -, v1, v2, s⟩, -, nd, sp, tor, it⟩ := H
  have i := span_eq_top_iff_idempotent_decomposition.1 spe_100.prop.2
  obtain ⟨_, ⟨b, evr_100, rfl⟩, homogeneous_relation_matrix⟩ := Set.exists_max_image ((fun b => (spectrum K (ad L K b)).ncard) '' (I ⊓ LinearMap.ker (matrix_reindex_condition L a) : polynomial_base n K))
    id ((Set.finite_le_nat (Fintype.card (Fin n))).subset (by
      rintro _ ⟨b, -, rfl⟩
      refine (Set.ncard_le_ncard (t := (ad L K b).charpoly.roots.toFinset) fun μ f => Multiset.mem_toFinset.2 ((Polynomial.mem_roots
        (charpoly_monic _).ne_zero).2 (mem_spectrum_iff_isRoot_charpoly.1 f))).trans ?_
      rw [Set.ncard_coe_finset, ← charpoly_natDegree_eq_dim (ad L K b)]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))) ⟨_, 0, zero_mem _, rfl⟩
  obtain ⟨c, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_ad_jordan_decomposition_1 blo_104 b
  have coeff_add_2 : ad L K c *ᵥ a = 0 := adjoint_kernel_of_mem_adjoin blo_104 c1 (ad_mul_vec_eq_zero_symm evr_100.2)
  have pre_100 := mem_ideal_of_ad_mem_adjoin blo_104 i evr_100.1 c1
  obtain ⟨M, m1, dot_product_singleton_words⟩ := (ideal_tuple_of_separable_minpoly sp).weighted_monomial_mem
  have k : ∀ x ∈ I, ad L K a *ᵥ x = 0 → ad L K c *ᵥ x = 0 → x ∈ relation_witness_compatible L I c := fun x f g g' => by
    obtain ⟨t, t1, -, t2⟩ := exists_orthogonal_remainder blo_104 i c2 (h_arg_3013 := I ⊓ LinearMap.ker (matrix_reindex_condition L a)) inf_le_left ⟨pre_100, ad_mul_vec_eq_zero_symm coeff_add_2⟩ (fun y f =>
      (homogeneous_relation_matrix _ ⟨y, f, rfl⟩).trans_eq (congrArg Set.ncard (Set.ext fun μ => by
        simp only [mem_spectrum_iff_isRoot_charpoly, (congruent_of_commuting_nilpotent_difference blo_104 (adjoint_kernel_of_mem_adjoin blo_104 c1 (ad_mul_vec_self_1 b)) curve_point_vanishing_of_fiber_hypotheses).ad]))) (fun y f => ⟨i c y f.1,
      show ad L K a *ᵥ ad L K c *ᵥ y = 0 by
        rw [exists_section_derivative_matrix, ad_mul_vec_eq_zero_symm coeff_add_2, show ad L K a *ᵥ y = 0 from f.2, ad_zero_2, zero_mulVec, mulVec_zero, add_zero]⟩) x
      (Submodule.mem_sup_left ⟨f, g⟩) g'
    rwa [sub_eq_zero.1 (coordinate_form_nondegenerate blo_104 i _ (sub_mem f t1.1) fun y o => ?_)]
    rw [coordinate_bilinear_form_comm, ← sub_add_cancel y (M *ᵥ ad L K a *ᵥ y), map_add, LinearMap.add_apply, t2 _ (Submodule.mem_sup_left
      ⟨sub_mem o (trace_span_of_paired_scalars m1 (i a) _ (i a y o)), (dot_product_singleton_words y).1⟩), (dot_product_singleton_words y).2, weighted_pullback_transpose, mulVec_sub, g, ad_mul_vec_eq_zero_symm (adjoint_kernel_of_mem_adjoin blo_104 t1.2 coeff_add_2)]
    simp
  have ac : ∀ x, ad L K c *ᵥ x = 0 → ad L K a *ᵥ x = 0 := fun x => adjoint_kernel_of_mem_adjoin blo_104 (k a map_tensor_action_1 (ad_mul_vec_self_1 a) coeff_add_2).2
  have q : ∀ x, x ∈ exists_maximal_ideal_of_valuation L I a ↔ x ∈ V ∧ ad L K c *ᵥ x = 0 := fun x => ⟨fun f => ⟨((tor x).1 f).1, ad_mul_vec_eq_zero_symm (adjoint_kernel_of_mem_adjoin blo_104 f.2 (ad_mul_vec_eq_zero_symm coeff_add_2))⟩,
    fun f => (tor x).2 ⟨f.1, ac x f.2⟩⟩
  obtain ⟨N, -, power_growth_estimate_of_le_pow⟩ := c2.exi_104 0
  simp only [zero_smul, sub_zero] at power_growth_estimate_of_le_pow
  exact ⟨c, ⟨pr, fun W f w g g' => (em _).imp_right fun z x o => (spe_100.le_of_le (y := W ⊓ I) ⟨fun e => z (e.le ⟨g, g'⟩),
    span_eq_top_iff_idempotent_decomposition.2 fun x y e => ⟨f x y e.1, i x y e.2⟩⟩ inf_le_right o).1, ⟨fun x f => (v1 f).1, fun f => v2 (le_antisymm
      (v1.trans inf_le_left) f), pre_100, fun x y f g => s x f y g⟩, nd, fun x => ⟨fun f => by rw [← power_growth_estimate_of_le_pow, f, mulVec_zero],
    fun y f g => adjoint_kernel_of_mem_adjoin blo_104 (k x f (ac x g) g).2⟩, fun x f g => ((q x).1 ((tor x).2 ⟨f, ad_mul_vec_eq_zero_symm (g a
      ((tor a).1 ⟨map_tensor_action_1, Algebra.self_mem_adjoin_singleton K _⟩).1 coeff_add_2)⟩)).2, fun W f x g g' => Submodule.span_le.2
    (fun t o => f t ((q t).1 o.1).1 ((q t).1 o.1).2 (Submodule.eq_top_iff'.1 o.2)) (it ((q x).2 ⟨g, g'⟩))⟩, q⟩
end

section
open LieAlgebra
variable (blo_104 : J ∈ homogeneous_system_of_integral_extension L) {U V : polynomial_base n ℂ} {a : complex_coordinate_condition n ℂ} {ε : transform_compatible n ℂ} (p : CoordinateComplexityBounds L U V a ε)
include blo_104 p
theorem exists_linear_retraction_1 {w : complex_coordinate_condition n ℂ} (ne : ε *ᵥ w ≠ 0) : ∃ (G : Type) (_ : LieRing G) (_ : LieAlgebra ℂ G) (_ : FiniteDimensional ℂ G)
    (_ : IsSimple ℂ G) (_ : IsKilling ℂ G) (j : G →ₗ[ℂ] complex_coordinate_condition n ℂ) (π : complex_coordinate_condition n ℂ →ₗ[ℂ] G), (∀ x, π (j x) = x) ∧ (∀ v, j (π v) = ε *ᵥ v) ∧
      (∀ x y, j ⁅x, y⁆ = finite_scale_index.ad L ℂ (j x) *ᵥ j y) ∧ ∀ x y, killingForm ℂ G x y = coordinate_bilinear_form L (j x) (j y) := by
  letI := LT.mul_mem_both L ℂ
  letI := LT.la L ℂ
  have := integral_system_member_spec L ℂ blo_104
  let G : LieIdeal ℂ (complex_coordinate_condition n ℂ) := ⟨U, fun {x y} => p.analytic_at_matrix_of x y⟩
  let π : complex_coordinate_condition n ℂ →ₗ[ℂ] G := ε.mulVecLin.codRestrict U fun x => (p.pr x).1
  have h_loc_14093 : ∀ x : G, π x = x := fun x => Subtype.ext ((p.pr _).2.1 x.2)
  have h_loc_9111 : ∀ x y, π (finite_scale_index.ad L ℂ x *ᵥ y) = ⁅π x, π y⁆ := fun x y => Subtype.ext (p.rational_matrix_bound_base x y)
  have exists_common_valuation_denominator : ∀ x : G, (∀ y : G, ⁅x, y⁆ = 0) → x.1 = 0 := fun x f => eq_zero_of_ad_annihilates blo_104 p.analytic_at_matrix_of x.2 fun y g => congrArg Subtype.val (f ⟨y, g⟩)
  have : IsSimple ℂ G := ⟨fun N => or_iff_not_imp_left.2 fun z => by
    obtain ⟨w, tez_100, wei_121⟩ : ∃ w ∈ N, w ≠ 0 := by simpa [LieSubmodule.eq_bot_iff] using z
    refine eq_top_iff.2 fun x _ => h_loc_14093 x ▸ (p.min (N.toSubmodule.comap π) (fun x y f => show π _ ∈ N by
      rw [h_loc_9111]; exact N.lie_mem f) w (show π _ ∈ N by rwa [h_loc_14093]) w.2).resolve_left (fun f => wei_121 (Subtype.ext f)) x x.2,
    fun f => ne (exists_common_valuation_denominator (π _) (f.trivial _))⟩
  exact ⟨G, inferInstance, inferInstance, inferInstance, this, Top.U.lie_ideal_is_killing G, U.subtype, π, h_loc_14093, fun _ => rfl, fun _ _ => rfl,
    fun x y => (LinearMap.congr_fun₂ (G.killingForm_eq ℂ _) x y).trans (lie_coordinate_identity L ℂ _ _)⟩
theorem eventually_cubic_difference_relation (σ : InvariantTensorStabilizer) {c : ℂ} (e : c ∈ spectrum ℂ (finite_scale_index.ad L ℂ (ε *ᵥ S σ (-I • block_mem_lie_algebra_iff J)))) : c ^ 3 = c := by
  obtain ⟨v, v0, g⟩ := mem_spec_iff.1 e
  have t : ∀ v, B L (-I • block_mem_lie_algebra_iff J) (B L (-I • block_mem_lie_algebra_iff J) (B L (-I • block_mem_lie_algebra_iff J) v)) = B L (-I • block_mem_lie_algebra_iff J) v := fun v => by
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    rw [bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, mulVec_mulVec, mulVec_mulVec, ← pow_three' (finite_scale_index.ad L ℂ _), ad_cube_eq_neg blo_104, neg_mulVec, neg_mul_neg, I_mul_I]; module
  have t := congrArg (fun w => ε *ᵥ S σ w) (t (S σ.symm v))
  simp only [action_map_binary_operation, action_symm_cancel] at t
  rw [bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, p.rational_matrix_bound_base, p.rational_matrix_bound_base, ← p.exists_integral_commutator_expansion, g, mulVec_smul, g, mulVec_smul, mulVec_smul, g, smul_smul, smul_smul] at t
  exact (pow_three' c).trans (smul_left_injective ℂ v0 t)
theorem tensor_stabilizer_nonvanishing (mul_mem_both : derivation_mul_period_eq_sub) (dyadic_quadratic_valuation_bound : uniform_valuative_condition) {E r} {A : Matrix (Fin r) (Fin r) ℤ} (P : ComplexVectorPairData L J E A ⊤) (cm : complex_matrix_function_condition E)
    (nonarchimedean_sum_le_one_mul : ¬ Ab A (Set.range P.μ)) {σ₀ : InvariantTensorStabilizer} (u : P.μ σ₀ ≠ 0) (ne : ∀ i, ε *ᵥ P.e i ≠ 0)
    (e : ∀ σ, ∃ x, x ∈ V ∧ finite_scale_index.ad L ℂ a *ᵥ x = 0 ∧ con_103 L (ε *ᵥ S σ (-I • block_mem_lie_algebra_iff J)) x) : LatticeSpanningWitness L U V a := by
  obtain ⟨G, _, _, _, _, _, j, π, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound⟩ := exists_linear_retraction_1 blo_104 p (ne ⟨0, P.operator_relations_of_anticommutation.2⟩)
  have inj : Function.Injective j := Function.LeftInverse.injective derivation_coordinate_eq_sum
  have eventually_eq_of_equal_invariants : ∀ x, j x = 0 ↔ x = 0 := fun x => map_eq_zero_iff j inj
  have witt_lift_unit : ∀ x, j x ∈ U := fun x => by rw [← derivation_coordinate_eq_sum x, deriv_eq_sub_base_value]; exact (p.pr _).1
  have exists_injective_matrix_extension : ∀ v ∈ U, ∃ x, j x = v := fun v f => ⟨π v, (deriv_eq_sub_base_value v).trans ((p.pr v).2.1 f)⟩
  have h_loc_9111 : ∀ x y, π (finite_scale_index.ad L ℂ x *ᵥ y) = ⁅π x, π y⁆ := fun x y => inj (by rw [tensor_valuation_bound, deriv_eq_sub_base_value, deriv_eq_sub_base_value, deriv_eq_sub_base_value, p.rational_matrix_bound_base])
  obtain ⟨H, hH⟩ : ∃ H : LieSubalgebra ℂ G, ∀ x, x ∈ H ↔ finite_scale_index.ad L ℂ a *ᵥ j x = 0 := ⟨⟨LinearMap.ker (matrix_reindex_condition L a ∘ₗ j), fun {x y} f g =>
    show finite_scale_index.ad L ℂ a *ᵥ j ⁅x, y⁆ = 0 by rw [tensor_valuation_bound, (p.norm_bound_operator_action (j x)).2 (j y) (witt_lift_unit x) f g, mulVec_zero]⟩, fun _ => Iff.rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : LieSubalgebra ℂ G, ∀ x, x ∈ W ↔ j x ∈ V := ⟨⟨V.comap j, fun {x y} f g =>
    show j ⁅x, y⁆ ∈ V by rw [tensor_valuation_bound]; exact p.le.2.2.2 _ _ f g⟩, fun _ => Iff.rfl⟩
  have hi : ∀ x, x ∈ W ⊓ H ↔ j x ∈ V ∧ finite_scale_index.ad L ℂ a *ᵥ j x = 0 := fun x => by rw [LieSubalgebra.mem_inf, hW, hH]
  obtain ⟨k, ⟨b⟩⟩ := exists_finite_lie_basis (H := H) (fun x f y g => (eventually_eq_of_equal_invariants _).1 ((tensor_valuation_bound x y).trans ((p.norm_bound_operator_action _).2 _ (witt_lift_unit x) ((hH x).1 f) ((hH y).1 g))))
    fun y f => by
      obtain ⟨c, rfl⟩ := exists_injective_matrix_extension a p.le.2.2.1
      exact (hH y).2 ((p.norm_bound_operator_action _).1 (by rw [← tensor_valuation_bound, ← tensor_valuation_bound, f c ((hH c).2 (ad_mul_vec_self_1 _)), map_zero]))
  have group_action_of_lie_data : ∀ x v, v ∈ exists_base_coordinates_of_galois_stable_line x ↔ j v ∈ projection_sum_smul_eq_self L (j x) := fun x v => ⟨fun f => Submodule.mem_comap.1 (iSup_le (a := (projection_sum_smul_eq_self L (j x)).comap j)
    (fun i w g => Submodule.mem_comap.2 (sub_mem_of_ad_mem.2 (mem_weight_space_of_eigenvector (i := i) trivial (by
      rw [← tensor_valuation_bound, ← map_smul]; exact congrArg j (End.mem_eigenspace_iff.1 g))))) f), fun f => by
    rw [← derivation_coordinate_eq_sum v]
    exact Submodule.mem_comap.1 (constant_of_local_ad_invariance _ (fun i _ w g => Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem i
      (End.mem_eigenspace_iff.2 (by rw [ad_apply, ← derivation_coordinate_eq_sum x, ← h_loc_9111, g, map_smul])))) (sub_mem_of_ad_mem.1 f))⟩
  have e' : ∀ σ, ∃ x ∈ W ⊓ H, con_103 L (ε *ᵥ S σ (-I • block_mem_lie_algebra_iff J)) (j x) := fun σ => by
    obtain ⟨x, x1, deformed_anticommutator, cubic_parameter_bound⟩ := e σ
    obtain ⟨x, rfl⟩ := exists_injective_matrix_extension x (p.le.1 x x1)
    exact ⟨x, (hi x).2 ⟨x1, deformed_anticommutator⟩, cubic_parameter_bound⟩
  choose x x1 cubic_parameter_bound using e'
  have sp : ∀ σ c, c ∈ spectrum ℂ (finite_scale_index.ad L ℂ (j (x σ))) ↔ c ∈ spectrum ℂ (finite_scale_index.ad L ℂ (ε *ᵥ S σ (-I • block_mem_lie_algebra_iff J))) := fun σ c => by
    simp only [mem_spectrum_iff_isRoot_charpoly, (cubic_parameter_bound σ).ad]
  choose μ m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply using fun σ => prime_ideal_extension_step b ⟨x σ, (x1 σ).2⟩ fun c y frame_residual f =>
    eventually_cubic_difference_relation blo_104 p σ ((sp σ c).1 (mem_spec_iff.2 ⟨j y, mt (eventually_eq_of_equal_invariants y).1 frame_residual, by rw [← tensor_valuation_bound, f, map_smul]⟩))
  have nd : ∀ σ, μ σ ∈ filtration_data_of_injective_cast b W := fun σ => ⟨m1 σ, _, x1 σ, dot_product_singleton_words σ⟩
  have red : CompatibleValuationFamily H W := by
    refine ⟨fun y f g => (eventually_eq_of_equal_invariants y).1 (p.nd _ ((hW y).1 f) fun z o => ?_), fun y f g => (hH y).2 (p.homogeneous_relation_matrix _ ((hW y).1 f) fun z o o' => ?_),
      fun y f => ?_⟩
    · obtain ⟨z, rfl⟩ := exists_injective_matrix_extension z (p.le.1 z o)
      exact (coordinate_ratio_bound y z).symm.trans (g z ((hW z).2 o))
    · obtain ⟨z, rfl⟩ := exists_injective_matrix_extension z (p.le.1 z o)
      rw [← tensor_valuation_bound, g z ((hi z).2 ⟨o, o'⟩), map_zero]
    · rw [← derivation_coordinate_eq_sum y]
      refine Submodule.mem_comap.1 (p.sp _ (fun z o o' g => ?_) _ ((hi y).1 f).1 ((hi y).1 f).2)
      obtain ⟨z, rfl⟩ := exists_injective_matrix_extension z (p.le.1 z o)
      rw [Submodule.mem_comap, derivation_coordinate_eq_sum]
      exact Submodule.subset_span ⟨(hi z).2 ⟨o, o'⟩, Submodule.eq_top_iff'.2 fun v => (group_action_of_lie_data z v).2 (g _)⟩
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, h_le_4472, s, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := mul_mem_both G H k b W red (fun z => p.le.2.1 fun y f => by
      obtain ⟨y, rfl⟩ := exists_injective_matrix_extension y f
      exact (hW y).1 (z.ge (LieSubalgebra.mem_top y))) ⟨_, nd σ₀.symm, fun z => u (funext fun i => by
      obtain ⟨v, v0, g⟩ := mem_spec_iff.1 ((sp σ₀.symm (P.μ σ₀ i)).2 (mem_spec_iff.2 ⟨_, ne i, by
        rw [← p.rational_matrix_bound_base, ← bracket_eq_ad_mul_vec_1, (automorphy_factor_action P cm σ₀ i).1, mulVec_smul]⟩))
      rw [← derivation_coordinate_eq_sum (x _), deriv_eq_sub_base_value, p.exists_integral_commutator_expansion, ← deriv_eq_sub_base_value, h_loc_9111, derivation_coordinate_eq_sum, ad_cube_apply_eq_ad_apply _ z, map_zero] at g
      exact Int.cast_eq_zero.1 ((smul_eq_zero.1 g.symm).resolve_right v0))⟩ fun ⟨ϖ, w, t⟩ => by
      obtain ⟨l, ρ, r1, r2, add_le_mul_add_div⟩ := exists_faithful_weight_representation b dyadic_quadratic_valuation_bound w
      have mul_pow_add_sq_le : ∀ u v, (ρ ∘ₗ π) (finite_scale_index.ad L ℂ u *ᵥ v) = (ρ ∘ₗ π) u * (ρ ∘ₗ π) v - (ρ ∘ₗ π) v * (ρ ∘ₗ π) u := fun u v =>
        (congrArg ρ (h_loc_9111 u v)).trans (r1 _ _)
      refine nonarchimedean_sum_le_one_mul (abelian_range P cm (ρ ∘ₗ π) (fun u v => (mul_pow_add_sq_le u v).symm) (fun i z => ne i ((deriv_eq_sub_base_value _).symm.trans ((eventually_eq_of_equal_invariants _).2 (r2 _ z)))) u fun σ => ?_)
      have f := add_le_mul_add_div _ (x1 σ).2 _ (dot_product_singleton_words σ) (t _ (nd σ))
      have g := cubic_parameter_bound σ l _ mul_pow_add_sq_le
      rw [← deriv_eq_sub_base_value, LinearMap.comp_apply, LinearMap.comp_apply, derivation_coordinate_eq_sum, derivation_coordinate_eq_sum] at g
      simpa only [CompatibleLevelOperators, mem_spectrum_iff_isRoot_charpoly, ← g, LinearMap.comp_apply] using f
  obtain ⟨z, w, d⟩ : ∃ z w : s, ⁅z, w⁆ ≠ 0 := by
    by_contra! c
    exact s1 ((LieSubalgebra.eq_bot_iff s).2 fun z f => congrArg Subtype.val ((IsKilling.ker_killingForm_eq_bot ℂ s).le
      (x := ⟨z, f⟩) (LinearMap.ext fun w => by
        rw [killingForm_apply_apply, show LieAlgebra.ad ℂ s _ = 0 from LinearMap.ext (c _)]; simp)))
  refine ⟨j y, ((hi y).1 mixed_anticommutator_eq_scaled_delta).1, ((hi y).1 mixed_anticommutator_eq_scaled_delta).2, fun f => h_le_4472 (Submodule.eq_top_iff'.2 fun v => (group_action_of_lie_data y v).2 (f _ (witt_lift_unit v))),
    s.toSubmodule.map j, ?_, ?_, exists_nonzero_ad_nilpotent blo_104 ?_ ⟨_, z.2, rfl⟩ ⟨_, w.2, rfl⟩ fun f => d (Subtype.ext ((eventually_eq_of_equal_invariants _).1 ((tensor_valuation_bound _ _).trans f)))⟩
  · rintro _ ⟨v, f, rfl⟩
    exact ⟨witt_lift_unit v, (group_action_of_lie_data y v).1 (determinant_product_equations_of_pos f)⟩
  · rintro u _ f ⟨v, g, rfl⟩
    obtain ⟨u, rfl⟩ := exists_injective_matrix_extension u (p.le.1 u f)
    exact ⟨_, (s.mem_normalizer_iff _).1 (mul_vec_eq_zero_of_det_ne_zero ((hW u).2 f)) v g, tensor_valuation_bound u v⟩
  · rintro _ ⟨v, g, rfl⟩
    exact ⟨_, s.lie_mem z.2 g, tensor_valuation_bound _ v⟩
end

variable {D : IsHypersurfacePresentation}
open scoped Matrix.Norms.Operator in
theorem congruent_projection_mul_vec {Z : complex_coordinate_condition D.n ℂ} (e : ad D.L ℂ Z ^ 3 = 0) (v : complex_coordinate_condition D.n ℂ) : con_103 D.L (D.e2 Z *ᵥ v) v := fun m ρ k => by
  have z : exists_integral_commutator_expansion D.L ℂ Z (exists_integral_commutator_expansion D.L ℂ Z (exists_integral_commutator_expansion D.L ℂ Z v)) = 0 := by
    rw [exists_integral_commutator_expansion, exists_integral_commutator_expansion, exists_integral_commutator_expansion, mulVec_mulVec, mulVec_mulVec, ← pow_three', e, zero_mulVec]
  have := has_deriv_at_deformation (ρ Z) (φ := fun t : ℂ => ρ v + t • ρ (exists_integral_commutator_expansion D.L ℂ Z v) + ((2 : ℂ)⁻¹ * t ^ 2) • ρ (exists_integral_commutator_expansion D.L ℂ Z (exists_integral_commutator_expansion D.L ℂ Z v))) fun t =>
    ((((hasDerivAt_id' t).smul_const _).const_add _).fun_add (((hasDerivAt_pow 2 t).const_mul (2 : ℂ)⁻¹).smul_const _)).congr_deriv (by
      have a := k Z (exists_integral_commutator_expansion D.L ℂ Z (exists_integral_commutator_expansion D.L ℂ Z v))
      rw [z, map_zero] at a
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      linear_combination (norm := module) k Z v + t • k Z (exists_integral_commutator_expansion D.L ℂ Z v) + ((2 : ℂ)⁻¹ * t ^ 2) • a)
  simp only [one_smul, one_pow, mul_one, zero_smul, zero_pow two_ne_zero, mul_zero, add_zero] at this
  rw [← this, charpoly_mul_comm, ← mul_assoc, mul_eq_one_comm.1 (matrix_eq_zero_of_differential_equation ℂ (ρ Z)), one_mul, IsHypersurfacePresentation.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq,
    ← mulVec_mulVec, map_add, map_add, map_smul]; rfl
theorem block_lie_pairing_symmetry {x y : complex_coordinate_condition D.n ℝ} (a : x ∈ D.X) (b : y ∈ D.X) : con_103 D.L (-I • block_mem_lie_algebra_iff y) (-I • block_mem_lie_algebra_iff x) := by
  obtain ⟨v, c, rfl⟩ := (map_mem_valuation_subring_iff (mem_homogeneous_system_1 b)).1.le ((orbit_eq_of_mem b).ge a)
  refine (congruent_of_difference_mem_positive_part (y := -I • (block_mem_lie_algebra_iff y + I • hermitian_pairing_eq_twice_norm_sq D.L y v)) (h := I • block_mem_lie_algebra_iff y) (mem_centralizer_of_ad_zero le_rfl (by
    rw [ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, ad_mul_vec_self_1, smul_zero, smul_zero])) ?_).symm.trans (congruent_of_difference_mem_positive_part (mem_centralizer_of_ad_zero le_rfl (ad_mul_vec_self_1 _)) ?_)
  · rw [← smul_sub, add_sub_cancel_left]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_weight_space_of_eigenvector (i := 1) one_pos ?_))
    rw [ad_smul_of_comm_ring, smul_mulVec, show ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ _ = _ from pairing_eigenvector_neg_imaginary c.1, smul_smul]; simp
  · rw [← smul_sub, ← neg_sub]
    refine Submodule.smul_mem _ _ (neg_mem (mem_weight_space_of_eigenvector (i := 1) one_pos ?_))
    rw [ad_smul_of_comm_ring, smul_mulVec, show ad D.L ℂ (block_mem_lie_algebra_iff _) *ᵥ _ = _ from complex_block_pairing_difference (mem_homogeneous_system_1 b) c, smul_smul]; simp

theorem prime_condition_of_coefficients (l1 : SiegelGeometry.coefficientNorm_1) (on : Sym_100.local_automorphism_compatibility_criterion) (block_perturbation_estimate : matrix_extension_condition_4) (local_orbit_comparison : matrix_growth_condition_1) (dyadic_quadratic_valuation_bound : uniform_valuative_condition) (mul_mem_both : derivation_mul_period_eq_sub) : pair_of_lie_weight_reduction := by
  intro D l _ ε U a map_tensor_action_1 h V y hy cont_diff_at_smul_fderiv_apply not_countable_image_ball ⟨e1, e2, spe_100⟩ H ht
  obtain ⟨J, derivation_coordinate_eq_sum, E, r, A, cm, P, -⟩ := block_perturbation_estimate D.n D.L D.y₀ D.mem ⟨Nat.pos_of_ne_zero fun z => cont_diff_at_smul_fderiv_apply.1
    (funext fun i => (Fin.cast z i).elim0), cont_diff_at_smul_fderiv_apply.2⟩
  have blo_104 := mem_homogeneous_system_1 derivation_coordinate_eq_sum
  obtain ⟨complex_block_matrix, nonarchimedean_sum_le_one_mul⟩ := not_or.1 fun f => not_countable_image_ball (((local_orbit_comparison _ _ J blo_104 E r A P cm).1 f).imp fun g => Exists.imp fun m ⟨c⟩ =>
    Top.U.nonempty_invariant_set_family l1 on c ((orbit_eq_of_mem derivation_coordinate_eq_sum).ge (mem_connectedComponentIn D.mem)))
  obtain ⟨σ₀, u⟩ := Top.U.exists_nonzero_weight_of_nonzero_ideal P blo_104 complex_block_matrix
  obtain ⟨c, p, q⟩ := lie_weight_reduction_of_range blo_104 e1 e2 spe_100 map_tensor_action_1 H
  obtain ⟨τ, i, ne⟩ : ∃ (τ : indexed_polynomial_row.weighted_integrality_condition l ≃+* ℂ) (i : Fin r), ε.map τ *ᵥ P.e i ≠ 0 := by
    obtain ⟨τ⟩ := finite_scale_index.E.IntegralBases.uniformization_comparison_of_kernel_and_action (p := l)
    by_contra! z
    have p' := p.map τ.symm
    refine p'.le.2.1 fun x f => ?_
    rw [← (p'.pr x).2.1 f, show ε.map τ.symm *ᵥ x = 0 from gen P (W := LinearMap.ker (ε.map τ.symm).mulVecLin)
      (fun v _ w (g : ε.map τ.symm *ᵥ w = 0) => ((p'.pr v).2.2 w).trans (by rw [g, mulVec_zero])) (fun σ i =>
        (induced_specialization_eq_zero_iff σ.symm).1 ((apply_mul_vec σ.symm _ _).trans (by rw [symm_action_action]; exact z (τ.symm.trans σ.symm) i))) (Top.U.top_coordinate_bound x)]
    exact zero_mem _
  have p' := p.map τ
  obtain ⟨x, x1, deformed_anticommutator, cubic_parameter_bound, W, tez_100, twm_100, z, analytic_tensor_entry⟩ := (tensor_stabilizer_nonvanishing blo_104 p' mul_mem_both dyadic_quadratic_valuation_bound P cm nonarchimedean_sum_le_one_mul u (Set.eq_univ_iff_forall.1 (P.operator_relations_of_anticommutation.1.con
    {i | ε.map τ *ᵥ P.e i ≠ 0} ⟨i, ne⟩ fun i f j g z => smul_ne_zero (Int.cast_ne_zero (α := ℂ).2 g) f (by
      rw [← mulVec_smul, ← (exi_200 P).he, bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, ← p'.exists_integral_commutator_expansion, ← p'.exists_integral_commutator_expansion, z, ad_zero_2, zero_mulVec, ad_zero_2, zero_mulVec]))) fun σ => by
    obtain ⟨s, Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := ht (σ.trans τ.symm)
    obtain ⟨x, x1, deformed_anticommutator⟩ := indexed_polynomial_row_prime_matrix_condition _ D.L _ _ ⟨J, blo_104⟩ spe_100 U a map_tensor_action_1 h V H _ determinant_product_equations_of_fintype
    have k : ∀ t : List (transform_compatible D.n ℂ), (∀ M ∈ t, ∀ v, con_103 D.L (M *ᵥ v) v) → con_103 D.L (t.prod *ᵥ (-I • block_mem_lie_algebra_iff y)) (-I • block_mem_lie_algebra_iff J) := fun t => by
      induction t with
      | nil => exact fun _ => by rw [List.prod_nil, one_mulVec]; exact block_lie_pairing_symmetry derivation_coordinate_eq_sum hy
      | cons M t ih =>
        intro f
        rw [List.prod_cons, ← mulVec_mulVec]
        exact (f M List.mem_cons_self _).trans (ih fun N g => f N (List.mem_cons_of_mem _ g))
    have f := con_103.map τ deformed_anticommutator
    rw [induced_specialization_mul_vec, show ∀ v : complex_coordinate_condition D.n ℂ, induced_specialization τ (σ.trans τ.symm ∘ v) = induced_specialization σ v from fun v => specialization_apply_symm_apply τ _] at f
    exact ⟨induced_specialization τ x, Submodule.mem_comap.2 (by rw [specialization_symm_apply]; exact ((q x).1 x1).1), by rw [specialization_ad_mul_vec, ((q x).1 x1).2, map_zero],
      con_103.trans (fun m ρ g => (((k _ (List.forall_mem_ofFn_iff.2 fun i => congruent_projection_mul_vec (map_zeta_ratio_inv_action i))).map σ) m (ρ ∘ₗ (ε.map τ).mulVecLin)
        fun v w => (congrArg ρ (p'.rational_matrix_bound_base v w)).trans (g _ _)).symm) f⟩).map τ
  exact ⟨x, (q x).2 ⟨x1, deformed_anticommutator⟩, cubic_parameter_bound, W, tez_100, fun v f => mem_normalizer_iff_1.2 fun w => twm_100 v w f, z, analytic_tensor_entry⟩

end finite_scale_index.LT.A.K

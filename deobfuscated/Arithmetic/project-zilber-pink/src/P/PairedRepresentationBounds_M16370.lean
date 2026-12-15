import P.AlgebraicIndependentOfAdjoinEqTop_M20937
import P.SumPullbackEqOfBilinearFormEq_M47845
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.N.ContinuousMatrices
open Matrix Complex Filter Topology finite_scale_index.IsHypersurfacePresentation finite_scale_index.L
open finite_scale_index.N.AnalyticContinuity_13 (graph_coordinates graph_coordinates_eq_sum linear_combination_smul G residue_sum_zero_index analytic_at_parametric_map tendsto_g_zero_one product_automorphism_of_fixed_vectors fderiv_product_chart automorphism_of_linear_combination projection_fixes_linear_combination)
variable {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {x₀ x y : complex_coordinate_condition D.n ℝ} {Q : transform_compatible D.n ℝ}

theorem smooth_coefficient_estimate (h : D.lie_subspace_compatible U x₀) : ∀ z ∈ derivation_residue_set U, ad D.L ℝ x₀ *ᵥ z ∈ derivation_residue_set U := fun _ hz =>
  (mul_vec_mem_of_generators (W := (derivation_residue_set U).comap (ad D.L ℝ x₀).mulVecLin)).2 h.2.2 hz
theorem scalar_tower_submodule_bound (h : D.lie_subspace_compatible U x₀) {s : complex_coordinate_condition D.n ℝ} (hs : s ∈ derivation_residue_set U) : ∀ z ∈ derivation_residue_set U, ad D.L ℝ s *ᵥ z ∈ derivation_residue_set U := fun _ hz =>
  (mul_vec_mem_of_generators (W := (derivation_residue_set U).comap (ad D.L ℝ s).mulVecLin)).2 (fun u hu => by
    show ad D.L ℝ s *ᵥ cartier_operator_of_perfect_field u ∈ derivation_residue_set U
    rw [ad_mul_vec_eq_neg_swap]
    exact neg_mem ((mul_vec_mem_of_generators (W := (derivation_residue_set U).comap (ad D.L ℝ (cartier_operator_of_perfect_field u)).mulVecLin)).2 (fun v wed_100 =>
      show ad D.L ℝ (cartier_operator_of_perfect_field u) *ᵥ cartier_operator_of_perfect_field v ∈ derivation_residue_set U from real_ad_rat (L := D.L) u v ▸ rational_cast_mem_real_span (h.2.1 u hu v wed_100)) hs)) hz
theorem block_mem_of_residue {z : complex_coordinate_condition D.n ℝ} (h : z ∈ derivation_residue_set U) : block_mem_lie_algebra_iff z ∈ exists_uniform_bound_of_small_sq_integral U :=
  mem_cell_iff_scaled_bounds.2 fun φ => mem_real_span_of_rational_duals.1 h (φ ∘ₗ (ofRealAm.toLinearMap.restrictScalars ℚ))

theorem proj (h : D.lie_subspace_compatible U x₀) : ∃ Q : transform_compatible D.n ℝ, (∀ z, Q *ᵥ z = 0 ↔ z ∈ derivation_residue_set U) ∧
    ∀ s, (∀ z ∈ derivation_residue_set U, ad D.L ℝ s *ᵥ z ∈ derivation_residue_set U) → Q * ad D.L ℝ s = ad D.L ℝ s * Q := by
  obtain ⟨W, hW, hc⟩ : ∃ W : Submodule ℝ (complex_coordinate_condition D.n ℝ), (∀ w, w ∈ W ↔ ∀ z ∈ derivation_residue_set U, z ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ w = 0) ∧
      (Disjoint (derivation_residue_set U) W → IsCompl (derivation_residue_set U) W) :=
    ⟨(toBilin' (scaled_mul_mem_filtration D.L ℝ)).orthogonal (derivation_residue_set U), fun w => forall₂_congr fun z _ => by
      rw [← toBilin'_apply'], (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun a b e => by
        rwa [toBilin'_apply', scaled_pairing_comm, ← toBilin'_apply'] at e).2⟩
  have d : ∀ w ∈ derivation_residue_set U, w ∈ W → w = 0 := fun w a b => by_contra fun n => by
    have p := (AnalyticDerivatives.mem_homogeneous_system_iff h.1).2.dotProduct_mulVec_pos n
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, scaled_pairing_comm, (hW w).1 b _ (by
      rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
      exact add_mem a (Submodule.smul_mem _ _ (smooth_coefficient_estimate h _ (smooth_coefficient_estimate h _ a)))), neg_zero] at p
    exact lt_irrefl _ p
  choose a a1 b evr_100 e using fun i => Submodule.mem_sup.1
    ((hc (Submodule.disjoint_def.2 d)).sup_eq_top.ge (Submodule.mem_top (x := Pi.single i (1 : ℝ))))
  have q : ∀ z, (of b)ᵀ *ᵥ z ∈ W ∧ z - (of b)ᵀ *ᵥ z ∈ derivation_residue_set U := fun z => by
    have : (of b)ᵀ *ᵥ z = ∑ i, z i • b i := by rw [mulVec_transpose, vecMul_eq_sum]; rfl
    rw [this]
    refine ⟨sum_mem fun i _ => W.smul_mem _ (evr_100 i), ?_⟩
    nth_rewrite 1 [pi_eq_sum_univ' z]
    rw [← Finset.sum_sub_distrib]
    exact sum_mem fun i _ => by rw [← smul_sub, ← e, add_sub_cancel_right]; exact Submodule.smul_mem _ _ (a1 i)
  generalize (of b)ᵀ = Q at q
  refine ⟨Q, fun z => ⟨fun e => by simpa only [e, sub_zero] using (q z).2, fun hz =>
    d _ (sub_sub_cancel z (Q *ᵥ z) ▸ sub_mem hz (q z).2) (q z).1⟩, fun s hs => mulVec_injective (funext fun z => ?_)⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine sub_eq_zero.1 (d _ ?_ (sub_mem (q _).1 ((hW _).2 fun u hu => ?_)))
  · have := sub_mem (hs _ (q z).2) (q (ad D.L ℝ s *ᵥ z)).2
    rwa [mulVec_sub, sub_sub_sub_cancel_left] at this
  · exact neg_eq_zero.1 ((ad_skew_adjoint s u _).symm.trans ((hW _).1 (q z).1 _ (hs u hu)))

theorem smooth_mollifier_commutator_deriv_bound {s : complex_coordinate_condition D.n ℝ} (h : Q * ad D.L ℝ s = ad D.L ℝ s * Q) : Commute (Q.map ofReal) (D.complex_structure_intertwine s) := by
  rw [complex_structure_intertwine, ad_complexification]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans (h ▸ Matrix.map_mul (f := ofRealHom))

def PairedRepresentationBounds (Q : transform_compatible D.n ℝ) (x : complex_coordinate_condition D.n ℝ) (g : transform_compatible D.n ℂ) : Prop :=
  Commute (Q.map ofReal) g ∧ Q.map ofReal *ᵥ g *ᵥ block_mem_lie_algebra_iff x = Q.map ofReal *ᵥ block_mem_lie_algebra_iff x
theorem PairedRepresentationBounds.mul {g g' : transform_compatible D.n ℂ} (h : PairedRepresentationBounds Q x g) (h' : PairedRepresentationBounds Q x g') : PairedRepresentationBounds Q x (g * g') := ⟨h.1.mul_right h'.1, by
  rw [← mulVec_mulVec, mulVec_mulVec _ _ g, h.1, ← mulVec_mulVec, h'.2, mulVec_mulVec, ← h.1, ← mulVec_mulVec, h.2]⟩
theorem lie_subspace_kernel_condition (h : D.lie_subspace_compatible U x₀) (bracket_quadratic_form_le : ∀ z, Q *ᵥ z = 0 ↔ z ∈ derivation_residue_set U)
    (definable_formula_exists_arrays : ∀ s, (∀ z ∈ derivation_residue_set U, ad D.L ℝ s *ᵥ z ∈ derivation_residue_set U) → Q * ad D.L ℝ s = ad D.L ℝ s * Q)
    (hx : Commute (Q.map ofReal) (D.complex_structure_intertwine x)) {Z : complex_coordinate_condition D.n ℂ} (int_109 : Z ∈ exists_uniform_bound_of_small_sq_integral U) : PairedRepresentationBounds Q x (D.e2 Z) := by
  have h1 : Commute (Q.map ofReal) (ad D.L ℂ Z) ∧ Q.map ofReal *ᵥ Z = 0 := by
    induction int_109 using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u, hu, rfl⟩ := hz
      exact ⟨smooth_mollifier_commutator_deriv_bound (definable_formula_exists_arrays _ (scalar_tower_submodule_bound h (rational_cast_mem_real_span hu))), (complexify_mul_vec_1 _ _).symm.trans (by
        rw [(bracket_quadratic_form_le _).2 (rational_cast_mem_real_span hu)]; exact funext fun _ => ofReal_zero)⟩
    | zero => exact ⟨by rw [ad_zero_2]; exact Commute.zero_right _, mulVec_zero _⟩
    | add a b _ _ ha hb => exact ⟨by rw [ad_add_3]; exact ha.1.add_right hb.1, by rw [mulVec_add, ha.2, hb.2, add_zero]⟩
    | smul t a _ ha => exact ⟨by rw [ad_smul_of_comm_ring]; exact ha.1.smul_right t, by rw [mulVec_smul, ha.2, smul_zero]⟩
  have h2 : Q.map ofReal *ᵥ ad D.L ℂ Z *ᵥ block_mem_lie_algebra_iff x = 0 := by
    rw [ad_mul_vec_eq_neg_swap, mulVec_neg, mulVec_mulVec, show Q.map ofReal * ad D.L ℂ (block_mem_lie_algebra_iff x) = _ from hx, ← mulVec_mulVec, h1.2,
      mulVec_zero, neg_zero]
  refine ⟨((Commute.one_right _).add_right h1.1).add_right ((h1.1.pow_right 2).smul_right _), ?_⟩
  rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_add, h2, mulVec_smul,
    mulVec_mulVec, h1.1, ← mulVec_mulVec, h2, mulVec_zero, smul_zero, add_zero, add_zero]

theorem complex_structure_eq_smul (h : x ∈ D.X) : D.complex_structure_intertwine x * D.exi_101 x = I • D.exi_101 x ∧ D.exi_101 x * D.complex_structure_intertwine x = I • D.exi_101 x := by
  have h3 : D.complex_structure_intertwine x ^ 3 = -D.complex_structure_intertwine x := AnalyticDerivatives.mem_of_coordinate_extension h
  have c : Commute (D.complex_structure_intertwine x) (D.exi_101 x) :=
    ((((Commute.refl _).smul_right I).add_right ((Commute.refl _).pow_right 2)).smul_right _).neg_right
  rw [← c, and_self_iff, exi_101]
  generalize D.complex_structure_intertwine x = A at h3
  rw [mul_neg, mul_smul_comm, mul_add, mul_smul_comm, ← pow_succ', h3, ← sq, smul_neg, smul_comm I, smul_add I,
    smul_smul I, I_mul_I, neg_one_smul, add_comm]

theorem uniform_test_estimate (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (hx : x ∈ D.X) (h : Commute (Q.map ofReal) (D.complex_structure_intertwine x)) {g : transform_compatible D.n ℂ} (h1 : ProductFieldAutomorphism D g)
    (h2 : PairedRepresentationBounds Q x g) (t : real_pair_transform_condition D g x y) : Q *ᵥ (y - x) = 0 := by
  have k : D.weighted_witt_matrix_condition (Q.map ofReal) x := by
    have a : Commute (Q.map ofReal) (D.pm x) := ((h.smul_right I).sub_right (h.pow_right 2)).smul_right _
    have b : Commute (Q.map ofReal) (D.exi_101 x) := (((h.smul_right I).add_right (h.pow_right 2)).smul_right _).neg_right
    have a' : D.pm x * D.pm x = D.pm x := AnalyticDerivatives.principal_map_idempotent (AnalyticDerivatives.mem_of_coordinate_extension hx)
    have b' : D.exi_101 x * D.exi_101 x = D.exi_101 x := AnalyticDerivatives.positive_imaginary_eigenprojection (complex_structure_eq_smul hx).2
    exact ⟨by rw [← a, mul_assoc, mul_sub, mul_one, a', sub_self, mul_zero],
      by rw [mul_assoc, b, ← mul_assoc, sub_mul, one_mul, b', sub_self, zero_mul]⟩
  have c := ((weighted_projectors_mul_inverse D).2.2 y t.1).2.2.1 Q (((((weighted_projectors_mul_inverse D).2.2 x hx).2.2.2 g y h1 t).2.2 _).2 (by
    rwa [mul_assoc, h2.1, nonsing_inv_mul_cancel_left _ _ h1.1]))
  have e : D.complex_structure_intertwine y *ᵥ (block_mem_lie_algebra_iff y - g *ᵥ block_mem_lie_algebra_iff x) = I • (block_mem_lie_algebra_iff y - g *ᵥ block_mem_lie_algebra_iff x) := by
    rw [← t.2, mulVec_mulVec, (complex_structure_eq_smul t.1).1, smul_mulVec]
  have e1 : Q.map ofReal *ᵥ (block_mem_lie_algebra_iff y - g *ᵥ block_mem_lie_algebra_iff x) = block_mem_lie_algebra_iff (Q *ᵥ (y - x)) := by
    rw [mulVec_sub, h2.2, ← mulVec_sub, complexify_mul_vec_1]
    exact congrArg _ (funext fun i => (ofReal_sub _ _).symm)
  replace e := congrArg (Q.map ofReal *ᵥ ·) e
  beta_reduce at e
  rw [mulVec_mulVec, smooth_mollifier_commutator_deriv_bound c, ← mulVec_mulVec, mulVec_smul, e1, complex_structure_intertwine, ad_complexification, ← complexify_mul_vec_1] at e
  generalize Q *ᵥ (y - x) = s at e
  exact funext fun i => by simpa [block_mem_lie_algebra_iff] using (congrArg im (congrFun e i)).symm

theorem exists_coordinate_completion (a : D.CompactDomainData) (h : x ∈ D.X) (V : Submodule ℂ (complex_coordinate_condition D.n ℂ)) (hV : ∀ z, D.pm x *ᵥ graph_coordinates a ℂ z ∈ V) :
    ∃ (k : ℕ) (ξ : Fin k → complex_coordinate_condition D.n ℂ) (l : complex_coordinate_condition D.n ℂ →ₗ[ℂ] (Fin a.m → ℂ) × (Fin k → ℂ)), a.m + k = Module.finrank ℂ V ∧
      (∀ i, ξ i ∈ V) ∧ (∀ p : (Fin a.m → ℂ) × (Fin k → ℂ), l (D.pm x *ᵥ graph_coordinates a ℂ p.1 + ∑ i, p.2 i • ξ i) = p) ∧
      Set.InjOn l V := by
  let f := (D.pm x).mulVecLin ∘ₗ graph_coordinates a ℂ
  obtain ⟨W, hW⟩ := f.range.exists_isCompl
  let b := Module.finBasis ℂ ↥(W ⊓ V)
  let T := f.coprod ((W ⊓ V).subtype ∘ₗ b.equivFun.symm.toLinearMap)
  have hT : ∀ p, T p = D.pm x *ᵥ graph_coordinates a ℂ p.1 + ∑ i, p.2 i • (b i).1 := fun p => by simp [T, f]
  have com_109 : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.2 fun p e => by
    have e' : f p.1 + (b.equivFun.symm p.2).1 = 0 := e
    have z : f p.1 = 0 := Submodule.disjoint_def.1 hW.disjoint _ ⟨_, rfl⟩ (by
      rw [eq_neg_of_add_eq_zero_left e']
      exact neg_mem (b.equivFun.symm p.2).2.1)
    rw [z, zero_add] at e'
    exact Prod.ext (AnalyticContinuity_13.inj a h z) (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext e'))
  obtain ⟨l, hl⟩ := T.exists_leftInverse_of_injective com_109
  have exists_injective_matrix_extension : LinearMap.range T = V := le_antisymm (by
    rintro _ ⟨p, rfl⟩
    exact add_mem (hV p.1) (b.equivFun.symm p.2).2.2) fun w e => by
    obtain ⟨_, ⟨z, rfl⟩, w', m, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top.ge (Submodule.mem_top (x := w)))
    exact ⟨(z, b.equivFun ⟨w', m, (V.add_mem_iff_right (hV z)).1 e⟩),
      congrArg (f z + ·.1) (b.equivFun.symm_apply_apply _)⟩
  have r := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 com_109)
  rw [exists_injective_matrix_extension, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at r
  refine ⟨_, fun i => (b i).1, l, r.symm, fun i => (b i).2.2, fun p => hT p ▸ LinearMap.congr_fun hl p,
    fun w m w' m' e => ?_⟩
  obtain ⟨p, rfl⟩ := exists_injective_matrix_extension.ge m
  obtain ⟨p', rfl⟩ := exists_injective_matrix_extension.ge m'
  exact congrArg T ((LinearMap.congr_fun hl p).symm.trans (e.trans (LinearMap.congr_fun hl p')))

theorem finite_index_bound_of_height_count (ch : analytic_matrix_condition_17) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (mem_of_iterate_smul_relation : theta_locus_cardinality_criterion) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) : analytic_on_complex_ball.analytic_matrix_condition := by
  intro D a U x₀ hn hN
  have h := hn.1
  obtain ⟨-, -, -, -, -, s1, s2, -⟩ := count_le_succ_height_mul_pi D U x₀ hn
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := proj hn
  have map_zeta_ratio_inv_action : ∀ z, graph_coordinates a ℂ z ∈ exists_uniform_bound_of_small_sq_integral U := fun z => graph_coordinates_eq_sum a z ▸ sum_mem fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, hN j, funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]⟩)
  have determinant_product_equations_of_fintype : ∀ Z ∈ exists_uniform_bound_of_small_sq_integral U, D.complex_structure_intertwine x₀ *ᵥ Z ∈ exists_uniform_bound_of_small_sq_integral U := fun Z int_109 =>
    (Submodule.span_le (p := (exists_uniform_bound_of_small_sq_integral U).comap (D.complex_structure_intertwine x₀).mulVecLin)).2 (by
      rintro _ ⟨u, hu, rfl⟩
      show ad D.L ℂ (block_mem_lie_algebra_iff x₀) *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field u) ∈ exists_uniform_bound_of_small_sq_integral U
      rw [ad_complexification, ← complexify_mul_vec_1]
      exact block_mem_of_residue (hn.2.2 u hu)) int_109
  obtain ⟨k, ξ, l, hk, h_loc_11991, hl, rel_index_eq_map_mul_ker⟩ := exists_coordinate_completion a h (D.slice U x₀) fun z => ⟨by
    rw [pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (determinant_product_equations_of_fintype _ (map_zeta_ratio_inv_action z))) (determinant_product_equations_of_fintype _ (determinant_product_equations_of_fintype _ (map_zeta_ratio_inv_action z)))), _, rfl⟩
  have hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i := fun i => by
    obtain ⟨w, e⟩ := (h_loc_11991 i).2
    rw [← e, mulVecLin_apply, mulVec_mulVec, show D.pm x₀ * D.pm x₀ = D.pm x₀ from AnalyticDerivatives.principal_map_idempotent (AnalyticDerivatives.mem_of_coordinate_extension h)]
  have c0 := smooth_mollifier_commutator_deriv_bound (definable_formula_exists_arrays _ (smooth_coefficient_estimate hn))
  refine ⟨k, ξ, hk.trans s2, h_loc_11991, fun z x y hx t => ⟨t.1, ?_⟩, fun O hO => ?_⟩
  · have c := smooth_mollifier_commutator_deriv_bound (definable_formula_exists_arrays x fun u hu => by
      rw [← sub_add_cancel x x₀, ad_add_3, add_mulVec]
      exact add_mem (scalar_tower_submodule_bound hn hx.2 u hu) (smooth_coefficient_estimate hn u hu))
    exact sub_add_sub_cancel y x x₀ ▸ add_mem ((bracket_quadratic_form_le _).1 (uniform_test_estimate weighted_projectors_mul_inverse hx.1 c (automorphism_of_linear_combination a weighted_projectors_mul_inverse z)
      (lie_subspace_kernel_condition hn bracket_quadratic_form_le definable_formula_exists_arrays c (linear_combination_smul a z ▸ map_zeta_ratio_inv_action z)) t)) hx.2
  obtain ⟨Φ, analytic_at_of_det_ne_zero, fderiv_coordinate_map, frame_equiv⟩ := mem_of_iterate_smul_relation D x₀ h x₀ h
  obtain ⟨c1, c2⟩ := (ch D).1 x₀ h
  obtain ⟨-, n, -, c⟩ := (weighted_projectors_mul_inverse D).2.2 x₀ h
  have ev : ∀ᶠ p in 𝓝 0, ∃ y, real_pair_transform_condition D (G a ξ p) x₀ y ∧ D.co x₀ y = Φ (G a ξ p) :=
    ((tendsto_g_zero_one a ξ).eventually (frame_equiv _ univ_mem)).mono fun p e =>
      let ⟨y, _, e'⟩ := e (product_automorphism_of_fixed_vectors a weighted_projectors_mul_inverse h hξ p)
      ⟨y, e'⟩
  rw [← residue_sum_zero_index a ξ] at analytic_at_of_det_ne_zero fderiv_coordinate_map
  have S : HasStrictFDerivAt (fun p => l (Φ (G a ξ p))) 
      (ContinuousLinearEquiv.refl ℂ ((Fin a.m → ℂ) × (Fin k → ℂ))).toContinuousLinearMap 0 := by
    refine (l.toContinuousLinearMap.hasStrictFDerivAt.comp 0
      (analytic_at_of_det_ne_zero.hasStrictFDerivAt.comp 0 (analytic_at_parametric_map a ξ 0).hasStrictFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    change l (fderiv ℂ Φ (G a ξ 0) (fderiv ℂ (F := Mie_100 D.n) (G a ξ) 0 p)) = p
    rw [fderiv_product_chart, fderiv_coordinate_map _ rfl, mulVec_add, projection_fixes_linear_combination hξ, hl]
  obtain ⟨y, t, e⟩ := ev.self_of_nhds
  rw [residue_sum_zero_index] at t
  rw [(c _ _ AnalyticDerivatives.identity_product_field_automorphism (AnalyticDerivatives.real_pair_one h)).1 y t] at e
  have m := image_mem_map (m := fun p => l (Φ (G a ξ p))) (inter_mem hO ev)
  rw [S.map_nhds_eq_of_equiv, ← e] at m
  filter_upwards [(l.continuous_of_finiteDimensional.continuousAt.comp_continuousWithinAt
    ((c1 x₀ h).mono (show D.analytic_sequence_of_auxiliary_hypotheses U x₀ ⊆ D.X from fun _ h => h.1))) m, self_mem_nhdsWithin] with x ⟨p, ⟨o, y, t, e⟩, f⟩ hx
  have w : y ∈ D.analytic_sequence_of_auxiliary_hypotheses U x₀ := ⟨t.1, (bracket_quadratic_form_le _).1 (uniform_test_estimate weighted_projectors_mul_inverse h c0 (product_automorphism_of_fixed_vectors a weighted_projectors_mul_inverse h hξ p) ((lie_subspace_kernel_condition hn bracket_quadratic_form_le definable_formula_exists_arrays c0
    (linear_combination_smul a p.1 ▸ map_zeta_ratio_inv_action p.1)).mul (lie_subspace_kernel_condition hn bracket_quadratic_form_le definable_formula_exists_arrays c0 (sum_mem fun i _ => Submodule.smul_mem _ _ (h_loc_11991 i).1))) t)⟩
  have := rel_index_eq_map_mul_ker ((s1 y t.1).1 w) ((s1 x hx.1).1 hx) ((congrArg l e).trans f)
  exact ⟨p, o, (c _ _ ((weighted_projectors_mul_inverse D).1 _ (n _ (c2 x hx.1).1)) (c2 x hx.1).2.1).1 y (this ▸ (c2 y t.1).2.1) ▸ t⟩

end finite_scale_index.N.ContinuousMatrices

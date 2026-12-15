import P.MemOfCoordinateExtension_M83225

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.N.AnalyticContinuity_13
open Matrix Complex Filter Topology finite_scale_index.IsHypersurfacePresentation Sym_100.B finite_scale_index.N.AnalyticDerivatives
variable {D : IsHypersurfacePresentation} (a : D.CompactDomainData)

section
variable (R : Type) [CommRing R]
def graph_coordinates : (Fin a.m → R) →ₗ[R] complex_coordinate_condition D.n R := Fintype.linearCombination R fun j i => (a.N j i : R)
variable {R}
theorem graph_coordinates_eq_sum (z : Fin a.m → R) : graph_coordinates a R z = ∑ j, z j • fun i => (a.N j i : R) := Fintype.linearCombination_apply _ _ _
theorem ad_int_cast (y : complex_coordinate_condition D.n ℤ) : (ad D.L R fun i => y i) = (Int.castRingHom R).mapMatrix (ad D.L ℤ y) := by
  ext p q
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, RingHom.mapMatrix_apply, map_apply, smul_eq_mul, eq_intCast,
    Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem ad_graph_coordinates_eq_sum (z : Fin a.m → R) : ad D.L R (graph_coordinates a R z) = ∑ j, z j • (Int.castRingHom R).mapMatrix (ad D.L ℤ (a.N j)) := by
  rw [graph_coordinates_eq_sum, ad_eq_structure_matrix, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ← ad_eq_structure_matrix, ad_int_cast]
theorem aeval_zero_of_universal_vanishing (z : Fin a.m → R) : ad D.L R (graph_coordinates a R z) ^ 3 = 0 := by
  simp only [pow_three', ad_graph_coordinates_eq_sum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul,
    fun i j k => (a.adjoint_commutator_estimate i j k).2, map_zero, smul_zero, Finset.sum_const_zero]
theorem adjoint_commutator_estimate (z z' : Fin a.m → R) : ad D.L R (graph_coordinates a R z) *ᵥ graph_coordinates a R z' = 0 := by
  have : ∀ i j, (Int.castRingHom R).mapMatrix (ad D.L ℤ (a.N i)) *ᵥ (fun k => (a.N j k : R)) = 0 := fun i j => funext fun k =>
    ((Int.castRingHom R).map_mulVec _ _ k).symm.trans (by rw [(a.adjoint_commutator_estimate i j i).1]; exact map_zero _)
  rw [ad_graph_coordinates_eq_sum, graph_coordinates_eq_sum]
  simp only [sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul, this, smul_zero, Finset.sum_const_zero]
end
theorem linear_combination_smul (z : Fin a.m → ℂ) : a.complex_linear_combination_1 z = graph_coordinates a ℂ z := (graph_coordinates_eq_sum a z).symm

theorem algebraic_independent_of_adjoin_eq_top {t : Fin a.m → ℝ} (e : graph_coordinates a ℝ t = 0) : t = 0 := by
  have i0 : LinearIndependent ℤ fun j i => (a.N j i : ℚ) := Fintype.linearIndependent_iff.2 fun x h =>
    Fintype.linearIndependent_iff.1 a.ind x (funext fun i => Int.cast_injective (α := ℚ) (by simpa using congrFun h i))
  refine funext (Fintype.linearIndependent_iff.1 ((linearIndependent_algebraMap_comp_iff (S := ℝ)).2
    ((LinearIndependent.iff_fractionRing ℤ ℚ).1 i0)) t (funext fun i => ?_))
  simpa [graph_coordinates_eq_sum] using congrFun e i

theorem graph_coordinate_eq_zero {y : complex_coordinate_condition D.n ℝ} (h : y ∈ D.X) {s t : Fin a.m → ℝ}
    (e : ad D.L ℝ y *ᵥ graph_coordinates a ℝ s = ad D.L ℝ y ^ 2 *ᵥ graph_coordinates a ℝ t) : t = 0 := by
  refine algebraic_independent_of_adjoin_eq_top a (by_contra fun n => ?_)
  have p := (mem_homogeneous_system_iff h).2.dotProduct_mulVec_pos n
  have t0 : (ad D.L ℝ (graph_coordinates a ℝ t) * ad D.L ℝ (graph_coordinates a ℝ t)).trace = 0 :=
    (isNilpotent_trace_of_isNilpotent ((Commute.refl _).isNilpotent_mul_left ⟨3, aeval_zero_of_universal_vanishing a t⟩)).eq_zero
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← e, mulVec_add, dotProduct_neg,
    dotProduct_add, dot_killing_mul_vec_eq_trace_2, t0, ad_mul_vec_eq_neg_swap y, mulVec_smul, mulVec_neg, mulVec_mulVec, eq_neg_of_add_eq_zero_right (ad_skew_adjoint_1 (L := D.L) (graph_coordinates a ℝ s)),
    neg_mulVec, neg_neg, ← mulVec_mulVec, dotProduct_smul, dotProduct_mulVec, vecMul_transpose, adjoint_commutator_estimate] at p
  simp at p

theorem of_real_mul_vec_1 (A : transform_compatible D.n ℝ) (v : complex_coordinate_condition D.n ℝ) : A.map ofReal *ᵥ block_mem_lie_algebra_iff v = block_mem_lie_algebra_iff (A *ᵥ v) :=
  funext fun i => (ofRealHom.map_mulVec A v i).symm
theorem graph_coordinates_re_im (z : Fin a.m → ℂ) : graph_coordinates a ℂ z = block_mem_lie_algebra_iff (graph_coordinates a ℝ fun j => (z j).re) + I • block_mem_lie_algebra_iff (graph_coordinates a ℝ fun j => (z j).im) :=
  funext fun i => by
    simp only [graph_coordinates_eq_sum, block_mem_lie_algebra_iff, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul, ofReal_intCast,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by linear_combination (-(a.N j i : ℂ)) * re_add_im (z j)

theorem inj {y : complex_coordinate_condition D.n ℝ} (h : y ∈ D.X) {z : Fin a.m → ℂ} (e : D.pm y *ᵥ graph_coordinates a ℂ z = 0) : z = 0 := by
  rw [pm, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero), sub_mulVec, sub_eq_zero, smul_mulVec, pow_two,
    ← mulVec_mulVec, graph_coordinates_re_im, ad_of_real] at e
  simp only [mulVec_add, mulVec_smul, of_real_mul_vec_1, mulVec_mulVec, ← pow_two] at e
  have e1 := graph_coordinate_eq_zero a h (s := fun j => (z j).re) (t := fun j => (z j).im) (funext fun i => by
    simpa [block_mem_lie_algebra_iff] using congrArg im (congrFun e i))
  have e2 := graph_coordinate_eq_zero a h (s := -fun j => (z j).im) (t := fun j => (z j).re) (funext fun i => by
    rw [map_neg, mulVec_neg]
    simpa [block_mem_lie_algebra_iff] using congrArg re (congrFun e i))
  exact funext fun j => Complex.ext (congrFun e2 j) (congrFun e1 j)

theorem exists_coordinate_completion {x : complex_coordinate_condition D.n ℝ} (h : x ∈ D.X) : ∃ (k : ℕ) (ξ : Fin k → complex_coordinate_condition D.n ℂ) (l : complex_coordinate_condition D.n ℂ →ₗ[ℂ] (Fin a.m → ℂ) × (Fin k → ℂ)),
    (∀ i, D.pm x *ᵥ ξ i = ξ i) ∧ (∀ p : (Fin a.m → ℂ) × (Fin k → ℂ), l (D.pm x *ᵥ graph_coordinates a ℂ p.1 + ∑ i, p.2 i • ξ i) = p) ∧
      Set.InjOn l {w | D.pm x *ᵥ w = w} := by
  have s : D.pm x * D.pm x = D.pm x := principal_map_idempotent (mem_of_coordinate_extension h)
  let f := (D.pm x).mulVecLin ∘ₗ graph_coordinates a ℂ
  obtain ⟨W, hW⟩ := f.range.exists_isCompl
  let W' := W ⊓ LinearMap.eqLocus (D.pm x).mulVecLin LinearMap.id
  let b := Module.finBasis ℂ W'
  let T := f.coprod (W'.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  have hT : ∀ p, T p = D.pm x *ᵥ graph_coordinates a ℂ p.1 + ∑ i, p.2 i • (b i).1 := fun p => by simp [T, f]
  obtain ⟨l, hl⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun p e => by
    have e' : f p.1 + (b.equivFun.symm p.2).1 = 0 := e
    have z : f p.1 = 0 := Submodule.disjoint_def.1 hW.disjoint _ ⟨_, rfl⟩ (by
      rw [eq_neg_of_add_eq_zero_left e']
      exact neg_mem (b.equivFun.symm p.2).2.1)
    rw [z, zero_add] at e'
    exact Prod.ext (inj a h z) (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext e')))
  have exists_injective_matrix_extension : ∀ w, D.pm x *ᵥ w = w → ∃ p, T p = w := fun w e => by
    obtain ⟨_, ⟨z, rfl⟩, w', m, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top.ge (Submodule.mem_top (x := w)))
    rw [mulVec_add, show D.pm x *ᵥ f z = f z from (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) s)] at e
    exact ⟨(z, b.equivFun ⟨w', m, add_left_cancel e⟩), congrArg (f z + ·.1) (b.equivFun.symm_apply_apply _)⟩
  refine ⟨_, fun i => (b i).1, l, fun i => (b i).2.2, fun p => hT p ▸ LinearMap.congr_fun hl p, fun w m w' m' e => ?_⟩
  obtain ⟨p, rfl⟩ := exists_injective_matrix_extension w m
  obtain ⟨p', rfl⟩ := exists_injective_matrix_extension w' m'
  exact congrArg T ((LinearMap.congr_fun hl p).symm.trans (e.trans (LinearMap.congr_fun hl p')))

variable {k : ℕ} (ξ : Fin k → complex_coordinate_condition D.n ℂ)
def G (p : (Fin a.m → ℂ) × (Fin k → ℂ)) : transform_compatible D.n ℂ := D.e2 (a.complex_linear_combination_1 p.1) * D.e2 (∑ i, p.2 i • ξ i)
theorem second_factor_zero : D.e2 0 = 1 := by rw [e2, ad_eq_structure_matrix, map_zero]; simp
theorem residue_sum_zero_index : G a ξ 0 = 1 := by simp [G, CompactDomainData.complex_linear_combination_1, second_factor_zero]
theorem theta_conjugation_of_local_sections {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {p : X → (Fin a.m → ℂ) × (Fin k → ℂ)} (h : local_section_family_1 𝓡 fun x => (p x).1)
    (h' : local_section_family_1 𝓡 fun x => (p x).2) : theta_conjugation_relation 𝓡 fun x => G a ξ (p x) := (h.exists_equivariant_coordinate_algebra _).e2.mul (h'.exists_equivariant_coordinate_algebra _).e2
theorem analytic_at_parametric_map (p : (Fin a.m → ℂ) × (Fin k → ℂ)) : AnalyticAt ℂ (F := Mie_100 D.n) (G a ξ) p :=
  (theta_conjugation_of_local_sections a ξ (analytic_germ_iff_analytic_at.2 analyticAt_fst) (analytic_germ_iff_analytic_at.2 analyticAt_snd)).ana_103
theorem tendsto_g_zero_one : Tendsto (G a ξ) (𝓝 0) (𝓝 1) := by
  rw [← residue_sum_zero_index a ξ]
  exact (analytic_at_parametric_map a ξ 0).continuousAt
variable {ξ}
theorem projection_fixes_linear_combination {x : complex_coordinate_condition D.n ℝ} (hξ : ∀ i, D.pm x *ᵥ ξ i = ξ i) (u : Fin k → ℂ) : D.pm x *ᵥ ∑ i, u i • ξ i = ∑ i, u i • ξ i := by
  simp only [mulVec_sum, mulVec_smul, hξ]
theorem automorphism_of_linear_combination (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (z : Fin a.m → ℂ) : ProductFieldAutomorphism D (D.e2 (a.complex_linear_combination_1 z)) := (weighted_projectors_mul_inverse D).1 _ (linear_combination_smul a z ▸ aeval_zero_of_universal_vanishing a z)
theorem product_automorphism_of_fixed_vectors (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) {x : complex_coordinate_condition D.n ℝ} (h : x ∈ D.X) (hξ : ∀ i, D.pm x *ᵥ ξ i = ξ i) (p : (Fin a.m → ℂ) × (Fin k → ℂ)) :
    ProductFieldAutomorphism D (G a ξ p) := matrix_condition_mul_1 (automorphism_of_linear_combination a weighted_projectors_mul_inverse _) ((weighted_projectors_mul_inverse D).1 _ (((weighted_projectors_mul_inverse D).2.2 x h).2.1 _ (projection_fixes_linear_combination hξ _)))
theorem fderiv_product_chart (p : (Fin a.m → ℂ) × (Fin k → ℂ)) :
    fderiv ℂ (F := Mie_100 D.n) (G a ξ) 0 p = ad D.L ℂ (graph_coordinates a ℂ p.1 + ∑ i, p.2 i • ξ i) := by
  have e : ∀ (t : ℂ) Z, D.e2 (t • Z) = 1 + t • (ad D.L ℂ Z + t • (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2) := fun t Z => by
    rw [e2, ad_eq_structure_matrix, map_smul, ← ad_eq_structure_matrix, _root_.smul_pow]
    module
  have i : (fun t : ℂ => t) ∈ analytic_at_subalgebra (0 : ℂ) := analyticAt_id
  have n : ∀ Z, theta_conjugation_relation (analytic_at_subalgebra (0 : ℂ)) fun t => ad D.L ℂ Z + t • (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2 := fun Z =>
    (theta_conjugation_relation.const _).add (theta_conjugation_relation.smul i (theta_conjugation_relation.const _))
  refine (fderiv_block_component (F := Mie_100 D.n) (c := (1 : transform_compatible D.n ℂ)) (analytic_at_parametric_map a ξ 0).differentiableAt (((n (graph_coordinates a ℂ p.1)).add (n (∑ i, p.2 i • ξ i))).add
    (theta_conjugation_relation.smul i ((n (graph_coordinates a ℂ p.1)).mul (n (∑ i, p.2 i • ξ i))))).ana_103.differentiableAt fun t => ?_).trans ?_
  · have : ∀ A B : transform_compatible D.n ℂ, (1 + t • A) * (1 + t • B) = 1 + t • (A + B + t • (A * B)) := fun A B => by
      simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    refine Eq.trans ?_ (this _ _)
    rw [zero_add, ← e, ← e, G, linear_combination_smul, Prod.smul_fst, map_smul, Finset.smul_sum]
    simp only [Prod.smul_snd, Pi.smul_apply, smul_assoc]
    rfl
  · rw [ad_eq_structure_matrix (_ + _), map_add]
    simp only [zero_smul, add_zero]
    rfl

theorem slice : analytic_differential_condition_6 := fun ch weighted_projectors_mul_inverse mem_of_iterate_smul_relation D a x₀ h => by
  obtain ⟨k, ξ, l, hξ, hl, rel_index_eq_map_mul_ker⟩ := exists_coordinate_completion a h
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
  refine ⟨k, ξ, hξ, fun O hO => ?_, _, ev.and S.eventually_left_inverse, fun p ⟨⟨y, t, e⟩, i⟩ p' ⟨⟨y', t', e'⟩, i'⟩ x u u' => ?_⟩
  · obtain ⟨y, t, e⟩ := ev.self_of_nhds
    rw [residue_sum_zero_index] at t
    rw [(c _ _ identity_product_field_automorphism (real_pair_one h)).1 y t] at e
    have m := image_mem_map (m := fun p => l (Φ (G a ξ p))) (inter_mem hO ev)
    rw [S.map_nhds_eq_of_equiv, ← e] at m
    filter_upwards [(l.continuous_of_finiteDimensional.continuousAt.comp_continuousWithinAt (c1 x₀ h)) m,
      self_mem_nhdsWithin] with x ⟨p, ⟨o, y, t, e⟩, f⟩ hx
    have := rel_index_eq_map_mul_ker (c2 y t.1).1 (c2 x hx).1 ((congrArg l e).trans f)
    exact ⟨p, o, (c _ _ ((weighted_projectors_mul_inverse D).1 _ (n _ (c2 x hx).1)) (c2 x hx).2.1).1 y (this ▸ (c2 y t.1).2.1) ▸ t⟩
  · rw [← i, ← i', ← e, ← e', ← (c _ _ (product_automorphism_of_fixed_vectors a weighted_projectors_mul_inverse h hξ p) t).1 x u, ← (c _ _ (product_automorphism_of_fixed_vectors a weighted_projectors_mul_inverse h hξ p') t').1 x u']

end finite_scale_index.N.AnalyticContinuity_13

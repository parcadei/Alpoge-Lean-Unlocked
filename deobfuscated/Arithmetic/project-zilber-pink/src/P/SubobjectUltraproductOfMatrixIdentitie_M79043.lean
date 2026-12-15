import Mathlib
import P.BlockDiagonalAdjoint_M76958
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.U.Pol_101
open finite_scale_index finite_scale_index.IsHypersurfacePresentation finite_scale_index.L Matrix Module

section
variable {D E : IsHypersurfacePresentation} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def coordinate_block {R : Type} (a : complex_coordinate_condition E.n R) (i : Fin j) : complex_coordinate_condition D.n R := fun k => a (e (i, k))

theorem block_adjoint_coordinate_block {R : Type} (a : complex_coordinate_condition E.n R) : PolynomialMethods.U.block_diagonal_adjoint e (coordinate_block e a) = a := funext fun k => by simp [PolynomialMethods.U.block_diagonal_adjoint, coordinate_block]
theorem coordinate_block_left_inverse {R : Type} (p : Fin j → complex_coordinate_condition D.n R) : coordinate_block e (PolynomialMethods.U.block_diagonal_adjoint e p) = p :=
  funext fun i => funext fun k => by simp [PolynomialMethods.U.block_diagonal_adjoint, coordinate_block]

theorem coordinate_block_preserves_bracket (h : PolynomialMethods.U.TupleClosureAxioms e) (R : Type) [CommRing R] (a b : complex_coordinate_condition E.n R) (i : Fin j) :
    coordinate_block e (ad E.L R a *ᵥ b) i = ad D.L R (coordinate_block e a i) *ᵥ coordinate_block e b i := by
  have := h.1 R (coordinate_block e a) (coordinate_block e b)
  rw [block_adjoint_coordinate_block, block_adjoint_coordinate_block] at this
  rw [this, coordinate_block_left_inverse]

def coordinate_projection (R : Type) [CommRing R] (i : Fin j) : complex_coordinate_condition E.n R →ₗ[R] complex_coordinate_condition D.n R := LinearMap.funLeft R R fun k => e (i, k)
theorem coordinate_map_eq_block (R : Type) [CommRing R] (i : Fin j) (a : complex_coordinate_condition E.n R) : coordinate_projection e R i a = coordinate_block e a i := rfl
end

section
variable {D : IsHypersurfacePresentation}
def transform_root_subspace (U : RootCorootAxioms D.n) : RootCorootAxioms D.n where
  carrier := {x | ∀ u ∈ U, ad D.L ℚ x *ᵥ u ∈ U}
  add_mem' := fun {a b} ha hb u hu => by rw [ad_add_3, add_mulVec]; exact U.add_mem (ha u hu) (hb u hu)
  zero_mem' := fun u _ => by rw [ad_zero_2, zero_mulVec]; exact U.zero_mem
  smul_mem' := fun c a ha u hu => by rw [ad_smul_of_comm_ring, smul_mulVec]; exact U.smul_mem c (ha u hu)

theorem sub_coordinate_span (U : RootCorootAxioms D.n) : D.Sub (transform_root_subspace U) := fun x hx x' hx' u hu => by
  show ad D.L ℚ (ad D.L ℚ x *ᵥ x') *ᵥ u ∈ U
  rw [eq_sub_of_add_eq (exists_section_derivative_matrix x x' u).symm]
  exact U.sub_mem (hx _ (hx' u hu)) (hx' _ (hx u hu))

theorem real_span_adjoint_stable {U : RootCorootAxioms D.n} {y₀ y : complex_coordinate_condition D.n ℝ} (hN : D.lie_subspace_compatible U y₀) (hy : y ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₀) :
    ∀ x ∈ U, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x ∈ derivation_residue_set U := fun x hx => by
  have h : y = y₀ + (y - y₀) := (add_sub_cancel y₀ y).symm
  rw [h, ad_add_3, add_mulVec]
  exact (derivation_residue_set U).add_mem (hN.2.2 x hx) (lie_sub_of_sub hN.2.1 _ hy.2 _ (rational_cast_mem_real_span hx))

theorem lie_subspace_compatible_of_base {U : RootCorootAxioms D.n} {y₀ y : complex_coordinate_condition D.n ℝ} (hN : D.lie_subspace_compatible U y₀) (hy : y ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₀) : D.lie_subspace_compatible U y :=
  ⟨hy.1, hN.2.1, real_span_adjoint_stable hN hy⟩

theorem linear_projection_mem_coordinate_span {U : RootCorootAxioms D.n} {y₀ y : complex_coordinate_condition D.n ℝ} (hN : D.lie_subspace_compatible U y₀) (hy : y ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₀) (φ : ℝ →ₗ[ℚ] ℚ) :
    φ ∘ y ∈ transform_root_subspace U := fun u hu => by
  rw [← linear_map_ad_mul_vec]
  exact mem_real_span_of_rational_duals.1 (real_span_adjoint_stable hN hy u hu) φ

theorem mem_real_span_subobject {y : complex_coordinate_condition D.n ℝ} : y ∈ derivation_residue_set (D.subobject_of_weighted_submodule y) := mem_residue_set_sinf.2 fun _ h => h.2

theorem sub_weighted_subobject (y : complex_coordinate_condition D.n ℝ) : D.Sub (D.subobject_of_weighted_submodule y) := sub_closed_under_infimum fun _ h => h.1

theorem real_vector_mem_complex_span {V : RootCorootAxioms D.n} {w : complex_coordinate_condition D.n ℝ} (h : w ∈ derivation_residue_set V) : block_mem_lie_algebra_iff w ∈ exists_uniform_bound_of_small_sq_integral V :=
  mem_cell_iff_scaled_bounds.2 fun φ => mem_real_span_of_rational_duals.1 h (φ.comp Complex.ofRealHom.toRatAlgHom.toLinearMap)

theorem complex_bracket_expansion {y w : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (hw : w ∈ D.pp y) :
    D.pm y *ᵥ block_mem_lie_algebra_iff w = (2 : ℂ)⁻¹ • (Complex.I • block_mem_lie_algebra_iff (ad D.L ℝ y *ᵥ w) + block_mem_lie_algebra_iff w) := by
  have h1 : D.complex_structure_intertwine y *ᵥ block_mem_lie_algebra_iff w = block_mem_lie_algebra_iff (ad D.L ℝ y *ᵥ w) := by rw [IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, ← complexify_mul_vec_1]
  have h2 : D.complex_structure_intertwine y *ᵥ block_mem_lie_algebra_iff (ad D.L ℝ y *ᵥ w) = - block_mem_lie_algebra_iff w := by
    rw [IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, ← complexify_mul_vec_1, ad_sq_eq_neg hy hw]; funext k; simp [block_mem_lie_algebra_iff]
  rw [IsHypersurfacePresentation.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h1, h2, sub_neg_eq_add]

theorem complexification_mem_extension {V : RootCorootAxioms D.n} {y w : complex_coordinate_condition D.n ℝ} (hV : D.lie_subspace_compatible V y) (hw : w ∈ derivation_residue_set V ⊓ D.pp y) : D.pm y *ᵥ block_mem_lie_algebra_iff w ∈ exists_uniform_bound_of_small_sq_integral V := by
  rw [complex_bracket_expansion hV.1 hw.2]
  exact (exists_uniform_bound_of_small_sq_integral V).smul_mem _ ((exists_uniform_bound_of_small_sq_integral V).add_mem ((exists_uniform_bound_of_small_sq_integral V).smul_mem _ (real_vector_mem_complex_span (ad_mem_of_mem_derivation_residue hV.2.2 w hw.1))) (real_vector_mem_complex_span hw.1))

theorem eq_zero_of_projection_eq_zero {y w : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (hw : w ∈ D.pp y) (h0 : D.pm y *ᵥ block_mem_lie_algebra_iff w = 0) : w = 0 := by
  rw [complex_bracket_expansion hy hw, smul_eq_zero] at h0
  rcases h0 with h0 | h0
  · norm_num at h0
  · funext k
    have := congrArg (fun v => (v k).re) h0
    simpa [block_mem_lie_algebra_iff] using this

theorem finrank_inter_weight_le_twice {V : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ} (hV : D.lie_subspace_compatible V y) {S : Submodule ℂ (complex_coordinate_condition D.n ℂ)}
    (hS : ∀ w ∈ derivation_residue_set V ⊓ D.pp y, D.pm y *ᵥ block_mem_lie_algebra_iff w ∈ S) : finrank ℝ ↥(derivation_residue_set V ⊓ D.pp y) ≤ 2 * finrank ℂ S := by
  let g : complex_coordinate_condition D.n ℝ →ₗ[ℝ] complex_coordinate_condition D.n ℂ := ((D.pm y).mulVecLin.restrictScalars ℝ).comp (LinearMap.pi fun i => Complex.ofRealAm.toLinearMap.comp (LinearMap.proj i))
  have hg : ∀ w, g w = D.pm y *ᵥ block_mem_lie_algebra_iff w := fun _ => rfl
  let f : ↥(derivation_residue_set V ⊓ D.pp y) →ₗ[ℝ] ↥(S.restrictScalars ℝ) :=
    LinearMap.codRestrict _ (g.comp (derivation_residue_set V ⊓ D.pp y).subtype) fun w => by
      show g w.1 ∈ S
      rw [hg]; exact hS w.1 w.2
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a ha => by
    have h0 : g a.1 = 0 := congrArg Subtype.val ha
    rw [hg] at h0
    exact Subtype.ext (eq_zero_of_projection_eq_zero hV.1 a.2.2 h0)
  have h1 := LinearMap.finrank_le_finrank_of_injective inj
  have h2 : finrank ℝ ↥(S.restrictScalars ℝ) = 2 * finrank ℂ S := by
    rw [← Module.finrank_mul_finrank ℝ ℂ ↥(S.restrictScalars ℝ), Complex.finrank_real_complex,
      (Submodule.restrictScalarsEquiv ℝ ℂ (complex_coordinate_condition D.n ℂ) S).finrank_eq]
  omega
end

section
variable {D E : IsHypersurfacePresentation} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def extend_root_coroot_system (U : RootCorootAxioms D.n) (p : Fin j → complex_coordinate_condition D.n ℝ) : RootCorootAxioms E.n :=
  (⨅ i, ((D.subobject_of_weighted_submodule (p i) ⊓ transform_root_subspace U).comap (coordinate_projection e ℚ i))) ⊓ ⨅ i, ⨅ i', U.comap (coordinate_projection e ℚ i - coordinate_projection e ℚ i')

theorem coordinate_block_differences_mem {U : RootCorootAxioms D.n} {p : Fin j → complex_coordinate_condition D.n ℝ} {a : complex_coordinate_condition E.n ℚ} : a ∈ extend_root_coroot_system e U p ↔
    (∀ i, coordinate_block e a i ∈ D.subobject_of_weighted_submodule (p i) ∧ coordinate_block e a i ∈ transform_root_subspace U) ∧ ∀ i i', coordinate_block e a i - coordinate_block e a i' ∈ U := by
  simp only [extend_root_coroot_system, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.sub_apply, coordinate_map_eq_block]

theorem sub_block_sum (hP : PolynomialMethods.U.TupleClosureAxioms e) (U : RootCorootAxioms D.n) (p : Fin j → complex_coordinate_condition D.n ℝ) : E.Sub (extend_root_coroot_system e U p) := by
  intro a ha b hb
  rw [coordinate_block_differences_mem] at ha hb ⊢
  refine ⟨fun i => ?_, fun i i' => ?_⟩ <;> simp only [coordinate_block_preserves_bracket e hP]
  · exact ⟨sub_weighted_subobject _ _ (ha.1 i).1 _ (hb.1 i).1, sub_coordinate_span U _ (ha.1 i).2 _ (hb.1 i).2⟩
  · have e1 : ad D.L ℚ (coordinate_block e a i) *ᵥ coordinate_block e b i - ad D.L ℚ (coordinate_block e a i') *ᵥ coordinate_block e b i' =
        ad D.L ℚ (coordinate_block e a i - coordinate_block e a i') *ᵥ coordinate_block e b i + ad D.L ℚ (coordinate_block e a i') *ᵥ (coordinate_block e b i - coordinate_block e b i') := by
      rw [ad_sub_1, sub_mulVec, mulVec_sub]; abel
    rw [e1, ad_mul_vec_eq_neg_swap (coordinate_block e a i - coordinate_block e a i')]
    exact U.add_mem (U.neg_mem ((hb.1 i).2 _ (ha.2 i i'))) ((ha.1 i').2 _ (hb.2 i i'))

theorem block_diagonal_mem_real_span {U : RootCorootAxioms D.n} {y₀ : complex_coordinate_condition D.n ℝ} {p : Fin j → complex_coordinate_condition D.n ℝ} (hN : D.lie_subspace_compatible U y₀) (hw : ∀ i, p i ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₀) :
    PolynomialMethods.U.block_diagonal_adjoint e p ∈ derivation_residue_set (extend_root_coroot_system e U p) := by
  refine mem_real_span_of_rational_duals.2 fun φ => (coordinate_block_differences_mem e).2 ?_
  have s : ∀ i, coordinate_block e (φ ∘ PolynomialMethods.U.block_diagonal_adjoint e p) i = φ ∘ p i := fun i => by
    funext k; simp [coordinate_block, PolynomialMethods.U.block_diagonal_adjoint]
  simp only [s]
  refine ⟨fun i => ⟨mem_real_span_of_rational_duals.1 mem_real_span_subobject φ, linear_projection_mem_coordinate_span hN (hw i) φ⟩, fun i i' => ?_⟩
  have m : p i - p i' ∈ derivation_residue_set U := by
    have := (derivation_residue_set U).sub_mem (hw i).2 (hw i').2
    rwa [sub_sub_sub_cancel_right] at this
  have := mem_real_span_of_rational_duals.1 m φ
  convert this using 1
  funext k; simp

theorem residue_intersection_finrank_bound (hP : PolynomialMethods.U.TupleClosureAxioms e) (hj : 0 < j) {U : RootCorootAxioms D.n} {y₀ : complex_coordinate_condition D.n ℝ} {p : Fin j → complex_coordinate_condition D.n ℝ}
    (hN : D.lie_subspace_compatible U y₀) (hw : ∀ i, p i ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₀) :
    finrank ℝ ↥(derivation_residue_set (extend_root_coroot_system e U p) ⊓ E.pp (PolynomialMethods.U.block_diagonal_adjoint e p)) ≤
      D.n + ∑ i, finrank ℝ ↥(derivation_residue_set (U ⊓ D.subobject_of_weighted_submodule (p i)) ⊓ D.pp (p i)) := by
  set W := derivation_residue_set (extend_root_coroot_system e U p) ⊓ E.pp (PolynomialMethods.U.block_diagonal_adjoint e p)
  let i₀ : Fin j := ⟨0, hj⟩
  let Ψ : ↥W →ₗ[ℝ] complex_coordinate_condition D.n ℝ := (coordinate_projection e ℝ i₀).comp W.subtype
  have hK : ∀ w : ↥(LinearMap.ker Ψ), ∀ i, coordinate_block e w.1.1 i ∈ derivation_residue_set (U ⊓ D.subobject_of_weighted_submodule (p i)) ⊓ D.pp (p i) := by
    intro w i
    have h0 : coordinate_block e w.1.1 i₀ = 0 := LinearMap.mem_ker.1 w.2
    constructor
    · refine mem_real_span_of_rational_duals.2 fun φ => ?_
      have m := (coordinate_block_differences_mem e).1 (mem_real_span_of_rational_duals.1 w.1.2.1 φ)
      have z : coordinate_block e (φ ∘ w.1.1) i₀ = 0 := by
        show φ ∘ coordinate_block e w.1.1 i₀ = 0
        rw [h0]; funext k; exact φ.map_zero
      have := m.2 i i₀
      rw [z, sub_zero] at this
      exact ⟨this, (m.1 i).1⟩
    · obtain ⟨z, hz⟩ := LinearMap.mem_range.1 w.1.2.2
      refine LinearMap.mem_range.2 ⟨coordinate_block e z i, ?_⟩
      rw [← hz]
      simp only [mulVecLin_apply]
      rw [coordinate_block_preserves_bracket e hP, coordinate_block_left_inverse]
  let Θ : ↥(LinearMap.ker Ψ) →ₗ[ℝ] (∀ i, ↥(derivation_residue_set (U ⊓ D.subobject_of_weighted_submodule (p i)) ⊓ D.pp (p i))) :=
    LinearMap.pi fun i => LinearMap.codRestrict _ ((coordinate_projection e ℝ i).comp (W.subtype.comp (LinearMap.ker Ψ).subtype))
      fun w => hK w i
  have inj : Function.Injective Θ := (injective_iff_map_eq_zero Θ).2 fun w hw => by
    have h1 : ∀ i, coordinate_block e w.1.1 i = 0 := fun i => congrArg Subtype.val (congrFun hw i)
    have h2 : w.1.1 = 0 := by
      rw [← block_adjoint_coordinate_block e w.1.1]; funext k; simp [PolynomialMethods.U.block_diagonal_adjoint, h1]
    exact Subtype.ext (Subtype.ext h2)
  have h1 := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker Ψ
  have h3 : finrank ℝ ↥(LinearMap.range Ψ) ≤ D.n := (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  omega
end

theorem subobject_ultraproduct_of_matrix_identities : PolynomialMethods.U.SubobjectUltraproduct := by
  intro D E j e _ hP U y₀ p hN hw
  show finrank ℝ ↥(derivation_residue_set (E.subobject_of_weighted_submodule (PolynomialMethods.U.block_diagonal_adjoint e p)) ⊓ E.pp (PolynomialMethods.U.block_diagonal_adjoint e p)) / 2 ≤ _
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have hE : E.n = 0 := by simpa using (Fintype.card_congr e).symm
    have := Submodule.finrank_le (derivation_residue_set (E.subobject_of_weighted_submodule (PolynomialMethods.U.block_diagonal_adjoint e p)) ⊓ E.pp (PolynomialMethods.U.block_diagonal_adjoint e p))
    rw [Module.finrank_fin_fun] at this
    omega
  · have hmt : E.subobject_of_weighted_submodule (PolynomialMethods.U.block_diagonal_adjoint e p) ≤ extend_root_coroot_system e U p := sInf_le ⟨sub_block_sum e hP U p, block_diagonal_mem_real_span e hN hw⟩
    have a1 : finrank ℝ ↥(derivation_residue_set (E.subobject_of_weighted_submodule (PolynomialMethods.U.block_diagonal_adjoint e p)) ⊓ E.pp (PolynomialMethods.U.block_diagonal_adjoint e p)) ≤
        finrank ℝ ↥(derivation_residue_set (extend_root_coroot_system e U p) ⊓ E.pp (PolynomialMethods.U.block_diagonal_adjoint e p)) :=
      Submodule.finrank_mono (inf_le_inf_right _ (derivation_residue_set_le_iff.2 hmt))
    have a2 := residue_intersection_finrank_bound e hP hj hN hw
    have a3 : ∀ i, finrank ℝ ↥(derivation_residue_set (U ⊓ D.subobject_of_weighted_submodule (p i)) ⊓ D.pp (p i)) ≤
        2 * finrank ℂ ↥(D.slice U (p i) ⊓ D.slice (D.subobject_of_weighted_submodule (p i)) (p i)) := fun i => by
      have hV : D.lie_subspace_compatible (U ⊓ D.subobject_of_weighted_submodule (p i)) (p i) := lie_subspace_compatible_inf (lie_subspace_compatible_of_base hN (hw i)) (lie_compatible_of_small_range (small_range_sequence_of_det (hw i).1))
      refine finrank_inter_weight_le_twice hV fun w hw' => ?_
      have m := complexification_mem_extension hV hw'
      rw [map_inf_eq_inf] at m
      exact ⟨⟨m.1, LinearMap.mem_range.2 ⟨block_mem_lie_algebra_iff w, rfl⟩⟩, ⟨m.2, LinearMap.mem_range.2 ⟨block_mem_lie_algebra_iff w, rfl⟩⟩⟩
    have le_one_sub_inv_mul := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => a3 i
    rw [← Finset.mul_sum] at le_one_sub_inv_mul
    omega

end PolynomialMethods.U.Pol_101

import P.DotProductReflection_M48663
import P.IsIntegralOfPrimeLocalTests_M00977
import P.MemHomogeneousSystem_M78420
import P.FgAdjoinAndIsTranscendenceBasis_M94398

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.M
open Matrix Complex finite_scale_index.Lie finite_scale_index.L finite_scale_index.Top finite_scale_index.Top.U
open scoped ComplexOrder
variable {n r : ℕ} {L : IntegralLieBracket n} {J : complex_coordinate_condition n ℝ} {E : BoundedLieFiltration} {A : Matrix (Fin r) (Fin r) ℤ}

structure SubmoduleLimitModel (L : IntegralLieBracket n) (J : complex_coordinate_condition n ℝ) (E : BoundedLieFiltration) (ι : Type) [Fintype ι] [DecidableEq ι] where
  ρ : complex_coordinate_condition n ℂ →ₗ[ℂ] Matrix ι ι ℂ
  h : ι → ℂ
  lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  tr : ∀ x, (ρ x).trace = 0
  exists_uniform_residue_bound : ∀ k p q, ρ (Pi.single k 1) p q ∈ E
  hm : ∀ p, h p ∈ E ∧ star (h p) = h p
  ad_kernel_stable : ∀ x, (ρ x)ᴴ * diagonal h + diagonal h * ρ (star x) = 0
  inj : ∀ x : complex_coordinate_condition n ℂ, (∀ σ : ℂ ≃+* ℂ, ρ (σ ∘ x) = 0) → x = 0
  con_105 : ∀ σ : ℂ ≃+* ℂ, ∃ (a η : ℝ) (ε : ι → ℝ), η ≠ 0 ∧ (∀ p, (ε p = 1 ∨ ε p = -1) ∧ 0 < η * ε p * (σ (h p)).re) ∧
    (2 : ℂ) • (ρ (σ.symm ∘ block_mem_lie_algebra_iff J)).map σ = diagonal fun p => I * (a + ε p)

def G (_ : IntegralLieBracket n) := complex_coordinate_condition n ℂ
instance : LieRing (G L) := mul_mem_both L ℂ
instance : LieAlgebra ℂ (G L) := la L ℂ
instance : FiniteDimensional ℂ (G L) := inferInstanceAs (FiniteDimensional ℂ (complex_coordinate_condition n ℂ))
variable (L) in
def conjugate_linear_map : G L →ₛₗ[starRingEnd ℂ] G L := (starLinearEquiv ℂ : complex_coordinate_condition n ℂ ≃ₗ⋆[ℂ] complex_coordinate_condition n ℂ).toLinearMap
section
variable (σ : ℂ ≃+* ℂ) (x z : complex_coordinate_condition n ℂ)
theorem map_ad_mul_vec : σ ∘ (ad L ℂ x *ᵥ z) = ad L ℂ (σ ∘ x) *ᵥ σ ∘ z := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem comp_smul_1 (c : ℂ) : σ ∘ (c • x) = σ c • σ ∘ x := funext fun _ => map_mul σ _ _
theorem comp_symm_comp : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem symm_comp_cancel : σ.symm ∘ σ ∘ x = x := funext fun _ => σ.symm_apply_apply _
theorem dependent_of_analytic_membership : σ ∘ (0 : complex_coordinate_condition n ℂ) = 0 := funext fun _ => map_zero σ
theorem star_complexification_real (y : complex_coordinate_condition n ℝ) : star (block_mem_lie_algebra_iff y) = block_mem_lie_algebra_iff y := funext fun _ => conj_ofReal _
variable {σ x z} in
theorem ad_eigenvector_aut_symm {l : ℂ} (h : ad L ℂ x *ᵥ σ ∘ z = l • σ ∘ z) : ad L ℂ (σ.symm ∘ x) *ᵥ z = σ.symm l • z := by
  simpa only [map_ad_mul_vec, comp_smul_1, symm_comp_cancel] using congrArg (σ.symm ∘ ·) h
end
theorem iterated_ratio_analytic_criterion (x y : G L) : conjugate_linear_map L ⁅x, y⁆ = ⁅conjugate_linear_map L x, conjugate_linear_map L y⁆ := map_ad_mul_vec starRingAut x y
theorem ring_map_involutive (x : G L) : conjugate_linear_map L (conjugate_linear_map L x) = x := star_star (R := complex_coordinate_condition n ℂ) x
theorem det_ne_zero_of_anticommutation (h : PairedAnticommutationRelations A) : A.det ≠ 0 := fun z => by
  obtain ⟨d, -, p⟩ := h.pos
  obtain ⟨v, a, b⟩ := exists_vecMul_eq_zero_iff.2 z
  have := p.dotProduct_mulVec_pos a
  rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, b, zero_dotProduct] at this
  exact this.false
theorem exists_two_consecutive_values {ι : Type} [Finite ι] {ν : ι → ℤ} (h : ∀ p q, ν p - ν q ≤ 1) : ∃ k, ∀ p, ν p = k ∨ ν p = k + 1 := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, isEmptyElim⟩
  · obtain ⟨q, a⟩ := Finite.exists_min ν
    exact ⟨ν q, fun p => by have := a p; have := h p q; omega⟩
theorem map_sum_mul_of_mem_subfield (φ : ℂ →ₗ[E] ℂ) {κ : Type} [Fintype κ] {a : κ → ℂ} (h : ∀ k, a k ∈ E) (x : κ → ℂ) :
    φ (∑ k, a k * x k) = ∑ k, a k * φ (x k) :=
  (map_sum φ _ _).trans (Finset.sum_congr rfl fun k _ => φ.map_smul ⟨_, h k⟩ _)
theorem linear_map_ad_mul_vec (φ : ℂ →ₗ[E] ℂ) {y : complex_coordinate_condition n ℂ} (h : ∀ k, y k ∈ E) (x : complex_coordinate_condition n ℂ) : φ ∘ (ad L ℂ y *ᵥ x) = ad L ℂ y *ᵥ φ ∘ x :=
  funext fun i => map_sum_mul_of_mem_subfield φ (fun j => by
    rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (h k) (intCast_mem E _)) x
theorem prod_neg_one_zpow {ι : Type} [DecidableEq ι] (s : Finset ι) (a : ι → ℤ) : ∏ i ∈ s, (-1 : ℝ) ^ a i = (-1) ^ ∑ i ∈ s, a i := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s m ih => rw [Finset.prod_insert m, Finset.sum_insert m, ih, zpow_add₀ (by norm_num)]

namespace ModularBranchData
variable (P : ComplexVectorPairData L J E A ⊤)
include P
theorem gen (W : Submodule ℂ (complex_coordinate_condition n ℂ)) (a : Lie.Sub L W) (b : ∀ (σ : ℂ ≃+* ℂ) i, σ ∘ P.e i ∈ W) (x) : x ∈ W :=
  P.gen.2 ⟨a, b⟩ (mem_rat_span_iff_forall_linear.2 fun _ => trivial)
theorem block_matrix_complexity_bound (cm : complex_matrix_function_condition E) (i) : P.c i ∈ E := by
  obtain ⟨k, a⟩ := Function.ne_iff.1 (P.mem i).1
  have b : star (P.e i k) = P.c i * P.f i k := congrFun (P.mem i).2.2 k
  rw [eq_div_of_mul_eq (right_ne_zero_of_mul (b ▸ star_ne_zero.2 a)) b.symm]
  exact div_mem (cm.2.2 starRingAut _ ((P.mem i).2.1 k).1).1 ((P.mem i).2.1 k).2
theorem matrix_transform_bound_mono_1 (cm : complex_matrix_function_condition E) (σ : ℂ ≃+* ℂ) (i) : star (σ ∘ P.e i) = σ (P.c i) • σ ∘ P.f i := by
  rw [← comp_smul_1, ← (P.mem i).2.2]
  exact funext fun k => (cm.2.2 σ _ ((P.mem i).2.1 k).1).2.symm
theorem partial_derivative_relations (cm : complex_matrix_function_condition E) (σ : ℂ ≃+* ℂ) : (∀ i, σ (P.c i) ≠ 0 ∧ star (σ (P.c i)) = σ (P.c i) ∧
    conjugate_linear_map L (σ ∘ P.f i) = (σ (P.c i))⁻¹ • σ ∘ P.e i) ∧ Bou_100 (L := G L) A (fun i => σ ∘ P.e i) fun i => σ ∘ P.f i :=
  logarithmic_size_estimate (conjugate_linear_map L) iterated_ratio_analytic_criterion ring_map_involutive (matrix_transform_bound_mono_1 P cm σ) P.operator_relations_of_anticommutation.1.two (U.ModularBranchData.eval_ne_zero_iff_eventually P σ) (fun i j => by
    have := congrArg (σ ∘ ·) (P.rel i j).1
    simp only [exists_integral_commutator_expansion, map_ad_mul_vec] at this
    exact this.trans (funext fun k => map_zsmul σ _ _)) fun i j d =>
    (map_ad_mul_vec σ _ _).symm.trans ((congrArg (σ ∘ ·) ((P.rel i j).2 d)).trans (dependent_of_analytic_membership σ))
theorem weighted_product_bound (cm : complex_matrix_function_condition E) (σ : ℂ ≃+* ℂ) (i) : ad L ℂ (block_mem_lie_algebra_iff J) *ᵥ σ ∘ P.f i = -(I * P.μ σ i) • σ ∘ P.f i :=
  lie_bracket_star_eigenvector (conjugate_linear_map L) iterated_ratio_analytic_criterion (matrix_transform_bound_mono_1 P cm σ) (partial_derivative_relations P cm σ).1 (star_complexification_real J) (by simp) (P.con_105 σ i)
variable (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (cm : complex_matrix_function_condition E)
include blo_104 cm
theorem top (x : G L) : ∃ y ∈ map_aeval_eq_zero_of_ker_le (L := G L) P.e P.f, x - y ∈ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (L := G L) P.e P.f := by
  have : LieAlgebra.IsKilling ℂ (G L) := integral_system_member_spec L ℂ blo_104
  have k := P.eval_eq_zero_of_mapped_theta_vanishing (map_aeval_eq_zero_of_ker_le (L := G L) P.e P.f).toSubmodule (fun x a y b => LieSubalgebra.lie_mem (L := G L) _ a b) (e721402 (L := G L))
  refine polynomial_reduction_of_local_bounds (L := G L) (gen P (map_aeval_eq_zero_of_ker_le (L := G L) P.e P.f).normalizer.toSubmodule (fun x a y b => LieSubalgebra.lie_mem (L := G L) _ a b) fun σ i =>
    isi_100 (L := G L) fun j => ⟨k σ i j, ?_⟩) x
  have s := (partial_derivative_relations P cm (RingEquiv.refl ℂ)).1
  have := standard_part_mem_chart (conjugate_linear_map L) iterated_ratio_analytic_criterion (fun i => (P.mem i).2.2) s (k (σ.trans starRingAut) i j)
  replace this : ad L ℂ (star (star (σ ∘ P.e i))) *ᵥ star (P.e j) ∈ (map_aeval_eq_zero_of_ker_le (L := G L) P.e P.f).toSubmodule := (iterated_ratio_analytic_criterion _ _ ▸ this :)
  rw [star_star, (P.mem j).2.2, mulVec_smul] at this
  exact (Submodule.smul_mem_iff _ (s j).1).1 this
theorem exists_combined_theta_data (σ : ℂ ≃+* ℂ) (i) : 0 < (-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i := by
  have q : (-(scaled_mul_mem_filtration L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).map ofReal = -(scaled_mul_mem_filtration L ℂ * (1 + (2 : ℂ) • ad L ℂ (block_mem_lie_algebra_iff J) ^ 2)) := by
    rw [complex_filtration_equals_real_image, ad_complexification, two_smul, two_smul]
    change ofRealHom.mapMatrix _ = -(ofRealHom.mapMatrix _ * (1 + (ofRealHom.mapMatrix _ ^ 2 + ofRealHom.mapMatrix _ ^ 2)))
    simp only [map_neg, map_mul, map_add, map_one, map_pow]
  have a := root_weight_of_positive_form (conjugate_linear_map L) iterated_ratio_analytic_criterion (matrix_transform_bound_mono_1 P cm σ) (partial_derivative_relations P cm σ).1 (partial_derivative_relations P cm σ).2 P.operator_relations_of_anticommutation.1.two (U.ModularBranchData.eval_ne_zero_iff_eventually P σ) (star_complexification_real J) (killingForm ℂ (G L))
    (LieModule.traceForm_apply_lie_apply ℂ _ _) (fun (y : complex_coordinate_condition n ℂ) d => by
      have := (q ▸ constant_coeff_pos_of_quadratic blo_104.2).dotProduct_mulVec_pos d
      rw [neg_mulVec, dotProduct_neg, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec] at this
      exact this.trans_eq (congrArg _ (lie_coordinate_identity L ℂ _ _).symm)) (P.con_105 σ i)
  have b := congrArg (· *ᵥ σ ∘ P.e i) (ad_cube_eq_neg blo_104)
  simp only [pow_three, ← mulVec_mulVec, show ad L ℂ (block_mem_lie_algebra_iff J) *ᵥ _ = _ from P.con_105 σ i, mulVec_smul, neg_mulVec, smul_smul,
    ← neg_smul] at b
  have d : ((P.μ σ i * ((P.μ σ i - 1) * (P.μ σ i + 1)) : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination I * smul_left_injective ℂ (U.ModularBranchData.eval_ne_zero_iff_eventually P σ i) b - ((P.μ σ i : ℂ) ^ 3 * (I * I - 1) + P.μ σ i) * I_mul_I
  have := (pos_iff.1 a).1
  simp only [Int.cast_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at d
  rcases d with d | d | d <;> rw [d] at this ⊢ <;> norm_num at this ⊢ <;> simpa using this
end ModularBranchData

theorem representation_entries_mem_subfield {κ : Type} [Fintype κ] {e f : Fin r → complex_coordinate_condition n ℂ} (ρ : complex_coordinate_condition n ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (m : ∀ i, (∀ k, e i k ∈ E ∧ f i k ∈ E) ∧ (∀ p q, ρ (e i) p q ∈ E) ∧ ∀ p q, ρ (f i) p q ∈ E)
    (z : ∀ x, (∀ i, ad L ℂ x *ᵥ e i = 0 ∧ ad L ℂ x *ᵥ f i = 0) → ρ x = 0)
    (top : ∀ x : G L, ∃ y ∈ map_aeval_eq_zero_of_ker_le (L := G L) e f, x - y ∈ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (L := G L) e f) (l p q) : ρ (Pi.single l 1) p q ∈ E := by
  let W : Submodule ℂ (complex_coordinate_condition n ℂ) := ⟨⟨⟨{x | ∀ φ : ℂ →ₗ[E] ℂ, ρ (φ ∘ x) = (ρ x).map φ}, fun {x y} u v φ => by
    rw [map_add, Matrix.map_add _ φ.map_add, ← u, ← v, ← map_add]; exact congrArg ρ (funext fun k => φ.map_add _ _)⟩, fun φ => by
    rw [map_zero, Matrix.map_zero _ φ.map_zero, ← ρ.map_zero]; exact congrArg ρ (funext fun k => φ.map_zero)⟩, fun c x u φ => by
    rw [map_smul]; exact u (φ ∘ₗ LinearMap.mul E ℂ c)⟩
  have k : ∀ y : complex_coordinate_condition n ℂ, (∀ k, y k ∈ E) → (∀ p q, ρ y p q ∈ E) → y ∈ W ∧ ∀ x ∈ W, ad L ℂ y *ᵥ x ∈ W := fun y b c => by
    have u : ∀ φ : ℂ →ₗ[E] ℂ, ∀ v ∈ E, φ v = φ 1 * v := fun φ v m => by
      simpa [mul_comm] using map_sum_mul_of_mem_subfield φ (κ := Unit) (fun _ => m) 1
    refine ⟨fun φ => ((congrArg ρ (funext fun k => u φ _ (b k))).trans (ρ.map_smul (φ 1) y)).trans
      (Matrix.ext fun p q => (u φ _ (c p q)).symm), fun x m φ => ?_⟩
    rw [linear_map_ad_mul_vec φ b, lie, m, lie]
    ext p q
    simp only [Matrix.sub_apply, map_apply, map_sub, mul_apply, mul_comm (ρ x _ _), mul_comm (φ _), map_sum_mul_of_mem_subfield φ (c p),
      map_sum_mul_of_mem_subfield φ fun k => c k q]
  have shifted_commutator_sandwich_eq_zero := fun i => k _ (fun l => ((m i).1 l).1) (m i).2.1
  have mul_106 := fun i => k _ (fun l => ((m i).1 l).2) (m i).2.2
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap E ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have := all (L := G L) top W (fun (x : complex_coordinate_condition n ℂ) a φ => by
    have u : ∀ y : complex_coordinate_condition n ℂ, (∀ k, y k ∈ E) → ad L ℂ x *ᵥ y = 0 → ad L ℂ (φ ∘ x) *ᵥ y = 0 := fun y b c => by
      rw [ad_mul_vec_eq_neg_swap, neg_eq_zero] at c ⊢
      rw [← linear_map_ad_mul_vec φ b, c]; exact funext fun _ => φ.map_zero
    rw [z x a, Matrix.map_zero _ φ.map_zero]
    exact z _ fun i => ⟨u _ (fun l => ((m i).1 l).1) (a i).1, u _ (fun l => ((m i).1 l).2) (a i).2⟩)
    (fun i => ⟨(shifted_commutator_sandwich_eq_zero i).1, (mul_106 i).1⟩) (fun i x a => ⟨(shifted_commutator_sandwich_eq_zero i).2 x a, (mul_106 i).2 x a⟩) (Pi.single l 1 : complex_coordinate_condition n ℂ) (Algebra.linearMap E ℂ ∘ₗ φ)
  have bracket_quadratic_form_le : (Algebra.linearMap E ℂ ∘ₗ φ) ∘ (Pi.single l 1 : complex_coordinate_condition n ℂ) = (Pi.single l 1 : complex_coordinate_condition n ℂ) := funext fun j => by
    rw [Function.comp, Pi.single_apply]; split_ifs
    exacts [congrArg Subtype.val (LinearMap.congr_fun hφ 1), map_zero _]
  exact Set.mem_of_eq_of_mem (congrFun₂ ((congrArg ρ bracket_quadratic_form_le).symm.trans this) p q) (φ _).2

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem rep (P : ComplexVectorPairData L J E A ⊤) (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (cm : complex_matrix_function_condition E) (norm_bound_operator_action : Ab A (Set.range P.μ)) :
    ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ Nonempty (SubmoduleLimitModel L J E s) := by
  have : LieAlgebra.IsKilling ℂ (G L) := integral_system_member_spec L ℂ blo_104
  obtain ⟨ϖ, ⟨wei_121, w⟩, exists_ring_maps_with_nilpotent_images⟩ := norm_bound_operator_action
  have d := det_ne_zero_of_anticommutation P.operator_relations_of_anticommutation.1
  have t := P.operator_relations_of_anticommutation.1.two
  obtain ⟨s, a, cusp_norm_bounds, norm_sq_mul_pow_le_sum_of_squares⟩ := exists_stable_bounded_residue_set d w
  have r' := affine_embedding_transpose_correspondence t P.operator_relations_of_anticommutation.1.neg cusp_norm_bounds norm_sq_mul_pow_le_sum_of_squares
  have top := ModularBranchData.top P blo_104 cm
  obtain ⟨sf, partial_derivative_relations⟩ : _ ∧ Bou_100 (L := G L) A P.e P.f := ModularBranchData.partial_derivative_relations P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ, lie, val, z⟩ := partial_derivative_relations.correspondence_of_adjoint_family d t ne r' affine_embedding_adjoint_eq_transpose top
  have o := (a 0).2 .z
  have ne' : ∀ i, AffineLieEmbedding s i ≠ 0 := fun i => (P.operator_relations_of_anticommutation.1.con {i | AffineLieEmbedding s i ≠ 0} ((Function.ne_iff.1 wei_121).imp fun i b q => b (by
      simpa [q] using (congrFun₂ (lie_bracket_transpose_eq_diagonal t cusp_norm_bounds norm_sq_mul_pow_le_sum_of_squares i) ⟨0, o⟩ ⟨0, o⟩).symm)) fun i b j c q => b (by
      have := r'.he i j
      rw [q, zero_lie, zero_lie, ← Int.cast_smul_eq_zsmul ℂ] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 c))).ge trivial
  have analytic_condition_on_extension : ∀ i p q, AffineLieEmbedding s i p q ∈ E := fun i p q => by rw [AffineLieEmbedding, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  refine ⟨s, ⟨0, o⟩, ⟨⟨ρ, _, lie, separable_extension_valuation_aux (L := G L) top lie val z, representation_entries_mem_subfield ρ lie (fun i => ⟨(P.mem i).2.1, fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).1 p q) (analytic_condition_on_extension i p q), fun p q => 
    Set.mem_of_eq_of_mem (congrFun₂ (val i).2 p q) (analytic_condition_on_extension i q p)⟩) z top, fun p => ⟨prod_mem fun i _ => zpow_mem
    (inv_mem (neg_mem (ModularBranchData.block_matrix_complexity_bound P cm i))) _, ?_⟩, ad_kernel_stable (conjugate_linear_map L) iterated_ratio_analytic_criterion ring_map_involutive (fun i => (P.mem i).2.2) top lie val z sf,
    fun x b => eq_zero_of_ad_eq_zero blo_104 (ext_of_mulVec_single fun l => (ModularBranchData.gen P (LinearMap.ker (ad L ℂ x).mulVecLin) (fun x u y v => ?_)
      (fun σ i => ?_) _).trans (zero_mulVec _).symm), fun σ => ?_⟩⟩⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [exists_integral_commutator_expansion, exists_section_derivative_matrix, u, v, ad_zero_2, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : complex_coordinate_condition n ℂ) := congrArg (fun w : complex_coordinate_condition n ℂ => σ ∘ w)
      (local_bound_matrix_image (L := G L) top lie val partial_derivative_relations r' d t ne ne' (b σ.symm) i).1
    rwa [map_ad_mul_vec, comp_symm_comp, dependent_of_analytic_membership] at this
  obtain ⟨q, hq⟩ := exists_rational_shift_diagonal (L := G L) (x := σ.symm ∘ block_mem_lie_algebra_iff J) lie val z partial_derivative_relations d (lie_bracket_transpose_eq_diagonal t cusp_norm_bounds norm_sq_mul_pow_le_sum_of_squares) (γ := σ.symm I) (μ := P.μ σ) fun i =>
    ⟨(ad_eigenvector_aut_symm (P.con_105 σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (ad_eigenvector_aut_symm (ModularBranchData.weighted_product_bound P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  obtain ⟨j, hj⟩ := exists_two_consecutive_values (ν := fun m : s => m.1 ⬝ᵥ P.μ σ) fun m m' =>
    (sub_dotProduct _ _ _).symm.trans_le (exists_ring_maps_with_nilpotent_images _ ⟨σ, rfl⟩ _ _ ((a _).1 m.2) ((a _).1 m'.2))
  refine ⟨2 * q - 2 * j - 1, (-1) ^ j, fun m => 2 * j + 1 - 2 * (m.1 ⬝ᵥ P.μ σ : ℤ), zpow_ne_zero _ (by norm_num), fun m => ?_, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ m.1 i := Finset.prod_pos fun i _ => zpow_pos (ModularBranchData.exists_combined_theta_data P blo_104 cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ m.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ m.1 i : ℝ) := by
      push_cast
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, conj_eq_iff_re.1 ((ModularBranchData.partial_derivative_relations P cm σ).1 _).2.1]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, prod_neg_one_zpow, mul_comm (P.μ σ _)] at u
    rw [v, ofReal_re]
    rcases hj m with g | g <;> rw [show ∑ i, _ = _ from g] at u <;> simp only [g]
    · exact ⟨.inl (by ring), u.trans_eq (by ring)⟩
    · exact ⟨.inr (by push_cast; ring), u.trans_eq (by rw [zpow_add_one₀ (by norm_num)]; push_cast; ring)⟩
  · refine (congrArg (fun M : Matrix s s ℂ => (2 : ℂ) • M.map σ) hq).trans ?_
    refine (congrArg _ (diagonal_map (map_zero σ))).trans ((diagonal_smul _ _).symm.trans (congrArg diagonal (funext fun m => ?_)))
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_ratCast, map_intCast, RingEquiv.apply_symm_apply]
    push_cast; ring
end finite_scale_index.LT.M

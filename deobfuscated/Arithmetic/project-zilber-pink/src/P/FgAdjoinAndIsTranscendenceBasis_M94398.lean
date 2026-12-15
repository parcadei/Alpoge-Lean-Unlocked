import P.ExistsUniformValuationBoundOfIsAlgebra_M86423

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.Top.U
open Matrix Complex finite_scale_index.L finite_scale_index.Lie
variable {n m r : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket m} {α : Matrix (Fin m) (Fin n) ℚ} {J : complex_coordinate_condition n ℝ} {J' : complex_coordinate_condition m ℝ} {E : BoundedLieFiltration}
  {A : Matrix (Fin r) (Fin r) ℤ} {U : RootCorootAxioms n}

theorem exists_combined_theta_data (σ : ℂ ≃+* ℂ) (v : complex_coordinate_condition n ℂ) : σ ∘ (minpoly_eq_of_monic_irreducible ℂ α *ᵥ v) = minpoly_eq_of_monic_irreducible ℂ α *ᵥ (σ ∘ v) :=
  funext fun i => by simp [minpoly_eq_of_monic_irreducible, mulVec, dotProduct]
theorem optional_place_transition (v : complex_coordinate_condition n ℂ) : star (minpoly_eq_of_monic_irreducible ℂ α *ᵥ v) = minpoly_eq_of_monic_irreducible ℂ α *ᵥ star v := funext fun i => by simp [minpoly_eq_of_monic_irreducible, mulVec, dotProduct]
theorem span_scalar_tower {R : Type} [Field R] [CharZero R] : Submodule.span R (exists_homogeneous_polynomial_over_algebra R '' (U.map α.mulVecLin : RootCorootAxioms m)) =
    (Submodule.span R (exists_homogeneous_polynomial_over_algebra R '' U)).map (minpoly_eq_of_monic_irreducible R α).mulVecLin := by
  rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  simp only [mulVecLin_apply, rat_matrix_mul_vec_scalar_extension]
theorem exists_vector_pair_of_map (P : ComplexVectorPairData L J E A U) (h : rectangular_matrix_condition L L' α) (blo_104 : exists_positive_trace_ratio α * ad L ℝ J = ad L' ℝ J' * exists_positive_trace_ratio α) (ne : ∀ i, minpoly_eq_of_monic_irreducible ℂ α *ᵥ P.e i ≠ 0)
    {U' : RootCorootAxioms m} (e : U.map α.mulVecLin = U') : ∃ P' : ComplexVectorPairData L' J' E A U', P'.μ = P.μ ∧ (P.Full_1 → P'.Full_1) := by
  subst e
  have b : ∀ x y, exists_integral_commutator_expansion L' ℂ (minpoly_eq_of_monic_irreducible ℂ α *ᵥ x) (minpoly_eq_of_monic_irreducible ℂ α *ᵥ y) = minpoly_eq_of_monic_irreducible ℂ α *ᵥ exists_integral_commutator_expansion L ℂ x y := fun x y => ((h.derivation_valuation_bound_mono ℂ).exists_integral_commutator_expansion x y).symm
  have j : ∀ y, exists_integral_commutator_expansion L' ℂ (block_mem_lie_algebra_iff J') (minpoly_eq_of_monic_irreducible ℂ α *ᵥ y) = minpoly_eq_of_monic_irreducible ℂ α *ᵥ exists_integral_commutator_expansion L ℂ (block_mem_lie_algebra_iff J) y := fun y => by
    have q : minpoly_eq_of_monic_irreducible ℂ α = (exists_positive_trace_ratio α).map ofRealHom := Matrix.ext fun _ _ => by simp [minpoly_eq_of_monic_irreducible, exists_positive_trace_ratio]
    have := congrArg (fun M => M.map ofRealHom) blo_104
    simp only [Matrix.map_mul, ← q] at this
    rw [exists_integral_commutator_expansion, exists_integral_commutator_expansion, mulVec_mulVec, mulVec_mulVec, ad_complexification, ad_complexification]
    exact congrArg (· *ᵥ y) this.symm
  have i : ∀ v : complex_coordinate_condition n ℂ, (∀ k, v k ∈ E) → ∀ k, (minpoly_eq_of_monic_irreducible ℂ α *ᵥ v) k ∈ E := fun v a k =>
    show ∑ l, (α k l : ℂ) * v l ∈ E from sum_mem fun l _ => mul_mem (SubfieldClass.ratCast_mem E _) (a l)
  have c : ∀ W, Lie.Sub L' W → Lie.Sub L (W.comap (minpoly_eq_of_monic_irreducible ℂ α).mulVecLin) := fun W a x u y v =>
    (congrArg (· ∈ W) (b x y)).mp (a _ u _ v)
  refine ⟨⟨fun i => minpoly_eq_of_monic_irreducible ℂ α *ᵥ P.e i, fun i => minpoly_eq_of_monic_irreducible ℂ α *ᵥ P.f i, P.c, P.μ, P.operator_relations_of_anticommutation, fun k => ⟨ne k, fun l =>
    ⟨i _ (fun l => ((P.mem k).2.1 l).1) l, i _ (fun l => ((P.mem k).2.1 l).2) l⟩, ?_⟩, fun k l => ⟨?_, fun d => ?_⟩,
    fun σ k => ?_, fun σ k l => ?_, ?_, fun W a u σ k l => ?_⟩, rfl, fun F σ => (F σ).imp_right fun a k l => ?_⟩
  · rw [optional_place_transition, (P.mem k).2.2, mulVec_smul]
  · rw [b, b, (P.rel k l).1, mulVec_smul]
  · rw [b, (P.rel k l).2 d, mulVec_zero]
  · rw [exists_combined_theta_data, j, P.con_105, mulVec_smul]
  · rw [b, b, exists_combined_theta_data, b, P.tor, mulVec_zero]
  · refine (congrArg (IsLeast _) (span_scalar_tower (R := ℂ))).mpr ⟨⟨?_, fun σ k => ⟨_, P.gen.1.2 σ k, (exists_combined_theta_data σ _).symm⟩⟩, fun W a =>
      Submodule.map_le_iff_le_comap.2 (P.gen.2 ⟨c W a.1, fun σ k => (congrArg (· ∈ W) (exists_combined_theta_data σ _)).mp (a.2 σ k)⟩)⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, P.gen.1.1 x u y v, (b x y).symm⟩
  · rw [exists_combined_theta_data, b]
    exact P.eval_eq_zero_of_mapped_theta_vanishing _ (c W a) u σ k l
  · simp only [exists_combined_theta_data, b, a k l, mulVec_zero, and_self]

namespace ModularBranchData
variable (P : ComplexVectorPairData L J E A U)
include P
theorem fg_adjoin_and_is_transcendence_basis : ∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U := fun x a y b => by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have := P.gen.1.1 (exists_homogeneous_polynomial_over_algebra ℂ x) (Submodule.subset_span ⟨x, a, rfl⟩) (exists_homogeneous_polynomial_over_algebra ℂ y) (Submodule.subset_span ⟨y, b, rfl⟩)
  rw [exists_integral_commutator_expansion, ad_base_change_1, rat_matrix_mul_vec_scalar_extension] at this
  exact (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun e _)).mp (mem_rat_span_iff_forall_linear.1 this φ)
theorem exists_base_coordinates_of_galois_stable_line {β : transform_compatible n ℚ} (h : ∀ x ∈ U, β *ᵥ x = x) (i : Fin r) : minpoly_eq_of_monic_irreducible ℂ β *ᵥ P.e i = P.e i :=
  Submodule.span_le (p := LinearMap.eqLocus (minpoly_eq_of_monic_irreducible ℂ β).mulVecLin LinearMap.id).2
    (by rintro _ ⟨x, a, rfl⟩; exact (rat_matrix_mul_vec_scalar_extension β x).trans (congrArg _ (h x a))) (P.gen.1.2 (RingEquiv.refl ℂ) i)
theorem eval_ne_zero_iff_eventually (σ : ℂ ≃+* ℂ) (i : Fin r) : σ ∘ P.e i ≠ 0 := fun h =>
  (P.mem i).1 (funext fun k => σ.map_eq_zero_iff.1 (congrFun h k))
theorem conj (σ σ' : ℂ ≃+* ℂ) (h : ∀ a ∈ E, σ' a = star (σ a)) : P.μ σ' = -P.μ σ := funext fun i => by
  have e : σ' ∘ P.e i = star (σ ∘ P.e i) := funext fun k => h _ ((P.mem i).2.1 k).1
  have s : exists_integral_commutator_expansion L ℂ (block_mem_lie_algebra_iff J) (star (σ ∘ P.e i)) = star (exists_integral_commutator_expansion L ℂ (block_mem_lie_algebra_iff J) (σ ∘ P.e i)) := funext fun k => by
    simp [exists_integral_commutator_expansion, ad_complexification, mulVec, dotProduct]
  rw [P.con_105, star_smul, ← e, P.con_105] at s
  have := smul_left_injective ℂ (eval_ne_zero_iff_eventually P σ' i) s
  have t : I * (P.μ σ' i : ℂ) = I * ((-P.μ σ i : ℤ) : ℂ) := by simpa using this
  exact Int.cast_injective (mul_left_cancel₀ I_ne_zero t)
end ModularBranchData
theorem exists_nonzero_weight_of_nonzero_ideal (P : ComplexVectorPairData L J E A ⊤) (a : J ∈ homogeneous_system_of_integral_extension L) (b : J ≠ 0) : ∃ σ, P.μ σ ≠ 0 := not_forall.1 fun h => b (by
  have : _ ≤ LinearMap.ker (ad L ℂ (block_mem_lie_algebra_iff J)).mulVecLin := P.gen.2 ⟨fun x u y v => by
    rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [exists_integral_commutator_expansion, exists_section_derivative_matrix, u, v, ad_zero_2, zero_mulVec, mulVec_zero, add_zero], fun σ i => (P.con_105 σ i).trans (by simp [h])⟩
  have z : block_mem_lie_algebra_iff J = 0 := eq_zero_of_ad_eq_zero a (ext_of_mulVec_single fun i =>
    (LinearMap.mem_ker.1 (this (mem_rat_span_iff_forall_linear.2 fun _ => trivial))).trans (zero_mulVec _).symm)
  exact funext fun i => ofReal_eq_zero.1 (congrFun z i))
end finite_scale_index.Top.U

import P.TranscendenceBasisSpecializationStep_M71731
import P.ExistsSimpleLieAlgebraRealization_M66587
import P.ExistsIndependentDescent_M29557
import P.ExistsKernelVectorOrBoundedMultiplier_M24816

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace finite_scale_index.monomial_parameter_count_condition.K
open Matrix Polynomial finite_scale_index.L
open Lie (exists_integral_commutator_expansion ProductFieldAutomorphism)
open NormedSpace (exp)
open Lie Top Top.U
variable {D G H : IsHypersurfacePresentation}

theorem complex_blocks_pullback {α : Matrix (Fin G.n) (Fin D.n) ℂ} {β : Matrix (Fin D.n) (Fin G.n) ℂ} (e : β * α = 1) {x y}
    (h : ad G.L ℂ y * α = α * ad D.L ℂ x) (a : assemble_complex_blocks G.L y) : assemble_complex_blocks D.L x := by
  simpa only [← Matrix.mul_assoc, e, one_mul, assemble_complex_blocks] using congrArg (β * ·) ((pow_intertwine h 3).symm.trans ((congrArg (· * α) a).trans h))
theorem local_matrix_data_mul_vec {β : Matrix (Fin D.n) (Fin G.n) ℂ} (h : rectangular_matrix_condition G.L D.L β) {x y} (c : RationalAndLocalMatrixData (exists_integral_commutator_expansion G.L ℂ) x y) : RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) (β *ᵥ x) (β *ᵥ y) :=
  rational_local_data_map _ _ (fun _ _ => (mulVec_sub _ _ _).symm) (fun _ _ => (h.exists_integral_commutator_expansion _ _).symm) c
theorem mem_of_commutator_relation {K : Submodule ℂ (complex_coordinate_condition D.n ℂ)} (h : ∀ x, ∀ y ∈ K, exists_integral_commutator_expansion D.L ℂ x y ∈ K) {x y} (c : RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x y) (m : y ∈ K) : x ∈ K := by
  induction c with
  | refl => exact m
  | tail _ e i => exact i (e.elim (fun e => (K.sub_mem_iff_right m).1 (e ▸ h _ _ m)) fun e => (K.sub_mem_iff_left m).1 (e ▸ h _ _ m))
theorem exists_root_reflection_matrix {x e f h : complex_coordinate_condition D.n ℂ} (a : exists_integral_commutator_expansion D.L ℂ x e = e) (b : exists_integral_commutator_expansion D.L ℂ x f = -f) (c : exists_integral_commutator_expansion D.L ℂ x h = 0) (d : exists_integral_commutator_expansion D.L ℂ e f = h)
    (p : exists_integral_commutator_expansion D.L ℂ h e = 2 • e) (q : exists_integral_commutator_expansion D.L ℂ h f = -(2 • f)) : RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x (x - h) := by
  refine ((Relation.ReflTransGen.single (b := x + e) (.inl ?_)).tail (c := x - h + f) (.inr ?_)).tail (.inl ?_) <;>
    unfold exists_integral_commutator_expansion at * <;> simp only [ad_add_3, ad_sub_1, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, ad_mul_vec_self_1, ad_mul_vec_eq_neg_swap e x, ad_mul_vec_eq_neg_swap e h,
      ad_mul_vec_eq_neg_swap f x, ad_mul_vec_eq_neg_swap f h, ad_mul_vec_eq_neg_swap h x, a, b, c, d, p, q] <;> module
theorem exi_200 {c : ℂ} {x y : complex_coordinate_condition D.n ℂ} (a : assemble_complex_blocks D.L x) (z : y ≠ 0) (h : exists_integral_commutator_expansion D.L ℂ x y = c • y) : c = 0 ∨ c = 1 ∨ c = -1 := by
  have := congrArg (· *ᵥ y) a
  simp only [pow_three, ← mulVec_mulVec, show ad D.L ℂ x *ᵥ y = _ from h, mulVec_smul, smul_smul] at this
  simpa only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] using
    (by linear_combination smul_left_injective ℂ z this : c * ((c - 1) * (c + 1)) = 0)

theorem exists_universal_support_polynomial : integral_polynomial_condition_76 := fun affine_relation_arithmetic_action _ power_series_lift_comparison D E r A P n x x' a a' s => by
  obtain ⟨μ₀, u⟩ := power_series_lift_comparison r A P.operator_relations_of_anticommutation.1 n
  obtain ⟨𝔤, _, _, _, _, _, H, b, j, p, rfl, matrix_factor_eq_of_mul_eq, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, p1, p2⟩ := exists_simple_lie_algebra_realization P D.mem
  replace derivation_coordinate_eq_sum : ∀ x y, exists_integral_commutator_expansion D.L ℂ (j x) (j y) = j ⁅x, y⁆ := fun x y => (derivation_coordinate_eq_sum x y).symm
  have pr : ∀ x y, exists_integral_commutator_expansion D.L ℂ x (p *ᵥ y) = p *ᵥ exists_integral_commutator_expansion D.L ℂ x y := fun x y => by rw [exists_integral_commutator_expansion, exists_integral_commutator_expansion, mulVec_mulVec, mulVec_mulVec, (p1 x).2]
  have pl : ∀ x y, exists_integral_commutator_expansion D.L ℂ (p *ᵥ x) y = p *ᵥ exists_integral_commutator_expansion D.L ℂ x y := fun x y =>
    (ad_mul_vec_eq_neg_swap _ _).trans ((congrArg _ (pr y x)).trans (by rw [exists_integral_commutator_expansion, ad_mul_vec_eq_neg_swap, mulVec_neg, neg_neg, exists_integral_commutator_expansion]))
  have pp : ∀ x, p *ᵥ p *ᵥ x = p *ᵥ x := fun x => p2 _ (p1 x).1
  have bounded_complexity_polynomial_locus : ∀ d, (∀ i, exists_integral_commutator_expansion D.L ℂ d (P.e i) = 0 ∧ exists_integral_commutator_expansion D.L ℂ d (P.f i) = 0) ↔ p *ᵥ d = 0 := fun d => ⟨fun h => eq_zero_of_ad_eq_zero D.mem
    (ext_iff_mulVec.2 fun v => (pl d v).trans ((pr d v).symm.trans ((LT.A.valuation_mixed_terms_le (W := LinearMap.ker (ad D.L ℂ d).mulVecLin)
      (fun y k z l => (exists_section_derivative_matrix d y z).trans (by
        rw [show _ *ᵥ y = 0 from k, show ad D.L ℂ d *ᵥ z = 0 from l, ad_zero_2, zero_mulVec, mulVec_zero, add_zero])) h (p1 v).1).trans
          (zero_mulVec v).symm))), fun h i => by
    rw [← p2 _ (LT.A.basis_vector_mem i), ← p2 _ (LT.A.coordinate_mem_generated_set i), pr, pr, ← pl, ← pl, h, exists_integral_commutator_expansion, exists_integral_commutator_expansion, ad_zero_2]; simp⟩
  have he : ∀ (z : H) i, exists_integral_commutator_expansion D.L ℂ (j z) (P.e i) = b.baseSupp i z • P.e i ∧ exists_integral_commutator_expansion D.L ℂ (j z) (P.f i) = -b.baseSupp i z • P.f i :=
    fun z i => by
      rw [← (deriv_eq_sub_base_value i).1, ← (deriv_eq_sub_base_value i).2, derivation_coordinate_eq_sum, derivation_coordinate_eq_sum, neg_smul, ← map_smul, ← map_smul, b.baseSupp_apply_smul_e, b.baseSupp_apply_smul_f, map_neg,
        neg_neg]
      exact ⟨rfl, rfl⟩
  have h0 : ∀ z : H, (∀ i, b.baseSupp i z = 0) → j z = 0 := fun z h =>
    (p2 _ (tensor_valuation_bound.le ⟨z, rfl⟩)).symm.trans ((bounded_complexity_polynomial_locus _).1 fun i => by simpa [h] using he z i)
  have exists_uniformization_lattice : ∀ a : 𝔤, assemble_complex_blocks D.L (j a) → j a ≠ 0 → ∃ z : H, RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) (j a) (j z) ∧ ∀ i, b.baseSupp i z = μ₀ i := fun a g a0 => by
    let := b.isCartanSubalgebra
    have jp : ∀ (e : 𝔤) (i : ℕ) y, ad D.L ℂ (j e) ^ i *ᵥ j y = j ((LieAlgebra.ad ℂ 𝔤 e ^ i) y) := fun e i => i.rec (by simp) fun i h y => by
      rw [pow_succ, pow_succ, ← mulVec_mulVec, show _ *ᵥ j y = _ from derivation_coordinate_eq_sum e y, h]; rfl
    obtain ⟨w, tez_100, twm_100⟩ := affine_relation_arithmetic_action 𝔤 H a (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ 3 - X) quadratic_le_ack_three
      (LinearMap.ext fun y => matrix_factor_eq_of_mul_eq (by simp [← jp, show ad D.L ℂ (j a) ^ 3 = _ from g, ← derivation_coordinate_eq_sum, exists_integral_commutator_expansion])))
    have c : RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) (j a) (j (⟨_, twm_100⟩ : H)) := by
      dsimp only
      clear twm_100
      induction w with
      | nil => exact .refl
      | cons e w i =>
        replace i := i fun e m => tez_100 e (.tail _ m)
        refine i.trans ((congrArg _ ?_).mp (local_data_exp_ad (exists_equal_ad_square_trace i g).1 (j e)))
        rw [has_deriv_at_matrix_exp_pairing (N := Module.finrank ℂ 𝔤) (by
          rw [jp, ← aeval_X_pow (R := ℂ), ← (tez_100 e (.head _)).charpoly_eq_X_pow_finrank, LinearMap.aeval_self_charpoly]; simp)]
        simp [jp]
    generalize (⟨_, twm_100⟩ : H) = z at c
    choose μ m using fun i => show ∃ k : ℤ, b.baseSupp i z = k from (exi_200 (exists_equal_ad_square_trace c g).1 (P.mem i).1 (he z i).1).elim
      (⟨0, by simpa using ·⟩) (·.elim (⟨1, by simpa using ·⟩) (⟨-1, by simpa using ·⟩))
    obtain ⟨s, o, rfl⟩ := u μ (fun v r => by
      obtain ⟨y, frame_residual, e⟩ := LT.exists_nonzero_weight_vector b id r
      have := exi_200 (exists_equal_ad_square_trace c g).1 ((map_ne_zero_iff j matrix_factor_eq_of_mul_eq).2 frame_residual) ((derivation_coordinate_eq_sum _ _).trans ((congrArg j (e z)).trans (map_smul _ _ _)))
      rw [show ∑ k, v k * b.baseSupp (id k) z = (v ⬝ᵥ μ : ℤ) by simp [m, dotProduct]] at this
      norm_cast at this
      rcases this with e | e | e <;> simp [e]) fun e => a0 (mem_of_commutator_relation (K := ⊥) (fun x y k => by rw [show y = 0 from k]; exact mulVec_zero _)
        c (h0 z (by simp [m, e])))
    clear u
    induction o with
    | z => exact ⟨z, c, by simpa using m⟩
    | s s i _ h =>
      obtain ⟨y, c, m⟩ := h
      refine ⟨y - b.baseSupp i y • b.h' i, c.trans ?_, fun k => by
        simp [m, b.baseSupp_apply_h', vecMul_transpose, mulVec_add, sub_sub, mul_comm]⟩
      have q := he y i
      have q0 : exists_integral_commutator_expansion D.L ℂ (j y) (j (b.h i)) = 0 := (derivation_coordinate_eq_sum _ _).trans ((congrArg j (congrArg Subtype.val
        (b.isLieAbelian_cartan.trivial y (b.h' i)))).trans (map_zero j))
      have bracket_quadratic_form_le := (derivation_coordinate_eq_sum _ _).trans (congrArg j (b.sl2 i).lie_e_f)
      have definable_formula_exists_arrays := (derivation_coordinate_eq_sum _ _).trans ((congrArg j (b.sl2 i).lie_h_e_nsmul).trans (map_nsmul _ _ _))
      have eva_104 := (derivation_coordinate_eq_sum _ _).trans ((congrArg j (b.sl2 i).lie_h_f_nsmul).trans ((map_neg _ _).trans (congrArg _ (map_nsmul _ _ _))))
      simp only [deriv_eq_sub_base_value] at bracket_quadratic_form_le definable_formula_exists_arrays eva_104
      change RationalAndLocalMatrixData _ _ (j (y - _ • b.h i))
      rcases exi_200 (exists_equal_ad_square_trace c g).1 (P.mem i).1 q.1 with e | e | e <;>
        simp only [e, zero_smul, sub_zero, neg_smul, one_smul, neg_neg, map_sub, map_neg] at q ⊢
      exacts [.refl, exists_root_reflection_matrix q.1 q.2 q0 bracket_quadratic_form_le definable_formula_exists_arrays eva_104, exists_root_reflection_matrix q.2 q.1 ((mulVec_neg _ _).trans (neg_eq_zero.2 q0)) ((ad_mul_vec_eq_neg_swap _ _).trans
        (congrArg _ bracket_quadratic_form_le)) (by rw [exists_integral_commutator_expansion, ad_neg_2, neg_mulVec]; exact neg_eq_iff_eq_neg.2 eva_104) (by
          rw [exists_integral_commutator_expansion, ad_neg_2, neg_mulVec]; exact congrArg _ definable_formula_exists_arrays)]
  have one : ∀ x x', assemble_complex_blocks D.L x → assemble_complex_blocks D.L x' → (p *ᵥ x = 0 ↔ p *ᵥ x' = 0) → RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x (p *ᵥ x' + (x - p *ᵥ x)) := fun x x' a a' s => by
    have g : ∀ x, assemble_complex_blocks D.L x → ∃ y, j y = p *ᵥ x ∧ assemble_complex_blocks D.L (j y) := fun x a => (tensor_valuation_bound.ge (p1 x).1).imp fun y e => ⟨e, ext_iff_mulVec.2 fun v => by
      simpa only [e, pow_three, ← mulVec_mulVec, ← exists_integral_commutator_expansion.eq_1, pl, pr, pp] using congrArg (p *ᵥ · *ᵥ v) a⟩
    simpa only [pp, add_sub_cancel] using rational_local_data_map (B' := exists_integral_commutator_expansion D.L ℂ) (p *ᵥ · + (x - p *ᵥ x)) (p *ᵥ ·) (fun _ _ => by
      rw [add_sub_add_right_eq_sub, mulVec_sub]) (fun c d => by
        have : p *ᵥ (x - p *ᵥ x) = 0 := by rw [mulVec_sub, pp, sub_self]
        rw [exists_integral_commutator_expansion, ad_add_3, add_mulVec, mulVec_add, mulVec_add, ad_mul_vec_self_1, ad_mul_vec_eq_neg_swap (x - _)]
        have k : ∀ c, exists_integral_commutator_expansion D.L ℂ (p *ᵥ c) (x - p *ᵥ x) = 0 := fun c => by rw [pl, ← pr, this, exists_integral_commutator_expansion, mulVec_zero]
        simp only [← exists_integral_commutator_expansion.eq_1, k, pl c (p *ᵥ d), pr c d, pp, neg_zero, add_zero]) (show RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) (p *ᵥ x) (p *ᵥ x') from by
      by_cases z : p *ᵥ x = 0
      · rw [z, s.1 z]; exact .refl
      obtain ⟨⟨y, e, c⟩, y', e', c'⟩ := g x a, g x' a'
      obtain ⟨⟨w, d, f⟩, w', d', f'⟩ := exists_uniformization_lattice y c (e ▸ z), exists_uniformization_lattice y' c' (e' ▸ mt s.2 z)
      exact e ▸ e' ▸ d.trans ((sub_eq_zero.1 ((map_sub j _ _).symm.trans (h0 (w' - w) (by simp [f, f']))) :) ▸ rational_and_local_matrix_data_symm d'))
  have exists_subst_hom_preserving_constant : ∀ (σ : ℂ ≃+* ℂ) y z, exists_integral_commutator_expansion D.L ℂ (σ ∘ y) (σ ∘ z) = σ ∘ exists_integral_commutator_expansion D.L ℂ y z := fun σ y z => funext fun i => by
    simp [exists_integral_commutator_expansion, ad, mulVec, dotProduct, Matrix.sum_apply]
  have is_semisimple_ad_of_commuting : ∀ (σ : ℂ ≃+* ℂ) (y : complex_coordinate_condition D.n ℂ), σ ∘ σ.symm ∘ y = y := fun σ y => funext fun _ => σ.apply_symm_apply _
  have s0 : ∀ (σ : ℂ ≃+* ℂ) (y : complex_coordinate_condition D.n ℂ), σ ∘ y = 0 ↔ y = 0 := fun σ y => by simp [funext_iff]
  have exists_injective_matrix_extension : ∀ (σ : ℂ ≃+* ℂ) (y z : complex_coordinate_condition D.n ℂ), σ ∘ y - σ ∘ z = σ ∘ (y - z) := fun σ y z => funext fun _ => (map_sub σ _ _).symm
  have integral_and_residue_independent : ∀ (σ : ℂ ≃+* ℂ) y, assemble_complex_blocks D.L y → assemble_complex_blocks D.L (σ ∘ y) := fun σ y a => ext_iff_mulVec.2 fun v => by
    rw [← is_semisimple_ad_of_commuting σ v]
    simpa only [pow_three, ← mulVec_mulVec, ← exists_integral_commutator_expansion.eq_1, exists_subst_hom_preserving_constant] using congrArg (fun M => σ ∘ (M *ᵥ σ.symm ∘ v)) a
  have h_loc_159 : ∀ (σ : ℂ ≃+* ℂ) d, integral_matrix_candidates D.L P.e P.f σ d ↔ p *ᵥ σ.symm ∘ d = 0 := fun σ d => by
    rw [← bounded_complexity_polynomial_locus, ← congrArg (integral_matrix_candidates D.L P.e P.f σ) (is_semisimple_ad_of_commuting σ d)]; simp only [integral_matrix_candidates, exists_subst_hom_preserving_constant, s0]
  obtain ⟨y, c, homogeneous_relation_matrix⟩ := exists_maximalFor_of_wellFoundedGT (RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x) (fun y => LinearMap.ker (ad D.L ℂ (y - x')).mulVecLin)
    ⟨x, .refl⟩
  refine sub_eq_zero.1 (ad_annihilates_of_nilpotent_projection P D.mem (x := y - x') fun σ i => ?_) ▸ c
  have k := rational_local_data_map (σ.symm ∘ ·) _ (exists_injective_matrix_extension _) (exists_subst_hom_preserving_constant _) c
  have id : ∀ x, ∀ y ∈ LinearMap.ker p.mulVecLin, exists_integral_commutator_expansion D.L ℂ x y ∈ LinearMap.ker p.mulVecLin := fun x y h =>
    (pr x y).symm.trans (by rw [show p *ᵥ y = 0 from h, exists_integral_commutator_expansion, mulVec_zero])
  have c' := rational_local_data_map (σ ∘ ·) _ (exists_injective_matrix_extension _) (exists_subst_hom_preserving_constant _) (one _ _ (integral_and_residue_independent σ.symm _ (exists_equal_ad_square_trace c a).1) (integral_and_residue_independent _ _ a') (Iff.trans ⟨mem_of_commutator_relation id k,
    mem_of_commutator_relation id (rational_and_local_matrix_data_symm k)⟩ ((h_loc_159 σ x).symm.trans ((s σ).trans (h_loc_159 σ x')))))
  have e : ∀ v, ad D.L ℂ (σ ∘ (p *ᵥ σ.symm ∘ x' + (σ.symm ∘ y - p *ᵥ σ.symm ∘ y)) - x') *ᵥ σ ∘ v =
      σ ∘ (exists_integral_commutator_expansion D.L ℂ (σ.symm ∘ (y - x')) v - p *ᵥ exists_integral_commutator_expansion D.L ℂ (σ.symm ∘ (y - x')) v) := fun v => by
    rw [← pl, exists_integral_commutator_expansion, exists_integral_commutator_expansion, ← sub_mulVec, ← ad_sub_1, ← exists_integral_commutator_expansion.eq_1, ← exists_integral_commutator_expansion.eq_1, ← exists_subst_hom_preserving_constant, ← exists_injective_matrix_extension σ.symm, mulVec_sub]
    exact congrArg (exists_integral_commutator_expansion D.L ℂ · _) (funext fun i => by simp; ring)
  refine homogeneous_relation_matrix (c.trans (is_semisimple_ad_of_commuting σ y ▸ c' :)) (fun v h => ?_) ((e _).trans ((s0 _ _).2 ?_))
  · rw [← is_semisimple_ad_of_commuting σ v]
    exact (e _).trans (by rw [exists_subst_hom_preserving_constant, show exists_integral_commutator_expansion D.L ℂ _ v = 0 from h, (s0 _ _).2 rfl, mulVec_zero, sub_zero, s0])
  rw [← pr, p2 _ (LT.A.basis_vector_mem i), sub_self]

end finite_scale_index.monomial_parameter_count_condition.K

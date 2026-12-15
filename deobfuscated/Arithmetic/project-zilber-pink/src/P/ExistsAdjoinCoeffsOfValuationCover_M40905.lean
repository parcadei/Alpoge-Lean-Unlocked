import P.DifferentialIntegrality_M03930
import P.ExistsBoundedAnnihilatorOfAeval_M30289
import P.ScaledMulMemFiltration_M84421
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.Int_101
open Matrix finite_scale_index.L finite_scale_index.analytic_matrix_data.MatrixNorms finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound)

section
variable {a b c N M : ℕ} {α α' : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ}
theorem projection_denominator_iff : rational_matrix_bound_2 N α ↔ ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∀ i j, (q : ℚ) * α i j ∈ (⊥ : Subring ℚ) :=
  exists_congr fun q => and_congr_right fun q0 => and_congr_right fun _ => forall₂_congr fun i j => by
    rw [Subring.mem_bot]
    refine ⟨fun ⟨k, h⟩ => ⟨(α i j).num * k, by rw [h]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩, fun ⟨z, h⟩ => ?_⟩
    have : α i j = Rat.divInt z q := by
      rw [Rat.divInt_eq_div, h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne')]
    exact Int.natCast_dvd_natCast.1 (this ▸ Rat.den_dvd z q)
theorem matrix_condition_mono (h : rational_matrix_bound_2 N α) (l : N ≤ M) : rational_matrix_bound_2 M α := h.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩
theorem det_den_mul_1 (h : rational_matrix_bound_2 N α) (k : rational_matrix_bound_2 M β) : rational_matrix_bound_2 (N * M) (α * β) := by
  obtain ⟨q, q0, bracket_quadratic_form_le, h⟩ := projection_denominator_iff.1 h
  obtain ⟨p, p0, p1, k⟩ := projection_denominator_iff.1 k
  refine projection_denominator_iff.2 ⟨q * p, Nat.mul_pos q0 p0, Nat.mul_le_mul bracket_quadratic_form_le p1, fun i j => ?_⟩
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact sum_mem fun l _ => by rw [Nat.cast_mul, mul_mul_mul_comm]; exact mul_mem (h i l) (k l j)
theorem not_dvd_den_add_div_prime (h : rational_matrix_bound_2 N α) (k : rational_matrix_bound_2 M α') : rational_matrix_bound_2 (N * M) (α + α') := by
  obtain ⟨q, q0, bracket_quadratic_form_le, h⟩ := projection_denominator_iff.1 h
  obtain ⟨p, p0, p1, k⟩ := projection_denominator_iff.1 k
  refine projection_denominator_iff.2 ⟨q * p, Nat.mul_pos q0 p0, Nat.mul_le_mul bracket_quadratic_form_le p1, fun i j => ?_⟩
  convert add_mem (mul_mem (natCast_mem _ p) (h i j)) (mul_mem (natCast_mem _ q) (k i j)) using 1
  rw [Matrix.add_apply]; push_cast; ring
theorem aeval_mul_pow_mem_int_range (A : Matrix (Fin a) (Fin b) ℤ) : rational_matrix_bound_2 1 (A.map (Int.cast : ℤ → ℚ)) := ⟨1, one_pos, le_rfl, fun _ _ => by simp⟩
theorem rational_matrix_bound_transpose (h : rational_matrix_bound_2 N α) : rational_matrix_bound_2 N αᵀ := h.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩
theorem rational_cast_mul_vec_eq (h : rational_matrix_bound_2 N α) : ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∀ x, ∃ y, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y = (q : ℚ) • α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x := by
  obtain ⟨q, q0, bracket_quadratic_form_le, h⟩ := projection_denominator_iff.1 h
  choose A hA using fun i j => Subring.mem_bot.1 (h i j)
  exact ⟨q, q0, bracket_quadratic_form_le, fun x => ⟨of A *ᵥ x, funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct, hA, Finset.mul_sum, mul_assoc]⟩⟩
theorem translated_subobject_le (K X : ℕ) : K ≤ (X + 2) ^ K := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) K)
end
variable {D₀ D : IsHypersurfacePresentation} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ}
theorem conjugate_commutation_criterion {ω : transform_compatible D.n ℚ} (h : ω ∈ matrix_sequence_congruence D) : ind_102 D ω := fun z => (h z).symm
theorem triple_iterate_le_of_ack_bound (D : IsHypersurfacePresentation) : scaled_mul_mem_filtration D.L ℚ = (scaled_mul_mem_filtration D.L ℤ).map (Int.cast : ℤ → ℚ) := rfl
theorem gen (b : bounded_presentation_embedding D₀ D ι N X) {P : RootCorootAxioms D.n} (h : ∀ ω ∈ matrix_sequence_congruence D, ∀ x, ω *ᵥ ι *ᵥ x ∈ P) (v : complex_coordinate_condition D.n ℚ) : v ∈ P :=
  (b.2.2.2.2.2.trans (Submodule.span_le.2 (by rintro _ ⟨ω, x, w, rfl⟩; exact h ω w x))) trivial
theorem lift_unique_of_jacobian (b : bounded_presentation_embedding D₀ D ι N X) {s t : transform_compatible D.n ℚ} (hs : ∀ ω ∈ matrix_sequence_congruence D, ω * s = s * ω) (ht : ∀ ω ∈ matrix_sequence_congruence D, ω * t = t * ω)
    (e : s * ι = t * ι) : s = t := mulVec_injective (funext (gen b (P := LinearMap.eqLocus s.mulVecLin t.mulVecLin) fun ω w x => by
  change s *ᵥ _ = t *ᵥ _
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, ← hs ω w, ← ht ω w]
  rw [Matrix.mul_assoc, e, Matrix.mul_assoc]))
theorem ext (s₀ : valuative_differential_condition D₀) {s : transform_compatible D₀.n ℚ} (h : ∀ ω ∈ matrix_sequence_congruence D₀, ω * s = s * ω) : ∃ c : ℕ, ∀ D ι N X, bounded_presentation_embedding D₀ D ι N X →
    ∃ t, t * ι = ι * s ∧ (∀ ω ∈ matrix_sequence_congruence D, ω * t = t * ω) ∧ rational_matrix_bound_2 ((N + 2) ^ c) t := by
  let R := Algebra.adjoin ℚ (Set.range fun x => toLinAlgEquiv' (ad D₀.L ℚ x))
  haveI : Nontrivial (complex_coordinate_condition D₀.n ℚ) := by
    obtain ⟨i, -⟩ := Function.ne_iff.1 s₀.1
    haveI : Nonempty (Fin D₀.n) := ⟨i⟩
    infer_instance
  haveI : IsSimpleModule R (complex_coordinate_condition D₀.n ℚ) := 
    { eq_bot_or_eq_top := fun U => Or.imp (Submodule.restrictScalars_eq_bot_iff _ _ _).1
        (Submodule.restrictScalars_eq_top_iff _ _ _).1
        (s₀.2 (U.restrictScalars ℚ) fun x y m => U.smul_mem (⟨_, Algebra.subset_adjoin ⟨x, rfl⟩⟩ : R) m) }
  obtain ⟨⟨r, hr⟩, e⟩ := jacobson_density (R := R) ⟨s.mulVecLin.toAddHom, fun φ v => by
    have k : ∀ v, LinearMap.toMatrix' (φ.restrictScalars ℚ) *ᵥ v = φ v := fun v => LinearMap.toMatrix'_mulVec _ v
    have := h (LinearMap.toMatrix' (φ.restrictScalars ℚ)) fun z => mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, k, k]
      exact φ.map_smul (⟨_, Algebra.subset_adjoin ⟨z, rfl⟩⟩ : R) v)
    change s *ᵥ φ v = φ (s *ᵥ v)
    rw [← k, ← k, mulVec_mulVec, mulVec_mulVec, this]⟩ (Finset.univ.image fun i => Pi.single i 1)
  obtain rfl : s = toLinAlgEquiv'.symm r := Matrix.ext fun i j => by
    have := congrFun (e _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) i
    change (s *ᵥ _) i = r _ i at this
    rw [mulVec_single_one] at this
    refine this.trans (congrFun (congrArg r (funext fun k => by simp [Pi.single_apply])) i)
  clear e h
  induction hr using Algebra.adjoin_induction with
  | mem r m =>
    obtain ⟨x, rfl⟩ := m
    refine ⟨1 + ∏ k, (x k).den, fun D ι N X b => ⟨ad D.L ℚ (ι *ᵥ x), by rw [AlgEquiv.symm_apply_apply, b.2.2.1], fun ω w => w _, ?_⟩⟩
    obtain ⟨q, q0, bracket_quadratic_form_le, k⟩ := projection_denominator_iff.1 (det_den_mul_1 b.1 (β := of fun k (_ : Fin 1) => x k)
      ⟨_, Finset.prod_pos fun k _ => (x k).pos, le_rfl, fun i _ => Finset.dvd_prod_of_mem (fun k => (x k).den) (Finset.mem_univ i)⟩)
    refine projection_denominator_iff.2 ⟨q, q0, bracket_quadratic_form_le.trans (by rw [pow_add, pow_one]; exact Nat.mul_le_mul (by omega) (translated_subobject_le _ _)), fun i j => ?_⟩
    rw [ad, Matrix.sum_apply, Finset.mul_sum]
    exact sum_mem fun l _ => by
      rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc]; exact mul_mem (k l 0) (intCast_mem _ _)
  | algebraMap q => exact ⟨q.den, fun D ι N X b => ⟨q • 1, by simp [Algebra.algebraMap_eq_smul_one], fun ω _ => by simp,
      q.den, q.pos, translated_subobject_le _ _, fun i j => by rw [Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp⟩⟩
  | add r r' _ _ p q =>
    obtain ⟨⟨c, p⟩, d, q⟩ := p, q
    refine ⟨c + d, fun D ι N X b => ?_⟩
    obtain ⟨⟨t, p1, p2, projection_eq_of_bracket_eq_zero⟩, t', bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := p D ι N X b, q D ι N X b
    exact ⟨t + t', by rw [map_add, Matrix.add_mul, Matrix.mul_add, p1, bracket_quadratic_form_le], fun ω w => by rw [mul_add, add_mul, p2 ω w, definable_formula_exists_arrays ω w],
      pow_add (N + 2) c d ▸ not_dvd_den_add_div_prime projection_eq_of_bracket_eq_zero eva_104⟩
  | mul r r' _ _ p q =>
    obtain ⟨⟨c, p⟩, d, q⟩ := p, q
    refine ⟨c + d, fun D ι N X b => ?_⟩
    obtain ⟨⟨t, p1, p2, projection_eq_of_bracket_eq_zero⟩, t', bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := p D ι N X b, q D ι N X b
    exact ⟨t * t', by rw [map_mul, Matrix.mul_assoc, bracket_quadratic_form_le, ← Matrix.mul_assoc, p1, Matrix.mul_assoc],
      fun ω w => by rw [← mul_assoc, p2 ω w, mul_assoc, definable_formula_exists_arrays ω w, mul_assoc], pow_add (N + 2) c d ▸ det_den_mul_1 projection_eq_of_bracket_eq_zero eva_104⟩
theorem integral_derivative_bound_holds : integral_derivative_bound_2 := fun D₀ D ι N X t₀ s₀ _ b h => by
  choose c hc using fun i => ext s₀ (h i)
  choose t h1 h2 _ using fun i => hc i D ι N X b
  exact ⟨t, fun i => ⟨h1 i, h2 i⟩⟩
theorem commute_of_centralizer (s₀ : valuative_differential_condition D₀) (b : bounded_presentation_embedding D₀ D ι N X) {h_loc_16306 : transform_compatible D₀.n ℚ} (h : h_loc_16306 ∈ matrix_sequence_congruence D₀) : ∃ ω ∈ matrix_sequence_congruence D, ι * h_loc_16306 = ω * ι := by
  obtain ⟨c, k⟩ := ext s₀ fun ω w => (conjugate_commutation_criterion w).commute_local_parameter_pow (conjugate_commutation_criterion h)
  obtain ⟨t, h1, h2, -⟩ := k D ι N X b
  refine ⟨t, gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ t ∘ₗ matrix_to_derivation_polynomial D.L ℚ) (LinearMap.mulRight ℚ t ∘ₗ matrix_to_derivation_polynomial D.L ℚ))
    fun ω w x => ?_, h1.symm⟩
  change t * ad D.L ℚ _ = ad D.L ℚ _ * t
  rw [(conjugate_commutation_criterion w).ad, ← mul_assoc, ← h2 ω w, mul_assoc, mul_assoc]
  refine congrArg _ (lift_unique_of_jacobian b (fun ω w => by rw [← mul_assoc, h2 ω w, mul_assoc, w, mul_assoc])
    (fun ω w => by rw [← mul_assoc, w, mul_assoc, h2 ω w, mul_assoc]) ?_)
  rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h, Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, b.2.2.1]
theorem exists_adjoin_coeffs_of_valuation_cover {α : transform_compatible D.n ℚ} : α.rank = D.n ↔ IsUnit α := ⟨fun e => mulVec_surjective_iff_isUnit.1
  (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range α.mulVecLin)
    (e.trans (Module.finrank_fin_fun ℚ).symm))), fun u => (rank_of_isUnit α u).trans (Fintype.card_fin _)⟩
theorem ordered_family_iso_mul_1 {α β : transform_compatible D.n ℚ} (a : D.OrderedFamilyIso D α) (b : D.OrderedFamilyIso D β) : D.OrderedFamilyIso D (α * β) :=
  ⟨exists_adjoin_coeffs_of_valuation_cover.2 ((exists_adjoin_coeffs_of_valuation_cover.1 a.1).mul (exists_adjoin_coeffs_of_valuation_cover.1 b.1)), rfl, SurjectiveParabolicLieEndomorphism.mul a.2.2.1 b.2.2.1, fun y h =>
    ((congrArg (· *ᵥ y) (matrix_transform_mul_1 α β)).trans (mulVec_mulVec y _ _).symm).symm ▸ a.2.2.2 _ (b.2.2.2 y h)⟩
theorem ordered_iso_mul_inv {α : transform_compatible D.n ℚ} (a : D.OrderedFamilyIso D α) : α * α⁻¹ = 1 := mul_nonsing_inv α ((isUnit_iff_isUnit_det α).1 (exists_adjoin_coeffs_of_valuation_cover.1 a.1))
theorem exists_graded_family_model {α : transform_compatible D.n ℚ} (a : D.OrderedFamilyIso D α) : Is D.L D.L (exists_positive_trace_ratio α) (exists_positive_trace_ratio α⁻¹) := ⟨by rw [← matrix_transform_mul_1, ordered_iso_mul_inv a, trace_ratio_one], hom_intertwines_ad a.2.2⟩
theorem ordered_family_iso_inv {α : transform_compatible D.n ℚ} (a : D.OrderedFamilyIso D α) : D.OrderedFamilyIso D α⁻¹ := ⟨exists_adjoin_coeffs_of_valuation_cover.2 (isUnit_nonsing_inv_iff.2 (exists_adjoin_coeffs_of_valuation_cover.1 a.1)), rfl,
  SurjectiveParabolicLieEndomorphism.exi_104 a.2.2.1 (ordered_iso_mul_inv a), fun y h => by
    obtain ⟨x, m, rfl⟩ := (bijective_mul_vec_and_image_cover a).2 h
    exact ((exists_graded_family_model a).matrix_evaluations_eq_on_domain x).symm ▸ m⟩
theorem inverse_height_bound {α : transform_compatible D.n ℚ} (a : D.OrderedFamilyIso D α) (k : |(scaled_mul_mem_filtration D.L ℤ).det| ≤ X) (h : rational_matrix_bound_2 N α) : rational_matrix_bound_2 (X * N) α⁻¹ := by
  have u := killing_det_ne_zero (R := ℚ) D.mem
  have e : (scaled_mul_mem_filtration D.L ℚ).det = ((scaled_mul_mem_filtration D.L ℤ).det : ℤ) := ((Int.castRingHom ℚ).map_det _).symm
  have : rational_matrix_bound_2 X (scaled_mul_mem_filtration D.L ℚ)⁻¹ := projection_denominator_iff.2 ⟨(scaled_mul_mem_filtration D.L ℤ).det.natAbs, Int.natAbs_pos.2 fun z => u (by rw [e, z, Int.cast_zero]),
    by rwa [← Int.ofNat_le, Int.natCast_natAbs], fun i j => by
      have derivation_coordinate_eq_sum : adjugate (scaled_mul_mem_filtration D.L ℚ) i j = ((adjugate (scaled_mul_mem_filtration D.L ℤ) i j : ℤ) : ℚ) :=
        (congrFun (congrFun ((Int.castRingHom ℚ).map_adjugate (scaled_mul_mem_filtration D.L ℤ)) i) j).symm
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, ← mul_assoc, derivation_coordinate_eq_sum, Nat.cast_natAbs, Int.cast_abs, ← e]
      refine mul_mem ?_ (intCast_mem _ _)
      rcases abs_choice (scaled_mul_mem_filtration D.L ℚ).det with c | c <;> simp [c, u]⟩
  rw [inv_eq_left_inv (show (scaled_mul_mem_filtration D.L ℚ)⁻¹ * αᵀ * scaled_mul_mem_filtration D.L ℚ * α = 1 by
    rw [mul_assoc, mul_assoc, ← mul_assoc αᵀ, SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration a.2.2.1 (ordered_iso_mul_inv a), nonsing_inv_mul _ u.isUnit])]
  exact mul_one (X * N) ▸ det_den_mul_1 (det_den_mul_1 this (rational_matrix_bound_transpose h)) (aeval_mul_pow_mem_int_range (scaled_mul_mem_filtration D.L ℤ))
theorem real_coordinate_scaling {n : ℕ} (c : ℚ) (x : complex_coordinate_condition n ℚ) : cartier_operator_of_perfect_field (c • x) = (c : ℝ) • cartier_operator_of_perfect_field x := funext fun _ => Rat.cast_mul _ _
theorem quadratic_form_nonneg_of_mem {y : complex_coordinate_condition D.n ℝ} (h : y ∈ D.X) (v : complex_coordinate_condition D.n ℝ) : 0 ≤ quadratic_forms_eq_sum_embeddings D y v := (fiber_matrix_pos_def (mem_homogeneous_system_1 h)).posSemidef.dotProduct_mulVec_nonneg v
theorem wronskian_valuation_bounds_mono {T T' : ℕ} {y : complex_coordinate_condition D.n ℝ} (h : WronskianValuationBounds D T y) (l : T ≤ T') : WronskianValuationBounds D T' y :=
  ⟨h.1, fun a n => (h.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (quadratic_form_nonneg_of_mem h.1 _))⟩
theorem germ_bound_of_dvd {T T' : ℕ} {y : complex_coordinate_condition D.n ℝ} (h : GermExpressionBound D T y) (l : T ≤ T') : GermExpressionBound D T' y :=
  ⟨wronskian_valuation_bounds_mono h.1 l, h.2.1, h.2.2.imp fun _ k => ⟨k.1.trans l, k.2⟩⟩
theorem wronskian_valuation_bounds_transform {α : transform_compatible D.n ℚ} {T : ℕ} {y : complex_coordinate_condition D.n ℝ} (a : D.OrderedFamilyIso D α) (k : rational_matrix_bound_2 N α⁻¹) (h : WronskianValuationBounds D T y) :
    WronskianValuationBounds D (T * N ^ 2) (aeval_eq_zero_iff_of_prime_relation α y) := by
  obtain ⟨q, q0, bracket_quadratic_form_le, k⟩ := rational_cast_mul_vec_eq k
  refine wronskian_valuation_bounds_mono ⟨a.2.2.2 y h.1, fun x n => ?_⟩ (Nat.mul_le_mul_left T (Nat.pow_le_pow_left bracket_quadratic_form_le 2))
  obtain ⟨z, e⟩ := k x
  have e' : α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z = (q : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x := by rw [e, mulVec_smul, mulVec_mulVec, ordered_iso_mul_inv a, one_mulVec]
  have := h.2 z fun o => n (funext fun i => by simpa [o, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, q0.ne', mulVec, dotProduct] using congrFun e' i)
  change 1 ≤ T * quadratic_forms_eq_sum_embeddings D y _ at this
  rw [← (exists_graded_family_model a).quadratic_forms_eq_sum_embeddings (m' := D.mem), lifted_matrix_mul_vec, e', real_coordinate_scaling] at this
  refine this.trans_eq ?_
  simp only [quadratic_forms_eq_sum_embeddings, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [pow_two, mul_assoc, mul_assoc]
  rfl
theorem germ_expression_bound_transform {α : transform_compatible D.n ℚ} {T M : ℕ} {y : complex_coordinate_condition D.n ℝ} (a : D.OrderedFamilyIso D α) (k' : rational_matrix_bound_2 M α) (k : rational_matrix_bound_2 N α⁻¹) (h : GermExpressionBound D T y) :
    GermExpressionBound D (T * N ^ 2 * M) (aeval_eq_zero_iff_of_prime_relation α y) := by
  obtain ⟨h1, h2, T', l, U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := h
  obtain ⟨p, p0, p1, k'⟩ := rational_cast_mul_vec_eq k'
  obtain ⟨-, -, m1, dot_product_singleton_words, -⟩ := group_module_condition_2 D D α _ y a (lie_compatible_of_small_range (small_range_sequence_of_det h1.1))
  have n := (group_module_condition_2 D D α U y a (lie_compatible_of_small_range u1)).1
  refine ⟨wronskian_valuation_bounds_mono (wronskian_valuation_bounds_transform a k h1) (Nat.le_mul_of_pos_right _ (by omega)), (congrArg (D.dyadic_quadratic_valuation_bound · _) dot_product_singleton_words).trans (m1.trans h2), ?_⟩
  obtain ⟨q, q0, bracket_quadratic_form_le, k⟩ := rational_cast_mul_vec_eq k
  refine ⟨T' * q * p, Nat.mul_le_mul (Nat.mul_le_mul l (bracket_quadratic_form_le.trans (Nat.le_self_pow two_ne_zero N))) p1, U.map α.mulVecLin,
    ⟨n.1, n.2.1, map_mem_of_generators_mem α ▸ Submodule.mem_map_of_mem u1.2.2⟩, ?_, by positivity, fun x => ?_⟩
  · rintro _ ⟨x, m, rfl⟩ _ ⟨x', m', rfl⟩
    exact dot_product_singleton_words.ge ⟨_, mem_subfield_of_algebraic_sequence x m x' m', SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion a.2.2.1 x x'⟩
  obtain ⟨z, e⟩ := k x
  obtain ⟨w, tez_100, twm_100⟩ := u4 z
  obtain ⟨v, e'⟩ := k' w
  refine ⟨v, e' ▸ Submodule.smul_mem _ _ ⟨_, tez_100, rfl⟩, ?_⟩
  rintro _ ⟨u, m, rfl⟩
  have : ((T' * q * p : ℕ) : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v = (p : ℚ) • α *ᵥ ((T' : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w) := by
    rw [e', e, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_mulVec, ordered_iso_mul_inv a, one_mulVec]; push_cast; module
  rw [this, smul_dotProduct, mulVecLin_apply, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration a.2.2.1 (ordered_iso_mul_inv a), twm_100 u m, smul_zero]
theorem galois_compatibility_of_surjective_hom : differential_integrality_condition_3 := fun _ => ⟨6, fun D X _ _ k B α y T a h => by
  have i := inverse_height_bound a k h
  have l : T * (X * B) ^ 2 * B ≤ (X + B + T + 2) ^ 6 := by
    rw [show ∀ S : ℕ, S ^ 6 = S * (S * S) ^ 2 * S from fun S => by ring]
    gcongr <;> omega
  have constantZero_1 : 0 < B := h.elim fun _ k => k.1.trans_le k.2.1
  refine ⟨⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (exists_graded_family_model a).e), (exists_graded_family_model a).h⟩, a.2.2.2⟩, ordered_family_iso_inv a, matrix_condition_mono i ?_,
    fun t => wronskian_valuation_bounds_mono (wronskian_valuation_bounds_transform a i t) ((Nat.le_mul_of_pos_right _ constantZero_1).trans l), fun t => germ_bound_of_dvd (germ_expression_bound_transform a h i t) l,
    fun e j => ⟨fun t => by simpa using wronskian_valuation_bounds_transform a j t, fun t => by simpa [e] using germ_expression_bound_transform a h j t⟩⟩
  exact (Nat.mul_le_mul (by omega) (by omega)).trans ((pow_two (X + B + 2)).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩
end finite_scale_index.is_adjoint_weight_basis.Int_101

import P.EvalComplexityBound_M67650

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.Adj_101
open Matrix Polynomial
open L (SurjectiveParabolicLieEndomorphism)
open E (Equ_100)
open polynomial_differentiation_condition_1 (com_124)

theorem commute_of_idempotent_blocks {R : Type} [Ring R] {e k d : R} (a : e * k = k * e) (b : e * d = d * e) (c : k * (1 - e) = 1 - e)
    (h : e * (d * k) = e * (k * d) ∨ d * k * e = k * d * e) : d * k = k * d := by
  have p : e * (d * k) = d * k * e := by rw [← mul_assoc, b, mul_assoc, a, mul_assoc]
  have q : e * (k * d) = k * d * e := by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]
  rw [p, q, or_self] at h
  calc d * k = d * (k * (1 - e)) + d * k * e := by noncomm_ring
    _ = k * (1 - e) * d + k * (e * d) := by rw [c, h, b, mul_sub, sub_mul, b, mul_one, one_mul, mul_assoc]
    _ = k * d := by noncomm_ring
theorem inj_on_zpow_of_order_bound {u : ℂ} {c : ℕ} (u0 : u ≠ 0) (h : ∀ k, 0 < k → k ≤ 2 * c → u ^ k ≠ 1) : Set.InjOn (fun i : ℤ => u ^ i) (Set.Icc (-c) c) := by
  have p : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ j ∈ Set.Icc (-c : ℤ) c, u ^ i = u ^ j → ¬ i < j := fun i a j b e n =>
    h (j - i).toNat (by omega) (by have := a.1; have := b.2; omega) (by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ u0, e, div_self (zpow_ne_zero _ u0)])
  exact fun i a j b e => le_antisymm (not_lt.1 (p j b i a e.symm)) (not_lt.1 (p i a j b e))
theorem padic_inv_norm_le_of_dvd {l : ℕ} [Fact l.Prime] {a : ℤ} {q : ℕ} (h : a ∣ q) (q0 : 0 < q) : 0 < ‖(a : ℚ_[l])‖ ∧ ‖(a : ℚ_[l])‖⁻¹ ≤ ‖(q : ℚ_[l])‖⁻¹ := by
  obtain ⟨k, e⟩ := h
  have p : 0 < ‖(q : ℚ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 q0.ne')
  have : ‖(q : ℚ_[l])‖ ≤ ‖(a : ℚ_[l])‖ := by
    rw [← Int.cast_natCast, e, Int.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)
  exact ⟨p.trans_le this, inv_anti₀ p this⟩

variable {D D₁ : IsHypersurfacePresentation} {F : Equ_100} {ε : transform_compatible D.n ℂ} {q : ℕ} (b : Int_101 D D₁ F ε q) {l : ℕ} [Fact l.Prime] (v : PadicComplexValuation l) {a : Type}
def exists_rational_intertwiner_of_weight_vanishing (y : complex_coordinate_condition D₁.n ℚ_[l]) : complex_coordinate_condition D.n ℂ := b.J' *ᵥ (v.κ ∘ y)
def CanonicalAnticommutationRelations (A : transform_compatible D₁.n ℚ_[l]) (A₀ : transform_compatible D.n ℂ) : Prop := b.J' * A.map v.κ = A₀ * b.J'
def RationalAndLocalMatrixData (y : complex_coordinate_condition D₁.n ℚ_[l]) (y₀ : complex_coordinate_condition D.n ℂ) (F₀ : Equ_100) : Prop :=
  ∀ σ : InvariantTensorStabilizer, b.J'.map σ *ᵥ (v.κ ∘ y) = 0 ∨ ∃ ρ, v.DirectSumDecomposition ρ ∧ characters_agree_on_domain F₀ σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ y₀
variable {b v} {A B e₁ e : transform_compatible D₁.n ℚ_[l]} {A₀ B₀ e₀ : transform_compatible D.n ℂ} {x y h : complex_coordinate_condition D₁.n ℚ_[l]} {y₀ : complex_coordinate_condition D.n ℂ} {F₀ : Equ_100}
theorem CanonicalAnticommutationRelations.mul (p : CanonicalAnticommutationRelations b v A A₀) (r : CanonicalAnticommutationRelations b v B B₀) : CanonicalAnticommutationRelations b v (A * B) (A₀ * B₀) := by
  unfold CanonicalAnticommutationRelations at *; rw [local_number_field_estimate, ← Matrix.mul_assoc, p, Matrix.mul_assoc, r, Matrix.mul_assoc]
theorem CanonicalAnticommutationRelations.exi_110 (p : CanonicalAnticommutationRelations b v A A₀) (y : complex_coordinate_condition D₁.n ℚ_[l]) : exists_rational_intertwiner_of_weight_vanishing b v (A *ᵥ y) = A₀ *ᵥ exists_rational_intertwiner_of_weight_vanishing b v y := by
  unfold CanonicalAnticommutationRelations exists_rational_intertwiner_of_weight_vanishing at *; rw [aeval_preserves_congruence, mulVec_mulVec, p, mulVec_mulVec]
theorem CanonicalAnticommutationRelations.exists_universal_support_polynomial (p : CanonicalAnticommutationRelations b v A A₀) (r : CanonicalAnticommutationRelations b v A B₀) : A₀ * ε = B₀ * ε := by
  rw [← b.sec_103.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← p, ← r]
theorem anticommutation_zero : CanonicalAnticommutationRelations b v 0 0 := by unfold CanonicalAnticommutationRelations; rw [local_matrix_mul_vec_mem, Matrix.mul_zero, Matrix.zero_mul]
theorem canonical_anticommutation_relations {g : growth_subalgebra D₁.n} (h : b.bounded_lattice_pairs_of_mem g A₀) : CanonicalAnticommutationRelations b v (admissible_polynomial_family_estimate l g).1 A₀ := by unfold CanonicalAnticommutationRelations; rw [map_admissible_matrix, h.2]
theorem intertwiner_zero : exists_rational_intertwiner_of_weight_vanishing b v 0 = 0 := by unfold exists_rational_intertwiner_of_weight_vanishing; rw [torsion_valuation_of_unit_order, mulVec_zero]
theorem intertwiner_sub : exists_rational_intertwiner_of_weight_vanishing b v (x - y) = exists_rational_intertwiner_of_weight_vanishing b v x - exists_rational_intertwiner_of_weight_vanishing b v y := by unfold exists_rational_intertwiner_of_weight_vanishing; rw [comp_sub_1, mulVec_sub]
theorem RationalAndLocalMatrixData.arithmetic_function_family_of_intertwining (p : RationalAndLocalMatrixData b v y y₀ F₀) {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ r) (h : Ari_100 v.toVal r y₀) : Ari_100 (exists_homogeneous_polynomial_over_algebra l) (l ^ q.factorization l * r) y :=
  valuation_iff_arithmetic_family.1 <| arithmetic_family_of_stabilizer_bounds b tendsto_inv_pow_at_top_zero fun σ => by
    rcases p σ with e | ⟨ρ, d, -, e⟩ <;> rw [e]
    exacts [fun i => (map_zero _).trans_le tendsto_inv_pow_at_top_zero, (arithmetic_family_comp_iff d).2 h]
theorem RationalAndLocalMatrixData.conjugate_matrix_action_bound (hε : ε ∈ exists_common_valuation_denominator D.L ℂ) (p : RationalAndLocalMatrixData b v y y₀ F₀) {c : ℕ} (h : IntegralMatrixRealization D.L c y₀) : IntegralMatrixRealization D₁.L c y :=
  (integral_realization_comp_iff v.κ).1 <| integral_realization_of_conjugate_projections b hε fun σ => by
    rcases p σ with e | ⟨ρ, -, -, e⟩ <;> rw [e]
    exacts [integral_realization_zero c, (integral_realization_comp_iff ρ).2 h]
theorem rational_intertwiner_adjoint (hε : ε ∈ exists_common_valuation_denominator D.L ℂ) (y : complex_coordinate_condition D₁.n ℚ_[l]) : CanonicalAnticommutationRelations b v (ad D₁.L ℚ_[l] y) (ad D.L ℂ (exists_rational_intertwiner_of_weight_vanishing b v y)) := by
  unfold CanonicalAnticommutationRelations; rw [valuation_bound_of_canonical_data]; exact hom b hε (.refl ℂ) _
theorem intertwiner_mem_weight_space (hε : ε ∈ exists_common_valuation_denominator D.L ℂ) {i : ℤ} (m : y ∈ wt D₁.L h i) : exists_rational_intertwiner_of_weight_vanishing b v y ∈ wt D.L (exists_rational_intertwiner_of_weight_vanishing b v h) i :=
  mul_vec_mem_weight (hom b hε (.refl ℂ) _) ((mul_vec_mem_weight_space v.κ).2 m)
theorem RationalAndLocalMatrixData.exists_base_coordinates_of_galois_stable_line (p : RationalAndLocalMatrixData b v y y₀ F₀) (frame_residual : y₀ ≠ 0) (f : ∀ i j, y₀ i * y₀ j ∈ F₀) {δ : growth_subalgebra D₁.n} (u : b.bounded_lattice_pairs_of_mem δ A₀) {P : ℂ[X]}
    (e : aeval A₀ P = ad D.L ℂ y₀) {k : rational_transform_condition_1 D₁.n l} (g : k ∈ G D₁.L ℚ_[l]) (c : (admissible_polynomial_family_estimate l δ).1 * k.1 = k.1 * (admissible_polynomial_family_estimate l δ).1) : k.1 *ᵥ y = y := by
  have H (K) (g : K ∈ G D₁.L ℂ) (c : K.1 * com_124 δ.1 = com_124 δ.1 * K.1) : K.1 *ᵥ b.J *ᵥ y₀ = b.J *ᵥ y₀ := by
    refine finite_scale_index.L.ad_injective_1 D₁.mem (K.isUnit.mul_right_cancel ?_)
    rw [← (mem_weight_space_iff.1 g).1, b.sec_103.2.2.2.2.2.2, ← e, Matrix.mul_assoc b.J, ← exists_ring_maps_with_nilpotent_images u.2 P, ← Matrix.mul_assoc b.J, ← mul_assoc,
      ← (mem_weight_space_iff.1 g).2 _ b.sec_103.2.2.2.2.1, mul_assoc, exists_ring_maps_with_nilpotent_images c P, mul_assoc]
  have c' : k.1.map v.κ * com_124 δ.1 = com_124 δ.1 * k.1.map v.κ := by rw [← map_admissible_matrix (v := v), ← local_number_field_estimate, ← local_number_field_estimate, c]
  refine sub_mem_of_equal_images v.κ ?_
  rw [aeval_preserves_congruence, combine_residue_maps b (v.κ ∘ y), mulVec_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases p σ with e | ⟨ρ, -, r, e⟩ <;> rw [e]
  · rw [mulVec_zero, mulVec_zero]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 frame_residual
  have s : ρ ∘ y₀ = (σ (y₀ j) / ρ (y₀ j)) • σ ∘ y₀ := funext fun i => by
    rw [Pi.smul_apply, Function.comp_apply, Function.comp_apply, smul_eq_mul, div_mul_eq_mul_div, ← map_mul, r _ (f j i), map_mul,
      mul_div_cancel_left₀ _ ((_root_.map_ne_zero ρ).2 hj)]
  have : (k.1.map v.κ).map σ.symm *ᵥ b.J *ᵥ y₀ = b.J *ᵥ y₀ := H _ (map_mem_generated_group (σ.symm : ℂ →+* ℂ) (map_mem_generated_group v.κ g))
    (show (k.1.map v.κ).map σ.symm * _ = _ * (k.1.map v.κ).map σ.symm by rw [← complexify_map_aut σ.symm, ← local_number_field_estimate, ← local_number_field_estimate, c'])
  rw [s, mulVec_smul, mulVec_smul, ← aeval_preserves_congruence, ← exists_polynomial_period_bound σ (k.1.map v.κ), ← aeval_preserves_congruence, this]

variable (t : OrthogonalParitySystem b v e₁)
include t
theorem OrthogonalParitySystem.intertwiner_injective (p : e₁ *ᵥ x = x) (r : e₁ *ᵥ y = y) (h : exists_rational_intertwiner_of_weight_vanishing b v x = exists_rational_intertwiner_of_weight_vanishing b v y) : x = y := by rw [← p, ← r]; exact t.projection_mul_vec_eq h
theorem OrthogonalParitySystem.anticommutation_unique (p : e₁ * A = A) (r : e₁ * B = B) (h : CanonicalAnticommutationRelations b v A A₀) (h' : CanonicalAnticommutationRelations b v B B₀) (e : A₀ = B₀) : A = B := by
  rw [← p, ← r]; exact t.projection_mul_eq (h.trans (e ▸ h'.symm))
theorem OrthogonalParitySystem.exists_alg_equiv_of_fixed_values (p : e₁ *ᵥ y = y) (le : F₀ ≤ F) : RationalAndLocalMatrixData b v y (exists_rational_intertwiner_of_weight_vanishing b v y) F₀ := fun σ =>
  (t.cases p σ).imp_right fun ⟨ρ, a, c, d⟩ => ⟨ρ, a, fun z m => c z (le m), d⟩
theorem OrthogonalParitySystem.period_embedding_of_projective_criterion (p : e₁ * A = A) {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ r) (h : SeparatingLevelCoordinates v.toVal r (b.J' * A.map v.κ)) : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (l ^ q.factorization l * r) A :=
  fun i j => (t.exists_alg_equiv_of_fixed_values (y := fun i => A i j) (funext fun i => congrFun (congrFun p i) j) le_rfl).arithmetic_function_family_of_intertwining tendsto_inv_pow_at_top_zero (fun i => h i j) i
variable (hε : ε ∈ exists_common_valuation_denominator D.L ℂ)
include hε
theorem OrthogonalParitySystem.mem_weight_of_fixed_of_mem_weight {i : ℤ} (p : e₁ *ᵥ y = y) (m : exists_rational_intertwiner_of_weight_vanishing b v y ∈ wt D.L (exists_rational_intertwiner_of_weight_vanishing b v h) i) : y ∈ wt D₁.L h i :=
  mem_weight_space_iff_ad_mul_vec_eq_smul.2 <| t.intertwiner_injective (by rw [mulVec_mulVec, t.common_zero_iff_of_span_eq hε, ← mulVec_mulVec, p]) (by rw [mulVec_smul, p]) <| by
    rw [(rational_intertwiner_adjoint hε h).exi_110, mem_weight_space_iff_ad_mul_vec_eq_smul.1 m]; unfold exists_rational_intertwiner_of_weight_vanishing; rw [valuation_subring_smul, mulVec_smul, map_intCast]
theorem OrthogonalParitySystem.exists_base_coordinates_of_galois_stable_line {g : rational_transform_condition_1 D₁.n l} (m : g ∈ G D₁.L ℚ_[l]) (r : CanonicalAnticommutationRelations b v g.1 A₀) (p : e₁ *ᵥ y = y) (h : A₀ *ᵥ exists_rational_intertwiner_of_weight_vanishing b v y = exists_rational_intertwiner_of_weight_vanishing b v y) :
    g.1 *ᵥ y = y := t.intertwiner_injective (by rw [mulVec_mulVec, (mem_weight_space_iff.1 m).2 _ (t.common_zero_iff_of_span_eq hε), ← mulVec_mulVec, p]) p ((r.exi_110 y).trans h)
theorem OrthogonalParitySystem.projector_mul_stabilizer {δ : growth_subalgebra D₁.n} (u : b.bounded_lattice_pairs_of_mem δ A₀) {P : ℂ[X]} (e : aeval (ad D.L ℂ (exists_rational_intertwiner_of_weight_vanishing b v h)) P = A₀) {k : rational_transform_condition_1 D₁.n l}
    (g : k ∈ G D₁.L ℚ_[l]) (o : k.1 * (1 - e₁) = 1 - e₁) (f : k.1 *ᵥ h = h) : (admissible_polynomial_family_estimate l δ).1 * k.1 = k.1 * (admissible_polynomial_family_estimate l δ).1 := by
  refine commute_of_idempotent_blocks ((mem_weight_space_iff.1 g).2 _ (t.common_zero_iff_of_span_eq hε)) ((mem_weight_space_iff.1 (map_mem_generated_group _ u.1)).2 _ (t.common_zero_iff_of_span_eq hε)) o (.inl (t.projection_mul_eq ?_))
  have p : b.J' * com_124 δ.1 = b.J' * aeval (ad D₁.L ℂ (v.κ ∘ h)) P := by
    rw [u.2, ← e]; exact (exists_ring_maps_with_nilpotent_images (hom b hε (.refl ℂ) _) P).symm
  have r : k.1.map v.κ * ad D₁.L ℂ (v.κ ∘ h) = ad D₁.L ℂ (v.κ ∘ h) * k.1.map v.κ := by rw [← valuation_bound_of_canonical_data, ← local_number_field_estimate, ← local_number_field_estimate, (mem_weight_space_iff.1 g).1, f]
  obtain ⟨K, s⟩ : ∃ K : transform_compatible D.n ℂ, b.J' * k.1.map v.κ = K * b.J' := ⟨_, power_series_map_of_derivations b (.refl ℂ) ((mem_weight_space_iff.1 (map_mem_generated_group v.κ g)).2 _ b.sec_103.2.2.2.2.1)⟩
  rw [local_number_field_estimate, local_number_field_estimate, map_admissible_matrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p, s, Matrix.mul_assoc, Matrix.mul_assoc, p, ← exists_ring_maps_with_nilpotent_images r P,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, s]
theorem OrthogonalParitySystem.lie_projection_bound_mono {c c' : ℕ} {E E' : complex_coordinate_condition D₁.n ℚ_[l]} {P : Prop} (T : SelfAdjointLieProjection D.L c e₀ (exists_rational_intertwiner_of_weight_vanishing b v h) (exists_rational_intertwiner_of_weight_vanishing b v x) (exists_rational_intertwiner_of_weight_vanishing b v E) (exists_rational_intertwiner_of_weight_vanishing b v E') P) (le : c ≤ c')
    (r : CanonicalAnticommutationRelations b v e e₀) (eval_product_coeff_relation : ε * e₀ = e₀) (he : e₁ * e = e) (hh : e₁ *ᵥ h = h) (hx : e₁ *ᵥ x = x) (hE : e₁ *ᵥ E = E)
    (hF : e₁ *ᵥ E' = E') : SelfAdjointLieProjection D₁.L c' e h x E E' P := by
  have s1 {y} (h : e *ᵥ y = y) : e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, he]
  have exi_145 {y} (h : e *ᵥ y = y) : e₀ *ᵥ exists_rational_intertwiner_of_weight_vanishing b v y = exists_rational_intertwiner_of_weight_vanishing b v y := by rw [← r.exi_110, h]
  have up {y} (h : e₁ *ᵥ y = y) (p : e₀ *ᵥ exists_rational_intertwiner_of_weight_vanishing b v y = exists_rational_intertwiner_of_weight_vanishing b v y) : e *ᵥ y = y :=
    t.intertwiner_injective (by rw [mulVec_mulVec, he]) h ((r.exi_110 y).trans p)
  have nz {y} (h : e *ᵥ y = y) (p : exists_rational_intertwiner_of_weight_vanishing b v y = 0) : y = 0 := t.intertwiner_injective (s1 h) (mulVec_zero _) (p.trans intertwiner_zero.symm)
  have s2 (a) : e₁ * (ad D₁.L ℚ_[l] a * e) = ad D₁.L ℚ_[l] a * e := by rw [← mul_assoc, t.common_zero_iff_of_span_eq hε, mul_assoc, he]
  have mul_vec_eq_zero_of_det_ne_zero (a) : e₁ * (e * a) = e * a := by rw [← mul_assoc, he]
  have e' : e₀ * ε = e₀ := ((isUnit_iff_isUnit_det _).2 (finite_scale_index.L.killing_det_ne_zero D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← T.clear_denominators_of_polynomial_relation.2.1, mul_assoc, ← transpose_mul_eq_form_mul hε, ← mul_assoc, ← transpose_mul, eval_product_coeff_relation])
  refine ⟨⟨t.anticommutation_unique (mul_vec_eq_zero_of_det_ne_zero _) he (r.mul r) r T.clear_denominators_of_polynomial_relation.1, matrix_map_injective v.κ ?_, fun a p => ⟨t.anticommutation_unique (s2 a) (mul_vec_eq_zero_of_det_ne_zero _) ((rational_intertwiner_adjoint hε a).mul r) (r.mul (rational_intertwiner_adjoint hε a))
      (T.clear_denominators_of_polynomial_relation.2.2 _ (exi_145 p)).1, fun z => nz p ((T.clear_denominators_of_polynomial_relation.2.2 _ (exi_145 p)).2 ?_)⟩⟩, ⟨up hh T.mem.1, up hE T.mem.2.1, up hF T.mem.2.2.1,
      t.anticommutation_unique (s2 _) (mul_zero _) ((rational_intertwiner_adjoint hε _).mul r) anticommutation_zero (by rw [intertwiner_sub, r.exi_110, T.mem.2.2.2.1]),
      fun z => T.mem.2.2.2.2.1 (z ▸ intertwiner_zero), fun z => T.mem.2.2.2.2.2 (z ▸ intertwiner_zero)⟩,
    ⟨(t.exists_alg_equiv_of_fixed_values hh le_rfl).conjugate_matrix_action_bound hε (integral_matrix_realization_mono_2 T.conjugate_matrix_action_bound.1 le), (t.exists_alg_equiv_of_fixed_values hx le_rfl).conjugate_matrix_action_bound hε T.conjugate_matrix_action_bound.2.1, t.mem_weight_of_fixed_of_mem_weight hε hx T.conjugate_matrix_action_bound.2.2.1, t.mem_weight_of_fixed_of_mem_weight hε hE T.conjugate_matrix_action_bound.2.2.2.1,
      t.mem_weight_of_fixed_of_mem_weight hε hF T.conjugate_matrix_action_bound.2.2.2.2⟩, fun y i k p m m' n => T.differential_bound_of_chart_power _ i k (exi_145 p) (intertwiner_mem_weight_space hε m) (intertwiner_mem_weight_space hε m') (mt (nz p) n),
    fun n => t.mem_weight_of_fixed_of_mem_weight hε hE (T.one n), fun n => ?_⟩
  · rw [local_number_field_estimate, local_number_field_estimate, map_scaled_filtration, transpose_map]
    refine self_adjoint_of_intertwining_projections b hε fun σ => ?_
    by_cases n : power_series_evaluation_condition v F σ
    · obtain ⟨ρ, d, g⟩ := n
      exact ⟨e₀.map ρ, by rw [map_matrix_mul_compat b d g, r, local_number_field_estimate, map_eq_of_agree_on_coordinates b.rat.2.1 g], by rw [← map_scaled_filtration ρ, ← transpose_map, ← local_number_field_estimate, ← local_number_field_estimate, T.clear_denominators_of_polynomial_relation.2.1]⟩
    · exact ⟨0, by rw [t.projection_fixed_iff.1 he σ n, Matrix.zero_mul], by simp⟩
  · have := ((rational_intertwiner_adjoint hε a).mul r).exists_universal_support_polynomial (z ▸ anticommutation_zero)
    rwa [mul_assoc, e', zero_mul] at this
  · obtain ⟨a1, a2, a3, le_one_sub_inv_mul, m, iterate_two_pow_le_ack⟩ := T.two n
    exact ⟨up hx a1, t.mem_weight_of_fixed_of_mem_weight hε hE a2, t.mem_weight_of_fixed_of_mem_weight hε hF a3, t.intertwiner_injective (by rw [mulVec_mulVec, t.common_zero_iff_of_span_eq hε, ← mulVec_mulVec, hF]) hx
      (((rational_intertwiner_adjoint hε E).exi_110 E').trans le_one_sub_inv_mul), m, fun y i p w n => iterate_two_pow_le_ack _ i (exi_145 p) (intertwiner_mem_weight_space hε w) (mt (nz p) n)⟩
end finite_scale_index.finitary_prime_condition.Adj_101

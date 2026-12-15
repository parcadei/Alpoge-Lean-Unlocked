import P.PolynomialExpressionBoundMapOfMonomial_M23094
import P.ZeroFreePolydiscIffRingBifiltration_M62294

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.NumberFieldLinearAlgebra
open Matrix Finset finite_scale_index.L finite_scale_index.Top.U
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence valuative_differential_condition bounded_presentation_embedding)
open E.ArithmeticCoordinates_2 (eval_two_relation_of_algebraic_coefficients chain_matrix_conditions_iff_descends ad_rat_cast special_dimension_map_mem mul_comm_of_special_dimension homogeneous_substitution_sub)
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {ε : transform_compatible n F} {P : Matrix (Fin n) (Fin m) F}
abbrev rational_trace (F : Type) [Field F] [NumberField F] : F →ₗ[ℚ] ℚ := Algebra.trace ℚ F
theorem matrix_eq_of_trace_smul_eq {A B : Matrix (Fin n) (Fin m) F} (h : ∀ f : F, (f • A).map (rational_trace F) = (f • B).map (rational_trace F)) : A = B := Matrix.ext fun i j =>
  sub_eq_zero.1 ((traceForm_nondegenerate ℚ F).1 _ fun f => by
    rw [Algebra.traceForm_apply, mul_comm, mul_sub, map_sub, sub_eq_zero]; exact congrFun₂ (h f) i j)
variable (P) in
def CanonicalAnticommutationRelations : Subalgebra ℚ (transform_compatible n F × transform_compatible m ℚ) := ((exists_ring_maps_with_nilpotent_images P).restrictScalars ℚ).comap ((AlgHom.id ℚ _).prodMap (exists_ring_realization_of_stabilizer F))
theorem partial_derivative_relations {A B} : (A, B) ∈ CanonicalAnticommutationRelations P ↔ P * minpoly_eq_of_monic_irreducible F B = A * P := .rfl
theorem map_intertwining_relation (τ : F →+* ℝ) {A B} (h : (A, B) ∈ CanonicalAnticommutationRelations P) : P.map τ * bifiltration_and_deriv_compatibility_of_over B = A.map τ * P.map τ := by
  rw [← Matrix.map_mul, ← partial_derivative_relations.1 h, Matrix.map_mul, map_rational_matrix_eq]; rfl
variable (P) in
def exists_valuation_comparison_family (ψ : transform_compatible n ℚ) : transform_compatible m ℚ := (Pᵀ * minpoly_eq_of_monic_irreducible F ψ * P).map (rational_trace F)
theorem exists_spanning_families_of_power_bound {ψ : transform_compatible n ℚ} {A B A' B'} (h : (A, B) ∈ CanonicalAnticommutationRelations P) (h' : (A', B') ∈ CanonicalAnticommutationRelations P) (e : Aᵀ * minpoly_eq_of_monic_irreducible F ψ = minpoly_eq_of_monic_irreducible F ψ * A') :
    Bᵀ * exists_valuation_comparison_family P ψ = exists_valuation_comparison_family P ψ * B' := by
  rw [exists_valuation_comparison_family, ← map_rational_matrix_mul, ← map_mul_rational_matrix_1, Matrix.mul_assoc _ P, partial_derivative_relations.1 h', ← Matrix.mul_assoc (_ * _), Matrix.mul_assoc _ _ A', ← e, ← Matrix.mul_assoc Pᵀ,
    ← transpose_mul, ← partial_derivative_relations.1 h, transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; rfl
theorem comparison_eq_sum_congruences {κ : Type} [Fintype κ] {τ : κ → F →+* ℝ} (h : ∀ x, (rational_trace F x : ℝ) = ∑ i, τ i x) (ψ : transform_compatible n ℚ) :
    bifiltration_and_deriv_compatibility_of_over (exists_valuation_comparison_family P ψ) = ∑ i, (P.map (τ i))ᵀ * bifiltration_and_deriv_compatibility_of_over ψ * P.map (τ i) := Matrix.ext fun a b => (h _).trans (by
  rw [Matrix.sum_apply]
  exact sum_congr rfl fun i _ => by rw [show bifiltration_and_deriv_compatibility_of_over ψ = _ from (map_rational_matrix_eq (τ i) ψ).symm, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]; rfl)
variable (ε P) in
structure ScaledAdjointPair_1 : Prop where
  fix : ε * P = P
  inj : ∀ x, P *ᵥ exists_homogeneous_polynomial_over_algebra F x = 0 → x = 0
  exists_theta_mem_mul_with_smul_identity : ∀ w, ∃ x, P *ᵥ exists_homogeneous_polynomial_over_algebra F x = ε *ᵥ w
namespace ScaledAdjointPair_1
variable (h : ScaledAdjointPair_1 ε P)
include h
theorem eq_of_projected_substitution_eq {x y : complex_coordinate_condition m ℚ} (e : P *ᵥ exists_homogeneous_polynomial_over_algebra F x = P *ᵥ exists_homogeneous_polynomial_over_algebra F y) : x = y := sub_eq_zero.1 (h.inj _ (by rw [homogeneous_substitution_sub, mulVec_sub, e, sub_self]))
theorem vec_mul_injective_mul_representation {A B : Matrix (Fin m) (Fin k) ℚ} (e : P * minpoly_eq_of_monic_irreducible F A = P * minpoly_eq_of_monic_irreducible F B) : A = B :=
  ext_iff_mulVec.2 fun v => h.eq_of_projected_substitution_eq (by rw [← rat_matrix_mul_vec_scalar_extension, ← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec, mulVec_mulVec, e])
theorem exists_rational_functional_and_solution (A : Matrix (Fin n) (Fin k) F) : ∃ B : Matrix (Fin m) (Fin k) ℚ, P * minpoly_eq_of_monic_irreducible F B = ε * A := by
  choose x hx using fun j => h.exists_theta_mem_mul_with_smul_identity fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem compressed_linear_combination {A B : transform_compatible n F} (e : A * P = B * P) : A * ε = B * ε := by
  obtain ⟨C, c⟩ := h.exists_rational_functional_and_solution (1 : transform_compatible n F)
  rw [← mul_one ε, ← c, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem analytic_at_matrix_of : ε * ε = ε := (h.compressed_linear_combination (h.fix.trans (Matrix.one_mul P).symm)).trans (one_mul ε)
theorem ex {A : transform_compatible n F} (c : Commute A ε) : ∃ B, (A, B) ∈ CanonicalAnticommutationRelations P :=
  (h.exists_rational_functional_and_solution (A * P)).imp fun _ e => partial_derivative_relations.2 (e.trans (by rw [← Matrix.mul_assoc, ← c.eq, Matrix.mul_assoc, h.fix]))
variable {A A' : transform_compatible n F} {B B' : transform_compatible m ℚ}
theorem paired_splitting_comparison (a : (A, B) ∈ CanonicalAnticommutationRelations P) (b : (A', B') ∈ CanonicalAnticommutationRelations P) (e : A = A') : B = B' := h.vec_mul_injective_mul_representation ((partial_derivative_relations.1 a).trans (e ▸ (partial_derivative_relations.1 b).symm))
theorem adjoint_commutator_estimate (a : (A, B) ∈ CanonicalAnticommutationRelations P) (b : (A', B') ∈ CanonicalAnticommutationRelations P) (e : Commute A A') : B * B' = B' * B := h.paired_splitting_comparison (zero_free_polydisc_mul a b) (zero_free_polydisc_mul b a) e
theorem commute_of_projected_commutation (a : (A, B) ∈ CanonicalAnticommutationRelations P) (b : (A', B') ∈ CanonicalAnticommutationRelations P) (c : A * ε = A) (c' : Commute A' ε) (e : B * B' = B' * B) : A * A' = A' * A := by
  have := h.compressed_linear_combination ((partial_derivative_relations.1 (zero_free_polydisc_mul a b :)).symm.trans ((congrArg (P * minpoly_eq_of_monic_irreducible F ·) e).trans (partial_derivative_relations.1 (zero_free_polydisc_mul b a :))))
  rwa [mul_assoc, c'.eq, ← mul_assoc, c, mul_assoc, c] at this
theorem trdeg_of_independent_coordinate_polynomials (e : (A, B) ∈ CanonicalAnticommutationRelations P) : B.trace = rational_trace F (A * ε).trace := by
  let T : complex_coordinate_condition m ℚ →ₗ[ℚ] complex_coordinate_condition n F := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin m)
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h.inj)
  have s : ∀ x, S (P *ᵥ exists_homogeneous_polynomial_over_algebra F x) = x := LinearMap.congr_fun hS
  have : toLin' B = (S ∘ₗ ε.mulVecLin.restrictScalars ℚ) ∘ₗ (A.mulVecLin.restrictScalars ℚ ∘ₗ T) := LinearMap.ext fun x => by
    change B *ᵥ x = S (ε *ᵥ A *ᵥ P *ᵥ exists_homogeneous_polynomial_over_algebra F x)
    rw [mulVec_mulVec _ A, ← partial_derivative_relations.1 e, ← mulVec_mulVec, mulVec_mulVec _ ε, h.fix, rat_matrix_mul_vec_scalar_extension, s]
  rw [← trace_toLin'_eq, this, LinearMap.trace_comp_comm', ← E.ArithmeticCoordinates_2.trace_restrict_scalars_mul_vec]
  refine congrArg _ (LinearMap.ext fun w => ?_)
  change A *ᵥ P *ᵥ exists_homogeneous_polynomial_over_algebra F (S (ε *ᵥ w)) = (A * ε) *ᵥ w
  obtain ⟨x, hx⟩ := h.exists_theta_mem_mul_with_smul_identity w
  rw [← hx, s, hx, mulVec_mulVec]
theorem exists_dual_coordinate_expansion {ψ : transform_compatible n ℚ} (s : εᵀ * minpoly_eq_of_monic_irreducible F ψ = minpoly_eq_of_monic_irreducible F ψ * ε) {C : Matrix (Fin m) (Fin n) ℚ} {f : F} (e : P * minpoly_eq_of_monic_irreducible F C = f • ε) :
    (f • (minpoly_eq_of_monic_irreducible F ψ * P)).map (rational_trace F) = Cᵀ * exists_valuation_comparison_family P ψ := by
  rw [exists_valuation_comparison_family, ← map_rational_matrix_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show minpoly_eq_of_monic_irreducible F Cᵀ = (minpoly_eq_of_monic_irreducible F C)ᵀ from rfl, ← transpose_mul, e, transpose_smul,
    Matrix.smul_mul, Matrix.smul_mul, s, Matrix.mul_assoc, h.fix]
theorem det {ψ : transform_compatible n ℚ} (s : εᵀ * minpoly_eq_of_monic_irreducible F ψ = minpoly_eq_of_monic_irreducible F ψ * ε) (d : ψ.det ≠ 0) : (exists_valuation_comparison_family P ψ).det ≠ 0 := fun z => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  have : minpoly_eq_of_monic_irreducible F ψ * P * minpoly_eq_of_monic_irreducible F (replicateCol (Fin 1) x) = 0 := matrix_eq_of_trace_smul_eq fun f => by
    obtain ⟨C, c⟩ := h.exists_rational_functional_and_solution (f • 1 : transform_compatible n F)
    rw [← Matrix.smul_mul, map_mul_rational_matrix_1, h.exists_dual_coordinate_expansion s (c.trans (by rw [mul_smul_comm, mul_one])), Matrix.mul_assoc, ← replicateCol_mulVec, e]
    simp
  refine x0 (h.inj x (mulVec_injective_of_isUnit (((isUnit_iff_isUnit_det ψ).2 d.isUnit).map (exists_ring_realization_of_stabilizer F)) ?_))
  rw [mulVec_mulVec, mulVec_zero]
  exact funext fun i => congrFun₂ this i 0
theorem exists_prime_le_of_derivative_det_not_mem {c : transform_compatible m ℚ} (o : ∀ f : F, ∃ Ω, (f • 1, Ω) ∈ CanonicalAnticommutationRelations P ∧ c * Ω = Ω * c) : ∃ C, (C, c) ∈ CanonicalAnticommutationRelations P ∧ C * ε = C := by
  obtain ⟨C, e⟩ := h.exists_rational_functional_and_solution (1 : transform_compatible n F)
  rw [mul_one] at e
  have : ∀ w, ∃ x, P *ᵥ exists_homogeneous_polynomial_over_algebra F x = ε *ᵥ w ∧ (P * minpoly_eq_of_monic_irreducible F (c * C)) *ᵥ w = P *ᵥ exists_homogeneous_polynomial_over_algebra F (c *ᵥ x) := fun w => van_200 (W :=
    { carrier := {w | ∃ x, P *ᵥ exists_homogeneous_polynomial_over_algebra F x = ε *ᵥ w ∧ (P * minpoly_eq_of_monic_irreducible F (c * C)) *ᵥ w = P *ᵥ exists_homogeneous_polynomial_over_algebra F (c *ᵥ x)}
      add_mem' := fun ⟨x, a, b⟩ ⟨y, a', b'⟩ => ⟨x + y, by
        simp only [mulVec_add, show ∀ x y : complex_coordinate_condition m ℚ, exists_homogeneous_polynomial_over_algebra F (x + y) = exists_homogeneous_polynomial_over_algebra F x + exists_homogeneous_polynomial_over_algebra F y from fun _ _ => funext fun _ => Rat.cast_add _ _, a, b, a', b',
          and_self]⟩
      zero_mem' := ⟨0, by simp [show exists_homogeneous_polynomial_over_algebra F (0 : complex_coordinate_condition m ℚ) = 0 from funext fun _ => Rat.cast_zero]⟩
      smul_mem' := fun f w ⟨x, a, b⟩ => let ⟨Ω, u, v⟩ := o f; ⟨Ω *ᵥ x, by
        rw [mulVec_mulVec _ c, v, ← mulVec_mulVec _ Ω, mulVec_smul, mulVec_smul, ← a, b, ← rat_matrix_mul_vec_scalar_extension Ω, ← rat_matrix_mul_vec_scalar_extension Ω, mulVec_mulVec, mulVec_mulVec,
          partial_derivative_relations.1 u]
        simp [smul_mulVec]⟩ }) fun φ => ⟨C *ᵥ (φ ∘ w), by rw [← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec, e]; rfl, by
      rw [mulVec_mulVec _ c, ← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec]; rfl⟩
  have k : P * minpoly_eq_of_monic_irreducible F c = P * minpoly_eq_of_monic_irreducible F (c * C) * P := Matrix.ext fun i j => by
    obtain ⟨x, a, b⟩ := this (P *ᵥ exists_homogeneous_polynomial_over_algebra F (Pi.single j 1))
    rw [mulVec_mulVec, h.fix] at a
    rw [h.eq_of_projected_substitution_eq a, ← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec, mulVec_mulVec, E.ArithmeticCoordinates_2.substitution_single_one, mulVec_single_one, mulVec_single_one] at b
    exact (congrFun b i).symm
  exact ⟨_, partial_derivative_relations.2 k, by rw [← e, ← Matrix.mul_assoc, ← k, map_rational_matrix_mul_1, Matrix.mul_assoc]⟩
end ScaledAdjointPair_1
structure ConvexEquivariantParametrization (D₀ D : IsHypersurfacePresentation) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ω : F →+* transform_compatible D.n ℚ) (ε : transform_compatible D₀.n F) (G : Matrix (Fin D₀.n) (Fin D.n) F) :
    Prop where
  exists_common_valuation_denominator : ∀ c, c ∈ matrix_sequence_congruence D ↔ ∃ x, ω x = c
  g : ScaledAdjointPair_1 ε G
  c : ε ∈ eval_two_relation_of_algebraic_coefficients D₀.L F
  i : G * minpoly_eq_of_monic_irreducible F ι = ε
  o : ∀ f, G * minpoly_eq_of_monic_irreducible F (ω f) = f • G
  l : rectangular_matrix_condition D.L D₀.L G
variable {D₀ D : IsHypersurfacePresentation} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {ω : F →+* transform_compatible D.n ℚ}
theorem exists_convex_equivariant_parametrization (s₀ : valuative_differential_condition D₀) (b : bounded_presentation_embedding D₀ D ι N X) (h : ∀ c, c ∈ matrix_sequence_congruence D ↔ ∃ x, ω x = c) : ∃ ε G, ConvexEquivariantParametrization D₀ D ι ω ε G := by
  have c : ∀ f, ω f ∈ matrix_sequence_congruence D := fun f => (h _).2 ⟨f, rfl⟩
  have u := (killing_det_ne_zero (R := ℚ) D₀.mem).isUnit
  obtain ⟨M, hM⟩ : ∃ M, scaled_mul_mem_filtration D₀.L ℚ * M = ιᵀ * scaled_mul_mem_filtration D.L ℚ := ⟨_, mul_nonsing_inv_cancel_left _ _ u⟩
  obtain ⟨H, hH⟩ : ∃ H : Matrix _ _ F, ∀ f : F, (f • H).map (rational_trace F) = M * ω f := ⟨of fun i j =>
    ((Algebra.traceForm ℚ F).toDual (traceForm_nondegenerate ℚ F)).symm ((entryAddMonoidHom ℚ i j).comp
      ((addMonoidHomMulLeft M).comp ω.toAddMonoidHom)).toRatLinearMap, fun f => Matrix.ext fun i j =>
      (congrArg (rational_trace F) (mul_comm _ _)).trans (LinearMap.BilinForm.apply_toDual_symm_apply (hB := traceForm_nondegenerate ℚ F) _ f)⟩
  have ho : ∀ f, H * minpoly_eq_of_monic_irreducible F (ω f) = f • H := fun f => matrix_eq_of_trace_smul_eq fun g => by
    rw [← Matrix.smul_mul, map_mul_rational_matrix_1, smul_smul, hH, hH, map_mul, Matrix.mul_assoc]
  have exists_ring_maps_with_nilpotent_images : ∀ A₀ A A₀' A', ι * A₀' = A' * ι → A₀'ᵀ * scaled_mul_mem_filtration D₀.L ℚ = scaled_mul_mem_filtration D₀.L ℚ * A₀ → A'ᵀ * scaled_mul_mem_filtration D.L ℚ = scaled_mul_mem_filtration D.L ℚ * A →
      (∀ f, ω f * A = A * ω f) → H * minpoly_eq_of_monic_irreducible F A = minpoly_eq_of_monic_irreducible F A₀ * H := fun A₀ A A₀' A' e e₀ e₁ k => matrix_eq_of_trace_smul_eq fun f => by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, map_mul_rational_matrix_1, map_rational_matrix_mul, hH, Matrix.mul_assoc, k, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← nonsing_inv_mul_cancel_left _ (M * A) u, ← Matrix.mul_assoc _ M, hM, Matrix.mul_assoc ιᵀ, ← e₁, ← Matrix.mul_assoc ιᵀ, ← transpose_mul, ← e,
      transpose_mul, Matrix.mul_assoc A₀'ᵀ, ← hM, ← Matrix.mul_assoc A₀'ᵀ, e₀, Matrix.mul_assoc _ A₀, nonsing_inv_mul_cancel_left _ _ u]
  have ha : ∀ x, H * minpoly_eq_of_monic_irreducible F (ad D.L ℚ (ι *ᵥ x)) = minpoly_eq_of_monic_irreducible F (ad D₀.L ℚ x) * H := fun x => exists_ring_maps_with_nilpotent_images _ _ (-_) (-_)
    (by rw [Matrix.mul_neg, Matrix.neg_mul, b.2.2.1 x]) (by rw [transpose_neg, neg_mul, transpose_ad_mul_eq_neg_mul_ad, neg_neg])
    (by rw [transpose_neg, neg_mul, transpose_ad_mul_eq_neg_mul_ad, neg_neg]) fun f => c f _
  have hi : ∀ x, H *ᵥ exists_homogeneous_polynomial_over_algebra F x = 0 → x = 0 := fun x e => eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) (dotProduct_eq_zero _ fun v =>
    Int_101.gen b (P := LinearMap.ker (dotProductBilin ℚ ℚ (scaled_mul_mem_filtration D.L ℚ *ᵥ x))) (fun w m y => by
      obtain ⟨f, rfl⟩ := (h w).1 m
      have : (M * ω f) *ᵥ x = 0 := funext fun i => by
        simpa [← hH, mulVec, dotProduct, exists_homogeneous_polynomial_over_algebra, mul_sum, mul_comm _ ((x _ : ℚ) : F), mul_left_comm f, pm, mul_comm (x _)] using
          congrArg (fun v => rational_trace F (f * v i)) e
      refine (dotProduct_comm (scaled_mul_mem_filtration D.L ℚ *ᵥ x) _).trans ?_
      rw [ mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, transpose_mul, Matrix.mul_assoc,
        (Int_101.conjugate_commutation_criterion m).scaled_mul_mem_filtration, ← Matrix.mul_assoc, ← hM, Matrix.mul_assoc, ← mulVec_mulVec, this, mulVec_zero, dotProduct_zero]) v)
  have i0 : H * minpoly_eq_of_monic_irreducible F ι ≠ 0 := fun e => (Int_101.valuation_eq_uniformizer_pow_2 s₀).ne' (by
    rw [← b.2.1, show ι = 0 from ext_iff_mulVec.2 fun x => (hi _ (by rw [← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec, e, zero_mulVec])).trans (zero_mulVec _).symm,
      rank_zero])
  have h0 : H ≠ 0 := fun e => i0 (by rw [e, Matrix.zero_mul])
  have : ∀ a ∈ eval_two_relation_of_algebraic_coefficients D₀.L ℚ, ∃ f : F, minpoly_eq_of_monic_irreducible F a * H = f • H := fun a m => by
    obtain ⟨w, m', e⟩ := Int_101.commute_of_centralizer s₀ b (chain_matrix_conditions_iff_descends.1 m)
    obtain ⟨f, rfl⟩ := (h w).1 m'
    exact ⟨f, (exists_ring_maps_with_nilpotent_images _ _ _ _ e (Int_101.conjugate_commutation_criterion (chain_matrix_conditions_iff_descends.1 m)).scaled_mul_mem_filtration (Int_101.conjugate_commutation_criterion m').scaled_mul_mem_filtration fun g => by rw [← map_mul, mul_comm, map_mul]).symm.trans (ho f)⟩
  choose! j hj using this
  obtain ⟨ε, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := E.ArithmeticCoordinates_2.exists_idempotent_of_prime_components s₀ j (smul_left_injective F h0 ((hj 1 (one_mem _)).symm.trans (by simp [matrix_invariant_one])))
    fun a p a' q => ⟨smul_left_injective F h0 ((hj _ (add_mem p q)).symm.trans (by
      rw [matrix_realization_eq, map_add, Matrix.add_mul, ← matrix_realization_eq, ← matrix_realization_eq, hj a p, hj a' q]; exact (add_smul _ _ _).symm)),
      smul_left_injective F h0 ((hj _ (mul_mem p q)).symm.trans (by
        rw [map_rational_matrix_mul_1, Matrix.mul_assoc, hj a' q, Matrix.mul_smul, hj a p, smul_smul, mul_comm]))⟩
  have fx : ε * H = H := by
    obtain ⟨t, a, b⟩ := mem_of_linear_tests (X := ε) {
      carrier := {X | ∃ t : F, X * H = t • H ∧ X * ε = t • ε}
      add_mem' := fun ⟨t, a, b⟩ ⟨s, a', b'⟩ => ⟨t + s, by simp only [Matrix.add_mul, add_smul, a, b, a', b', and_self]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun f _ ⟨t, a, b⟩ => ⟨f * t, by simp only [Matrix.smul_mul, smul_smul, a, b, and_self]⟩ } fun φ =>
      have := chain_matrix_conditions_iff_descends.2 (map_mem_matrix_congruence φ e1); ⟨_, hj _ this, finite_prime_condition_of_max_valuation_diff _ this⟩
    rw [a, smul_left_injective F spe_100 (b.symm.trans (e2.trans (one_smul F ε).symm)), one_smul]
  have c1 : H * minpoly_eq_of_monic_irreducible F ι ∈ eval_two_relation_of_algebraic_coefficients D₀.L F := E.ArithmeticCoordinates_2.mem_of_commute_ad fun x => by
    rw [Matrix.mul_assoc, ← map_rational_matrix_mul_1, b.2.2.1, map_rational_matrix_mul_1, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  obtain ⟨t, ht⟩ := integral_polynomial_hypothesis_of_aux_conditions _ c1
  rw [mul_comm_of_special_dimension D₀.mem c1 e1, ← Matrix.mul_assoc, fx] at ht
  have t0 : t ≠ 0 := fun e => i0 (by rw [ht, e, zero_smul])
  have g1 : t⁻¹ • H * minpoly_eq_of_monic_irreducible F ι = ε := by rw [Matrix.smul_mul, ht, inv_smul_smul₀ t0]
  have g2 : ∀ f, t⁻¹ • H * minpoly_eq_of_monic_irreducible F (ω f) = f • t⁻¹ • H := fun f => by rw [Matrix.smul_mul, ho, smul_comm]
  have lift_compatibility_of_intertwining : ε * t⁻¹ • H = t⁻¹ • H := by rw [Matrix.mul_smul, fx]
  have level_subgroup_of_matrix_and_polynomial : ∀ x, t⁻¹ • H * minpoly_eq_of_monic_irreducible F (ad D.L ℚ (ι *ᵥ x)) = minpoly_eq_of_monic_irreducible F (ad D₀.L ℚ x) * t⁻¹ • H := fun x => by rw [Matrix.smul_mul, Matrix.mul_smul, ha]
  have polynomial_bound_of_joint_filtration : ∀ x, (t⁻¹ • H) *ᵥ exists_homogeneous_polynomial_over_algebra F x = 0 → x = 0 := fun x e => hi x ((smul_eq_zero.1 ((smul_mulVec _ _ _).symm.trans e)).resolve_left
    (inv_ne_zero t0))
  generalize t⁻¹ • H = G at g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration
  let W : Submodule F (complex_coordinate_condition D.n F) := LinearMap.eqLocus (mulLinearMap F G ∘ₗ matrix_to_derivation_polynomial D.L F)
    ((mulLinearMap F).flip G ∘ₗ matrix_to_derivation_polynomial D₀.L F ∘ₗ G.mulVecLin)
  refine ⟨ε, G, h, ⟨lift_compatibility_of_intertwining, polynomial_bound_of_joint_filtration, fun w => van_200 (W :=
    { carrier := {w | ∃ x, G *ᵥ exists_homogeneous_polynomial_over_algebra F x = ε *ᵥ w}
      add_mem' := fun ⟨x, a⟩ ⟨y, a'⟩ => ⟨x + y, by rw [mulVec_add, ← a, ← a', ← mulVec_add]; exact congrArg _ (funext fun _ => Rat.cast_add _ _)⟩
      zero_mem' := ⟨0, by simp [show exists_homogeneous_polynomial_over_algebra F (0 : complex_coordinate_condition D.n ℚ) = 0 from funext fun _ => Rat.cast_zero]⟩
      smul_mem' := fun f w ⟨x, a⟩ => ⟨ω f *ᵥ x, by rw [← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec, g2, smul_mulVec, a, mulVec_smul]⟩ }) fun φ =>
    ⟨ι *ᵥ (φ ∘ w), by rw [← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec, g1]; rfl⟩⟩, e1, g1, g2, fun x => van_200 (W := W) fun φ => Int_101.gen b
      (P := (W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ F).compLeft _)) (fun w m y => ?_) (φ ∘ x)⟩
  obtain ⟨f, rfl⟩ := (h w).1 m
  change G * ad D.L F (exists_homogeneous_polynomial_over_algebra F _) = ad D₀.L F (G *ᵥ exists_homogeneous_polynomial_over_algebra F _) * G
  rw [ad_base_change_1, (Int_101.conjugate_commutation_criterion m).ad, map_rational_matrix_mul_1, ← Matrix.mul_assoc, g2, Matrix.smul_mul, level_subgroup_of_matrix_and_polynomial, ← rat_matrix_mul_vec_scalar_extension, ← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec, mulVec_mulVec, g2,
    Matrix.smul_mul, g1, smul_mulVec, ad_smul_of_comm_ring, ad_rat_cast e1, chain_matrix_conditions_iff_descends.1 e1, Matrix.smul_mul, Matrix.mul_assoc, lift_compatibility_of_intertwining, ad_base_change_1]
variable {ε : transform_compatible D₀.n F} {G : Matrix (Fin D₀.n) (Fin D.n) F} (g : ConvexEquivariantParametrization D₀ D ι ω ε G)
include g
theorem ConvexEquivariantParametrization.exists_base_coordinates_of_galois_stable_line (x) : ε *ᵥ G *ᵥ x = G *ᵥ x := by rw [mulVec_mulVec, g.g.fix]
theorem ConvexEquivariantParametrization.exists_integral_adjoint_separator (f) : (f • 1, ω f) ∈ CanonicalAnticommutationRelations G := partial_derivative_relations.2 ((g.o f).trans (by simp))
theorem ConvexEquivariantParametrization.scaled_mul_mem_filtration : scaled_mul_mem_filtration D.L ℚ = exists_valuation_comparison_family G (scaled_mul_mem_filtration D₀.L ℚ) := Matrix.ext fun i j => by
  have k := fun i => (partial_derivative_relations (A := ad D₀.L F (G *ᵥ Pi.single i 1))).2 (by rw [← g.l, ← ad_base_change_1, E.ArithmeticCoordinates_2.substitution_single_one])
  have := g.g.trdeg_of_independent_coordinate_polynomials (zero_free_polydisc_mul (k i) (k j))
  rw [← dot_killing_mul_vec_eq_trace_2, mul_assoc, ← chain_matrix_conditions_iff_descends.1 g.c, ← ad_rat_cast g.c, g.exists_base_coordinates_of_galois_stable_line, ← dot_killing_mul_vec_eq_trace_2, ← vecMul_transpose G (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec] at this
  rw [exists_valuation_comparison_family, show minpoly_eq_of_monic_irreducible F (finite_scale_index.scaled_mul_mem_filtration D₀.L ℚ) = finite_scale_index.scaled_mul_mem_filtration D₀.L F from Matrix.ext fun _ _ => Rat.cast_intCast _]
  simpa using this
variable (b : bounded_presentation_embedding D₀ D ι N X)
include b
theorem ConvexEquivariantParametrization.exists_ring_maps_with_nilpotent_images {t₀ t} (e : t * ι = ι * t₀) (c : ∀ w ∈ matrix_sequence_congruence D, w * t = t * w) (c₀ : ∀ w ∈ matrix_sequence_congruence D₀, w * t₀ = t₀ * w) :
    (minpoly_eq_of_monic_irreducible F t₀, t) ∈ CanonicalAnticommutationRelations G ∧ Commute (minpoly_eq_of_monic_irreducible F t₀) ε := by
  have k : Commute (minpoly_eq_of_monic_irreducible F t₀) ε := mem_of_linear_tests (LinearMap.eqLocus (.mulLeft F (minpoly_eq_of_monic_irreducible F t₀)) (.mulRight F (minpoly_eq_of_monic_irreducible F t₀))) fun φ =>
    Commute.map (c₀ _ (map_mem_matrix_congruence φ g.c)).symm (exists_ring_realization_of_stabilizer F)
  obtain ⟨t', h⟩ := g.g.ex k
  refine ⟨Int_101.lift_unique_of_jacobian b (fun w m => ?_) c (g.g.vec_mul_injective_mul_representation ?_) ▸ h, k⟩
  · obtain ⟨f, rfl⟩ := (g.exists_common_valuation_denominator w).1 m
    exact g.g.adjoint_commutator_estimate (g.exists_integral_adjoint_separator f) h ((Commute.one_left _).smul_left f)
  · rw [e, map_rational_matrix_mul_1, map_rational_matrix_mul_1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, partial_derivative_relations.1 h, Matrix.mul_assoc, g.i, k.eq]
variable (s₀ : valuative_differential_condition D₀)
include s₀
theorem ConvexEquivariantParametrization.mul_mem_of_compatible_extension {c} (m : c ∈ matrix_sequence_congruence D₀) : ∃ f, ι * c = ω f * ι ∧ ε * minpoly_eq_of_monic_irreducible F c = f • ε := by
  obtain ⟨w, m', e⟩ := Int_101.commute_of_centralizer s₀ b m
  obtain ⟨f, rfl⟩ := (g.exists_common_valuation_denominator w).1 m'
  exact ⟨f, e, by rw [← g.i, Matrix.mul_assoc, ← map_rational_matrix_mul_1, e, map_rational_matrix_mul_1, ← Matrix.mul_assoc, g.o, Matrix.smul_mul]⟩
theorem ConvexEquivariantParametrization.exists_product_coeff_of_bounded_degree (s : valuative_differential_condition D) : (D₀.n : ℚ) • ε.map (rational_trace F) = (D.n : ℚ) • 1 := sub_eq_zero.1 (E.ArithmeticCoordinates_2.faithful_killing_representation s₀ (sub_mem
    (Subalgebra.smul_mem _ (chain_matrix_conditions_iff_descends.2 (map_mem_matrix_congruence _ g.c)) _) (Subalgebra.smul_mem _ (one_mem _) _)) fun c m => by
  obtain ⟨f, e, k⟩ := g.mul_mem_of_compatible_extension b s₀ (chain_matrix_conditions_iff_descends.1 m)
  have t := Int_101.trace_ratio_eq s₀ s b (A₀ := exists_positive_trace_ratio c) (A := exists_positive_trace_ratio (ω f)) (by rw [← matrix_transform_mul_1, ← e, matrix_transform_mul_1]) fun P p => p.commute_local_parameter_pow (Int_101.polynomial_condition_of_trace ((g.exists_common_valuation_denominator _).2 ⟨f, rfl⟩))
  have q : ∀ {n} (A : transform_compatible n ℚ), (exists_positive_trace_ratio A).trace = A.trace := fun A => (AddMonoidHom.map_trace (Rat.castHom ℝ) A).symm
  rw [q, q, g.g.trdeg_of_independent_coordinate_polynomials (g.exists_integral_adjoint_separator f), smul_mul_assoc, one_mul, ← k, AddMonoidHom.map_trace (rational_trace F), map_mul_rational_matrix_1] at t
  rw [sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc, one_mul, trace_smul, trace_smul, sub_eq_zero]
  exact_mod_cast t)

end finite_scale_index.is_adjoint_weight_basis.NumberFieldLinearAlgebra

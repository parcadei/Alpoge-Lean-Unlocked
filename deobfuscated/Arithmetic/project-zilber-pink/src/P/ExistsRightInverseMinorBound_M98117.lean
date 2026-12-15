import P.ExistsBoundedCounterexampleCondition_M04601

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
variable {n l p : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : transform_compatible n A} {x y Z Z' : complex_coordinate_condition n A}

theorem exists_base_coordinates_of_galois_stable_line {ι : Type} (I : Ideal A) [IsAdicComplete I A] (T : (ι → A) → ι → A)
    (h : ∀ k v v', (∀ i, v i - v' i ∈ I ^ k) → ∀ i, T v i - T v' i ∈ I ^ (k + 1)) : ∃! v, T v = v := by
  have m : ∀ k (a b : A), a ≡ b [SMOD (I ^ k • ⊤ : Submodule A A)] ↔ a - b ∈ I ^ k := fun k a b => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have z : ∀ v v' : ι → A, (∀ k i, v i - v' i ∈ I ^ k) → v = v' := fun v v' e => funext fun i => sub_eq_zero.1
    (IsHausdorff.haus (I := I) inferInstance _ fun k => (m k _ _).2 ((sub_zero (v i - v' i)).symm ▸ e k i))
  have it : ∀ k v v' i, T^[k] v i - T^[k] v' i ∈ I ^ k := fun k v v' => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact h k _ _ ih
  choose v wed_100 using fun i => IsPrecomplete.prec (I := I) inferInstance (f := fun k => T^[k] 0 i) fun {a b} e => (m _ _ _).2 (by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le e
    rw [Function.iterate_add_apply]; exact it a _ _ i)
  have e : T v = v := z _ _ fun k i => Ideal.pow_le_pow_right k.le_succ (by
    have := sub_mem ((m _ _ _).1 (wed_100 i (k + 1))) (h k _ _ (fun i => (m _ _ _).1 (wed_100 i k)) i)
    rwa [Function.iterate_succ_apply', sub_sub_sub_cancel_left] at this)
  exact ⟨v, e, fun w q => z _ _ fun k i => by
    simpa only [Function.iterate_fixed q, Function.iterate_fixed e] using it k w v i⟩
theorem exists_dual_coordinate_expansion {K P P' Q Q' : transform_compatible n A} (u : IsUnit K.det) (hP : Pᵀ * K = K * P') (hQ : Qᵀ * K = K * Q') (hg : gᵀ * K = K * g') :
    Q * (g * P) = g * P ↔ P' * g' * Q' = P' * g' := by
  have e1 : (g * P)ᵀ * K = K * (P' * g') := by rw [transpose_mul, mul_assoc, hg, ← mul_assoc, hP, mul_assoc]
  have e2 : (Q * (g * P))ᵀ * K = K * (P' * g' * Q') := by rw [transpose_mul, mul_assoc, hQ, ← mul_assoc, e1, mul_assoc]
  have v := (isUnit_iff_isUnit_det K).2 u
  exact ⟨fun h => v.mul_left_cancel (by rw [← e2, ← e1, h]), fun h => transpose_injective (v.mul_right_cancel (by rw [e2, e1, h]))⟩
theorem transpose_mul_form_eq_form_mul_inv (a : valuation_transform_condition H Λ g) : gᵀ * scaled_mul_mem_filtration H.L A = scaled_mul_mem_filtration H.L A * g⁻¹ :=
  (mul_nonsing_inv_cancel_right g _ (analytic_at_det_of_entries a)).symm.trans (congrArg (· * g⁻¹) (L.SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration a.1.2 (mul_nonsing_inv _ (analytic_at_det_of_entries a))))
theorem lie_transform_fixes (a : wit_100 H μ Λ Z) : lie_coordinate_transform H μ A *ᵥ Z = Z := funext fun i => by
  by_cases z : Z i = 0
  · simp [lie_coordinate_transform, mulVec_diagonal, z]
  · simp [lie_coordinate_transform, mulVec_diagonal, (a i z).1]
theorem polynomial_subspace_of_fixed_transform (e : lie_coordinate_transform H μ A *ᵥ Z = Z) (a : valuation_tuple_equivalent H Λ Z) : wit_100 H μ Λ Z := fun i z =>
  ⟨by_contra fun c => z (by rw [← e]; simp [lie_coordinate_transform, mulVec_diagonal, c]), a i z⟩
theorem coordinate_transform_mul : exists_computable_bound H μ g * lie_coordinate_transform H μ A = lie_coordinate_transform H μ A * g * lie_coordinate_transform H μ A ∧ lie_coordinate_transform H μ A * exists_computable_bound H μ g = lie_coordinate_transform H μ A * g * lie_coordinate_transform H μ A := by
  rw [exists_computable_bound, add_mul, mul_add, sub_mul, mul_sub, mul_assoc _ _ (lie_coordinate_transform H μ A), ← mul_assoc (lie_coordinate_transform H μ A) (_ * g), ← mul_assoc _ _ g, int_102]
  simp
theorem map_lie_coordinate_transform_1 (τ : A →+* B) : (lie_coordinate_transform H μ A).map τ = lie_coordinate_transform H μ B := (diagonal_map (map_zero τ)).trans (by simp [lie_coordinate_transform, apply_ite τ])
theorem map_derivation_matrix_eq_sum_1 (τ : A →+* B) : (exists_computable_bound H μ g).map τ = exists_computable_bound H μ (g.map τ) := by
  have : τ.mapMatrix (lie_coordinate_transform H μ A) = lie_coordinate_transform H μ B := map_lie_coordinate_transform_1 τ
  show τ.mapMatrix _ = _
  rw [exists_computable_bound, map_add, map_mul, map_mul, map_sub, map_one, this]; rfl
theorem is_unit_map_matrix_invariant (u : IsUnit (exists_computable_bound H μ g)) (τ : A →+* B) : IsUnit (exists_computable_bound H μ (g.map τ)) := by
  rw [← map_derivation_matrix_eq_sum_1]; exact u.map τ.mapMatrix
theorem abs_val_eq_one_of_valuation_eq_one {I : Ideal A} (j : I ≤ Ideal.jacobson ⊥) {a : A} (h : IsUnit (Ideal.Quotient.mk I a)) : IsUnit a := by
  obtain ⟨b, e⟩ := h.exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have := Ideal.mem_jacobson_bot.1 (j (Ideal.Quotient.eq.1 (show Ideal.Quotient.mk I (a * b) = Ideal.Quotient.mk I 1 from e))) 1
  exact isUnit_of_mul_isUnit_left (y := b) (by simpa using this)
variable (p H μ) in
def valuation_of_directional_difference (f : transform_compatible n A) : transform_compatible n A := of fun i j => (p : A) ^ (H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ).toNat * f i j
theorem map_matrix_mem_circuit (τ : A →+* B) : (valuation_of_directional_difference p H μ f).map τ = valuation_of_directional_difference p H μ (f.map τ) := Matrix.ext fun _ _ => by simp [valuation_of_directional_difference]
theorem germ_bound_directional_difference {S} (a : GermExpressionBound H S f) : GermExpressionBound H S (valuation_of_directional_difference p H μ f) := fun i j e => a i j (right_ne_zero_of_mul e)
theorem det_transformed_eq_det_neg_weight : exists_open_root_multiplicity_bound H μ (bounded_bilinear_relation_complexity p H μ A * g) = (exists_computable_bound H (-μ) g).det := by
  rw [twoBlockTriangular_det _ (fun i => H.wt i ⬝ᵥ μ = 1) fun i a j b => by
    simp [exists_computable_bound, lie_coordinate_transform, a, one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) (b ▸ a)), diagonal_apply_ne _ (ne_of_apply_ne (H.wt · ⬝ᵥ μ) (b ▸ a))],
    show toSquareBlockProp (exists_computable_bound H (-μ) g) (fun i => ¬ H.wt i ⬝ᵥ μ = 1) = 1 from Matrix.ext fun i j => by
      simp [exists_computable_bound, lie_coordinate_transform, toSquareBlockProp_def, i.2, one_apply, diagonal_apply, Subtype.ext_iff], det_one, mul_one]
  exact congrArg det (Matrix.ext fun i j => by
    simp [exists_computable_bound, lie_coordinate_transform, bounded_bilinear_relation_complexity, toSquareBlockProp_def, i.2, j.2, one_apply, diagonal_apply])

namespace PairedRepresentationBounds
variable (G : PairedRepresentationBounds H μ A)
include G
theorem lie_transform_mul_absorb : RingBifiltration H μ f ↔ lie_coordinate_transform H μ A * f * lie_coordinate_transform H μ A = lie_coordinate_transform H μ A * f ∧ lie_coordinate_transform H (-μ) A * (f * lie_coordinate_transform H (-μ) A) = f * lie_coordinate_transform H (-μ) A := by
  simp only [RingBifiltration, ← Matrix.ext_iff, ← forall_and, lie_coordinate_transform, diagonal_mul, mul_diagonal, dotProduct_neg, neg_inj]
  refine forall₂_congr fun i j => ?_
  obtain ⟨a, b⟩ := abs_le.1 (G.w i)
  obtain ⟨c, d⟩ := abs_le.1 (G.w j)
  generalize H.wt i ⬝ᵥ μ = u at *
  generalize H.wt j ⬝ᵥ μ = v at *
  interval_cases u <;> interval_cases v <;> simp [eq_comm]
theorem lie_transform_mul_vec_eq_zero : lie_coordinate_transform H μ A *ᵥ G.h = 0 := funext fun i => by
  by_cases z : G.h i = 0
  · simp [lie_coordinate_transform, mulVec_diagonal, z]
  · simp [lie_coordinate_transform, mulVec_diagonal, show H.wt i = 0 from G.valuation_tuple_equiv_zero i z]
theorem lie_transform_mul_vec_eq_zero_1 (a : RingBifiltration H μ f) : lie_coordinate_transform H μ A *ᵥ f *ᵥ G.h = 0 := by
  rw [mulVec_mulVec, ← (G.lie_transform_mul_absorb.1 a).1, ← mulVec_mulVec, lie_transform_mul_vec_eq_zero, mulVec_zero]
theorem trace_minimizer_condition (a : valuation_transform_condition H Λ f) (u : IsUnit (exists_computable_bound H μ f)) (z : lie_coordinate_transform H μ A *ᵥ f *ᵥ G.h = 0) : RingBifiltration H μ f := by
  have y : RingBifiltration H μ (ad H.L A (f *ᵥ G.h)) := complex_eigenspace_factorization.2 (valuation_tuple_equivalent.ad fun i e => by
    have : H.wt i ⬝ᵥ μ ≠ -1 := fun c => e (by simpa [lie_coordinate_transform, mulVec_diagonal, c] using congrFun z i)
    have := abs_le.1 (G.w i)
    show 0 ≤ _ ⬝ᵥ μ
    omega)
  have mixed_anticommutator_eq_scaled_delta := (G.lie_transform_mul_absorb.1 y).1
  have e := a.1.2 G.h
  rw [G.adjoint_eq_canonical_transform] at e
  have d : canonical_transform H μ A * lie_coordinate_transform H μ A = -lie_coordinate_transform H μ A := by
    rw [canonical_transform, lie_coordinate_transform, diagonal_mul_diagonal, diagonal_neg]; congr; ext i; split_ifs with c <;> simp [*]
  have y2 : lie_coordinate_transform H μ A * ad H.L A (f *ᵥ G.h) = -lie_coordinate_transform H μ A := u.mul_right_cancel (by
    rw [← mixed_anticommutator_eq_scaled_delta, mul_assoc, neg_mul, coordinate_transform_mul.2, ← mul_assoc, ← mul_assoc, mixed_anticommutator_eq_scaled_delta, mul_assoc _ _ f, ← e, mul_assoc, mul_assoc, d,
      mul_neg, mul_neg, mul_assoc])
  have h_le_4472 : lie_coordinate_transform H μ A * f * canonical_transform H μ A = -(lie_coordinate_transform H μ A * f) := by rw [mul_assoc, e, ← mul_assoc, y2, neg_mul]
  have distinguished_value_2 : lie_coordinate_transform H μ A * f * lie_coordinate_transform H μ A = lie_coordinate_transform H μ A * f := by
    generalize lie_coordinate_transform H μ A * f = M at h_le_4472
    ext i j
    have := congrFun₂ h_le_4472 i j
    obtain ⟨c, d⟩ := abs_le.1 (G.w j)
    simp only [canonical_transform, lie_coordinate_transform, mul_diagonal, Matrix.neg_apply] at this ⊢
    generalize H.wt j ⬝ᵥ μ = v at *
    interval_cases v
    · simp
    · simpa [eq_comm] using this
    · rw [Int.cast_one] at this
      simp only [Int.reduceNeg, reduceCtorEq, reduceIte]
      linear_combination (-Ring.inverse 2) * this + M i j * G.exists_rescaled_parameter_bounds
  refine G.lie_transform_mul_absorb.2 ⟨distinguished_value_2, (exists_dual_coordinate_expansion G.k lie_transform_transpose_intertwines lie_transform_transpose_intertwines (transpose_mul_form_eq_form_mul_inv a)).2 (u.mul_left_cancel ?_)⟩
  rw [← mul_assoc, ← mul_assoc, coordinate_transform_mul.1, distinguished_value_2, mul_nonsing_inv_cancel_right _ _ (analytic_at_det_of_entries a), int_102]
theorem exists_rational_representation_matrix (a : wit_100 H μ Λ Z) : ex H Z * lie_coordinate_transform H μ A = lie_coordinate_transform H μ A := Matrix.ext_of_mulVec_single fun j => by
  rw [← mulVec_mulVec]
  exact G.extension_apply_lower (Λ := ⊤) (fun i e => ⟨(a i e).1, trivial⟩) (polynomial_subspace_of_fixed_transform (by rw [mulVec_mulVec, int_102]) fun _ _ => trivial)
theorem lie_transform_mul_vec (a : valuation_transform_condition H Λ g) (u : IsUnit (exists_computable_bound H μ g)) (z : wit_100 H μ Λ Z) :
    RingBifiltration H μ (g * ex H Z) ↔ exists_computable_bound H μ g *ᵥ Z = -(lie_coordinate_transform H μ A *ᵥ g *ᵥ G.h) := by
  have e : lie_coordinate_transform H μ A *ᵥ (g * ex H Z) *ᵥ G.h = exists_computable_bound H μ g *ᵥ Z + lie_coordinate_transform H μ A *ᵥ g *ᵥ G.h := by
    rw [← mulVec_mulVec, G.exp_mul_vec_eq_add z, mulVec_add, mulVec_add, add_comm, ← lie_transform_fixes z, mulVec_mulVec Z (exists_computable_bound H μ g), coordinate_transform_mul.1,
      ← mulVec_mulVec, ← mulVec_mulVec]
  rw [eq_neg_iff_add_eq_zero, ← e]
  exact ⟨G.lie_transform_mul_vec_eq_zero_1, G.trace_minimizer_condition (siegel_arithmetic_action_mul a (G.extension_condition_of_polynomial_subspace z)) (by rwa [exists_computable_bound, mul_assoc, mul_assoc, G.exists_rational_representation_matrix z, ← mul_assoc])⟩
theorem exists_nonzero_coeff_dvd_by_root (a : GermExpressionBound H Λ g) (u : IsUnit (exists_computable_bound H μ g)) (b : GermExpressionBound H Λ k) : wit_100 H μ Λ ((exists_computable_bound H μ g)⁻¹ *ᵥ lie_coordinate_transform H μ A *ᵥ k *ᵥ G.h) := by
  have d := (isUnit_iff_isUnit_det _).1 u
  have s : GermExpressionBound H Λ (lie_coordinate_transform H μ A) := diagonal_germ_bound Λ.zero_mem _
  have q : ∀ a ∈ (Λ : Set (Fin l → ℤ)), ∀ b ∈ (Λ : Set (Fin l → ℤ)), a + b ∈ (Λ : Set (Fin l → ℤ)) :=
    fun _ s _ t => Λ.add_mem s t
  have s1 : GermExpressionBound H Λ (1 - lie_coordinate_transform H μ A) := by rw [lie_coordinate_transform, ← diagonal_one, diagonal_sub]; exact diagonal_germ_bound Λ.zero_mem _
  have det_102 : GermExpressionBound H Λ (exists_computable_bound H μ g) := ((s.mul a q).mul s q).add s1
  have s2 : GermExpressionBound H Λ (exists_computable_bound H μ g)⁻¹ := GermExpressionBound.exi_104 Λ.toAddSubmonoid det_102 d
  have mul_vec_eq_zero_of_det_ne_zero : valuation_tuple_equivalent H Λ G.h := fun i h => by rw [show H.wt i = 0 from G.valuation_tuple_equiv_zero i h]; exact Λ.zero_mem
  have e : lie_coordinate_transform H μ A * ((exists_computable_bound H μ g)⁻¹ * lie_coordinate_transform H μ A) = (exists_computable_bound H μ g)⁻¹ * lie_coordinate_transform H μ A := u.mul_left_cancel (by
    rw [← mul_assoc, coordinate_transform_mul.1.trans coordinate_transform_mul.2.symm, mul_assoc, mul_nonsing_inv_cancel_left _ _ d, int_102])
  refine polynomial_subspace_of_fixed_transform ?_ (s2.aeval_preserves_congruence (s.aeval_preserves_congruence (b.aeval_preserves_congruence mul_vec_eq_zero_of_det_ne_zero q) q) q)
  generalize k *ᵥ G.h = v
  rw [mulVec_mulVec v, mulVec_mulVec v, e]
theorem exi_138 (a : valuation_transform_condition H Λ g) (u : IsUnit (exists_computable_bound H μ g)) : ∃! Z, wit_100 H μ Λ Z ∧ RingBifiltration H μ (g * ex H Z) := by
  have d := (isUnit_iff_isUnit_det _).1 u
  have z : wit_100 H μ Λ _ := valuation_tuple_equivalent.exi_106 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (G.exists_nonzero_coeff_dvd_by_root a.2 u a.2)
  have b := fun Z => G.lie_transform_mul_vec (Z := Z) a u
  generalize lie_coordinate_transform H μ A *ᵥ g *ᵥ G.h = v at z b
  refine ⟨_, ⟨z, (b _ z).2 (by rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ d, one_mulVec])⟩, fun Z h => ?_⟩
  rw [← mulVec_neg, ← (b Z h.1).1 h.2, mulVec_mulVec, nonsing_inv_mul _ d, one_mulVec]
theorem bifiltration_bound_is_unit (a : valuation_transform_condition H Λ g) (h : RingBifiltration H μ g) : IsUnit (exists_computable_bound H μ g) := (isUnit_iff_isUnit_det _).2 <| isUnit_det_of_right_inverse (B := exists_computable_bound H μ g⁻¹) (by
  rw [exists_computable_bound, exists_computable_bound, (G.lie_transform_mul_absorb.1 h).1, add_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc, (G.lie_transform_mul_absorb.1 h).1,
    mul_nonsing_inv_cancel_right _ _ (analytic_at_det_of_entries a), ← (G.lie_transform_mul_absorb.1 h).1]
  simp only [mul_sub, sub_mul, one_mul, mul_one, ← mul_assoc, int_102, (G.lie_transform_mul_absorb.1 h).1]
  abel)
theorem is_unit_of_quotient_tests {I : Ideal A} (j : I ≤ Ideal.jacobson ⊥) (h : IsUnit (exists_computable_bound H μ (g.map (Ideal.Quotient.mk I)))) : IsUnit (exists_computable_bound H μ g) :=
  (isUnit_iff_isUnit_det _).2 (abs_val_eq_one_of_valuation_eq_one j (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_derivation_matrix_eq_sum_1]; exact (isUnit_iff_isUnit_det _).1 h))
theorem is_unit_inverse_weight_transform (a : valuation_transform_condition H Λ g) (u : IsUnit (exists_computable_bound H (-μ) g).det) : IsUnit (exists_computable_bound H μ g⁻¹) := by
  have : (exists_computable_bound H (-μ) g)ᵀ * scaled_mul_mem_filtration H.L A = scaled_mul_mem_filtration H.L A * exists_computable_bound H μ g⁻¹ := by
    rw [exists_computable_bound, exists_computable_bound, transpose_add, transpose_mul, transpose_mul, transpose_sub, transpose_one, add_mul, sub_mul, mul_assoc, mul_assoc,
      lie_transform_transpose_intertwines, ← mul_assoc gᵀ, transpose_mul_form_eq_form_mul_inv a, ← mul_assoc, ← mul_assoc, lie_transform_transpose_intertwines, mul_add, mul_sub, one_mul, mul_one, mul_assoc, mul_assoc, mul_assoc]
  have := congrArg det this
  rw [det_mul, det_mul, det_transpose, mul_comm] at this
  exact (isUnit_iff_isUnit_det _).2 (G.k.mul_left_cancel this ▸ u)
theorem exists_unique_bifiltration_parameter {π : A} (r : IsRegular π) (j : π ∈ Ideal.jacobson ⊥) (a : valuation_transform_condition H Λ g)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) : ∃! Z, wit_100 H μ Λ Z ∧ RingBifiltration H μ (g * ex H (π • Z)) := by
  have G' := G.map (Ideal.Quotient.mk (Ideal.span {π}))
  have h' : RingBifiltration H μ (g.map (Ideal.Quotient.mk (Ideal.span {π}))) := fun i j e =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (h i j e))
  have u' := G'.bifiltration_bound_is_unit (map_aeval_matrix a _) h'
  obtain ⟨Z, ⟨z, e⟩, u⟩ := G.exi_138 a (G.is_unit_of_quotient_tests ((Ideal.span_singleton_le_iff_mem _).2 j) u')
  have := (G'.exi_138 (map_aeval_matrix a _) u').unique (y₂ := 0) ⟨valuation_tuple_equivalent.map (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z _, by
    rw [← G.map_exp_sub_of_intertwines, ← Matrix.map_mul]; exact induced_homology_map e _⟩ ⟨fun _ e => (e rfl).elim, by rwa [ex_zero_2, mul_one]⟩
  choose Y hY using fun i => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun this i))
  obtain rfl : Z = π • Y := funext hY
  exact ⟨Y, ⟨fun i c => z i fun q => c (r.left.mul_left_eq_zero_iff.1 q), e⟩, fun Y' h => funext fun i => r.left
    (congrFun (u (π • Y') ⟨valuation_tuple_equivalent.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) h.1 π, h.2⟩) i)⟩
theorem bilinear_transform_intertwines (x : complex_coordinate_condition n A) : (p : A) • (bounded_bilinear_relation_complexity p H μ A * ad H.L A x) = ad H.L A (bounded_bilinear_relation_complexity p H μ A *ᵥ x) * bounded_bilinear_relation_complexity p H μ A := by
  rw [← smul_mul_assoc, bounded_bilinear_relation_complexity, ← diagonal_smul]
  refine parabolic_conjugation_integrality (μ := μ) _ _ _ (fun q i j e => ?_) x
  have := abs_le.1 (G.w q); have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  rw [Pi.smul_apply, smul_eq_mul, ← pow_succ', ← pow_add]
  congr 1; omega
theorem opposite_weight_product_eq_prime_sq_smul : bounded_bilinear_relation_complexity p H μ A * bounded_bilinear_relation_complexity p H (-μ) A = (p : A) ^ 2 • 1 := by
  rw [bounded_bilinear_relation_complexity, bounded_bilinear_relation_complexity, diagonal_mul_diagonal, smul_one_eq_diagonal]
  congr; ext i
  have := abs_le.1 (G.w i)
  rw [← pow_add, dotProduct_neg]; congr 1; omega
theorem scaled_ad_intertwining {s : ℤ} {a b : ℕ} (z : valuation_tuple_equivalent H {v | v ⬝ᵥ μ = s} Z) (e : s + b = a) :
    (p : A) ^ a • (bounded_bilinear_relation_complexity p H μ A * ad H.L A Z) = (p : A) ^ b • (ad H.L A Z * bounded_bilinear_relation_complexity p H μ A) := Matrix.ext fun i j => by
  by_cases c : ad H.L A Z i j = 0
  · simp [bounded_bilinear_relation_complexity, c]
  have := z.ad i j c
  have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  simp only [Set.mem_setOf, sub_dotProduct, bounded_bilinear_relation_complexity, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at *
  rw [mul_comm (ad H.L A Z i j), ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  congr 2; omega
theorem scaling_intertwines_exponential (z : wit_100 H μ Λ Z) : bounded_bilinear_relation_complexity p H μ A * ex H Z = ex H ((p : A) • Z) * bounded_bilinear_relation_complexity p H μ A := by
  have := G.scaled_ad_intertwining (p := p) (a := 0) (b := 1) (fun i e => (z i e).1) rfl
  rw [pow_zero, one_smul, pow_one, ← smul_mul_assoc, ← L.ad_smul_of_comm_ring] at this
  simp only [ex, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, this]
  rw [mul_assoc _ (bounded_bilinear_relation_complexity p H μ A), this, mul_assoc]
theorem exponential_bilinear_identity (z : wit_100 H (-μ) Λ Z) : ex H Z * bounded_bilinear_relation_complexity p H μ A = bounded_bilinear_relation_complexity p H μ A * ex H ((p : A) • Z) := by
  have := G.scaled_ad_intertwining (p := p) (s := 1) (a := 1) (b := 0) (fun i e => neg_inj.1 ((dotProduct_neg _ _).symm.trans (z i e).1)) rfl
  rw [pow_zero, one_smul, pow_one, ← mul_smul_comm, ← L.ad_smul_of_comm_ring] at this
  simp only [ex, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, this]
  rw [mul_assoc _ (bounded_bilinear_relation_complexity p H μ A), this, mul_assoc]
theorem directional_difference_product_bound (a : RingBifiltration H μ f) : f * bounded_bilinear_relation_complexity p H μ A = bounded_bilinear_relation_complexity p H μ A * valuation_of_directional_difference p H μ f := Matrix.ext fun i j => by
  rw [bounded_bilinear_relation_complexity, mul_diagonal, diagonal_mul, valuation_of_directional_difference, of_apply]
  by_cases c : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ
  · simp [a i j c]
  have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  rw [mul_comm, ← mul_assoc, ← pow_add]
  congr 2; omega
theorem valuation_transform_of_commute (r : IsRegular (p : A)) (a : valuation_transform_condition H Λ g) (e : g * bounded_bilinear_relation_complexity p H μ A = bounded_bilinear_relation_complexity p H μ A * g') : valuation_transform_condition H Λ g' := by
  have d := congrArg det e
  rw [det_mul, det_mul, mul_comm, bounded_bilinear_relation_complexity, det_diagonal, Finset.prod_pow_eq_pow_sum] at d
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 ((r.pow _).left d ▸ analytic_at_det_of_entries a), fun x => bilinear_left_cancel (H := H) (μ := μ) r (smul_cancel_of_regular r ?_)⟩,
    fun i j c => a.2 i j fun z => c ((r.pow _).left.mul_left_eq_zero_iff.1 ((diagonal_mul _ g' i j).symm.trans
      ((congrFun₂ e i j).symm.trans ((mul_diagonal _ g i j).trans (by rw [z, zero_mul])))))⟩
  rw [← mul_assoc, ← e, mul_assoc, ← mul_smul_comm, G.bilinear_transform_intertwines, ← mul_assoc, a.1.2, mulVec_mulVec, mul_assoc, e, ← mul_assoc,
    ← mulVec_mulVec, ← G.bilinear_transform_intertwines, smul_mul_assoc, mul_assoc]
theorem exists_weighted_intertwiner (r : IsRegular (p : A)) (j : (p : A) ∈ Ideal.jacobson ⊥) (a : valuation_transform_condition H Λ g)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → (p : A) ∣ g i j) : ∃ g', valuation_transform_condition H Λ g' ∧ g * bounded_bilinear_relation_complexity p H μ A = bounded_bilinear_relation_complexity p H μ A * g' := by
  obtain ⟨Z, ⟨z, e⟩, -⟩ := G.exists_unique_bifiltration_parameter r j a h
  have := G.directional_difference_product_bound (p := p) e
  rw [mul_assoc, ← G.scaling_intertwines_exponential z, ← mul_assoc] at this
  have := (mul_nonsing_inv_cancel_right _ _ (analytic_at_det_of_entries (G.extension_condition_of_polynomial_subspace z))).symm.trans ((congrArg (· * (ex H Z)⁻¹) this).trans (mul_assoc _ _ _))
  exact ⟨_, G.valuation_transform_of_commute r a this, this⟩
end PairedRepresentationBounds

end finite_scale_index.RankedValueSpace.BoundedLieFiltration

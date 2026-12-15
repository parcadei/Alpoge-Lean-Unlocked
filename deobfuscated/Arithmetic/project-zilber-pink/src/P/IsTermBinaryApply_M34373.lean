import P.AppEqOfEqOnUnit_M05054
import P.IsTranscendenceBasisSumElim_M13032

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix finite_scale_index.L finite_scale_index.indexed_polynomial_row finite_scale_index.E finite_scale_index.E.ArithmeticCoordinates_2 finite_scale_index.Top.U Module NumberField Polynomial
open finite_scale_index.fib_100 (InvolutionPreservingRepresentation)
open finite_scale_index.LT.A.K (BoundedCentralizerWitness mem_weight_space_of_eigenvector constant_of_local_ad_invariance centralizer_witness_mono sub_mem_of_ad_mem)
open W (bounded_presentation_embedding aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
open Algebra (adjoin)
section
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {h v : complex_coordinate_condition n K} {p : ℤ → Prop} {g g' A M : transform_compatible n K}
theorem conjugate_mem_adjoin (i : g * g' = 1) (m : M ∈ adjoin K {A}) : g * M * g' ∈ adjoin K {g * A * g'} := by
  induction m using Algebra.adjoin_induction with
  | mem g m => exact Algebra.subset_adjoin (m ▸ rfl)
  | algebraMap c => rw [← Algebra.commutes, mul_assoc _ g, i, mul_one]; exact Subalgebra.algebraMap_mem _ c
  | add a b _ _ p q => rw [mul_add, add_mul]; exact add_mem p q
  | mul a b _ _ p q =>
    have := mul_mem p q
    rwa [mul_assoc (g * a), ← mul_assoc g', ← mul_assoc g', mul_eq_one_comm.1 i, one_mul, ← mul_assoc (g * a), mul_assoc g a] at this
variable [CharZero K]
theorem exists_annihilating_prod_linear : v ∈ BoundedCentralizerWitness L h p ↔ ∃ s : Finset ℤ, (∀ i ∈ s, p i) ∧ aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ v = 0 := by
  have e : ∀ (i : ℤ) w, aeval (ad L K h) (X - C i : ℤ[X]) *ᵥ w = ad L K h *ᵥ w - (i : K) • w := fun i w => by
    rw [map_sub, aeval_X, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
  have d : ∀ s t : Finset ℤ, s ⊆ t → ∀ w, aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ w = 0 →
      aeval (ad L K h) (∏ i ∈ t, (X - C i) : ℤ[X]) *ᵥ w = 0 := fun s t u w z => by
    rw [← Finset.prod_sdiff u, map_mul, ← mulVec_mulVec, z, mulVec_zero]
  refine ⟨constant_of_local_ad_invariance ⟨⟨⟨{v | ∃ s : Finset ℤ, (∀ i ∈ s, p i) ∧ aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ v = 0},
    fun ⟨s, a, b⟩ ⟨t, a', b'⟩ => ⟨s ∪ t, fun i u => (Finset.mem_union.1 u).elim (a i) (a' i), by
      rw [mulVec_add, d _ _ Finset.subset_union_left _ b, d _ _ Finset.subset_union_right _ b', add_zero]⟩⟩, ∅, by simp, mulVec_zero _⟩,
    fun c _ ⟨s, a, b⟩ => ⟨s, a, by rw [mulVec_smul, b, smul_zero]⟩⟩ fun i u w z => ⟨{i}, by simpa using u, by
      rw [Finset.prod_singleton, e, z, sub_self]⟩, ?_⟩
  rintro ⟨s, a, b⟩
  refine centralizer_witness_mono a ?_
  clear a
  induction s using Finset.induction_on generalizing v with
  | empty =>
    rw [Finset.prod_empty, map_one, one_mulVec] at b
    exact b ▸ zero_mem _
  | insert i s u ih =>
    rw [Finset.prod_insert u, mul_comm, map_mul, ← mulVec_mulVec] at b
    obtain ⟨w, m, q⟩ := constant_of_local_ad_invariance ((BoundedCentralizerWitness L h (· ∈ s)).map (aeval (ad L K h) (X - C i : ℤ[X])).mulVecLin) (fun j r w z =>
      ⟨((j : K) - i)⁻¹ • w, Submodule.smul_mem _ _ (mem_weight_space_of_eigenvector r z), by
        rw [map_smul, mulVecLin_apply, e, z, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.2 fun q => u ((Int.cast_injective (α := K) q : j = i) ▸ r))]⟩) (ih b)
    rw [← sub_add_cancel v w]
    refine add_mem (mem_weight_space_of_eigenvector (Finset.mem_insert_self i s) (sub_eq_zero.1 ?_)) (centralizer_witness_mono (fun _ => Finset.mem_insert_of_mem) m)
    rw [← e, mulVec_sub, ← q, mulVecLin_apply, sub_self]
theorem eq_zero_of_zero_and_positive_weight (a : v ∈ wt L h 0) (b : v ∈ BoundedCentralizerWitness L h (· > 0)) : v = 0 := by
  obtain ⟨M, -, q⟩ := LT.A.K.proj_comp_smul_add L h (· = 0)
  have e1 := constant_of_local_ad_invariance ⊥ (fun i k => absurd k.2 k.1.ne') (q _ v b).1
  have e2 := constant_of_local_ad_invariance ⊥ (fun i k => absurd k.1 k.2) (q (· = 0) v (mem_weight_space_of_eigenvector rfl (End.mem_eigenspace_iff.1 a))).2
  rwa [(Submodule.mem_bot K).1 e1, sub_zero] at e2
omit [CharZero K] in
theorem exists_definable_point : v ∈ wt L h 0 ↔ ad L K h *ᵥ v = 0 := End.mem_eigenspace_iff.trans (by simp)
variable {D : IsHypersurfacePresentation} (𝔱 : RootCorootAxioms D.n) (K)
def is_term_binary_apply : Subalgebra K (transform_compatible D.n K) := adjoin K (ad D.L K '' (exists_homogeneous_polynomial_over_algebra K '' (𝔱 : Set _)))
variable {𝔱 K} {M N : transform_compatible D.n K}
theorem ad_mem_of_span {b} (m : b ∈ Submodule.span K (exists_homogeneous_polynomial_over_algebra K '' (𝔱 : Set _))) : ad D.L K b ∈ is_term_binary_apply K 𝔱 :=
  Algebra.span_le_adjoin _ _ (Submodule.apply_mem_span_image_of_mem_span (matrix_to_derivation_polynomial D.L K) m)
theorem map_mem_adjoint_algebra {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') (m : M ∈ is_term_binary_apply K 𝔱) : M.map f ∈ is_term_binary_apply K' 𝔱 := by
  induction m using Algebra.adjoin_induction with
  | mem g m =>
    obtain ⟨_, ⟨t, u, rfl⟩, rfl⟩ := m
    exact Algebra.subset_adjoin ⟨_, ⟨t, u, rfl⟩, by rw [map_matrix_ad, homogeneous_substitution_comp]⟩
  | algebraMap c =>
    rw [show (algebraMap K (transform_compatible D.n K) c).map f = algebraMap K' _ (f c) from diagonal_map (map_zero f)]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ p q => rw [Matrix.map_add _ (map_add f)]; exact add_mem p q
  | mul a b _ _ p q => rw [Matrix.map_mul]; exact mul_mem p q
theorem commute_of_mem_adjoint_algebra (c : D.exists_common_valuation_denominator 𝔱 = 𝔱) (m : M ∈ is_term_binary_apply K 𝔱) (m' : N ∈ is_term_binary_apply K 𝔱) : Commute M N := by
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute m' fun _ ⟨_, ⟨t, u, e⟩, e'⟩ =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute m fun _ ⟨_, ⟨t', u', f⟩, f'⟩ => sub_eq_zero.1 ?_).symm
  rw [← e', ← e, ← f', ← f, ← ad_mul_vec_eq_commutator, ad_base_change_1, rat_matrix_mul_vec_scalar_extension, mem_matrix_centralizer_iff.1 (c.ge u') t u, ad_base_change_1, ad_zero_2, matrix_lift_zero]
theorem star_entry_of_finite_order (re : prime_valuation_condition_2) {x} (p : D.SmallRangeSequence 𝔱 x) (c : D.exists_common_valuation_denominator 𝔱 = 𝔱) (m : M ∈ is_term_binary_apply K 𝔱) (a : Lie.ProductFieldAutomorphism D.L M) (o : IsOfFinOrder M)
    (τ : K ≃+* ℂ) (i j) : star (τ (M i j)) = τ (M i j) := by
  have m' := map_mem_adjoint_algebra τ.toRingHom m
  have a' := product_automorphism_map τ.toRingHom a
  refine congrFun₂ (re _ D.L x (connectedComponentIn_subset _ _ p.1) _ (SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration a'.2 (product_automorphism_inv a').1) (commute_of_mem_adjoint_algebra c m' ?_)
    (commute_of_mem_adjoint_algebra c m' (map_mem_adjoint_algebra (starRingEnd ℂ) m')) (τ.toRingHom.mapMatrix.toMonoidHom.isOfFinOrder o)) i j
  rw [ad_complexification]
  exact map_mem_adjoint_algebra Complex.ofRealHom (ad_mem_of_span p.2.2)
theorem star_entry_of_idempotent (re : prime_valuation_condition_2) (c : M ∈ eval_two_relation_of_algebraic_coefficients D.L K) (d : M * M = M) (τ : K ≃+* ℂ) (i j) : star (τ (M i j)) = τ (M i j) := by
  have c' := sub_mem (one_mem _) (add_mem (coeff_ratio_map τ.toRingHom c) (coeff_ratio_map τ.toRingHom c))
  have d' : M.map τ.toRingHom * M.map τ.toRingHom = M.map τ.toRingHom := by rw [← Matrix.map_mul, d]
  have q : ∀ s, s = 1 - (M.map τ.toRingHom + M.map τ.toRingHom) → s * s = 1 := fun s e => by
    simp only [e, mul_sub, sub_mul, mul_add, add_mul, d', mul_one, one_mul]
    abel
  have := congrFun₂ (re _ D.L _ D.mem _ (exists_endomorphism_of_transcendence_basis fun u v => by
    rw [mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, mul_vec_pairing_self_adjoint c', mulVec_mulVec v, q _ rfl, one_mulVec])
    (chain_matrix_conditions_iff_descends.1 c' _) (mul_comm_of_special_dimension D.mem c' (coeff_ratio_map (starRingEnd ℂ) c')) (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, (sq _).trans (q _ rfl)⟩)) i j
  simp only [map_apply, Matrix.sub_apply, Matrix.add_apply, star_sub, star_add, one_apply, apply_ite star, star_one, star_zero,
    sub_right_inj] at this
  rw [← two_mul, ← two_mul] at this
  exact mul_left_cancel₀ two_ne_zero this
end
variable {F : Type} [Field F] [NumberField F] {D₀ D : IsHypersurfacePresentation} {l : ℕ} [Fact l.Prime] {ι : ThetaOrbitSeparation D₀ D} {ω : F →+* transform_compatible D.n ℚ} {e : transform_compatible D₀.n F}
  {P : InvolutionPreservingRepresentation D₀.n D.n F} {i : F →+* weighted_integrality_condition l} {ε : transform_compatible D.n ℚ_[l]} {a b : complex_coordinate_condition D.n ℚ_[l]} {p : ℤ → Prop}
namespace IntegralFieldRealization
variable (h : IntegralFieldRealization ι ω e P)
include h
theorem ev (Q : ℤ[X]) : ∀ b, exists_integral_regular_representation P i (aeval (ad D.L ℚ_[l] a) Q *ᵥ b) = aeval (ad D₀.L _ (exists_integral_regular_representation P i a)) Q *ᵥ exists_integral_regular_representation P i b := by
  induction Q using Polynomial.induction_on with
  | C c =>
    intro b
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, map_zsmul]
  | add p q u v => exact fun b => by rw [map_add, map_add, add_mulVec, map_add, u, v, add_mulVec]
  | monomial k c u =>
    intro b
    rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ X, aeval_X, aeval_X, ← mulVec_mulVec, u, h.exists_integral_commutator_expansion, mulVec_mulVec]
theorem mem_weight_centralizer (m : b ∈ BoundedCentralizerWitness D.L a p) : exists_integral_regular_representation P i b ∈ BoundedCentralizerWitness D₀.L (exists_integral_regular_representation P i a) p :=
  exists_annihilating_prod_linear.2 ((exists_annihilating_prod_linear.1 m).imp fun _ q => ⟨q.1, (h.ev _ b).symm.trans ((congrArg (exists_integral_regular_representation P i) q.2).trans (map_zero _))⟩)
theorem aeval_ad_mul_vec_eq_zero_descends (t : EtaleSolution P i ε) (u : ε *ᵥ b = b) {Q : ℤ[X]} (z : aeval (ad D₀.L _ (exists_integral_regular_representation P i a)) Q *ᵥ exists_integral_regular_representation P i b = 0) :
    aeval (ad D.L ℚ_[l] a) Q *ᵥ b = 0 := by
  have := (t.ker _).1 ((h.ev Q b).trans z)
  rwa [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℤ _) (chain_matrix_conditions_iff_descends.1 t.c a)).eq,
    ← mulVec_mulVec, u] at this
theorem mem_bounded_centralizer_of_representation (t : EtaleSolution P i ε) (u : ε *ᵥ b = b) (m : exists_integral_regular_representation P i b ∈ BoundedCentralizerWitness D₀.L (exists_integral_regular_representation P i a) p) : b ∈ BoundedCentralizerWitness D.L a p :=
  exists_annihilating_prod_linear.2 ((exists_annihilating_prod_linear.1 m).imp fun _ q => ⟨q.1, h.aeval_ad_mul_vec_eq_zero_descends t u q.2⟩)
theorem prime_level_binary_polynomial_condition (t : EtaleSolution P i ε) (u : ε *ᵥ a = a) (m : projection_sum_smul_eq_self D₀.L (exists_integral_regular_representation P i a) = ⊤) : projection_sum_smul_eq_self D.L a = ⊤ := Submodule.eq_top_iff'.2 fun b => by
  rw [← add_sub_cancel (ε *ᵥ b) b, sub_mem_of_ad_mem]
  refine add_mem (h.mem_bounded_centralizer_of_representation t (by rw [mulVec_mulVec, t.id]) (sub_mem_of_ad_mem.1 (m.ge trivial))) (LT.A.K.mem_centralizer_of_ad_zero trivial ?_)
  rw [mulVec_sub, ← centroid_ad_apply t.c, u, sub_self]
theorem aeval_zero_of_universal_vanishing (t : EtaleSolution P i ε) (u : ε *ᵥ a = a) (m : IsNilpotent (ad D₀.L _ (exists_integral_regular_representation P i a))) : IsNilpotent (ad D.L ℚ_[l] a) :=
  m.elim fun k q => ⟨k + 1, ext_iff_mulVec.2 fun b => by
    have := h.aeval_ad_mul_vec_eq_zero_descends (a := a) (Q := X ^ k) t (show ε *ᵥ ad D.L _ a *ᵥ b = _ by rw [ad_mul_vec_coordinates t.c, ← centroid_ad_apply t.c, u]) (by
      rw [aeval_X_pow, q, zero_mulVec])
    rwa [aeval_X_pow, mulVec_mulVec, ← pow_succ, ← zero_mulVec b] at this⟩
theorem computable_pred_exists_mem_list (x : IntegralMatrixLift ι) {g} (u : g ∈ homogeneous_gluing_base_change D₀.L ℚ_[l]) : ∀ b, exists_integral_regular_representation P i (x.ex _ g *ᵥ b) = g.map (ack_lower_bounds l) *ᵥ exists_integral_regular_representation P i b :=
  x.top (V := LinearMap.eqLocus (exists_integral_regular_representation P i ∘ₗ (x.ex _ g).mulVecLin) ((g.map (ack_lower_bounds l)).mulVecLin.restrictScalars ℚ_[l] ∘ₗ exists_integral_regular_representation P i))
    fun X c b => show exists_integral_regular_representation P i (x.ex _ g *ᵥ _) = g.map (ack_lower_bounds l) *ᵥ exists_integral_regular_representation P i _ by
      rw [mulVec_mulVec, exists_coeff_norm_iff_branched_fiber.1 (x.extension_mem_base_change u) _ (special_dimension_map_mem c), ← mulVec_mulVec, mulVec_mulVec b, x.extension_intertwines_inclusion u, ← mulVec_mulVec]
      obtain ⟨f, rfl⟩ := h.exists_common_valuation_denominator.ge (chain_matrix_conditions_iff_descends.1 c)
      rw [h.chart_linear_comp_eq_transition, h.chart_linear_comp_eq_transition, h.wei_100, h.wei_100, mulVec_smul, map_matrix_mul_vec_1, mulVec_mulVec, mulVec_mulVec, exists_coeff_norm_iff_branched_fiber.1 (map_mem_gluing_group (ack_lower_bounds l) u) _ h.aeval_tower_eq_eval_map.1]
omit [Fact l.Prime] in
theorem exists_intertwining_endomorphism {s : transform_compatible D₀.n F} (c : s * e = e * s) (a : SurjectiveParabolicLieEndomorphism D₀.L s) (o : IsOfFinOrder s) {𝔱 : RootCorootAxioms D₀.n} {x} (p : D₀.SmallRangeSequence 𝔱 x)
    (f : ∀ b ∈ 𝔱, s *ᵥ exists_homogeneous_polynomial_over_algebra F b = exists_homogeneous_polynomial_over_algebra F b) : ∃ t, P * minpoly_eq_of_monic_irreducible F t = s * P ∧ D.Hom D t ∧ IsOfFinOrder t ∧ t ∈ homogeneous_gluing_base_change D.L ℚ ∧
      ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b := by
  obtain ⟨t, q⟩ := h.lt.exists_rational_functional_and_solution (s * P)
  rw [← Matrix.mul_assoc, ← c, Matrix.mul_assoc, h.lt.exists_base_coordinates_of_galois_stable_line] at q
  obtain ⟨N, is_compatible_lie_extension, o⟩ := isOfFinOrder_iff_pow_eq_one.1 o
  have o' : t ^ N = 1 := h.lt.vec_mul_injective_mul_representation (by
    rw [matrix_invariant_one, Matrix.mul_one, ← Matrix.one_mul P, ← o, Matrix.mul_assoc, o, Matrix.one_mul, ← o]
    clear o is_compatible_lie_extension
    induction N with
    | zero => rw [pow_zero, pow_zero, matrix_invariant_one, Matrix.mul_one, Matrix.one_mul]
    | succ N ih => rw [pow_succ, map_rational_matrix_mul_1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, q, pow_succ, Matrix.mul_assoc])
  have f' : ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b := fun b u => h.lt.eq_of_projected_substitution_eq (by
    rw [← rat_matrix_mul_vec_scalar_extension, ← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec, q, mulVec_mulVec, Matrix.mul_assoc, mulVec_mulVec, h.io, c, ← mulVec_mulVec, f b u])
  obtain ⟨X, eval_eq_zero_of_aeval_eq_zero_of_indep⟩ := h.eval_eq_zero_of_aeval_eq_zero_of_indep
  have m := eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.1 x p.1
  refine ⟨t, q, exists_alg_hom_of_same_relations (fun z => h.lt.vec_mul_injective_mul_representation ?_) ((mul_pow_sub_one is_compatible_lie_extension.ne' t).trans o') m ?_, isOfFinOrder_iff_pow_eq_one.2 ⟨N, is_compatible_lie_extension, o'⟩,
    base_change_iff_commutes.2 fun X c => h.lt.vec_mul_injective_mul_representation ?_, f'⟩
  · rw [map_rational_matrix_mul_1, map_rational_matrix_mul_1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q, ← ad_base_change_1, ← ad_base_change_1, h.lie_hom_of_commutator, Matrix.mul_assoc, h.lie_hom_of_commutator, Matrix.mul_assoc, q,
      ← Matrix.mul_assoc, a, ← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec, mulVec_mulVec, q, Matrix.mul_assoc]
  · rwa [← rational_action_mul, show aeval_eq_zero_iff_of_prime_relation (t * ι) x = aeval_eq_zero_iff_of_prime_relation ι x from (mul_vec_mem_of_generators (W := LinearMap.eqLocus (exists_positive_trace_ratio (t * ι)).mulVecLin (exists_positive_trace_ratio ι).mulVecLin)).2
      (fun b u => (lifted_matrix_mul_vec _ b).trans ((congrArg cartier_operator_of_perfect_field ((mulVec_mulVec _ _ _).symm.trans (f' b u))).trans (lifted_matrix_mul_vec _ b).symm)) p.2.2]
  · obtain ⟨f, rfl⟩ := h.exists_common_valuation_denominator.ge c
    rw [map_rational_matrix_mul_1, map_rational_matrix_mul_1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q, h.om, Matrix.mul_assoc, h.om, Matrix.smul_mul, q, Matrix.mul_smul]
theorem weighted_monomial_mem (t : EtaleSolution P i ε) {h₁ : complex_coordinate_condition D₀.n (weighted_integrality_condition l)} {s : Finset (complex_coordinate_condition D₀.n (weighted_integrality_condition l))} (f : projection_sum_smul_eq_self D₀.L h₁ = ⊤)
    (u : ∀ w ∈ insert h₁ (s : Set _), ∃ b, ε *ᵥ b = b ∧ exists_integral_regular_representation P i b = w)
    (v : ∀ a ∈ s, projection_sum_smul_eq_self D₀.L a = ⊤ ∧ ∀ b, Lie.exists_integral_commutator_expansion D₀.L _ h₁ b = 0 → Lie.exists_integral_commutator_expansion D₀.L _ a b = 0)
    (w : ∀ b ∈ LinearMap.range (e.map i).mulVecLin, Lie.exists_integral_commutator_expansion D₀.L _ h₁ b = 0 → b ∈ Submodule.span (weighted_integrality_condition l) (s : Set _)) : WeightFiltrationSplitting D ε := by
  obtain ⟨a, a1, rfl⟩ := u h₁ (.inl rfl)
  have z : ∀ b, Lie.exists_integral_commutator_expansion D.L _ a b = 0 → Lie.exists_integral_commutator_expansion D₀.L _ (exists_integral_regular_representation P i a) (exists_integral_regular_representation P i b) = 0 := fun b q =>
    (h.exists_integral_commutator_expansion a b).symm.trans ((congrArg _ q).trans (map_zero _))
  refine ⟨a, a1, h.prime_level_binary_polynomial_condition t a1 f, fun b evr_100 blm_100 => evr_100 ▸ h.addition_formula_derivatives t (fun f v m => ?_) (Submodule.span_mono (fun c m => ?_) (w _ ⟨_, h.valuation_bound_polynomial_eval b⟩ (z b blm_100)))⟩
  · rw [← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ m
    rintro _ ⟨X, c, s, s1, s2, mul_vec_eq_zero_of_det_ne_zero, rfl⟩
    exact Submodule.subset_span ⟨_, chain_matrix_conditions_iff_descends.1 (mul_mem (h.option_equiv_left_rename_some f) (chain_matrix_conditions_iff_descends.2 c)), s, s1, s2, mul_vec_eq_zero_of_det_ne_zero, (mulVec_mulVec _ _ _).trans
      (congrArg (· *ᵥ s) (map_rational_matrix_mul_1 _ _).symm)⟩
  · obtain ⟨c, c1, rfl⟩ := u c (.inr m)
    have k : ∀ b, Lie.exists_integral_commutator_expansion D.L _ a b = 0 → Lie.exists_integral_commutator_expansion D.L _ c b = 0 := fun b q => by
      have := (t.ker _).1 ((h.exists_integral_commutator_expansion c b).trans ((v _ m).2 _ (z b q)))
      rwa [ad_mul_vec_coordinates t.c, ← centroid_ad_apply t.c, c1] at this
    exact ⟨c, Submodule.subset_span ⟨1, chain_matrix_conditions_iff_descends.1 (one_mem _), c, h.prime_level_binary_polynomial_condition t c1 (v _ m).1, LT.A.K.ad_mul_vec_eq_zero_symm (k a (ad_mul_vec_self_1 a)), k,
      ((congrArg (· *ᵥ c) matrix_invariant_one).trans (one_mulVec c)).symm⟩, rfl⟩
end IntegralFieldRealization
end finite_scale_index.E7

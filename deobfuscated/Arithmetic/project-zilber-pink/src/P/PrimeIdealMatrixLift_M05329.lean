import P.AffineLieMorphism_M73150

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.PolynomialIdeal_4
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
open growth_subalgebra (G HomogeneousMonomialCircuit SeparatedWeightHypotheses)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : transform_compatible n A}
variable {m : ℕ} {R : Type} [CommRing R] {φ : A →+* A} {u u' : transform_compatible n A}

theorem controlled_fiber_map_comp_1 {a : ScaledLaurentMonomialData n m R} {ψ : B →+* B} {x : R →+* A} (h : ControlledFiberMap p H a φ x g) (f : A →+* B) (e : f.comp φ = ψ.comp f) :
    ControlledFiberMap p H a ψ (f.comp x) (g.map f) := by
  obtain ⟨Y, ⟨h1, q, h2, h3⟩, rfl⟩ := h
  rw [ControlledFiberMap, ← RingHom.comp_assoc x f ψ, ← e]
  refine ⟨Y.map f, ⟨fun r => Set.mem_of_eq_of_mem (map_sub f _ _).symm (pm f (h1 r)), fun J => f (q J), fun J => by simpa using congrArg f (h2 J),
    fun k => (h3 k).mono fun N h i j => ?_⟩, Matrix.map_mul⟩
  simpa [Matrix.sum_apply] using analytic_slice_decomposition.map_mem_ideal_pow (pm f) (h i j)
theorem mul_right_cancel_of_regular (d : IsUnit u.det) (e : g * u = g' * u) : g = g' := ((isUnit_iff_isUnit_det _).2 d).mul_right_cancel e
theorem directional_derivative_ad_mul_vec (d : DualDerivationBasis A) (x : complex_coordinate_condition n A) : (ad H.L A x).map d = ad H.L A (d ∘ x) := Matrix.ext fun i j => by
  simp [ad_entry, mul_comm]
theorem integral_log_derivative_matrix (γ : SeparatedWeightHypotheses H A) (a : ProductFieldAutomorphism H.L g) (d : DualDerivationBasis A) : ∃ y, g⁻¹ * g.map d = ad H.L A y := γ.toPairedRepresentationBounds.paired_bounds_of_parity_reduction fun i => by
  have v := analytic_at_det_of_entries (transform_top_iff_automorphism.2 a)
  have z : d ∘ (Pi.single i 1 : complex_coordinate_condition n A) = 0 := funext fun j => by by_cases e : j = i <;> simp [e]
  have y : d ∘ (g *ᵥ Pi.single i 1) = g.map d *ᵥ Pi.single i 1 := funext fun j => by simp
  have := congrArg (·.map d) (a.2 (Pi.single i 1))
  simp only [derivation_bound_of_indicator_decomposition, directional_derivative_ad_mul_vec, z, y, L.ad_zero_2, mul_zero, add_zero] at this
  rw [← mulVec_mulVec, L.SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq (eval_fixed_of_mem (transform_top_iff_automorphism.2 a)).1.2 (nonsing_inv_mul _ v), mul_assoc, mul_assoc, this,
    L.SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq a.2 (mul_nonsing_inv _ v), mul_add, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ v, add_sub_cancel_right]
theorem affine_relation_bifiltration_transfer (γ : SeparatedWeightHypotheses H A) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {b : ScaledLaurentMonomialData n m A} (o : b.AffineRelationSystem p H μ ⊤)
    (ch : ∀ (x : A →+* A) (d : DualDerivationBasis A) f, d (x f) = ∑ i, x (b.d i f) * d (x (b.t i))) (a : ProductFieldAutomorphism H.L g) (f : RingBifiltration H μ g)
    (wn : differential_family_bound p H μ ⊤ g') (e : com_120 b.φ b.G g' g) : ∃ A', ScaledLaurentMonomialData.AffineRelationSystem p H μ ⊤ ⟨b.t, b.d, A', b.φ, g'⟩ ∧
      ∀ (x : A →+* A) d, differential_transform_compatible H b ⟨b.t, b.d, A', b.φ, g'⟩ d x x (g.map x) := by
  have v := analytic_at_det_of_entries (transform_top_iff_automorphism.2 a)
  choose y hy using fun i => integral_log_derivative_matrix γ a (b.d i)
  have E : ∀ i, g.map (b.d i) + g * ad H.L A (b.A i) = ad H.L A (g *ᵥ (y i + b.A i)) * g := fun i => by
    rw [← a.2, L.ad_add_3, ← hy, mul_add, mul_nonsing_inv_cancel_left _ _ v]
  have ComplexMatrixIdentities : ∀ (x : A →+* A) d, differential_transform_compatible H b ⟨b.t, b.d, fun i => g *ᵥ (y i + b.A i), b.φ, g'⟩ d x x (g.map x) := fun x d => by
    have : (g.map x).map d = ∑ j, d (x (b.t j)) • (g.map (b.d j)).map x := Matrix.ext fun r s => by
      rw [Matrix.sum_apply]; exact (ch x d _).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    rw [differential_transform_compatible, this, L.ad_sum_1, L.ad_sum_1, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (·.map x) (E j)
    simp only [Matrix.map_add _ (map_add x), Matrix.map_mul, ← map_matrix_ad] at this
    rw [L.ad_smul_of_comm_ring, L.ad_smul_of_comm_ring, mul_smul_comm, smul_mul_assoc, ← smul_add]
    exact congrArg _ this
  refine ⟨fun i => g *ᵥ (y i + b.A i), ⟨o.pad, o.exists_unique_adic_variable_lift, o.dt, fun _ _ _ => trivial, fun i j => congrFun (sub_eq_zero.1 (γ.toPairedRepresentationBounds.inj
    (y := b.d i ∘ (g *ᵥ (y j + b.A j)) - b.d j ∘ (g *ᵥ (y i + b.A i)) - _) ?_)), ?_, fun i => mul_right_cancel_of_regular v ?_, wn⟩, ComplexMatrixIdentities⟩
  · rw [L.ad_sub_1, L.ad_sub_1, L.ad_mul_vec_eq_commutator, ← directional_derivative_ad_mul_vec, ← directional_derivative_ad_mul_vec, sub_eq_zero]
    refine mul_right_cancel_of_regular v (derivation_commutator_identity (fun x => sub_eq_zero.1 ((Derivation.commutator_apply x).symm.trans ((ch (.id A) _ x).trans
      (Finset.sum_eq_zero fun r _ => ?_)))) (E i) (E j) ?_)
    · simp [Derivation.commutator_apply, o.dt, apply_ite (b.d i), apply_ite (b.d j)]
    · rw [directional_derivative_ad_mul_vec, directional_derivative_ad_mul_vec, ← L.ad_mul_vec_eq_commutator, ← L.ad_sub_1]; exact congrArg _ (funext (o.is_algebraic_of_forall_valuation_subrings i j))
  · obtain ⟨ε, hε⟩ := o.translated_coordinate_estimate
    have cont_diff_at_smul_fderiv_apply : ∀ (x : complex_coordinate_condition n A) j, ∑ r, g (ε j) (ε r) * x (ε r) = ∑ s, g (ε j) s * x s := fun x j =>
      Fintype.sum_of_injective (fun r => (ε r).1) (Subtype.val_injective.comp ε.injective) _ _ (fun s z => by
        rw [f _ s ((ε j).2.1.trans_lt (lt_of_le_of_ne (abs_le.1 (w s)).1 fun t =>
          z ⟨ε.symm ⟨s, t.symm, trivial⟩, by simp⟩)), zero_mul]) fun _ => rfl
    have : (of fun i j => (g *ᵥ (y i + b.A i)) (ε j).1) = (of fun i j => b.A i (ε j).1) * (of fun i j => g (ε i) (ε j))ᵀ :=
      Matrix.ext fun i j => (cont_diff_at_smul_fderiv_apply _ j).symm.trans (Finset.sum_congr rfl fun r _ => by
        have distinguished_filtration : ad H.L A (y i) ∈ HomogeneousMonomialCircuit H A (localized_indicator_weight_sub_eq μ) := by
          rw [← hy]
          exact commutes_with_projection.2 (complex_eigenspace_factorization.1 (exists_leibniz_correction (exists_nonzero_product_inv_mem f v) fun r s z => (congrArg (b.d i) (f r s z)).trans (map_zero _)))
        rw [Pi.add_apply, γ.toPairedRepresentationBounds.ultrametric_theta_torsion_criterion distinguished_filtration (i := ε r) fun z => absurd (le_of_le_of_eq z (ε r).2.1 : (0 : ℤ) ≤ -1) (by omega), zero_add]
        exact mul_comm _ _)
    refine ⟨ε, (congrArg (fun M => IsUnit (det M)) this).mpr ?_⟩
    rw [det_mul, det_transpose]
    refine hε.mul (isUnit_det_of_right_inverse (B := of fun i j => g⁻¹ (ε i) (ε j))
      (Matrix.ext fun i j => (cont_diff_at_smul_fderiv_apply (g⁻¹ · (ε j)) i).trans ((congrFun₂ (mul_nonsing_inv g v) _ _).trans ?_)))
    simp [one_apply, Subtype.val_inj]
  · show (g'.map (b.d i) + g' * ad H.L A (g *ᵥ (y i + b.A i))) * g = _ * g' * g
    rw [← connection_mul (E i), mul_assoc _ g' g, show g' * g = _ from e, connection_mul (o.flat i), ← mul_assoc]
    exact congrArg (· * b.G) (ComplexMatrixIdentities b.φ (b.d i))

theorem bilinear_operator_commutes (a : valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) g) : bounded_bilinear_relation_complexity p H μ A * g = g * bounded_bilinear_relation_complexity p H μ A := Matrix.ext fun i j => by
  rw [bounded_bilinear_relation_complexity, diagonal_mul, mul_diagonal, mul_comm]
  by_cases z : g i j = 0
  · rw [z, zero_mul, zero_mul]
  · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (mem_orthogonal_top_iff.1 (a.2 i j z)))]
theorem ring_bifiltration_of_pullback (a : valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) g) : RingBifiltration H μ g := complex_eigenspace_factorization.2 fun i j z => (mem_orthogonal_top_iff.1 (a.2 i j z)).ge
theorem bounded_complexity_ring_bifiltration : RingBifiltration H μ (bounded_bilinear_relation_complexity p H μ A) := complex_eigenspace_factorization.2 (diagonal_germ_bound (zero_mem _) _)
theorem comparison_of_bifiltration (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (P : comm_ring_condition p A) (a : valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) u) (a' : valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) u') (f : RingBifiltration H μ g)
    (e : com_120 φ (bounded_bilinear_relation_complexity p H μ A * u) (bounded_bilinear_relation_complexity p H μ A * u') g) : GermExpressionBound H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) g := by
  have e' : bounded_bilinear_relation_complexity p H μ A * g = u'⁻¹ * (g.map φ * u) * bounded_bilinear_relation_complexity p H μ A := by
    rw [mul_assoc, mul_assoc, ← bilinear_operator_commutes a, ← e, bilinear_operator_commutes a', mul_assoc, nonsing_inv_mul_cancel_left _ _ (analytic_at_det_of_entries a')]
  have : ∀ N, g.map (mk (span {(p : A) ^ N})) ∈ HomogeneousMonomialCircuit H _ (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) := fun N => by
    induction N with
    | zero => exact fun _ _ _ => Ideal.Quotient.eq_zero_iff_mem.2 (by simp)
    | succ N ih =>
      have x : (u'⁻¹ * (g.map φ * u)).map (mk (span {(p : A) ^ N})) ∈ HomogeneousMonomialCircuit H _ (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) := by
        rw [Matrix.map_mul, Matrix.map_mul]
        refine growth_subalgebra.mul_mem_homogeneous_circuit (commutes_with_projection.2 (map_aeval_matrix (eval_fixed_of_mem a') _).2) (growth_subalgebra.mul_mem_homogeneous_circuit (S := growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) (fun i j z => ?_) (commutes_with_projection.2 (map_aeval_matrix a _).2)
          fun _ x _ => add_mem x) fun _ x _ => add_mem x
        exact Ideal.Quotient.eq_zero_iff_dvd _ _ |>.2 (by simpa using map_dvd φ ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 (ih i j z)))
      refine fun i j z => (Ideal.Quotient.eq_zero_iff_dvd _ _).2 ?_
      rcases lt_or_gt_of_ne fun t : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ => z (mem_orthogonal_top_iff.2 (by rw [sub_dotProduct, t, sub_self])) with t | t
      · rw [f i j t]; exact dvd_zero _
      obtain ⟨s, hs⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (x i j z)
      obtain ⟨r, hr⟩ : ∃ r, (1 - H.wt j ⬝ᵥ μ).toNat = (1 - H.wt i ⬝ᵥ μ).toNat + r + 1 :=
        Nat.exists_eq_add_of_lt (by have := (abs_le.1 (w i)).2; omega)
      have := congrFun₂ e' i j
      rw [bounded_bilinear_relation_complexity, diagonal_mul, mul_diagonal, hs, hr] at this
      exact ⟨s * p ^ r, (P.1.pow _).left (this.trans (by ring))⟩
  exact commutes_with_projection.1 fun i j z => power_series_lift_of_generators P fun N => this N i j z
theorem prime_mem_maximal_ideal (P : comm_ring_condition p A) {M : Ideal A} (h : M.IsMaximal) : (p : A) ∈ M := Ideal.mem_sInf.1 (exists_section_derivative_matrix P) ⟨bot_le, h⟩
theorem prime_ideal_matrix_lift (hp : p.Prime) (hc : c < p) (κ : CoordinateComplexityBounds H c) (σ : B →+* B) (Q : comm_ring_condition p B) (m : (differential_lie_comparison_reindex p B).IsMaximal) (j : B →+* A) (P : comm_ring_condition p A)
    (q : (differential_lie_comparison_reindex p A).IsPrime) (a : valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) g) (o : integral_transform_condition H g) {z : transform_compatible n ℤ} (e : val_166 p (k + 1) g (z.map (Int.castRingHom A))) :
    ∃ g' ∈ satisfies_polynomial_system H μ σ, val_166 p (k + 1) g (g'.map j) := by
  obtain ⟨P₀, s⟩ := fixed_ring_prime_power_condition σ Q.1 Q.2
  have γ := (κ.exists_factorial_unit_threshold_of_std _ (is_unit_factorial_of_lt_prime_1 hp hc (exists_section_derivative_matrix P₀))).1
  let τ := j.comp (σ.eqLocus (.id B)).subtype
  have finite_type_countable_fibre_relations : (z.map (Int.castRingHom _)).map τ = z.map (Int.castRingHom A) := Matrix.ext fun _ _ => map_intCast τ _
  obtain ⟨x, b, e'⟩ := exists_congruent_valuation_transform (Λ := growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) (k := k) (g := z.map (Int.castRingHom _)) γ P₀ ((lie_preservation_equations_iff (γ.map (mk _))).1 fun t => by
    have := (lie_preservation_equations_iff ((γ.map τ).map (mk _))).2 (aeval_eq_zero_iff_linear_tests.1 e ▸ map_aeval_matrix a _) t
    rw [map_lie_preservation_equations, ← finite_type_countable_fibre_relations, map_lie_preservation_equations] at this
    rw [map_lie_preservation_equations]
    exact Matrix.ext fun r r' => (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (s _ _ (pow_dvd_of_map_pow_dvd (f := j) m q.ne_top P.1 _ _
      ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 (congrFun₂ this r r')))))
  have e2 : val_166 p (k + 1) g (x.map τ) := valuation_endomorphism_trans e (finite_type_countable_fibre_relations ▸ valuation_endomorphism_condition_symm (map_derivation_matrix_eq_sum_1 e' τ))
  have : IsLocalRing B := .of_unique_max_ideal ⟨_, m, fun M h =>
    (m.eq_of_le h.ne_top ((Ideal.span_singleton_le_iff_mem _).2 (prime_mem_maximal_ideal Q h))).symm⟩
  have v := is_unit_factorial_of_lt_prime_1 hp hc (exists_section_derivative_matrix Q)
  obtain ⟨F, _, _, f, hf⟩ := specialize_of_kernel_inclusion _ q
  have b' := map_aeval_matrix b (σ.eqLocus (.id B)).subtype
  refine ⟨_, ⟨norm_kronecker_eq_mul (κ.exists_factorial_unit_threshold_of_std B v).1 (κ.exists_factorial_unit_threshold_of_std B v).2 (κ.loc B v _ b'.1 F (f.comp j) ?_) b', Matrix.ext fun r r' => (x r r').2⟩, e2⟩
  have := o.2 F f
  rwa [map_eq_of_prime_congruence e2 ((map_natCast f p).symm.trans (hf.ge (Ideal.mem_span_singleton_self _)))] at this
theorem exists_idempotent_of_prime_components (hp : p.Prime) (hc : c < p) (κ : CoordinateComplexityBounds H c) (P : comm_ring_condition p A) (a : ProductFieldAutomorphism H.L g) {ε : Fin m → A}
    (o : CompleteOrthogonalIdempotents ε) (q : ∀ i, (span {(p : A), 1 - ε i}).IsPrime) : ∃ η : A, η * η = η ∧
      ∀ (F : Type) [Field F] (f : A →+* F), (f η ≠ 0 → g.map f ∈ G H ⊤ ⊤) ∧ ((p : F) = 0 → g.map f ∈ G H ⊤ ⊤ → f η ≠ 0) := by
  classical
  have v := is_unit_factorial_of_lt_prime_1 hp hc (exists_section_derivative_matrix P)
  let s := Finset.univ.filter fun i => ∃ (F : Type) (_ : Field F) (f : A →+* F), (p : F) = 0 ∧ f (ε i) ≠ 0 ∧ g.map f ∈ G H ⊤ ⊤
  have t : ∀ {F : Type} [Field F] (f : A →+* F) {i}, f (ε i) ≠ 0 → f (1 - ε i) = 0 := fun f i z =>
    (mul_eq_zero.1 (by rw [← map_mul, (o.idem i).mul_one_sub_self, map_zero])).resolve_left z
  have t' : ∀ {F : Type} [Field F] (f : A →+* F) {i}, f p = 0 → f (1 - ε i) = 0 → span {(p : A), 1 - ε i} ≤ RingHom.ker f :=
    fun f i x y => Ideal.span_le.2 (Set.pair_subset x y)
  refine ⟨∑ i ∈ s, ε i, o.isIdempotentElem_sum, fun F _ f => ⟨fun z => ?_, fun z h e => ?_⟩⟩
  · obtain ⟨i, hi, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (map_sum f ε s ▸ z)
    obtain ⟨F₀, _, f₀, x1, deformed_anticommutator, cubic_parameter_bound⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ (RingHom.ker_isPrime f).ne_top
    obtain ⟨F₁, _, _, f₁, rfl⟩ := specialize_of_kernel_inclusion M hM.isPrime
    exact κ.linear_dependence_of_minpoly_degree_bound v a (RingHom.ker_isPrime f) le (fun _ => id)
      (κ.linear_dependence_of_minpoly_degree_bound v a (q i) (t' f₀ ((map_natCast f₀ p).trans x1) (t f₀ deformed_anticommutator)) (t' f₁ (prime_mem_maximal_ideal P hM) (le (t f z))) cubic_parameter_bound)
  · obtain ⟨i, -, x⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun i => f (ε i))
      (by rw [← map_sum, o.complete, map_one]; exact one_ne_zero)
    exact x (by rw [← o.mul_sum_of_mem (s := s) (Finset.mem_filter.2 ⟨Finset.mem_univ i, F, _, f, z, x, h⟩), map_mul, e, mul_zero])

end finite_scale_index.period_coordinate_list.PolynomialIdeal_4

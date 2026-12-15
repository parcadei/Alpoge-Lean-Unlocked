import P.IsIntegralOfPrimeLocalTests_M05561
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
variable {ν ρ : Fin l → ℤ} {Λ Λ' : IntegralLieBracketBasis l} {S : Set (Fin l → ℤ)} {g g' M : transform_compatible n R} {y d : complex_coordinate_condition n R} {w w' : complex_vector_locus l}

theorem Std.mem_comap_height_bound (σ : Std H) (Λ ρ ν) : ∃ ω ∈ wronskian_linear_combination_eventually H Λ, ∀ v, AlgebraicCoordinateData H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : Fin n × Fin n => H.wt p.1 ⬝ᵥ ρ * H.wt p.2 ⬝ᵥ ν
  obtain ⟨_, ⟨ω, h, rfl⟩, homogeneous_relation_matrix⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ ω ∈ wronskian_linear_combination_eventually H Λ, ∑ a, H.wt a ⬝ᵥ ρ * ω (H.wt a) ⬝ᵥ ν = z)
    ⟨∑ _a : Fin n, M, by
      rintro _ ⟨ω, h, rfl⟩
      exact Finset.sum_le_sum fun a _ => by obtain ⟨b, e⟩ := (σ.weight_range_and_lattice_congruence h).1 _ ⟨a, rfl⟩; exact e ▸ hM (a, b)⟩ ⟨_, 1, one_mem _, rfl⟩
  refine ⟨ω, h, fun v p => ?_⟩
  obtain ⟨i, rfl⟩ := p.1
  obtain ⟨j, m, μ, c⟩ := σ.lie_compatible_of_orthogonal_splitting p.eval_ne_zero_iff_eventually
  have := homogeneous_relation_matrix _ ⟨_, mul_mem h (cusp_norm_mem_wronskian c p.2.1), rfl⟩
  simp only [Module.End.mul_apply, cusp_projection_eq, map_sub, map_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, mul_comm (_ ⬝ᵥ ρ) (_ ⬝ᵥ μ), sub_le_self_iff] at this
  exact (mul_nonneg_iff_of_pos_left (by have := c.weight_pairing_identity ρ; have := mul_pos c.localized_indicator_weight_sub_eq p.2.2; omega)).1 this
theorem Std.ext_on_weights (σ : Std H) (h : ∀ b, w (H.wt b) = w' (H.wt b)) : w = w' := AddEquiv.ext fun v => by
  rw [pi_eq_sum_univ' v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by obtain ⟨b, e⟩ := σ.base.1 k; rw [map_zsmul, map_zsmul, ← e, h]
theorem Std.exists_ad_parameter (σ : Std H) (hy : y ∈ integer_relation_submodule H R {0}) : ∃ t, ad H.L R y = coefficient_bound_of_algebraic_independence H t := by
  choose s hs using σ.base.1
  refine ⟨fun k => ∑ i, y i * H.L.c i (s k) (s k), (adjoint_eq_diagonal_1 hy).trans (congrArg _ (funext fun a => ?_))⟩
  simp only [dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => (em (H.wt i = 0)).elim (fun f => ?_) fun f => by simp [hy i f]
  obtain ⟨t, ht⟩ := σ.polynomial_expression_bound_map_of_monomials (y := Pi.single i 1) (single_mem_relation_submodule (S := {0}) f)
  have e : ∀ a, (H.L.c i a a : ℝ) = ∑ k, H.wt a k * t k := fun a => by simpa [coeff_derivative_recurrence, coefficient_bound_of_algebraic_independence, dotProduct] using congrFun₂ ht a a
  rw [show H.L.c i a a = ∑ k, H.wt a k * H.L.c i (s k) (s k) from Int.cast_injective (α := ℝ) (by simp [e, hs, Pi.single_apply])]
  simp [Finset.mul_sum, mul_left_comm]
theorem mul_mem_group_of_weight_map (δ : SeparatedWeightBounds H R) (hm : SurjectiveParabolicLieEndomorphism H.L g) (e : g * g' = 1) (h : Mat_100 H w g) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b))
    (hΛ : ∀ b, H.wt b ∈ Λ → w (H.wt b) ∈ Λ') {k} (hk : k ∈ G H Λ ⊤) : g * k * g' ∈ G H Λ' ⊤ :=
  have e' := mul_eq_one_comm.1 e
  have q : ∀ a b, g * a * g' * (g * b * g') = g * (a * b) * g' := fun a b => by simp only [mul_assoc, ← mul_assoc g' g, e', one_mul]
  binary_lie_comparison_property.group_generator_induction (P := fun k => g * k * g' ∈ G H Λ' ⊤) (fun u _ => mem_group_of_mem_torus (δ.tor ((hm.mul (binary_lie_comparison_property.torus_action_is_parabolic u)).mul (hm.exi_104 e))
      ((q _ _).trans (by rw [binary_lie_comparison_property.germ_inverse_identities, mul_one, e])) (fun a b f => (h.mul (binary_lie_comparison_property.rational_adjoint_span_of_mem (binary_lie_comparison_property.unit_parameter_mem_torus u))).mul (h.exi_104 e) a b
        (by simpa [sub_eq_zero] using f)) fun _ => trivial))
    (fun i a b c _ => by
      obtain ⟨j, f⟩ := hw i
      rw [h.conj hm a f, mul_assoc, e, mul_one]
      exact root_element_mem_1 (f ▸ (map_ne_zero_iff w w.injective).2 a) (f ▸ hΛ i b) trivial) (fun a b c d => q a b ▸ mul_mem c d) hk
theorem pow_mem_homogeneous_circuit (h : M - diagonal d ∈ HomogeneousMonomialCircuit H R (subgroup_coefficient_ring ρ)) (k : ℕ) : M ^ k - diagonal d ^ k ∈ HomogeneousMonomialCircuit H R (subgroup_coefficient_ring ρ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show M ^ (k + 1) - diagonal d ^ (k + 1) = (M ^ k - diagonal d ^ k) * (M - diagonal d) + (M ^ k - diagonal d ^ k) * diagonal d +
      diagonal d ^ k * (M - diagonal d) by rw [pow_succ, pow_succ]; noncomm_ring]
    exact add_mem (add_mem (mul_mem_homogeneous_circuit ih h fun v a w b => (add_pos a b).trans_eq (add_dotProduct v w ρ).symm)
      (mul_mem_homogeneous_circuit ih (diagonal_mem_of_zero_mem (S := {0}) rfl d) (by rintro v a _ rfl; rwa [add_zero])))
      (mul_mem_homogeneous_circuit (diagonal_pow d k ▸ diagonal_mem_of_zero_mem (S := {0}) rfl _) h (by rintro _ rfl v a; rwa [zero_add]))
theorem nilpotent_of_homogeneous_circuit (h : M ∈ HomogeneousMonomialCircuit H R (subgroup_coefficient_ring ρ)) : IsNilpotent M := by
  have h0 : M ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining Set.univ ρ 0) := directional_difference_le_succ h fun _ a => ⟨trivial, a⟩
  have : ∀ k, M ^ (k + 1) ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining Set.univ ρ k) := fun k => by
    induction k with
    | zero => rwa [zero_add, pow_one]
    | succ k ih => rw [pow_succ]; exact monomial_circuit_mul (S := Set.univ) (j := k) (k := 0) (fun _ _ _ _ => trivial) ih h0
  obtain ⟨k, hk⟩ := Finite.exists_le fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ρ).toNat
  exact ⟨k + 1, Matrix.ext fun a b => this k a b fun c => c.2.not_ge (Int.toNat_le.1 (hk (a, b)))⟩
theorem exists_relation_mod_coefficient_ring (r : BoundedProductRing H ⊤ ρ) (hy : y ∈ integer_relation_submodule H R (PeriodGrowthBounds ρ)) : ∃ h ∈ integer_relation_submodule H R {0}, y - h ∈ integer_relation_submodule H R (subgroup_coefficient_ring ρ) := by
  obtain ⟨v, a, b, c⟩ := relation_submodule_transfer (H := H) {0} y
  refine ⟨v, a, neg_sub v y ▸ neg_mem fun i f => (em (H.wt i = 0)).elim (fun e => b i (not_not.2 e)) fun e => ?_⟩
  exact sub_mem (c _ hy) hy i fun t => f (lt_of_le_of_ne t (r i e trivial).symm : 0 < H.wt i ⬝ᵥ ρ)
theorem PairedRepresentationBounds.mem_integer_relations_of_nilpotent [IsReduced R] (γ : PairedRepresentationBounds H R) (r : BoundedProductRing H ⊤ ρ) (hy : y ∈ integer_relation_submodule H R (PeriodGrowthBounds ρ)) (h : IsNilpotent (ad H.L R y)) : y ∈ integer_relation_submodule H R (subgroup_coefficient_ring ρ) := by
  obtain ⟨v, a, b⟩ := exists_relation_mod_coefficient_ring r hy
  obtain ⟨k, hk⟩ := h
  have := ad_mem_of_support_subset b
  rw [ad_sub_1, adjoint_eq_diagonal_1 a] at this
  rwa [γ.inj ((adjoint_eq_diagonal_1 a).trans (diagonal_eq_zero.2 (funext fun s => IsNilpotent.eq_zero ⟨k, by
    simpa [hk, diagonal_pow] using pow_mem_homogeneous_circuit this k s s (by simp [subgroup_coefficient_ring])⟩))), sub_zero] at b
theorem PairedRepresentationBounds.eq_zero_of_nilpotent_ad [IsReduced R] (γ : PairedRepresentationBounds H R) (hy : y ∈ integer_relation_submodule H R {0}) (h : IsNilpotent (ad H.L R y)) : y = 0 :=
  γ.inj ((adjoint_eq_diagonal_1 hy).trans (diagonal_eq_zero.2 (funext fun s => IsNilpotent.eq_zero (h.imp fun k hk => by
    simpa [adjoint_eq_diagonal_1 hy, diagonal_pow] using congrFun₂ hk s s))))
theorem PairedRepresentationBounds.ske_100 (γ : PairedRepresentationBounds H R) (h : ∀ a, -H.wt a ∉ S → (finite_scale_index.scaled_mul_mem_filtration H.L R *ᵥ y) a = 0) : y ∈ integer_relation_submodule H R S := by
  obtain ⟨v, v1, v2, -⟩ := relation_submodule_transfer (H := H) S y
  rwa [← sub_eq_zero.1 (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.scaled_mul_mem_filtration) (a₂ := 0) (funext fun a => ?_) : v - y = 0)]
  rw [mulVec_zero, Pi.zero_apply]
  exact (em _).elim (fun f => kronecker_mul_vec_apply_1 v2 (not_not.2 f)) fun f => by rw [mulVec_sub, Pi.sub_apply, kronecker_mul_vec_apply_1 v1 f, h a f, sub_zero]
theorem det_pairing_change_frame (hm : SurjectiveParabolicLieEndomorphism H.L g) (e : g * g' = 1) (v y : complex_coordinate_condition n R) : (g *ᵥ v) ⬝ᵥ scaled_mul_mem_filtration H.L R *ᵥ y = v ⬝ᵥ scaled_mul_mem_filtration H.L R *ᵥ g' *ᵥ y := by
  conv_rhs => rw [← hm.scaled_mul_mem_filtration e, mulVec_mulVec, mul_assoc, e, mul_one, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem is_nilpotent_ad_mul_vec (hm : SurjectiveParabolicLieEndomorphism H.L g) (e : g * g' = 1) (h : IsNilpotent (ad H.L R y)) : IsNilpotent (ad H.L R (g *ᵥ y)) :=
  h.imp fun k hk => by rw [← mul_one (_ ^ k), ← e, ← mul_assoc, ← (SemiconjBy.pow_right (hm y) k).eq, hk, mul_zero, zero_mul]
variable (H R) in
def ConvexEquivariantParametrization : Prop := ∀ (f : Fin l → Fin n) a b k, (H.wt a - H.wt b ᵥ* of fun j => H.wt (f j)) k ≠ 0 →
  IsUnit (((H.wt a - H.wt b ᵥ* of fun j => H.wt (f j)) k : ℤ) : R)
theorem exists_parametrization_ker_eq_prime : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → ConvexEquivariantParametrization H R :=
  (Finite.exists_le fun p : (Fin l → Fin n) × Fin n × Fin n × Fin l =>
    ((H.wt p.2.1 - H.wt p.2.2.1 ᵥ* of fun j => H.wt (p.1 j)) p.2.2.2).natAbs).imp fun _ h _ e _ _ u f a b k z =>
      abs_val_eq_one_of_valuation_eq_one u z ((h (f, a, b, k)).trans e)

variable {k : Type} [Field k] {g g' : transform_compatible n k}
theorem PairedRepresentationBounds.analytic_bound_of_small_range (γ : PairedRepresentationBounds H k) {W : Submodule k (complex_coordinate_condition n k)} {y} (h : ∀ v, (∀ w ∈ W, w ⬝ᵥ finite_scale_index.scaled_mul_mem_filtration H.L k *ᵥ v = 0) → y ⬝ᵥ finite_scale_index.scaled_mul_mem_filtration H.L k *ᵥ v = 0) :
    y ∈ W := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W y).1 fun f hf => by
  obtain ⟨v, wed_100⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 γ.scaled_mul_mem_filtration) fun i => f (Pi.single i 1)
  have : ∀ w, w ⬝ᵥ finite_scale_index.scaled_mul_mem_filtration H.L k *ᵥ v = f w := fun w => by
    conv_rhs => rw [pi_eq_sum_univ' w, map_sum]
    simp only [wed_100, dotProduct, map_smul, smul_eq_mul]
  exact this y ▸ h v fun w a => (this w).trans ((Submodule.mem_dualAnnihilator f).1 hf w a)
theorem SeparatedWeightHypotheses.exists_integral_weight_transform (γ : SeparatedWeightHypotheses H k) (μ : ConvexEquivariantParametrization H k) (hm : SurjectiveParabolicLieEndomorphism H.L g) (e : g * g' = 1) (p : g' ∈ preserves_product_and_polynomial H k {0}) :
    ∃ V : Matrix (Fin l) (Fin l) ℤ, ∀ a b, g a b ≠ 0 → H.wt a = H.wt b ᵥ* V := by
  choose s hs using γ.exists_uniformization_lattice.base.1
  choose f hf using fun j => binary_lie_comparison_property.exists_ne_zero_in_column e (s j)
  refine ⟨of fun j => H.wt (f j), fun a b h => sub_eq_zero.1 (funext fun i => by_contra fun z => (μ f a b i z).ne_zero ?_)⟩
  obtain ⟨y, hy⟩ := γ.paired_bounds_of_parity_reduction (coefficient_commutator_identity (Pi.single i 1))
  obtain ⟨t, ht⟩ := γ.exists_uniformization_lattice.exists_ad_parameter (p y fun _ => γ.ultrametric_theta_torsion_criterion (hy ▸ coefficient_mem_monomial_circuit _))
  have q : ∀ a b, g a b ≠ 0 → (H.wt a i : k) = ∑ j, H.wt b j * t j := fun a b h => mul_left_cancel₀ h (by
    have := congrFun₂ (hm (g' *ᵥ y)) a b
    rw [mulVec_mulVec, e, one_mulVec, ← hy, ht, coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, mul_diagonal, diagonal_mul, dotProduct_single_one] at this
    exact (mul_comm _ _).trans this.symm)
  simp [vecMul, dotProduct, q a b h, q _ _ (hf _), hs, Pi.single_apply]
theorem SeparatedWeightHypotheses.compare_compatible_matrix_images (γ : SeparatedWeightHypotheses H k) (μ : ConvexEquivariantParametrization H k) (hm : SurjectiveParabolicLieEndomorphism H.L g) (e : g * g' = 1) (p : g ∈ preserves_product_and_polynomial H k {0}) (p' : g' ∈ preserves_product_and_polynomial H k {0}) : ∃ w, Mat_100 H w g := by
  obtain ⟨V, h⟩ := γ.exists_integral_weight_transform μ hm e p'
  obtain ⟨V', h'⟩ := γ.exists_integral_weight_transform μ (hm.exi_104 e) (mul_eq_one_comm.1 e) p
  have v : V' * V = 1 := Matrix.ext fun i j => by
    obtain ⟨a, ha⟩ := γ.exists_uniformization_lattice.base.1 i
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Matrix.mul_apply.symm.trans (congrFun₂ e a a)).trans_ne (by simp))
    have := h a b (left_ne_zero_of_mul hb)
    rw [h' b a (right_ne_zero_of_mul hb), vecMul_vecMul, ha, single_one_vecMul] at this
    exact (congrFun this j).symm.trans (by simp [Pi.single_apply, one_apply, eq_comm])
  exact ⟨⟨⟨(· ᵥ* V), (· ᵥ* V'), fun a => by simp [mul_eq_one_comm.1 v], fun a => by simp [v]⟩, fun a b => add_vecMul V a b⟩,
    fun a b f => by_contra fun z => f (h a b z)⟩
theorem PairedRepresentationBounds.exists_relation_of_orthogonal_containment (γ : PairedRepresentationBounds H k) (r : BoundedProductRing H ⊤ ρ) {Q P : Submodule k (complex_coordinate_condition n k)} (padic_value_prime_zpow : ∀ z ∈ Q, IsNilpotent (ad H.L k z))
    (o' : ∀ v, (∀ w ∈ Q, w ⬝ᵥ finite_scale_index.scaled_mul_mem_filtration H.L k *ᵥ v = 0) → v ∈ P) {h} (h0 : h ∈ integer_relation_submodule H k {0}) : ∃ y, y - h ∈ integer_relation_submodule H k (subgroup_coefficient_ring ρ) ∧ y ∈ P := by
  have o : ∀ v, (∀ w ∈ integer_relation_submodule H k (subgroup_coefficient_ring ρ), w ⬝ᵥ finite_scale_index.scaled_mul_mem_filtration H.L k *ᵥ v = 0) → v ∈ integer_relation_submodule H k (PeriodGrowthBounds ρ) := fun v a => γ.ske_100 fun b c => by
    simpa using a _ (single_mem_relation_submodule (b := b) (by simpa [PeriodGrowthBounds, subgroup_coefficient_ring] using c))
  obtain ⟨z, a, y, b, c⟩ := Submodule.mem_sup.1 (γ.analytic_bound_of_small_range (y := h) (W := integer_relation_submodule H k (subgroup_coefficient_ring ρ) ⊔ integer_relation_submodule H k (PeriodGrowthBounds ρ) ⊓ P) fun v wed_100 => by
      obtain ⟨p, p1, q, bracket_quadratic_form_le, rfl⟩ := Submodule.mem_sup.1 (γ.analytic_bound_of_small_range (y := v) (W := integer_relation_submodule H k (subgroup_coefficient_ring ρ) ⊔ Q)
        fun t ht => (scaled_pairing_comm _ _).trans (wed_100 t (Submodule.mem_sup_right ⟨o t fun w a => ht w (Submodule.mem_sup_left a),
          o' _ fun w a => ht _ (Submodule.mem_sup_right a)⟩)))
      have p2 : p ∈ integer_relation_submodule H k (PeriodGrowthBounds ρ) := fun i a => p1 i fun b => a (le_of_lt b : 0 ≤ H.wt i ⬝ᵥ ρ)
      have := add_mem p1 (γ.mem_integer_relations_of_nilpotent r ((add_mem_cancel_left p2).1
        (o _ fun w a => wed_100 w (Submodule.mem_sup_left a))) (padic_value_prime_zpow q bracket_quadratic_form_le))
      exact Finset.sum_eq_zero fun a _ => (em (H.wt a = 0)).elim (fun c => mul_eq_zero_of_right _ (kronecker_mul_vec_apply_1 this (by simp [c, subgroup_coefficient_ring])))
        fun c => mul_eq_zero_of_left (h0 a c) _)
  exact ⟨y, by rw [← c, sub_add_cancel_right]; exact neg_mem a, b.2⟩
theorem PairedRepresentationBounds.equivariant_prime_family_bound (γ : PairedRepresentationBounds H k) (r : BoundedProductRing H ⊤ ρ) (hm : SurjectiveParabolicLieEndomorphism H.L g) (e : g * g' = 1) {h} (h0 : h ∈ integer_relation_submodule H k {0}) :
    ∃ y, y - h ∈ integer_relation_submodule H k (subgroup_coefficient_ring ρ) ∧ g' *ᵥ y ∈ integer_relation_submodule H k (PeriodGrowthBounds ρ) :=
  γ.exists_relation_of_orthogonal_containment r (Q := (integer_relation_submodule H k (subgroup_coefficient_ring ρ)).map g.mulVecLin) (P := (integer_relation_submodule H k (PeriodGrowthBounds ρ)).comap g'.mulVecLin)
    (by rintro _ ⟨q, a, rfl⟩; exact is_nilpotent_ad_mul_vec hm e (nilpotent_of_homogeneous_circuit (ad_mem_of_support_subset a))) (fun v a => γ.ske_100 fun b c => by
      rw [← single_one_dotProduct b (_ *ᵥ _)]
      exact (det_pairing_change_frame hm e _ v).symm.trans (a _ ⟨_, single_mem_relation_submodule (b := b) (by simpa [PeriodGrowthBounds, subgroup_coefficient_ring] using c), rfl⟩)) h0
theorem SeparatedWeightHypotheses.exists_weight_subgroup_factorization (γ : SeparatedWeightHypotheses H k) (μ : ConvexEquivariantParametrization H k) (r : BoundedProductRing H ⊤ ρ) (hm : SurjectiveParabolicLieEndomorphism H.L g) (e : g * g' = 1) (p : g' ∈ preserves_product_and_polynomial H k Λ)
    (p' : g' ∈ preserves_product_and_polynomial H k (Λ : Set _)ᶜ) : ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ, ∃ u' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ, ∃ w, Mat_100 H w (u * g * u') := by
  obtain ⟨h, d, hd, h0, d1, -⟩ := γ.derivation_frame_base_change
  obtain ⟨frame_residual, x1, deformed_anticommutator⟩ := γ.equivariant_prime_family_bound r hm e h0
  obtain ⟨y, cubic_parameter_bound, delta_le_initial_mul_pow_two, -⟩ := relation_submodule_transfer (H := H) Λ frame_residual
  have z0 : ∀ {h : complex_coordinate_condition n k}, h ∈ integer_relation_submodule H k {0} → h ∈ integer_relation_submodule H k Λ := fun a b c => a b fun f => c (f ▸ zero_mem Λ)
  have distinguished_value_2 := p y cubic_parameter_bound
  have y2 : g' *ᵥ y ∈ integer_relation_submodule H k (PeriodGrowthBounds ρ) := fun a f => (em (H.wt a ∈ Λ)).elim (fun t => by
    rw [← sub_add_cancel y frame_residual, mulVec_add, Pi.add_apply, deformed_anticommutator a f, p' _ delta_le_initial_mul_pow_two a (not_not.2 t), add_zero]) (distinguished_value_2 a)
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := γ.affine_relation_arithmetic_action (Λ := Λ) (ν := ρ) (y := y) hd h0 (fun a f => d1 a (ne_zero_of_mem_transport f)) fun a f => (em (H.wt a ∈ Λ)).elim (fun t => by
    rw [← sub_add_sub_cancel y frame_residual, Pi.add_apply, x1 a fun b => f ⟨t, b⟩, delta_le_initial_mul_pow_two a (not_not.2 t), add_zero]) (sub_mem cubic_parameter_bound (z0 h0) a)
  obtain ⟨u', triple_sub_one_mul_eq_zero, u4, h_loc_20248⟩ := γ.exists_right_inverse u1
  have m1 := (γ.padic_subfield_iff_matrix_identities.1 u1).1.mul hm
  have e1 := binary_lie_comparison_property.mul_reverse_mul_eq_one u4 e
  have h_le_4472 : (u * g) *ᵥ g' *ᵥ y = h := by rw [mulVec_mulVec, mul_assoc, e, mul_one, mem_subfield_of_algebraic_sequence]
  generalize g' *ᵥ y = y at y2 h_le_4472 distinguished_value_2
  obtain ⟨h', a1, a2⟩ := exists_relation_mod_coefficient_ring r y2
  obtain ⟨t, ht⟩ := γ.exists_uniformization_lattice.exists_ad_parameter a1
  have d2 : ∀ a, 0 < H.wt a ⬝ᵥ ρ → IsUnit ((fun j => (H.wt a j : k)) ⬝ᵥ t) := fun a f => by
    have st : ∀ v ∈ integer_relation_submodule H k {v | H.wt a ⬝ᵥ ρ ≤ v ⬝ᵥ ρ}, (ad H.L k y).mulVecLin v ∈ integer_relation_submodule H k {v | H.wt a ⬝ᵥ ρ ≤ v ⬝ᵥ ρ} := fun v b =>
      mul_vec_mem_weight_submodule (ad_mem_of_support_subset y2) b fun p c q f => (le_add_of_nonneg_of_le c f).trans_eq (add_dotProduct p q ρ).symm
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((ad H.L k y).mulVecLin.restrict st)).2
      fun v z => Subtype.ext (by
        have map_zeta_ratio_inv_action := m1.exists_integral_commutator_expansion y v
        rw [show ad H.L k y *ᵥ v.1 = 0 from congrArg Subtype.val z, mulVec_zero, h_le_4472, hd] at map_zeta_ratio_inv_action
        have determinant_product_equations_of_fintype : (u * g) *ᵥ v.1 ∈ integer_relation_submodule H k {0} := fun b c => (d1 b c).mul_right_eq_zero.1 ((mulVec_diagonal _ _ b).symm.trans (congrFun map_zeta_ratio_inv_action b).symm)
        have unit_equation_ratio_height_le := γ.eq_zero_of_nilpotent_ad determinant_product_equations_of_fintype (is_nilpotent_ad_mul_vec m1 e1 (nilpotent_of_homogeneous_circuit (ρ := ρ) (ad_mem_of_support_subset fun b c => v.2 b fun p => c (f.trans_le p))))
        rw [← one_mulVec v.1, ← mul_eq_one_comm.1 e1, ← mulVec_mulVec, unit_equation_ratio_height_le, mulVec_zero]; rfl)) ⟨_, single_mem_relation_submodule (b := a) (le_refl (H.wt a ⬝ᵥ ρ))⟩
    have := mul_vec_mem_weight_submodule (S'' := {v | H.wt a ⬝ᵥ ρ < v ⬝ᵥ ρ}) (ad_mem_of_support_subset a2) v1
      (fun p c q f => (lt_add_of_pos_of_le c f).trans_eq (add_dotProduct p q ρ).symm) a (lt_irrefl (H.wt a ⬝ᵥ ρ))
    rw [ad_sub_1, sub_mulVec, show ad H.L k y *ᵥ v = Pi.single a 1 from congrArg Subtype.val v2, ht, coefficient_bound_of_algebraic_independence, Pi.sub_apply, mulVec_diagonal,
      Pi.single_eq_same, sub_eq_zero] at this
    exact IsUnit.of_mul_eq_one _ this.symm
  obtain ⟨v, v1, v2⟩ := γ.affine_relation_arithmetic_action (Λ := Λ) (ν := ρ) (y := y) ht a1 (fun a f => d2 a f.2) fun a f =>
    (em (H.wt a ∈ Λ)).elim (fun t => a2 a fun b => f ⟨t, b⟩) (sub_mem distinguished_value_2 (z0 a1) a)
  obtain ⟨v', v3, le_mul_pow_succ_of_div_le, integer_height_one_prime⟩ := γ.exists_right_inverse v1
  have dot_product_singleton_words := m1.mul (γ.padic_subfield_iff_matrix_identities.1 v3).1
  have e2 := binary_lie_comparison_property.mul_reverse_mul_eq_one e1 integer_height_one_prime
  have q := dot_product_singleton_words h'
  rw [← v2, mulVec_mulVec, mul_assoc _ v' v, integer_height_one_prime, mul_one, h_le_4472, v2, ht, hd, coefficient_bound_of_algebraic_independence] at q
  have q' := congrArg (fun M => v * (g' * u') * M * (v * (g' * u'))) q
  simp only [← mul_assoc (v * (g' * u')) (u * g * v'), mul_eq_one_comm.1 e2, one_mul] at q'
  rw [mul_assoc _ (diagonal d * _), mul_assoc (diagonal d), e2, mul_one] at q'
  have d0 : ∀ a, H.wt a = 0 → d a = 0 := fun a f => by
    obtain ⟨s, hs⟩ := γ.exists_uniformization_lattice.exists_ad_parameter h0
    simp [congrFun (diagonal_injective (hd.symm.trans hs)) a, f, dotProduct]
  refine ⟨u, u1, v', v3, γ.compare_compatible_matrix_images μ dot_product_singleton_words e2 (off_diagonal_corner_vanishing.2 fun a b p f => (d1 a p).mul_right_eq_zero.1 ?_) (off_diagonal_corner_vanishing.2 fun a b p f => ?_)⟩
  · simpa [show H.wt b = 0 from f, dotProduct, -mul_eq_zero] using (congrFun₂ q a b).symm
  · have := congrFun₂ q' a b
    rw [mul_diagonal, diagonal_mul, d0 b f, mul_zero] at this
    refine (IsUnit.mul_right_eq_zero ?_).1 this
    obtain ⟨j, _, _, c⟩ := γ.exists_uniformization_lattice.lie_compatible_of_orthogonal_splitting p
    exact (r a p trivial).lt_or_gt.elim (fun z => by simpa [c.exi_106, dotProduct] using d2 j (by simpa [c.exi_106] using z)) (d2 a)
theorem SeparatedWeightHypotheses.weight_action_mem_weyl_group (γ : SeparatedWeightHypotheses H k) (δ : SeparatedWeightBounds H k) (hg : g ∈ G H Λ ⊤) (h : Mat_100 H w g) : zpow_mul_mem_padic_int_iff w ∈ wronskian_linear_combination_eventually H Λ := by
  obtain ⟨u, a, s, ⟨b, w', c, d⟩, u', f, e⟩ := γ.exists_double_coset_factorization (binary_lie_comparison_property.bounded_product_of_standard γ.exists_uniformization_lattice) (binary_lie_comparison_property.bounded_product_of_standard γ.exists_uniformization_lattice) hg
  obtain ⟨v, v1, -, v2⟩ := γ.exists_right_inverse a
  obtain rfl := δ.sta_101 (γ.generated_le_weight_submonoid hg).1 (by simpa only [map_zero] using h.operator_relations_of_anticommutation 0) b c v1 f (by rw [e, ← mul_assoc, ← mul_assoc, v2, one_mul])
  rwa [γ.exists_uniformization_lattice.ext_on_weights (w := w) (w' := w') fun b => ?_]
  obtain ⟨a, ha⟩ := binary_lie_comparison_property.exists_ne_zero_in_column (γ.exists_right_inverse_mem hg).choose_spec.2.1 b
  exact (not_not.1 (mt (h a b) ha)).symm.trans (not_not.1 (mt (c a b) ha))

end finite_scale_index.growth_subalgebra

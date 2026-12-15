import P.FieldRangeLeOfRatiosGenerate_M82844
import P.ExistsIterateCloseToConstant_M14301

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.joint_observable_filtration
open Matrix finite_scale_index.L finite_scale_index.RankedValueSpace growth_subalgebra
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)

variable {n l : ℕ} {H : WeightedLieBasis n l} (σ : Std H)
include σ
theorem valuation_specialization_of_integral_generator {w : transform_compatible n ℂ} (hm : SurjectiveParabolicLieEndomorphism H.L w) {y y' d} (e : w *ᵥ y = y') (c : y ∈ integer_relation_submodule H ℂ {0}) (a : ad H.L ℂ y' = diagonal d)
    (r : ∀ i, H.wt i ≠ 0 → d i ≠ 0) : w ∈ preserves_product_and_polynomial H ℂ {0} := fun z p i q => by
  obtain ⟨t, ht⟩ := σ.exists_ad_parameter c
  have := congrFun (hm.exists_integral_commutator_expansion y z) i
  rw [e, a, mulVec_diagonal, show ad H.L ℂ y *ᵥ z = 0 from funext fun j => by
    rw [ht, coefficient_bound_of_algebraic_independence, mulVec_diagonal]
    exact mul_eq_zero.2 ((eq_or_ne (H.wt j) 0).imp (fun s => by simp [s, dotProduct]) (p j)), mulVec_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (r i q)
theorem affine_relation_system_of_lt_prime (c : ℕ) (k : Type) [Field k] [CharZero k] : AffineRelationSystem c (⊤ : Subring k) :=
  ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
open Classical in
theorem exists_invertible_orbit_representative (is_semisimple_ad_of_commuting : growth_subalgebra.rel_101) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {x : complex_coordinate_condition n k} (s : InvariantLieSubalgebra (complex_structure_intertwine_1 H.L.c k x)) :
    ∃ r ∈ G H ⊤ (⊤ : Subring k), ∃ r' ∈ G H ⊤ (⊤ : Subring k), r * r' = 1 ∧ r *ᵥ x ∈ integer_relation_submodule H k {0} ∧ ∃ t, ad H.L k (r *ᵥ x) = coefficient_bound_of_algebraic_independence H t ∧
      l ≤ (complex_structure_intertwine_1 H.L.c k x).charpoly.natTrailingDegree ∧ ((complex_structure_intertwine_1 H.L.c k x).charpoly.natTrailingDegree ≤ l →
        ∀ i, H.wt i ≠ 0 → (fun j => (H.wt i j : k)) ⬝ᵥ t ≠ 0) := by
  obtain ⟨c, -, hc⟩ := is_semisimple_ad_of_commuting n l H σ
  have γ := (exists_factorial_unit_threshold_of_std σ k).1
  obtain ⟨r, r1, r2⟩ := (hc ⊤ k (affine_relation_system_of_lt_prime σ c k)).2.1 x s
  rw [canonical_order_change_frame γ.two] at r1
  obtain ⟨r', add_le_mul_add_div, mul_pow_add_sq_le, polynomial_comparison⟩ := γ.exists_right_inverse_mem r1
  obtain ⟨t, ht⟩ := σ.exists_ad_parameter r2
  have q := charpoly_trailing_degree_eq_card_zero (A := complex_structure_intertwine_1 H.L.c k x) polynomial_comparison (show ad H.L k x * r' = r' * coefficient_bound_of_algebraic_independence H t by
    rw [← ht, SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq (γ.product_automorphism_of_fixed_vectors r1).2 mul_pow_add_sq_le, ← mul_assoc, ← mul_assoc, polynomial_comparison, one_mul])
  have u : (Finset.univ.filter fun i => H.wt i = 0) ⊆ Finset.univ.filter fun i => (fun j => (H.wt i j : k)) ⬝ᵥ t = 0 :=
    Finset.monotone_filter_right _ fun i _ p => by simp [p, dotProduct]
  rw [q]
  exact ⟨r, r1, r', add_le_mul_add_div, mul_pow_add_sq_le, r2, t, ht, σ.rank.ge.trans (Finset.card_le_card u), fun p i a b => a (Finset.mem_filter.1
    ((Finset.eq_of_subset_of_card_le u (p.trans σ.rank.ge)).ge (Finset.mem_filter.2 ⟨Finset.mem_univ i, b⟩))).2⟩
theorem exists_quartic_duplication_matrix (is_semisimple_ad_of_commuting : growth_subalgebra.rel_101) (F : Subfield ℂ) (g : transform_compatible n F) (hg : g.map (algebraMap F ℂ) ∈ G H ⊤ (⊤ : Subring ℂ)) {P P' d} (e : P * P' = 1)
    (f : g.map (algebraMap F ℂ) * P = P * diagonal d) : ∃ ϱ ∈ G H ⊤ (⊤ : Subring ℂ), (∀ i j, IsAlgebraic F (ϱ i j)) ∧
      (∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → ϱ⁻¹ * ϱ.map τ ∈ N H ⊤ ⊤) ∧
      ∀ b ∈ G H ⊤ (⊤ : Subring ℂ), (∀ v, g.map (algebraMap F ℂ) *ᵥ v = v → b *ᵥ v = v) → ϱ⁻¹ * b * ϱ ∈ T H ⊤ := by
  classical
  obtain ⟨c, -, hc⟩ := is_semisimple_ad_of_commuting n l H σ
  obtain ⟨γ, -, μ⟩ := exists_factorial_unit_threshold_of_std σ ℂ
  obtain ⟨s, s1, t, t1, u, u1, s2, local_condition_of_not_dvd⟩ := (hc ⊤ ℂ (affine_relation_system_of_lt_prime σ c ℂ)).1 _ hg
  obtain ⟨s', mul_vec_eq_zero_of_det_ne_zero, -, determinant_product_equations_of_pos⟩ := γ.exists_right_inverse_mem s1
  obtain ⟨y₁, d₁, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, -⟩ := γ.derivation_frame_base_change
  obtain ⟨w, -, rfl⟩ := binary_lie_comparison_property.mem_coordinate_space_iff.1 t1
  have v1 := fixed_vector_of_unipotent_conjugacy e f determinant_product_equations_of_pos s2 local_condition_of_not_dvd (nilpotent_of_homogeneous_circuit (ρ := 1) (directional_difference_le_succ ((binary_lie_comparison_property.mem_padic_subfield_top_iff γ.toPairedRepresentationBounds).1 u1).2 fun v p => p.2)) (v := y₁) (funext fun i => by
    rw [binary_lie_comparison_property.exists_uniform_fixed_space_bounds, mulVec_diagonal]
    exact (eq_or_ne (H.wt i) 0).elim (fun p => by simp [p, binary_lie_comparison_property.unit_product_zero]) fun p => by rw [y2 i p, mul_zero])
  obtain ⟨y, distinguished_value_2, h_loc_9460⟩ := vanishing_of_torsion_vanishing (c := H.L.c) (g - 1) (v := s' *ᵥ y₁) (by rwa [map_matrix_sub_one, theta_level_iff_smul])
  rw [charpoly_trailing_degree_eq_card_zero (A := complex_structure_intertwine_1 H.L.c ℂ _) (d := d₁) determinant_product_equations_of_pos (mixed_anticommutator_eq_scaled_delta ▸ ((γ.product_automorphism_of_fixed_vectors mul_vec_eq_zero_of_det_ne_zero).2 y₁).symm :)] at h_loc_9460
  replace h_loc_9460 := h_loc_9460.trans ((Finset.card_le_card (Finset.monotone_filter_right _ fun i _ p => by_contra fun q =>
    (h_le_4472 i q).ne_zero p)).trans σ.rank.le)
  let k := algebraicClosure F ℂ
  have : IsAlgClosed k := (algebraicClosure.isAlgClosure F ℂ).isAlgClosed
  rw [← charpoly_trailing_degree_eq (algebraMap F k), map_matrix_ad] at h_loc_9460
  obtain ⟨r, r1, r', r2, add_le_mul_add_div, mul_pow_add_sq_le, t, polynomial_comparison, -, diff_integral_of_matrix_bounds⟩ := exists_invertible_orbit_representative σ is_semisimple_ad_of_commuting ((linear_independent_algebraic_base_change σ.scaled_mul_mem_filtration).derivation_frame_base_change fun x p =>
    let ⟨_, _, _, _, _, _, _, _, q, _⟩ := exists_invertible_orbit_representative σ is_semisimple_ad_of_commuting p; h_loc_9460.trans q)
  let ψ := algebraMap k ℂ
  have two := (exists_factorial_unit_threshold_of_std σ k).1.two
  replace r1 : r.map ψ ∈ _ := map_matrix_mem_top ψ two r1
  replace r2 : r'.map ψ ∈ _ := map_matrix_mem_top ψ two r2
  have al : ∀ i j, IsAlgebraic F (r'.map ψ i j) := fun i j => mem_algebraicClosure_iff.1 (r' i j).2
  replace add_le_mul_add_div : r.map ψ * r'.map ψ = 1 := by rw [← Matrix.map_mul, add_le_mul_add_div]; simp
  have z : ψ ∘ (r *ᵥ algebraMap F k ∘ y) = r.map ψ *ᵥ algebraMap F ℂ ∘ y := map_mul_vec ψ _ _
  replace mul_pow_add_sq_le : r.map ψ *ᵥ algebraMap F ℂ ∘ y ∈ integer_relation_submodule H ℂ {0} := z ▸ fun i p => (congrArg ψ (mul_pow_add_sq_le i p)).trans ψ.map_zero
  let χ : (Fin l → ℤ) →+ ℂ := .mk' (fun v => ψ ((fun j => (v j : k)) ⬝ᵥ t)) fun a b => by
    simp only [Pi.add_apply, Int.cast_add, dotProduct, add_mul, Finset.sum_add_distrib, map_add]
  replace polynomial_comparison : ad H.L ℂ (r.map ψ *ᵥ algebraMap F ℂ ∘ y) = diagonal fun i => χ (H.wt i) :=
    z ▸ (map_matrix_ad (c := H.L.c) ψ _).symm.trans ((congrArg (Matrix.map · ψ) polynomial_comparison).trans (diagonal_map ψ.map_zero))
  replace diff_integral_of_matrix_bounds : ∀ i, H.wt i ≠ 0 → χ (H.wt i) ≠ 0 := fun i p => (map_ne_zero ψ).2 (diff_integral_of_matrix_bounds h_loc_9460 i p)
  replace distinguished_value_2 := (exi_145 (algebraMap F ℂ)).2 distinguished_value_2
  rw [map_matrix_sub_one, theta_level_iff_smul] at distinguished_value_2
  have analytic_relation_fraction : ∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → τ.toRingHom ∘ algebraMap F ℂ ∘ y = algebraMap F ℂ ∘ y := fun τ p => funext fun i => p _
  clear z h_loc_9460
  generalize algebraMap F ℂ ∘ y = Y, r.map ψ = R, r'.map ψ = ϱ at *
  have differential_comparison : ϱ *ᵥ R *ᵥ Y = Y := by rw [mulVec_mulVec, mul_eq_one_comm.1 add_le_mul_add_div, one_mulVec]
  refine ⟨ϱ, r2, al, fun τ p => ?_, fun b p q => ?_⟩ <;> rw [inv_eq_left_inv add_le_mul_add_div]
  · have m : R * ϱ.map τ.toRingHom ∈ _ := mul_mem r1 (map_matrix_mem_top τ.toRingHom γ.two r2)
    have m' : R.map τ.toRingHom * ϱ ∈ _ := mul_mem (map_matrix_mem_top τ.toRingHom γ.two r1) r2
    obtain ⟨ω, hω⟩ := γ.compare_compatible_matrix_images μ (γ.product_automorphism_of_fixed_vectors m).2 (g' := R.map τ.toRingHom * ϱ)
      (binary_lie_comparison_property.mul_reverse_mul_eq_one add_le_mul_add_div (by rw [← Matrix.map_mul, mul_eq_one_comm.1 add_le_mul_add_div]; simp))
      (valuation_specialization_of_integral_generator σ (γ.product_automorphism_of_fixed_vectors m).2 (y := τ.toRingHom ∘ (R *ᵥ Y)) (by rw [← mulVec_mulVec, ← map_mul_vec, differential_comparison, analytic_relation_fraction τ p])
        (fun i q => (congrArg τ (mul_pow_add_sq_le i q)).trans τ.map_zero) polynomial_comparison diff_integral_of_matrix_bounds)
      (valuation_specialization_of_integral_generator σ (γ.product_automorphism_of_fixed_vectors m').2 (y' := τ.toRingHom ∘ (R *ᵥ Y)) (by rw [← mulVec_mulVec, differential_comparison, map_mul_vec, analytic_relation_fraction τ p]) mul_pow_add_sq_le
        ((map_matrix_ad (c := H.L.c) _ _).symm.trans ((congrArg (Matrix.map · τ.toRingHom) polynomial_comparison).trans (diagonal_map τ.toRingHom.map_zero)))
        fun i q => (map_ne_zero τ.toRingHom).2 (diff_integral_of_matrix_bounds i q))
    exact ⟨m, fun j q => (hω.ex γ.toPairedRepresentationBounds m j).imp fun i s => hω.homogeneous_gradient_estimate q s.1⟩
  · have m := mul_mem (mul_mem r1 p) r2
    refine mem_torus_of_weight_compatibility σ χ (fun i s m m0 => smul_ne_zero m0.ne' (diff_integral_of_matrix_bounds i s)) m fun a a' s => mul_left_cancel₀ s ?_
    have := congrFun₂ ((γ.product_automorphism_of_fixed_vectors m).2 (R *ᵥ Y)) a a'
    rw [← mulVec_mulVec, ← mulVec_mulVec, differential_comparison, q Y distinguished_value_2, polynomial_comparison, mul_diagonal, diagonal_mul] at this
    exact (mul_comm _ _).trans this.symm
theorem commuting_semisimple_matrix_condition (is_semisimple_ad_of_commuting : growth_subalgebra.rel_101) (F : Subfield ℂ) {κ : Type} [Fintype κ] (j : Option κ → transform_compatible n ℂ)
    (m : ∀ a, j a ∈ G H ⊤ ⊤ ⊓ MonoidHom.mrange (algebraMap F ℂ).mapMatrix) (cm : ∀ a b, j a * j b = j b * j a) (s : ∀ a, InvariantLieSubalgebra (j a))
    {p : ℕ} (v : multivariate_polynomial_analytic_hypothesis.Pad_200 p) (hp : n + 1 < p) (galois_valuation_estimate : ∀ a i i', v.ν (((j (some a) - 1) ^ n) i i') ≤ (p : ℝ)⁻¹) :
    ∃ ϱ ∈ G H ⊤ (⊤ : Subring ℂ), (∀ i j, IsAlgebraic F (ϱ i j)) ∧
      (∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → ϱ⁻¹ * ϱ.map τ ∈ N H ⊤ ⊤) ∧ ∀ a, ϱ⁻¹ * j a * ϱ ∈ T H ⊤ := by
  obtain ⟨P, P', d, u, f⟩ := exists_simultaneous_diagonalization_1 j cm s
  obtain ⟨_, ⟨g1, g, rfl⟩, γ, g2, lift_compatibility_of_intertwining⟩ := exists_iterate_close_to_constant _ (m none) (f none) (fun a => j (some a)) (fun a => d (some a)) Finset.univ fun a _ =>
    ⟨m _, f _, fun i _ => eq_one_of_small_torsion v.nonarchimedean_sum_le_one_mul v.hp.1 v.hp.2 hp (norm_eigenvalue_le_1 v.nonarchimedean_sum_le_one_mul u (pow_mul_eq_mul_diagonal_pow (sub_one_mul_diagonalization (f _)) n) (galois_valuation_estimate a) i)⟩
  obtain ⟨ϱ, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := exists_quartic_duplication_matrix σ is_semisimple_ad_of_commuting F g g1 u g2
  refine ⟨ϱ, r1, r2, add_le_mul_add_div, fun a => mul_pow_add_sq_le _ (m a).1 fun v t => theta_level_iff_smul.1 (ker_le_of_simultaneous_diagonalization u (sub_one_mul_diagonalization g2) (sub_one_mul_diagonalization (f a))
    (fun i s => sub_eq_zero.2 ?_) (theta_level_iff_smul.2 t))⟩
  cases a
  exacts [(lift_compatibility_of_intertwining i (sub_eq_zero.1 s)).1, (lift_compatibility_of_intertwining i (sub_eq_zero.1 s)).2 _ (Finset.mem_univ _)]
omit σ
theorem scaled_ball_mean_le_integral {p : ℕ} (e : Loc p) (w : is_valuation_uniformizer e.W e.ϖ) (a : e.K) (q : e.v.ν a < 1) : e.v.ν a ≤ (p : ℝ)⁻¹ := by
  obtain ⟨-, wei_121, tez_100⟩ := w
  have m : ∀ a : e.K, a ∈ e.W ↔ e.v.ν a ≤ 1 := fun a => e.valuation_le_pow_of_mem_pow a
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (tez_100.le ((IsLocalRing.mem_maximalIdeal ⟨a, (m a).2 q.le⟩).2 fun z => by
    obtain ⟨u, hu⟩ := z.exists_left_inv
    have : u.1.1 * a.1 = 1 := congrArg (fun x : e.W => x.1.1) hu
    have := congrArg e.v.ν this
    rw [map_mul, map_one] at this
    exact this.not_lt (mul_lt_one_of_nonneg_of_lt_one_right ((m _).1 u.2) (e.v.ν.nonneg _) q)))
  rw [← show u.1.1 * e.ϖ.1.1 = a.1 from congrArg (fun x : e.W => x.1.1) hu, map_mul, e.hϖ, ← e.v.hp.2]
  exact mul_le_of_le_one_left (e.v.ν.nonneg _) ((m _).1 u.2)
theorem tor (is_semisimple_ad_of_commuting : growth_subalgebra.rel_101) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) : rational_box_arithmetic_condition := fun s => ⟨s.s.N + 1, Nat.succ_pos _, fun p e he hp b S hb exists_subst_hom_preserving_constant fb hS => by
  subst he
  have σ := e.hH.1
  obtain ⟨tez_100, -, -, -, -, -, -, twm_100⟩ := exists_bounded_degree_coefficients.2 p e
  have exists_simultaneous_valuation_decomposition : G e.H ⊤ e.W.toSubring ≤ G e.H ⊤ ⊤ :=
    sup_le (cubic_splitting_bound fun ν u _ _ => mem_group_of_mem_torus (unit_image_mem ν trivial trivial)) (root_submonoid_le fun i a b _ _ => root_element_mem_1 a b trivial)
  let j : Option S → transform_compatible e.s.N e.K := fun a => a.elim b Subtype.val
  have hj : ∀ a, j a ∈ G e.H ⊤ ⊤ ∧ RankedValueSpace.rel_101 (j a) ∧ (j a).map e.σ = j a := by
    rintro (_ | ⟨a, m⟩)
    exacts [⟨hb, exists_subst_hom_preserving_constant, fb⟩, ⟨exists_simultaneous_valuation_decomposition (hS a m).1, (hS a m).2.1, (hS a m).2.2.1⟩]
  have cm : ∀ a a', j a * j a' = j a' * j a := by
    rintro (_ | ⟨a, m⟩) (_ | ⟨a', m'⟩)
    exacts [rfl, (hS a' m').2.2.2.1.symm, (hS a m).2.2.2.1, (hS a m).2.2.2.2.1 a' m']
  obtain ⟨ϱ, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := commuting_semisimple_matrix_condition σ is_semisimple_ad_of_commuting (e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) (fun a => (j a).map e.K.subtype)
    (fun a => ⟨map_matrix_mem_top e.K.subtype two_ne_zero.isUnit (hj a).1, of fun i i' => ⟨j a i i', (j a i i').2,
      (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ (hj a).2.2 i i'))⟩, Matrix.ext fun _ _ => rfl⟩)
    (fun a a' => by rw [← Matrix.map_mul, cm, Matrix.map_mul]) (fun a => invariant_of_separable_minpoly_map _ (hj a).2.1) e.v hp fun a i i' => by
      rw [← map_matrix_sub_one, ← Matrix.map_pow]; exact scaled_ball_mean_le_integral e tez_100 _ ((hS _ a.2).2.2.2.2.2 i i')
  refine ⟨ϱ, ⟨r1, r2, fun τ t => add_le_mul_add_div τ fun a => sub_eq_zero.1 (e.v.ν.nonpos_iff.1 (le_of_forall_pos_le_add fun ε ε0 => ?_))⟩,
    ⟨fb, mul_pow_add_sq_le none⟩, fun a m => ⟨(hS a m).2.2.1, mul_pow_add_sq_le (some ⟨a, m⟩)⟩⟩
  obtain ⟨x, hx⟩ := (twm_100 ⟨a.1, a.2.1⟩).1 (Subtype.ext ((e.hK.1 _).trans a.2.2)) ε ε0
  rw [show τ a - a = τ (a - x) - (a - x) by simp, zero_add]
  exact (exists_ball_differentiable_scaled_chart e.v.nonarchimedean_sum_le_one_mul ε0.le).sub_mem ((t _).trans_le hx.le) hx.le⟩

end finite_scale_index.joint_observable_filtration

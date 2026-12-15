import P.RationalAdjointSpan_M42444
import P.Cone_M45329
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.binary_lie_comparison_property
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R] {Λ : IntegralLieBracketBasis l} {A : Subring R} {Ψ h_loc_7724 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : transform_compatible n R}

variable {w w' : complex_vector_locus l}
variable (H Λ) in
def complex_weight_condition_2 (w : complex_vector_locus l) : Prop := ∃ ω ∈ wronskian_linear_combination_eventually H Λ, ∀ v, w v = ω v
theorem complex_weight_condition_2.tendsto_of_flat_valuation_transfer : complex_weight_condition_2 H Λ (.refl _) := ⟨1, one_mem _, fun _ => rfl⟩
theorem complex_weight_condition_2.mul (h : complex_weight_condition_2 H Λ w) (h' : complex_weight_condition_2 H Λ w') : complex_weight_condition_2 H Λ (w'.trans w) :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, mul_mem a c, fun v => by rw [AddEquiv.trans_apply, b, d]; rfl⟩
theorem complex_weight_condition_2.exi_104 (h : complex_weight_condition_2 H Λ w) : complex_weight_condition_2 H Λ w.symm :=
  let ⟨_, a, b⟩ := h; let ⟨ω, c, d, _⟩ := presentation_bound_wronskian a
  ⟨ω, c, fun v => w.symm_apply_eq.2 (by rw [b]; exact (LinearMap.congr_fun d v).symm)⟩
variable (H Λ A) in
def iterated_twisted_derivation : Set (transform_compatible n R) := {g | g ∈ G H Λ A ∧ ∃ w, Mat_100 H w g ∧ complex_weight_condition_2 H Λ w}
theorem iterated_twisted_derivation.mul (h : g ∈ iterated_twisted_derivation H Λ A) (h' : g' ∈ iterated_twisted_derivation H Λ A) : g * g' ∈ iterated_twisted_derivation H Λ A :=
  let ⟨a, _, b, b'⟩ := h; let ⟨c, _, d, d'⟩ := h'; ⟨mul_mem a c, _, b.mul d, b'.mul d'⟩
theorem iterated_twisted_derivation.tor (h : g ∈ T H A) : g ∈ iterated_twisted_derivation H Λ A := ⟨mem_group_of_mem_torus h, _, rational_adjoint_span_of_mem h, .tendsto_of_flat_valuation_transfer⟩
theorem iterated_twisted_derivation.exi_104 (γ : PairedRepresentationBounds H R) (h : g ∈ iterated_twisted_derivation H Λ A) : ∃ g' ∈ iterated_twisted_derivation H Λ A, g * g' = 1 :=
  let ⟨a, _, b, b'⟩ := h; let ⟨g', c, d⟩ := exists_right_inverse_mem γ a; ⟨g', ⟨c, _, b.exi_104 d, b'.exi_104⟩, d⟩
theorem iterated_twisted_derivation.N [Nontrivial R] (γ : PairedRepresentationBounds H R) (h : g ∈ iterated_twisted_derivation H Λ A) : g ∈ N H Λ A :=
  let ⟨a, _, b, _⟩ := h; ⟨a, fun j hj => let ⟨i, e, _⟩ := b.ex γ a j; ⟨i, b.homogeneous_gradient_estimate hj e⟩⟩
theorem mat_110 (γ : PairedRepresentationBounds H R) (hm : IsUnit (m : R)) : ∃ p : R, 2 * p = m ∧ IsUnit p :=
  ⟨Ring.inverse 2 * m, by rw [← mul_assoc, Ring.mul_inverse_cancel _ γ.two, one_mul], γ.two.ringInverse.mul hm⟩
theorem SeparatedWeightBounds.root_element_factorization (γ : SeparatedWeightBounds H R) (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) : ∃ p : R, IsUnit p ∧ ∀ a ∈ A, ∀ b ∈ A,
    p * b * a = -1 → ∃ s ∈ iterated_twisted_derivation H Λ A, x H i a = x H j (-b) * s * x H j (-b) := by
  have hj := opposite_weight_ne_zero e hi
  obtain ⟨m, ν, c, hm⟩ := γ.homogeneous_triple_comparison j i hj ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := mat_110 γ.toPairedRepresentationBounds hm
  refine ⟨p, up, fun a ha b hb f => ⟨_, ⟨mul_mem (mul_mem (root_element_mem_1 hj (adjoint_mem_marked_fiber e h) hb) (root_element_mem_1 hi h ha)) (root_element_mem_1 hj (adjoint_mem_marked_fiber e h) hb), _,
    rational_adjoint_span_triple γ.toPairedRepresentationBounds c hp f, _, cusp_norm_mem_wronskian c (adjoint_mem_marked_fiber e h), fun _ => rfl⟩, ?_⟩⟩
  rw [mul_assoc, mul_assoc, root_element_mul_neg γ.toPairedRepresentationBounds hj, mul_one, ← mul_assoc, mul_eq_one_comm.1 (root_element_mul_neg γ.toPairedRepresentationBounds hj b), one_mul]
theorem Mat_100.pass [Nontrivial R] (γ : PairedRepresentationBounds H R) (hg : g ∈ G H Λ A) (h : Mat_100 H w g) (hi : H.wt i ≠ 0) (k : H.wt i ∈ Λ) :
    ∃ i' c, H.wt i' = w.symm (H.wt i) ∧ H.wt i' ≠ 0 ∧ H.wt i' ∈ Λ ∧ ∀ a, x H i a * g = g * x H i' (c * a) := by
  obtain ⟨g', g1, e⟩ := exists_right_inverse_mem γ hg
  obtain ⟨i', e1, e2⟩ := (h.exi_104 e).ex γ g1 i
  refine ⟨i', g' i' i, e1, e1 ▸ (map_ne_zero_iff _ w.symm.injective).2 hi, by simpa using add_mem e2 k, fun a => ?_⟩
  rw [← one_mul (x H i a), ← e, mul_assoc g, (h.exi_104 e).conj (parabolic_lie_automorphism_of_mem γ g1) hi e1, mul_assoc, mul_assoc, mul_eq_one_comm.1 e, mul_one]
theorem projection_mul_group_mul_projection (γ : PairedRepresentationBounds H R) (h : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν) (v) : IsScaledOrthogonalProjection H R v * g * IsScaledOrthogonalProjection H R v = IsScaledOrthogonalProjection H R v := Matrix.ext fun a b => by
  rw [IsScaledOrthogonalProjection, mul_diagonal, diagonal_mul, diagonal_apply]
  by_cases f : H.wt a = H.wt b
  · rw [sub_eq_zero.1 (show g a b - (1 : transform_compatible n R) a b = 0 from ((mem_padic_subfield_top_iff γ).1 h).2 a b fun z => ne_zero_of_mem_transport z (sub_eq_zero.2 f)), one_apply, ← f]
    split_ifs <;> simp
  · rw [if_neg fun z : a = b => f (by rw [z])]
    split_ifs with p q
    exacts [(f (p.trans q.symm)).elim, mul_zero _, by simp, by simp]
theorem projection_idempotent (v) : IsScaledOrthogonalProjection H R v * IsScaledOrthogonalProjection H R v = IsScaledOrthogonalProjection H R v := by
  rw [IsScaledOrthogonalProjection, diagonal_mul_diagonal]; congr 1; funext a; split_ifs <;> simp
theorem paired_splitting_comparison {P Q u u' : transform_compatible n R} (h1 : g * Q = P * g * Q) (h2 : P * g' = g' * Q) (h3 : P * u * P = P) (h4 : Q * u' * Q = Q)
    (e : u * g = g' * u') : g * Q = g' * Q :=
  calc g * Q = P * u * P * g * Q := by rw [h3, ← h1]
    _ = P * u * (P * g * Q) := by simp only [mul_assoc]
    _ = P * (u * g) * Q := by rw [← h1]; simp only [mul_assoc]
    _ = g' * (Q * u' * Q) := by rw [e, ← mul_assoc, h2]; simp only [mul_assoc]
    _ = g' * Q := by rw [h4]
theorem SeparatedWeightBounds.exists_base_coordinates_of_galois_stable_line (γ : SeparatedWeightBounds H R) (h : SurjectiveParabolicLieEndomorphism H.L g) (e : g * IsScaledOrthogonalProjection H R 0 = IsScaledOrthogonalProjection H R 0) : g ∈ HomogeneousMonomialCircuit H R {0} := fun a b f => by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (show H.wt a - H.wt b ≠ 0 from f)
  obtain ⟨z, hz⟩ := γ.toPairedRepresentationBounds.paired_bounds_of_parity_reduction (coefficient_commutator_identity (Pi.single k 1))
  have z0 : IsScaledOrthogonalProjection H R 0 *ᵥ z = z := funext fun s => by
    rw [IsScaledOrthogonalProjection, mulVec_diagonal]
    split_ifs with p
    exacts [one_mul _, by rw [γ.toPairedRepresentationBounds.ultrametric_theta_torsion_criterion (S := {0}) (y := z) (hz ▸ coefficient_mem_monomial_circuit _) p, mul_zero]]
  have map_zeta_ratio_inv_action : g *ᵥ z = z := by rw [← z0, mulVec_mulVec, e]
  have := h z
  rw [map_zeta_ratio_inv_action, ← hz] at this
  have := exists_uniform_residue_bound this a b
  rw [coefficient_bound_of_algebraic_independence, mul_diagonal, diagonal_mul, dotProduct_single, dotProduct_single, mul_one, mul_one] at this
  exact (γ.sep a b k hk).mul_right_eq_zero.1 (by push_cast; linear_combination -this)
theorem Mat_100.operator_relations_of_anticommutation (h : Mat_100 H w g) (v) : g * IsScaledOrthogonalProjection H R v = IsScaledOrthogonalProjection H R (w v) * g * IsScaledOrthogonalProjection H R v := by rw [h.weighted_derivative_sequence, mul_assoc, projection_idempotent]
theorem SeparatedWeightBounds.sta_101 (γ : SeparatedWeightBounds H R) (hm : SurjectiveParabolicLieEndomorphism H.L g) (h0 : g * IsScaledOrthogonalProjection H R 0 = IsScaledOrthogonalProjection H R 0 * g * IsScaledOrthogonalProjection H R 0) (hg : g' ∈ G H Λ A) (h : Mat_100 H w g')
    {u u'} (hu : u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ) (hu' : u' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν) (e : u * g = g' * u') : g = g' := by
  obtain ⟨s, s1, s2⟩ := exists_right_inverse_mem γ.toPairedRepresentationBounds hg
  have h1 := paired_splitting_comparison h0 (by simpa only [map_zero] using h.weighted_derivative_sequence 0) (projection_mul_group_mul_projection γ.toPairedRepresentationBounds hu 0) (projection_mul_group_mul_projection γ.toPairedRepresentationBounds hu' 0) e
  have h2 := h.mul (rational_adjoint_span_of_zero_weight (γ.exists_base_coordinates_of_galois_stable_line ((parabolic_lie_automorphism_of_mem γ.toPairedRepresentationBounds s1).mul hm) (by rw [mul_assoc, h1, ← mul_assoc, mul_eq_one_comm.1 s2, one_mul])))
  rw [← mul_assoc, s2, one_mul] at h2
  ext a b
  simpa [IsScaledOrthogonalProjection] using exists_uniform_residue_bound (paired_splitting_comparison (h2.operator_relations_of_anticommutation (H.wt b)) (h.weighted_derivative_sequence _) (projection_mul_group_mul_projection γ.toPairedRepresentationBounds hu _) (projection_mul_group_mul_projection γ.toPairedRepresentationBounds hu' _) e) a b
theorem killing_matrix_commutes_with_projection : finite_scale_index.scaled_mul_mem_filtration H.L R * IsScaledOrthogonalProjection H R 0 = IsScaledOrthogonalProjection H R 0 * finite_scale_index.scaled_mul_mem_filtration H.L R := Matrix.ext fun a b => by
  rw [IsScaledOrthogonalProjection, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a + H.wt b = 0
  · simp [eq_neg_of_add_eq_zero_right f]
  · have : (H.L.c a * H.L.c b).trace = 0 := Finset.sum_eq_zero fun s _ => (Matrix.mul_apply (M := H.L.c a) (N := H.L.c b)).trans <|
      Finset.sum_eq_zero fun t _ => by_contra fun z => f (by
      have h1 := H.transfer_invariant_valuation_predicate _ _ _ (left_ne_zero_of_mul z)
      rw [H.transfer_invariant_valuation_predicate _ _ _ (right_ne_zero_of_mul z), ← add_assoc] at h1
      simpa using h1)
    simp [finite_scale_index.scaled_mul_mem_filtration, this]
theorem ad_weight_zero_eq_diagonal (hi : H.wt i = 0) : ad H.L R (Pi.single i 1) = diagonal fun a => (H.L.c i a a : R) := by
  rw [coeff_derivative_recurrence]; ext a b
  by_cases f : a = b
  · simp [f]
  · simp [f, show H.L.c i a b = 0 from by_contra fun z => f (eq_and_weight_ne_zero_of_structure_ne_zero hi z).1]
theorem projection_sandwich_eq [IsDomain R] (γ : PairedRepresentationBounds H R) (h : g ∈ N H Λ A) (e : g * g' = 1) : g' * IsScaledOrthogonalProjection H R 0 = IsScaledOrthogonalProjection H R 0 * g' * IsScaledOrthogonalProjection H R 0 := by
  have hm := parabolic_lie_automorphism_of_mem γ h.1
  have h0 : ∀ a j, H.wt a = 0 → H.wt j ≠ 0 → g a j = 0 := fun a j f hj => by_contra fun z => by
    obtain ⟨i, hi⟩ := h.2 j hj
    obtain rfl : a = i := by_contra fun y => z (hi a y)
    have c1 := hm.adjoint_matrix_eq e (Pi.single j 1)
    have c2 : ∀ M, g' * (g * M) = M := fun M => by rw [← mul_assoc, mul_eq_one_comm.1 e, one_mul]
    have curve_point_vanishing_of_fiber_hypotheses : (g * ad H.L R (Pi.single j 1) * g') ^ 3 = g * ad H.L R (Pi.single j 1) ^ 3 * g' := by simp only [pow_succ, pow_zero, one_mul, mul_assoc, c2]
    rw [← c1, γ.mem_of_coordinate_extension j hj, mul_zero, zero_mul, homogeneous_gradient_estimate hi, ad_smul_of_comm_ring, ad_weight_zero_eq_diagonal f, smul_pow, diagonal_pow] at curve_point_vanishing_of_fiber_hypotheses
    have integer_ring_criterion_of_saturation := γ.inj (y := Pi.single a 1) (by
      rw [ad_weight_zero_eq_diagonal f, ← diagonal_zero]; congr 1; funext s
      simpa [z] using exists_uniform_residue_bound curve_point_vanishing_of_fiber_hypotheses s s)
    simpa using congrFun integer_ring_criterion_of_saturation a
  have h1 : gᵀ * IsScaledOrthogonalProjection H R 0 = IsScaledOrthogonalProjection H R 0 * gᵀ * IsScaledOrthogonalProjection H R 0 := Matrix.ext fun a b => by
    rw [IsScaledOrthogonalProjection, mul_diagonal, mul_diagonal, diagonal_mul, transpose_apply]
    by_cases p : H.wt a = 0 <;> by_cases q : H.wt b = 0 <;> simp [p, q, h0]
  have h2 : finite_scale_index.scaled_mul_mem_filtration H.L R * g' = gᵀ * finite_scale_index.scaled_mul_mem_filtration H.L R := by
    conv_lhs => rw [← hm.scaled_mul_mem_filtration e]
    rw [mul_assoc, e, mul_one]
  refine ((isUnit_iff_isUnit_det _).2 γ.scaled_mul_mem_filtration).mul_left_cancel ?_
  rw [← mul_assoc, h2, mul_assoc, killing_matrix_commutes_with_projection, ← mul_assoc, h1, ← mul_assoc, ← mul_assoc, killing_matrix_commutes_with_projection, mul_assoc _ _ g', h2]
  simp only [mul_assoc, killing_matrix_commutes_with_projection]

theorem SeparatedWeightBounds.left_mul_mem_of_stable_generators [Nontrivial R] (γ : SeparatedWeightBounds H R) (hμ : BoundedProductRing H Λ μ) (hν : BoundedProductRing H Λ ν) {J : Set (transform_compatible n R)} (h1 : 1 ∈ J)
    (blo_104 : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν ∨ ¬IsUnit a → ∀ y ∈ J, x H i a * y ∈ J) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ, ∃ s ∈ iterated_twisted_derivation H Λ ⊤, ∃ y ∈ J, g = u * s * y := by
  have := exists_ring_model_of_galois_rat_func γ.toPairedRepresentationBounds γ.exists_uniformization_lattice (Z := {z | ∃ s ∈ iterated_twisted_derivation H Λ ⊤, ∃ y ∈ J, z = s * y}) ?_ hμ ⟨1, iterated_twisted_derivation.tor (one_mem _), 1, h1, (one_mul _).symm⟩
    (by rintro t _ ⟨s, a, u, b, rfl⟩; exact ⟨_, iterated_twisted_derivation.mul (iterated_twisted_derivation.tor (unit_parameter_mem_torus t)) a, u, b, (mul_assoc _ _ _).symm⟩) hg
  · obtain ⟨u, a, _, ⟨s, b, u', c, rfl⟩, e⟩ := this
    exact ⟨u, a, s, b, u', c, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi shifted_commutator_sandwich_eq_zero e a _ ⟨s, ⟨s1, w, s2⟩, u, hu, rfl⟩
  obtain ⟨i', c, e1, p1, p2, projection_eq_of_bracket_eq_zero⟩ := s2.1.pass γ.toPairedRepresentationBounds s1 hi shifted_commutator_sandwich_eq_zero
  obtain ⟨j', d, e2, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := s2.1.pass γ.toPairedRepresentationBounds s1 (opposite_weight_ne_zero e hi) (adjoint_mem_marked_fiber e shifted_commutator_sandwich_eq_zero)
  have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
  by_cases f : 0 < H.wt i' ⬝ᵥ ν ∨ ¬IsUnit (c * a)
  · exact ⟨0, _, ⟨s, ⟨s1, w, s2⟩, _, blo_104 _ _ p1 p2 f u hu, rfl⟩, by rw [root_element_zero, one_mul, ← mul_assoc, projection_eq_of_bracket_eq_zero, mul_assoc]⟩
  obtain ⟨f1, f2⟩ := not_or.1 f
  obtain ⟨p, up, r⟩ := γ.root_element_factorization (A := ⊤) hi shifted_commutator_sandwich_eq_zero e
  obtain ⟨b, hb⟩ := (up.mul (isUnit_of_mul_isUnit_right (not_not.1 f2))).exists_right_inv
  obtain ⟨s', r1, r2⟩ := r a trivial (-b) trivial (by linear_combination -hb)
  refine ⟨- -b, _, ⟨_, iterated_twisted_derivation.mul r1 ⟨s1, w, s2⟩, _, blo_104 j' (d * - -b) bracket_quadratic_form_le definable_formula_exists_arrays (Or.inl (by have := hν i' p1 p2; rw [weight_dot_eq_neg_of_add_eq_zero e']; omega))
    u hu, rfl⟩, ?_⟩
  rw [r2, mul_assoc, ← mul_assoc (x H j _) s, eva_104]
  simp only [mul_assoc]
section
variable {k : Type} [Field k] (γ : SeparatedWeightBounds H k) {g : transform_compatible n k}
include γ
theorem SeparatedWeightBounds.exists_three_factor_decomposition (hμ : BoundedProductRing H Λ μ) (hν : BoundedProductRing H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ, ∃ s ∈ iterated_twisted_derivation H Λ ⊤, ∃ u' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν, g = u * s * u' :=
  γ.left_mul_mem_of_stable_generators hμ hν (J := {y | y ∈ bounded_lattice_pairs_of_mem H Λ (⊤ : Subring k) ν}) (one_mem (bounded_lattice_pairs_of_mem H Λ ⊤ ν)) (fun i a _ b c y hy => c.elim
    (fun c => mul_mem (coordinate_mem_padic_subfield (A := ⊤) b c trivial) hy) fun c => by
    rwa [not_not.1 (mt isUnit_iff_ne_zero.2 c), root_element_zero, one_mul]) hg
theorem SeparatedWeightBounds.mem_twisted_derivation_of_mem (h : g ∈ N H Λ ⊤) : g ∈ iterated_twisted_derivation H Λ ⊤ := by
  obtain ⟨g', a, e⟩ := exists_right_inverse_mem γ.toPairedRepresentationBounds h.1
  obtain ⟨u, b, s, ⟨c, w, d, d'⟩, u', f, rfl⟩ := γ.exists_three_factor_decomposition (bounded_product_of_standard γ.exists_uniformization_lattice) (bounded_product_of_standard γ.exists_uniformization_lattice) a
  obtain ⟨v, v1, v2⟩ := exists_right_inverse γ.toPairedRepresentationBounds b
  rw [γ.sta_101 (parabolic_lie_automorphism_of_mem γ.toPairedRepresentationBounds a) (projection_sandwich_eq γ.toPairedRepresentationBounds h e) c d v1 f (by rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 v2, one_mul])] at e
  exact ⟨h.1, _, d.exi_104 (mul_eq_one_comm.1 e), d'.exi_104⟩
end
theorem SeparatedWeightBounds.exists_factor_cyclic_quotient (γ : SeparatedWeightBounds H R) (h2 : IsUnit (2 : A)) (a : g ∈ G H Λ A) (b : g' ∈ G H Λ A) (h : Mat_100 H w g) (h' : Mat_100 H w g') :
    ∃ t ∈ T H A, g = g' * t := by
  obtain ⟨r, r1, r2⟩ := exists_right_inverse_mem γ.toPairedRepresentationBounds b
  obtain ⟨s, -, s2⟩ := exists_right_inverse_mem γ.toPairedRepresentationBounds (mul_mem r1 a)
  exact ⟨r * g, γ.tor (parabolic_lie_automorphism_of_mem γ.toPairedRepresentationBounds (mul_mem r1 a)) s2 (h.valuation_of_directional_difference (h'.exi_104 r2)) fun i => matrix_entry_mem_1 h2 (mul_mem r1 a) i i,
    by rw [← mul_assoc, r2, one_mul]⟩
theorem SeparatedWeightBounds.exists_theta_addition_numerator [Nontrivial R] (γ : SeparatedWeightBounds H R) (h2 : IsUnit (2 : A)) : ∃ r : (Fin n → Fin n) → transform_compatible n R, (∀ f, r f ∈ iterated_twisted_derivation H Λ A) ∧
    ∀ g ∈ iterated_twisted_derivation H Λ A, ∃ f, ∃ t ∈ T H A, g = r f * t := by
  let Q : (Fin n → Fin n) → transform_compatible n R → Prop := fun f g => g ∈ G H Λ A ∧ ∃ w, (Mat_100 H w g ∧ complex_weight_condition_2 H Λ w) ∧ ∀ j, H.wt (f j) = w (H.wt j)
  have : ∀ f, ∃ r ∈ iterated_twisted_derivation H Λ A, (∃ g, Q f g) → Q f r := fun f => by
    by_cases h : ∃ g, Q f g
    · obtain ⟨g, a, w, b, c⟩ := h
      exact ⟨g, ⟨a, w, b⟩, fun _ => ⟨a, w, b, c⟩⟩
    · exact ⟨1, iterated_twisted_derivation.tor (one_mem _), fun z => (h z).elim⟩
  choose r r1 r2 using this
  refine ⟨r, r1, fun g ⟨a, w, b⟩ => ?_⟩
  choose f hf using b.1.ex γ.toPairedRepresentationBounds a
  obtain ⟨bracket_quadratic_form_le, wei_121, definable_formula_exists_arrays, eva_104⟩ := r2 f ⟨g, a, w, b, fun j => (hf j).1⟩
  exact ⟨f, γ.exists_factor_cyclic_quotient h2 a bracket_quadratic_form_le (fun s t z => b.1 s t (by rwa [← (hf t).1, eva_104])) definable_formula_exists_arrays.1⟩

theorem valuative_polynomial_hypothesis_holds : valuative_polynomial_hypothesis := fun n l H σ => by
  classical
  obtain ⟨c, hc⟩ := auxiliary_family_mono σ
  refine ⟨c + n ^ n + 1, by omega, fun Λ k _ ok => ?_⟩
  have γ := hc _ (by omega) k ok.unit'
  refine ⟨fun g hg => ?_, fun w a w' b u p u' q e => ?_, ?_⟩
  · obtain ⟨u, a, s, b, r⟩ := γ.exists_three_factor_decomposition (bounded_product_of_standard σ) (bounded_product_of_standard σ) hg
    exact ⟨u, a, s, iterated_twisted_derivation.N γ.toPairedRepresentationBounds b, r⟩
  · obtain ⟨a1, _, a2, -⟩ := γ.mem_twisted_derivation_of_mem a
    obtain ⟨evr_100, _, blm_100, -⟩ := γ.mem_twisted_derivation_of_mem b
    exact γ.sta_101 (parabolic_lie_automorphism_of_mem γ.toPairedRepresentationBounds a1) (by simpa only [map_zero] using a2.operator_relations_of_anticommutation 0) evr_100 blm_100 p q e
  · obtain ⟨r, r1, r2⟩ := γ.exists_theta_addition_numerator (Λ := Λ) (hc _ (by omega) _ ok.exists_adjoin_coeffs_of_valuation_cover).two
    refine ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; omega),
      fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hg
      exact iterated_twisted_derivation.N γ.toPairedRepresentationBounds (r1 f)
    · obtain ⟨f, t⟩ := r2 g (γ.mem_twisted_derivation_of_mem hg)
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ f), t⟩

end finite_scale_index.growth_subalgebra.binary_lie_comparison_property

import P.ExistsUniformValuationBoundOfIsAlgebra_M88712
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.binary_lie_comparison_property
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R] {Λ : IntegralLieBracketBasis l} {A : Subring R} {Ψ h_loc_7724 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : transform_compatible n R}

open IsLocalRing
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ}
variable (O ϖ) in
structure IsUniformizer_1 : Prop where
  mem : ϖ.1 ∈ O.toSubring
  pow : ∀ r : ℤ, (ϖ ^ r).1 ∈ O.toSubring ↔ 0 ≤ r
  fac : ∀ a : Kˣ, ∃ r : ℤ, ∃ ε ∈ O.toSubring.toSubmonoid.units, a = ϖ ^ r * ε
theorem valuation_ideal_data_of_condition (d : is_valuation_uniformizer O ϖ) : IsUniformizer_1 O ϖ := by
  obtain ⟨galois_valuation_estimate, h, e⟩ := d
  have nu : ¬IsUnit (⟨ϖ.1, h⟩ : O) := (mem_maximalIdeal _).1 (e ▸ Ideal.mem_span_singleton_self _)
  have f : ∀ a : Kˣ, a.1 ∈ O → ∃ r : ℤ, ∃ ε ∈ O.toSubring.toSubmonoid.units, a = ϖ ^ r * ε := fun a ha => by
    obtain ⟨r, b, evr_100, blm_100⟩ := WfDvdMonoid.max_power_factor' (a₀ := (⟨a.1, ha⟩ : O)) (fun z => a.ne_zero (congrArg Subtype.val z)) nu
    obtain ⟨ε, rfl⟩ := notMem_maximalIdeal.1 (show b ∉ maximalIdeal O by rw [e, Ideal.mem_span_singleton]; exact evr_100)
    exact ⟨r, Units.map O.subtype.toMonoidHom ε, ⟨ε.1.2, ε⁻¹.1.2⟩, Units.ext (by simpa using congrArg Subtype.val blm_100)⟩
  refine ⟨h, fun r => uniformizer_zpow_mem_iff (A := O.toSubring) h fun z => nu (IsUnit.of_mul_eq_one ⟨_, z⟩ (Subtype.ext ϖ.mul_inv)),
    fun a => (O.mem_or_inv_mem a.1).elim (f a) fun ha => ?_⟩
  obtain ⟨r, ε, p, q⟩ := f a⁻¹ (by rwa [Units.val_inv_eq_inv_val])
  exact ⟨-r, ε⁻¹, inv_mem p, by rw [_root_.zpow_neg, ← mul_inv, ← q, inv_inv]⟩
theorem IsUniformizer_1.bound (φ : IsUniformizer_1 O ϖ) (g : transform_compatible n K) : ∃ B : ℤ, ∀ a b, ((ϖ ^ B).1 • g) a b ∈ O.toSubring := by
  have : ∀ z : K, ∃ r : ℤ, ∀ B, r ≤ B → (ϖ ^ B).1 * z ∈ O.toSubring := fun z => by
    by_cases h : z = 0
    · exact ⟨0, fun _ _ => by rw [h, mul_zero]; exact zero_mem _⟩
    obtain ⟨z, rfl⟩ := isUnit_iff_ne_zero.2 h
    obtain ⟨r, ε, p, rfl⟩ := φ.fac z
    exact ⟨-r, fun B q => by
      rw [Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]; exact mul_mem ((φ.pow _).2 (by omega)) p.1⟩
  choose r hr using this
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin n × Fin n => r (g p.1 p.2)
  exact ⟨B, fun a b => hr _ B (hB (a, b))⟩
theorem gram_form_eq_quadratic_of_sum (c : InvariantPolynomialCorrespondence H i j m ν) (s : Fin l → ℤ) : 2 * ∑ a, H.wt a ⬝ᵥ ν * H.wt a ⬝ᵥ s = (∑ a, (H.wt a ⬝ᵥ ν) ^ 2) * H.wt i ⬝ᵥ s := by
  simp only [dotProduct.eq_1 _ s, Finset.mul_sum _ _ (_ ⬝ᵥ ν), ← mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, ← mul_assoc, c.form, mul_assoc]
theorem neg_symplectic_trace_pos (c : InvariantPolynomialCorrespondence H i j m ν) : 0 < ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 := by
  have := Finset.single_le_sum (fun a _ => sq_nonneg (H.wt a ⬝ᵥ ν)) (Finset.mem_univ i)
  rw [c.two] at this; omega
theorem box (σ : Std H) {B : ℤ} (h : ∀ a, 0 ≤ B + H.wt a ⬝ᵥ ν) : ν ∈ Set.Icc (fun _ => -B) fun _ => B := by
  have : ∀ k, -B ≤ ν k ∧ ν k ≤ B := fun k => by
    obtain ⟨i, hi⟩ := σ.base.1 k
    obtain ⟨j, e⟩ := adj_100 σ i
    have p := h i
    have q := h j
    rw [weight_dot_eq_neg_of_add_eq_zero e] at q
    rw [hi, single_dotProduct] at p q
    omega
  exact ⟨fun k => (this k).1, fun k => (this k).2⟩
theorem eq_one_of_opposite_weights (γ : PairedRepresentationBounds H R) (h : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν) (h' : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ (-ν)) : g = 1 :=
  sub_eq_zero.1 (eq_zero_of_disjoint_supports ((mem_padic_subfield_top_iff γ).1 h).2 ((mem_padic_subfield_top_iff γ).1 h').2 fun v a b => by
    have p := a.2; have q := b.2; rw [dotProduct_neg] at q; omega)
theorem triple_mul_mem (γ : PairedRepresentationBounds H R) {u} (h : g ∈ G H (homogeneous_pullback_vanishing Λ ν) ⊤) (h' : g' ∈ G H (homogeneous_pullback_vanishing Λ ν) ⊤) (e : g * g' = 1) (hu : u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν) :
    g * u * g' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν := by
  obtain ⟨p, q⟩ := (mem_padic_subfield_top_iff γ).1 hu
  refine (mem_padic_subfield_top_iff γ).2 ⟨((parabolic_lie_automorphism_of_mem γ h).mul p).mul (parabolic_lie_automorphism_of_mem γ h'), ?_⟩
  rw [show g * u * g' - 1 = g * (u - 1) * g' by rw [mul_sub, sub_mul, mul_one, e]]
  exact mul_mem_homogeneous_circuit (S := arithmetic_function_family_of_intertwining Λ ν 0) (mul_mem_homogeneous_circuit (mem_homogeneous_monomial_circuit_1 h) q fun v a w b => ⟨add_mem a.1 b.1, by
    rw [add_dotProduct, (mem_orthogonal_top_iff.1 a).2, zero_add]; exact b.2⟩) (mem_homogeneous_monomial_circuit_1 h') fun v a w b => ⟨add_mem a.1 b.1, by
    rw [add_dotProduct, (mem_orthogonal_top_iff.1 b).2, add_zero]; exact a.2⟩
theorem quadratic_pairing_re_pos (σ : Std H) (h : 0 < H.wt i ⬝ᵥ 1) : 0 ≤ H.wt i := (σ.base.2 i).resolve_right fun f =>
  h.not_ge (Finset.sum_nonpos fun k _ => by simpa using f k)
variable (H Λ) in
def BoundedArithmeticTheta (ν : Fin l → ℤ) : Prop := ∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν
theorem BoundedArithmeticTheta.exi_106 (d : BoundedArithmeticTheta H Λ ν) (σ : Std H) (i) (_ : H.wt i ≠ 0) (h : H.wt i ∈ {v | v ∈ Λ ∧ 0 < v ⬝ᵥ (-1)}) : H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0 := by
  obtain ⟨j, e⟩ := adj_100 σ i
  have := d j (adjoint_mem_marked_fiber e h.1) (quadratic_pairing_re_pos σ (by rw [weight_dot_eq_neg_of_add_eq_zero e, ← dotProduct_neg]; exact h.2))
  rw [weight_dot_eq_neg_of_add_eq_zero e] at this
  exact ⟨h.1, by omega⟩
section
variable (γ' : SeparatedWeightBounds H O.toSubring) (φ : IsUniformizer_1 O ϖ) {g : transform_compatible n K}
include γ' φ
theorem SeparatedWeightBounds.weight_unique_of_lattice_relation [IsLocalRing O.toSubring] (exi_138 : finite_matrix_condition_1 H O.toSubring Λ) (d : BoundedArithmeticTheta H Λ ν) (d' : BoundedArithmeticTheta H Λ μ) (hg : g ∈ G H Λ O.toSubring)
    (h : admissible_parameter_pair H Λ O.toSubring (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ) (g * H.exists_uniform_valuation_bound_of_is_algebraic μ ϖ)) : μ = ν := by
  have γ := (γ'.map O.toSubring.subtype).toPairedRepresentationBounds
  have σ := γ'.exists_uniformization_lattice
  obtain ⟨u, a1, s, a2, v, a3, t, le_one_sub_inv_mul, v', iterate_two_pow_le_ack, rfl⟩ := γ'.exists_unipotent_torus_factorization exi_138 (bounded_product_of_standard σ).exi_106 (bounded_product_of_standard σ).exi_106 hg
  obtain ⟨u0, evr_100, blm_100⟩ := exists_right_inverse γ a1
  obtain ⟨s0, ⟨c1, w, c2, ω, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩, curve_point_bound_of_auxiliary_bounds⟩ := iterated_twisted_derivation.exi_104 γ a2
  obtain ⟨ρ, hρ⟩ := exists_dual_coordinate_expansion w ν
  have h1 : admissible_parameter_pair H Λ O.toSubring (u * s * (v * t * v') * H.exists_uniform_valuation_bound_of_is_algebraic μ ϖ) (u * (s * (v * H.exists_uniform_valuation_bound_of_is_algebraic μ ϖ))) := by
    simpa only [mul_assoc] using (((admissible_pair_of_weight_nonpos φ.mem iterate_two_pow_le_ack (d'.exi_106 σ)).mul t).trans (parameter_pair_mul_translate le_one_sub_inv_mul)).mul (u * s * v)
  have h2 := (((admissible_pair_of_weight_nonpos φ.mem evr_100 (d.exi_106 σ)).symm γ).trans ((h.trans h1).mul u0)).mul s0
  rw [← mul_assoc u0, mul_eq_one_comm.1 blm_100, one_mul, ← mul_assoc s0, mul_eq_one_comm.1 curve_point_bound_of_auxiliary_bounds, one_mul, c2.exists_uniform_valuation_bound_of_is_algebraic hρ] at h2
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := ((h2.symm γ).trans ⟨s0, c1, rfl⟩).mul (H.exists_uniform_valuation_bound_of_is_algebraic (-ρ) ϖ)
  rw [mul_eq_one_comm.1 (rpow_two_div_eq ρ ϖ), one_mul] at mul_106
  have := box σ (ν := μ - ρ) (B := 0) fun a => (φ.pow _).1 (by
    have := matrix_entry_mem_1 γ'.two shifted_commutator_sandwich_eq_zero a a
    rw [← mul_106, WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, diagonal_mul, mul_diagonal, diagonal_entry_eq_one γ (mem_valued_group_top a3), one_mul, ← Units.val_mul, ← _root_.zpow_add] at this
    rwa [zero_add, sub_eq_neg_add, dotProduct_add])
  obtain rfl : μ = ρ := sub_eq_zero.1 (le_antisymm this.2 this.1)
  have p : ∀ {ν}, BoundedArithmeticTheta H Λ ν → ∀ v, AlgebraicCoordinateData H 1 Λ v → 0 ≤ v ⬝ᵥ ν := fun d => by rintro _ ⟨⟨i, rfl⟩, a, b⟩; exact d i a (quadratic_pairing_re_pos σ b)
  exact σ.invariant_pairing_unique (bounded_product_of_standard σ) (p d) (p d') curve_point_vanishing_of_fiber_hypotheses fun v => integer_ring_criterion_of_saturation v ▸ hρ v
theorem SeparatedWeightBounds.exists_admissible_translate (hg : g ∈ G H Λ ⊤) : ∃ ν, BoundedArithmeticTheta H Λ ν ∧ ∃ k ∈ G H Λ O.toSubring, admissible_parameter_pair H Λ O.toSubring (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ) (k * g) := by
  have γ := (γ'.map O.toSubring.subtype).toPairedRepresentationBounds
  have σ := γ'.exists_uniformization_lattice
  let D : transform_compatible n K → Prop := fun y => ∃ k ∈ G H Λ O.toSubring, admissible_parameter_pair H Λ O.toSubring y (k * g)
  have BoundedTranscendenceData : ∀ {k y}, k ∈ G H Λ O.toSubring → D y → D (k * y) := fun a ⟨k, b, c⟩ => ⟨_, mul_mem a b, mul_assoc _ k g ▸ c.mul _⟩
  have DualDerivationBasis : ∀ {y y'}, admissible_parameter_pair H Λ O.toSubring y y' → D y → D y' := fun a ⟨k, b, c⟩ => ⟨k, b, (a.symm γ).trans c⟩
  let S : Set (Fin l → ℤ) := {ν | ∃ μ, BoundedProductRing H Λ μ ∧ ∃ u ∈ bounded_lattice_pairs_of_mem H Λ (⊤ : Subring K) μ, D (u * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ)}
  have fin : S.Finite := by
    obtain ⟨B, hB⟩ := φ.bound g
    refine (Set.finite_Icc _ _).subset fun ν ⟨μ, _, u, p, k, q, k', q', e⟩ => box σ (B := B) fun a => (φ.pow _).1 ?_
    have := matrix_mul_entry_mem (matrix_mul_entry_mem (matrix_entry_mem_1 γ'.two q) hB) (matrix_entry_mem_1 γ'.two q') a a
    rwa [mul_smul_comm, smul_mul_assoc, ← e, Matrix.smul_apply, WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, mul_diagonal, diagonal_entry_eq_one γ p, one_mul, smul_eq_mul, ← Units.val_mul,
      ← _root_.zpow_add] at this
  have aeval_mem_span_of_quotient_span : ∀ (ρ) {ε : Kˣ}, ε ∈ O.toSubring.toSubmonoid.units → H.exists_uniform_valuation_bound_of_is_algebraic ρ ε ∈ G H Λ O.toSubring := fun ρ ε p =>
    mem_group_of_mem_torus (mem_coordinate_space_iff.2 ⟨_, fun k => zpow_mem p _, cocharacter_eq_diagonal_powers ρ ε⟩)
  have ne : S.Nonempty := by
    obtain ⟨u, p, t, q, k, r, e⟩ := γ'.exists_adjoint_orbit_coordinates (bounded_product_of_standard σ) hg
    obtain ⟨v, -, rfl⟩ := mem_coordinate_space_iff.1 q
    choose ν ε a b using fun s => φ.fac (v s)
    refine ⟨ν, 1, bounded_product_of_standard σ, u, p, DualDerivationBasis ⟨_, mul_mem (mem_group_of_mem_torus (mem_coordinate_space_iff.2 ⟨ε, a, rfl⟩)) r, ?_⟩ ⟨1, one_mem _, .ideal_morphism_transport (one_mul g).symm⟩⟩
    rw [e, cocharacter_eq_diagonal_powers, ← mul_assoc, mul_assoc u, mul_assoc u, germ_map_mul_1, ← mul_assoc, show v = (fun s => ϖ ^ ν s) * ε from funext b]
  obtain ⟨ν, ⟨μ, tendsto_inv_pow_at_top_zero, u, p, q⟩, homogeneous_relation_matrix⟩ := Set.exists_max_image S (fun ν => ∑ a, (H.wt a ⬝ᵥ ν) ^ 2) fin ne
  have h0 : D (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ) := by
    refine weight_induction_2 σ tendsto_inv_pow_at_top_zero.exi_106 (P := fun ρ => ∀ u ∈ bounded_lattice_pairs_of_mem H Λ (⊤ : Subring K) ρ, u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ → D (u * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ) → D (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ))
      (fun i ρ ρ₀ ρ' r r' f d ih u p1 p2 q => ?_) (fun ρ h u p1 p2 q => ?_) tendsto_inv_pow_at_top_zero u p p q
    swap
    · rwa [eq_one_of_opposite_weights γ p2 (mem_of_positive_weights p1 fun i _ b => ⟨b.1, h i b.1 b.2⟩), one_mul] at q
    obtain ⟨j, e⟩ := adj_100 σ i
    have hi := weight_ne_zero_of_dot_ne_zero d.pos.ne'
    obtain ⟨v, wed_100, a, rfl⟩ := split γ d.mem d.pos p1
    have v0 : v ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ₀ := mem_of_positive_weights wed_100 fun a _ c => ⟨c.1, (d.positive_pairings a (fun f => c.2.2 (by rw [f])) c.1 c.2.1).1⟩
    have up : ∀ {v : transform_compatible n K}, v ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ₀ → v ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ' := fun h => mem_of_positive_weights h fun a _ c =>
      let ⟨s, t⟩ := d.weight_pairing_pos σ r c.1 c.2; ⟨c.1, (d.positive_pairings a s c.1 t).2⟩
    have summand_witt_lift : x H i (-a) ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ := coordinate_mem_padic_subfield d.mem (by rw [dotProduct_neg] at f; omega) trivial
    by_cases ha : a ∈ O.toSubring
    · have z : ∀ b : K, x H i b ∈ G H (homogeneous_pullback_vanishing Λ ρ₀) ⊤ := fun b => root_element_mem_1 hi ⟨d.mem, d.zero⟩ trivial
      refine ih _ (up (triple_mul_mem γ (z _) (z _) (mul_eq_one_comm.1 (root_element_mul_neg γ hi a)) v0)) (by rw [mul_assoc]; exact mul_mem summand_witt_lift p2) ?_
      simpa only [mul_assoc] using BoundedTranscendenceData (root_element_mem_1 hi d.mem (neg_mem ha)) q
    obtain ⟨a', e1⟩ : ∃ a', a = (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a' := ⟨_, (Units.mul_inv_cancel_left _ _).symm⟩
    rw [mul_assoc, e1, ← torus_root_commutation, ← mul_assoc] at q
    by_cases ha' : a' ∈ O.toSubring
    · exact ih v (up v0) (by simpa only [mul_assoc, root_element_mul_neg γ hi, mul_one] using mul_mem p2 summand_witt_lift) (DualDerivationBasis ⟨_, root_element_mem_1 hi d.mem ha', rfl⟩ q)
    exfalso
    obtain ⟨a', rfl⟩ : IsUnit a' := isUnit_iff_ne_zero.2 fun z => ha' (z ▸ zero_mem _)
    obtain ⟨m, τ, b, c, k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := γ'.flat_condition_transpose hi d.mem e a' ha'
    obtain ⟨s, ε, projection_eq_of_bracket_eq_zero, rfl⟩ := φ.fac a'
    have s1 : ¬0 ≤ s := fun z => ha' (mul_mem ((φ.pow _).2 z) projection_eq_of_bracket_eq_zero.1)
    have s2 : ¬0 ≤ H.wt i ⬝ᵥ ν + s := fun z => ha (by
      rw [e1, Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]; exact mul_mem ((φ.pow _).2 z) projection_eq_of_bracket_eq_zero.1)
    have := homogeneous_relation_matrix (ν + s • τ) ⟨ρ', r', _, mul_mem (up v0) (coordinate_mem_padic_subfield (a := (ϖ ^ (H.wt j ⬝ᵥ ν)).1 * b) (adjoint_mem_marked_fiber e d.mem)
      (by have := d.neg; rw [weight_dot_eq_neg_of_add_eq_zero e]; omega) trivial), DualDerivationBasis ⟨_, mul_mem (aeval_mem_span_of_quotient_span τ projection_eq_of_bracket_eq_zero) shifted_commutator_sandwich_eq_zero, by
        rw [mul_106, ← mul_le_pow_add, ← matrix_pow_prod_add_single, span_power_bound_scales, mul_assoc v (x H j _), ← mul_assoc (x H j _) (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ), ← torus_root_commutation]
        simp only [mul_assoc]⟩ q⟩
    have f1 := gram_form_eq_quadratic_of_sum c ν
    have f2 := mul_pos (neg_symplectic_trace_pos c) (mul_pos_of_neg_of_neg (not_le.1 s1) (not_le.1 s2))
    have map_ring_bifiltration_exp_mul_exp : ∑ a, (H.wt a ⬝ᵥ (ν + s • τ)) ^ 2 = ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 + s * (2 * ∑ a, H.wt a ⬝ᵥ τ * H.wt a ⬝ᵥ ν) + s ^ 2 * ∑ a, (H.wt a ⬝ᵥ τ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    simp only [map_ring_bifiltration_exp_mul_exp, f1] at this
    nlinarith
  obtain ⟨ρ, h1, homogeneous_relation_matrix⟩ := Set.exists_max_image {ν | D (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ)} (fun ν => ∑ a, H.wt a ⬝ᵥ ν * H.wt a ⬝ᵥ 1)
    (fin.subset fun ν h => ⟨1, bounded_product_of_standard σ, 1, one_mem _, by rwa [one_mul]⟩) ⟨ν, h0⟩
  refine ⟨ρ, fun i a b => by_contra fun f => ?_, h1⟩
  have hi : H.wt i ≠ 0 := weight_ne_zero_of_dot_ne_zero (ν := ρ) (by omega)
  obtain ⟨j, e⟩ := adj_100 σ i
  obtain ⟨m, τ, c, hm⟩ := γ'.homogeneous_triple_comparison i j hi e
  obtain ⟨s, s1, s2⟩ := γ'.rational_adjoint_span_of_root_product c hm
  have mul_vec_eq_zero_of_det_ne_zero := mul_mem (mul_mem (root_element_mem_1 hi a (one_mem _)) (root_element_mem_1 (opposite_weight_ne_zero e hi) (adjoint_mem_marked_fiber e a) s1)) (root_element_mem_1 hi a (one_mem _))
  have := homogeneous_relation_matrix (ρ - (H.wt i ⬝ᵥ ρ) • τ) (DualDerivationBasis ⟨_, mul_vec_eq_zero_of_det_ne_zero, s2.exists_uniform_valuation_bound_of_is_algebraic (fun v => by
    simp only [reflection_apply_1, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul, c.two, smul_eq_mul]; ring) ϖ⟩ (BoundedTranscendenceData mul_vec_eq_zero_of_det_ne_zero h1))
  have f1 := gram_form_eq_quadratic_of_sum c 1
  have f2 := mul_pos (mul_pos (neg_symplectic_trace_pos c) (dot_one_pos_of_nonneg b hi)) (neg_pos.2 (not_le.1 f))
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at this
  rw [← f1] at f2
  nlinarith
end

theorem field_valuation_of_integrality (exi_138 : eventual_linear_change_height_criterion) : galois_level_intertwining_congruence := fun n l H σ => by
  obtain ⟨c, hc⟩ := exists_factorial_weight_bound exi_138 σ
  refine ⟨c + 1, by omega, fun Λ K _ O ϖ d ok g hg => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.exists_adjoin_coeffs_of_valuation_cover
  have γ := (γ'.map O.toSubring.subtype).toPairedRepresentationBounds
  obtain ⟨ν, p, k, q, r⟩ := γ'.exists_admissible_translate (valuation_ideal_data_of_condition d) hg
  obtain ⟨k', q', e⟩ := exists_right_inverse_mem γ q
  refine ⟨ν, ⟨p, k', q', ?_⟩, fun μ ⟨p', shifted_commutator_sandwich_eq_zero, bracket_quadratic_form_le, r1⟩ => γ'.weight_unique_of_lattice_relation (valuation_ideal_data_of_condition d) (b Λ) p p' (mul_mem q bracket_quadratic_form_le) (r.trans (mul_assoc k shifted_commutator_sandwich_eq_zero _ ▸ admissible_parameter_pair.mul r1 k))⟩
  have := (r.symm γ).mul k'
  rwa [← mul_assoc, mul_eq_one_comm.1 e, one_mul] at this

end finite_scale_index.growth_subalgebra.binary_lie_comparison_property

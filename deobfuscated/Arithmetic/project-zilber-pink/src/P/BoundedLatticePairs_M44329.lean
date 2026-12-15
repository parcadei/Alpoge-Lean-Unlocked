import P.ExistsUniformValuationBoundOfIsAlgebra_M88712
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.binary_lie_comparison_property
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R] {Λ : IntegralLieBracketBasis l} {A : Subring R} {Ψ h_loc_7724 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : transform_compatible n R}

variable (H A) in
def BoundedLatticePairs (Q : Fin n → R → Prop) (N : ℕ) (g : transform_compatible n R) : Prop := ∃ s : List (Fin n × R), s.length ≤ N ∧ (∀ p ∈ s, Q p.1 p.2) ∧
  ∃ t ∈ T H A, g = (s.map fun p => x H p.1 p.2).prod * t
variable {Q Q' : Fin n → R → Prop} {N N' : ℕ} {s : List (Fin n)}
theorem BoundedLatticePairs.mono (h : BoundedLatticePairs H A Q N g) (e : N ≤ N') (k : ∀ i a, Q i a → Q' i a) : BoundedLatticePairs H A Q' N' g :=
  let ⟨s, a, b, c⟩ := h; ⟨s, a.trans e, fun p q => k _ _ (b p q), c⟩
theorem BoundedLatticePairs.tor (h : g ∈ T H A) : BoundedLatticePairs H A Q 0 g := ⟨[], le_rfl, by simp, g, h, by simp⟩
theorem BoundedLatticePairs.F {a : complex_coordinate_condition n R} (h : ∀ i ∈ s, Q i (a i)) : BoundedLatticePairs H A Q s.length (F H s a) :=
  ⟨s.map fun i => (i, a i), by simp, by simpa using h, 1, one_mem _, by rw [List.map_map, mul_one]; rfl⟩
theorem ordered_product_fixed_space (u : Fin l → Rˣ) (s : List (Fin n × R)) : exists_uniform_fixed_space_bounds H u * (s.map fun p => x H p.1 p.2).prod =
    ((s.map fun p => (p.1, (exi_103 u (H.wt p.1)).1 * p.2)).map fun p => x H p.1 p.2).prod * exists_uniform_fixed_space_bounds H u := by
  induction s with
  | nil => simp
  | cons p s ih => simp only [List.map_cons, List.prod_cons]; rw [← mul_assoc, torus_mul_root_element, mul_assoc, ih, mul_assoc]
theorem BoundedLatticePairs.mul (k : ∀ i a, ∀ r ∈ A, Q i a → Q i (r * a)) (h : BoundedLatticePairs H A Q N g) (h' : BoundedLatticePairs H A Q N' g') : BoundedLatticePairs H A Q (N + N') (g * g') := by
  obtain ⟨s, a, b, t, c, rfl⟩ := h
  obtain ⟨s', a', b', t', c', rfl⟩ := h'
  obtain ⟨u, d, rfl⟩ := mem_coordinate_space_iff.1 c
  refine ⟨s ++ s'.map fun p => (p.1, (exi_103 u (H.wt p.1)).1 * p.2), by simpa using add_le_add a a', fun p q => ?_, _, mul_mem c c', ?_⟩
  · rcases List.mem_append.1 q with q | q
    · exact b p q
    · obtain ⟨p, r, rfl⟩ := List.mem_map.1 q
      exact k _ _ _ (inv_sqrt_one_add_sq_mem d _).1 (b' p r)
  · rw [List.map_append, List.prod_append, mul_assoc, ← mul_assoc (exists_uniform_fixed_space_bounds H u), ordered_product_fixed_space, mul_assoc, mul_assoc]
variable (H A) in
def entry_condition (S : Set (Fin n)) (i : Fin n) (a : R) : Prop := H.wt i ≠ 0 ∧ i ∈ S ∧ a ∈ A
theorem ad_eigenvector_blocks {S} (i) (a : R) : ∀ r ∈ A, entry_condition H A S i a → entry_condition H A S i (r * a) := fun _ p q => ⟨q.1, q.2.1, mul_mem p q.2.2⟩
theorem BoundedLatticePairs.G (h : BoundedLatticePairs H A (entry_condition H A {i | H.wt i ∈ Λ}) N g) : g ∈ G H Λ A := by
  obtain ⟨s, -, b, t, c, rfl⟩ := h
  refine mul_mem (list_prod_mem fun _ q => ?_) (mem_group_of_mem_torus c)
  obtain ⟨p, r, rfl⟩ := List.mem_map.1 q
  exact root_element_mem_1 (b p r).1 (b p r).2.1 (b p r).2.2
theorem smooth_exterior_expression (Ψ : Set (Fin l → ℤ)) : ∃ s : List (Fin n), s.Nodup ∧ s.length ≤ n ∧ ∀ i, i ∈ s ↔ H.wt i ∈ Ψ := by
  classical
  exact ⟨(Finset.univ.filter fun i => H.wt i ∈ Ψ).toList, Finset.nodup_toList _,
    (Finset.nodup_toList _).length_le_card.trans_eq (Fintype.card_fin n), by simp⟩
theorem exists_supported_product_coordinates (γ' : PairedRepresentationBounds H A) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ arithmetic_function_family_of_intertwining Λ ν 0) (h : g ∈ bounded_lattice_pairs_of_mem H Λ A ν) :
    ∃ a : complex_coordinate_condition n R, (∀ i, a i ∈ A) ∧ (∀ i, i ∉ s → a i = 0) ∧ g = F H s a := by
  obtain ⟨g, h0, rfl⟩ := (map_unipotent_subtype A γ'.two _).ge h
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ'.addition_formula_derivatives (presentation_add_mem Λ) nd hs ((mem_padic_subfield_top_iff γ').1 h0)
  refine ⟨fun i => a i, fun i => (a i).2, fun i b => congrArg Subtype.val (a1 i b), ?_⟩
  show A.subtype.mapMatrix (F H s a) = _
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => map_matrix_generator _ γ'.two i _)
theorem BoundedLatticePairs.bounded_lattice_pairs_of_mem (γ' : PairedRepresentationBounds H A) (h : g ∈ bounded_lattice_pairs_of_mem H Λ A ν) (k : ∀ i, H.wt i ∈ arithmetic_function_family_of_intertwining Λ ν 0 → ∀ a ∈ A, Q i a) : BoundedLatticePairs H A Q n g := by
  obtain ⟨s, nd, e, hs⟩ := smooth_exterior_expression (H := H) (arithmetic_function_family_of_intertwining Λ ν 0)
  obtain ⟨a, a1, -, rfl⟩ := exists_supported_product_coordinates γ' nd hs h
  exact (BoundedLatticePairs.F fun i b => k i ((hs i).1 b) _ (a1 i)).mono e fun _ _ => id
theorem exists_bounded_lattice_pairs {ω : period_endomorphism_algebra l} (h : ω ∈ wronskian_linear_combination_eventually H Λ) : ∃ N, ∀ (R : Type) [CommRing R] (A : Subring R), SeparatedWeightBounds H A →
    ∃ (g : transform_compatible n R) (w : complex_vector_locus l), Mat_100 H w g ∧ (∀ v, w v = ω v) ∧ BoundedLatticePairs H A (entry_condition H A {i | H.wt i ∈ Λ}) N g := by
  unfold wronskian_linear_combination_eventually at h
  induction h using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    refine ⟨3, fun R _ A γ => ?_⟩
    have hi : H.wt i ≠ 0 := weight_ne_zero_of_dot_ne_zero (by rw [c.two]; omega)
    obtain ⟨m', _, c', u⟩ := γ.homogeneous_triple_comparison i j hi c.adj_100
    obtain ⟨b, p, q⟩ := γ.rational_adjoint_span_of_root_product c (by rwa [c.multiplicity_eq_commutator_entry, ← c'.multiplicity_eq_commutator_entry])
    refine ⟨_, _, q, fun _ => rfl, [(i, 1), (j, b), (i, 1)], le_rfl, ?_, 1, one_mem _, by simp [mul_assoc]⟩
    have r : entry_condition H A {i | H.wt i ∈ Λ} i 1 := ⟨hi, h, one_mem _⟩
    have r' : entry_condition H A {i | H.wt i ∈ Λ} j b := ⟨opposite_weight_ne_zero c.adj_100 hi, adjoint_mem_marked_fiber c.adj_100 h, p⟩
    simp [r, r']
  | one => exact ⟨0, fun R _ A _ => ⟨1, _, rational_adjoint_span_of_mem (one_mem (T H A)), fun _ => rfl, .tor (one_mem _)⟩⟩
  | mul _ _ _ _ a b =>
    obtain ⟨N, a⟩ := a
    obtain ⟨N', b⟩ := b
    refine ⟨N + N', fun R _ A γ => ?_⟩
    obtain ⟨g, w, a1, a2, a3⟩ := a R A γ
    obtain ⟨g', w', evr_100, blm_100, def_100⟩ := b R A γ
    exact ⟨_, _, a1.mul evr_100, fun v => by rw [AddEquiv.trans_apply, a2, blm_100]; rfl, a3.mul ad_eigenvector_blocks def_100⟩
variable (H) in
theorem differential_membership_iff : ∃ N, ∀ (Λ : IntegralLieBracketBasis l) (R : Type) [CommRing R] [Nontrivial R] (A : Subring R), SeparatedWeightBounds H A → ∀ g ∈ iterated_twisted_derivation H Λ A,
    BoundedLatticePairs H A (entry_condition H A {i | H.wt i ∈ Λ}) N g := by
  let P : Set (Fin n) × (Fin n → Fin n) → ℕ → Prop := fun p N => ∀ (R : Type) [CommRing R] (A : Subring R), SeparatedWeightBounds H A →
    ∃ (g : transform_compatible n R) (w : complex_vector_locus l), Mat_100 H w g ∧ (∀ j, H.wt (p.2 j) = w (H.wt j)) ∧ BoundedLatticePairs H A (entry_condition H A p.1) N g
  have : ∀ p, ∃ N, (∃ N, P p N) → P p N := fun p => (em (∃ N, P p N)).elim (fun ⟨N, h⟩ => ⟨N, fun _ => h⟩) fun h => ⟨0, fun z => (h z).elim⟩
  choose M hM using this
  obtain ⟨N, hN⟩ := Finite.exists_le M
  refine ⟨N, fun Λ R _ _ A γ' g ⟨a, w, b, ω, c, d⟩ => ?_⟩
  have γ := γ'.map A.subtype
  choose f hf using b.ex γ.toPairedRepresentationBounds a
  obtain ⟨exists_symplectic_action_with_shift, h1⟩ := exists_bounded_lattice_pairs c
  obtain ⟨symmetric_shear_conjugation, wei_121, p, q, r⟩ := hM ({i | H.wt i ∈ Λ}, f) ⟨exists_symplectic_action_with_shift, fun R _ A γ => let ⟨g, w, p, q, r⟩ := h1 R A γ
    ⟨g, w, p, fun j => by rw [q, ← d]; exact (hf j).1, r⟩⟩ R A γ'
  obtain ⟨t, t1, rfl⟩ := γ.exists_factor_cyclic_quotient γ'.two a r.G (fun s t z => b s t (by rwa [← (hf t).1, q])) p
  exact (r.mul ad_eigenvector_blocks (.tor t1)).mono (hN _) fun _ _ => id
theorem torus_mul_ordered_product (ν) (ϖ : Rˣ) (s : List (Fin n)) (a : complex_coordinate_condition n R) :
    H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * F H s a = F H s (fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ := by
  induction s with
  | nil => simp [F]
  | cons i s ih => simp only [F, List.map_cons, List.prod_cons] at ih ⊢; rw [← mul_assoc, torus_root_commutation, mul_assoc, ih, mul_assoc]
theorem coordinates_mem_of_matrix_mem (γ : PairedRepresentationBounds H R) (γ' : PairedRepresentationBounds H A) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ arithmetic_function_family_of_intertwining Λ ν 0) {a : complex_coordinate_condition n R} (h : ∀ i, i ∉ s → a i = 0)
    (e : ∀ i j, F H s a i j ∈ A) (i) : a i ∈ A := by
  have p := (γ.theta_map_membership (presentation_add_mem Λ) (fun i => (hs i).1) a).1
  obtain ⟨b, evr_100, blm_100⟩ := exists_supported_product_coordinates γ' nd hs (mem_valued_group_of_entries γ γ' ((mem_padic_subfield_top_iff γ).2 p) e)
  rw [(γ.addition_formula_derivatives (presentation_add_mem Λ) nd hs p).unique ⟨h, rfl⟩ blm_100]
  exact evr_100 i

theorem valuation_field_of_polynomial (exi_138 : eventual_linear_change_height_criterion) : bounded_root_factorization_over_valuation_ring := fun n l H σ => by
  obtain ⟨c, hc⟩ := exists_factorial_weight_bound exi_138 σ
  obtain ⟨N, hN⟩ := differential_membership_iff H
  refine ⟨c + N + 5 * n + 1, by omega, fun Λ K _ O ϖ hϖ ok ν k hk h => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.exists_adjoin_coeffs_of_valuation_cover
  have γ := (γ'.map O.toSubring.subtype).toPairedRepresentationBounds
  have W : ∀ {Λ g}, g ∈ G H Λ O.toSubring → BoundedLatticePairs H O.toSubring (entry_condition H O.toSubring {i | H.wt i ∈ Λ}) (n + N + (n + 0 + n)) g := fun {Λ g} hg => by
    obtain ⟨u, a1, s, a2, v, a3, t, le_one_sub_inv_mul, v', iterate_two_pow_le_ack, rfl⟩ := γ'.exists_unipotent_torus_factorization (b Λ) (bounded_product_of_standard σ) (bounded_product_of_standard σ) hg
    have p : ∀ {ν g}, g ∈ bounded_lattice_pairs_of_mem H Λ O.toSubring ν → BoundedLatticePairs H O.toSubring (entry_condition H O.toSubring {i | H.wt i ∈ Λ}) n g := fun h =>
      .bounded_lattice_pairs_of_mem γ'.toPairedRepresentationBounds h fun i p a q => ⟨ne_zero_of_mem_transport p, p.1, q⟩
    exact ((p a1).mul ad_eigenvector_blocks (hN Λ K _ γ' s a2)).mul ad_eigenvector_blocks (((p a3).mul ad_eigenvector_blocks (.tor le_one_sub_inv_mul)).mul ad_eigenvector_blocks (p iterate_two_pow_le_ack))
  let Q : Fin n → K → Prop := fun i a => H.wt i ≠ 0 ∧ H.wt i ∈ Λ ∧ a ∈ O.toSubring ∧ (ϖ ^ (-(H.wt i ⬝ᵥ ν))).1 * a ∈ O.toSubring
  show BoundedLatticePairs H O.toSubring Q _ k
  by_cases z : ϖ⁻¹.1 ∈ O.toSubring
  · exact (W hk).mono (by omega) fun i a q => ⟨q.1, q.2.1, q.2.2,
      mul_mem (zpow_mem (show ϖ ∈ O.toSubring.toSubmonoid.units from ⟨hϖ, z⟩) _).1 q.2.2⟩
  have map_mod_principal : ∀ i a, ∀ r ∈ O.toSubring, Q i a → Q i (r * a) := fun i a r p q =>
    ⟨q.1, q.2.1, mul_mem p q.2.2.1, by rw [mul_left_comm]; exact mul_mem p q.2.2.2⟩
  obtain ⟨u, a1, m, a2, u', a3, rfl⟩ := γ'.exists_bounded_integral_realization (ν := -ν) (b Λ) hk fun s t f r r1 r2 => by
    have := mul_mem (matrix_entry_mem_1 γ'.two h s t) r1
    rw [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, mul_diagonal, diagonal_mul, mul_right_comm, mul_assoc _ _ r, r2, mul_one, ← Units.val_mul, ← _root_.zpow_add,
      uniformizer_zpow_mem_iff hϖ z] at this
    rw [sub_dotProduct, dotProduct_neg (H.wt t)] at f
    omega
  have pi := rpow_two_div_eq (H := H) ν ϖ
  have adjoint_conjugate_bracket_coordinates : ∀ v ∈ homogeneous_pullback_vanishing Λ (-ν), v ⬝ᵥ ν = 0 := fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (mem_orthogonal_top_iff.1 p).2)
  have lo : ∀ {i}, H.wt i ∈ arithmetic_function_family_of_intertwining Λ (-ν) 0 → H.wt i ⬝ᵥ ν ≤ 0 := fun p => by have := p.2; rw [dotProduct_neg] at this; omega
  have h1 : admissible_parameter_pair H Λ O.toSubring (m * (u' * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ)) (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ) :=
    ((admissible_pair_of_weight_nonpos hϖ a3 fun i _ p => ⟨p.1, lo p⟩).mul m).trans ⟨m, filtration_antitone inf_le_left a2, commute_with_weight_operator a2 adjoint_conjugate_bracket_coordinates ϖ⟩
  obtain ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison⟩ := ((h1.symm γ).mul (H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ * u)).trans (c := 1) ⟨_, h, by simp only [mul_assoc, one_mul]⟩
  obtain ⟨s, nd, e, hs⟩ := smooth_exterior_expression (H := H) (arithmetic_function_family_of_intertwining Λ (- -ν) 0)
  obtain ⟨a, p1, p2, rfl⟩ := exists_supported_product_coordinates γ'.toPairedRepresentationBounds nd hs a1
  rw [torus_mul_ordered_product, mul_assoc, mul_eq_one_comm.1 pi, mul_one, one_mul] at connected_invariant_open_comparison
  have projection_eq_of_bracket_eq_zero := coordinates_mem_of_matrix_mem γ γ'.toPairedRepresentationBounds nd hs (fun i q => by rw [p2 i q, mul_zero]) (connected_invariant_open_comparison ▸ matrix_entry_mem_1 γ'.two scaled_product_le_scaled_sq)
  refine ((((BoundedLatticePairs.F fun i q => ⟨ne_zero_of_mem_transport ((hs i).1 q), ((hs i).1 q).1, p1 i, dotProduct_neg (H.wt i) ν ▸ projection_eq_of_bracket_eq_zero i⟩).mono e fun _ _ => id).mul map_mod_principal
    ((W a2).mono le_rfl fun i a q => ⟨q.1, (mem_orthogonal_top_iff.1 q.2.1).1, q.2.2, mul_mem (nonnegative_zpow_mem hϖ (by rw [adjoint_conjugate_bracket_coordinates _ q.2.1]; omega)) q.2.2⟩)).mul map_mod_principal
    (.bounded_lattice_pairs_of_mem γ'.toPairedRepresentationBounds a3 fun i p a q => ⟨ne_zero_of_mem_transport p, p.1, q, mul_mem (nonnegative_zpow_mem hϖ (neg_nonneg.2 (lo p))) q⟩)).mono (by omega) fun _ _ => id

end finite_scale_index.growth_subalgebra.binary_lie_comparison_property

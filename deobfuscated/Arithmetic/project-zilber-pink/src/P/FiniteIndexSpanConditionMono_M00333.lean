import P.MatrixGroupDataComparison_M86399

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties
open is_admissible_matrix.galois_equivariant_correspondence_growth (complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds is_algebraic_of_mem_adjoin_1 theta_transformation_law_1 integral_differential_tensor_lattice)
open MatrixSubmoduleGeometry (exists_integral_adjoint_separator mixed_monomial_coordinate exists_fraction_of_adjoin_eq PeriodUniformization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem parametric_data_of_nonzero (h0 : integral_differential_tensor_lattice) {κ : Type} [Fintype κ] {k : galois_equivariant_correspondence_growth.Equ_100} [FiniteDimensional ℚ k] {x : κ → ℂ} (h : ArithmeticProjectorData k x) (ne : x ≠ 0) :
    NaturalScalarFamilyCondition (definable_coordinate_bounds x) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  exact (h0.1 _ _).2.1.2 ⟨Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩, fun a b => IntermediateField.isAlgebraic_iff.1
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, div_mem (h _ _) (h _ _)⟩ : k))⟩

theorem projector_data_of_proportional (h0 : integral_differential_tensor_lattice) (h1 : intermediate_field_relation_hypothesis) {κ κ' : Type} [Fintype κ] [Fintype κ'] {k : galois_equivariant_correspondence_growth.Equ_100} [FiniteDimensional ℚ k] {x : κ → ℂ}
    (h : ArithmeticProjectorData k x) {y : κ' → ℂ} (ne : y ≠ 0) (f : κ' → κ) {s : ℂ} (s0 : s ≠ 0) (e : ∀ i, x (f i) = y i * s) :
    NaturalScalarFamilyCondition y ∧ complex_vector_height y ≤ complex_vector_height (definable_coordinate_bounds x) ∧ ArithmeticProjectorData k y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  have r : ∀ a b, y a / y b = definable_coordinate_bounds x (f a, f b) := fun a b => by rw [definable_coordinate_bounds, e, e, mul_div_mul_right _ _ s0]
  have a := (h1.1 _ _ ((y i)⁻¹ • y) _ 0 (root_value_le_of_monic fun a => ⟨1, 1, (f a, f i), one_ne_zero, one_pow 1, by
    rw [← r, one_mul, div_eq_inv_mul]; rfl⟩)).2 (parametric_data_of_nonzero h0 h (Function.ne_iff.2 ⟨f i, e i ▸ mul_ne_zero hi s0⟩))
    (smul_ne_zero (inv_ne_zero hi) ne)
  have b := (h1.2.1 _ _ a.1).1 _ hi
  rw [smul_inv_smul₀ hi] at b
  exact ⟨b.1, b.2.trans_le (by simpa using a.2), fun a b => r a b ▸ h _ _⟩

theorem exists_common_finite_extension {I : Type} [Fintype I] (k : galois_equivariant_correspondence_growth.Equ_100) [FiniteDimensional ℚ k] {P : I → galois_equivariant_correspondence_growth.Equ_100 → Prop} {b : ℕ}
    (h : ∀ i, ∃ K : galois_equivariant_correspondence_growth.Equ_100, FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ b ∧ ∀ K', K ≤ K' → P i K') :
    ∃ K : galois_equivariant_correspondence_growth.Equ_100, FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * b ^ Fintype.card I ∧ ∀ i, P i K := by
  classical
  choose K f d h using h
  suffices H : ∀ s : Finset I, ∃ L : galois_equivariant_correspondence_growth.Equ_100, FiniteDimensional ℚ L ∧ k ≤ L ∧
      Module.finrank ℚ L ≤ Module.finrank ℚ k * b ^ s.card ∧ ∀ i ∈ s, K i ≤ L from
    (H Finset.univ).imp fun L H => ⟨H.1, H.2.1, H.2.2.1, fun i => h i L (H.2.2.2 i (Finset.mem_univ i))⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨k, inferInstance, le_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨L, _, l1, exists_square_decomposition_of_quartic, exi_119⟩ := ih
    refine ⟨L ⊔ K a, inferInstance, le_sup_of_le_left l1, (IntermediateField.finrank_sup_le _ _).trans ?_,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨le_sup_right, fun i hi => le_sup_of_le_left (exi_119 i hi)⟩⟩
    rw [Finset.card_insert_of_notMem ha, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul exists_square_decomposition_of_quartic (d a)

theorem arithmetic_point_of_height_bound (h0 : integral_differential_tensor_lattice) (map_ring_bifiltration_exp_mul_exp : MatrixSubmoduleGeometry.binary_cubic_value_1) {M : ℕ} {k : galois_equivariant_correspondence_growth.Equ_100} {τ : WittCoordinateLift g} (hk : GeneratedFunctionAlgebra M k τ) (ne : number_field_evaluation_estimate M τ ≠ 0) {X : ℝ}
    (d : Module.finrank ℚ k ≤ X) (h : complex_vector_height (number_field_evaluation_estimate M τ) ≤ X) : arithmetic_point_condition M k τ (X * X) := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 ne
  have := hk.2.1
  have : NumberField k := {}
  have frame_residual : (fun i => (⟨_, hk.2.2.2 c i⟩ : k)) ≠ 0 := fun h => div_ne_zero hc hc (congrArg Subtype.val (congrFun h c))
  obtain ⟨s, s0, hs⟩ := map_ring_bifiltration_exp_mul_exp k _ _ frame_residual
  have d0 : (0 : ℝ) < Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  rw [((h0.1 _ _).1 _ ⟨k, this, _, _, hc, frame_residual, fun i => (mul_div_cancel₀ _ hc).symm, (div_mul_cancel₀ _ d0.ne').symm⟩).1,
    div_le_iff₀ d0] at h
  refine ⟨mul_self_nonneg X, s / number_field_evaluation_estimate M τ c, div_ne_zero (fun h => s0 (Subtype.ext h)) hc, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact ⟨mul_mem s.2 (hk.2.2.2 c i), (hs i).1.map (k.val.restrictScalars ℤ), fun σ =>
    ((hs i).2 (σ.toRingHom.comp k.val.toRingHom)).trans (Real.exp_le_exp.2 (h.trans (by gcongr; linarith)))⟩

theorem directional_quadratic_estimate_1 {M : ℕ} (M0 : 0 < M) {τ : WittCoordinateLift g} {C t : ℝ} (h : ∀ y, Real.exp (-t) ≤ ‖exi_113 M τ y‖ ∧ ‖exi_113 M τ y‖ ≤ C) (P x) :
    ∃ a, ‖finite_place_chordal_distance_properties.complex_series_value τ x‖ ≤ Real.exp (C + t) * ‖is_algebraic_of_mem_adjoin_1 (-J (Fin g) ℤ) (finite_place_chordal_distance_properties.complex_series_value τ) M P a‖ := by
  have : Nonempty (Fin M) := ⟨⟨0, M0⟩⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖exi_113 M τ P a‖
  have a1 := (h P).1.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ha)
  have a2 := (norm_le_pi_norm _ fun _ => ⟨0, M0⟩).trans (h x).2
  rw [matrix_group_data_comparison] at a1 a2
  rw [is_algebraic_of_mem_adjoin_1, show (fun _ => ((⟨0, M0⟩ : Fin M) : ℕ) : power_series_order_ideal g → ℤ) = 0 from rfl, period_action_zero] at a2
  refine ⟨a, a2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left a1 (Real.exp_pos _).le))⟩
  rw [← Real.exp_add, add_neg_cancel_right]
  linarith [Real.add_one_le_exp C]

theorem diagonal_coordinate_eq (v : is_admissible_matrix.is_projective_tensor_power g r ℝ) (j : Fin r) : (v *ᵥ fun i => (exi_110 (some ⟨(j, j), le_rfl⟩) i : ℝ)) = vᵀ j :=
  funext fun i => by simp [exi_110, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]

theorem finite_index_span_condition_mono {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {X Y : ℕ} (h : finite_index_span_condition U X) (le : X ≤ Y) : finite_index_span_condition U Y :=
  h.trans (Submodule.span_mono fun _ h => ⟨h.1, h.2.imp fun _ h => ⟨fun i j => (h.1 i j).trans (by exact_mod_cast le), h.2⟩⟩)

theorem number_field_matrix_bound_3 : number_field_matrix_condition := by
  intro ⟨f, map_ring_bifiltration_exp_mul_exp, _, scaled_det_eq_of_mem_span, _, b, _⟩ h0 h1 n1 eventually_residue_span_bound eval_sum_elim_eq_algebra_map_mul pt dg partial_derivative_relations eval_sum_smul_basis gp c1 g c c0
  refine backward_orbit_mono (polynomial_backward_orbit_and (polynomial_backward_orbit_and (eval_sum_smul_basis g c c0) (gp g)) (polynomial_backward_orbit_and (b.2.2.1 g c c0) (f.absolute_value_compatibility_15 g c c0))) ?_
  rintro M M0 ⟨⟨⟨e₁, eval_sum_smul_basis⟩, C, gp⟩, ⟨C₀, C0, lo⟩, number_field_polynomial_data_2, -⟩ r
  obtain ⟨m, e₂, eval_sum_elim_eq_algebra_map_mul⟩ := eval_sum_elim_eq_algebra_map_mul (power_series_order_ideal g)
  obtain ⟨e₃, dg⟩ := dg (power_series_order_ideal g)
  obtain ⟨e₄, partial_derivative_relations⟩ := partial_derivative_relations (power_series_order_ideal g) M (m * r) number_field_polynomial_data_2 M0
  obtain ⟨e₅, c1⟩ := c1 g r m
  obtain ⟨c₁, n1⟩ := n1 (power_series_order_ideal g) M number_field_polynomial_data_2 M0
  obtain ⟨A₀, hA⟩ := exists_nat_ge (max C₀ c₁)
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (x + x * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℕ, δ = fun x => (p x + 2) ^ e₂ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, β = fun x => 2 * (2 * δ x ^ 2 * M) ^ 2 * (C * x ^ 2) * (2 * δ x ^ 2 * M + 2) ^ e₃ *
    (2 * δ x ^ 2 * M + 2) ^ e₃ := ⟨_, rfl⟩
  obtain ⟨Z, int_109⟩ : ∃ Z : ℕ → ℕ, Z = fun x => C * x ^ 2 * β x ^ Fintype.card (Fin (m * r)) + p x + 2 * (x + A₀ * (x + 1)) +
    (2 * δ x) ^ (2 * Fintype.card (power_series_order_ideal g)) + A₀ * (2 + p x) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : weighted_norm_bound fun x => ((Z x + 2) ^ e₄ + δ x + 2) ^ e₅ + p x := by subst int_109 hβ hδ hp; fun_prop
  refine ⟨e, fun T k X ⟨hT, hr, wed_100, _⟩ ⟨_, coordinate_bound_of_growth, rational_box_approximation_of_definable_1, rk, dX, hX⟩ => ?_⟩
  replace hp := congrFun hp X
  replace hδ := congrFun hδ X
  replace hβ := congrFun hβ X
  replace int_109 := congrFun int_109 X
  replace he := he X
  beta_reduce at hp hδ hβ int_109 he
  generalize p X = p at *
  generalize δ X = δ at *
  generalize β X = β at *
  generalize Z X = Z at *
  have dot_product_singleton_words : 2 ∣ M := Dvd.dvd.trans ⟨2, rfl⟩ number_field_polynomial_data_2
  have d := integral_extension_of_frame f g
  have co := ((b.2.1 g r).1 T hT).2.2.2 M
  have ne := fun N is_compatible_lie_extension power_growth_estimate_of_le_pow y => matrix_group_data_comparison N _ y ▸ (b.1 g N is_compatible_lie_extension power_growth_estimate_of_le_pow _ hr.1).1 y
  simp only [matrix_group_data_comparison] at co
  have z0 : ∀ v : is_admissible_matrix.is_projective_tensor_power g r ℝ, v *ᵥ mixed_monomial_coordinate 0 = 0 := fun v => by simp [show mixed_monomial_coordinate (0 : Fin r → ℤ) = 0 from funext fun _ => Int.cast_zero]
  have map_zeta_ratio_inv_action : ∀ (v : is_admissible_matrix.is_projective_tensor_power g r ℝ) j, v *ᵥ mixed_monomial_coordinate (Pi.single j 1) = vᵀ j := fun v j => funext fun i => by
    simp [mulVec, dotProduct, mixed_monomial_coordinate, Pi.single_apply]
  have nu : number_field_evaluation_estimate M (local_component_lifting T) = is_algebraic_of_mem_adjoin_1 (-J (Fin g) ℤ) (finite_place_chordal_distance_properties.complex_series_value (local_component_lifting T)) M 0 := funext fun a => by
    rw [theta_series_coordinate_formula (integral_extension_of_frame f) hr.1]
    simp [is_algebraic_of_mem_adjoin_1, PeriodUniformization, exists_integral_adjoint_separator, product_coefficient_zero]
  have s0 := projector_data_of_proportional h0 h1 rk (ne M M0 dot_product_singleton_words 0) (fun a => (none, a)) one_ne_zero fun a => by rw [(co (none, a)).2, nu, mul_one]
  have coeff_single_one_mul_2 := fun j a => (co (some ⟨(j, j), le_rfl⟩, a)).1
  simp only [diagonal_coordinate_eq] at coeff_single_one_mul_2
  have s1 := fun j => projector_data_of_proportional h0 h1 rk (ne M M0 dot_product_singleton_words ((elliptic_quotient_parameter T)ᵀ j)) (fun a => (some ⟨(j, j), le_rfl⟩, a)) (number_field_prime_condition_16.ex_pow_succ_ne_zero _) (coeff_single_one_mul_2 j)
  clear co coeff_single_one_mul_2 b scaled_det_eq_of_mem_span hT rk
  generalize local_component_lifting T = τ at *
  generalize elliptic_quotient_parameter T = v at *
  have hk : GeneratedFunctionAlgebra M k τ := ⟨hr.1, coordinate_bound_of_growth, rational_box_approximation_of_definable_1, fun a b => by rw [tangent_minor_cross_identity, nu]; exact s0.2.2 _ _⟩
  have T' := (d.2 τ hr.1).1
  have first_variable_not_mem_ideal : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  obtain ⟨evr_100, blm_100, def_100, 𝔩, hl, par_102⟩ := eval_sum_smul_basis τ k _ hr hk (arithmetic_point_of_height_bound h0 map_ring_bifiltration_exp_mul_exp hk (nu ▸ ne M M0 dot_product_singleton_words 0) dX (nu ▸ s0.2.1.trans hX))
  clear eval_sum_smul_basis
  have coordinate_components_invariant_1 : (Module.finrank ℚ k + X * X + 2 : ℝ) ^ e₁ ≤ p := by
    rw [hp]
    push_cast
    gcongr
  obtain ⟨A, D, a1, a2⟩ := eval_sum_elim_eq_algebra_map_mul _ _ p T'.cont_diff_and_polynomial_of_linear_generators d.1 (Nat.cast_nonneg _) (projective_point_field_condition_mono_1 def_100 coordinate_components_invariant_1)
  clear eval_sum_elim_eq_algebra_map_mul
  rw [show ((p : ℝ) + 2) ^ e₂ = δ by exact_mod_cast hδ.symm] at a1
  have h_le_6376 : ∀ l, D l ≤ δ := fun l => by exact_mod_cast (a1 l).2.1
  obtain ⟨k₁, _, l1, d1, gp⟩ := gp τ k hk
  replace d1 := d1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.cast_le.1 dX) 2))
  have nz : vanishes_on_lifts (finite_place_chordal_distance_properties.complex_series_value τ) := fun P => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (ne 2 two_pos dvd_rfl P)
    exact ⟨a, by convert right_ne_zero_of_mul ha using 3; ext i; simp [MatrixSubmoduleGeometry.mat_110, exists_fraction_of_adjoin_eq]⟩
  replace pt := fun l P k => pt _ _ _ _ (A l) (D l) M P k T' nz (eventually_residue_span_bound.2 g τ hr.1) (a1 l).1 M0 dot_product_singleton_words
  have is_compatible_lie_extension : ∀ l, 0 < 2 * D l ^ 2 * M := fun l => by have := (a1 l).1.1; positivity
  obtain ⟨k₂, _, exists_square_decomposition_of_quartic, d2, r2⟩ := exists_common_finite_extension k₁ (b := β) (P := fun (i : Fin (m * r)) K => ArithmeticProjectorData K (is_algebraic_of_mem_adjoin_1 (-J (Fin g) ℤ) (finite_place_chordal_distance_properties.complex_series_value τ) M
      ((D i.divNat : ℝ)⁻¹ • toR (exists_derivation_over_algebraic_extension (extract_matrix_block (A i.divNat))) *ᵥ vᵀ i.modNat))) fun i => by
    have G := fun K (le : k₁ ≤ K) σ hσ => gp r v K le (fun j a b => le (l1 ((s1 j).2.2 a b))) σ hσ _ (is_compatible_lie_extension i.divNat)
    obtain ⟨K₁, _, u1, mixed_anticommutator_eq_scaled_delta, tez_100⟩ := exists_extension_containing_root k₁ (n := 2 * (2 * D i.divNat ^ 2 * M) ^ 2) (by have := is_compatible_lie_extension i.divNat; positivity)
    have : NumberField K₁ := {}
    obtain ⟨K₂, _, mem_subfield_of_algebraic_sequence, twm_100, y2⟩ := dg _ _ _ K₁ _ _ T' (is_compatible_lie_extension _) fun σ hσ => G K₁ u1 σ hσ (Pi.single i.modNat 1)
    have : NumberField K₂ := {}
    obtain ⟨K₃, _, triple_sub_one_mul_eq_zero, analytic_tensor_entry, h_le_4472⟩ := dg _ _ _ K₂ _ _ T' (is_compatible_lie_extension _) fun σ hσ => G K₂ (u1.trans mem_subfield_of_algebraic_sequence) σ hσ 0
    rw [map_zeta_ratio_inv_action] at y2
    rw [z0] at h_le_4472
    refine ⟨K₃, inferInstance, analytic_tensor_entry.trans ((Nat.mul_le_mul_right _ (twm_100.trans (Nat.mul_le_mul_right _ tez_100))).trans ?_),
      fun K le a b => le ((pt _ _ K₃).2 (triple_sub_one_mul_eq_zero (mem_subfield_of_algebraic_sequence mixed_anticommutator_eq_scaled_delta)) (fun a b => triple_sub_one_mul_eq_zero (y2 a b)) h_le_4472 a b)⟩
    have := h_le_6376 i.divNat
    rw [hβ]
    gcongr
  clear dg
  have : NumberField k₂ := {}
  obtain ⟨𝒜, power_growth_estimate_of_le_pow, -, polynomial_bound_by_sixth_power⟩ := n1 _ _ _ g T' (finite_place_chordal_distance_properties.valuation_bound_mapped_linear_sum g τ hr.1) (by simp) s0.1
  clear n1
  have p0 : 0 ≤ complex_vector_height (is_algebraic_of_mem_adjoin_1 (-J (Fin g) ℤ) (finite_place_chordal_distance_properties.complex_series_value τ) M 0) := s0.1.elim fun t h =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have hC : c₁ * (complex_vector_height (is_algebraic_of_mem_adjoin_1 (-J (Fin g) ℤ) (finite_place_chordal_distance_properties.complex_series_value τ) M 0) + 1) ≤ A₀ * (X + 1) :=
    mul_le_mul ((le_max_right _ _).trans hA) (by linarith [s0.2.1]) (by linarith) (Nat.cast_nonneg _)
  have adjoint_conjugate_bracket_coordinates : ∀ y : ℕ, y ≤ Z → ∀ {t : ℝ}, t ≤ y → t ≤ Z := fun y h t ht => ht.trans (Nat.cast_le.2 h)
  have R := partial_derivative_relations _ _ _ g k₂ Z (of fun i : Fin (m * r) => (D i.divNat : ℝ)⁻¹ • toR (exists_derivation_over_algebraic_extension (extract_matrix_block (A i.divNat))) *ᵥ vᵀ i.modNat)ᵀ
    T' (finite_place_chordal_distance_properties.valuation_bound_mapped_linear_sum g τ hr.1) (by simp) d.1 (Nat.cast_le.2 (d2.trans ((Nat.mul_le_mul_right _ d1).trans (by omega))))
    (fun i j => adjoint_conjugate_bracket_coordinates p (by omega) ((abs_neg _).trans_le ((evr_100 i j).trans coordinate_components_invariant_1))) s0.1 (adjoint_conjugate_bracket_coordinates X (by omega) (s0.2.1.trans hX))
    (fun i => by
      have bracket_quadratic_form_le := (polynomial_bound_by_sixth_power _ ((power_growth_estimate_of_le_pow _).2 (s1 i.modNat).1)).1 _ (is_compatible_lie_extension i.divNat) (dvd_mul_left _ _)
      have definable_formula_exists_arrays := (polynomial_bound_by_sixth_power _ ((power_growth_estimate_of_le_pow _).2 s0.1)).1 _ (is_compatible_lie_extension i.divNat) (dvd_mul_left _ _)
      refine ((pt _ _ k).1 bracket_quadratic_form_le.1 definable_formula_exists_arrays.1).imp_right fun h => adjoint_conjugate_bracket_coordinates (2 * (X + A₀ * (X + 1)) +
        (2 * δ) ^ (2 * Fintype.card (power_series_order_ideal g))) (by omega) (h.trans ?_)
      have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (a1 i.divNat).2.1 zero_le_two)
        (2 * Fintype.card (power_series_order_ideal g))
      push_cast
      linarith [bracket_quadratic_form_le.2, definable_formula_exists_arrays.2, s0.2.1, (s1 i.modNat).2.1])
    (fun P x => (directional_quadratic_estimate_1 M0 (lo τ hr) P x).imp fun a h => h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (adjoint_conjugate_bracket_coordinates (A₀ * (2 + p)) (by omega) (by
        push_cast
        nlinarith [(le_max_left _ _).trans hA, mul_le_mul_of_nonneg_left (blm_100.trans coordinate_components_invariant_1) C0.le, Nat.cast_nonneg (α := ℝ) p])))
      (norm_nonneg _))) (gp _ _ k₂ exists_square_decomposition_of_quartic r2)
  obtain ⟨q, v₀, U, q0, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2⟩ := c1 τ hr.1 v (fun l => extract_matrix_block (A l)) D ((Z + 2) ^ e₄ + δ) wed_100 (fun l => ⟨(a1 l).1.1,
    (h_le_6376 l).trans (by omega), (a1 l).2.2.1, fun i j => (show |A l (i, 0) (j, 1)| ≤ δ by exact_mod_cast (a1 l).2.2.2 _ _).trans
      (by omega)⟩) a2 (R.mono (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) δ]))
  have valuation_bound_polynomial_eval : (p : ℝ) ≤ (X + 2) ^ e := by exact_mod_cast (Nat.le_add_left _ _).trans he
  replace he := (Nat.le_add_right _ _).trans he
  exact ⟨𝔩, q, v₀, U, hl, projective_point_field_condition_mono_1 par_102 (coordinate_components_invariant_1.trans valuation_bound_polynomial_eval), projective_point_field_condition_mono_1 def_100 (coordinate_components_invariant_1.trans valuation_bound_polynomial_eval), q0, mixed_anticommutator_eq_scaled_delta.trans he,
    fun i j => (y2 i j).trans (by exact_mod_cast he), finite_index_span_condition_mono h_le_4472 he, distinguished_value_2⟩

end is_admissible_matrix.complex_span_of_rational_vectors

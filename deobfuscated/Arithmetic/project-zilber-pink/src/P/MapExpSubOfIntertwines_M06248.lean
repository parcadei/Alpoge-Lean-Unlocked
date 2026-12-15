import P.ExistsQuarticDuplicationMatrix_M93528
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.ValuedPolynomialModules
open Matrix finite_scale_index.L binary_lie_comparison_property IsLocalRing
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open RankedValueSpace (IsTerm wit_100 ex RingBifiltration)
variable {n l : ℕ} {H : WeightedLieBasis n l} {Λ : IntegralLieBracketBasis l} {μ : Fin l → ℤ}
section
variable {R R' : Type} [CommRing R] [CommRing R'] {g u : transform_compatible n R} {Z : complex_coordinate_condition n R}
theorem complex_eigenspace_factorization : RingBifiltration H μ g ↔ g ∈ HomogeneousMonomialCircuit H R (PeriodGrowthBounds μ) := forall₂_congr fun i j => imp_congr_left (by
  rw [← sub_neg, ← sub_dotProduct]; exact not_le.symm)
theorem map_exp_sub_of_intertwines (φ : R →+* R') (h : IsUnit (2 : R)) : φ.mapMatrix (ex H Z) = ex H fun i => φ (Z i) := by
  have h' : IsUnit (2 : R') := map_ofNat φ 2 ▸ h.map φ
  rw [ex, ex, map_add, map_add, map_one, binary_lie_comparison_property.map_matrix_ad, ← binary_lie_comparison_property.map_matrix_ad, ← map_pow, ← show φ (Ring.inverse 2) = Ring.inverse 2 from
    h'.mul_left_cancel (by rw [Ring.mul_inverse_cancel _ h', ← map_ofNat φ 2, ← map_mul, Ring.mul_inverse_cancel _ h, map_one])]
  exact congrArg _ (Matrix.ext fun _ _ => map_mul φ _ _)
theorem ad_mem_negative_weight_circuit (h : wit_100 H μ Λ Z) : ad H.L R Z ∈ HomogeneousMonomialCircuit H R {v | v ⬝ᵥ μ = -1} := ad_mem_of_support_subset fun i f => by_contra fun z => f (h i z).1
theorem monomial_product_adds_weights {A B : transform_compatible n R} {a b : ℤ} (h : A ∈ HomogeneousMonomialCircuit H R {v | v ⬝ᵥ μ = a}) (k : B ∈ HomogeneousMonomialCircuit H R {v | v ⬝ᵥ μ = b}) :
    A * B ∈ HomogeneousMonomialCircuit H R {v | v ⬝ᵥ μ = a + b} := mul_mem_homogeneous_circuit h k fun v p w q => (add_dotProduct v w μ).trans (congrArg₂ _ p q)
theorem exists_polynomial_exponential_preimage (γ : PairedRepresentationBounds H R) (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ (-μ)) : ∃ Z, wit_100 H μ Λ Z ∧ u = ex H Z := by
  refine unipotent_induction (P := fun u => ∃ Z, wit_100 H μ Λ Z ∧ u = ex H Z) ⟨0, fun _ z => (z rfl).elim, by simp [ex, ad_zero_2]⟩
    (fun i _ b a _ => ⟨a • Pi.single i 1, fun j z => ?_, by rw [ex, ad_smul_of_comm_ring, smul_pow, smul_smul, x]⟩) ?_ h
  · obtain rfl : j = i := by_contra fun f => z (by simp [f])
    exact ⟨by have := b.2; have := abs_le.1 (c j); rw [dotProduct_neg] at *; omega, b.1⟩
  rintro _ _ ⟨Z, a, rfl⟩ ⟨Z', b, rfl⟩
  refine ⟨Z + Z', fun i z => (em (Z i = 0)).elim (fun f => b i fun f' => z (by simp [f, f'])) (a i), ?_⟩
  have t : ∀ {M : transform_compatible n R}, M ∈ HomogeneousMonomialCircuit H R {v | v ⬝ᵥ μ = -1 + -1 + -1} → M = 0 := fun k => Matrix.ext fun i j => k i j fun f => by
    have := abs_le.1 (c i)
    have := abs_le.1 (c j)
    rw [Set.mem_setOf, sub_dotProduct] at f
    omega
  have t1 := t (monomial_product_adds_weights (monomial_product_adds_weights (ad_mem_negative_weight_circuit a) (ad_mem_negative_weight_circuit b)) (ad_mem_negative_weight_circuit b))
  have t2 := t (monomial_product_adds_weights (monomial_product_adds_weights (ad_mem_negative_weight_circuit a) (ad_mem_negative_weight_circuit a)) (ad_mem_negative_weight_circuit b))
  have cm := ad_mul_vec_eq_commutator (L := H.L) Z Z'
  rw [show ad H.L R Z *ᵥ Z' = 0 from funext fun i => mul_vec_mem_weight_submodule (S' := {v | v ⬝ᵥ μ = -1}) (S'' := {v | v ⬝ᵥ μ = -1 + -1}) (ad_mem_negative_weight_circuit a)
    (fun j f => by_contra fun z => f (b j z).1) (fun v p w q => (add_dotProduct v w μ).trans (congrArg₂ _ p q)) i fun f => by
      have := abs_le.1 (c i)
      rw [Set.mem_setOf] at f
      omega, ad_zero_2, eq_comm, sub_eq_zero] at cm
  have := Ring.mul_inverse_cancel _ γ.two
  simp only [ex, ad_add_3, sq, mul_add, add_mul, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, ← mul_assoc, t1, t2, ← cm,
    zero_mul, smul_zero, smul_add]
  linear_combination (norm := module) (-this) • (ad H.L R Z * ad H.L R Z')
theorem map_mem_twisted_derivation (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : g ∈ iterated_twisted_derivation H Λ ⊤) : g.map φ ∈ iterated_twisted_derivation H Λ ⊤ :=
  let ⟨a, w, b, c⟩ := h; ⟨map_mem_of_maps_to_subring φ h2 (fun _ _ => trivial) a, w, fun i j f => (congrArg φ (b i j f)).trans φ.map_zero, c⟩
end
theorem mem_torus_of_map_mem {K F : Type} [Field K] [Field F] (γ : PolynomialMatrixConditions H K) (ι : K →+* F) {g : transform_compatible n K} (h : g.map ι ∈ T H ⊤) : g ∈ T H ⊤ :=
  mem_torus_of_bounded_product (bounded_product_of_standard (Λ := ⊤) γ.d.exists_uniformization_lattice) (height_bound_of_embedding_conjugacy γ ι (binary_lie_comparison_property.mem_group_of_mem_torus h))
theorem low : RankedValueSpace.polynomial_identity_condition_5 := fun n l H σ => σ.exists_factorial_unit_threshold_of_std.imp fun c h => ⟨h.1, fun Λ μ b F _ O v d ok k shifted_commutator_sandwich_eq_zero mul_106 => by
  have γ : PolynomialMatrixConditions H O.toSubring := ⟨(h.2 c le_rfl _ ok.exists_adjoin_coeffs_of_valuation_cover).1, (h.2 c le_rfl _ ok.exists_adjoin_coeffs_of_valuation_cover).2⟩
  have δ := (γ.map (residue _)).d.toPairedRepresentationBounds
  obtain ⟨M, m, rfl⟩ := binary_lie_comparison_property.exists_subring_matrix_lift γ.d.two shifted_commutator_sandwich_eq_zero
  obtain ⟨M', m', e⟩ := exists_right_inverse_mem γ.d.toPairedRepresentationBounds m
  have s : (residue _).mapMatrix M ∈ HomogeneousMonomialCircuit H _ (PeriodGrowthBounds μ) := complex_eigenspace_factorization.1 fun i j f => (residue_eq_zero_iff _).2 ((submodule_bound_of_compatible_valuations d _).2 (by
    have := mul_106 i j f
    rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val] at this))
  obtain ⟨u, u1, u', mem_subfield_of_algebraic_sequence, y, mixed_anticommutator_eq_scaled_delta, rfl⟩ := γ.x.root_coroot_comap_bound γ.d (ν := μ) m' ((isUnit_map_iff (residue _) _).1 (IsUnit.of_mul_eq_one
    (lead H μ ((residue _).mapMatrix M)) (by
      rw [lead_map, ← leading_coeff_mul (.inr (mem_opposite_coefficient_loci s).2), ← map_mul, mul_eq_one_comm.1 e, map_one, measure_difference_le_transform])))
  have cn : ∀ {y u : transform_compatible n O.toSubring}, y ∈ G H (homogeneous_pullback_vanishing Λ μ) ⊤ → u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ → y ∈ HomogeneousMonomialCircuit H _ (PeriodGrowthBounds μ) ∧ u ∈ HomogeneousMonomialCircuit H _ (PeriodGrowthBounds μ) :=
    fun p q => ⟨directional_difference_le_succ (mem_homogeneous_monomial_circuit_1 p) fun _ f => f.2.ge, γ.d.toPairedRepresentationBounds.mem_homogeneous_monomial_circuit q⟩
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_right_inverse γ.d.toPairedRepresentationBounds u1
  obtain ⟨z', unit_equation_ratio_height_le, four_tuple_coordinates⟩ := exists_right_inverse γ.d.toPairedRepresentationBounds mem_subfield_of_algebraic_sequence
  obtain ⟨y', y2, h_le_4472⟩ := exists_right_inverse_mem γ.d.toPairedRepresentationBounds mixed_anticommutator_eq_scaled_delta
  have f : (residue _).mapMatrix z = 1 := sub_eq_zero.1 (eq_zero_of_disjoint_supports (S := PeriodGrowthBounds μ) (sub_mem (by
      rw [← left_inv_eq_right_inv (show y * u' * M * u = 1 from mul_eq_one_comm.1 (by
        rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e])) determinant_product_equations_of_fintype, map_mul]
      exact mul_mem_homogeneous_circuit (fun i j f => (congrArg (residue _) (mul_mem_homogeneous_circuit (cn mixed_anticommutator_eq_scaled_delta mem_subfield_of_algebraic_sequence).1 (cn mixed_anticommutator_eq_scaled_delta mem_subfield_of_algebraic_sequence).2 (fun _ p _ q => add_mem p q) i j f)).trans
        (map_zero _)) s fun _ p _ q => add_mem p q) (diagonal_mem_of_zero_mem (zero_mem (PeriodGrowthBounds μ)) _))
    ((mem_padic_subfield_top_iff δ).1 (map_mem_unipotent_top _ γ.d.two map_zeta_ratio_inv_action)).2 fun v p q => by
      have : 0 ≤ v ⬝ᵥ μ := p
      have := q.2
      rw [dotProduct_neg] at this
      omega)
  obtain ⟨Z, a, rfl⟩ := exists_polynomial_exponential_preimage γ.d.toPairedRepresentationBounds b u1
  have lo : ∀ {R : Type} [CommRing R] (φ : O.toSubring →+* R), wit_100 H μ Λ fun i => φ (Z i) := fun φ i z =>
    a i fun f => z ((congrArg φ f).trans φ.map_zero)
  refine ⟨_, lo O.toSubring.subtype, fun i => ?_, ?_⟩
  · have := congrArg (residue _).mapMatrix determinant_product_equations_of_fintype
    rw [map_mul, f, mul_one, map_one, map_exp_sub_of_intertwines _ γ.d.two, ex, add_assoc, add_eq_left, sq] at this
    rw [div_eq_inv_mul, ← Units.val_inv_eq_inv_val]
    exact (submodule_bound_of_compatible_valuations d _).1 ((residue_eq_zero_iff _).1 (congrFun (δ.inj (eq_zero_of_disjoint_supports (ad_mem_negative_weight_circuit (lo _)) ((eq_neg_of_add_eq_zero_left this).symm ▸
      neg_mem (Submodule.smul_mem _ _ (monomial_product_adds_weights (ad_mem_negative_weight_circuit (lo _)) (ad_mem_negative_weight_circuit (lo _))))) fun v p q => by
        rw [Set.mem_setOf] at p q
        omega)) i))
  rw [← map_exp_sub_of_intertwines _ γ.d.two, ← map_mul, left_inv_eq_right_inv (show M * ex H Z * (y * u') = 1 by
    rw [mul_assoc, ← mul_assoc _ y, e]) (mul_reverse_mul_eq_one h_le_4472 four_tuple_coordinates)]
  exact fun i j f => congrArg Subtype.val (complex_eigenspace_factorization.2 (mul_mem_homogeneous_circuit (cn y2 unit_equation_ratio_height_le).2 (cn y2 unit_equation_ratio_height_le).1 fun _ p _ q => add_mem p q) i j f)⟩

theorem lie_word_functional_of_index_bounds : RankedValueSpace.intermediate_field_valuation_condition_47 := fun ext _ galois_valuation_estimate lo co s => by
  have σ := s.hH.1
  obtain ⟨ε, c1, ε0, galois_valuation_estimate⟩ := galois_valuation_estimate s
  obtain ⟨c2, -, lo⟩ := lo _ _ _ σ
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, co⟩ := co _ _ _ σ
  obtain ⟨c0, -, h0⟩ := σ.exists_factorial_unit_threshold_of_std
  obtain ⟨d, hd⟩ : ∃ d, d = s.s.N.factorial * ε.factorial := ⟨_, rfl⟩
  have d0 : 0 < d := hd ▸ by positivity
  obtain ⟨c, evr_100, blm_100, def_100⟩ : ∃ c, d ∣ c ∧ 2 * d ≤ c ∧ c0 + c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + 2 * ε < c :=
    ⟨d * (c0 + c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + 2 * ε + 2), dvd_mul_right _ _, by nlinarith, by nlinarith⟩
  refine ⟨c, by omega, fun p e eval_sum_smul_basis hp Λ b ϱ B filtration_height_data tor it norm_sq_mul_pow_le_sum_of_squares => ?_⟩
  obtain ⟨F, E, is_unit_of_invertible_change⟩ := ext p e ε ε0 (by omega)
  obtain ⟨t, t1, h_loc_11591, tendsto_inv_pow_at_top_zero, r, sz, nn⟩ := galois_valuation_estimate p e eval_sum_smul_basis (by omega) F E is_unit_of_invertible_change Λ ϱ B tor norm_sq_mul_pow_le_sum_of_squares
  subst eval_sum_smul_basis
  obtain ⟨wei_121, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩ := is_unit_of_invertible_change.base
  have pr := E.valuation_of_independent_coordinates.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => eventually_distance_bound_of_rationality E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : PolynomialMatrixConditions e.H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have h_loc_13039 := (preserves_sum_symplectic_forms E γ).d.toPairedRepresentationBounds
  have h_loc_14258 := (pol_113 E γ).d.toPairedRepresentationBounds
  have h_loc_18904 := valuation_matrix_structure E γ
  have h_loc_16920 := (pol_113 E γ).map F.subtype
  have φ := valuation_ideal_data_of_condition E.valuation_of_independent_coordinates.2.1
  have m768693 : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
  have cc : ∀ g, e.C g = (g.map E.ι).map F.subtype := fun g => Matrix.ext fun _ _ => (wei_121 _).symm
  obtain ⟨r1, r2, add_le_mul_add_div⟩ := inv_mem_and_mul_eq_one h_loc_14258 tendsto_inv_pow_at_top_zero
  obtain ⟨t', -, t2⟩ := binary_lie_comparison_property.exists_right_inverse_mem_1 t1
  have exi_145 : ∀ j, e.root_datum_compatible ϱ j → (h_loc_11591⁻¹ * j.map E.ι * h_loc_11591).map F.subtype = ϱ⁻¹ * e.C j * ϱ := fun j a => by
    rw [Matrix.map_mul, Matrix.map_mul, left_inv_eq_right_inv (map_mul_eq_one_1 F.subtype add_le_mul_add_div) (r.symm ▸ mul_reverse_mul_eq_one
      (inv_mem_and_mul_eq_one h_loc_16920.d.toPairedRepresentationBounds tor.1).2.1 t2), r, ← cc, ← mul_assoc, mul_assoc t', mul_assoc t', mul_assoc t', torus_mul_comm a.2 t1,
      analytic_growth_of_local_bounds (mul_eq_one_comm.1 t2)]
  have polynomial_bound_transform : ∀ j, e.root_datum_compatible ϱ j → h_loc_11591⁻¹ * j.map E.ι * h_loc_11591 ∈ T e.H ⊤ := fun j a => mem_torus_of_map_mem (pol_113 E γ) F.subtype ((exi_145 j a).symm ▸ a.2)
  have bounded_relation_complexity_comp : ∀ j, e.root_datum_compatible ϱ j → j ∈ G e.H Λ ⊤ := fun j a => height_bound_of_embedding_conjugacy (preserves_sum_symplectic_forms E γ) E.ι (by
    have := mul_mem (mul_mem tendsto_inv_pow_at_top_zero (binary_lie_comparison_property.mem_group_of_mem_torus (polynomial_bound_transform j a))) r1
    rwa [mul_assoc h_loc_11591⁻¹, analytic_growth_of_local_bounds r2, mul_assoc _ h_loc_11591, r2, mul_one] at this)
  have bs : b.map E.σ = b := analytic_tensor_entry.symm ▸ it.1
  obtain ⟨h, h1, ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, s1, s2, mul_vec_eq_zero_of_det_ne_zero, w, n1, y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := co Λ p ε _ _ E e.μ b h_loc_11591 (by omega) m768693 (by
    have := filtration_height_data.2
    rwa [inv_one, one_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one, ← tez_100, ← twm_100] at this) bs tendsto_inv_pow_at_top_zero (polynomial_bound_transform b it) nn
  obtain ⟨h2, h3, h4⟩ := inv_mem_and_mul_eq_one h_loc_13039 h1
  have pp : ∀ j, e.root_datum_compatible ϱ j → (∀ i, e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1) → RankedValueSpace.scaled_corrections_mem_valuation_subring E.O E.v (h_loc_11591⁻¹ * j.map E.ι * h_loc_11591) := by
    intro j a q i i'
    obtain ⟨δ, f⟩ := exists_diagonal_of_mem (polynomial_bound_transform j a)
    replace q : e.v.ν (δ i - 1 : F) < 1 := by simpa [← exi_145 j a, f] using q i
    rw [f, ← diagonal_one, diagonal_sub, diagonal_apply]
    split_ifs
    · rw [div_eq_inv_mul, ← Units.val_inv_eq_inv_val]
      refine (submodule_bound_of_compatible_valuations E.valuation_of_independent_coordinates.2.1 ⟨_, (invariant_period_coefficient _).2 q.le⟩).1 fun z => z.exists_right_inv.elim fun x z => ?_
      have : e.v.ν ((δ i - 1 : F) * (x.1 : F)) = e.v.ν 1 := congrArg (fun a : E.O => e.v.ν a.1) z
      rw [map_mul, map_one] at this
      exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) q ((invariant_period_coefficient _).1 x.2)).ne this
    · simp
  refine ⟨h, ⟨h1, k, tez_100 ▸ shifted_commutator_sandwich_eq_zero, 1, one_mem _, by rw [mul_one, ← twm_100, ← analytic_tensor_entry, mul_106]⟩, fun i j => ?_, fun j a q =>
    ⟨_, tez_100 ▸ filtration_antitone le_top (s2 j (bounded_relation_complexity_comp j a) (pp j a q)), by rw [mul_assoc, analytic_growth_of_local_bounds h3]⟩, ⟨d * (p ^ d - 1),
      Nat.mul_pos d0 (Nat.sub_pos_of_lt (Nat.one_lt_pow d0.ne' pr.one_lt)), (Nat.mul_le_mul (Nat.lt_pow_self pr.one_lt).le
        (Nat.sub_le _ _)).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right pr.pos (by omega)),
      mul_dvd_mul (evr_100.mul_right _) ((dvd_pow_self _ (by omega)).trans (Finset.dvd_prod_of_mem (fun i => (p ^ i - 1) ^ c)
        (Finset.mem_Icc.2 ⟨d0, by omega⟩))), _, tez_100 ▸ filtration_antitone le_top mul_vec_eq_zero_of_det_ne_zero, by rw [analytic_growth_of_local_bounds h3, analytic_tensor_entry, hd]⟩,
    galois_coboundary_pow_mem_torus h_loc_16920 e.v.σ tor.1 (tor.2.2 _ fun a => (e.v.fr a).1) ((hd ▸ dvd_mul_right _ _ : _ ∣ d).trans evr_100), fun N => ?_⟩
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show c1 * B + 1 ≤ c * (B + 1) by nlinarith)
    have := mem_matrix_set_iff.1 (restriction_smul (pow_mem (natCast_mem E.O.toSubring p) q) (mul_mem (mem_matrix_set_iff (M := (p : F) ^ (c1 * B) • h_loc_11591).2 sz)
      (mem_matrix_set_iff (M := (p : F) • (h_loc_11591⁻¹ * h.map E.ι)).2 s1))) i j
    rw [smul_mul_smul_comm, analytic_growth_of_local_bounds r2, smul_smul, ← pow_succ, ← pow_add, add_comm, ← hq] at this
    rw [← tez_100, ← E.int, map_mul, map_pow, map_natCast]
    exact this
  have scheme_over_field : ∀ a ∈ E.O.toSubring, (E.s : F →+* F) a ∈ E.O.toSubring := fun a => (E.iso a).1.2
  have sum_mul_map_sub_sum : ∀ a : F, E.s (a / E.v) = E.s a / E.v := fun a => by rw [map_div₀, E.exists_independent_descent.2.1]
  obtain ⟨g1, ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, w, n1, y, mixed_anticommutator_eq_scaled_delta, y2, q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ : e.twisted_mul_iterate b N h ∈ G e.H Λ ⊤ ∧ (∃ k ∈ G e.H Λ E.W.toSubring,
      b * (e.twisted_mul_iterate b N h).map E.σ = e.twisted_mul_iterate b N h * (k * e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ E.ϖ)) ∧ ∃ w ∈ iterated_twisted_derivation e.H Λ ⊤, ∃ y ∈ G e.H Λ E.O.toSubring,
      RankedValueSpace.scaled_corrections_mem_valuation_subring E.O E.v y ∧ ∃ q, RingBifiltration e.H e.μ q ∧ (e.twisted_mul_iterate b N h).map E.ι * y = h_loc_11591 * w * q := by
    induction N with
    | zero => exact ⟨h1, ⟨k, shifted_commutator_sandwich_eq_zero, by rw [← mul_106, mul_assoc]; exact (analytic_growth_of_local_bounds h3 _).symm⟩, w, (pol_113 E γ).d.mem_twisted_derivation_of_mem n1, y, mixed_anticommutator_eq_scaled_delta, y2, _, h_le_4472, by
        rw [mul_assoc _⁻¹]; exact (analytic_growth_of_local_bounds (inv_mem_and_mul_eq_one h_loc_14258 (mul_mem tendsto_inv_pow_at_top_zero n1.1)).2.1 _).symm⟩
    | succ N ih =>
      obtain ⟨g1, ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, w, n1, y, mixed_anticommutator_eq_scaled_delta, y2, q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := ih
      rw [RankedValueSpace.Loc.twisted_mul_iterate, ← analytic_tensor_entry]
      refine ⟨mul_mem (bounded_relation_complexity_comp b it) (map_mem_of_maps_to_subring (E.σ : e.K →+* e.K) h_loc_13039.two (fun _ _ => trivial) g1),
        ⟨k.map E.σ, map_mem_of_maps_to_subring (E.σ : e.K →+* e.K) h_loc_13039.two (sigma_mem_subring E) shifted_commutator_sandwich_eq_zero, by
          rw [mul_assoc, ← filtration_map_fixed, ← Matrix.map_mul, ← Matrix.map_mul, ← mul_106]⟩, _, iterated_twisted_derivation.mul (iterated_twisted_derivation.mul (iterated_twisted_derivation.tor (polynomial_bound_transform b it))
          ((pol_113 E γ).d.mem_twisted_derivation_of_mem ⟨g_mono_of_inseparable_residue_comparison le_top (nn _ (.inl rfl)).1, (nn _ (.inl rfl)).2⟩)) (map_mem_twisted_derivation (E.s : F →+* F) h_loc_14258.two n1),
        y.map E.s, map_mem_of_maps_to_subring _ h_loc_14258.two scheme_over_field mixed_anticommutator_eq_scaled_delta, fun i j => ?_, q.map E.s, fun i j f => (congrArg E.s (bracket_quadratic_form_le i j f)).trans (map_zero _), ?_⟩
      · have := (E.iso _).1.2 (y2 i j)
        rwa [sum_mul_map_sub_sum, Matrix.sub_apply, map_sub, show E.s ((1 : transform_compatible _ F) i j) = _ from
          exists_uniform_residue_bound (Matrix.map_one E.s (map_zero _) (map_one _)) i j] at this
      · rw [Matrix.map_mul, BoundedProjectionData, mul_assoc, ← Matrix.map_mul, definable_formula_exists_arrays]
        simp only [Matrix.map_mul, mul_assoc, analytic_growth_of_local_bounds r2, RingHom.coe_coe]
  generalize e.twisted_mul_iterate b N h = g at *
  have power_growth_estimate_of_le_pow := iterated_twisted_derivation.mul (iterated_twisted_derivation.tor t1) (map_mem_twisted_derivation F.subtype h_loc_14258.two n1)
  refine ⟨_, iterated_twisted_derivation.N h_loc_16920.d.toPairedRepresentationBounds power_growth_estimate_of_le_pow, ?_⟩
  rintro _ a ⟨z, map_zeta_ratio_inv_action, rfl⟩ ⟨z', determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩
  rw [← tez_100] at map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  obtain ⟨g2, -, lift_compatibility_of_intertwining⟩ := inv_mem_and_mul_eq_one h_loc_13039 g1
  obtain ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -, scaled_product_le_scaled_sq⟩ := inv_mem_and_mul_eq_one h_loc_13039 shifted_commutator_sandwich_eq_zero
  obtain ⟨distinguished_value_2, h_loc_9460, h_loc_14151⟩ := inv_mem_and_mul_eq_one h_loc_14258 mixed_anticommutator_eq_scaled_delta
  have four_tuple_coordinates := map_mem_valuation_group E γ (γ.d.int (analytic_growth_of_local_bounds lift_compatibility_of_intertwining z ▸ mul_mem g2 a) (binary_lie_comparison_property.matrix_entry_mem_1 γ.d.two map_zeta_ratio_inv_action))
  have h_loc_6351 : e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ E.ϖ * z.map E.σ * e.H.exists_uniform_valuation_bound_of_is_algebraic (-e.μ) E.ϖ = k⁻¹ * z * z' := by
    rw [← mul_one (_ * z'), ← rpow_two_div_eq (H := e.H) e.μ E.ϖ, ← mul_assoc, mul_assoc _ z', twm_100, ← unit_equation_ratio_height_le, ← twm_100, ← analytic_tensor_entry, Matrix.map_mul,
      Matrix.mul_inv_rev, mul_assoc _ b, ← mul_assoc b, mul_106]
    simp only [mul_assoc, analytic_growth_of_local_bounds lift_compatibility_of_intertwining, analytic_growth_of_local_bounds scaled_product_le_scaled_sq, analytic_growth_of_local_bounds (inv_mem_and_mul_eq_one h_loc_13039 map_zeta_ratio_inv_action).2.1]
  obtain ⟨Z, l1, exists_square_decomposition_of_quartic, exi_119⟩ := lo Λ e.μ m768693 F E.O E.v E.valuation_of_independent_coordinates.2.1 ((exists_mul_eq_one_of_is_unit ((u c2 (by omega)).map (valuation_eval_hom_1 E))).imp fun _ f =>
    ⟨f.1, by simpa [mul_comm] using f.2⟩) _ (mul_mem distinguished_value_2 four_tuple_coordinates) fun i j f => by
      have a1 := mem_matrix_set_iff.1 ((correction_integrality_iff_growth.1 y2).exists_alg_equiv_of_fixed_values (mem_matrix_set_of_mem_group h_loc_18904 distinguished_value_2) (mem_matrix_set_of_mem_group h_loc_18904 four_tuple_coordinates)) i j
      have a2 := (E.int _).2 (mul_mem (binary_lie_comparison_property.matrix_entry_mem_1 γ.d.two (h_loc_6351 ▸ mul_mem (mul_mem (filtration_antitone le_top ad_mul_vec_eq_inclusion_mul_ad_mul_projection) map_zeta_ratio_inv_action) determinant_product_equations_of_fintype) i j)
        (((valuation_ideal_data_of_condition E.valuation_of_independent_coordinates.1).pow (-1 - (e.H.wt i ⬝ᵥ e.μ + e.H.wt j ⬝ᵥ -e.μ))).2 (by rw [dotProduct_neg]; omega)))
      rw [diagonal_mul_mul_diagonal_apply, mul_assoc, ← Units.val_mul, ← _root_.zpow_add, add_sub_cancel, map_mul, map_uniformizer_zpow, map_apply, ← E.exists_independent_descent.1] at a2
      replace a2 := mul_mem a2 ((φ.pow (ε - 1)).2 (by omega))
      rw [mul_assoc, ← Units.val_mul, ← _root_.zpow_add, show (ε : ℤ) * -1 + (ε - 1) = -1 by ring, _root_.zpow_neg_one,
        Units.val_inv_eq_inv_val, ← div_eq_mul_inv, ← sum_mul_map_sub_sum] at a2
      convert sub_mem ((E.iso _).1.1 a2) a1 using 1
      rw [h_loc_14151, one_mul, mul_one, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Units.val_inv_eq_inv_val, map_apply]
      ring
  refine ⟨fun i => F.subtype (Z i), fun i f => l1 i fun z => f ((congrArg _ z).trans (map_zero _)), fun i => ?_, ?_⟩
  · have v0 : 0 < e.v.ν (F.subtype E.v.1) := e.v.ν.pos ((map_ne_zero _).2 E.v.ne_zero)
    have : e.v.ν (F.subtype (Z i / E.v)) ≤ 1 := (invariant_period_coefficient _).1 (exists_square_decomposition_of_quartic i)
    rw [map_div₀, map_div₀, div_le_one v0] at this
    refine (pow_le_pow_left₀ (e.v.ν.nonneg _) this c).trans ((pow_le_pow_of_le_one v0.le ((invariant_period_coefficient _).1 φ.mem)
      (show ε ≤ c by omega)).trans_eq ?_)
    rw [← map_pow, ← map_pow, E.valuation_of_independent_coordinates.2.2.2.1, map_natCast, e.v.hp.2]
  rw [← mul_assoc ϱ, ← r, ← Matrix.map_mul, inv_eq_right_inv (map_mul_eq_one_1 F.subtype (inv_mem_and_mul_eq_one h_loc_14258 (mul_mem tendsto_inv_pow_at_top_zero n1.1)).2.1), cc,
    ← map_exp_sub_of_intertwines _ h_loc_14258.two, RingHom.mapMatrix_apply, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_mul (f := E.ι),
    ← analytic_growth_of_local_bounds h_loc_9460 (z.map _), ← mul_assoc (g.map _), definable_formula_exists_arrays, mul_assoc _ q, analytic_growth_of_local_bounds (inv_mem_and_mul_eq_one h_loc_14258 (mul_mem tendsto_inv_pow_at_top_zero n1.1)).2.2, mul_assoc]
  exact fun i j f => (congrArg F.subtype (complex_eigenspace_factorization.2 (mul_mem_homogeneous_circuit (complex_eigenspace_factorization.1 bracket_quadratic_form_le) (complex_eigenspace_factorization.1 exi_119) fun _ p _ q => add_mem p q) i j f)).trans
    (map_zero _)
end finite_scale_index.growth_subalgebra.ValuedPolynomialModules

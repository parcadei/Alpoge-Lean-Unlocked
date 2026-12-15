import P.ExistsBoundedCounterexampleCondition_M38479
import P.BaseChangeCompatibility_M94514
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.ValuedPolynomialModules
open Matrix finite_scale_index.L binary_lie_comparison_property
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {Λ Λ' : IntegralLieBracketBasis l} {ν μ ρ q q' : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' : transform_compatible n R} {ϖ : Rˣ}
variable (H R) in
structure PolynomialMatrixConditions : Prop where
  x : SeparatedWeightHypotheses H R
  d : SeparatedWeightBounds H R
theorem PolynomialMatrixConditions.map (γ : PolynomialMatrixConditions H R) {R' : Type} [CommRing R'] (φ : R →+* R') : PolynomialMatrixConditions H R' := ⟨γ.x.map φ, γ.d.map φ⟩
theorem PolynomialMatrixConditions.top (γ : PolynomialMatrixConditions H R) : PolynomialMatrixConditions H (⊤ : Subring R) := γ.map (Subring.topEquiv (R := R)).symm.toRingHom
theorem mem_top_of_mem (h : g ∈ T H A) : g ∈ T H ⊤ := let ⟨u, _, e⟩ := mem_coordinate_space_iff.1 h; e ▸ unit_parameter_mem_torus u
theorem span_power_zero_eq_one : H.exists_uniform_valuation_bound_of_is_algebraic 0 ϖ = 1 := by simp [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic]
theorem weight_neg_mul_weight (ν) (ϖ : Rˣ) : H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ = 1 := mul_eq_one_comm.1 (rpow_two_div_eq ν ϖ)
theorem diagonal_mul_mul_diagonal_apply (a b : Fin l → ℤ) (g : transform_compatible n R) (i j) :
    (H.exists_uniform_valuation_bound_of_is_algebraic a ϖ * g * H.exists_uniform_valuation_bound_of_is_algebraic b ϖ) i j = g i j * (ϖ ^ (H.wt i ⬝ᵥ a + H.wt j ⬝ᵥ b)).1 := by
  rw [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, mul_diagonal, diagonal_mul, _root_.zpow_add, Units.val_mul]
  ring
theorem conjugate_mem_unipotent {Ψ} (h : g ∈ U H ⊤ Ψ) : H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ * g * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ ∈ U H ⊤ Ψ := by
  obtain ⟨y, a, b⟩ := torus_normalizes_unipotent (unit_parameter_mem_top (-ν) ϖ) h
  rwa [b, mul_assoc, weight_neg_mul_weight, mul_one]
theorem lift_unique_of_jacobian (δ : SeparatedWeightBounds H R) {u s u' a t a' : transform_compatible n R} (h1 : u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ (-ρ)) (hm : SurjectiveParabolicLieEndomorphism H.L s)
    (h0 : s * IsScaledOrthogonalProjection H R 0 = IsScaledOrthogonalProjection H R 0 * s * IsScaledOrthogonalProjection H R 0) (h3 : u' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ) (shifted_commutator_sandwich_eq_zero : a ∈ bounded_lattice_pairs_of_mem H Λ ⊤ (-ρ)) (mul_106 : t ∈ T H ⊤)
    (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : a' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ) (e : u * s * u' = a * t * a') : u = a ∧ s = t ∧ u' = a' := by
  obtain ⟨b, evr_100, blm_100⟩ := exists_right_inverse δ.toPairedRepresentationBounds shifted_commutator_sandwich_eq_zero
  obtain ⟨c, c1, c2⟩ := exists_right_inverse δ.toPairedRepresentationBounds h3
  have f : b * u * s = t * (a' * c) := by
    rw [← mul_one (b * u * s), ← c2, ← mul_assoc, mul_assoc b, mul_assoc b, e, ← mul_assoc, ← mul_assoc,
      mul_eq_one_comm.1 blm_100, one_mul, mul_assoc]
  obtain rfl := δ.sta_101 hm h0 (binary_lie_comparison_property.mem_group_of_mem_torus (Λ := Λ) mul_106) (rational_adjoint_span_of_mem mul_106) (mul_mem evr_100 h1) (mul_mem ad_mul_vec_eq_inclusion_mul_ad_mul_projection c1) f
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := torus_normalizes_unipotent mul_106 (mul_mem ad_mul_vec_eq_inclusion_mul_ad_mul_projection c1)
  have us : IsUnit s := (binary_lie_comparison_property.exists_right_inverse_mem_1 mul_106).elim fun _ h => IsUnit.of_mul_eq_one _ h.2
  obtain rfl : u = a := by
    rw [← one_mul u, ← blm_100, mul_assoc, eq_one_of_opposite_weights δ.toPairedRepresentationBounds (us.mul_right_cancel (f.trans y2) ▸ mixed_anticommutator_eq_scaled_delta) (mul_mem evr_100 h1), mul_one]
  exact ⟨rfl, rfl, ((IsUnit.of_mul_eq_one _ blm_100).mul us).mul_left_cancel e⟩
theorem joint_filtration_of_coordinate_dependence_1 (γ : PairedRepresentationBounds H R) (r : BoundedProductRing H Λ ρ) (h : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν) : ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ (-ρ), ∃ u' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ, g = u * u' := by
  obtain ⟨s, a, -, b⟩ := smooth_exterior_expression (H := H) (arithmetic_function_family_of_intertwining Λ ν 0 ∩ {v | 0 < v ⬝ᵥ -ρ})
  obtain ⟨s', a', -, b'⟩ := smooth_exterior_expression (H := H) (arithmetic_function_family_of_intertwining Λ ν 0 ∩ {v | 0 < v ⬝ᵥ ρ})
  obtain ⟨y, ⟨-, rfl⟩, -⟩ := γ.addition_formula_derivatives (presentation_add_mem Λ) (s := s ++ s') (a.append a' fun i c c' => by
    have c1 : 0 < H.wt i ⬝ᵥ -ρ := ((b i).1 c).2
    have c2 : 0 < H.wt i ⬝ᵥ ρ := ((b' i).1 c').2
    rw [dotProduct_neg] at c1
    omega) (fun i => by
      rw [List.mem_append, b, b']
      refine ⟨fun c => c.elim And.left And.left, fun c => (r i (ne_zero_of_mem_transport c) c.1).lt_or_gt.imp (fun d => ⟨c, ?_⟩) fun d => ⟨c, d⟩⟩
      rwa [Set.mem_setOf, dotProduct_neg, neg_pos]) ((mem_padic_subfield_top_iff γ).1 h)
  exact ⟨F H s y, list_product_mem fun i c => coordinate_mem_padic_subfield ((b i).1 c).1.1 ((b i).1 c).2 trivial, F H s' y,
    list_product_mem fun i c => coordinate_mem_padic_subfield ((b' i).1 c).1.1 ((b' i).1 c).2 trivial, by simp [F]⟩
theorem bounded_product_ring_comparison (γ : PairedRepresentationBounds H R) (σ : Std H) {Z : Set (transform_compatible n R)} (int_109 : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a,
    ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z, x H i a * z = x H j b * z') (r : BoundedProductRing H Λ μ) (h : g ∈ U H ⊤ Λ) (h' : g' ∈ Z) :
    ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ, ∃ z ∈ Z, g * g' = u * z := by
  have := unipotent_induction (P := fun g => ∀ u ∈ bounded_lattice_pairs_of_mem H Λ (⊤ : Subring R) μ, ∀ z ∈ Z, ∃ u' ∈ bounded_lattice_pairs_of_mem H Λ (⊤ : Subring R) μ, ∃ z' ∈ Z,
      g * (u * z) = u' * z')
    (fun u a z b => ⟨u, a, z, b, one_mul _⟩) (fun i a b c _ u d z f => ?_) (fun a b pa pb u d z f => ?_) h 1 (one_mem _) g' h'
  · rwa [one_mul] at this
  · by_cases k : 0 < H.wt i ⬝ᵥ μ
    · exact ⟨_, mul_mem (coordinate_mem_padic_subfield (Λ := Λ) b k trivial) d, z, f, (mul_assoc _ _ _).symm⟩
    obtain ⟨u1, p1, map_zeta_ratio_inv_action, p2, projection_eq_of_bracket_eq_zero⟩ := exists_mul_representative γ σ int_109 r.exi_106 r d f
    rw [projection_eq_of_bracket_eq_zero, ← mul_assoc]
    exact exists_mul_representative γ σ int_109 r r.exi_106 (mul_mem (coordinate_mem_padic_subfield (Λ := Λ) b (by have := r i a b; rw [dotProduct_neg]; omega) trivial) p1) p2
  · obtain ⟨u1, p1, map_zeta_ratio_inv_action, p2, projection_eq_of_bracket_eq_zero⟩ := pb u d z f
    rw [mul_assoc, projection_eq_of_bracket_eq_zero]
    exact pa u1 p1 map_zeta_ratio_inv_action p2
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem map_ad_mul_transform (g : transform_compatible n R) (y) : φ.mapMatrix (ad H.L R (g *ᵥ y) * g) = ad H.L R' (g.map φ *ᵥ fun i => φ (y i)) * g.map φ := by
  rw [map_mul, binary_lie_comparison_property.map_matrix_ad]
  exact congrArg (ad H.L R' · * _) (funext fun i => φ.map_mulVec g y i)
theorem parabolic_lie_automorphism_of_map_injective (i : Function.Injective φ) (h : SurjectiveParabolicLieEndomorphism H.L (g.map φ)) : SurjectiveParabolicLieEndomorphism H.L g := fun y => map_injective i
  (show φ.mapMatrix _ = φ.mapMatrix _ by rw [map_ad_mul_transform, ← h, map_mul, binary_lie_comparison_property.map_matrix_ad]; rfl)
theorem parabolic_lie_automorphism_map (h : SurjectiveParabolicLieEndomorphism H.L g) : SurjectiveParabolicLieEndomorphism H.L (g.map φ) := bounded_ratio_multiplier_of_joint_hypotheses fun i => by
  have := (congrArg φ.mapMatrix (h (Pi.single i 1))).trans (map_ad_mul_transform φ g _)
  rwa [map_mul, binary_lie_comparison_property.map_matrix_ad, show (fun j => φ ((Pi.single i 1 : complex_coordinate_condition n R) j)) = Pi.single i 1 from
    funext fun j => by by_cases e : j = i <;> simp [e]] at this
variable (H Λ A ϖ) in
def PrimeAdicLiftingHypotheses (g : transform_compatible n R) (q : Fin l → ℤ) : Prop := ∃ e ∈ U H ⊤ Λ, ∃ t ∈ T H A, g = e * (t * H.exists_uniform_valuation_bound_of_is_algebraic q ϖ)
theorem PrimeAdicLiftingHypotheses.mul (h : PrimeAdicLiftingHypotheses H Λ A ϖ g q) (h' : PrimeAdicLiftingHypotheses H Λ A ϖ g' q') : PrimeAdicLiftingHypotheses H Λ A ϖ (g * g') (q + q') := by
  obtain ⟨⟨e, a, t, b, rfl⟩, e', a', t', b', rfl⟩ := And.intro h h'
  obtain ⟨y, c, d⟩ := torus_normalizes_unipotent (mul_mem (mem_top_of_mem b) (unit_parameter_mem_top q ϖ)) a'
  refine ⟨_, mul_mem a c, _, mul_mem b b', ?_⟩
  rw [mul_assoc, ← mul_assoc _ e', d, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc _ t',
    torus_mul_comm (unit_parameter_mem_top q ϖ) (mem_top_of_mem b'), mul_assoc, matrix_pow_prod_add_single]
theorem PrimeAdicLiftingHypotheses.exists_uniform_valuation_bound_of_is_algebraic (q) : PrimeAdicLiftingHypotheses H Λ A ϖ (H.exists_uniform_valuation_bound_of_is_algebraic q ϖ) q := ⟨1, one_mem _, 1, one_mem _, by simp⟩
theorem PrimeAdicLiftingHypotheses.U (h : g ∈ U H ⊤ Λ) : PrimeAdicLiftingHypotheses H Λ A ϖ g 0 := ⟨g, h, 1, one_mem _, by simp [span_power_zero_eq_one]⟩
theorem PrimeAdicLiftingHypotheses.bounded_lattice_pairs_of_mem (h : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν) : PrimeAdicLiftingHypotheses H Λ A ϖ g 0 := .U (binary_lie_comparison_property.unipotent_membership_mono h fun _ _ a => a.1)
theorem PrimeAdicLiftingHypotheses.equivariant_parametrization_mul (h : PrimeAdicLiftingHypotheses H Λ A ϖ g 0) (h' : PrimeAdicLiftingHypotheses H Λ A ϖ g' q) : PrimeAdicLiftingHypotheses H Λ A ϖ (g * g') q := zero_add q ▸ h.mul h'
theorem PrimeAdicLiftingHypotheses.adic_lift_combine (h : PrimeAdicLiftingHypotheses H Λ A ϖ g q) (h' : PrimeAdicLiftingHypotheses H Λ A ϖ g' 0) : PrimeAdicLiftingHypotheses H Λ A ϖ (g * g') q := add_zero q ▸ h.mul h'
theorem PrimeAdicLiftingHypotheses.G (h : g ∈ G H Λ A) : PrimeAdicLiftingHypotheses H Λ A ϖ g 0 := binary_lie_comparison_property.group_generator_induction (P := (PrimeAdicLiftingHypotheses H Λ A ϖ · 0))
  (fun u a => ⟨1, one_mem _, _, mem_coordinate_space_iff.2 ⟨u, a, rfl⟩, by simp [span_power_zero_eq_one]⟩) (fun _ a b _ _ => .U (binary_lie_comparison_property.root_element_mem a b trivial))
  (fun _ _ => .equivariant_parametrization_mul) h
theorem PrimeAdicLiftingHypotheses.pow_mul_mem_of_span_mul_le (h : PrimeAdicLiftingHypotheses H Λ A ϖ g q) : g ∈ growth_subalgebra.G H Λ ⊤ :=
  let ⟨_, a, _, b, e⟩ := h; e ▸ mul_mem (period_subspace_le_growth a) (binary_lie_comparison_property.mem_group_of_mem_torus (mul_mem (mem_top_of_mem b) (unit_parameter_mem_top q ϖ)))
theorem PrimeAdicLiftingHypotheses.exi_104 (γ : PairedRepresentationBounds H R) (h : PrimeAdicLiftingHypotheses H Λ A ϖ g q) (e : g * g' = 1) : PrimeAdicLiftingHypotheses H Λ A ϖ g' (-q) := by
  obtain ⟨u, a, t, b, rfl⟩ := h
  obtain ⟨u', a', f⟩ := exists_right_inverse γ a
  obtain ⟨t', b', f'⟩ := binary_lie_comparison_property.exists_right_inverse_mem_1 b
  rw [left_inv_eq_right_inv (mul_eq_one_comm.1 e) (mul_reverse_mul_eq_one f (mul_reverse_mul_eq_one f' (rpow_two_div_eq q ϖ)))]
  exact ((PrimeAdicLiftingHypotheses.exists_uniform_valuation_bound_of_is_algebraic _).adic_lift_combine (.G (binary_lie_comparison_property.mem_group_of_mem_torus b'))).adic_lift_combine (.U a')
theorem PrimeAdicLiftingHypotheses.mono (h : PrimeAdicLiftingHypotheses H Λ A ϖ g q) (k : ∀ i, H.wt i ∈ Λ → H.wt i ∈ Λ') : PrimeAdicLiftingHypotheses H Λ' A ϖ g q :=
  let ⟨u, a, b⟩ := h; ⟨u, binary_lie_comparison_property.unipotent_membership_mono a fun i _ => k i, b⟩
theorem group_mem_of_weights_le (h : g ∈ G H Λ A) (k : ∀ i, H.wt i ∈ Λ → H.wt i ∈ Λ') : g ∈ G H Λ' A :=
  (sup_le_sup_left (growth_subalgebra.unipotent_membership_mono fun i _ => k i) _ : T H A ⊔ U H A Λ ≤ T H A ⊔ U H A Λ') h
theorem map_mem_transform_group {A' : Subring R'} (k : ∀ a ∈ A, φ a ∈ A') (h : g ∈ T H A) : g.map φ ∈ T H A' :=
  cubic_splitting_bound (M := (T H A').comap (φ.mapMatrix : transform_compatible n R →+* transform_compatible n R')) (fun ν u p q => show φ.mapMatrix _ ∈ T H A' from
    map_end_pow_apply φ ν u ▸ unit_image_mem ν (k _ p) (k _ q)) h
theorem PrimeAdicLiftingHypotheses.map (h2 : IsUnit (2 : R)) {A' : Subring R'} (k : ∀ a ∈ A, φ a ∈ A') (h : PrimeAdicLiftingHypotheses H Λ A ϖ g q) :
    PrimeAdicLiftingHypotheses H Λ A' (Units.map φ ϖ) (g.map φ) q := by
  obtain ⟨u, a, t, b, rfl⟩ := h
  exact ⟨_, map_mem_unipotent_top φ h2 a, _, map_mem_transform_group φ k b, by rw [Matrix.map_mul, Matrix.map_mul, ← map_end_pow_apply]; rfl⟩
theorem PrimeAdicLiftingHypotheses.exists_bounded_local_ideal_expansion {h_loc_19683 : Rˣ} (h : PrimeAdicLiftingHypotheses H Λ A ϖ g 0) : PrimeAdicLiftingHypotheses H Λ A h_loc_19683 g 0 := by simpa only [PrimeAdicLiftingHypotheses, span_power_zero_eq_one] using h
end
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {g g' b : transform_compatible n K} (φ : IsUniformizer_1 O ϖ)
include φ
theorem exists_torus_uniformizer_decomposition (h : g ∈ T H ⊤) : ∃ q, ∃ t ∈ T H O.toSubring, g = t * H.exists_uniform_valuation_bound_of_is_algebraic q ϖ := by
  obtain ⟨v, -, rfl⟩ := mem_coordinate_space_iff.1 h
  choose ν ε a b using fun s => φ.fac (v s)
  exact ⟨ν, _, mem_coordinate_space_iff.2 ⟨ε, a, rfl⟩, by rw [cocharacter_eq_diagonal_powers, germ_map_mul_1, mul_comm ε, show v = (fun s => ϖ ^ ν s) * ε from funext b]⟩
theorem PrimeAdicLiftingHypotheses.ex (h : g ∈ growth_subalgebra.G H Λ ⊤) : ∃ q, PrimeAdicLiftingHypotheses H Λ O.toSubring ϖ g q := binary_lie_comparison_property.group_generator_induction (P := fun g => ∃ q, PrimeAdicLiftingHypotheses H Λ O.toSubring ϖ g q)
  (fun u _ => (exists_torus_uniformizer_decomposition φ (unit_parameter_mem_torus u)).imp fun _ ⟨t, a, e⟩ => ⟨1, one_mem _, t, a, by rw [e, one_mul]⟩)
  (fun _ a b _ _ => ⟨0, .U (binary_lie_comparison_property.root_element_mem a b trivial)⟩) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩) h
theorem PrimeAdicLiftingHypotheses.exists_alg_equiv_of_fixed_values (γ : PairedRepresentationBounds H K) (h : g ∈ growth_subalgebra.G H Λ ⊤) (e : g * g' = 1) (k : PrimeAdicLiftingHypotheses H Λ O.toSubring ϖ b q) :
    PrimeAdicLiftingHypotheses H Λ O.toSubring ϖ (g' * b * g) q := by
  obtain ⟨a, f⟩ := PrimeAdicLiftingHypotheses.ex φ h
  simpa using ((f.exi_104 γ e).mul k).mul f
theorem transform_eq_unit_smul_transport (σ : Std H) (h : ∀ i, (ϖ ^ (H.wt i ⬝ᵥ q)).1 ∈ O.toSubring) : q = 0 :=
  let ⟨a, b⟩ := box σ (B := 0) fun i => ((φ.pow _).1 (h i)).trans_eq (zero_add _).symm
  le_antisymm b a
variable (γ' : PolynomialMatrixConditions H O.toSubring)
include γ'
theorem exists_adjoint_factorization (h : g ∈ iterated_twisted_derivation H Λ ⊤) : ∃ q, ∃ s ∈ G H Λ O.toSubring, ∃ w, Mat_100 H w s ∧ g = H.exists_uniform_valuation_bound_of_is_algebraic q ϖ * s := by
  have γ := γ'.map O.toSubring.subtype
  obtain ⟨a, w, b, ω, c, d⟩ := h
  obtain ⟨s, s1, w', s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_group_representative γ'.x c
  obtain rfl : w' = w := AddEquiv.ext fun v => (mul_vec_eq_zero_of_det_ne_zero v).trans (d v).symm
  obtain ⟨t, t1, rfl⟩ := γ.d.exists_factor_cyclic_quotient γ.top.d.two a (g_mono_of_inseparable_residue_comparison le_top s1) b s2
  obtain ⟨q, t, t2, rfl⟩ := exists_torus_uniformizer_decomposition φ t1
  obtain ⟨μ, e⟩ := exists_dual_coordinate_expansion w' q
  have m : Mat_100 H w' (s * t) := s2.mul (rational_adjoint_span_of_mem t2)
  exact ⟨μ, _, mul_mem s1 (binary_lie_comparison_property.mem_group_of_mem_torus t2), w', m, by rw [← mul_assoc, m.exists_uniform_valuation_bound_of_is_algebraic e]⟩
theorem parameter_sub_mem (h : PrimeAdicLiftingHypotheses H Λ O.toSubring ϖ g q) (h' : PrimeAdicLiftingHypotheses H Λ O.toSubring ϖ g q') : q - q' ∈ ValuationPullbackBounds H Λ := by
  have γ := (γ'.d.map O.toSubring.subtype).toPairedRepresentationBounds
  have σ := γ'.d.exists_uniformization_lattice
  have r : BoundedProductRing H Λ 1 := bounded_product_of_standard σ
  obtain ⟨g', -, e⟩ := exists_right_inverse_mem γ h.pow_mul_mem_of_span_mul_le
  obtain ⟨u, a, t, b, f⟩ := h'.mul (h.exi_104 γ e)
  obtain ⟨Z, mZ⟩ : ∃ Z : Set (transform_compatible n K), ∀ z, z ∈ Z ↔ ∃ q ∈ ValuationPullbackBounds H Λ, ∃ k ∈ G H Λ O.toSubring, z = H.exists_uniform_valuation_bound_of_is_algebraic q ϖ * k :=
    ⟨_, fun _ => Iff.rfl⟩
  have int_109 : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a, ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z,
      x H i a * z = x H j b * z' := fun i j hi shifted_commutator_sandwich_eq_zero e a z hz => by
    obtain ⟨q, hq, k, hk, rfl⟩ := (mZ z).1 hz
    rw [← mul_assoc, ← Units.mul_inv_cancel_left (ϖ ^ (H.wt i ⬝ᵥ q)) a, ← torus_root_commutation]
    generalize (ϖ ^ (H.wt i ⬝ᵥ q))⁻¹.1 * a = a
    by_cases ha : a ∈ O
    · exact ⟨0, _, (mZ _).2 ⟨q, hq, _, mul_mem (binary_lie_comparison_property.root_element_mem_1 hi shifted_commutator_sandwich_eq_zero (show a ∈ O.toSubring from ha)) hk, rfl⟩, by
        rw [root_element_zero, one_mul, mul_assoc]⟩
    obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => ha (z ▸ zero_mem O)
    obtain ⟨m, ρ, b, c, k', mul_106, f⟩ := γ'.d.flat_condition_transpose hi shifted_commutator_sandwich_eq_zero e a ha
    obtain ⟨s, ε, p, rfl⟩ := φ.fac a
    refine ⟨(ϖ ^ (H.wt j ⬝ᵥ q)).1 * b, _, (mZ _).2 ⟨_, add_mem hq (zsmul_mem (WeightedAutomorphyFactor.siegel_lattice_integrality ⟨i, j, m, c, shifted_commutator_sandwich_eq_zero⟩) s), _,
      mul_mem (mul_mem (binary_lie_comparison_property.mem_group_of_mem_torus (unit_image_mem ρ p.1 p.2)) mul_106) hk, rfl⟩, ?_⟩
    rw [f, ← matrix_pow_prod_add_single, span_power_bound_scales, ← mul_le_pow_add]
    simp only [← mul_assoc, torus_root_commutation]
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, z, hz, y2⟩ := bounded_product_ring_comparison γ σ int_109 r a ((mZ t).2 ⟨0, zero_mem _, t, binary_lie_comparison_property.mem_group_of_mem_torus b, by rw [span_power_zero_eq_one, one_mul]⟩)
  obtain ⟨s, s1, k, shifted_commutator_sandwich_eq_zero, rfl⟩ := (mZ z).1 hz
  obtain ⟨k', mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := exists_right_inverse_mem γ shifted_commutator_sandwich_eq_zero
  rw [e, ← mul_assoc, y2, ← mul_assoc] at f
  have f2 : H.exists_uniform_valuation_bound_of_is_algebraic (q' + -q) ϖ * y * H.exists_uniform_valuation_bound_of_is_algebraic s ϖ = k' := left_inv_eq_right_inv (by
    rw [mul_assoc (H.exists_uniform_valuation_bound_of_is_algebraic _ ϖ), mul_assoc (H.exists_uniform_valuation_bound_of_is_algebraic _ ϖ)]
    exact mul_eq_one_comm.1 f.symm) ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have := transform_eq_unit_smul_transport φ σ (q := q' + -q + s) fun i => by
    have := binary_lie_comparison_property.matrix_entry_mem_1 γ'.d.two mul_106 i i
    rwa [← f2, diagonal_mul_mul_diagonal_apply, diagonal_entry_eq_one γ mixed_anticommutator_eq_scaled_delta, one_mul, ← dotProduct_add] at this
  rwa [show q - q' = s by rw [eq_neg_of_add_eq_zero_right this]; abel]
omit φ γ'
theorem height_bound_of_embedding_conjugacy (γ : PolynomialMatrixConditions H K) {F : Type} [Field F] (ι : K →+* F) (h : g.map ι ∈ G H Λ ⊤) : g ∈ G H Λ ⊤ := by
  have δ := γ.map ι
  have r : BoundedProductRing H Λ 1 := bounded_product_of_standard γ.d.exists_uniformization_lattice
  obtain ⟨u, a, s, ⟨s1, w, s2, ω, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩, u', c, e⟩ := δ.d.exists_three_factor_decomposition r r h
  obtain ⟨μ, hμ⟩ := exists_dual_coordinate_expansion w.symm 1
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := unipotent_induction (P := fun u => ∃ y ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ, u * s = s * y) ⟨1, one_mem _, by simp⟩ (fun i p q a _ => by
    obtain ⟨i', d, e1, -, e2, spe_100⟩ := s2.pass δ.d.toPairedRepresentationBounds s1 p q.1
    exact ⟨_, coordinate_mem_padic_subfield e2 (by rw [e1, hμ]; exact q.2) trivial, spe_100 a⟩)
    (fun _ _ ⟨y, p, q⟩ ⟨y', p', q'⟩ => ⟨_, mul_mem p p', by rw [mul_assoc, q', ← mul_assoc, q, mul_assoc]⟩) a
  obtain ⟨v, v1, v', v2, rfl⟩ := joint_filtration_of_coordinate_dependence_1 δ.d.toPairedRepresentationBounds r mixed_anticommutator_eq_scaled_delta
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, w', mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := γ.x.exists_adjoint_lift mul_vec_eq_zero_of_det_ne_zero
  obtain rfl : w' = w := AddEquiv.ext fun v => (LinearMap.congr_fun ad_mul_vec_eq_inclusion_mul_ad_mul_projection v).trans (determinant_product_equations_of_pos v).symm
  obtain ⟨t, t1, rfl⟩ := δ.d.exists_factor_cyclic_quotient δ.top.d.two s1 (map_mem_of_maps_to_subring ι γ.d.two (fun _ _ => trivial) shifted_commutator_sandwich_eq_zero) s2
    fun i j f => (congrArg ι (mul_106 i j f)).trans ι.map_zero
  obtain ⟨k', scaled_product_le_scaled_sq, connected_invariant_open_comparison⟩ := exists_right_inverse_mem γ.d.toPairedRepresentationBounds shifted_commutator_sandwich_eq_zero
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := torus_normalizes_unipotent t1 v1
  rw [← one_mul g, ← connected_invariant_open_comparison, mul_assoc]
  refine mul_mem shifted_commutator_sandwich_eq_zero ?_
  have f : (k' * g).map ι = z * t * (v' * u') := by
    rw [Matrix.map_mul, e, y2, ← determinant_product_equations_of_fintype]
    simp only [← mul_assoc, ← Matrix.map_mul, mul_eq_one_comm.1 connected_invariant_open_comparison, Matrix.map_one _ ι.map_zero ι.map_one, one_mul]
  have f1 : (k' * g).map ι ∈ G H Λ ⊤ := f ▸ mul_mem (mul_mem (binary_lie_comparison_property.mem_group_of_mem_valued_subfield map_zeta_ratio_inv_action) (binary_lie_comparison_property.mem_group_of_mem_torus t1)) (binary_lie_comparison_property.mem_group_of_mem_valued_subfield (mul_mem v2 c))
  generalize k' * g = g at f f1
  obtain ⟨g', g1, g2⟩ := exists_right_inverse_mem δ.d.toPairedRepresentationBounds f1
  have u0 : g * g⁻¹ = 1 := mul_nonsing_inv _ (Ne.isUnit fun z => (isUnit_det_of_right_inverse g2).ne_zero
    ((ι.map_det g).symm.trans (by rw [z, map_zero])))
  obtain rfl : g' = g⁻¹.map ι := left_inv_eq_right_inv (mul_eq_one_comm.1 g2) (by
    rw [← Matrix.map_mul, u0, Matrix.map_one _ ι.map_zero ι.map_one])
  obtain ⟨d, rfl⟩ := exists_diagonal_of_mem t1
  obtain ⟨a, a1, a', a2, m, m1, rfl, dot_product_singleton_words⟩ := γ.x.exi_138 (ν := 1) (parabolic_lie_automorphism_of_map_injective ι ι.injective (parabolic_lie_automorphism_of_mem δ.d.toPairedRepresentationBounds f1)) u0
    (fun i j k => (map_eq_zero ι).1 (mem_homogeneous_monomial_circuit_1 f1 i j k)) (fun i j k => (map_eq_zero ι).1 (mem_homogeneous_monomial_circuit_1 g1 i j k)) (Ne.isUnit fun z0 =>
      (δ.d.toPairedRepresentationBounds.is_unit_lead_of_sign_blocks map_zeta_ratio_inv_action (mul_mem v2 c) ((binary_lie_comparison_property.exists_right_inverse_mem_1 t1).elim fun _ h => IsUnit.of_mul_eq_one _ h.2) fun i j k =>
        diagonal_apply_ne _ fun e => k (by rw [e])).ne_zero (by rw [← f]; exact (lead_map ι g).symm.trans (by rw [z0, map_zero])))
  rw [Matrix.map_mul, Matrix.map_mul] at f
  have := (lift_unique_of_jacobian δ.d (map_mem_unipotent_top ι γ.d.two a1) (parabolic_lie_automorphism_map ι m1.2) (Matrix.ext fun i j => by
    rw [IsScaledOrthogonalProjection, mul_diagonal, mul_diagonal, diagonal_mul]
    split_ifs with p q
    · rw [one_mul]
    · rw [map_apply, dot_product_singleton_words i j (by
        rw [p, zero_dotProduct, Int.sign_zero, Ne, Int.sign_eq_zero_iff_zero]
        exact bounded_product_of_standard (Λ := ⊤) γ.d.exists_uniformization_lattice i q trivial), map_zero, mul_zero]
    all_goals rw [mul_zero, mul_zero]) (map_mem_unipotent_top ι γ.d.two a2) map_zeta_ratio_inv_action t1 (mul_mem v2 c) f).2.1
  exact mul_mem (mul_mem (binary_lie_comparison_property.mem_group_of_mem_valued_subfield a1) (binary_lie_comparison_property.mem_group_of_mem_torus (γ.d.tor m1.2 m1.1.exists_right_inv.choose_spec (fun i j k =>
    (map_eq_zero ι).1 ((exists_uniform_residue_bound this i j).trans (diagonal_mem_circuit_of_zero_mem (Set.mem_singleton _) d i j k))) fun _ => trivial))) (binary_lie_comparison_property.mem_group_of_mem_valued_subfield a2)
theorem van_200 : RankedValueSpace.scalar_extension_hypothesis := fun _ _ _ σ => σ.exists_factorial_unit_threshold_of_std.imp fun c h => ⟨h.1, fun _ K _ _ _ ι ok _ =>
  height_bound_of_embedding_conjugacy ⟨(h.2 c le_rfl K ok.unit').1, (h.2 c le_rfl K ok.unit').2⟩ ι⟩
end finite_scale_index.growth_subalgebra.ValuedPolynomialModules

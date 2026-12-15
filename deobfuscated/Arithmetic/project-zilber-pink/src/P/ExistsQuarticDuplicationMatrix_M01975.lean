import P.ZeroFreePolydiscIffRingBifiltration_M29731
import P.FgAdjoinAndIsTranscendenceBasis_M66314

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LocalUnitEstimates
open Matrix finite_scale_index.L finite_scale_index.growth_subalgebra
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
open binary_lie_comparison_property (SeparatedWeightBounds IsUniformizer_1)
open RankedValueSpace (comm_ring_condition Lift bounded_bilinear_relation_complexity)
open period_coordinate_list (differential_lie_comparison_reindex val_166 PeriodPairCorrespondence satisfies_polynomial_system integral_exponent_matrix)
variable {n l p N : ℕ} {H : WeightedLieBasis n l} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {μ : Fin l → ℤ} {σ : W →+* W}
theorem map_matrix_smul_1 (f : O →+* R) (a : O) (M : transform_compatible n O) : f.mapMatrix (a • M) = f a • f.mapMatrix M := by ext; simp
theorem map_bilinear_complexity (f : O →+* R) : f.mapMatrix (bounded_bilinear_relation_complexity p H μ O) = bounded_bilinear_relation_complexity p H μ R := by simp [bounded_bilinear_relation_complexity]
theorem map_integral_exponent_matrix (f : O →+* R) (ν) : f.mapMatrix (integral_exponent_matrix p H μ N ν O) = integral_exponent_matrix p H μ N ν R := by simp [integral_exponent_matrix]
theorem aeval_eq_zero_iff_linear_tests {k : ℕ} {a b : transform_compatible n R} : val_166 p k a b ↔ ∃ E, a = b + (p : R) ^ k • E :=
  ⟨fun h => by
    choose E hE using fun i j => Ideal.mem_span_singleton.1 (h i j)
    exact ⟨of E, eq_add_of_sub_eq' (Matrix.ext hE)⟩,
  by rintro ⟨E, rfl⟩ i j; rw [add_sub_cancel_left]; exact Ideal.mem_span_singleton.2 ⟨_, rfl⟩⟩
theorem shifted_weight_bounds {ν} (hμ : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) (i) :
    0 ≤ 2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ∧ 2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ≤ 4 * N := by
  have := abs_le.1 (hμ i); have := abs_le.1 (hν i)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  constructor <;> nlinarith [Int.natCast_nonneg N]
variable (p H μ σ) in
def Core : Prop := ∀ (O : Type) [CommRing O] (j : W →+* O) (φ : O →+* O) N (Γ w : transform_compatible n O), comm_ring_condition p O → (differential_lie_comparison_reindex p O).IsMaximal → Lift p φ →
  RankedValueSpace.bounded_lattice_pairs_of_mem p H (homogeneous_pullback_vanishing ⊤ μ) N Γ → val_166 p (2 * N) (Γ.map φ) (w * Γ) → ∃ x ∈ PeriodPairCorrespondence p H μ σ N, ∃ g, ProductFieldAutomorphism H.L g ∧ Γ * bounded_bilinear_relation_complexity p H μ O ^ N = g * x.map j
variable (H) in
def InvariantTensorStabilizer (c : ℕ) : Prop := ∃ 𝒟 : Finset (transform_compatible n ℤ), ∀ (R : Type) [CommRing R] [IsLocalRing R], AffineRelationSystem c (⊤ : Subring R) → ∀ g : transform_compatible _ R,
  ProductFieldAutomorphism H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k

theorem exists_quartic_duplication_matrix {V₀ : ValuationSubring ℚ} {ϖ : ℚˣ} (hϖ : ϖ.1 = p) (U : IsUniformizer_1 V₀ ϖ) (ι : V₀.toSubring →+* W) (hι : ∀ a, σ (ι a) = ι a)
    (γ : SeparatedWeightBounds H V₀.toSubring) {c₀ : ℕ} (hc : IsUnit (c₀.factorial : V₀.toSubring)) (weighted_projectors_mul_inverse : InvariantTensorStabilizer H c₀) (hμ : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1)
    (hp : p.Prime) : Core p H μ σ := by
  rintro O _ j φ N Γ w P M L ⟨h1, ⟨Γ', h2⟩, h3⟩ e
  obtain ⟨F, _, _, f, ψ, V, h_loc_19683, group_action_of_lie_data, hψ, hV, h_irred, trace_mul_nilpotent_eq_zero, as⟩ := exists_valuation_extension_adjoin P M hp L
  let c := Rat.castHom F
  obtain rfl : Units.map c ϖ = h_loc_19683 := Units.ext (by rw [h_irred, ← map_natCast c, ← hϖ]; rfl)
  have h_loc_18904 := γ.map (j.comp ι)
  have δ := (h_loc_18904.map f).toPairedRepresentationBounds
  have γ₀ := (γ.map V₀.toSubring.subtype).toPairedRepresentationBounds
  have p0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have residue_comparison_coordinate_transform := pow_ne_zero N p0
  obtain ⟨g, eg⟩ : ∃ g, f.mapMatrix Γ = (p : F) ^ N • g := ⟨_, (smul_inv_smul₀ residue_comparison_coordinate_transform _).symm⟩
  obtain ⟨g', h_loc_561⟩ : ∃ g, f.mapMatrix Γ' = (p : F) ^ N • g := ⟨_, (smul_inv_smul₀ residue_comparison_coordinate_transform _).symm⟩
  have cn : ∀ {a b : transform_compatible n F}, (p : F) ^ N • a = (p : F) ^ N • b → a = b := fun h => smul_right_injective _ residue_comparison_coordinate_transform h
  have gg : g * g' = 1 := cn (cn (by
    have := congrArg f.mapMatrix h2
    rwa [map_mul, eg, h_loc_561, map_matrix_smul_1, map_one, map_pow, map_natCast, smul_mul_assoc, mul_smul_comm, two_mul, pow_add, mul_smul] at this))
  have hg : ProductFieldAutomorphism H.L g := ⟨.of_mul_eq_one g' gg, bounded_ratio_multiplier_of_joint_hypotheses fun i => cn (cn (by
    have := congrArg f.mapMatrix (h1 (Pi.single i 1))
    rwa [map_matrix_smul_1, map_mul, map_mul, map_ad_integral_lie_bracket, map_ad_integral_lie_bracket, show f ∘ (Γ *ᵥ Pi.single i 1) = f.mapMatrix Γ *ᵥ Pi.single i 1 by ext; simp,
      show f ∘ Pi.single i 1 = Pi.single i 1 by ext; simp [Pi.single_apply], eg, map_pow, map_natCast, smul_mul_assoc, smul_mulVec,
      ad_smul_of_comm_ring, smul_mul_assoc, mul_smul_comm] at this))⟩
  have hs : g ∈ HomogeneousMonomialCircuit H F (homogeneous_pullback_vanishing ⊤ μ) := by
    rw [← inv_smul_smul₀ residue_comparison_coordinate_transform g, ← eg]
    exact Submodule.smul_mem _ _ (map_matrix_mem_circuit f fun a b h => not_not.1 (mt (h3 a b) h))
  obtain ⟨E, hE⟩ := aeval_eq_zero_iff_linear_tests.1 e
  have weighted_idempotent_presentation : ψ.mapMatrix g = f.mapMatrix (w + E * Γ') * g := cn (by
    have := congrArg f.mapMatrix hE
    rw [show f.mapMatrix (Γ.map φ) = ψ.mapMatrix (f.mapMatrix Γ) from Matrix.ext fun _ _ => (hψ _).symm, map_add, map_mul, eg, map_matrix_smul_1,
      map_matrix_smul_1, map_pow, map_pow, map_natCast, map_natCast] at this
    rw [this, map_add, map_mul, h_loc_561, add_mul, mul_assoc, smul_mul_assoc, mul_eq_one_comm.1 gg, smul_add, mul_smul_comm, mul_smul_comm,
      mul_one, two_mul, pow_add, mul_smul])
  have hw : f.mapMatrix (w + E * Γ') ∈ valuation_submonoid H f := mem_valuation_submonoid_of_range h_loc_18904.toPairedRepresentationBounds group_action_of_lie_data (by
    rw [← mul_one (f.mapMatrix _), ← gg, ← mul_assoc, ← weighted_idempotent_presentation]
    exact matrix_condition_mul_1 (product_field_automorphism_map ψ hg) ⟨.of_mul_eq_one g (mul_eq_one_comm.1 gg), SurjectiveParabolicLieEndomorphism.exi_104 hg.2 gg⟩) fun _ _ => ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := (hc.map (j.comp ι)).exists_left_inv
  have hr' := congrArg f hr
  rw [map_natCast, map_mul, map_natCast, map_one] at hr'
  obtain ⟨𝒟, weighted_projectors_mul_inverse⟩ := weighted_projectors_mul_inverse
  obtain ⟨d, -, k, hk, e1⟩ := ((weighted_projectors_mul_inverse F (binary_lie_comparison_property.affine_relations_top_of_factorial_unit (.of_mul_eq_one_right _ hr')) g).1 hg).exists
  obtain ⟨m, hm, ist_101⟩ := bounded_generated_family_transfer (M := scaled_from_cols_weight_le r d) (c := c) hψ h_loc_18904 γ₀ group_action_of_lie_data as hV trace_mul_nilpotent_eq_zero hg (canonical_order_change_frame δ.two ▸ hk) (by
    rw [map_scaled_block, scaled_from_cols_weight_le, smul_mul_assoc, ← e1, smul_smul, hr', one_smul]) hs hw weighted_idempotent_presentation
  obtain ⟨ν, -, k₁, hk₁, k₂, hk₂, e2⟩ := γ.exists_admissible_translate U hm
  obtain ⟨K, hK, rfl⟩ := binary_lie_comparison_property.exists_subring_matrix_lift γ.two hk₁
  obtain ⟨K', hK', rfl⟩ := binary_lie_comparison_property.exists_subring_matrix_lift γ.two hk₂
  have tr : ∀ K : transform_compatible n V₀.toSubring, c.mapMatrix (V₀.toSubring.subtype.mapMatrix K) = f.mapMatrix ((j.comp ι).mapMatrix K) :=
    fun K => Matrix.ext fun _ _ => (rat_subring_hom_eq_cast _ (f.comp (j.comp ι)) _).symm
  have ia : ∀ K ∈ G H (homogeneous_pullback_vanishing ⊤ μ) ⊤, f.mapMatrix ((j.comp ι).mapMatrix K) ∈ valuation_submonoid H f := fun K a => ⟨_, product_field_automorphism_map _ (γ.toPairedRepresentationBounds.product_automorphism_of_fixed_vectors a), rfl⟩
  obtain ⟨A, hA, eA⟩ := mul_mem ist_101 (ia _ hK')
  have spe_100 := binary_lie_comparison_property.rpow_two_div_eq (H := H) (R := F) ν (Units.map (c : ℚ →* F) ϖ)
  nth_rw 1 [← map_end_pow_apply] at spe_100
  rw [e2, map_mul, map_mul, tr, tr, mul_assoc, mul_assoc, mul_eq_one_comm] at spe_100
  have finite_prime_condition_of_max_valuation_diff : g = f.mapMatrix A * (H.exists_uniform_valuation_bound_of_is_algebraic (-ν) (Units.map c ϖ) * f.mapMatrix ((j.comp ι).mapMatrix K)) := by
    rw [eA]; simp only [mul_assoc] at spe_100 ⊢; rw [spe_100, mul_one]
  have evr_100 : ∀ i, H.wt i ⬝ᵥ ν ≤ N := fun i => by
    obtain ⟨_, ⟨A', -, rfl⟩, -, a1⟩ := exists_inverse_in_valuation_submonoid (f := f) ⟨A, hA, rfl⟩
    obtain ⟨_, ⟨B, -, rfl⟩, a2, -⟩ := exists_inverse_in_valuation_submonoid (ia _ hK)
    have : f.mapMatrix (A' * Γ * B) = (p : F) ^ N • H.exists_uniform_valuation_bound_of_is_algebraic (-ν) (Units.map c ϖ) := by
      rw [map_mul, map_mul, eg, finite_prime_condition_of_max_valuation_diff, mul_smul_comm, ← mul_assoc, a1, one_mul, smul_mul_assoc, mul_assoc, a2, mul_one]
    have := (binary_lie_comparison_property.uniformizer_zpow_mem_iff (A := V.toSubring) (ϖ := Units.map c ϖ) (r := N + H.wt i ⬝ᵥ -ν) (h_irred ▸ natCast_mem _ p) fun h => by
      obtain ⟨b, hb⟩ := (hV _).1 h
      exact exists_fixed_tripotent_of_idempotent M (.of_mul_eq_one b (group_action_of_lie_data (by rw [map_mul, hb, map_natCast, ← h_irred, map_one, Units.mul_inv])))).1
        ((hV _).2 ⟨_, (congrFun (congrFun this i) i).trans (by
          rw [Matrix.smul_apply, WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, diagonal_apply_eq, _root_.zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, h_irred,
            smul_eq_mul])⟩)
    rw [dotProduct_neg] at this; omega
  have blm_100 : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N := fun i => abs_le.2 ⟨by
    obtain ⟨j, hj⟩ := binary_lie_comparison_property.adj_100 γ.exists_uniformization_lattice i
    have := evr_100 j
    rw [binary_lie_comparison_property.weight_dot_eq_neg_of_add_eq_zero hj] at this; omega, evr_100 i⟩
  refine ⟨_, ⟨ν, ι.mapMatrix K, ⟨map_matrix_mem_top ι γ.two hK, Matrix.ext fun _ _ => hι _⟩, blm_100, rfl⟩, A, hA, m768693 group_action_of_lie_data ?_⟩
  have exists_continuous_polynomial_divided_difference : (p : F) ^ N • (H.exists_uniform_valuation_bound_of_is_algebraic (-ν) (Units.map c ϖ) * diagonal fun i => ((p : F) ^ (1 - H.wt i ⬝ᵥ μ).toNat) ^ N) = integral_exponent_matrix p H μ N ν F := by
    rw [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, diagonal_mul_diagonal, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (hμ i)
    rw [Pi.smul_apply, smul_eq_mul, Units.val_zpow_eq_zpow_val, h_irred, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ p0, ← zpow_add₀ p0, Nat.cast_mul, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (shifted_weight_bounds hμ blm_100 i).1,
      dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul]
    congr 1; ring
  rw [← RingHom.mapMatrix_apply, map_mul, map_mul, map_mul, map_mul, map_integral_exponent_matrix, map_integral_exponent_matrix, map_pow, map_bilinear_complexity, ← exists_continuous_polynomial_divided_difference, eg, finite_prime_condition_of_max_valuation_diff, bounded_bilinear_relation_complexity, diagonal_pow,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_assoc, mul_assoc]
  exact congrArg (fun x => _ • (_ * (_ * x))) (commute_weight_diagonal (map_matrix_mem_circuit f (map_matrix_mem_circuit _ (binary_lie_comparison_property.mem_homogeneous_monomial_circuit_1 hK))) fun z => ((p : F) ^ (1 - z).toNat) ^ N)

theorem exists_normal_closure_valuations (exists_bounded_degree_coefficients : RankedValueSpace.automorphic_norm_condition_1) (s : RankedValueSpace.HomogeneousMonomialCircuit) (c₁ : ℕ) : ∃ c, 0 < c ∧ ∀ p (e : RankedValueSpace.Loc p), e.toHomogeneousMonomialCircuit = s → c < p → c₁ < p ∧ p.Prime ∧ comm_ring_condition p e.W ∧
    (differential_lie_comparison_reindex p e.W).IsMaximal ∧ Lift p e.valuation_ring_endomorphism ∧ (∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1) ∧ Core p e.H e.μ e.valuation_ring_endomorphism ∧ ∃ c₀, InvariantTensorStabilizer e.H c₀ ∧
    ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → SeparatedWeightHypotheses e.H R ∧ SeparatedWeightBounds e.H R ∧ IsUnit (c₀.factorial : R) := by
  obtain ⟨a, a0, ha⟩ := s.hH.1.exists_factorial_unit_threshold_of_std
  obtain ⟨b, -, hb⟩ := zilber_pink_height_bound_holds_2 _ _ s.H s.hH.1
  refine ⟨a + b + c₁, by omega, ?_⟩
  rintro p e rfl h
  have hp := e.v.hp.1
  obtain ⟨d, P, -, L, -⟩ := exists_bounded_degree_coefficients.2 p e
  have weighted_projectors_mul_inverse : InvariantTensorStabilizer e.H b := (hb ⊤).imp fun _ x => x.2
  have q : ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → SeparatedWeightHypotheses e.H R ∧ SeparatedWeightBounds e.H R ∧ IsUnit (b.factorial : R) :=
    fun R _ _ u => and_assoc.1 ⟨ha a le_rfl R (is_unit_factorial_of_lt_prime_1 hp u (by omega)), is_unit_factorial_of_lt_prime_1 hp u (by omega)⟩
  have M : (differential_lie_comparison_reindex p e.W).IsMaximal := by
    obtain ⟨-, x, y⟩ := d
    rw [show (⟨e.ϖ.1, x⟩ : e.W) = p from Subtype.ext e.hϖ] at y
    rw [differential_lie_comparison_reindex, ← y]
    exact IsLocalRing.maximalIdeal.isMaximal e.W
  have hμ : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega
  have U := binary_lie_comparison_property.valuation_ideal_data_of_condition d
  let c := Rat.castHom e.K
  let ϖ : ℚˣ := .mk0 p (Nat.cast_ne_zero.2 hp.ne_zero)
  have e1 : Units.map c ϖ = e.ϖ := Units.ext ((map_natCast c p).trans e.hϖ.symm)
  let ι : (e.W.comap c).toSubring →+* e.W := (c.comp (Subring.subtype _)).codRestrict e.W fun a => a.2
  have : IsLocalRing (e.W.comap c).toSubring := inferInstanceAs (IsLocalRing (e.W.comap c))
  have bracket_quadratic_form_le := q (e.W.comap c).toSubring fun u => exists_fixed_tripotent_of_idempotent M (map_natCast ι p ▸ u.map ι)
  refine ⟨by omega, hp, P, M, L, hμ, exists_quartic_duplication_matrix (ϖ := ϖ) rfl ⟨natCast_mem _ p, fun r => ?_, fun x => ?_⟩ ι
    (fun x => Subtype.ext (map_ratCast e.σ x.1)) bracket_quadratic_form_le.2.1 bracket_quadratic_form_le.2.2 weighted_projectors_mul_inverse hμ hp, b, weighted_projectors_mul_inverse, q⟩
  · rw [← U.pow r, ← e1, ← map_zpow]; rfl
  · obtain ⟨r, ε, h1, h2⟩ := U.fac (Units.map c x)
    rw [← e1, ← map_zpow, ← inv_mul_eq_iff_eq_mul, ← map_inv, ← map_mul] at h2
    exact ⟨r, (ϖ ^ r)⁻¹ * x, by subst h2; exact h1, (mul_inv_cancel_left _ _).symm⟩
end finite_scale_index.LocalUnitEstimates

import P.AlgebraicAdjoinOfDimensionGap_M23200

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.coordinate_neighborhood
open Matrix Sym_100.B
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal GermExpressionBound PlaceSpecialization exi_130 complex_of_rooted_direction_system exists_derivation_over_algebraic_extension toR congruent_at_prime coefficientNorm_1 nondegenerate_matrix_conditions exponential_coordinate_list uniformized_torsion_subgroup height_condition polynomial_growth_condition_1)
open SiegelGeometry.scaled_corrections_mem_valuation_subring (pow_100 congruent_iff_eq_add_smul congruent_at_prime_refl congruent_at_prime_symm congruent_at_prime_trans congruent_of_dvd congruent_intertwiner_mul val_mul_inv_val inv_val_mul_val)
variable {g n N : ℕ} {L : IntegralLieBracket n}
def CompatibleLevelOperators {R : Type} [CommRing R] (b : Fin n → upper_half_plane_relation g ℤ) (w : upper_half_plane_relation g R) (u : transform_compatible n R) : Prop :=
  ∀ x, w * commute_or_bounded_common_multiple R b x = commute_or_bounded_common_multiple R b (u *ᵥ x) * w
def projective_line_zero_count (N : ℕ) : transform_compatible n ℤ →+* transform_compatible n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem congruent_iff_reduction_eq {A B : transform_compatible n ℤ} : ConjugatePeriodLattice N A B ↔ projective_line_zero_count N A = projective_line_zero_count N B :=
  (forall₂_congr fun i j => by
    rw [Matrix.sub_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; rfl).trans Matrix.ext_iff
section
variable {b : Fin n → upper_half_plane_relation g ℤ}
section
variable {R : Type} [CommRing R] {w w' : upper_half_plane_relation g R} {u u' : transform_compatible n R}
theorem CompatibleLevelOperators.tendsto_of_flat_valuation_transfer : CompatibleLevelOperators b (1 : upper_half_plane_relation g R) 1 := fun x => by rw [one_mulVec, one_mul, mul_one]
theorem CompatibleLevelOperators.mul (a' : CompatibleLevelOperators b w' u') (a : CompatibleLevelOperators b w u) : CompatibleLevelOperators b (w' * w) (u' * u) := fun x => by
  rw [mul_assoc, a, ← mul_assoc, a', mulVec_mulVec, mul_assoc]
theorem analytic_growth_of_local_bounds (i : w * w' = 1) {A B : upper_half_plane_relation g R} (e : A * w = B * w) : A = B := by
  rw [← mul_one A, ← i, ← mul_assoc, e, mul_assoc, i, mul_one]
theorem CompatibleLevelOperators.lift_unique_of_jacobian (j : Function.Injective (commute_or_bounded_common_multiple R b)) (i : w * w' = 1) (a : CompatibleLevelOperators b w u) (a' : CompatibleLevelOperators b w u') : u = u' :=
  exists_complex_absolute_value fun x => j (analytic_growth_of_local_bounds i ((a x).symm.trans (a' x)))
theorem CompatibleLevelOperators.exists_integral_commutator_expansion (h : IntegralLieBracketBasis L b) (j : Function.Injective (commute_or_bounded_common_multiple R b)) (i : w * w' = 1) (a : CompatibleLevelOperators b w u) (x : complex_coordinate_condition n R) :
    u * ad L R x = ad L R (u *ᵥ x) * u := exists_complex_absolute_value fun z => j (analytic_growth_of_local_bounds i (by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← a, h.exists_integral_commutator_expansion, h.exists_integral_commutator_expansion, mul_sub, sub_mul, mul_assoc, mul_assoc, ← a, ← a, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, ← a, ← a]))
theorem CompatibleLevelOperators.map {S : Type} [CommRing S] (f : R →+* S) (a : CompatibleLevelOperators b w u) : CompatibleLevelOperators b (w.map f) (u.map f) := fun x => by
  refine LinearMap.congr_fun (f := LinearMap.mulLeft S (w.map f) ∘ₗ commute_or_bounded_common_multiple S b)
    (g := LinearMap.mulRight S (w.map f) ∘ₗ commute_or_bounded_common_multiple S b ∘ₗ (u.map f).mulVecLin) ((Pi.basisFun S _).ext fun i => ?_) x
  have := congrArg (·.map f) (a (Pi.single i 1))
  have e : f ∘ Pi.single i 1 = Pi.basisFun S _ i := funext fun j => by by_cases q : j = i <;> simp [q]
  simp only [Matrix.map_mul, map_common_multiple] at this
  rw [show f ∘ (u *ᵥ Pi.single i 1) = _ from funext (f.map_mulVec u _), e] at this
  exact this
end
theorem CompatibleLevelOperators.dist_le_of_rare_residue_error {w : upper_half_plane_relation g ℤ} {u : transform_compatible n ℤ} (a : CompatibleLevelOperators b w u) (N : ℕ) : CompatibleLevelOperators b (pow_100 N w) (projective_line_zero_count N u) := a.map (Int.castRingHom (ZMod N))
theorem symplectic_translation_identity {w : upper_half_plane_relation g ℤ} {u : transform_compatible n ℤ} :
    CompatibleLevelOperators b (pow_100 N w) (projective_line_zero_count N u) ↔ ∀ a, congruent_at_prime N (w * commute_or_bounded_common_multiple ℤ b a) (commute_or_bounded_common_multiple ℤ b (u *ᵥ a) * w) := by
  have e : ∀ a, pow_100 N (commute_or_bounded_common_multiple ℤ b a) = commute_or_bounded_common_multiple (ZMod N) b (Int.castRingHom _ ∘ a) := map_common_multiple _
  have e' : ∀ a, Int.castRingHom (ZMod N) ∘ (u *ᵥ a) = projective_line_zero_count N u *ᵥ (Int.castRingHom _ ∘ a) := fun a =>
    funext ((Int.castRingHom _).map_mulVec u a)
  simp only [congruent_iff_eq_add_smul, map_mul, e, e']
  refine ⟨fun h a => h _, fun h x => ?_⟩
  choose a ha using fun i => ZMod.intCast_surjective (x i)
  exact (show Int.castRingHom _ ∘ a = x from funext ha) ▸ h a
theorem congruent_of_residue_action {w : upper_half_plane_relation g ℤ} {u : transform_compatible n ℤ} : CompatibleLevelOperators b (pow_100 N w) (projective_line_zero_count N u) ↔
    ∀ a A B, exists_derivation_over_algebraic_extension A = commute_or_bounded_common_multiple ℚ b (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) → exists_derivation_over_algebraic_extension B = commute_or_bounded_common_multiple ℚ b (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (u *ᵥ a)) → congruent_at_prime N (w * A) (B * w) :=
  symplectic_translation_identity.trans ⟨fun h a A B p q => by rw [integral_matrix_transform_injective (p.trans (rational_coordinate_cast a).symm), integral_matrix_transform_injective (q.trans (rational_coordinate_cast _).symm)]; exact h a,
    fun h a => h a _ _ (rational_coordinate_cast a) (rational_coordinate_cast _)⟩
theorem IntegralLieBracketBasis.symplectic_matrix_identity (h : IntegralLieBracketBasis L b) (w : upper_half_plane_relation g ℤ) (k : ℤ) :
    ∃ u : transform_compatible n ℤ, ∀ a, commute_or_bounded_common_multiple ℤ b (u *ᵥ a) * w = w * commute_or_bounded_common_multiple ℤ b a * (k • -(J (Fin g) ℤ * (wᵀ * J (Fin g) ℤ * w))) := by
  have s : ∀ A, PlaceSpecialization A → PlaceSpecialization (w * A * -(J (Fin g) ℤ * wᵀ * J (Fin g) ℤ)) := fun A a => by
    have j := J_squared (Fin g) ℤ
    unfold PlaceSpecialization at *
    simp only [transpose_mul, transpose_neg, transpose_transpose, J_transpose]
    generalize J (Fin g) ℤ = Q at *
    linear_combination (norm := noncomm_ring) Q * w * Q * a * Q * wᵀ * Q - Q * w * Q * Aᵀ * j * wᵀ * Q - Q * w * j * A * Q * wᵀ * Q
  choose c hc using fun j => h.lie_bracket_intertwining _ ((matrix_subspace_2 g ℤ).smul_mem k (s _ (h.sp j)))
  refine ⟨of fun i j => c j i, fun x => ?_⟩
  rw [show (of fun i j => c j i) *ᵥ x = ∑ j, x j • c j from funext fun k => by
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, show commute_or_bounded_common_multiple ℤ b x = ∑ i, x i • b i from rfl, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hc]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul]
  exact smul_comm _ _ _
theorem IntegralLieBracketBasis.finite_condition_of_prime_ideal (h : IntegralLieBracketBasis L b) (β : GermExpressionBound g) : ∃ u, CompatibleLevelOperators b β.1 u := (h.symplectic_matrix_identity β.1 1).imp fun u a x => by
  rw [a, SymplecticGroup.mem_iff'.1 β.2, J_squared, neg_neg, one_smul, mul_one]
end

def AffineLieEmbedding (σ : ℂ ≃+* ℂ) (τ τ' : WittCoordinateLift g) (w : ℕ → upper_half_plane_relation g ℤ) : Prop := ∃ τ₁ v, ∃ β : GermExpressionBound g, SiegelGeometry.GaloisLevelCompatibility σ τ τ₁ v ∧ τ' = SiegelGeometry.arithmeticAction_1 β.1 τ₁ ∧
  ∀ N, 0 < N → pow_100 N (w N) = pow_100 N (β.1 * v N)
section
variable (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (c0 : uniformized_torsion_subgroup) (level_subgroup_of_matrix_and_polynomial : height_condition) (polynomial_bound_of_joint_filtration : polynomial_growth_condition_1) {σ σ' : ℂ ≃+* ℂ} {τ τ' τ'' : WittCoordinateLift g} {w w' : ℕ → upper_half_plane_relation g ℤ}
theorem AffineLieEmbedding.cyclotomic_exponents_compatible (h : AffineLieEmbedding σ τ τ' w) {N' : ℕ} (p : 0 < N') (d : N ∣ N') : pow_100 N (w N) = pow_100 N (w N') := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  rw [e N (Nat.pos_of_dvd_of_pos d p), congruent_iff_eq_add_smul.1 (congruent_of_dvd d (congruent_iff_eq_add_smul.2 (e N' p))), map_mul, map_mul, congruent_iff_eq_add_smul.1 (m.cyclotomic_exponents_compatible N N' p d)]
theorem AffineLieEmbedding.encard_ge_of_short_vector (h : AffineLieEmbedding σ τ τ' w) (p : 0 < N) : ∃ k : ℤ, pow_100 N ((w N)ᵀ * J (Fin g) ℤ * w N) = k • pow_100 N (J (Fin g) ℤ) := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  obtain ⟨k, -, q⟩ := m.mul N p
  have t : pow_100 N (w N)ᵀ = pow_100 N (β.1 * v N)ᵀ := congrArg transpose (e N p)
  refine ⟨k, ?_⟩
  rw [← map_zsmul, ← congruent_iff_eq_add_smul.1 q, map_mul, map_mul, t, e N p, ← map_mul, ← map_mul, transpose_mul]
  congr 1
  linear_combination (norm := noncomm_ring) (v N)ᵀ * SymplecticGroup.mem_iff'.1 β.2 * v N
include polynomial_bound_of_joint_filtration in
theorem AffineLieEmbedding.norm_sum_le_homogeneous_card (h : AffineLieEmbedding σ τ τ' w) (p : 0 < N) {x : WittCoordinateLift g} (t : x ∈ exi_130 g) : ∃ x' v, AffineLieEmbedding σ x x' v ∧ pow_100 N (v N) = pow_100 N (w N) := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  obtain ⟨x', v', m', q⟩ := polynomial_bound_of_joint_filtration g σ _ _ v m N p x t
  exact ⟨_, fun N => β.1 * v' N, ⟨x', v', β, m', rfl, fun _ _ => rfl⟩, by rw [e N p, map_mul, map_mul, congruent_iff_eq_add_smul.1 q]⟩
include exists_square_decomposition_of_quartic
theorem AffineLieEmbedding.pow_mul_mem_of_span_mul_le (h : AffineLieEmbedding σ τ τ' w) : τ ∈ exi_130 g ∧ τ' ∈ exi_130 g :=
  let ⟨_, _, β, m, e, _⟩ := h; ⟨m.src, e ▸ SiegelGeometry.scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le exists_square_decomposition_of_quartic β m.tgt⟩
theorem AffineLieEmbedding.reindex_bounded_family (m : SiegelGeometry.GaloisLevelCompatibility σ τ τ' w) : AffineLieEmbedding σ τ τ' w :=
  ⟨τ', w, 1, m, (SiegelGeometry.scaled_corrections_mem_valuation_subring.one_matrix_action exists_square_decomposition_of_quartic τ').symm, fun _ _ => congrArg _ (one_mul _).symm⟩
include c0
include level_subgroup_of_matrix_and_polynomial in
theorem identity_embedding_iff_eventual_congruence (t : τ ∈ exi_130 g) : AffineLieEmbedding (RingEquiv.refl ℂ) τ τ' w ↔
    ∃ β : GermExpressionBound g, τ' = SiegelGeometry.arithmeticAction_1 β.1 τ ∧ ∀ N, 0 < N → pow_100 N (w N) = pow_100 N β.1 := by
  have m := (level_subgroup_of_matrix_and_polynomial g).2 1 τ t (.inl (congruent_at_prime_refl _ _))
  rw [SiegelGeometry.scaled_corrections_mem_valuation_subring.one_matrix_action exists_square_decomposition_of_quartic] at m
  refine ⟨fun ⟨x, v, β, m', e, q⟩ => ?_, fun ⟨β, e, q⟩ => ⟨τ, _, β, m, e, fun N p => (q N p).trans (congrArg _ (mul_one _).symm)⟩⟩
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m).2 1 x v ((SiegelGeometry.scaled_corrections_mem_valuation_subring.one_matrix_action exists_square_decomposition_of_quartic τ).symm ▸ m')
  refine ⟨β * δ, e.trans (SiegelGeometry.scaled_corrections_mem_valuation_subring.matrix_mul_action_eq_comp_apply exists_square_decomposition_of_quartic _ _ t).symm, fun N p => ?_⟩
  have := congruent_iff_eq_add_smul.1 (r N p)
  rw [OneMemClass.coe_one, mul_one, mul_one] at this
  rw [q N p, map_mul, this, ← map_mul]; rfl
include polynomial_bound_of_joint_filtration
theorem AffineLieEmbedding.exi_104 (h : AffineLieEmbedding σ τ τ' w) : ∃ w', AffineLieEmbedding σ.symm τ' τ w' ∧ ∀ N, 0 < N → pow_100 N (w' N) * pow_100 N (w N) = 1 := by
  obtain ⟨x, v, β, m, rfl, e⟩ := h
  obtain ⟨v', m', q⟩ := (c0 g _ _ _ _ m).1
  obtain ⟨y, v'', m'', -⟩ := polynomial_bound_of_joint_filtration g _ _ _ _ m' 1 one_pos _ (SiegelGeometry.scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le exists_square_decomposition_of_quartic β m.tgt)
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m').2 β y v'' m''
  refine ⟨fun N => δ⁻¹.1 * v'' N, ⟨_, v'', δ⁻¹, m'', (SiegelGeometry.scaled_corrections_mem_valuation_subring.inverse_arithmetic_action_cancel exists_square_decomposition_of_quartic δ m.src).symm, fun _ _ => rfl⟩, fun N p => ?_⟩
  rw [e N p, ← map_mul, mul_assoc, ← mul_assoc (v'' N), map_mul, map_mul, congruent_iff_eq_add_smul.1 (r N p), ← map_mul, ← map_mul, mul_assoc,
    ← mul_assoc, inv_val_mul_val, one_mul, congruent_iff_eq_add_smul.1 (q N p).1, map_one]
theorem AffineLieEmbedding.exists_adjoin_coeffs_of_valuation_cover (h : AffineLieEmbedding σ τ τ' w) (p : 0 < N) : ∃ z, pow_100 N (w N) * z = 1 :=
  let ⟨_, _, q⟩ := h.exi_104 exists_square_decomposition_of_quartic c0 polynomial_bound_of_joint_filtration; ⟨_, mul_eq_one_comm.1 (q N p)⟩
theorem AffineLieEmbedding.symplectic_matrix_identity {b : Fin n → upper_half_plane_relation g ℤ} (l : IntegralLieBracketBasis L b) (h : AffineLieEmbedding σ τ τ' w) :
    ∃ u : ℕ → transform_compatible n ℤ, ∀ N, 0 < N → CompatibleLevelOperators b (pow_100 N (w N)) (projective_line_zero_count N (u N)) := by
  obtain ⟨w', h', q⟩ := h.exi_104 exists_square_decomposition_of_quartic c0 polynomial_bound_of_joint_filtration
  have : ∀ N, 0 < N → ∃ u, CompatibleLevelOperators b (pow_100 N (w N)) (projective_line_zero_count N u) := fun N p => by
    obtain ⟨k, e⟩ := h'.encard_ge_of_short_vector p
    refine (l.symplectic_matrix_identity (w N) k).imp fun u a => symplectic_translation_identity.2 fun x => congruent_iff_eq_add_smul.2 ?_
    have t : pow_100 N (w N)ᵀ * pow_100 N (w' N)ᵀ = 1 := (transpose_mul _ _).symm.trans ((congrArg transpose (q N p)).trans transpose_one)
    rw [a, map_mul _ (_ * _), map_zsmul, map_neg, map_mul _ (J _ _), smul_neg, ← mul_smul_comm, map_mul _ (_ * J _ _),
      map_mul _ _ (J _ _), ← smul_mul_assoc, ← mul_smul_comm, ← e, map_mul _ (_ * J _ _), map_mul _ _ (J _ _), ← mul_assoc (pow_100 N (w N)ᵀ),
      ← mul_assoc (pow_100 N (w N)ᵀ), t, one_mul, mul_assoc _ _ (pow_100 N (w N)), q N p, mul_one, ← map_mul _ (J _ _), J_squared, map_neg,
      neg_neg, map_one, mul_one]
  choose! u hu using this
  exact ⟨u, hu⟩
include level_subgroup_of_matrix_and_polynomial
theorem AffineLieEmbedding.mul (h : AffineLieEmbedding σ τ τ' w) (h' : AffineLieEmbedding σ' τ' τ'' w') : AffineLieEmbedding (σ.trans σ') τ τ'' fun N => w' N * w N := by
  obtain ⟨x, v, β, m, rfl, e⟩ := h
  obtain ⟨y, v', β', m', rfl, e'⟩ := h'
  obtain ⟨z, v₃, m₃, -⟩ := polynomial_bound_of_joint_filtration g _ _ _ _ m' 1 one_pos _ m.tgt
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m₃).2 β y v' m'
  refine ⟨z, _, β' * δ, (level_subgroup_of_matrix_and_polynomial g).1 _ _ _ _ _ _ _ m m₃, (SiegelGeometry.scaled_corrections_mem_valuation_subring.matrix_mul_action_eq_comp_apply exists_square_decomposition_of_quartic _ _ m₃.tgt).symm, fun N p => ?_⟩
  rw [map_mul, e N p, e' N p, ← map_mul, mul_assoc, ← mul_assoc (v' N), map_mul, map_mul, congruent_iff_eq_add_smul.1 (r N p), ← map_mul, ← map_mul,
    mul_assoc, ← mul_assoc]
  rfl
end

section
variable {D : IsHypersurfacePresentation} {b : Fin D.n → upper_half_plane_relation g ℤ} {π : WittCoordinateLift g → complex_coordinate_condition D.n ℝ} (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (h : PadicComplexRealization D b π)
include exists_square_decomposition_of_quartic h
theorem PadicComplexRealization.arithmeticAction_1 {β : GermExpressionBound g} {γ : matrix_transformation_group D.n} (a : CompatibleLevelOperators b β.1 γ.1) {τ : WittCoordinateLift g} (t : τ ∈ exi_130 g) : π (SiegelGeometry.arithmeticAction_1 β.1 τ) = arithmeticAction_1 γ (π τ) := by
  have i : toR (exists_derivation_over_algebraic_extension β.1) * toR (exists_derivation_over_algebraic_extension β⁻¹.1) = 1 := by
    rw [← to_real_mul, ← SiegelGeometry.scaled_corrections_mem_valuation_subring.germ_value_mul, val_mul_inv_val, SiegelGeometry.scaled_corrections_mem_valuation_subring.extension_map_one]; exact map_one (Rat.castHom ℝ).mapMatrix
  have := (((exists_square_decomposition_of_quartic g).2.2.2 _ ((exists_square_decomposition_of_quartic g).2.1 β).1).2 τ t).2.1
  have a' : toR (exists_derivation_over_algebraic_extension β.1) * commute_or_bounded_common_multiple ℝ b (π τ) = commute_or_bounded_common_multiple ℝ b (finite_scale_index.arithmeticAction_1 γ (π τ)) * toR (exists_derivation_over_algebraic_extension β.1) := by
    rw [toR, map_rat_cast_int_matrix]; exact a.map (Int.castRingHom ℝ) _
  rw [← (exists_square_decomposition_of_quartic g).1, h.complex_of_rooted_direction_system _ t, h.complex_of_rooted_direction_system _ (SiegelGeometry.scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le exists_square_decomposition_of_quartic β t), inv_eq_right_inv i, mul_smul_comm, a', smul_mul_assoc, mul_assoc, i,
    mul_one] at this
  exact h.common_multiple_map_injective (smul_right_injective _ two_ne_zero this)
theorem PadicComplexRealization.exists_derivative_preimage_of_closed (β : GermExpressionBound g) : ∃ γ : matrix_transformation_group D.n, real_matrix_condition D.L D.y₀ γ ∧ CompatibleLevelOperators b β.1 γ.1 := by
  obtain ⟨u, a⟩ := h.finite_condition_of_prime_ideal β
  obtain ⟨u', a'⟩ := h.finite_condition_of_prime_ideal β⁻¹
  let γ : matrix_transformation_group D.n := ⟨u, u', CompatibleLevelOperators.lift_unique_of_jacobian h.inj (mul_one 1) (val_mul_inv_val β ▸ a.mul a') .tendsto_of_flat_valuation_transfer,
    CompatibleLevelOperators.lift_unique_of_jacobian h.inj (mul_one 1) (inv_val_mul_val β ▸ a'.mul a) .tendsto_of_flat_valuation_transfer⟩
  refine ⟨γ, ⟨a.exists_integral_commutator_expansion h.toIntegralLieBracketBasis h.inj (val_mul_inv_val β), Set.Subset.antisymm ?_ fun x m => ?_⟩, a⟩
  · rintro _ ⟨x, m, rfl⟩
    obtain ⟨τ, t, rfl⟩ := h.bij.2.2 m
    exact h.arithmeticAction_1 exists_square_decomposition_of_quartic (γ := γ) a t ▸ h.bij.1 (SiegelGeometry.scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le exists_square_decomposition_of_quartic β t)
  · obtain ⟨τ, t, rfl⟩ := h.bij.2.2 m
    have t' := SiegelGeometry.scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le exists_square_decomposition_of_quartic β⁻¹ t
    exact ⟨_, h.bij.1 t', by rw [← h.arithmeticAction_1 exists_square_decomposition_of_quartic (γ := γ) a t', SiegelGeometry.scaled_corrections_mem_valuation_subring.inverse_action_action exists_square_decomposition_of_quartic β t]⟩
theorem PadicComplexRealization.quadratic_form_le_of_weight_bound (l1 : coefficientNorm_1) {γ : matrix_transformation_group D.n} (a : real_matrix_condition D.L D.y₀ γ) : ∃ β : GermExpressionBound g, CompatibleLevelOperators b β.1 γ.1 :=
  (h.algebraic_adjoin_of_dimension_gap l1 exists_square_decomposition_of_quartic a).imp fun β q x => integral_matrix_transform_injective (by
    rw [SiegelGeometry.scaled_corrections_mem_valuation_subring.germ_value_mul, SiegelGeometry.scaled_corrections_mem_valuation_subring.germ_value_mul, rational_coordinate_cast, rational_coordinate_cast, ← q]
    exact congrArg (fun y => commute_or_bounded_common_multiple ℚ b y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec γ.1 x i).symm))
theorem PadicComplexRealization.exists_finite_valuation_cover_2 {a : complex_coordinate_condition D.n ℚ} (z : ∀ x ∈ D.X, ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field a = 0) : a = 0 := by
  have k : ∀ Y, place_specialization_with_period_witness Y → Y * commute_or_bounded_common_multiple ℚ b a = commute_or_bounded_common_multiple ℚ b a * Y := fun Y ⟨_, τ, t, e⟩ => rational_to_real_injective (by
    rw [to_real_mul, to_real_mul, ← e, h.complex_of_rooted_direction_system τ t, rational_common_multiple_cast, smul_mul_assoc, mul_smul_comm, ← sub_eq_zero, ← smul_sub, ← h.exists_integral_commutator_expansion,
      z _ (h.bij.1 t), map_zero, smul_zero])
  refine h.common_multiple_map_injective ((ad_annihilates_of_nilpotent_projection (h.integral_matrix_over_ring a) fun e e0 => ?_).trans (map_zero _).symm)
  have k' := fun t => k _ (matrix_condition_quadratic_update exists_square_decomposition_of_quartic e t)
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at k'
  refine smul_right_injective _ (r := e ⬝ᵥ e) (mt dotProduct_self_eq_zero.1 e0) ?_
  beta_reduce
  linear_combination (norm := module) (4 : ℚ)⁻¹ • ((2 : ℚ) • k' 0 - k' 1 - k' (-1))
end

def WeightedIrreducibilityBounds {D : IsHypersurfacePresentation} (b : Fin D.n → upper_half_plane_relation g ℤ) (π : WittCoordinateLift g → complex_coordinate_condition D.n ℝ) : D.CompatibleLevelCorrespondences := fun σ x x' u => ConjugatePeriodLattice 3 (u 3) 1 ∧
  ∃ τ τ' w, AffineLieEmbedding σ τ τ' w ∧ x = π τ ∧ x' = π τ' ∧ ∀ N, 0 < N → CompatibleLevelOperators b (pow_100 N (w N)) (projective_line_zero_count N (u N))
theorem galois_compatibility_iff_weighted_bounds {D : IsHypersurfacePresentation} {b : Fin D.n → upper_half_plane_relation g ℤ} {π : WittCoordinateLift g → complex_coordinate_condition D.n ℝ} {T : CompatibleLevelSystem D} :
    compatible_level_lift_condition (commute_or_bounded_common_multiple ℚ b) π T ↔ ∀ σ x x' u, T.GaloisLevelCompatibility σ x x' u ↔ WeightedIrreducibilityBounds b π σ x x' u :=
  forall₄_congr fun _ _ _ _ => iff_congr .rfl (and_congr_right fun _ =>
    ⟨fun ⟨τ, τ', v, β, m, p, q, r⟩ => ⟨τ, _, fun N => β.1 * v N, ⟨τ', v, β, m, rfl, fun _ _ => rfl⟩, p, q,
      fun N a => congruent_of_residue_action.2 (r N a)⟩,
    fun ⟨τ, _, _, ⟨τ', v, β, m, e, s⟩, p, q, r⟩ => ⟨τ, τ', v, β, m, p, e ▸ q, fun N a => congruent_of_residue_action.1 (s N a ▸ r N a)⟩⟩)

theorem uniform_points_of_local_bounds_2 (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (c0 : uniformized_torsion_subgroup) (level_subgroup_of_matrix_and_polynomial : height_condition) (polynomial_bound_of_joint_filtration : polynomial_growth_condition_1) (lv : F.CanonicalHeights_1) : valuation_extension_condition_9 := fun g D _ π s => by
  obtain ⟨b, rfl, h⟩ := exists_differential_span_certificate_1 s
  have un : ∀ {σ} {τ τ' : WittCoordinateLift g} {w N u u'}, AffineLieEmbedding σ τ τ' w → 0 < N → CompatibleLevelOperators b (pow_100 N (w N)) u → CompatibleLevelOperators b (pow_100 N (w N)) u' → u = u' :=
    fun e p a a' => let ⟨_, i⟩ := e.exists_adjoin_coeffs_of_valuation_cover exists_square_decomposition_of_quartic c0 polynomial_bound_of_joint_filtration p; a.lift_unique_of_jacobian (h.modular_map_injective_of_pos p) i a'
  have co : ∀ {σ} {τ τ' : WittCoordinateLift g} {w} {u : ℕ → transform_compatible D.n ℤ}, AffineLieEmbedding σ τ τ' w → (∀ N, 0 < N → CompatibleLevelOperators b (pow_100 N (w N)) (projective_line_zero_count N (u N))) →
      ∀ N N', 0 < N' → N ∣ N' → projective_line_zero_count N (u N) = projective_line_zero_count N (u N') := fun e a N N' p d =>
    have q := Nat.pos_of_dvd_of_pos d p
    un e q (a N q) ((e.cyclotomic_exponents_compatible p d).symm ▸ symplectic_translation_identity.2 fun x => congruent_of_dvd d (symplectic_translation_identity.1 (a N' p) x))
  refine ⟨⟨WeightedIrreducibilityBounds b π, ?_, fun y m₀ y' u => ⟨?_, ?_⟩, ?_, ?_, ?_⟩, galois_compatibility_iff_weighted_bounds.2 fun _ _ _ _ => .rfl, fun σ τ τ' v m c => ?_⟩
  · rintro σ _ _ u ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    refine ⟨h.bij.1 (e.pow_mul_mem_of_span_mul_le exists_square_decomposition_of_quartic).1, h.bij.1 (e.pow_mul_mem_of_span_mul_le exists_square_decomposition_of_quartic).2, c, fun N N' p d => congruent_iff_reduction_eq.2 (co e a N N' p d), fun N p x => ⟨?_, fun z i => ?_⟩⟩
    · obtain ⟨_, i⟩ := e.exists_adjoin_coeffs_of_valuation_cover exists_square_decomposition_of_quartic c0 polynomial_bound_of_joint_filtration p
      have z : ∀ x, projective_line_zero_count N (ad D.L ℤ x) = ad D.L (ZMod N) (Int.castRingHom _ ∘ x) := fun x => by
        ext p q; simp [projective_line_zero_count, ad, Matrix.sum_apply, -zsmul_eq_mul]
      rw [congruent_iff_reduction_eq, map_mul, map_mul, z, z, (a N p).exists_integral_commutator_expansion h.toIntegralLieBracketBasis (h.modular_map_injective_of_pos p) i]
      exact congrArg (fun y => ad D.L _ y * _) (funext fun i => ((Int.castRingHom _).map_mulVec (u N) x i).symm)
    · obtain rfl : x = 0 := funext fun i => Int.cast_eq_zero.1 (congrFun (h.exists_finite_valuation_cover_2 exists_square_decomposition_of_quartic z) i)
      simp
  · rintro ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    obtain ⟨β, rfl, q⟩ := (identity_embedding_iff_eventual_congruence exists_square_decomposition_of_quartic c0 level_subgroup_of_matrix_and_polynomial (e.pow_mul_mem_of_span_mul_le exists_square_decomposition_of_quartic).1).1 e
    obtain ⟨γ, p, t⟩ := h.exists_derivative_preimage_of_closed exists_square_decomposition_of_quartic β
    have k : ∀ N, 0 < N → projective_line_zero_count N (u N) = projective_line_zero_count N γ.1 := fun N o => un e o (a N o) ((q N o).symm ▸ t.dist_le_of_rare_residue_error N)
    exact ⟨γ, ((lv D 3).1 γ).2 ⟨p, congruent_iff_reduction_eq.2 ((k 3 three_pos).symm.trans (congruent_iff_reduction_eq.1 c))⟩, h.arithmeticAction_1 exists_square_decomposition_of_quartic t (e.pow_mul_mem_of_span_mul_le exists_square_decomposition_of_quartic).1,
      fun N o => congruent_iff_reduction_eq.2 (k N o)⟩
  · rintro ⟨γ, p, rfl, q⟩
    obtain ⟨p, c⟩ := ((lv D 3).1 γ).1 p
    obtain ⟨β, t⟩ := h.quadratic_form_le_of_weight_bound exists_square_decomposition_of_quartic l1 p
    obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    exact ⟨congruent_iff_reduction_eq.2 ((congruent_iff_reduction_eq.1 (q 3 three_pos)).trans (congruent_iff_reduction_eq.1 c)), τ, _, fun _ => β.1, (identity_embedding_iff_eventual_congruence exists_square_decomposition_of_quartic c0 level_subgroup_of_matrix_and_polynomial m).2 ⟨β, rfl, fun _ _ => rfl⟩,
      rfl, (h.arithmeticAction_1 exists_square_decomposition_of_quartic t m).symm, fun N o => (congruent_iff_reduction_eq.1 (q N o)).symm ▸ t.dist_le_of_rare_residue_error N⟩
  · rintro σ _ _ u ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    obtain ⟨w', e', q⟩ := e.exi_104 exists_square_decomposition_of_quartic c0 polynomial_bound_of_joint_filtration
    obtain ⟨u', a'⟩ := e'.symplectic_matrix_identity exists_square_decomposition_of_quartic c0 polynomial_bound_of_joint_filtration h.toIntegralLieBracketBasis
    have k : ∀ N, 0 < N → projective_line_zero_count N (u' N) * projective_line_zero_count N (u N) = 1 := fun N o =>
      CompatibleLevelOperators.lift_unique_of_jacobian (h.modular_map_injective_of_pos o) (mul_one 1) (q N o ▸ (a' N o).mul (a N o)) .tendsto_of_flat_valuation_transfer
    refine ⟨u', ⟨congruent_iff_reduction_eq.2 ?_, _, _, w', e', rfl, rfl, a'⟩, fun N o => congruent_iff_reduction_eq.2 (by rw [map_mul, k N o, map_one])⟩
    rw [map_one, ← k 3 three_pos, congruent_iff_reduction_eq.1 c, map_one, mul_one]
  · rintro σ σ' _ _ _ u u' ⟨c, τ, τ', w, e, rfl, rfl, a⟩ ⟨c', x, τ'', w', e', q, rfl, a'⟩
    obtain rfl := h.bij.2.1 (e.pow_mul_mem_of_span_mul_le exists_square_decomposition_of_quartic).2 (e'.pow_mul_mem_of_span_mul_le exists_square_decomposition_of_quartic).1 q
    exact ⟨congruent_iff_reduction_eq.2 (by rw [map_mul, congruent_iff_reduction_eq.1 c, congruent_iff_reduction_eq.1 c', map_one, mul_one]), _, _, _, e.mul exists_square_decomposition_of_quartic c0 level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration e', rfl, rfl,
      fun N o => by rw [map_mul, map_mul]; exact (a' N o).mul (a N o)⟩
  · rintro M σ _ _ u o d ⟨c, τ, τ', w, e, rfl, rfl, a⟩ _ m₀
    obtain ⟨x, m, rfl⟩ := h.bij.2.2 m₀
    obtain ⟨x', w', e', q⟩ := e.norm_sum_le_homogeneous_card polynomial_bound_of_joint_filtration o m
    obtain ⟨u', a'⟩ := e'.symplectic_matrix_identity exists_square_decomposition_of_quartic c0 polynomial_bound_of_joint_filtration h.toIntegralLieBracketBasis
    have k := congruent_iff_reduction_eq.2 (un e o (q ▸ a' M o) (a M o))
    refine ⟨_, u', ⟨congruent_iff_reduction_eq.2 ?_, _, _, w', e', rfl, rfl, a'⟩, k⟩
    rw [co e' a' 3 M o d, ← congruent_iff_reduction_eq.1 c, co e a 3 M o d]
    exact congruent_iff_reduction_eq.1 fun i j => (Int.natCast_dvd_natCast.2 d).trans (k i j)
  · have e := AffineLieEmbedding.reindex_bounded_family exists_square_decomposition_of_quartic m
    obtain ⟨u, a⟩ := e.symplectic_matrix_identity exists_square_decomposition_of_quartic c0 polynomial_bound_of_joint_filtration h.toIntegralLieBracketBasis
    exact ⟨u, ⟨congruent_iff_reduction_eq.2 (un e three_pos (a 3 three_pos) (by rw [congruent_iff_eq_add_smul.1 c, map_one, map_one]; exact .tendsto_of_flat_valuation_transfer)), _, _, v, e, rfl, rfl, a⟩,
      fun N o => congruent_of_residue_action.1 (a N o)⟩

end finite_scale_index.fib_100.coordinate_neighborhood

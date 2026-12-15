import P.ExistsBoundedIntegralRealization_M74948
import P.BackwardOrbitLevelCompatibility_M49571

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties
open is_admissible_matrix.galois_equivariant_correspondence_growth (arithmetic_lie_lift OrthogonalMatrixSplitting)
open MatrixSubmoduleGeometry (period_endomorphism_algebra pairing_condition_of_abs_det_le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def frame_kernel_comparison {R : Type} [CommRing R] (c : R) (A : upper_half_plane_relation (g + r) R) : Prop :=
  ∀ j i, A (.inr (Fin.natAdd g j)) i = if .inr (Fin.natAdd g j) = i then c else 0
theorem frame_kernel_comparison.mul {R : Type} [CommRing R] {c d : R} {A B : upper_half_plane_relation (g + r) R} (a : frame_kernel_comparison c A) (b : frame_kernel_comparison d B) : frame_kernel_comparison (c * d) (A * B) :=
  fun j i => by simp only [mul_apply, a j, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, b j, mul_ite,
    mul_zero]
theorem frame_kernel_comparison.map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {c : R} {A : upper_half_plane_relation (g + r) R} (a : frame_kernel_comparison c A) :
    frame_kernel_comparison (f c) (f.mapMatrix A) := fun j i => (congrArg f (a j i)).trans (by rw [apply_ite f, map_zero])
theorem frame_kernel_num {c : ℚ} {A : upper_half_plane_relation (g + r) ℤ} (a : frame_kernel_comparison c (pairing_condition_of_abs_det_le A)) : frame_kernel_comparison c.num A := fun j i =>
  (congrArg Rat.num (a j i)).trans (apply_ite Rat.num _ _ _)
theorem frame_kernel_of_conjugate_lift {σ} {T T' : WittCoordinateLift (g + r)} {u} (mk : ConjugateLiftConditions σ T T' u) (N : ℕ) : frame_kernel_comparison 1 (u N) := fun j i => by
  rw [mk.row, Pi.single_apply]
  exact if_congr eq_comm rfl rfl
def block_matrix_submodule (g r : ℕ) : Submodule ℚ (upper_half_plane_relation (g + r) ℚ) where
  carrier := {A | ∃ c, frame_kernel_comparison c A}
  zero_mem' := ⟨0, fun _ _ => (ite_self _).symm⟩
  add_mem' := fun ⟨c, a⟩ ⟨d, b⟩ => ⟨c + d, fun j i => by rw [Matrix.add_apply, a, b, ite_add_ite, add_zero]⟩
  smul_mem' := fun t _ ⟨c, a⟩ => ⟨t * c, fun j i => by rw [Matrix.smul_apply, a, smul_eq_mul, mul_ite, mul_zero]⟩

theorem transpose_symplectic_mul_low {R : Type} [CommRing R] (A : upper_half_plane_relation (g + r) R) (j : Fin r) :
    (Aᵀ * J _ R) *ᵥ low R g j = A (.inr (Fin.natAdd g j)) := by
  ext i
  simp [low, J, mul_apply, one_apply]

theorem low_eigenvectors_iff_frame_kernel {R : Type} [CommRing R] {A B : upper_half_plane_relation (g + r) R} (h : Bᵀ * J _ R = J _ R * A) (c : R) :
    (∀ j, A *ᵥ low R g j = c • low R g j) ↔ frame_kernel_comparison c B := forall_congr' fun j => by
  rw [← funext_iff, show (fun i => if .inr (Fin.natAdd g j) = i then c else 0) = (c • 1 : upper_half_plane_relation (g + r) R) (.inr (Fin.natAdd g j)) from
    funext fun i => by simp [one_apply], ← transpose_symplectic_mul_low B, ← transpose_symplectic_mul_low (c • 1), h, transpose_smul, transpose_one, smul_one_mul,
    smul_mulVec, ← mulVec_mulVec, ← mulVec_smul]
  refine ⟨congrArg _, fun h => ?_⟩
  simpa [← mul_assoc, J_squared, neg_mulVec, mulVec_smul] using congrArg (J _ R *ᵥ ·) h

theorem algebraic_descent_mul {R : Type} [CommRing R] {A B : upper_half_plane_relation (g + r) R} {c d : R} (hA : ∀ j, A *ᵥ low R g j = c • low R g j)
    (hB : frame_kernel_comparison d B) : algebraic_descent_of_valuation_tests (A * B) = algebraic_descent_of_valuation_tests A * algebraic_descent_of_valuation_tests B := by
  have ne : ∀ (i : Fin g) (j : Fin r), Fin.castAdd r i ≠ Fin.natAdd g j := fun i j h => by
    have := congrArg Fin.val h
    simp at this
    omega
  ext a b
  have : ∀ j, A (Sum.map (Fin.castAdd r) (Fin.castAdd r) a) (.inl (Fin.natAdd g j)) = 0 := fun j => by
    have := congrFun (hA j) (Sum.map (Fin.castAdd r) (Fin.castAdd r) a)
    rcases a with a | a <;> simpa [low, ne] using this
  rcases b with b | b <;> simp [algebraic_descent_of_valuation_tests, mul_apply, Fin.sum_univ_add, this, hB _, (ne _ _).symm]

theorem symplectic_conjugation {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] {U V a ω : Matrix n n R} {k : ℤ}
    (hω : ω * ω = -1) (hk : Uᵀ * ω * U = k • ω) (hV : V * U = 1) (ha : aᵀ * ω + ω * a = 0) :
    (k • V)ᵀ * ω = ω * U ∧ (U * a * V)ᵀ * ω + ω * (U * a * V) = 0 := by
  have hU := mul_eq_one_comm.1 hV
  have e1 : (k • V)ᵀ * ω = ω * U := by
    rw [transpose_smul, smul_mul_assoc, ← mul_smul_comm, ← hk, mul_assoc, ← mul_assoc, ← transpose_mul, hU, transpose_one, one_mul]
  have e2 : Uᵀ * ω = k • ω * V := by rw [← hk, mul_assoc, hU, mul_one]
  refine ⟨e1, ?_⟩
  rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, e2, ← mul_assoc ω, ← mul_assoc ω, ← e1, transpose_smul]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, ← smul_add, ← mul_add]
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ha, zero_mul, mul_zero, smul_zero]

theorem finrank_le_lie_finrank {G : ℕ} {u u' : ℕ → upper_half_plane_relation G ℤ} {𝔩 h_arg_6425 : Lie G} (h : ∀ N, 0 < N → congruent_at_prime N (u' N * u N) 1)
    (hc : FinitePrefixPermutation u (optional_place_transition 𝔩) (optional_place_transition h_arg_6425)) : Module.finrank ℚ 𝔩 ≤ Module.finrank ℚ h_arg_6425 := by
  have h1 := congruent_iff_reduction_eq_1.1 (h 2 two_pos)
  rw [map_mul, map_one] at h1
  have h2 := mul_eq_one_comm.1 h1
  rw [← Nat.pow_le_pow_iff_right one_lt_two, ← finite_place_chordal_distance_properties.T.card_lam_eq_pow_finrank two_pos, ← finite_place_chordal_distance_properties.T.card_lam_eq_pow_finrank two_pos]
  exact Nat.card_le_card_of_injective (fun x => ⟨pow_100 2 (u 2) * x * pow_100 2 (u' 2), by
      obtain ⟨_, ⟨A, hA⟩, rfl⟩ := x
      obtain ⟨B, hB, e⟩ := hc 2 two_pos A hA
      refine ⟨⟨B, hB⟩, show pow_100 2 B = pow_100 2 (u 2) * pow_100 2 A * pow_100 2 (u' 2) from ?_⟩
      rw [← map_mul, congruent_iff_reduction_eq_1.1 e, map_mul, mul_assoc, h2, mul_one]⟩) fun x y e => Subtype.ext (by
    have := congrArg (fun z => pow_100 2 (u' 2) * z.1 * pow_100 2 (u 2)) e
    simpa only [← mul_assoc, h1, one_mul, mul_assoc _ (pow_100 2 (u' 2)) (pow_100 2 (u 2)), mul_one] using this)

def rational_period_submodule (τ : WittCoordinateLift g) : Submodule ℚ (upper_half_plane_relation g ℚ) := Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (optional_place_transition (SiegelGeometry.subobject_of_weighted_submodule τ)))

theorem exists_lattice_coset_representative {G L : ℕ} {W : Submodule ℚ (upper_half_plane_relation G ℚ)} {x y : upper_half_plane_relation G ℤ} (h : pairing_condition_of_abs_det_le y ∈ W) (e : pow_100 L x = pow_100 L y) {t : upper_half_plane_relation G ℚ}
    (ht : t = pairing_condition_of_abs_det_le x) : ∃ w ∈ W, ∃ z, t = w + pairing_condition_of_abs_det_le ((L : ℤ) • z) := by
  obtain ⟨z, rfl⟩ := MatrixSubmoduleGeometry.congruent_iff_eq_add_smul.1 (congruent_iff_reduction_eq_1.2 e)
  exact ⟨_, h, z, ht.trans (MatrixSubmoduleGeometry.determinant_bound_add _ _)⟩

theorem conjugate_commutator {R : Type} [Ring R] {U V A Y Z W : R} (ist_101 : V * U = 1) (ite_101 : U * V = 1) (c0 : V * Z = Y * V)
    (c1 : U * (A * Y - Y * A) = W * U) : U * A * V * Z - Z * (U * A * V) = W := by
  linear_combination (norm := noncomm_ring) U * A * c0 + ite_101 * (Z * U * A * V) - U * c0 * (U * A * V) -
    U * Y * ist_101 * (A * V) + c1 * V + W * ite_101

theorem smul_conjugate_eq_add {R : Type} [Ring R] {U V A B B' ψ : R} {m : ℤ} (ite_101 : U * V = 1) (c1 : U * B = B' * U)
    (c2 : U * (m • A - B) = ψ * U) : m • (U * (A * V)) = B' + ψ := by
  rw [← mul_one (B' + ψ), ← ite_101, ← mul_assoc (B' + ψ), add_mul, ← c1, ← c2, ← mul_add, add_sub_cancel, mul_smul_comm,
    smul_mul_assoc, mul_assoc]

theorem exists_integral_symplectic_multiple {σ} {T T' : WittCoordinateLift (g + r)} {u} (mk : ConjugateLiftConditions σ T T' u) {L : ℕ} (h : 0 < L) {V A : upper_half_plane_relation (g + r) ℤ}
    (ist_101 : pow_100 L V * pow_100 L (u L) = 1) (sp : PlaceSpecialization (exists_derivation_over_algebraic_extension A)) : ∃ k : ℤ, (k • pow_100 L V)ᵀ * J _ _ = J _ _ * pow_100 L (u L) ∧
      pow_100 L ((u L * A * V)ᵀ * J _ ℤ + J _ ℤ * (u L * A * V)) = pow_100 L 0 := by
  have mem_of_same_polynomial_relations : Aᵀ * J _ ℤ + J _ ℤ * A = 0 := finite_place_chordal_distance_properties.T.integral_matrix_transform_injective (by
    rw [finite_place_chordal_distance_properties.T.derivation_extension_subadditive, finite_place_chordal_distance_properties.T.germ_value_mul, finite_place_chordal_distance_properties.T.germ_value_mul, finite_place_chordal_distance_properties.T.map_symplectic_form_rat_1]
    exact sp.trans (map_zero MatrixSubmoduleGeometry.matrix_rat_cast).symm)
  obtain ⟨k, -, hk⟩ := mk.mul L h
  have j : pow_100 L (J (Fin (g + r)) ℤ) = J _ _ := Matrix.map_J _ _
  have t : ∀ y : upper_half_plane_relation (g + r) ℤ, pow_100 L yᵀ = (pow_100 L y)ᵀ := fun _ => rfl
  have := congrArg (pow_100 L) mem_of_same_polynomial_relations
  simp only [congruent_iff_reduction_eq_1, map_mul, map_zsmul, map_add, map_zero, j, t] at hk this ⊢
  exact ⟨k, symplectic_conjugation (J_squared _ _) hk ist_101 this⟩

theorem frame_kernel_conjugate {σ} {T T' : WittCoordinateLift (g + r)} {u} (mk : ConjugateLiftConditions σ T T' u) {L : ℕ} (h : 0 < L) {V A : upper_half_plane_relation (g + r) ℤ}
    (ist_101 : pow_100 L V * pow_100 L (u L) = 1) (hV : frame_kernel_comparison 1 V) (p : rational_block_condition (exists_derivation_over_algebraic_extension A)) {d : ℤ} (hA : frame_kernel_comparison d A) :
    pow_100 L (algebraic_descent_of_valuation_tests (u L)) * pow_100 L (algebraic_descent_of_valuation_tests V) = 1 ∧ pow_100 L (algebraic_descent_of_valuation_tests (u L * A * V)) = pow_100 L (algebraic_descent_of_valuation_tests (u L)) * (pow_100 L (algebraic_descent_of_valuation_tests A) * pow_100 L (algebraic_descent_of_valuation_tests V)) := by
  obtain ⟨k, s1, -⟩ := exists_integral_symplectic_multiple mk h ist_101 p.1
  obtain ⟨-, c, hc⟩ := p
  have r' := hV.map (Int.castRingHom (ZMod L))
  have lo := (low_eigenvectors_iff_frame_kernel s1 k).2 fun j i => (congrArg (k • ·) (r' j i)).trans (by split_ifs <;> simp)
  refine ⟨(algebraic_descent_mul lo r').symm.trans ((congrArg algebraic_descent_of_valuation_tests (mul_eq_one_comm.1 ist_101)).trans
    (submatrix_one _ ((Fin.castAdd_injective _ _).sumMap (Fin.castAdd_injective _ _)))), ?_⟩
  rw [← map_mul, mul_assoc, show algebraic_descent_of_valuation_tests A * algebraic_descent_of_valuation_tests V = algebraic_descent_of_valuation_tests (A * V) from finite_place_chordal_distance_properties.T.integral_matrix_transform_injective ((finite_place_chordal_distance_properties.T.germ_value_mul _ _).trans
    ((congrArg algebraic_descent_of_valuation_tests (finite_place_chordal_distance_properties.T.germ_value_mul _ _)).trans (algebraic_descent_mul hc (hV.map (Int.castRingHom ℚ)))).symm)]
  exact (congrArg algebraic_descent_of_valuation_tests (map_mul (pow_100 L) _ _)).trans (algebraic_descent_mul lo ((hA.mul hV).map (Int.castRingHom (ZMod L))))

theorem exists_uniform_period_multiplier (f : Frame) {σ} {τ τ' : WittCoordinateLift g} {u} (mk : GaloisLevelCompatibility σ τ τ' u) {𝔩 h_arg_6425} (hl : LieWeightReduction 𝔩 τ) (hl' : LieWeightReduction h_arg_6425 τ')
    {a : upper_half_plane_relation g ℤ} (h : ∃ b ∈ 𝔩, exists_derivation_over_algebraic_extension a - b ∈ period_endomorphism_algebra (-complex_of_rooted_direction_system τ)) : ∃ m : ℕ, 0 < m ∧ ∀ L, 0 < L → ∃ y, pairing_condition_of_abs_det_le y ∈ h_arg_6425.toSubmodule ⊔ rational_period_submodule τ' ∧
      ∀ V, pow_100 L (u L) * V = 1 → (m : ℤ) • (pow_100 L (u L) * (pow_100 L a * V)) = pow_100 L y := by
  obtain ⟨b, hb, en⟩ := h
  obtain ⟨m, B, m0, hB⟩ := MatrixSubmoduleGeometry.exists_common_denominator_of_transcendental b
  obtain ⟨𝔨, t, coeff_add_2, -, -, le, -⟩ := (f.module_condition_2 g σ _ _ _ mk).2 𝔩 hl.1
  have kl := ((f.normalizer_reduction_1 g 𝔨 _).2 t).2.2 h_arg_6425 _ hl'.1.1 (hl'.2.2 ▸ fun x hx => ⟨hx.1, finite_place_chordal_distance_properties.T.derivation_residue_set_mono_1 (le hl.2.1) hx.2⟩)
  obtain ⟨⟨w, -, differential_subsystem_condition⟩, a3⟩ := f.differential_field_condition_13 g σ _ _ _ mk
  obtain ⟨φ, transcendence_basis_specialization_step, period_growth_bounds⟩ := a3 (exists_derivation_over_algebraic_extension ((m : ℤ) • a - B)) (by
    rw [finite_place_chordal_distance_properties.T.matrix_extension_sub, finite_place_chordal_distance_properties.T.rational_matrix_int_smul, show exists_derivation_over_algebraic_extension B = _ from hB.symm, Int.cast_natCast, ← smul_sub, finite_place_chordal_distance_properties.T.to_real_rat_smul,
      mul_smul_comm, smul_mul_assoc]
    exact congrArg _ (neg_injective ((neg_mul _ _).symm.trans (en.trans (mul_neg _ _)))))
  obtain ⟨ψ, rfl, hψ⟩ := scaled_compatibility_congruence mk.cyclotomic_exponents_compatible differential_subsystem_condition transcendence_basis_specialization_step
  refine ⟨m, m0, fun L h_loc_19327 => ?_⟩
  obtain ⟨B', h1, c1⟩ := coeff_add_2 L h_loc_19327 B (show pairing_condition_of_abs_det_le B ∈ 𝔩 from hB ▸ 𝔩.smul_mem _ hb)
  have c2 := hψ L h_loc_19327
  simp only [congruent_iff_reduction_eq_1, map_mul, map_sub, map_zsmul] at c1 c2
  refine ⟨B' + ψ, ?_, fun V hV => (smul_conjugate_eq_add hV c1 c2).trans (map_add _ _ _).symm⟩
  rw [MatrixSubmoduleGeometry.determinant_bound_add]
  exact Submodule.add_mem_sup (kl h1) ((mem_period_algebra_iff_commutes f mk.tgt _).1 ((neg_mul _ _).trans ((congrArg _ period_growth_bounds).trans (mul_neg _ _).symm)))

theorem arithmetic_lift_transition (x : Ext) {σ} {T T' : WittCoordinateLift (g + r)} {u} (mk : ConjugateLiftConditions σ T T' u) {𝔲 : Sub r} (auxiliary_polynomial_substitution_1 : OrthogonalMatrixSplitting 𝔲) :
    FinitePrefixPermutation u (optional_place_transition (arithmetic_lie_lift 𝔲 T)) (optional_place_transition (arithmetic_lie_lift 𝔲 T')) := by
  obtain ⟨u', mk', exists_uniform_adjoint_residual_bound⟩ := ((x.exists_independent_descent.2.1 g r).1 σ T T' u mk).1
  obtain ⟨𝔩, hl⟩ := (integrality_of_frame x.fr g _ mk.pure.src).2.2.1
  obtain ⟨h_arg_6425, hl'⟩ := (integrality_of_frame x.fr g _ mk.pure.tgt).2.2.1
  replace exists_uniform_adjoint_residual_bound : ∀ L, 0 < L → pow_100 L (u' L) * pow_100 L (u L) = 1 := fun L h => by
    simpa only [map_mul, map_one] using congruent_iff_reduction_eq_1.1 (exists_uniform_adjoint_residual_bound L h)
  intro N is_compatible_lie_extension A hA
  obtain ⟨p, co, en⟩ := (commutator_stability_of_lift x mk.src auxiliary_polynomial_substitution_1 hl _).1 hA
  obtain ⟨d, row⟩ : ∃ d, frame_kernel_comparison d A := p.2.elim fun c hc => ⟨_, frame_kernel_num ((low_eigenvectors_iff_frame_kernel (A := -pairing_condition_of_abs_det_le A)
    ((eq_neg_of_add_eq_zero_left p.1).trans (mul_neg _ _).symm) (-c)).1 fun j => by
      rw [neg_mulVec, neg_smul]; exact congrArg _ (hc j))⟩
  obtain ⟨e, e0, H⟩ := approx (fun L => u L * A * u' L) (optional_place_transition (arithmetic_lie_lift 𝔲 T')) fun y H => by
    have h_exists_141 : PlaceSpecialization y := H _ (LinearMap.mulRight ℚ (J _ ℚ) ∘ₗ (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap +
      LinearMap.mulLeft ℚ (J _ ℚ)) ⊥ 1 one_pos fun L h_loc_19327 => exists_lattice_coset_representative (map_zero MatrixSubmoduleGeometry.matrix_rat_cast)
        (exists_integral_symplectic_multiple mk h_loc_19327 (exists_uniform_adjoint_residual_bound L h_loc_19327) p.1).choose_spec.2 (by
          clear * -
          rw [MatrixSubmoduleGeometry.determinant_bound_add, MatrixSubmoduleGeometry.coordinate_map_mul_vec _ (J _ ℤ), MatrixSubmoduleGeometry.coordinate_map_mul_vec (J _ ℤ), show pairing_condition_of_abs_det_le (J _ ℤ) = _ from finite_place_chordal_distance_properties.T.map_symplectic_form_rat_1, Nat.cast_one, one_smul]
          rfl)
    refine (commutator_stability_of_lift x mk.tgt auxiliary_polynomial_substitution_1 hl' y).2 ⟨h_exists_141, ?_⟩ (fun Y hY => ?_) ?_
    · obtain ⟨c, hc⟩ := H _ LinearMap.id (block_matrix_submodule g r) 1 one_pos fun L h_loc_19327 => exists_lattice_coset_representative (L := L) (W := block_matrix_submodule g r)
        ⟨_, (((frame_kernel_of_conjugate_lift mk L).mul row).mul (frame_kernel_of_conjugate_lift mk' L)).map (Int.castRingHom ℚ)⟩ rfl (one_smul ℚ _)
      exact ⟨-c, fun j => neg_injective (by
        rw [← neg_mulVec, neg_smul, neg_neg]
        exact (low_eigenvectors_iff_frame_kernel ((eq_neg_of_add_eq_zero_left h_exists_141).trans (mul_neg _ _).symm) c).2 hc j)⟩
    · obtain ⟨m, Z, m0, int_109⟩ := MatrixSubmoduleGeometry.exists_common_denominator_of_transcendental Y
      refine H _ (LinearMap.mulRight ℚ Y - LinearMap.mulLeft ℚ Y) (witt_lie_lift 𝔲 T').toSubmodule m m0 fun L h_loc_19327 => ?_
      clear H
      obtain ⟨Y₀, h0, c0⟩ := (x.exists_independent_descent.2.2 g r _ _ _ _ 𝔲 mk' auxiliary_polynomial_substitution_1).2 L h_loc_19327 Z (Set.mem_of_eq_of_mem int_109.symm
        ⟨(witt_lie_lift 𝔲 T').smul_mem _ hY.1, Submodule.smul_mem _ (m : ℚ) hY.2⟩)
      obtain ⟨W, h1, c1⟩ := (x.exists_independent_descent.2.2 g r _ _ _ _ 𝔲 mk auxiliary_polynomial_substitution_1).2 L h_loc_19327 (A * Y₀ - Y₀ * A) (by
        rw [finite_place_chordal_distance_properties.T.matrix_extension_sub, finite_place_chordal_distance_properties.T.germ_value_mul, finite_place_chordal_distance_properties.T.germ_value_mul]; exact co _ h0)
      refine exists_lattice_coset_representative (x := u L * A * u' L * Z - Z * (u L * A * u' L)) h1.1 ?_ ?_
      · simp only [congruent_iff_reduction_eq_1, map_mul, map_sub] at c0 c1 ⊢
        exact conjugate_commutator (exists_uniform_adjoint_residual_bound L h_loc_19327) (mul_eq_one_comm.1 (exists_uniform_adjoint_residual_bound L h_loc_19327)) c0 c1
      · clear * - int_109
        change _ = exists_derivation_over_algebraic_extension _
        rw [finite_place_chordal_distance_properties.T.matrix_extension_sub, finite_place_chordal_distance_properties.T.germ_value_mul _ Z, finite_place_chordal_distance_properties.T.germ_value_mul Z, show exists_derivation_over_algebraic_extension Z = _ from int_109.symm, mul_smul_comm, smul_mul_assoc,
          ← smul_sub]
        rfl
    · obtain ⟨m, m0, h⟩ := exists_uniform_period_multiplier x.fr mk.pure hl hl' (a := algebraic_descent_of_valuation_tests A) en
      obtain ⟨b', hb', a, ha, e⟩ := Submodule.mem_sup.1 (H _ ⟨⟨algebraic_descent_of_valuation_tests, fun _ _ => rfl⟩, fun _ _ => rfl⟩
        (h_arg_6425.toSubmodule ⊔ rational_period_submodule (local_component_lifting T')) m m0 fun L h_loc_19327 => (h L h_loc_19327).elim fun y h =>
          have q := frame_kernel_conjugate mk h_loc_19327 (exists_uniform_adjoint_residual_bound L h_loc_19327) (frame_kernel_of_conjugate_lift mk' L) p row
          exists_lattice_coset_representative (x := (m : ℤ) • algebraic_descent_of_valuation_tests (u L * A * u' L)) h.1 ((map_zsmul _ _ _).trans ((congrArg _ q.2).trans (h.2 _ q.1)))
            (finite_place_chordal_distance_properties.T.rational_matrix_int_smul m _).symm)
      exact ⟨b', hb', Set.mem_of_eq_of_mem (sub_eq_iff_eq_add'.2 e.symm) ((mem_period_algebra_iff_commutes x.fr mk.pure.tgt a).2 ha)⟩
  obtain ⟨y, hy, c1⟩ := H N is_compatible_lie_extension
  refine ⟨y, hy, congruent_iff_reduction_eq_1.2 ?_⟩
  have d := dvd_mul_left N e
  rw [map_mul, map_mul, ← congruent_iff_reduction_eq_1.1 c1, map_mul, map_mul, ← congruent_iff_reduction_eq_1.1 (mk.cyclotomic_exponents_compatible N _ (by positivity) d),
    ← congruent_iff_reduction_eq_1.1 (mk'.cyclotomic_exponents_compatible N _ (by positivity) d), mul_assoc _ (pow_100 N (u' N)), exists_uniform_adjoint_residual_bound N is_compatible_lie_extension, mul_one]

theorem number_field_frame_estimate : number_field_matrix_criterion_2 := fun x _ g r σ T T' u 𝔲 mk auxiliary_polynomial_substitution_1 => by
  obtain ⟨u', mk', exists_uniform_adjoint_residual_bound⟩ := ((x.exists_independent_descent.2.1 g r).1 σ T T' u mk).1
  obtain ⟨u'', -, translation_operator⟩ := ((x.exists_independent_descent.2.1 g r).1 _ _ _ _ mk').1
  exact ⟨(finrank_le_lie_finrank exists_uniform_adjoint_residual_bound (arithmetic_lift_transition x mk auxiliary_polynomial_substitution_1)).antisymm (finrank_le_lie_finrank translation_operator (arithmetic_lift_transition x mk' auxiliary_polynomial_substitution_1)), arithmetic_lift_transition x mk auxiliary_polynomial_substitution_1⟩

end is_admissible_matrix.complex_span_of_rational_vectors

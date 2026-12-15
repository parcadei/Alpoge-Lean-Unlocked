import P.CurvePointBoundOfAuxiliaryBounds_M21365

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace scaled_corrections_mem_valuation_subring

theorem exists_smul_of_congruent_zero {D : ℕ} {B : upper_half_plane_relation g ℤ} (h : congruent_at_prime D B 0) : ∃ B' : upper_half_plane_relation g ℤ, B = (D : ℤ) • B' := by
  choose z hz using h
  exact ⟨Matrix.of z, by ext i j; simpa using hz i j⟩
theorem congruence_cancel_factor {D N : ℕ} (hD : 0 < D) {A B : upper_half_plane_relation g ℤ} (h : congruent_at_prime (D * N) ((D : ℤ) • A) ((D : ℤ) • B)) :
    congruent_at_prime N A B := fun i j => by
  have := h i j
  rw [← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
  exact Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.2 hD.ne') this
theorem smul_congruent_zero (D : ℕ) (A : upper_half_plane_relation g ℤ) : congruent_at_prime D ((D : ℤ) • A) 0 := fun i j => by
  rw [sub_zero, Matrix.smul_apply, smul_eq_mul]; exact Dvd.intro _ rfl
theorem congruent_one_mul_comm {N : ℕ} {u v : upper_half_plane_relation g ℤ} (h : congruent_at_prime N (v * u) 1) : congruent_at_prime N (u * v) 1 := by
  rw [congruent_iff_eq_add_smul, map_mul, map_one] at *
  exact mul_eq_one_comm.1 h
theorem exists_polynomial_quotients_and_remainder {D N : ℕ} (hD : 0 < D) {u₁ finite_index_system_data v A C : upper_half_plane_relation g ℤ} (wed_100 : congruent_at_prime D (u₁ * v) 1)
    (h : congruent_at_prime (D * N) (finite_index_system_data * ((D : ℤ) • A)) (C * u₁)) : ∃ B, C = (D : ℤ) • B ∧ congruent_at_prime N (finite_index_system_data * A) (B * u₁) := by
  have a := congruent_intertwiner_mul (congruent_of_dvd (Dvd.intro N rfl) h) (congruent_at_prime_refl D v)
  have b := congruent_intertwiner_mul (congruent_at_prime_refl D C) wed_100
  rw [mul_one, ← mul_assoc] at b
  rw [mul_smul_comm, smul_mul_assoc] at a
  obtain ⟨B, rfl⟩ := exists_smul_of_congruent_zero (congruent_at_prime_trans (congruent_at_prime_symm b) (congruent_at_prime_trans (congruent_at_prime_symm a) (smul_congruent_zero _ _)))
  rw [mul_smul_comm, smul_mul_assoc] at h
  exact ⟨B, rfl, congruence_cancel_factor hD h⟩
theorem scaled_compatibility_congruence {u₁ finite_index_system_data : ℕ → upper_half_plane_relation g ℤ} (c₁ : ∀ N N', 0 < N' → N ∣ N' → congruent_at_prime N (u₁ N) (u₁ N'))
    (c₂ : ∀ N N', 0 < N' → N ∣ N' → congruent_at_prime N (finite_index_system_data N) (finite_index_system_data N')) (i₁ : ∀ N, 0 < N → ∃ v, congruent_at_prime N (u₁ N * v) 1)
    {A : upper_half_plane_relation g ℤ} {β : upper_half_plane_relation g ℚ} (h : ScaledFiltrationCompatibility u₁ finite_index_system_data (exists_derivation_over_algebraic_extension A) β) :
    ∃ B, exists_derivation_over_algebraic_extension B = β ∧ ∀ N, 0 < N → congruent_at_prime N (finite_index_system_data N * A) (B * u₁ N) := by
  obtain ⟨D, A', C, hD, eA, assemble_modular_levels, c⟩ := h
  obtain rfl : A' = (D : ℤ) • A := integral_matrix_transform_injective (by rw [eA, rational_matrix_int_smul, Int.cast_natCast])
  have k : ∀ N, 0 < N → ∃ B, exists_derivation_over_algebraic_extension B = β ∧ congruent_at_prime N (finite_index_system_data N * A) (B * u₁ N) := fun N hN => by
    have p := Nat.mul_pos hD hN
    obtain ⟨v, wed_100⟩ := i₁ _ p
    obtain ⟨B, rfl, hB⟩ := exists_polynomial_quotients_and_remainder hD (congruent_of_dvd (Dvd.intro N rfl) wed_100) (c _ p)
    rw [rational_matrix_int_smul, Int.cast_natCast] at assemble_modular_levels
    exact ⟨B, smul_right_injective _ (Nat.cast_ne_zero.2 hD.ne') assemble_modular_levels,
      congruent_at_prime_trans (congruent_intertwiner_mul (c₂ N _ p (Dvd.intro_left D rfl)) (congruent_at_prime_refl _ _))
        (congruent_at_prime_trans hB (congruent_intertwiner_mul (congruent_at_prime_refl _ _) (congruent_at_prime_symm (c₁ N _ p (Dvd.intro_left D rfl)))))⟩
  obtain ⟨B, hB, -⟩ := k 1 one_pos
  refine ⟨B, hB, fun N hN => ?_⟩
  obtain ⟨B', hB', h⟩ := k N hN
  rwa [integral_matrix_transform_injective (hB.trans hB'.symm)]

theorem annihilate_creation_prod_of_vanish (h2 : nondegenerate_matrix_conditions) (g2 : zilber_pink_height_condition_3) (lift_compatibility_of_intertwining : elimination_zilber_pink_height_bound) : uniformized_torsion_subgroup := by
  have conjugate_orbit_symm : ∀ g σ (u u' : ℕ → upper_half_plane_relation g ℤ) N, 0 < N → congruent_at_prime N (u N * u' N) 1 → ∀ x x', conjugate_orbit_condition σ u N x x' →
      conjugate_orbit_condition σ.symm u' N x' x := by
    rintro g σ u u' N hN c x x' ⟨v, mv, commuting_span_involution_bound⟩
    obtain ⟨v', h_mem_2556, h_loc_15329⟩ := (lift_compatibility_of_intertwining g σ x x' v mv).1
    refine ⟨v', h_mem_2556, ?_⟩
    have a := congruent_intertwiner_mul (congruent_at_prime_refl N (v' N)) (congruent_at_prime_trans (congruent_intertwiner_mul commuting_span_involution_bound (congruent_at_prime_refl N (u' N))) c)
    have b := congruent_intertwiner_mul (h_loc_15329 N hN) (congruent_at_prime_refl N (u' N))
    rw [mul_one, ← mul_assoc] at a
    rw [one_mul] at b
    exact congruent_at_prime_trans (congruent_at_prime_symm a) b
  intro g σ τ τ' u mk
  obtain ⟨u', mk', c⟩ := (lift_compatibility_of_intertwining g σ τ τ' u mk).1
  refine ⟨⟨u', mk', fun N hN => ⟨c N hN, congruent_one_mul_comm (c N hN), fun x x' =>
    ⟨conjugate_orbit_symm g σ u u' N hN (congruent_one_mul_comm (c N hN)) x x', conjugate_orbit_symm g σ.symm u' u N hN (c N hN) x' x⟩⟩⟩, fun γ τ'' u'' m => ?_⟩
  rw [arithmetic_action_block_formula h2] at m
  obtain ⟨β, hβ, transcendence_basis_specialization_step, e⟩ := g2 g σ τ τ' τ'' u u'' _ ((h2 g).2.1 γ).1 mk m
  obtain ⟨B, rfl, hB⟩ := scaled_compatibility_congruence mk.cyclotomic_exponents_compatible m.cyclotomic_exponents_compatible (fun N hN => ⟨u' N, congruent_one_mul_comm (c N hN)⟩) transcendence_basis_specialization_step
  have j : exists_derivation_over_algebraic_extension (J (Fin g) ℤ) = J (Fin g) ℚ := map_matrix_symplectic_form (Int.castRingHom ℚ)
  refine ⟨⟨B, SymplecticGroup.mem_iff.2 (integral_matrix_transform_injective ?_)⟩, by rw [arithmetic_action_block_formula h2]; exact e, hB⟩
  rw [germ_value_mul, germ_value_mul, j]
  exact SymplecticGroup.mem_iff.1 hβ

theorem finite_matrix_property_holds_1 : polynomial_comparison_principle_1 := by
  intro κ κ' _ _ L
  classical
  let f : (κ → ℚ) →ₗ[ℚ] κ' → ℚ := (L.map (Int.cast : ℤ → ℚ)).mulVecLin
  obtain ⟨s₁, h₁⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨s₂, h₂⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hs : ∀ x, f (s₁ (s₂ (f x))) = f x := fun x => by
    have a : s₂ (f x) = f.rangeRestrict x := LinearMap.congr_fun h₂ (f.rangeRestrict x)
    rw [a]; exact congrArg Subtype.val (LinearMap.congr_fun h₁ (f.rangeRestrict x))
  have cf : ∀ x : κ → ℤ, f (fun j => x j) = fun i => (((L *ᵥ x) i : ℤ) : ℚ) := fun x => by
    funext i; simp [f, Matrix.mulVec, dotProduct]
  obtain ⟨D, hD, r, hr⟩ := exists_common_matrix_denominator fun p : κ × κ' => s₁ (s₂ (Pi.single p.2 1)) p.1
  refine ⟨D, hD, fun N x hx => ?_⟩
  choose w hw using hx
  refine ⟨fun j => x j - N * ∑ i, r (j, i) * w i, ?_, fun j => by simp⟩
  have e : f (fun j => x j) = ∑ i, ((N : ℚ) * w i * D) • Pi.single i 1 := by
    rw [cf]; funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hw i]
    push_cast; ring
  have e' : (fun j => ((x j - N * ∑ i, r (j, i) * w i : ℤ) : ℚ)) = (fun j => (x j : ℚ)) - s₁ (s₂ (f fun j => x j)) := by
    funext j
    rw [e, map_sum, map_sum, Pi.sub_apply, Finset.sum_apply]
    push_cast
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← hr]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have z := cf fun j => x j - N * ∑ i, r (j, i) * w i
  rw [e', map_sub, hs, sub_self] at z
  funext i
  exact Int.cast_eq_zero.1 (congrFun z i).symm

theorem exists_integral_intertwiner {U : Submodule ℚ (upper_half_plane_relation g ℚ)} {N : ℕ} {u v A B : upper_half_plane_relation g ℤ} (wed_100 : congruent_at_prime N (u * v) 1)
    (hB : exists_derivation_over_algebraic_extension B ∈ U) (c : congruent_at_prime N (u * A) (B * u)) :
    ∃ Z : upper_half_plane_relation g ℤ, ((1 : ℕ) : ℚ) • LinearMap.id (R := ℚ) (exists_derivation_over_algebraic_extension (u * A * v)) - (N : ℚ) • exists_derivation_over_algebraic_extension Z ∈ U := by
  have b := congruent_intertwiner_mul (congruent_at_prime_refl N B) wed_100
  rw [mul_one, ← mul_assoc] at b
  obtain ⟨Z, int_109⟩ := cast_sub_smul_eq (congruent_at_prime_trans (congruent_intertwiner_mul c (congruent_at_prime_refl N v)) b)
  exact ⟨Z, by rw [Nat.cast_one, one_smul, LinearMap.id_apply, int_109]; exact hB⟩
theorem adjoin_generator_comparison {u : ℕ → upper_half_plane_relation g ℤ} (cyclotomic_exponents_compatible : ∀ N N', 0 < N' → N ∣ N' → congruent_at_prime N (u N) (u N')) {N N' : ℕ} (p : 0 < N')
    (d : N ∣ N') {v A C : upper_half_plane_relation g ℤ} (wed_100 : congruent_at_prime N' (u N' * v) 1) (c : congruent_at_prime N (u N' * A * v) C) :
    congruent_at_prime N (u N * A) (C * u N) := by
  have a := congruent_intertwiner_mul (congruent_intertwiner_mul (congruent_at_prime_symm (cyclotomic_exponents_compatible N _ p d)) (congruent_at_prime_refl N A)) (congruent_of_dvd d (congruent_one_mul_comm wed_100))
  rw [mul_one, ← mul_assoc] at a
  exact congruent_at_prime_trans (congruent_at_prime_symm a) (congruent_intertwiner_mul c (congruent_at_prime_symm (cyclotomic_exponents_compatible N _ p d)))
theorem mem_of_integral_translates {U : Submodule ℚ (upper_half_plane_relation g ℚ)} {A : upper_half_plane_relation g ℚ}
    (h : ∀ N : ℕ, 0 < N → ∃ Z : upper_half_plane_relation g ℤ, A - (N : ℚ) • exists_derivation_over_algebraic_extension Z ∈ U) : A ∈ U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 fun l hl => ?_
  obtain ⟨F, hF, r, hr⟩ := scaled_derivation_eq_weighted_sum l
  have k : ∀ N : ℕ, 0 < N → ∃ z : ℤ, (F : ℚ) * l A = N * z := fun N hN => by
    obtain ⟨Z, int_109⟩ := h N hN
    have z := (Submodule.mem_dualAnnihilator l).1 hl _ int_109
    rw [map_sub, map_smul, smul_eq_mul] at z
    exact ⟨_, by rw [← hr Z]; linear_combination (F : ℚ) * z⟩
  obtain ⟨z, hz⟩ := k 1 one_pos
  obtain ⟨w, hw⟩ := k (z.natAbs + 1) (by omega)
  have : z = ((z.natAbs + 1 : ℕ) : ℤ) * w := Int.cast_injective (α := ℚ) (by
    rw [Int.cast_mul, Int.cast_natCast, ← hw, hz, Nat.cast_one, one_mul])
  have z0 : z = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨w, this⟩ (by simp only [Int.natAbs_natCast]; omega)
  rw [z0, Int.cast_zero, mul_zero] at hz
  exact (mul_eq_zero.1 hz).resolve_left (Nat.cast_ne_zero.2 hF.ne')

def rational_period_submodule_1 (τ : WittCoordinateLift g) : Submodule ℚ (upper_half_plane_relation g ℚ) where
  carrier := {A | complex_of_rooted_direction_system τ * toR A = toR A * complex_of_rooted_direction_system τ}
  add_mem' := fun {A B} a b => by
    have : toR (A + B) = toR A + toR B := by ext i j; simp [toR]
    simp only [Set.mem_ofPred_eq] at *
    rw [this, mul_add, add_mul, a, b]
  zero_mem' := by
    have : toR (0 : upper_half_plane_relation g ℚ) = 0 := by ext i j; simp [toR]
    simp [this]
  smul_mem' := fun c A a => by
    have : toR (c • A) = (c : ℝ) • toR A := by ext i j; simp [toR]
    simp only [Set.mem_ofPred_eq] at *
    rw [this, mul_smul_comm, smul_mul_assoc, a]

theorem polynomial_elimination_of_local_criteria (lift_compatibility_of_intertwining : elimination_zilber_pink_height_bound) (c0 : uniformized_torsion_subgroup) (finite_matrix_property_holds_1 : polynomial_comparison_principle_1) : polynomial_elimination_condition_11 := by
  rintro g σ τ τ' u mk ⟨-, t, st, ht⟩
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  have transcendence_basis_specialization_step : ∀ A : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension A ∈ rational_period_submodule_1 τ → ∃ B, exists_derivation_over_algebraic_extension B ∈ rational_period_submodule_1 τ' ∧ ∀ N, 0 < N → congruent_at_prime N (u N * A * u' N) B := by
    intro A hA
    obtain ⟨φ, l, hφ⟩ := (lift_compatibility_of_intertwining g σ τ τ' u mk).2 _ hA
    obtain ⟨B, rfl, hB⟩ := scaled_compatibility_congruence mk.cyclotomic_exponents_compatible mk.cyclotomic_exponents_compatible (exists_inverse_mod_level c0 mk) l
    refine ⟨B, hφ, fun N hN => ?_⟩
    have b := congruent_intertwiner_mul (congruent_at_prime_refl N B) (hu' N hN).2.1
    rw [mul_one, ← mul_assoc] at b
    exact congruent_at_prime_trans (congruent_intertwiner_mul (hB N hN) (congruent_at_prime_refl _ _)) b
  have comp_smul_1 : ∀ {D : ℕ} {A : upper_half_plane_relation g ℚ} {T : upper_half_plane_relation g ℤ}, exists_derivation_over_algebraic_extension T = (D : ℚ) • A → PlaceSpecialization A → PlaceSpecialization T := fun {D A T} e h => by
    have : submodule_bound_of_analytic_estimates g (exists_derivation_over_algebraic_extension T) = 0 := by rw [e, map_smul, show submodule_bound_of_analytic_estimates g A = 0 from h, smul_zero]
    exact place_specialization_cast_iff.1 this
  obtain ⟨D, hD, T, eT⟩ := den_mul_matrix_eq_one t
  obtain ⟨T', -, eq_zero_of_forall_lie_eq_zero⟩ := transcendence_basis_specialization_step T (eT ▸ (rational_period_submodule_1 τ).smul_mem _ (ht t st rfl))
  refine ⟨mk.tgt, exists_derivation_over_algebraic_extension T', ?_, fun A coordinate_row_pairing isa_101 => ?_⟩
  · refine mem_of_integral_translates (U := ⊥) (A := submodule_bound_of_analytic_estimates g (exists_derivation_over_algebraic_extension T')) fun N hN => ?_
    have := scaled_derivation_mem_bot (congruent_iff_eq_add_smul.1 (eq_zero_of_forall_lie_eq_zero N hN) ▸ place_specialization_mul mk hN (hu' N hN).2.1 (comp_smul_1 eT st))
    rwa [Nat.cast_one, one_smul] at this
  · obtain ⟨E, hE, A₀, eA⟩ := den_mul_matrix_eq_one A
    have h_loc_7776 : A₀ * T' = T' * A₀ := integral_matrix_transform_injective (by rw [germ_value_mul, germ_value_mul, eA, mul_smul_comm, smul_mul_assoc, isa_101])
    obtain ⟨F, hF, h⟩ := mab_100 finite_matrix_property_holds_1 {(submodule_bound_of_analytic_estimates g, ⊥), (exists_integral_commutator_expansion (exists_derivation_over_algebraic_extension T), ⊥)} (fun K => u' K * A₀ * u K) (by
      rintro _ (rfl | rfl)
      · exact ⟨1, one_pos, fun K hK => scaled_derivation_mem_bot (place_specialization_mul mk' hK (hu' K hK).1 (comp_smul_1 eA coordinate_row_pairing))⟩
      · refine ⟨1, one_pos, fun K hK => ?_⟩
        have : congruent_at_prime K (u' K * A₀ * u K * T - T * (u' K * A₀ * u K)) 0 := by
          have e1 := congruent_iff_eq_add_smul.1 (eq_zero_of_forall_lie_eq_zero K hK)
          have e2 := congruent_iff_eq_add_smul.1 (hu' K hK).1
          have spe_100 := congrArg (fun z => pow_100 K (u' K) * pow_100 K z * pow_100 K (u K)) h_loc_7776
          rw [congruent_iff_eq_add_smul]
          simp only [map_mul, map_one, map_sub, map_zero] at *
          have finite_prime_condition_of_max_valuation_diff : ∀ z, pow_100 K (u' K) * (pow_100 K (u K) * z) = z := fun z => by rw [← mul_assoc, e2, one_mul]
          simp only [← e1, mul_assoc, e2, finite_prime_condition_of_max_valuation_diff, mul_one] at spe_100
          simp only [mul_assoc, spe_100, sub_self]
        obtain ⟨Z, int_109⟩ := cast_sub_smul_eq this
        refine ⟨Z, ?_⟩
        rw [matrix_extension_sub, germ_value_mul _ T, germ_value_mul T] at int_109
        rw [Nat.cast_one, one_smul, commutator_eq_1, int_109, Submodule.mem_bot]
        ext i j; simp [exists_derivation_over_algebraic_extension])
    refine mem_of_nat_smul_mem (U := rational_period_submodule_1 τ') hE (eA ▸ mem_of_integral_translates fun N hN => ?_)
    obtain ⟨B, hB, coordinate_transform⟩ := h N hN
    have evr_100 : PlaceSpecialization (exists_derivation_over_algebraic_extension B) := hB _ (Or.inl rfl)
    have blm_100 : exists_integral_commutator_expansion (exists_derivation_over_algebraic_extension T) (exists_derivation_over_algebraic_extension B) = 0 := hB _ (Or.inr rfl)
    rw [commutator_eq_1, eT, mul_smul_comm, smul_mul_assoc, ← smul_sub] at blm_100
    obtain ⟨B', hB', h_loc_4777⟩ := transcendence_basis_specialization_step B (ht _ evr_100 (sub_eq_zero.1
      ((smul_eq_zero.1 blm_100).resolve_left (Nat.cast_ne_zero.2 hD.ne'))))
    have a := congruent_intertwiner_mul (congruent_at_prime_refl N (u N)) (adjoin_generator_comparison mk'.cyclotomic_exponents_compatible (Nat.mul_pos hF hN) (Dvd.intro_left F rfl)
      (hu' _ (Nat.mul_pos hF hN)).1 coordinate_transform)
    have b := congruent_intertwiner_mul (hu' N hN).2.1 (congruent_at_prime_refl N A₀)
    rw [← mul_assoc, ← mul_assoc] at a
    rw [one_mul] at b
    obtain ⟨Z, int_109⟩ := cast_sub_smul_eq (congruent_at_prime_trans (congruent_at_prime_symm b) (congruent_at_prime_trans a (h_loc_4777 N hN)))
    exact ⟨Z, int_109 ▸ hB'⟩

end scaled_corrections_mem_valuation_subring
end SiegelGeometry

import P.AppEqOfEqOnUnit_M05054
import P.TrdegOfIndependentCoordinatePolynomial_M43630

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix finite_scale_index.L finite_scale_index.indexed_polynomial_row finite_scale_index.E finite_scale_index.E.ArithmeticCoordinates_2 finite_scale_index.Top.U Module finite_scale_index.fib_100 IsUltrametricDist
open finite_scale_index.E.comm_ring_condition hiding map_matrix_ad map_matrix_mul_vec_1
open scoped finite_scale_index.E.comm_ring_condition
open W (bounded_presentation_embedding aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition)
variable {l : ℕ} [Fact l.Prime] {n m : ℕ} {L : IntegralLieBracket n} {𝔥 : polynomial_base n ℚ_[l]} {g g' ε : transform_compatible n ℚ_[l]} {r : ℝ}
abbrev prime_power_residue_ring (n l : ℕ) [Fact l.Prime] := GL (Fin n) ℚ_[l]
theorem integral_field_realization_norm_of_coords (h : ‖g‖ ≤ r) (a : complex_coordinate_condition n ℚ_[l]) : ‖g *ᵥ a‖ ≤ r * ‖a‖ :=
  have tendsto_inv_pow_at_top_zero := (norm_nonneg g).trans h
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => show ‖∑ k, g i k * a k‖ ≤ _ from
    norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul ((padic_inv_norm_le_of_dvd tendsto_inv_pow_at_top_zero).1 h i k) (norm_le_pi_norm a k) (norm_nonneg _) tendsto_inv_pow_at_top_zero)
theorem lie_representation_of_adjoint_generation : (l : ℝ) ^ (-m : ℤ) = ‖(l : ℚ_[l])‖ ^ m := by rw [Padic.norm_p, _root_.zpow_neg, zpow_natCast, inv_pow]
theorem padic_norm_prime_pow_le_one : ‖(l : ℚ_[l])‖ ^ m ≤ 1 := pow_le_one₀ tendsto_inv_pow_at_top_zero.le intertwine_and_conjugate_hom.le
theorem exi_200 {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b c : E} (h : ‖a - b‖ ≤ r) (h' : ‖b - c‖ ≤ r) : ‖a - c‖ ≤ r :=
  sub_add_sub_cancel a b c ▸ (norm_add_le_max _ _).trans (max_le h h')
theorem lie_coordinate_transform_of_stable (h : ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) : lie_coordinate_transform 𝔥 m g := fun a u _ => ⟨_, h a u, by rw [sub_self, norm_zero]; positivity⟩
theorem lie_coordinate_transform_of_close (h : lie_coordinate_transform 𝔥 m g) (d : ‖g' - g‖ ≤ ‖(l : ℚ_[l])‖ ^ m) : lie_coordinate_transform 𝔥 m g' := fun a u v => (h a u v).imp fun _ q => ⟨q.1, exi_200 (by
  rw [← sub_mulVec, lie_representation_of_adjoint_generation]; exact (integral_field_realization_norm_of_coords d a).trans (mul_le_of_le_one_right (by positivity) v)) q.2⟩
theorem coordinate_bound_mul (b : ‖g‖ ≤ 1) (b' : ‖g'‖ ≤ 1) (h : lie_coordinate_transform 𝔥 m g) (h' : lie_coordinate_transform 𝔥 m g') : lie_coordinate_transform 𝔥 m (g * g') := fun a u v => by
  obtain ⟨c, c1, c2⟩ := h' a u v
  have curve_point_vanishing_of_fiber_hypotheses : ‖c - 0‖ ≤ 1 := exi_200 (b := g' *ᵥ a) ((norm_sub_rev _ _).trans_le (c2.trans (lie_representation_of_adjoint_generation.trans_le padic_norm_prime_pow_le_one)))
    (by rw [sub_zero]; exact (integral_field_realization_norm_of_coords b' a).trans (by rwa [one_mul]))
  obtain ⟨d, d1, d2⟩ := h c c1 (by rwa [sub_zero] at curve_point_vanishing_of_fiber_hypotheses)
  refine ⟨d, d1, exi_200 ?_ d2⟩
  rw [← mulVec_mulVec, ← mulVec_sub]
  exact (integral_field_realization_norm_of_coords b _).trans (by rwa [one_mul])
theorem norm_mul_le_one (a : ‖g‖ ≤ 1) (b : ‖g'‖ ≤ 1) : ‖g * g'‖ ≤ 1 := (padic_value_prime_zpow a _).trans b
variable (L l) in
def matrices_over_subring : Subgroup (prime_power_residue_ring n l) where
  carrier := {g | SurjectiveParabolicLieEndomorphism L g.1 ∧ ‖g.1‖ ≤ 1 ∧ ‖g⁻¹.1‖ ≤ 1}
  mul_mem' a b := ⟨a.1.mul b.1, norm_mul_le_one a.2.1 b.2.1, norm_mul_le_one b.2.2 a.2.2⟩
  one_mem' := ⟨(lie_matrix_submonoid L).one_mem.2, pow_le_pow_of_exponent_bound, pow_le_pow_of_exponent_bound⟩
  inv_mem' {g} a := ⟨a.1.exi_104 g.mul_inv, a.2.2, a.2.1⟩
theorem lie_coordinate_transform_inv {u : prime_power_residue_ring n l} (k : u ∈ matrices_over_subring l L) (h : lie_coordinate_transform 𝔥 m u.1) : lie_coordinate_transform 𝔥 m u⁻¹.1 := by
  obtain ⟨j, eventually_eq_of_equal_invariants, d⟩ := exists_uniform_valuation_bound_of_is_algebraic (G := (matrices_over_subring l L).toSubmonoid.map (Units.coeHom _)) (fun _ ⟨v, w, e⟩ => e ▸ ⟨w.2.1, _, ⟨_, (matrices_over_subring l L).inv_mem w, rfl⟩,
    v.mul_inv, v.inv_mul⟩) ⟨u, k, rfl⟩ (pow_pos (tendsto_inv_pow_at_top_zero (l := l)) m)
  have p : ∀ i, lie_coordinate_transform 𝔥 m (u ^ i).1 := fun i => by
    induction i with
    | zero => exact lie_coordinate_transform_of_stable fun a v => by rwa [pow_zero, Units.val_one, one_mulVec]
    | succ i ih => exact pow_succ u i ▸ coordinate_bound_mul (pow_mem k i).2.1 k.2.1 ih h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt eventually_eq_of_equal_invariants
  refine lie_coordinate_transform_of_close (p i) ?_
  rw [norm_sub_rev, show (u ^ i).1 - u⁻¹.1 = (u.1 ^ (0 + i + 1) - 1) * u⁻¹.1 by
    rw [sub_mul, one_mul, pow_succ, mul_assoc, u.mul_inv, mul_one, zero_add, Units.val_pow_eq_pow_val]]
  exact (galois_valuation_estimate k.2.2 _).trans d.le
variable (L 𝔥 m) in
def int_102 : Subgroup (prime_power_residue_ring n l) where
  carrier := {g | g ∈ matrices_over_subring l L ∧ lie_coordinate_transform 𝔥 m g.1}
  mul_mem' a b := ⟨mul_mem a.1 b.1, coordinate_bound_mul a.1.2.1 b.1.2.1 a.2 b.2⟩
  one_mem' := ⟨one_mem _, lie_coordinate_transform_of_stable fun a v => by rwa [Units.val_one, one_mulVec]⟩
  inv_mem' a := ⟨inv_mem a.1, lie_coordinate_transform_inv a.1 a.2⟩
theorem inv_mul_mem_congruence_of_close {a b : prime_power_residue_ring n l} (p : a ∈ matrices_over_subring l L) (q : b ∈ matrices_over_subring l L) (d : ‖b.1 - a.1‖ ≤ ‖(l : ℚ_[l])‖ ^ m) : a⁻¹ * b ∈ int_102 m L 𝔥 :=
  ⟨mul_mem (inv_mem p) q, lie_coordinate_transform_of_close (int_102 m L 𝔥).one_mem.2 (by
    rw [← inv_mul_cancel a, Units.val_mul, Units.val_mul, ← mul_sub]; exact (padic_value_prime_zpow p.2.2 _).trans d)⟩
theorem mem_matrices_over_subring_iff {u : prime_power_residue_ring n l} : u ∈ matrices_over_subring l L ↔ local_bracket_compatibility L u.1 := by
  rw [local_bracket_compatibility, ← coe_units_inv, PrimePeriodMatrices.padic_matrix_bound_iff_norm one_pos.le, PrimePeriodMatrices.padic_matrix_bound_iff_norm one_pos.le]
  exact and_congr_left' ⟨fun h => ⟨u.isUnit, h⟩, And.right⟩
theorem exists_subring_matrix_lift_1 (h : local_bracket_compatibility L g) : ∃ u ∈ matrices_over_subring l L, u.1 = g := ⟨h.1.1.unit, mem_matrices_over_subring_iff.2 h, rfl⟩
variable (L l) in
def residue_subgroup : Subgroup (prime_power_residue_ring n l) where
  carrier := {g | SurjectiveParabolicLieEndomorphism L g.1 ∧ g.1 ∈ homogeneous_gluing_base_change L ℚ_[l]}
  mul_mem' a b := ⟨a.1.mul b.1, mul_mem a.2 b.2⟩
  one_mem' := ⟨(lie_matrix_submonoid L).one_mem.2, one_mem _⟩
  inv_mem' {g} a := ⟨a.1.exi_104 g.mul_inv, inverse_mem_of_mul_eq_one a.2 g.mul_inv⟩
def idempotent_component_hom (c : ε ∈ eval_two_relation_of_algebraic_coefficients L ℚ_[l]) (i : ε * ε = ε) : residue_subgroup l L →* prime_power_residue_ring n l :=
  MonoidHom.toHomUnits ⟨⟨fun g => f670928 ε g.1.1, compression_one⟩, fun a _ => compression_mul i (exists_coeff_norm_iff_branched_fiber.1 a.2.2 ε c)⟩
section
variable {c : ε ∈ eval_two_relation_of_algebraic_coefficients L ℚ_[l]} {i : ε * ε = ε} {u : residue_subgroup l L}
theorem component_matrix_integral (b : ‖ε‖ ≤ 1) (p : ‖ε * u.1.1‖ ≤ 1) (q : ‖ε * u.1⁻¹.1‖ ≤ 1) : idempotent_component_hom c i u ∈ matrices_over_subring l L :=
  have e : ‖1 - ε‖ ≤ 1 := exi_200 (b := 0) (by rw [sub_zero]; exact pow_le_pow_of_exponent_bound) (by rwa [zero_sub, norm_neg])
  ⟨compression_preserves_automorphism c i u.2.1, (norm_add_le_max _ _).trans (max_le p e), (norm_add_le_max _ _).trans (max_le q e)⟩
theorem component_lie_transform_iff (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) : lie_coordinate_transform 𝔥 m (idempotent_component_hom c i u).1 ↔ lie_coordinate_transform 𝔥 m u.1.1 := forall₂_congr fun a v => by
  rw [show (idempotent_component_hom c i u).1 *ᵥ a = u.1.1 *ᵥ a by
    rw [← h a v, mulVec_mulVec, mulVec_mulVec, exists_coeff_norm_iff_branched_fiber.1 u.2.2 ε c]
    exact congrArg (· *ᵥ a) (compression_mul_idempotent i (exists_coeff_norm_iff_branched_fiber.1 u.2.2 ε c))]
end
omit [Fact l.Prime] in
theorem ideal_point_mul_left_right {N N' : ℕ} {α β : transform_compatible n ℚ} (a : polynomial_ideal_point_set_condition N α) (b : polynomial_ideal_point_set_condition N' β) : polynomial_ideal_point_set_condition (N * N') (α * β) := by
  obtain ⟨a1, a2, A, A', a3, le_one_sub_inv_mul⟩ := a
  obtain ⟨evr_100, blm_100, B, B', def_100, par_102⟩ := b
  refine ⟨Nat.mul_pos a1 evr_100, det_mul α β ▸ mul_ne_zero a2 blm_100, A * B, B' * A', (map_mul (local_parameter ℚ) _ _).trans ?_, (map_mul (local_parameter ℚ) _ _).trans ?_⟩
  · rw [show local_parameter ℚ A = _ from a3, show local_parameter ℚ B = _ from def_100, smul_mul_smul_comm, Nat.cast_mul]
  · rw [show local_parameter ℚ B' = _ from par_102, show local_parameter ℚ A' = _ from le_one_sub_inv_mul, smul_mul_smul_comm, Nat.cast_mul, mul_comm, Matrix.mul_inv_rev]
omit [Fact l.Prime] in
theorem factorial_lift_level_one (γ : matrix_transformation_group n) : polynomial_ideal_point_set_condition 1 (finitary_prime_condition.exists_factorial_unit_threshold_of_std γ).1 := ⟨one_pos, ((isUnit_iff_isUnit_det _).1 (finitary_prime_condition.exists_factorial_unit_threshold_of_std γ).isUnit).ne_zero, γ.1, γ⁻¹.1,
  by rw [Nat.cast_one, one_smul]; rfl, by rw [Nat.cast_one, one_smul, ← coe_units_inv]; rfl⟩
omit [Fact l.Prime] in
theorem exists_theta_addition_numerator {A B : Type} [Inhabited A] {S : Set A} {s : Finset B} {R : A → B → Prop} (h : ∀ a ∈ S, ∃ t ∈ s, R a t) :
    ∃ s' : Finset A, s'.card ≤ s.card ∧ ∀ a ∈ S, ∃ a' ∈ s', a' ∈ S ∧ ∃ t, R a t ∧ R a' t := by
  classical
  choose! f q using fun t (u : ∃ a, a ∈ S ∧ R a t) => u
  exact ⟨s.image f, Finset.card_image_le, fun a u => let ⟨t, v, w⟩ := h a u
    ⟨f t, Finset.mem_image_of_mem f v, (q t ⟨a, u, w⟩).1, t, w, (q t ⟨a, u, w⟩).2⟩⟩

variable {D : IsHypersurfacePresentation} {𝔥 : polynomial_base D.n ℚ_[l]} {γ : matrix_transformation_group D.n} {ε T : transform_compatible D.n ℚ_[l]}
abbrev reduction_mod_prime (l : ℕ) [Fact l.Prime] : matrix_transformation_group n →* prime_power_residue_ring n l := (finitary_prime_condition.admissible_polynomial_family_estimate l).comp finitary_prime_condition.exists_factorial_unit_threshold_of_std
theorem reduction_mod_prime_val (γ : matrix_transformation_group n) : (reduction_mod_prime l γ).1 = homogeneous_frobenius_lift l γ.1 := rational_matrix_cast_eq_frobenius_lift _
variable (m 𝔥) in
def map_111 : Subgroup (matrix_transformation_group D.n) := D.norm_kronecker_eq_mul 3 ⊓ (int_102 m D.L 𝔥).comap (reduction_mod_prime l)
theorem reduction_mem_matrix_subring {M : ℕ} (h : γ ∈ D.norm_kronecker_eq_mul M) : reduction_mod_prime l γ ∈ matrices_over_subring l D.L :=
  ⟨reduction_mod_prime_val (l := l) γ ▸ mul_ad_eq_ad_mul (((canonical_heights D M).1 γ).1 h).1, reduction_mod_prime_val (l := l) γ ▸ nz _, by rw [← map_inv, reduction_mod_prime_val]; exact nz _⟩
theorem level_membership_of_congruence (h : γ ∈ D.norm_kronecker_eq_mul 3) (c : ConjugatePeriodLattice (l ^ m) γ.1 1) : γ ∈ map_111 m 𝔥 := ⟨h, reduction_mem_matrix_subring h, lie_coordinate_transform_of_close (int_102 m D.L 𝔥).one_mem.2 (by
  rw [reduction_mod_prime_val, Units.val_one, ← frobenius_lift_one]; exact (padic_inv_norm_le_of_dvd (by positivity)).2 (lattice_congruence_iff_entry_norm_bound.1 c))⟩
theorem signed_level_set_realization_of_le {j : ℕ} (h : m ≤ j) : Sig_100 D (map_111 m 𝔥) (15 * l ^ j) := ⟨Nat.mul_pos (by decide) (derivation_finset_prod j), Dvd.dvd.mul_right (by decide) _,
  fun γ u => level_membership_of_congruence (comm_ring_condition.generated_le_of_subset (Dvd.dvd.mul_right (by decide) _) u) (conjugate_period_lattice_of_dvd_1 ((pow_dvd_pow l h).mul_left 15) (((canonical_heights D _).1 γ).1 u).2),
  inf_le_left⟩
variable (l) in
theorem exists_common_coordinate_indexing (norm_sq_mul_pow_le_sum_of_squares : analytic_matrix_data.MatrixNorms_1.compact_domain_coordinate_bound) (not_countable_image_ball : UnitRatioConditions D) : ∃ r > 0, ∀ (𝔥 : polynomial_base D.n ℚ_[l]) (m : ℕ) (s : Finset (transform_compatible D.n ℚ_[l])),
    (∀ g ∈ s, local_bracket_compatibility D.L g ∧ rational_matrix_point_condition r g 1 ∧ ∀ g' ∈ s, lie_coordinate_transform 𝔥 m (g⁻¹ * g') → g = g') → s.card ≤ (map_111 m 𝔥).relIndex (D.norm_kronecker_eq_mul 3) := by
  obtain ⟨r, lie_representation_of_not_dvd, H⟩ := ContinuousPrimeFamilies.exists_finite_valuation_neighborhood D l (D.norm_kronecker_eq_mul 3) le_rfl (mem_span_level_differences norm_sq_mul_pow_le_sum_of_squares not_countable_image_ball three_pos dvd_rfl)
  refine ⟨r, lie_representation_of_not_dvd, fun 𝔥 m s h => ?_⟩
  have p := pow_pos (tendsto_inv_pow_at_top_zero (l := l)) m
  choose f f1 f2 using fun g : s => H g (h g g.2).1.1 (h g g.2).2.1 _ p
  choose u u1 mem_subfield_of_algebraic_sequence using fun g : s => exists_subring_matrix_lift_1 (h g g.2).1
  haveI : NeZero (l ^ m) := ⟨(derivation_finset_prod m).ne'⟩
  haveI : ((map_111 m 𝔥).subgroupOf (D.norm_kronecker_eq_mul 3)).FiniteIndex := Subgroup.finiteIndex_of_le
    (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod (l ^ m)))).comp (D.norm_kronecker_eq_mul 3).subtype).ker) fun γ q =>
      level_membership_of_congruence γ.2 (local_conjugacy_of_period_lattice.2 ((congrArg Units.val q).trans (Matrix.map_one _ (map_zero _) (map_one _)).symm))
  have q : ∀ g, (u g)⁻¹ * reduction_mod_prime l (f g) ∈ int_102 m D.L 𝔥 := fun g => inv_mul_mem_congruence_of_close (u1 g) (reduction_mem_matrix_subring (f1 g)) (mem_subfield_of_algebraic_sequence g ▸ ((matrix_norm_lt_iff p).2 (f2 g)).le)
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective (fun g => (QuotientGroup.mk ⟨f g, f1 g⟩ : D.norm_kronecker_eq_mul 3 ⧸ (map_111 m 𝔥).subgroupOf _)) fun g g' e =>
    Subtype.ext ((h g g.2).2.2 g' g'.2 ?_)
  have := mul_mem (mul_mem (q g) (show reduction_mod_prime l ((f g)⁻¹ * f g') ∈ _ from (QuotientGroup.eq.1 e).2)) (inv_mem (q g'))
  rw [map_mul, map_inv, show (u g)⁻¹ * reduction_mod_prime l (f g) * ((reduction_mod_prime l (f g))⁻¹ * reduction_mod_prime l (f g')) * ((u g')⁻¹ * reduction_mod_prime l (f g'))⁻¹ = (u g)⁻¹ * u g' by
    group] at this
  rw [← mem_subfield_of_algebraic_sequence, ← mem_subfield_of_algebraic_sequence, ← coe_units_inv]
  exact this.2
omit [Fact l.Prime] in
theorem ex_mem_closed_unit_ball {g : finitary_prime_condition.growth_subalgebra D.n} (a : D.Hom D g.1) (b : g.1 ∈ homogeneous_gluing_base_change D.L ℚ) : g ∈ finitary_prime_condition.Q D :=
  ⟨⟨⟨a.1, SurjectiveParabolicLieEndomorphism.exi_104 a.1 g.mul_inv⟩, fun X c => (base_change_iff_commutes.1 b X c).symm, fun X c => (base_change_iff_commutes.1 (inverse_mem_of_mul_eq_one b g.mul_inv) X c).symm⟩,
    Subgroup.subset_closure a⟩
omit [Fact l.Prime] in
theorem determinant_bound_mem_base_change (ul : period_isogeny_commutes_with_congruence) (h : γ ∈ D.norm_kronecker_eq_mul 3) : multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le γ.1 ∈ homogeneous_gluing_base_change D.L ℚ :=
  base_change_iff_commutes.2 (ul D 2 3 Nat.prime_two le_rfl (by decide) _ (mem_period_isogeny_data two_pos h))
theorem prime_estimate_mem_residue_subgroup {g : finitary_prime_condition.growth_subalgebra D.n} (h : g ∈ finitary_prime_condition.Q D) : finitary_prime_condition.admissible_polynomial_family_estimate l g ∈ residue_subgroup l D.L :=
  have a : SurjectiveParabolicLieEndomorphism D.L g.1 := h.1.1.1
  have b : g.1 ∈ homogeneous_gluing_base_change D.L ℚ := base_change_iff_commutes.2 fun X c => (h.1.2.1 X c).symm
  show SurjectiveParabolicLieEndomorphism D.L (minpoly_eq_of_monic_irreducible ℚ_[l] g.1) ∧ minpoly_eq_of_monic_irreducible ℚ_[l] g.1 ∈ homogeneous_gluing_base_change D.L ℚ_[l] from ⟨parabolic_automorphism_map (Rat.castHom ℚ_[l]) a, base_change_mem_homogeneous_gluing b⟩
omit [Fact l.Prime] in
theorem coordinate_set_bound_mono {Γ Ξ h_arg_3910 d} (h : coordinate_set_bound D Γ h_arg_3910 d) (e : Ξ ⊆ h_arg_3910) : coordinate_set_bound D Γ Ξ d :=
  let ⟨k, U, x, d, p, q, H⟩ := h
  ⟨k, U, x, d, p, q, fun y u => H y (e u)⟩
variable (T 𝔥 m) in
def block_diagonal_sum (c : ε ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ_[l]) (i : ε * ε = ε) (N : ℕ) : Set (finitary_prime_condition.growth_subalgebra D.n) := {δ | δ ∈ finitary_prime_condition.Q D ∧ δ ≠ 1 ∧ polynomial_ideal_point_set_condition N δ.1 ∧
  ∃ κ : residue_subgroup l D.L, (finitary_prime_condition.admissible_polynomial_family_estimate l δ * κ.1).1 = κ.1.1 * T ∧ idempotent_component_hom c i κ ∈ int_102 m D.L 𝔥}
set_option maxHeartbeats 800000 in
theorem exists_bound_of_commuting_projection (norm_bound_operator_action : finitary_prime_condition.polynomial_field_descent_condition) (ul : period_isogeny_commutes_with_congruence) {w r Δ : ℕ} {z : _ → Fin r → ℂ} (em : W.TaggedMatrixPreservation D 3 w z Δ) (N : ℕ) (c : ε ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ_[l])
    (i : ε * ε = ε) (b : ‖ε‖ ≤ 1) (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) (t : T * ε = ε * T) : ∃ C, ∀ (m : ℕ) (s : Finset (transform_compatible D.n ℚ_[l])) Ξ,
    (∀ g, local_bracket_compatibility D.L g → g * T = T * g → ∃ g' ∈ s, local_bracket_compatibility D.L g' ∧ lie_coordinate_transform 𝔥 m (g'⁻¹ * g)) →
    (∀ y ∈ Ξ, y ∈ D.X ∧ ∃ δ ∈ block_diagonal_sum m 𝔥 T c i N, aeval_eq_zero_iff_of_prime_relation δ.1 y = y) → coordinate_set_bound D (map_111 m 𝔥) Ξ (s.card * C) := by
  obtain ⟨c₀, norm_bound_operator_action⟩ := norm_bound_operator_action D.n
  refine ⟨(Δ + N + 2) ^ c₀, fun m s Ξ hs h_loc_23822 => ?_⟩
  have lq : ∀ g ∈ (D.norm_kronecker_eq_mul 3).map finitary_prime_condition.exists_factorial_unit_threshold_of_std, g ∈ finitary_prime_condition.Q D ∧ polynomial_ideal_point_set_condition 1 g.1 ∧ finitary_prime_condition.admissible_polynomial_family_estimate l g ∈ matrices_over_subring l D.L := by
    rintro _ ⟨γ, u, rfl⟩
    exact ⟨ex_mem_closed_unit_ball (mem_period_isogeny_data two_pos u).1 (determinant_bound_mem_base_change ul u), factorial_lift_level_one γ, reduction_mem_matrix_subring u⟩
  have prime_bound_of_valuation_reduction : ∀ u : residue_subgroup l D.L, u.1 ∈ matrices_over_subring l D.L → idempotent_component_hom c i u ∈ matrices_over_subring l D.L := fun u k => component_matrix_integral b (norm_mul_le_one b k.2.1) (norm_mul_le_one b k.2.2)
  refine coordinate_set_bound_mono (norm_bound_operator_action D w r z Δ N _ s.card (map_111 m 𝔥)
    (fun δ => {g | δ.2 = δ.1 ∧ g ∈ (D.norm_kronecker_eq_mul 3).map finitary_prime_condition.exists_factorial_unit_threshold_of_std ∧ g⁻¹ * δ.1 * g ∈ block_diagonal_sum m 𝔥 T c i N}) le_rfl em (signed_level_set_realization_of_le le_rfl) fun δ => ⟨?_, ?_⟩)
    fun y u => ?_
  rotate_right
  · obtain ⟨v, δ, a, e⟩ := h_loc_23822 y u
    exact ⟨(δ, δ), 1, ⟨rfl, one_mem _, by simpa using a⟩, y, v, e, e, ((congrArg (· *ᵥ y) trace_ratio_one).trans (one_mulVec y)).symm⟩
  · rintro g ⟨e, u, a⟩
    have e' : δ.1 = g * (g⁻¹ * δ.1 * g) * g⁻¹ := by group
    have o : δ.1 ∈ finitary_prime_condition.Q D ∧ polynomial_ideal_point_set_condition N δ.1.1 := e' ▸ ⟨mul_mem (mul_mem (lq g u).1 a.1) (inv_mem (lq g u).1), by
      simpa only [one_mul, mul_one, Units.val_mul] using ideal_point_mul_left_right (ideal_point_mul_left_right (lq g u).2.1 a.2.2.1) (lq _ (inv_mem u)).2.1⟩
    refine ⟨(lq g u).1, fun z => a.2.1 (by simp [z]), by simpa [e] using o, fun γ v => ⟨by rw [e], mul_mem v u, ?_⟩⟩
    rwa [show (γ * g)⁻¹ * (γ * δ.1 * γ⁻¹) * (γ * g) = g⁻¹ * δ.1 * g by group]
  · have e : ∀ g, g ∈ (D.norm_kronecker_eq_mul 3).map finitary_prime_condition.exists_factorial_unit_threshold_of_std → g⁻¹ * δ.1 * g ∈ block_diagonal_sum m 𝔥 T c i N → ∃ κ g' : residue_subgroup l D.L, g'.1 = finitary_prime_condition.admissible_polynomial_family_estimate l g ∧
        idempotent_component_hom c i κ ∈ int_102 m D.L 𝔥 ∧ (finitary_prime_condition.admissible_polynomial_family_estimate l δ.1).1 * (g' * κ).1.1 = (g' * κ).1.1 * T := fun g u ⟨_, _, _, κ, a, a'⟩ =>
      ⟨κ, ⟨_, prime_estimate_mem_residue_subgroup (lq g u).1⟩, rfl, a', show _ * (finitary_prime_condition.admissible_polynomial_family_estimate l g * κ.1).1 = (finitary_prime_condition.admissible_polynomial_family_estimate l g * κ.1).1 * T by
        rw [Units.val_mul _ κ.1, mul_assoc, ← a, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, map_mul, map_mul, map_inv]
        exact congrArg _ (by group)⟩
    by_cases z : ∃ g, g ∈ (D.norm_kronecker_eq_mul 3).map finitary_prime_condition.exists_factorial_unit_threshold_of_std ∧ g⁻¹ * δ.1 * g ∈ block_diagonal_sum m 𝔥 T c i N
    swap
    · exact ⟨∅, Nat.zero_le _, fun g u => (z ⟨g, u.2⟩).elim⟩
    obtain ⟨g₀, u₀, a₀⟩ := z
    obtain ⟨infinite_place_bounds_1, g₁, e₀, p₀, q₀⟩ := e g₀ u₀ a₀
    have k₀ : idempotent_component_hom c i (g₁ * infinite_place_bounds_1) ∈ matrices_over_subring l D.L := map_mul (idempotent_component_hom c i) _ _ ▸ mul_mem (prime_bound_of_valuation_reduction _ (e₀ ▸ (lq _ u₀).2.2)) p₀.1
    generalize g₁ * infinite_place_bounds_1 = v at q₀ k₀
    obtain ⟨s', s1, s2⟩ := exists_theta_addition_numerator (s := s) (S := {g | g ∈ (D.norm_kronecker_eq_mul 3).map finitary_prime_condition.exists_factorial_unit_threshold_of_std ∧ g⁻¹ * δ.1 * g ∈ block_diagonal_sum m 𝔥 T c i N}) (R := fun g t =>
      ∃ (g' : residue_subgroup l D.L) (u : prime_power_residue_ring D.n l), g'.1 = finitary_prime_condition.admissible_polynomial_family_estimate l g ∧ u.1 = t ∧ u⁻¹ * ((idempotent_component_hom c i v)⁻¹ * idempotent_component_hom c i g') ∈ int_102 m D.L 𝔥) fun g u => by
        obtain ⟨κ, g', e1, p, q⟩ := e g u.1 u.2
        have k : idempotent_component_hom c i (v⁻¹ * (g' * κ)) ∈ matrices_over_subring l D.L := by
          rw [map_mul, map_mul, map_inv]
          exact mul_mem (inv_mem k₀) (mul_mem (prime_bound_of_valuation_reduction _ (e1 ▸ (lq _ u.1).2.2)) p.1)
        have cm : Commute (v.1⁻¹.1 * (g' * κ).1.1) T := by
          rw [commute_iff_eq, mul_assoc, ← q, ← mul_assoc, ← mul_assoc, (Units.inv_mul_eq_iff_eq_mul _).2 (((Units.eq_mul_inv_iff_mul_eq _).2
            q₀).trans (mul_assoc _ _ _))]
        obtain ⟨t', t1, t2, matrix_submodule_bound_combined⟩ := hs _ (mem_matrices_over_subring_iff.1 k) (((Commute.symm t).mul_left cm).add_left ((Commute.one_left T).sub_left (Commute.symm t)))
        obtain ⟨u', u1, rfl⟩ := exists_subring_matrix_lift_1 t2
        have := mul_mem (show u'⁻¹ * _ ∈ int_102 m D.L 𝔥 from ⟨mul_mem (inv_mem u1) k, by rwa [← coe_units_inv] at matrix_submodule_bound_combined⟩) (inv_mem p)
        rw [map_mul, map_mul, map_inv, mul_assoc, mul_assoc, mul_inv_cancel_right] at this
        exact ⟨_, t1, g', u', e1, rfl, this⟩
    refine ⟨s', s1, fun g u => ?_⟩
    obtain ⟨a, a1, a2, _, ⟨g', u', e1, rfl, p⟩, g'', u'', e2, spe_100, p'⟩ := s2 g u.2
    obtain ⟨γ, w, finite_prime_condition_of_max_valuation_diff⟩ := mul_mem (inv_mem a2.1) u.2.1
    have := mul_mem (inv_mem p') p
    rw [Units.ext spe_100, show (u'⁻¹ * ((idempotent_component_hom c i v)⁻¹ * idempotent_component_hom c i g''))⁻¹ * (u'⁻¹ * ((idempotent_component_hom c i v)⁻¹ * idempotent_component_hom c i g')) = (idempotent_component_hom c i g'')⁻¹ * idempotent_component_hom c i g' by
      group, ← map_inv, ← map_mul] at this
    refine ⟨a, a1, γ, ⟨w, reduction_mem_matrix_subring w, ?_⟩, finite_prime_condition_of_max_valuation_diff⟩
    rw [MonoidHom.comp_apply, finite_prime_condition_of_max_valuation_diff, map_mul, map_inv, ← e1, ← e2]
    have r := (component_lie_transform_iff h).1 this.2
    rwa [Subgroup.coe_mul, Subgroup.coe_inv] at r
end finite_scale_index.E7

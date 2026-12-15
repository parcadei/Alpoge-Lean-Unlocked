import P.TrdegOfIndependentCoordinatePolynomial_M87648
import P.EventualLinearChangeHeightCriterion_M46262

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.ArithmeticMatrixTheory
open Matrix SiegelGeometry.weighted_degree_sequence_condition NumberField IsDedekindDomain WithZero
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100 GeneratedFunctionAlgebra)
variable {g : ℕ}

lemma transformation_condition_of_mem (h : F.zilber_pink_height_bound_13) : ProductFieldAutomorphism := fun L c => (h L c).1

lemma determinant_product_equations_add (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, ex, ex, mul_add, Complex.exp_add]
lemma quadratic_exp_invariant_int_shift (n : ℤ) (a : ℂ) : ex (n * a) = ex a ^ n := by
  rw [ex, ex, ← Complex.exp_int_mul]; congr 1; ring
lemma ex_one_div_is_primitive_root {n : ℕ} (h : n ≠ 0) : IsPrimitiveRoot (ex (1 / n)) n := by
  have := Complex.isPrimitiveRoot_exp n h
  rw [ex]; convert this using 2; ring
lemma phase_eq_ex_pow {l : ℕ} (h : l ≠ 0) (n : ℤ) : not_mem_of_residue_relations (2 * l) (32 * l * n) = ex (1 / l) ^ n := by
  rw [← quadratic_exp_invariant_int_shift, not_mem_of_residue_relations]; congr 1
  have : (l : ℂ) ≠ 0 := by exact_mod_cast h
  push_cast; field_simp; ring
lemma hypersurface_equation_bound {l : ℕ} (h : l ≠ 0) : satisfies_hypersurface_equations l (not_mem_of_residue_relations (2 * l)) := fun n e => by
  rw [phase_eq_ex_pow h] at e
  exact ((ex_one_div_is_primitive_root h).zpow_eq_one_iff_dvd n).1 e
lemma scaled_theta_vanishes_on_lifts (H : valuative_matrix_condition_2) {l : ℕ} (h : l ≠ 0) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) {s : ℂ} (hs : s ≠ 0) :
    DerivationEmbeddingInvariance (2 * l) (not_mem_of_residue_relations (2 * l)) (fun x => s * theta_coefficient_1 (2 * l) τ x) ∧ vanishes_on_lifts (2 * l) (fun x => s * theta_coefficient_1 (2 * l) τ x) := by
  have := H g (2 * l) (by omega) τ hτ
  rw [show ((2 * l : ℕ) : ℤ) = 2 * l by push_cast; rfl] at this
  exact ⟨rational_witness_smul this.1 s, fun a => (this.2 a).imp fun m hm => mul_ne_zero hs hm⟩
lemma doubled_coordinates_vanish (H : valuative_matrix_condition_2) {M l : ℕ} (h : l ≠ 0) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) {c₀ : FiniteRelationWitnesses g M} (hs : number_field_evaluation_estimate M τ c₀ ≠ 0) :
    DerivationEmbeddingInvariance (2 * l) (not_mem_of_residue_relations (2 * l)) (bounded_doubled_coordinates l c₀ τ) ∧ vanishes_on_lifts (2 * l) (bounded_doubled_coordinates l c₀ τ) := by
  have e : bounded_doubled_coordinates l c₀ τ = fun x => (number_field_evaluation_estimate M τ c₀)⁻¹ * theta_coefficient_1 (2 * l) τ x := by
    ext x; rw [bounded_doubled_coordinates, div_eq_inv_mul]
  rw [e]; exact scaled_theta_vanishes_on_lifts H h hτ (inv_ne_zero hs)
lemma valuation_eq_one_of_mul {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {a b : F}
    (ha : v a ≤ 1) (hb : v b ≤ 1) (h : v (a * b) = 1) : v a = 1 ∧ v b = 1 := by
  rw [map_mul] at h
  exact ⟨le_antisymm ha (h ▸ mul_le_of_le_one_right' hb), le_antisymm hb (h ▸ mul_le_of_le_one_left' ha)⟩
lemma congruent_at_prime_mul {l : ℕ} (hl : Odd l) {A B : upper_half_plane_relation g ℤ} (hA : congruent_at_prime 32 A 1) (hB : congruent_at_prime 32 B 1) (h : congruent_at_prime l A B) :
    congruent_at_prime (32 * l) A B := fun i j => by
  obtain ⟨k, hk⟩ := hl
  have c2 : IsCoprime (l : ℤ) 2 := ⟨1, -k, by rw [hk]; push_cast; ring⟩
  have h_loc_6072 : IsCoprime (l : ℤ) 32 := by simpa using c2.pow_right (n := 5)
  have := dvd_sub (hA i j) (hB i j)
  simp only [Matrix.sub_apply, sub_sub_sub_cancel_right] at this
  push_cast
  exact h_loc_6072.symm.mul_dvd this (h i j)

theorem homogeneous_relation_of_graded_vanishing (H : valuative_matrix_condition_2) : theta_congruence_up_to_sign := by
  intro g l hl ho τ hτ s κ O a b h2 hκ G ha hb _ _ e
  have s0 : s ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := (G 0).2
    simp at hm
  obtain ⟨S, N⟩ := scaled_theta_vanishes_on_lifts H hl.ne_zero hτ s0
  obtain ⟨v2, eigenvalue_valuation_eq_of_integral_left_mul⟩ := valuation_eq_one_of_mul O.valuation (by simpa using valuation_nat_cast_eq_one_of_base_mem O.valuation 2) (valuation_nat_cast_eq_one_of_base_mem O.valuation l) h2
  have k : ∀ {A B : upper_half_plane_relation g ℤ}, congruent_at_prime 32 A 1 → congruent_at_prime 32 B 1 →
      (∀ x, O.valuation (s * theta_coefficient_1 (2 * l) τ (A *ᵥ x) - κ * (s * theta_coefficient_1 (2 * l) τ (B *ᵥ x))) < 1) → congruent_at_prime (32 * l) A B :=
    fun hA hB e => congruent_at_prime_mul ho hA hB (theta_congruence_of_odd_level O.valuation l ho S N v2 eigenvalue_valuation_eq_of_integral_left_mul (hypersurface_equation_bound hl.ne_zero) G hA hB hκ.le e)
  have n : ∀ (A : upper_half_plane_relation g ℤ) x, s * theta_coefficient_1 (2 * l) τ (-A *ᵥ x) = s * theta_coefficient_1 (2 * l) τ (A *ᵥ x) := fun A x => by
    rw [neg_mulVec]; exact S.even _
  rcases ha with hA | hA <;> rcases hb with hB | hB
  · exact .inl (k hA hB e)
  · exact .inr (k hA (congruent_at_prime_neg hB) fun x => by rw [n]; exact e x)
  · exact .inr (congruent_neg_left_to_right (k (congruent_at_prime_neg hA) hB fun x => by rw [n]; exact e x))
  · exact .inl (by simpa using congruent_neg_left_to_right (k (congruent_at_prime_neg hA) (congruent_at_prime_neg hB) fun x => by rw [n, n]; exact e x))

lemma exists_nat_valuation_lt_one {L : Type} [Field L] [CharZero L] (O : ValuationSubring L) {a : L} (ha : IsAlgebraic ℚ a) (a0 : a ≠ 0)
    (h : O.valuation a < 1) : ∃ p : ℕ, p ≠ 0 ∧ O.valuation (p : L) < 1 := by
  obtain ⟨n, n0, hn⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 ha.inv).exists_integral_multiple
  refine ⟨n.natAbs, Int.natAbs_ne_zero.2 n0, ?_⟩
  have := (O.valuation_le_one_iff _).2 (is_integral_div_pow_of_chart O hn)
  have e : O.valuation ((n.natAbs : ℕ) : L) = O.valuation (n • a⁻¹) * O.valuation a := by
    rw [← map_mul, zsmul_eq_mul, inv_mul_cancel_right₀ a0, ← Int.cast_natCast]
    rcases Int.natAbs_eq n with e | e
    · rw [← e]
    · rw [← Valuation.map_neg, ← Int.cast_neg, ← e]
  rw [e]
  exact (mul_le_of_le_one_left' this).trans_lt h

theorem affine_relation_arithmetic_action (A : F.zilber_pink_height_bound_13) : polynomial_arithmetic_valuation_condition := by
  intro k _ O O' σ h hσ
  by_cases c : ∃ p : ℕ, p ≠ 0 ∧ O.valuation (p : ℂ) < 1
  · obtain ⟨p, p0, hp⟩ := c
    obtain ⟨ρ, h1, h2⟩ := trdeg_of_independent_coordinate_polynomials k (transformation_condition_of_mem A) O O' p0 hp h
    refine ⟨(ρ.symm.trans σ).trans ρ, fun a ha hO => ?_, fun a ha hs => ?_⟩
    · have hb := equivariant_orbit_linear_map ρ.symm.toRingHom ha
      have := hσ _ hb ((h2 _ hb).2 (by simpa using hO))
      have hc := (equivariant_orbit_linear_map σ.toRingHom hb).sub hb
      rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
      have e : (ρ.symm.trans σ).trans ρ a - a = ρ (σ (ρ.symm a) - ρ.symm a) := by simp
      rw [e, ← map_inv₀, map_eq_zero]
      exact this.imp id fun n m => n ((h2 _ hc.inv).2 m)
    · have : ρ.symm a = a := ρ.symm_apply_eq.2 (h1 a ha).symm
      simp only [RingEquiv.trans_apply, this, h1 _ hs]
  · refine ⟨RingEquiv.refl ℂ, fun a _ _ => by simp, fun a ha _ => ?_⟩
    have al := is_algebraic_of_mem_1 k ha
    have m : a ∈ O := by
      by_contra n
      have a0 : a ≠ 0 := by rintro rfl; exact n O.zero_mem
      exact c (exists_nat_valuation_lt_one O al.inv (inv_ne_zero a0) (O.inv_mem_nonunits_iff.2 (.inr n)))
    by_contra n
    exact c (exists_nat_valuation_lt_one O ((equivariant_orbit_linear_map σ.toRingHom al).sub al) (sub_ne_zero.2 fun e => n e.symm) (hσ a al m))

lemma exists_valuation_subring_comap {K L : Type} [Field K] [Field L] (f : K →+* L) (w : ValuationSubring K) :
    ∃ O : ValuationSubring L, O.comap f = w := by
  obtain ⟨O, h, hl⟩ := IsLocalRing.exists_factor_valuationRing (f.comp w.subtype)
  refine ⟨O, le_antisymm (fun x hx => ?_) fun x hx => h ⟨x, hx⟩⟩
  by_contra n
  have x0 : x ≠ 0 := by rintro rfl; exact n w.zero_mem
  have i := (w.mem_or_inv_mem x).resolve_left n
  have : IsUnit (⟨x⁻¹, i⟩ : w) := hl.1 _ (IsUnit.of_mul_eq_one ⟨f x, hx⟩ (Subtype.ext (by
    change f x⁻¹ * f x = 1
    rw [← map_mul, inv_mul_cancel₀ x0, map_one])))
  rw [ValuationSubring.valuation_eq_one_iff] at this
  exact (w.inv_mem_nonunits_iff.2 (.inr n)).ne this

theorem exists_integral_tuple_nonvanishing (A : F.zilber_pink_height_bound_13) : number_field_valuation_property := by
  intro k _ p hp hd
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have := (not_dvd_discr_iff_forall_liesOver k (𝓞 k) pp).not.1 (not_not.2 hd)
  push Not at this
  obtain ⟨P, hP, hl, hu⟩ := this
  let v : HeightOneSpectrum ℤ := ⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime pp.ne_zero).2 pp,
    Ideal.span_singleton_eq_bot.not.2 pp.ne_zero⟩
  let u : HeightOneSpectrum (𝓞 k) := ⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  have : u.asIdeal.LiesOver v.asIdeal := hl
  have := v.isPrime
  have e1 : v.asIdeal.ramificationIdx' u.asIdeal ≠ 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal u.asIdeal v.ne_bot]
    exact fun e => hu (Ideal.ramificationIdx_eq_one_iff.1 e)
  obtain ⟨O, hO⟩ := exists_valuation_subring_comap (algebraMap k ℂ) (u.valuation k).valuationSubring
  have E : (u.valuation k).IsEquiv (O.comap (algebraMap k ℂ)).valuation := hO ▸ Valuation.isEquiv_valuation_valuationSubring _
  have vp : O.valuation (p : ℂ) < 1 := by
    have : u.valuation k (algebraMap (𝓞 k) k p) < 1 := (u.valuation_lt_one_iff_mem _).2 (by
      have := hl.1.le (Ideal.mem_span_singleton_self (p : ℤ))
      simpa [Ideal.under] using this)
    rw [E.lt_one_iff_lt_one, valuation_comap_lt_one_iff_map_lt_one] at this
    simpa using this
  obtain ⟨π, hπ⟩ := u.valuation_exists_uniformizer k
  have : NumberField (⊥ : IntermediateField ℚ ℂ) := NumberField.of_module_finite ℚ _
  obtain ⟨σ, -, h2, h3⟩ := derivation_of_leibniz_1 ⊥ (transformation_condition_of_mem A) O hp.ne_zero vp (is_algebraic_of_mem_1 k π.2) fun b hb e => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hb
    have : u.valuation k (algebraMap ℚ k q) = u.valuation k π := E.eq_iff.2 ((comap_valuation_eq_iff O _ _ _).2 e)
    rw [← HeightOneSpectrum.valuation_liesOver k v u q, hπ] at this
    have l := congrArg log this
    rw [log_pow, log_exp, nsmul_eq_mul] at l
    exact e1 (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg _) ⟨-_, by rw [mul_neg, l, neg_neg]⟩)
  exact ⟨O, σ, vp, h2, π, π.2, h3⟩

lemma theta_coefficient_smul {M l : ℕ} (hM : 4 ∣ M) (M0 : 0 < M) (analytic_at_of_local_condition : l ≠ 0) (c : IntegralLieBracketBasis g) : ∃ (c' : FiniteRelationWitnesses g M) (c₁ n : IntegralLieBracketBasis g),
    (l : ℤ) • c = (l : ℤ) • c₁ + (2 * (2 * l) : ℤ) • n ∧ ∀ τ : WittCoordinateLift g, theta_coefficient_1 (2 * l) τ ((l : ℤ) • c₁) = number_field_evaluation_estimate M τ c' := by
  obtain ⟨r, rfl⟩ := hM
  refine ⟨fun i => ⟨(c i % 4).toNat * r, ?_⟩, fun i => c i % 4, fun i => c i / 4, ?_, fun τ => ?_⟩
  · exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  · ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(l : ℤ)) * Int.emod_add_mul_ediv (c i) 4
  · rw [theta_coefficient_1, number_field_evaluation_estimate]; congr 1; ext i
    have h1 : (l : ℚ) ≠ 0 := by exact_mod_cast analytic_at_of_local_condition
    have h2 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have h3 : (((c i % 4).toNat : ℕ) : ℚ) = ((c i % 4 : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, h3, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat]
    field_simp; ring
lemma theta_multiple_identity (H : valuative_matrix_condition_2) {M l : ℕ} (hM : 4 ∣ M) (M0 : 0 < M) (analytic_at_of_local_condition : l ≠ 0) (c : IntegralLieBracketBasis g) : ∃ (c' : FiniteRelationWitnesses g M) (e : ℤ),
    ∀ τ ∈ exi_130 g, ∀ c₀, number_field_evaluation_estimate M τ c₀ ≠ 0 → bounded_doubled_coordinates l c₀ τ ((l : ℤ) • c) = not_mem_of_residue_relations (2 * l) e * tangent_minor_cross_identity M c₀ τ c' := by
  obtain ⟨c', c₁, n, e1, e2⟩ := theta_coefficient_smul hM M0 analytic_at_of_local_condition c
  refine ⟨c', 4 * (2 * l) ^ 2 * exists_combined_theta_data n + 2 * (2 * l) * map_aeval_eq_zero_of_ker_le n ((l : ℤ) • c₁), fun τ hτ c₀ h0 => ?_⟩
  rw [e1, (doubled_coordinates_vanish H analytic_at_of_local_condition hτ h0).1.eve_101, bounded_doubled_coordinates, e2, tangent_minor_cross_identity]
lemma algebraic_of_valuative_matrix_condition (H : valuative_matrix_condition_2) {M l : ℕ} (hM : 4 ∣ M) (M0 : 0 < M) (analytic_at_of_local_condition : l ≠ 0) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) {c₀ : FiniteRelationWitnesses g M}
    (h0 : number_field_evaluation_estimate M τ c₀ ≠ 0) (ha : ∀ c, IsAlgebraic ℚ (tangent_minor_cross_identity M c₀ τ c)) (a : IntegralLieBracketBasis g) : IsAlgebraic ℚ (bounded_doubled_coordinates l c₀ τ a) := by
  have S := (doubled_coordinates_vanish H analytic_at_of_local_condition hτ h0).1
  have i := finite_monomial_family_bound S (by omega) (algebraicClosure ℚ ℂ).toSubring (fun m => by
    obtain ⟨c', e, he⟩ := theta_multiple_identity H hM M0 analytic_at_of_local_condition ((2 : ℤ) • m)
    have : (2 * l : ℤ) • m = (l : ℤ) • (2 : ℤ) • m := by module
    rw [this, he τ hτ c₀ h0]
    refine mem_algebraicClosure_iff.2 (IsAlgebraic.mul (IsAlgebraic.of_pow (n := 8 * (2 * l : ℤ).natAbs ^ 2) ?_ ?_) (ha c'))
    · have : 0 < (2 * l : ℤ).natAbs := by omega
      positivity
    · rw [theta_phase_pow_eq_one S]; exact isAlgebraic_one) a
  have i' : IsIntegral (algebraicClosure ℚ ℂ) (2 ^ g * bounded_doubled_coordinates l c₀ τ a) := i
  have := i'.isAlgebraic.restrictScalars ℚ
  have t : IsAlgebraic ℚ ((2 : ℂ) ^ g)⁻¹ := ((isAlgebraic_nat 2).pow g).inv
  simpa using t.mul this

end SiegelGeometry.ArithmeticMatrixTheory

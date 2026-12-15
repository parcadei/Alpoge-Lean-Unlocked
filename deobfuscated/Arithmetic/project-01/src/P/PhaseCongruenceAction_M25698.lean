import P.ExistsIntegralTupleNonvanishing_M09199

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.ArithmeticMatrixTheory
open Matrix SiegelGeometry.weighted_degree_sequence_condition
variable {g : ℕ} {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  {ζ : ℤ → F} {u : IntegralLieBracketBasis g → F}

lemma phase_congruence_action {R : Type} [CommRing R] {l : ℤ} {ζ : ℤ → R} {u : IntegralLieBracketBasis g → R} (S : DerivationEmbeddingInvariance (2 * l) ζ u) (C : upper_half_plane_relation g ℤ) (a : IntegralLieBracketBasis g) :
    u ((1 + (32 * l) • C) *ᵥ a) = ζ (32 * l * map_aeval_eq_zero_of_ker_le (C *ᵥ a) a) * u a := by
  have : (1 + (32 * l) • C) *ᵥ a = a + (4 * (2 * l)) • ((4 : ℤ) • C *ᵥ a) := by
    rw [add_mulVec, one_mulVec, smul_mulVec]; module
  rw [this, theta_pair_lattice_translation S, linearized_chart_zsmul_left]; congr 2; ring

lemma valuation_bound_theta_conjugation (L : ℕ) (hL : Odd L) (S : DerivationEmbeddingInvariance (2 * L) ζ u) (H : vanishes_on_lifts (2 * L) u) (h2 : v 2 = 1) (hl : v (L : F) = 1)
    (hP : satisfies_hypersurface_equations L ζ) (G : Num_100 v L u) {A : upper_half_plane_relation g ℤ} (hA : theta_conjugation_relation 32 A) {κ : F} (hκ : v κ ≤ 1)
    (e : ∀ a, v (κ * u (A *ᵥ a) - u a) < 1) : v (κ - 1) < 1 ∧ ∀ a, u (A *ᵥ a) = u a := by
  have h_loc_19327 : (L : ℤ) ≠ 0 := by obtain ⟨k, hk⟩ := hL; omega
  wlog h1 : congruent_at_prime 32 A 1 generalizing A
  · have c := congruent_at_prime_neg (hA.resolve_left h1)
    simpa only [neg_mulVec, S.even] using this (.inl c) (by simpa only [neg_mulVec, S.even] using e) c
  have one : congruent_at_prime 32 (1 : upper_half_plane_relation g ℤ) 1 := fun i j => by simp
  have c := congruent_at_prime_mul hL one h1 (theta_congruence_of_odd_level v L hL S H h2 hl hP G one h1 hκ fun a => by
    rw [one_mulVec, Valuation.map_sub_swap]; exact e a)
  obtain ⟨C, hC⟩ := congruent_iff_eq_add_smul.1 c
  have eA : A = 1 + (32 * L : ℤ) • (-C) := by rw [smul_neg, hC]; push_cast; simp
  have k : ∀ a, v (κ * ζ (32 * L * map_aeval_eq_zero_of_ker_le (-C *ᵥ a) a) - 1) < 1 := fun a => by
    obtain ⟨m, hm⟩ := (curve_function_field_subspace_bound v S H h_loc_19327 h2 G a).2
    have := e (a + (2 * L : ℤ) • m)
    rw [eA, phase_congruence_action S, ← mul_assoc, ← sub_one_mul, map_mul, hm, mul_one,
      theta_periodic S (b := 32 * L * map_aeval_eq_zero_of_ker_le (-C *ᵥ a) a)
        (2 * (map_aeval_eq_zero_of_ker_le (-C *ᵥ a) m + map_aeval_eq_zero_of_ker_le (-C *ᵥ m) a + 2 * L * map_aeval_eq_zero_of_ker_le (-C *ᵥ m) m)) (by
          simp only [mulVec_add, mulVec_smul, chart_pairing_add_left, linearized_chart_add_right, linearized_chart_zsmul_left, chart_pairing_zsmul_right]; ring)] at this
    exact this
  have com_109 : v (κ - 1) < 1 := by simpa [S.z0] using k 0
  refine ⟨com_109, fun a => ?_⟩
  rw [eA, phase_congruence_action S, root_of_unity_eq_one v (ω := ζ _) hl ?_ ?_, one_mul]
  · rw [← theta_nat_mul S, ← zeta_period_multiple_eq_one S (map_aeval_eq_zero_of_ker_le (-C *ᵥ a) a)]; congr 1; ring
  · have : ∀ ω : F, ω - 1 = κ * ω - 1 - (κ - 1) * ω := fun ω => by ring
    rw [this]
    exact v.map_sub_lt (k a) (by rwa [map_mul, valuation_theta_factor_eq_one v S (by omega), mul_one])

end SiegelGeometry.ArithmeticMatrixTheory

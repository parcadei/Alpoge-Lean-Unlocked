import P.TotalDegreeMulLeOfAddLe_M24563
import P.CardLeOfLocalFamilyGrowth_M82588
import P.EventuallyAndOfFieldExtensions_M17692

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.number_field_prime_condition_16
open Matrix Complex

theorem galois_action_on_level (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) {g M₁ M₂ : ℕ} (hB : ∀ M, 0 < M → M₁ ∣ M → 4 ∣ M ∧ ∃ 𝒯, Base g M 1 𝒯)
    (hC : ∀ L, 0 < L → M₂ ∣ L → ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
      σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ exi_130 g, ∃ τ' ∈ exi_130 g, ∃ κ : ℂ, κ ≠ 0 ∧
        ∀ y : power_series_order_ideal g → ℤ, σ (exists_rational_intertwiner_of_weight_vanishing τ fun i => (y i : ℚ) / L) = κ * exists_rational_intertwiner_of_weight_vanishing τ' fun i => (((coefficient_bound_of_algebraic_independence g k *ᵥ y) i : ℤ) : ℚ) / L)
    {M : ℕ} (hM : 0 < M) (hd : M₁ * M₂ ∣ M) : level_action_with_cyclotomic_multiplier g M := by
  intro σ τ hτ
  let Lv : ℕ → ℕ := fun n => M ^ 2 * n.factorial
  have hL : ∀ n, 0 < Lv n := fun n => by positivity
  have hL2 : ∀ n, 0 < 2 * Lv n ^ 2 := fun n => by have := hL n; positivity
  have hML : ∀ n, M ∣ Lv n := fun n => (dvd_pow_self M two_ne_zero).mul_right _
  have h_le_2234 : ∀ {a b}, a ≤ b → Lv a ∣ Lv b := fun h => Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial h)
  have h_le_2737 : ∀ {a b}, a ≤ b → 2 * Lv a ^ 2 ∣ 2 * Lv b ^ 2 := fun h =>
    Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (h_le_2234 h) 2)
  have coefficient_norm_4 : ∀ a, 2 * Lv a ∣ 2 * Lv a ^ 2 := fun a => Nat.mul_dvd_mul_left _ (dvd_pow_self _ two_ne_zero)
  choose k hk using fun n => automorphism_preserves_roots σ (hL2 n)
  have : ∀ n, ∃ t ∈ exi_130 g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y, (Lv n : ℂ) • y ∈ adjoint_orbit_functions (power_series_order_ideal g) →
      σ (period_point_functional τ y) = s * period_point_functional t (com_124 (coefficient_bound_of_algebraic_independence g (k n)) *ᵥ y) := fun n => by
    obtain ⟨t, ht, s, hs, h⟩ := hC (Lv n) (hL n) (((Dvd.intro_left _ rfl).trans hd).trans (hML n)) σ (k n)
      (by exact_mod_cast hk n) τ hτ
    refine ⟨t, ht, s, hs, fun y ⟨m, hm⟩ => ?_⟩
    have := h m
    rwa [transform_div_nat, transform_div_nat, ← complexify_matrix_mul_vec_eq, ← mulVec_smul, hm, inv_smul_smul₀ (by exact_mod_cast (hL n).ne')] at this
  choose t ht s hs wed_100 using this
  have : ∀ n, ∃ δ : upper_half_plane_relation g ℤ, δᵀ * J (Fin g) ℤ * δ = J (Fin g) ℤ ∧ ConjugatePeriodLattice (2 * Lv n) δ 1 ∧
      ∃ κ : ℂ, ∀ y, period_point_functional (t (n + 1)) y = κ * period_point_functional (t n) (com_124 δ *ᵥ y) := fun n => by
    obtain ⟨-, 𝒯, B⟩ := hB (Lv n) (hL n) (((Dvd.intro _ rfl).trans hd).trans (hML n))
    obtain ⟨k', hk'⟩ := automorphism_preserves_roots σ.symm (hL2 n)
    have a : ∀ m, n ≤ m → ∀ z, (Lv n : ℂ) • z ∈ adjoint_orbit_functions (power_series_order_ideal g) → σ (period_point_functional τ (com_124 (coefficient_bound_of_algebraic_independence g k') *ᵥ z)) = s m * period_point_functional (t m) z :=
      fun m hm z hz => by
        obtain ⟨v, hv', e⟩ := (independence_coefficient_product_bound (hL2 n) (map_ex_of_dvd (hL2 m) (h_le_2737 hm) (hk m)) hk').complex_matrix_vector_shift dvd_rfl hz
        rw [wed_100 m _ (smul_mul_vec_mem_of_integral _ (smul_mem_of_dvd (h_le_2234 hm) hz)), mulVec_mulVec, ← map_mul, e, map_one, one_mulVec,
          (approximate_translations_of_small_range l1 (ht m)).eve_101 hz hv']
    obtain ⟨γ, hγ, e⟩ := B.sep _ (ht (n + 1)) _ (ht n) ⟨s (n + 1) / s n, div_ne_zero (hs _) (hs _), funext fun c => by
      rw [Pi.smul_apply, theta_value_eq_scaled_eval, theta_value_eq_scaled_eval, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hs n), mul_comm,
        ← a n le_rfl _ (rescaled_vector_mem (hL n) _), a (n + 1) n.le_succ _ (rescaled_vector_mem (hL n) _)]⟩
    obtain ⟨κ, -, h⟩ := quadratic_matrix_transformation l1 exists_square_decomposition_of_quartic γ (ht (n + 1)) (eliminant_invariant_of_congruent l1 (B.symplectic_phase_eq γ hγ))
    rw [← e] at h
    have commuting_matrix_polynomial_relation := SymplecticGroup.mem_iff'.1 γ.2
    rcases B.symplectic_phase_eq γ hγ with c | c
    · exact ⟨γ.1, commuting_matrix_polynomial_relation, c, κ, h⟩
    · refine ⟨-γ.1, by simpa using commuting_matrix_polynomial_relation, conjugate_period_lattice_iff_local.2 (by rw [map_neg, conjugate_period_lattice_iff_local.1 c]; simp), κ, fun y => ?_⟩
      rw [map_neg, neg_mulVec, complex_transform_neg, h]
  choose δ d1 d2 κ d3 using this
  let P : ℕ → upper_half_plane_relation g ℤ := fun n => n.rec 1 fun n p => p * δ n
  have P0 : P 0 = 1 := rfl
  have Ps : ∀ n, P (n + 1) = P n * δ n := fun n => rfl
  have scaled_corrections_mem_valuation_subring : ∀ n, (P n)ᵀ * J (Fin g) ℤ * P n = J (Fin g) ℤ ∧ ∃ c : ℂ, ∀ y, period_point_functional (t n) y = c * period_point_functional (t 0) (com_124 (P n) *ᵥ y) :=
    fun n => by
      induction n with
      | zero => exact ⟨by simp [P0], 1, by simp [P0]⟩
      | succ n ih =>
        obtain ⟨a, c, b⟩ := ih
        refine ⟨?_, κ n * c, fun y => by rw [d3, b, Ps, map_mul, mulVec_mulVec, mul_assoc]⟩
        calc _ = (δ n)ᵀ * ((P n)ᵀ * J (Fin g) ℤ * P n) * δ n := by rw [Ps, transpose_mul]; simp only [mul_assoc]
          _ = _ := by rw [a, d1]
  let v : ℕ → upper_half_plane_relation g ℤ := fun n => P n * coefficient_bound_of_algebraic_independence g (k n)
  have v1 : ∀ a b, a ≤ b → ConjugatePeriodLattice (2 * Lv a) (v a) (v b) := fun a b h => by
    have h1 : lie_representation_of_adjoint_generation (2 * Lv a) (P a) = lie_representation_of_adjoint_generation (2 * Lv a) (P b) := by
      induction b, h using Nat.le_induction with
      | base => rfl
      | succ b h ih =>
        rw [Ps, map_mul, ← ih, conjugate_period_lattice_iff_local.1 ((d2 b).integral_condition_of_dvd (Nat.mul_dvd_mul_left 2 (h_le_2234 h))), map_one, mul_one]
    have h2 := (coefficient_bound_relation (g := g) (zmod_eq_of_exponential_eq (hL2 a) ((hk a).symm.trans (map_ex_of_dvd (hL2 b) (h_le_2737 h) (hk b))))).integral_condition_of_dvd (coefficient_norm_4 a)
    rw [conjugate_period_lattice_iff_local, map_mul, map_mul, h1, conjugate_period_lattice_iff_local.1 h2]
  have v2 : ∀ n y, (Lv n : ℂ) • y ∈ adjoint_orbit_functions (power_series_order_ideal g) → σ (period_point_functional τ y) = s 0 * period_point_functional (t 0) (com_124 (v n) *ᵥ y) := fun n => by
    obtain ⟨-, c, b⟩ := scaled_corrections_mem_valuation_subring n
    have a : ∀ y, (Lv n : ℂ) • y ∈ adjoint_orbit_functions (power_series_order_ideal g) → σ (period_point_functional τ y) = s n * c * period_point_functional (t 0) (com_124 (v n) *ᵥ y) := fun y hy => by
      rw [wed_100 n y hy, b, mulVec_mulVec, ← map_mul, mul_assoc]
    obtain ⟨-, 𝒯, B⟩ := hB M hM ((Dvd.intro _ rfl).trans hd)
    obtain ⟨T, hT, h0⟩ := B.exists_bounded_eliminant_of_invariant_family τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [B.card T hT]; positivity)
    replace h0 := Finset.prod_ne_zero_iff.1 h0 i hi
    rw [theta_value_eq_scaled_eval, ← map_ne_zero σ] at h0
    have hy := rescaled_vector_mem hM fun j => ((i j : ℕ) : ℤ)
    obtain ⟨w, hw, e⟩ := (v1 0 n n.zero_le).complex_matrix_vector_shift (N := M) (by simp [Lv]) hy
    have a1 := wed_100 0 _ (smul_mem_of_dvd (hML 0) hy)
    have a2 := a _ (smul_mem_of_dvd (hML n) hy)
    rw [← one_mul (coefficient_bound_of_algebraic_independence g (k 0)), ← P0, e, (approximate_translations_of_small_range l1 (ht 0)).eve_101 (smul_mul_vec_mem_of_integral _ hy) hw] at a1
    rw [mul_right_cancel₀ (right_ne_zero_of_mul (a1 ▸ h0)) (a1.symm.trans a2)]
    exact a
  let reindex_sigma_of_admissible : ℕ → ℕ := fun N => if N = 2 * M ^ 2 then 0 else N
  have ist_101 : ∀ N, 0 < N → N ∣ 2 * Lv (reindex_sigma_of_admissible N) := fun N hN => by
    simp only [reindex_sigma_of_admissible]; split_ifs with h
    · simp [h, Lv]
    · exact ((Nat.dvd_factorial hN le_rfl).mul_left _).mul_left _
  refine ⟨t 0, fun N => v (reindex_sigma_of_admissible N), galois_level_compatibility_iff.2 ⟨hτ, ht 0, fun N N' a b => ?_, fun N hN => ⟨k (reindex_sigma_of_admissible N),
    map_ex_of_dvd (hL2 _) ((ist_101 N hN).trans (coefficient_norm_4 _)) (hk _), conjugate_period_lattice_iff_local.2 (congrArg _ ?_)⟩, s 0, hs 0,
    fun N N' a b y hy => v2 _ y (smul_mem_of_dvd ?_ hy)⟩, k 0, by simp [reindex_sigma_of_admissible, v, P0, coefficient_bound_of_algebraic_independence], ?_⟩
  · rcases le_total (reindex_sigma_of_admissible N) (reindex_sigma_of_admissible N') with h | h
    · exact (v1 _ _ h).integral_condition_of_dvd (ist_101 N (Nat.pos_of_dvd_of_pos b a))
    · exact conjugate_period_lattice_iff_local.2 (conjugate_period_lattice_iff_local.1 ((v1 _ _ h).integral_condition_of_dvd (b.trans (ist_101 N' a)))).symm
  · calc _ = (coefficient_bound_of_algebraic_independence g (k (reindex_sigma_of_admissible N)))ᵀ * ((P (reindex_sigma_of_admissible N))ᵀ * J (Fin g) ℤ * P (reindex_sigma_of_admissible N)) * coefficient_bound_of_algebraic_independence g (k (reindex_sigma_of_admissible N)) := by
          simp only [v, transpose_mul, mul_assoc]
      _ = _ := by rw [(scaled_corrections_mem_valuation_subring _).1, symplectic_similitude_identity]
  · exact (dvd_pow_self N two_ne_zero).trans (Nat.dvd_of_mul_dvd_mul_left two_pos (b.trans (ist_101 N' a)))
  · have := map_ex_of_dvd (N := 2 * M ^ 2) (hL2 0) (Dvd.dvd.trans (by simp [Lv]) (coefficient_norm_4 0)) (hk 0)
    exact_mod_cast this


end SiegelGeometry.number_field_prime_condition_16

namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem metric_bound_of_signed_realization (deriv_eq_sub_base_value : mutual_dependence_and_separation_1) (analytic_extension_condition_73 : lie_commutator_closure_condition) (matrix_submodule_bound_combined : AdjointGeneratingTriple) (conn : cocharacter_continuation_condition) (analytic_condition_of_core_2 : analytic_invariant_coordinates_of_nonconstant) {g M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}
    (hL : Sig_100 g M 𝒯) : lie_witness_of_nonvanishing_on_ball g M := by
  classical
  rintro τ c₀ ⟨integral_of_derivation_valuation_bounds, hs, t1, mem_base_of_mem_dvr_localizations, eva_108⟩ h0
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (scalar_tower_polynomial_comparison (τ t)) = τ t := fun t ht => (deriv_eq_sub_base_value g).1 _ (hs t ht)
  have hH : ∀ t ∈ ball (0 : ℂ) 1, scalar_tower_polynomial_comparison (τ t) ∈ weight_submonoid g := fun t ht => by
    show sym _ ∈ exi_130 g
    rw [hsym t ht]
    exact hs t ht
  have blo_104 : ∀ t ∈ ball (0 : ℂ) 1, lift_paired_indices (scalar_tower_polynomial_comparison (τ t)) = complex_of_rooted_direction_system (τ t) := fun t ht => by
    unfold lift_paired_indices
    rw [hsym t ht]
    rfl
  have han : AnalyticOnNhd ℂ (fun t => scalar_tower_polynomial_comparison (τ t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (integral_of_derivation_valuation_bounds p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨L, U, C, f, hU, hx⟩ := conn g M 𝒯 hL c₀ (scalar_tower_polynomial_comparison (τ 0)) (hH 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  obtain ⟨𝔫, commuting_matrix_polynomial_relation, h_loc_12790, exi_115, s, hind, hdim⟩ := analytic_condition_of_core_2 g _ U (fun t => scalar_tower_polynomial_comparison (τ t)) C hU (han 0 hz) (fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h mem_base_of_mem_dvr_localizations
    exact eva_108 (by rw [← hsym _ mem_base_of_mem_dvr_localizations, ← hsym _ hz]; exact congrArg sym this))
  have h3 := matrix_submodule_bound_combined g _ _ _ (convex_ball _ _).isPreconnected han hH 0 hz h_loc_12790 (analytic_extension_condition_73 g 𝔫).1 exi_115
  refine ⟨𝔫, ⟨hs 0 hz, commuting_matrix_polynomial_relation, fun A hA => ?_⟩, fun t ht => ⟨hs t ht, ?_⟩, fun a b ha hb => ?_⟩
  · rw [← blo_104 0 hz]
    exact h_loc_12790 _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  · rw [← blo_104 0 hz, ← blo_104 t ht]
    exact (h3 t ht).2.1
  · have h1 := card_le_of_local_family_growth s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a _ ha (by
      rintro (p | p) hp
      · exact ⟨p.1, fun u _ => rfl⟩
      · simp at hp)
    have h2 := card_le_of_local_family_growth s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
      rintro (p | p) hp
      · simp at hp
      · exact ⟨f p, fun u hu => by simp only [Sum.elim_inr, hx, hsym u hu]⟩)
    have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
    have h5 : pp (lift_paired_indices (scalar_tower_polynomial_comparison (τ 0))) = dist_le_of_approximates_linear (τ 0) := by rw [coordinate_composition_expansion, lift_paired_indices, hsym 0 hz]
    unfold dyadic_quadratic_valuation_bound derivation_residue_set
    rw [← h5]
    beta_reduce at hdim
    omega


end SiegelGeometry.holds_for_admissible_forms

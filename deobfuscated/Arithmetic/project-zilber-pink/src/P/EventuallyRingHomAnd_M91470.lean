import Mathlib
import P.SplitInvariantFrameMono_M93253

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv Gal_100 ContainsSpecialLinear_1 pairing_condition_of_abs_det_le trdeg_of_independent_coordinate_polynomials admissible_real_coordinates)

theorem eventual_valuation_property_and_1 {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : eventual_valuation_property P) (hQ : eventual_valuation_property Q) :
    eventual_valuation_property fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hd V hV =>
    ⟨h p hp (fun d => hd (Dvd.dvd.mul_right d _)) V hV, h' p hp (fun d => hd (Dvd.dvd.mul_left d _)) V hV⟩⟩

theorem eventually_ring_hom_mono_3 {P Q : ∀ p, PadicComplexValuation p → Prop} (hP : EventuallyRingHom P) (h : ∀ p v, P p v → Q p v) : EventuallyRingHom Q := by
  obtain ⟨N, hN, hP⟩ := hP
  exact ⟨N, hN, fun p hp hd V hV hV' => h p _ (hP p hp hd V hV hV')⟩

theorem eventually_ring_hom_and {P Q : ∀ p, PadicComplexValuation p → Prop} (hP : EventuallyRingHom P) (hQ : EventuallyRingHom Q) : EventuallyRingHom fun p v => P p v ∧ Q p v := by
  obtain ⟨N, hN, h⟩ := eventual_valuation_property_and_1 hP hQ
  exact ⟨N, hN, fun p hp hd V hV hV' => ⟨(h p hp hd V hV).1 hV', (h p hp hd V hV).2 hV'⟩⟩

theorem holds_after_extension_and {P Q : ∀ p, PadicComplexValuation p → Prop} (hP : holds_after_finite_extension P) (hQ : holds_after_finite_extension Q) : holds_after_finite_extension fun p v => P p v ∧ Q p v := by
  obtain ⟨K, hK, hP⟩ := hP
  obtain ⟨K', hK', hQ⟩ := hQ
  haveI := hK
  haveI := hK'
  refine ⟨K ⊔ K', inferInstance, eventually_ring_hom_mono_3 (eventually_ring_hom_and hP hQ) fun p v h hs => ⟨h.1 ?_, h.2 ?_⟩⟩
  · exact fun a ha => hs a (le_sup_left (a := K) ha)
  · exact fun a ha => hs a (le_sup_right (a := K) ha)

theorem level_subgroup_mul_le_right {D : IsHypersurfacePresentation} (a b : ℕ) : D.norm_kronecker_eq_mul (a * b) ≤ D.norm_kronecker_eq_mul b :=
  Subgroup.closure_mono fun γ hγ => ⟨hγ.1, fun i j => Dvd.dvd.trans ⟨(a : ℤ), by push_cast; ring⟩ (hγ.2 i j)⟩

theorem weighted_pullback_multiply_degree {D : IsHypersurfacePresentation} {d e : ℕ} {α : transform_compatible D.n ℚ} (h : WeightedPullbackData D D d α) (he : 0 < e) : WeightedPullbackData D D (d * e) α := by
  obtain ⟨hd, hH, β, hβ, h1, h2, hden⟩ := h
  refine ⟨Nat.mul_pos hd he, hH, β, hβ, h1, h2, fun i j => ⟨?_, ?_⟩⟩
  · have hq := (Rat.den_eq_one_iff _).1 (hden i j).1
    rw [show ((d * e : ℕ) : ℚ) * α i j = ((e * ((d : ℚ) * α i j).num : ℤ) : ℚ) by push_cast; rw [hq]; ring]
    exact Rat.den_intCast _
  · have hq := (Rat.den_eq_one_iff _).1 (hden i j).2
    rw [show ((d * e : ℕ) : ℚ) * β j i = ((e * ((d : ℚ) * β j i).num : ℤ) : ℚ) by push_cast; rw [hq]; ring]
    exact Rat.den_intCast _

theorem orbit_data_reduce_level {p : ℕ} {v : PadicComplexValuation p} {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} {h : complex_coordinate_condition D.n ℂ} {δ : transform_compatible D.n ℚ} {m₀ : ℕ}
    (ht : Gal_100 v 𝔱 (3 * m₀) h δ) : Gal_100 v 𝔱 3 h δ := by
  obtain ⟨h1, h2, ⟨k, A, hA⟩, h4⟩ := ht
  refine ⟨h1, h2, ⟨k, (m₀ : ℤ) • A, ?_⟩, h4⟩
  rw [hA]
  ext a b
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  push_cast
  ring

theorem equivalence_prime_power_lift {n r j : ℕ} {α : transform_compatible n ℚ} (h : Eqv r 3 α 1) : Eqv (r ^ (j + 1)) 3 α 1 := by
  obtain ⟨k, B, hB⟩ := h
  refine ⟨k, (r : ℤ) ^ (j * k) • B, ?_⟩
  ext a b
  have h := congrFun (congrFun hB a) b
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul] at h ⊢
  push_cast at h ⊢
  rw [← pow_mul, show (j + 1) * k = j * k + k by ring, pow_add, mul_assoc, h]
  ring

theorem valuation_matrix_core : dimension_hypothesis := by
  intro h_arg_6975 h_arg_7830 h_arg_5529 h_arg_13307 h_arg_272 h_arg_6684 h_loc_8440 h_arg_2665 h_arg_12793 h_arg_1130 h_arg_7916 h_arg_9634 h_arg_9862 admissible_polynomial_analyticity S hS
  intro D 𝔱 T o m x contains_special_linear_2 hIs hxQ m₀ hm₀
  have h0 : (0 : ℕ) < 3 := by norm_num
  have abc_polynomial_bound : plane_map_condition (S.C D) (o.pr x) 𝔱 := h_arg_1130 D (S.C D) (o.pr x) 𝔱 ⟨S⟩ contains_special_linear_2
  have h_loc_16711 := admissible_polynomial_analyticity S hS D (o.pr x) 𝔱 contains_special_linear_2 m₀ hm₀
  have h_loc_9558 := h_arg_9634 S hS D (o.pr x) 𝔱 3 T o m contains_special_linear_2 h0 dvd_rfl hIs
  obtain ⟨r, -, hr, h_arg_5139, h_loc_15499, h_loc_9630⟩ := h_arg_6684.2 _ (holds_after_extension_and h_loc_16711.2 h_loc_9558) (3 * m₀) (by positivity)
  have hrM : ¬ r ∣ 3 := fun e => h_arg_5139 (e.mul_right _)
  have h_loc_14284 := h_arg_13307 D (S.C D) 3 T o m h0 dvd_rfl hIs (o.pr x) 𝔱 r contains_special_linear_2 abc_polynomial_bound hr hrM h_loc_9630
  have hG := (h_arg_272 D (S.C D) 3 T o m h0 dvd_rfl hIs).2
  have hL := h_arg_12793 D (S.C D) 3 T o m h0 dvd_rfl hIs
  obtain ⟨Δ, -, hΔ, -⟩ := hL.1 r 3 𝔱
  have hK := h_arg_7916 D (S.C D) 3 T o m h0 dvd_rfl hIs
  have hE := h_arg_9862 S hS D (o.pr x) 𝔱 3 T o m contains_special_linear_2 h0 dvd_rfl hIs
  have h_loc_3500 : EventuallyRingHom fun p v => ∀ d α y, WeightedPullbackData D D d α → admissible_real_coordinates v (S.C D) y → admissible_real_coordinates v (S.C D) (trdeg_of_independent_coordinate_polynomials α y) := by
    obtain ⟨N₀, hN₀, hA⟩ := hS D D
    exact ⟨N₀, hN₀, fun p hp hd V _ h => (hA p hp hd ⟨V, h⟩).2.1⟩
  have h_loc_11712 : EventuallyRingHom fun p v => m.WittCoordinateLift v.V x := by
    obtain ⟨N, hN, h⟩ := (h_arg_6975 T m m).2 x hxQ
    exact ⟨N, hN, fun p hp hd V hV _ => h p hp hd V hV⟩
  have eva_108 : EventuallyRingHom fun p (_ : PadicComplexValuation p) => p ≠ r :=
    ⟨r, hr.pos, fun p _ hd _ _ _ e => hd (e ▸ dvd_rfl)⟩
  obtain ⟨K, hKf, hR⟩ := holds_after_extension_and h_loc_15499 (holds_after_extension_and h_loc_14284 (holds_after_extension_and hE h_loc_9630))
  obtain ⟨N, hN, szp_100⟩ := eventually_ring_hom_and hR (eventually_ring_hom_and h_loc_16711.1 (eventually_ring_hom_and hG
    (eventually_ring_hom_and hL.2.1 (eventually_ring_hom_and hK (eventually_ring_hom_and h_loc_3500 (eventually_ring_hom_and h_loc_11712 eva_108))))))
  refine ⟨r, N, K, hr, h_arg_5139, hN, hKf, fun p hp h_loc_6042 v => ?_⟩
  obtain ⟨h_loc_16840, hunr, ⟨hgd, h_loc_1804, -⟩, exc_100, hkp, dependent_of_height_axioms, exists_ad_nilpotent_eigenvector_of_row_pairings, hpr⟩ := szp_100 p hp h_loc_6042 v.V v.lt v.lt
  refine ⟨hunr, fun h1 => ?_⟩
  obtain ⟨⟨δ', hS2⟩, hb, he, hd⟩ := h_loc_16840 h1
  have h_loc_2078 : SelfAdjointLieProjection v (o.pr x) 𝔱 δ' := orbit_data_reduce_level hS2.prime_power_move_estimate
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := h_loc_2078.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (h_arg_7830 T m v.V p hgd x).1 exists_ad_nilpotent_eigenvector_of_row_pairings
  obtain ⟨s, Φ, h_subset_119, -⟩ := hb δ x I τ h_loc_2078 rfl hxQ hτ
  refine ⟨δ, hS2, ⟨hgd, ?_, ?_, ?_, ⟨s, Φ, I, τ, h_subset_119⟩, ?_⟩⟩
  · intro M' A hM' h_arg_10310 h_loc_9611
    obtain ⟨A', hA', h_loc_24748, -⟩ := exc_100 M' 0 hM'
    refine h_arg_5529 T m v.V p hgd A A' h_loc_24748 (he M' 0 A' hM' hA') (fun g hg => ?_) h_arg_10310
    obtain ⟨γ, hγ, h_le_1456⟩ := (hA' g).1 hg
    exact h_loc_9611 g γ (level_subgroup_mul_le_right 3 M' hγ.1) h_le_1456
  · intro d g hd h_loc_2998
    exact (hkp dependent_of_height_axioms d hd (Or.inr fun N A hN hA => he N 0 A hN hA) g h_loc_2998 g (Subgroup.mem_zpowers g)).1
  · intro g y hy
    obtain ⟨d, hdk⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    have h2 := dependent_of_height_axioms d _ _ hdk ((h_loc_1804 y).2 ⟨1, by simpa using hy⟩)
    rw [← o.eqv g y] at h2
    exact (h_loc_1804 (g • y)).1 h2
  · refine ⟨Δ, fun g hg => ?_, hd Δ x hΔ rfl exists_ad_nilpotent_eigenvector_of_row_pairings⟩
    obtain ⟨⟨j, hj⟩, hq⟩ := (hΔ g).1 hg
    refine ⟨r ^ (j + 1), Nat.Coprime.pow_left _ ((Nat.coprime_primes hr hp).2 (Ne.symm hpr)), ?_, equivalence_prime_power_lift hq⟩
    rw [pow_succ]
    exact weighted_pullback_multiply_degree hj hr.pos

end finite_scale_index.ValuationLinearAlgebra

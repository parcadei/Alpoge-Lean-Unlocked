module
public import P.WeightedWittForms_M37192

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

structure Cone.HomogeneousConeExtension (𝒞 : Cone) where
  I : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)
  le : 𝒞.I ≤ I
  eventually_filtration_succ_eq : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent 𝒞.weighted_norm_mul_le m G ∈ I
  Δ : 𝒞.A → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ
  homogeneous : ∀ α, ∃ m, (Δ α).IsWeightedHomogeneous 𝒞.weighted_norm_mul_le m
  dvd : ∀ α, 𝒞.Δ α ∣ Δ α
  span : ∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (𝒞.eqn α))

def Cone.HomogeneousConeExtension.con_100 {𝒞 : Cone} (E : 𝒞.HomogeneousConeExtension) : Cone :=
  { 𝒞 with
    I := E.I
    eventually_filtration_succ_eq := E.eventually_filtration_succ_eq
    integral := fun y => (𝒞.integral y).imp fun _ h => ⟨h.1, E.le h.2⟩
    section_mem_ring_of_prime_power_window := fun α i => E.le (𝒞.section_mem_ring_of_prime_power_window α i)
    Δ := E.Δ
    polynomial_family_spec := E.homogeneous
    mul_right_compatibility := fun α => (𝒞.mul_right_compatibility α).trans (E.dvd α)
    span := E.span }

def Cone.integer_cone_extension (𝒞 : Cone) (N : ℤ) : 𝒞.HomogeneousConeExtension where
  I := 𝒞.I
  le := le_rfl
  eventually_filtration_succ_eq := 𝒞.eventually_filtration_succ_eq
  Δ α := C N * 𝒞.Δ α
  homogeneous α := (𝒞.polynomial_family_spec α).imp fun _ h => h.C_mul N
  dvd _ := dvd_mul_left _ _
  span α G hG := by
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (𝒞.span α G hG)

namespace ExplicitInequalities_1

theorem is_unit_witt_nat_cast_of_not_dvd {p : ℕ} [Fact p.Prime] (k S : Type) [Field k] [CharP k p]
    [CommRing S] [Algebra k S] {N : ℕ} (hN : ¬ p ∣ N) : IsUnit (N : WittVector p S) := by
  have h : IsUnit (N : WittVector p k) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, map_natCast]
    exact mt (CharP.cast_eq_zero_iff k p N).mp hN
  simpa using h.map (WittVector.map (algebraMap k S))

theorem witt_lift_ideal_vanishing {p : ℕ} [Fact p.Prime] (k : Type) {S σ : Type} [Field k]
    [CharP k p] [CommRing S] [Algebra k S] {N n : ℕ} (hN : ¬ p ∣ N)
    {J : Ideal (MvPolynomial σ ℤ)} {y : WittCoordinateLift p σ S} (hy : ∀ G ∈ J, aeval y G = 0)
    {G : MvPolynomial σ ℤ} (hG : (N : MvPolynomial σ ℤ) ^ n * G ∈ J) : aeval y G = 0 := by
  have h := hy _ hG
  rw [map_mul, map_pow, map_natCast] at h
  exact ((is_unit_witt_nat_cast_of_not_dvd k S hN).pow n).mul_right_eq_zero.mp h

theorem cone_bound_extension {𝒞 : Cone} (E : 𝒞.HomogeneousConeExtension) {c : ℕ}
    (h : 𝒞.polynomial_complexity_bound_11 c) : E.con_100.polynomial_complexity_bound_11 c := by
  obtain ⟨q, hq, hsum⟩ := h
  exact ⟨q, fun y hy => ⟨(hq y hy).1, E.le (hq y hy).2⟩, hsum⟩

theorem cone_extension_of_saturation {𝒞 : Cone} (E : 𝒞.HomogeneousConeExtension) {N : ℕ} (hN : 0 < N)
    (h_exists_135 : ∀ G ∈ E.I, ∃ n : ℕ, (N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) ^ n * G ∈ 𝒞.I)
    (hΔ : ∀ α, ∃ n : ℕ, E.Δ α ∣ ((N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) * 𝒞.Δ α) ^ n) {g e b : ℕ}
    {p₀ : ℕ → ℕ} (h : E.con_100.polynomial_degree_growth_condition g e b p₀) :
    𝒞.polynomial_degree_growth_condition g e b fun d => max (p₀ d) N := by
  intro d p _ hp x hx
  have h_loc_6042 : ¬ p ∣ N := fun hdvd =>
    absurd (Nat.le_of_dvd hN hdvd) ((le_max_right _ _).trans_lt hp).not_ge
  have h_loc_7363 : ∀ (S : Type) [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S]
      (y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.DifferentialGenericPoint y → E.con_100.DifferentialGenericPoint y := by
    intro S _ _ y ⟨hI, α, hα⟩
    refine ⟨fun G hG => (h_exists_135 G hG).elim fun _ hn =>
      witt_lift_ideal_vanishing (PrimeLocalAnalysis.padic_matrix_set_transform p) h_loc_6042 hI hn, α, ?_⟩
    obtain ⟨n, hn⟩ := hΔ α
    have hdvd := map_dvd WittVector.constantCoeff (map_dvd (aeval y) hn)
    rw [map_pow, map_mul, map_natCast, map_pow, map_mul] at hdvd
    exact isUnit_of_dvd_unit hdvd
      ((((is_unit_witt_nat_cast_of_not_dvd (PrimeLocalAnalysis.padic_matrix_set_transform p) S h_loc_6042).map _).mul hα).pow n)
  obtain ⟨P, exists_weighted_homogeneous_monic_relation, eva_108, h_loc_11455⟩ := h d p ((le_max_left _ _).trans_lt hp) x
    fun j => h_loc_7363 _ _ (hx j)
  exact ⟨P, exists_weighted_homogeneous_monic_relation, eva_108, fun S _ _ y hy => h_loc_11455 S y (h_loc_7363 S y hy)⟩

end ExplicitInequalities_1

end w_arith.AbelianHeights_1

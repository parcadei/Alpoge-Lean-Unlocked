module
public import P.PrimePowerFiberScaling_M78551
public import P.MapIntCastMul_M70789
public import P.FgAdjoinAndIsTranscendenceBasis_M91905
public import P.TorsionCoordinateFourierExpansion_M29212
public import P.PlaneInterpolationBound_M76427

@[expose] public section

namespace Corollaries_1.IterateUpperBound

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private theorem modular_expansion_const (p : ℕ) (c : ℂ) :
    has_modular_expansion p 0 (fun _ => c) (PowerSeries.C c) := by
  intro τ
  convert hasSum_single (0 : ℕ) _ using 1
  · simp
  · intro n hn
    simp [PowerSeries.coeff_C, hn]

private theorem has_modular_expansion_prod {ι : Type*} {p A : ℕ} (hp : 0 < p) (t : Finset ι)
    (f : ι → ℍ → ℂ) (φ : ι → PowerSeries ℂ) (h : ∀ i ∈ t, has_modular_expansion p A (f i) (φ i)) :
    has_modular_expansion p (t.card * A) (fun τ => ∏ i ∈ t, f i τ) (∏ i ∈ t, φ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using modular_expansion_const p 1
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    rw [Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h i (Finset.mem_insert_self i t)).mul hp
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem exists_finite_torsion_pair_witness (hS : valuation_condition) (blo_104 : modular_discriminant_surj_and_orbit_fibers) (p : ℕ) [Fact (1 < p)]
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ (s : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) (k m : ℕ) (c y : ℂ),
      (a, b) ∈ s ∧ 0 < k ∧ (∀ x ∈ s, x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2) ∧
      c ≠ 0 ∧ y ∈ prime_complex_subring p ∧ c * y = (p : ℂ) ^ m ∧
      ∀ τ, (∏ x ∈ s, (p : ℂ) ^ 24 * residue_pair_modular_value p x.1 x.2 τ) ^ k = c := by
  classical
  obtain ⟨s, k, c, is_unit_of_invertible_change, hk, hs, hc⟩ := residue_pair_expansion hS blo_104 p a b ha hb hab hab'
  have hp : 0 < p := (prime_power_fiber_scaling_of_one_lt p).pos
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), ∃ (β : PowerSeries ℂ) (r m : ℕ) (y : ℂ),
      x ∈ s → (∀ n, PowerSeries.coeff n β ∈ prime_complex_subring p) ∧
        has_modular_expansion p (2 * p) (fun τ => (p : ℂ) ^ 24 * residue_pair_modular_value p x.1 x.2 τ) β ∧
        y ∈ prime_complex_subring p ∧ (∀ N < r, PowerSeries.coeff N β = 0) ∧
        PowerSeries.coeff r β * y = (p : ℂ) ^ m := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨h1, h2, h3, h4⟩ := hs x hx
      obtain ⟨β, r, m, y, H⟩ := exists_integral_pair_expansion p x.1 x.2 h1 h2 h3 h4
      exact ⟨β, r, m, y, fun _ => H⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hx⟩
  choose β r m y hβ using parabolic_lie_automorphism_exp_of_nilpotent_ad
  have hfac : ∀ x, ∃ γ : PowerSeries ℂ, x ∈ s → β x = PowerSeries.X ^ r x * γ := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨γ, hγ⟩ := PowerSeries.X_pow_dvd_iff.2 (hβ x hx).2.2.2.1
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose γ hγ using hfac
  have hlead : ∀ x ∈ s, PowerSeries.coeff 0 (γ x) = PowerSeries.coeff (r x) (β x) := by
    intro x hx
    rw [hγ x hx]
    have := PowerSeries.coeff_X_pow_mul (γ x) (r x) 0
    rw [zero_add] at this
    exact this.symm
  have eva_108 : ∀ x ∈ s, PowerSeries.coeff (r x) (β x) ≠ 0 := by
    intro x hx h0
    have := (hβ x hx).2.2.2.2
    rw [h0, zero_mul] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne') this.symm
  set R := k * ∑ x ∈ s, r x with hR
  set G := (∏ x ∈ s, γ x) ^ k with hG
  set B := k * (s.card * (2 * p)) with hB
  have hFG : (∏ x ∈ s, β x) ^ k = PowerSeries.X ^ R * G := by
    rw [Finset.prod_congr rfl hγ, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_pow,
      ← pow_mul, mul_comm (∑ x ∈ s, r x) k]
  have hne_106 : PowerSeries.coeff 0 G = (∏ x ∈ s, PowerSeries.coeff (r x) (β x)) ^ k := by
    rw [hG, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, map_prod,
      Finset.prod_congr rfl fun x hx => by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hlead x hx]]
  have h_ne_zero_109 : PowerSeries.coeff 0 G ≠ 0 := by
    rw [hne_106]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 eva_108)
  have h1 : has_modular_expansion p B (fun _ => c) ((∏ x ∈ s, β x) ^ k) := by
    have H := (has_modular_expansion_prod hp s (fun x τ => (p : ℂ) ^ 24 * residue_pair_modular_value p x.1 x.2 τ) β
      fun x hx => (hβ x hx).2.1).pow hp k
    have h_loc_24996 : (fun τ => (∏ x ∈ s, (p : ℂ) ^ 24 * residue_pair_modular_value p x.1 x.2 τ) ^ k) = fun _ => c :=
      funext hc
    rw [h_loc_24996] at H
    exact H
  have h2 : has_modular_expansion p B (fun _ => c) (PowerSeries.X ^ B * PowerSeries.C c) := by
    have H := (modular_expansion_const p c).has_modular_expansion_shift B
    rwa [zero_add] at H
  have heq := h1.plane_interpolation_bound hp h2
  rw [hFG] at heq
  have h_loc_16179 := congrArg (PowerSeries.coeff R) heq
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C] at h_loc_16179
  simp only [le_refl, ite_true, Nat.sub_self] at h_loc_16179
  have combine_polynomial_atlases : c = PowerSeries.coeff 0 G := by
    split_ifs at h_loc_16179
    · exact h_loc_16179.symm
    · exact absurd h_loc_16179 h_ne_zero_109
    · exact absurd h_loc_16179 h_ne_zero_109
  refine ⟨s, k, k * ∑ x ∈ s, m x, c, (∏ x ∈ s, y x) ^ k, is_unit_of_invertible_change, hk, hs, ?_, ?_, ?_, hc⟩
  · rw [combine_polynomial_atlases]
    exact h_ne_zero_109
  · exact pow_mem (prod_mem fun x hx => (hβ x hx).2.2.1) k
  · rw [combine_polynomial_atlases, hne_106, ← mul_pow, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun x hx => (hβ x hx).2.2.2.2, Finset.prod_pow_eq_pow_sum, ← pow_mul,
      mul_comm]

end Corollaries_1.IterateUpperBound

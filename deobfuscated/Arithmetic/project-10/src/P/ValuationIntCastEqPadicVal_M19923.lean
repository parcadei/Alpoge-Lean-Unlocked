module

public import P.LocalIndex_M47790

@[expose] public section

namespace Corollaries_1

open Corollaries_1.ConductorCount_1 WeierstrassCurve

private theorem valuation_int_cast_eq_padic_val {p : ℕ} [Fact p.Prime] (n : ℤ) :
    (n : ℤ_[p]).valuation = padicValInt p n := by
  have h := PadicInt.valuation_coe (n : ℤ_[p])
  rw [PadicInt.coe_intCast, Padic.valuation_intCast] at h
  exact_mod_cast h.symm

private theorem local_index_bounds (hT : exists_variable_change_reduction_type) (hA : discr_valuation_bounds_of_reduction_type)
    (hL : sharp_szpiro_height_condition) (hAI : local_index_bounds_of_reduction_multiplicity) (hN : sharp_szpiro_uniform_bound)
    {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal_1 W) (p : ℕ) [Fact p.Prime] :
    1 ≤ localIndex_1 (W.baseChange ℤ_[p]) ∧
      localIndex_1 (W.baseChange ℤ_[p]) ≤ max 1 (padicValInt p W.Δ) := by
  obtain ⟨C, κ, hu, hκ⟩ := hT W p hΔ hW
  have h_loc_21985 : (C • W.baseChange ℤ_[p]).Δ = (W.Δ : ℤ_[p]) := by
    simp [variableChange_Δ, hu, baseChange, map_Δ]
  have eva_108 : (W.Δ : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hΔ
  rw [← hL p (W.baseChange ℤ_[p]) C]
  by_cases hI : ∃ n, κ = .h_arg_4673 n
  · obtain ⟨n, rfl⟩ := hI
    obtain ⟨h1, h2⟩ := hN p _ n hκ
    have hn : n ≤ padicValInt p W.Δ := by
      rw [← valuation_int_cast_eq_padic_val, ← PadicInt.mem_span_pow_iff_le_valuation _ eva_108,
        Ideal.mem_span_singleton, ← h_loc_21985]
      exact hκ.1
    exact ⟨h1, h2.trans (max_le (le_max_of_le_right hn) (le_max_left _ _))⟩
  · push Not at hI
    have hne' : (C • W.baseChange ℤ_[p]).Δ ≠ 0 := h_loc_21985 ▸ eva_108
    obtain ⟨h1, h2⟩ := hAI p _ κ hne' hκ hI
    have h3 := (hA p _ κ hne' hκ hI).2.1
    rw [h_loc_21985, valuation_int_cast_eq_padic_val] at h3
    exact ⟨h1, h2.trans ((min_le_right _ _).trans (le_max_of_le_right (by omega)))⟩

private noncomputable def weierstrass_ideal_bound (W : WeierstrassCurve ℤ) (n : ℕ) : ℕ :=
  if h : n.Prime then
    haveI : Fact n.Prime := ⟨h⟩
    localIndex_1 (W.baseChange ℤ_[n])
  else 1

private theorem prime_index_eq_local_index (W : WeierstrassCurve ℤ) {p : ℕ} [hp : Fact p.Prime] :
    weierstrass_ideal_bound W p = localIndex_1 (W.baseChange ℤ_[p]) := by
  simp [weierstrass_ideal_bound, hp.out]

theorem weierstrass_local_index_estimate : sharp_szpiro_conjecture_21 := by
  intro hT hA hL hAI hN W hΔ hW
  have hloc (p : ℕ) [Fact p.Prime] := local_index_bounds hT hA hL hAI hN hΔ hW p
  refine ⟨fun p _ ↦ hloc p, ?_⟩
  have hsupp : Function.mulSupport (fun p : {p : ℕ // p.Prime} ↦ weierstrass_ideal_bound W p) ⊆
      (W.Δ.natAbs.primeFactors.subtype Nat.Prime : Set {p : ℕ // p.Prime}) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_subtype, Nat.mem_primeFactors]
    refine ⟨p.2, ?_, Int.natAbs_ne_zero.mpr hΔ⟩
    by_contra hdvd
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    have h0 : padicValInt p W.Δ = 0 := padicValNat.eq_zero_of_not_dvd hdvd
    have h := hloc p
    rw [h0] at h
    exact hp (by dsimp only; rw [prime_index_eq_local_index]; omega)
  have hfin : tamagawaProduct_1 W = ∏ᶠ p : {p : ℕ // p.Prime}, weierstrass_ideal_bound W p :=
    finprod_congr fun p ↦ by simp [weierstrass_ideal_bound, p.2]
  rw [hfin, finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_subtype_eq_prod_filter (weierstrass_ideal_bound W),
    Finset.filter_true_of_mem fun p hp ↦ Nat.prime_of_mem_primeFactors hp,
    Nat.card_divisors (Int.natAbs_ne_zero.mpr hΔ)]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hpr⟩
  rw [prime_index_eq_local_index, Nat.factorization_def _ hpr]
  exact (hloc p).2.trans (max_le (Nat.le_add_left 1 _) (Nat.le_succ _))

end Corollaries_1

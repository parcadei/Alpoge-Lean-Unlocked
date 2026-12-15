module
public import P.UnitSmulProjectiveRepresentativeNeZero_M31525
public import P.WeierstrassFieldReduction_M98718
public import P.WeierstrassReductionConditionHolds_M58345

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField WeierstrassCurve Module

private theorem finite_place_order_mul_of_ne_zero {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    finite_place_order v (x * y) = finite_place_order v x + finite_place_order v y := by
  simp only [finite_place_order, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem finite_place_order_pow_2 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : finite_place_order v (x ^ n) = n * finite_place_order v x := by
  simp only [finite_place_order, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private theorem finite_place_order_prod_1 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, f i ≠ 0) : finite_place_order v (∏ i ∈ s, f i) = ∑ i ∈ s, finite_place_order v (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [finite_place_order]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons,
      finite_place_order_mul_of_ne_zero v (hf a (Finset.mem_cons_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

open Classical in
private theorem projective_torsion_order {F : Type} [Field F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) (he : torsion_basis_condition_1 W p e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, galois_action_on_points W σ (e a) = e (c • a)) (c : Option (ZMod p)) :
    addOrderOf (e (projective_representative_1 p c)) = p ∧
      ∀ σ, galois_action_on_points W σ (e (projective_representative_1 p c)) ∈ AddSubgroup.zmultiples (e (projective_representative_1 p c)) := by
  refine ⟨addOrderOf_eq_prime ?_ ?_, fun σ => ?_⟩
  · rw [← map_nsmul]
    have h : p • projective_representative_1 p c = 0 := by
      ext i
      simp
    rw [h, map_zero]
  · intro h
    have h0 : projective_representative_1 p c = 0 := he.1 (h.trans (map_zero e).symm)
    cases c with
    | none => simpa [projective_representative_1] using congrFun h0 1
    | some t => simpa [projective_representative_1] using congrFun h0 0
  · obtain ⟨c', hc'⟩ := hs σ
    rw [hc', ← ZMod.natCast_zmod_val c', Nat.cast_smul_eq_nsmul, map_nsmul]
    exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _
open Classical in
theorem scalar_torsion_action_uniform_bound (h_loc_17789 : torsion_basis_product_formula) {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) (he : torsion_basis_condition_1 W p e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, galois_action_on_points W σ (e a) = e (c • a)) :
    ∃ ρ : Option (ZMod p) → F, (∀ c, algebraMap F (AlgebraicClosure F) (ρ c) =
      torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p (e (projective_representative_1 p c))) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), ∑ c, finite_place_order v (ρ c) = -12 * finite_place_order v (p : F) := by
  have hpp : p.Prime := Fact.out
  choose ρ hρ using fun c => weierstrass_field_reduction weierstrass_reduction_condition_holds_5 weierstrass_prime_property F W p
    _ hpp (projective_torsion_order W p e he hs c).1 (projective_torsion_order W p e he hs c).2
  refine ⟨ρ, hρ, fun v => ?_⟩
  have height_bound_prod := torsion_product_prime_power_identity h_loc_17789 W p hΔ hp e he
  simp only [← hρ] at height_bound_prod
  have hF : (p : F) ^ (12 * (p - 1)) * ∏ c, ρ c ^ (p - 1) = 1 := by
    apply (algebraMap F (AlgebraicClosure F)).injective
    rw [map_mul, map_pow, map_natCast, map_prod, map_one]
    simpa only [map_pow] using height_bound_prod
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
  have hP : ∏ c, ρ c ^ (p - 1) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hF
    exact zero_ne_one hF
  have eva_108 : ∀ c, ρ c ^ (p - 1) ≠ 0 := fun c => Finset.prod_ne_zero_iff.mp hP c (Finset.mem_univ _)
  have h_loc_11950 := congrArg (finite_place_order v) hF
  rw [finite_place_order_mul_of_ne_zero v (pow_ne_zero _ hp0) hP, finite_place_order_pow_2,
    finite_place_order_prod_1 v _ _ fun c _ => eva_108 c] at h_loc_11950
  simp only [finite_place_order_pow_2, ← Finset.mul_sum] at h_loc_11950
  have h1 : ((p - 1 : ℕ) : ℤ) ≠ 0 := by have := hpp.two_le; omega
  have h2 : ((p - 1 : ℕ) : ℤ) * (12 * finite_place_order v (p : F) + ∑ c, finite_place_order v (ρ c)) = 0 := by
    have h3 : finite_place_order v (1 : F) = 0 := by simp [finite_place_order]
    rw [h3] at h_loc_11950
    rw [← h_loc_11950]
    push_cast
    ring
  have h4 := (mul_eq_zero.mp h2).resolve_left h1
  linarith

end Corollaries_1

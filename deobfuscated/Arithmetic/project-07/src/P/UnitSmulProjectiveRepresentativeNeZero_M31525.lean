module
public import P.ShortWeierstrassForm_M43139
public import P.WeierstrassPrimeProperty_M21724

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField WeierstrassCurve Module

private theorem unit_smul_projective_representative_ne_zero (p : ℕ) [Fact p.Prime] (c : Option (ZMod p))
    (k : (ZMod p)ˣ) : (k : ZMod p) • projective_representative_1 p c ≠ 0 := by
  intro h
  cases c with
  | none => simpa [projective_representative_1] using congrFun h 1
  | some t => simpa [projective_representative_1] using congrFun h 0

private theorem projective_representatives_cover_nonzero_vectors (p : ℕ) [Fact p.Prime] :
    Set.BijOn (fun arithmetic_analytic_parametrization_base_change : Option (ZMod p) × (ZMod p)ˣ => (arithmetic_analytic_parametrization_base_change.2 : ZMod p) • projective_representative_1 p arithmetic_analytic_parametrization_base_change.1)
      Set.univ (Finset.univ.erase (0 : Fin 2 → ZMod p) : Set (Fin 2 → ZMod p)) := by
  refine ⟨fun arithmetic_analytic_parametrization_base_change _ => ?_, fun arithmetic_analytic_parametrization_base_change _ h_arg_6736 _ h => ?_, fun v wed_100 => ?_⟩
  · simpa using unit_smul_projective_representative_ne_zero p arithmetic_analytic_parametrization_base_change.1 arithmetic_analytic_parametrization_base_change.2
  · obtain ⟨c, k⟩ := arithmetic_analytic_parametrization_base_change
    obtain ⟨c', k'⟩ := h_arg_6736
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    rcases c with _ | t <;> rcases c' with _ | t' <;>
      simp only [projective_representative_1, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_zero,
        mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.mk.injEq, true_and,
        reduceCtorEq, false_and, Units.ne_zero, Option.some.injEq] at h0 h1 ⊢
    · exact Units.ext h1
    · exact k'.ne_zero h0.symm
    · exact ⟨mul_left_cancel₀ k'.ne_zero (h0 ▸ h1), Units.ext h0⟩
  · have height_cons_one_le_sum : v ≠ 0 := by simpa using wed_100
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1
        exact height_cons_one_le_sum (funext fun i => by fin_cases i <;> simp [h0, h1])
      refine ⟨(none, Units.mk0  (v 1) h1), Set.mem_univ _, funext fun i => ?_⟩
      fin_cases i <;> simp [projective_representative_1, h0]
    · refine ⟨(some (v 1 / v    0), Units.mk0 (v 0) h0), Set.mem_univ _, funext fun i => ?_⟩
      fin_cases i <;> simp [projective_representative_1, mul_div_cancel₀ _ h0]

open Classical in
private theorem mem_torsion_image_iff {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W}
    (he : torsion_basis_condition_1 W p e) (T : weierstrass_representation_space W) :
    T ∈ (Finset.univ.erase (0 : Fin 2 → ZMod p)).image e ↔ p • T = 0 ∧ T ≠ 0 := by
  constructor
  · intro hT
    obtain ⟨v, wed_100, rfl⟩ := Finset.mem_image.mp hT
    refine ⟨?_, fun h => Finset.ne_of_mem_erase wed_100 (he.1 (h.trans (map_zero e).symm))⟩
    rw [← map_nsmul, show p • v = 0 from funext fun i => by simp, map_zero]
  · rintro ⟨h1, h2⟩
    obtain ⟨v, rfl⟩ := AddMonoidHom.mem_range.mp (he.2 T h1)
    exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr
      ⟨fun h => h2 (by rw [h, map_zero]), Finset.mem_univ _⟩, rfl⟩

open Classical in
private theorem torsion_product_basis_independent {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {e e' : (Fin 2 → ZMod p) →+ weierstrass_representation_space W}
    (he : torsion_basis_condition_1 W p e) (lie_bracket_eq_zero_of_ne : torsion_basis_condition_1 W p e') :
    ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), torsion_point_invariant _ p (e v) =
      ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), torsion_point_invariant _ p (e' v) := by
  rw [← Finset.prod_image he.1.injOn, ← Finset.prod_image lie_bracket_eq_zero_of_ne.1.injOn]
  congr 1
  ext T
  rw [mem_torsion_image_iff he, mem_torsion_image_iff lie_bracket_eq_zero_of_ne]

open Classical in
private theorem torsion_product_over_projective_lines {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W}
    (he : torsion_basis_condition_1 W p e) :
    ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), torsion_point_invariant _ p (e v) =
      ∏ c : Option (ZMod p), torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p
        (e (projective_representative_1 p c)) ^ (p - 1) := by
  have h_loc_11950 (u : Fin 2 → ZMod p) (hu : u ≠ 0) : addOrderOf (e u) = p := by
    refine addOrderOf_eq_prime ?_ fun h => hu (he.1 (h.trans (map_zero e).symm))
    rw [← map_nsmul, show p • u = 0 from funext fun i => by simp, map_zero]
  have hk (c : Option (ZMod p)) (k : (ZMod p)ˣ) :
      torsion_point_invariant _ p (e ((k : ZMod p) • projective_representative_1 p c)) = torsion_point_invariant _ p (e (projective_representative_1 p c)) := by
    have hc : projective_representative_1 p c ≠ 0 := by simpa using unit_smul_projective_representative_ne_zero p c 1
    refine weierstrass_prime_property _ _ p _ _ Fact.out (h_loc_11950 _ hc)
      (h_loc_11950 _ (unit_smul_projective_representative_ne_zero p c k))
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨(k : ZMod p).val, ?_⟩)
    rw [natCast_zsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have hb := projective_representatives_cover_nonzero_vectors p
  rw [← Finset.prod_nbij (s := Finset.univ) (fun arithmetic_analytic_parametrization_base_change => (arithmetic_analytic_parametrization_base_change.2 : ZMod p) • projective_representative_1 p arithmetic_analytic_parametrization_base_change.1)
    (fun arithmetic_analytic_parametrization_base_change _ => hb.mapsTo (Set.mem_univ arithmetic_analytic_parametrization_base_change)) (by simpa using hb.injOn) (by simpa using hb.surjOn)
    (fun _ _ => rfl), Finset.univ_product_univ.symm, Finset.prod_product]
  simp only [hk, Finset.prod_const, Finset.card_univ, ZMod.card_units]

open Classical in
theorem torsion_product_prime_power_identity (h_loc_17789 : torsion_basis_product_formula) {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) (he : torsion_basis_condition_1 W p e) :
    (p : AlgebraicClosure F) ^ (12 * (p - 1)) * ∏ c : Option (ZMod p),
      torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p (e (projective_representative_1 p c)) ^ (p - 1) = 1 := by
  obtain ⟨e', lie_bracket_eq_zero_of_ne, height_bound_prod⟩ := h_loc_17789 F W p hΔ hp
  rw [← torsion_product_over_projective_lines he, torsion_product_basis_independent he lie_bracket_eq_zero_of_ne]
  exact height_bound_prod

end Corollaries_1

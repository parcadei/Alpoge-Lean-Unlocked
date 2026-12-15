module
public import P.NumberFieldCoordinateCondition_M82179

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

private lemma finite_condition_mul_left {ι R : Type} [Field R] {y : ι → R} {I : Finset ι}
    (h : finite_family_additive_condition y I) {c : R} (hc : c ≠ 0) :
    finite_family_additive_condition (fun i => c * y i) I := by
  obtain ⟨hcard, eva_108, hsum, stable_subspace_of_commuting_span⟩ := h
  refine ⟨hcard, fun i hi => mul_ne_zero hc (eva_108 i hi), ?_, fun J blo_104 h_loc_4412 => ?_⟩
  · rw [← Finset.mul_sum, hsum, mul_zero]
  · rw [← Finset.mul_sum]
    exact mul_ne_zero hc (stable_subspace_of_commuting_span J blo_104 h_loc_4412)

private lemma prod_units_zpow_mem {K : Type} [Field K] [NumberField K]
    {T : Finset (FinitePlace K)} {k : ℕ} {γ : Fin k → Kˣ}
    (hγ : ∀ i, supported_at_places T (γ i : K)) (n : Fin k → ℤ) :
    supported_at_places T (prod_units_zpow γ n : K) := by
  refine ⟨Units.ne_zero _, fun v wed_100 => ?_⟩
  simp only [prod_units_zpow, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀]
  exact Finset.prod_eq_one fun i _ => by rw [(hγ i).2 v wed_100, one_zpow]

private lemma finite_support_div_units {K : Type} [Field K] [NumberField K]
    {T : Finset (FinitePlace K)} {u w : Kˣ} (hu : supported_at_places T (u : K))
    (hw : supported_at_places T (w : K)) : supported_at_places T ((u / w : Kˣ) : K) := by
  refine ⟨Units.ne_zero _, fun v wed_100 => ?_⟩
  rw [Units.val_div_eq_div_val, map_div₀, hu.2 v wed_100, hw.2 v wed_100, div_one]

theorem finite_polynomial_height_condition (A : ℕ → ℕ → ℕ) : polynomial_degree_bound_26 A := by
  intro h_loc_5209 h_loc_8282 K _ _ d hd T r k a β hβ n hn
  set y : Fin r → K := fun j => a j * (prod_units_zpow (β j) n : K) with hy
  obtain ⟨P, stable_subspace_of_commuting_span, hdisj, hcov⟩ := h_loc_5209 K (Fin r) y hn
  refine ⟨P, stable_subspace_of_commuting_span, hdisj, fun j hj => hcov j (mul_ne_zero hj (Units.ne_zero _)), ?_⟩
  intro I hI j₀ degree_budget j hj
  set x : Fin r → K := fun j' =>
    ((prod_units_zpow (β j') n / prod_units_zpow (β j₀) n : Kˣ) : K) with hx
  have hx₀ : x j₀ = 1 := by simp [hx]
  have h_loc_16510 : ∀ j' ∈ I, supported_at_places T (x j') := fun j' _ =>
    finite_support_div_units (prod_units_zpow_mem (hβ j') n)
      (prod_units_zpow_mem (hβ j₀) n)
  have hax : (fun j' => a j' * x j') =
      fun j' => ((prod_units_zpow (β j₀) n : K))⁻¹ * y j' := by
    funext j'
    simp only [hx, hy, Units.val_div_eq_div_val]
    ring
  have h_loc_18216 : finite_family_additive_condition (fun j' => a j' * x j') I := by
    rw [hax]
    exact finite_condition_mul_left (stable_subspace_of_commuting_span I hI) (inv_ne_zero (Units.ne_zero _))
  exact h_loc_8282 K d hd T r a x I j₀ degree_budget hx₀ h_loc_16510 h_loc_18216 j hj

end w_arith.Roth_1.Subspace_1

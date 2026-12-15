module
public import P.NumberFieldCoordinateCondition_M82179

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

private lemma finite_support_mono {K : Type} [Field K] [NumberField K]
    {T T' : Finset (FinitePlace K)} (hT : T ⊆ T') {x : K} (hx : supported_at_places T x) :
    supported_at_places T' x :=
  ⟨hx.1, fun v wed_100 => hx.2 v fun h => wed_100 (hT h)⟩

private lemma minimal_zero_sum_smul {ι K : Type} [Field K] {y z : ι → K} {I : Finset ι}
    {c : K} (hc : c ≠ 0) (hz : ∀ j ∈ I, z j = c * y j) (hy : finite_family_additive_condition y I) :
    finite_family_additive_condition z I := by
  obtain ⟨hcard, eva_108, hsum, hsub⟩ := hy
  have blo_104 : ∀ J ⊆ I, ∑ j ∈ J, z j = c * ∑ j ∈ J, y j := fun J hJI => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => hz j (hJI hj)
  refine ⟨hcard, fun j hj => ?_, ?_, fun J hJI h_loc_4412 => ?_⟩
  · rw [hz j hj]
    exact mul_ne_zero hc (eva_108 j hj)
  · rw [blo_104 I subset_rfl, hsum, mul_zero]
  · rw [blo_104 J hJI.subset]
    exact mul_ne_zero hc (hsub J hJI h_loc_4412)

private lemma prod_units_zpow_div {K : Type} [Field K] {k : ℕ} (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    prod_units_zpow γ n / prod_units_zpow δ n = ∏ i, (γ i / δ i) ^ n i := by
  unfold prod_units_zpow
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => (div_zpow (γ i) (δ i) (n i)).symm

theorem number_field_polynomial_bound_6 : polynomial_size_of_uniformity := by
  classical
  intro h_loc_7789 hfinite K _ _ r k a β I j₀ degree_budget
  choose T hT using fun j : Fin r => h_loc_7789 K (Fin k) fun i => β j i / β j₀ i
  refine (hfinite K (Finset.univ.biUnion T) r a I j₀ degree_budget).subset ?_
  rintro ρ ⟨n, stable_subspace_of_commuting_span, rfl⟩
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · simp [normalized_unit_products, degree_budget]
  · simp [normalized_unit_products, hj]
  · simp only [normalized_unit_products, hj, ↓reduceIte, prod_units_zpow_div]
    exact finite_support_mono (Finset.subset_biUnion_of_mem T (Finset.mem_univ j)) (hT j n)
  · refine minimal_zero_sum_smul (c := ((prod_units_zpow (β j₀) n)⁻¹ : Kˣ)) (Units.ne_zero _)
      (fun j hj => ?_) stable_subspace_of_commuting_span
    simp only [normalized_unit_products, hj, ↓reduceIte, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]
    ring

end w_arith.Roth_1.Subspace_1

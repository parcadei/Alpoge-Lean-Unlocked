import P.ContainsSpecialLinear_M70313
import P.CommuteOrBoundedCommonMultiple_M03498
import P.LieWordBoundOfInjectiveSumElim_M54676

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem submodule_condition_holds : submodule_condition := by
  intro ⟨_, hA⟩ hG hL hM L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch hc A
  have := hx.closed
  obtain ⟨g1, g2⟩ := hG Ω K x hx W G
  rw [hc.span] at g1 g2
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian A
  induction s using Finset.induction_on with
  | empty => simp [hc.bot.1, weighted_subspace_height_bot hA hx]
  | insert w s _ ih =>
  rw [Finset.coe_insert]
  by_cases hw : w ∈ Submodule.span K (s : Set W)
  · rwa [Submodule.span_insert_eq_span hw]
  rw [Submodule.span_insert, sup_comm]
  generalize Submodule.span K (s : Set W) = A at ih hw
  obtain ⟨M, hS⟩ := (hL L Ω K t x ht hx W G A w).1 hc.span hw
  obtain ⟨f, pair_eq_code_of_equality, f1⟩ := LinearMap.exists_extend_of_notMem (0 : A →ₗ[K] K) hw 1
  have transformed_component : ∀ z ∈ A, f z = 0 := fun z hz => LinearMap.congr_fun pair_eq_code_of_equality ⟨z, hz⟩
  have differential_height_of_truncation : w ∈ A ⊔ K ∙ w := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
  have dec : ∀ v ∈ A ⊔ K ∙ w, ∃ z ∈ A, v = f v • w + z := fun v wed_100 => by
    obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.1 wed_100
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨z, hz, by simp [transformed_component z hz, f1, add_comm]⟩
  have ker : (A ⊔ K ∙ w) ⊓ LinearMap.ker f = A := le_antisymm (fun v wed_100 => by
    obtain ⟨z, hz, e⟩ := dec v wed_100.1
    rwa [e, LinearMap.mem_ker.1 wed_100.2, zero_smul, zero_add]) fun z hz => ⟨Submodule.mem_sup_left hz, transformed_component z hz⟩
  have im : ∀ a, a ∈ (A ⊔ K ∙ w).map f := fun a => ⟨a • w, Submodule.smul_mem _ _ differential_height_of_truncation, by simp [f1]⟩
  have hU := bounded_subspace_mono hA hx g1 (le_top : A ⊔ K ∙ w ≤ ⊤)
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (hA.degree Ω K x hx W K K).derivation_ratio_eq_shift _ f _ hU
  obtain ⟨eva_104, definable_exists_finite_coefficient_data⟩ := (hA.degree Ω K x hx K K K).line _ _ 1 bracket_quadratic_form_le (im 1) one_ne_zero
  have e1 : (A ⊔ K ∙ w).map f = K ∙ (1 : K) :=
    le_antisymm (fun a _ => Submodule.mem_span_singleton.2 ⟨a, by simp⟩) fun a _ => im a
  have exists_valuation_comparison_family := hM L Ω K t x ht hx B hB M (fun p => (exists_factor_cyclic_quotient (affine_relation_bifiltration_transfer p.1 (G : Set W)) f (A ⊔ K ∙ w) 1)⁻¹) fun p u hu => by
    have iso := p.1.isEquiv_valuation_valuationSubring
    have scaled_observable_preserves_invariant_tensors : ∀ v, v ∈ pow_mul_mem_of_span_mul_le p.1.valuationSubring 1 (G : Set W) ↔ affine_relation_bifiltration_transfer p.1 (G : Set W) v ≤ 1 := fun v => by
      simp only [valuation_base_change_of_order_one, g2 p v trivial, iso.le_one_iff_le_one]
    have st : ∀ a, p.1 a * exists_factor_cyclic_quotient (affine_relation_bifiltration_transfer p.1 (G : Set W)) f (A ⊔ K ∙ w) 1 ≤ 1 ↔ p.1 a ≤ p.1 u := fun a => by
      rw [iso a u, hu, ← hS.2 _ (fun l => p.valuation_algebra_map_le_one _) a, ← period_pair_smul_1 (bracket_quadratic_form_le.1 p) a (im 1), smul_eq_mul, mul_one]
      refine ⟨fun h => ?_, fun ⟨z, hz, h⟩ => ?_⟩
      · obtain ⟨v, wed_100, rfl, e⟩ := ((hA.norm K W K p.1).period_pair_map _ f _ (hU.1 p)).2 a (im a)
        obtain ⟨z, hz, e'⟩ := dec v wed_100
        exact ⟨z, hz, e' ▸ (scaled_observable_preserves_invariant_tensors v).2 (e.trans_le h)⟩
      · have := derivation_valuation_div_le (ν := affine_relation_bifiltration_transfer p.1 (G : Set W)) f (add_mem (Submodule.smul_mem _ a differential_height_of_truncation) (Submodule.mem_sup_left hz))
        rw [show f (a • w + z) = a by simp [f1, transformed_component z hz]] at this
        exact this.trans ((scaled_observable_preserves_invariant_tensors _).1 h)
    obtain ⟨a, a0, ha⟩ := exists_nonzero_period_preimage (bracket_quadratic_form_le.1 p) (im 1) one_ne_zero
    have a1 : p.1 a ≠ 0 := by simpa using a0
    beta_reduce at ha
    rw [← ha] at st ⊢
    refine le_antisymm ?_ (map_inv₀ p.1 a ▸ (st a⁻¹).1 (by simp [a1]))
    rw [← one_div, le_div_iff₀ (zero_lt_iff.2 a1)]
    exact (st u).2 le_rfl
  have e2 : (fun p : AbsoluteValueExtensionPoint Ω x => eta_100 (exists_factor_cyclic_quotient (affine_relation_bifiltration_transfer p.1 (G : Set W)) f (A ⊔ K ∙ w) 1)⁻¹) =
      (-1 : ℝ) • fun p => eta_100 (exists_factor_cyclic_quotient (affine_relation_bifiltration_transfer p.1 (G : Set W)) f (A ⊔ K ∙ w) 1) := funext fun p => by simp [val_102]
  rw [e2, (hA.mean Ω K x hx).valuation_extension_condition_77.smul _ _ eva_104] at exists_valuation_comparison_family
  have spe_100 := (hc.step A w M hS).1.right hB (exi_113 K t)
  rw [map_sub, map_sub] at spe_100
  rw [ker, e1, definable_exists_finite_coefficient_data, bivariate_polynomial_size] at definable_formula_exists_arrays
  rw [Submodule.finrank_sup_span_singleton hw]
  push_cast
  linarith

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

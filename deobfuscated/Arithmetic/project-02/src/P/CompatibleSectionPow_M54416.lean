import P.CompatibleFieldSectionOne_M22669
noncomputable section
namespace w_arith.EffectiveForm_1
namespace PolynomialSubstitution_4
open MvPolynomial IntermediateFieldIndependence_2
open scoped Classical

theorem filtration_bound_sum (h_loc_13041 : intermediate_field_polynomial_condition_8) {K : Type} [Field K] [Algebra ℂ K] [IsCurveFunctionField ℂ K] {ι : Type} (s : Finset ι)
    (f : ι → K) (c : ℕ) (h : ∀ i, frobenius_filtration_independence_bound ℂ (f i) ≤ c) : frobenius_filtration_independence_bound ℂ (∑ i ∈ s, f i) ≤ s.card * c := by
  induction s using Finset.induction_on with
  | empty => simpa using (h_loc_13041 ℂ K).const 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    exact ((h_loc_13041 ℂ K).add _ _).trans (by linarith [h j])

theorem filtration_bound_prod (h_loc_13041 : intermediate_field_polynomial_condition_8) {K : Type} [Field K] [Algebra ℂ K] [IsCurveFunctionField ℂ K] {ι : Type} (s : Finset ι)
    (f : ι → K) (c : ℕ) (h : ∀ i, frobenius_filtration_independence_bound ℂ (f i) ≤ c) : frobenius_filtration_independence_bound ℂ (∏ i ∈ s, f i) ≤ s.card * c := by
  induction s using Finset.induction_on with
  | empty => simpa using (h_loc_13041 ℂ K).const 1
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    exact ((h_loc_13041 ℂ K).mul _ _).trans (by linarith [h j])

theorem finset_rec_unique {ι K : Type} (S f : Finset ι → K) (op : K → K → K) (g : ι → K) (h0 : f ∅ = S ∅)
    (hS : ∀ s j, j ∉ s → S (insert j s) = op (S s) (g j)) (hf : ∀ s j, j ∉ s → f (insert j s) = op (f s) (g j)) :
    f = S := by
  funext s
  induction s using Finset.induction_on with
  | empty => exact h0
  | insert j s hj ih => rw [hf _ _ hj, ih, hS _ _ hj]

section
variable (hD : PredicateClosureAxioms) (hT : AnalyticGraphCriterion) (hK : LocalSectionElimination)
variable {Γ : AnalyticLocalSection} {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates}
include hD hT hK

omit hT in
theorem compatible_finset_fold (hC : TranscendentalParameter Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (blo_104 : subgroup_growth_condition J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : coordinate_family_compatible Γ C J φ) (S : ∀ π x, Finset (J π) → (C π x).K) (op : ∀ π x, (C π x).K → (C π x).K → (C π x).K)
    (pri_108 : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) a b, compatible_field_section Γ' (ρ.transcendental_second_coordinate C) a → compatible_field_section Γ' (ρ.transcendental_second_coordinate C) b →
      compatible_field_section Γ' (ρ.transcendental_second_coordinate C) fun π x => op (ρ.par π) (ρ.pt x) (a π x) (b π x))
    (hu : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ), compatible_field_section Γ' (ρ.transcendental_second_coordinate C) fun π x => S (ρ.par π) (ρ.pt x) ∅)
    (hs : ∀ π x s j, j ∉ s → S π x (insert j s) = op π x (S π x s) (φ π x j))
    {e : Γ.P → ℕ} (cartan_sum_bracket_generators : SublatticeShiftAndTailConditions e) (hb : ∀ π x s, frobenius_filtration_independence_bound ℂ (S π x s) ≤ e π) :
    compatible_field_section Γ C fun π x => S π x Finset.univ := by
  refine hK.graph hC cartan_sum_bracket_generators (fun π x => hb π x _) fun Γ' ρ ψ hψ => ?_
  refine matrix_abs_value.congr (hK.ex (W := fun π => Finset (J (ρ.par π)))
    (R := fun π x f => f ∅ = S (ρ.par π) (ρ.pt x) ∅ ∧ (∀ sj : Finset (J (ρ.par π)) × J (ρ.par π), sj.2 ∉ sj.1 →
      f (insert sj.2 sj.1) = op (ρ.par π) (ρ.pt x) (f sj.1) (φ (ρ.par π) (ρ.pt x) sj.2)) ∧ ψ π x = f Finset.univ)
    (fun π => e (ρ.par π)) (hC.pull ρ) (cartan_sum_bracket_generators.comp ρ.inertia_action_of_finite_order) (fun π x f hf => ⟨f, fun s => ?_, hf⟩)
      fun Γ'' ρ' f hf => ?_)
    fun π x => ⟨fun h => ⟨S (ρ.par π) (ρ.pt x), rfl, fun sj hj => hs _ _ _ _ hj, h⟩, fun ⟨f, h0, h1, h2⟩ => ?_⟩
  · rw [finset_rec_unique (S (ρ.par π) (ρ.pt x)) f _ _ hf.1 (fun s j hj => hs _ _ s j hj) fun s j hj => hf.2.1 (s, j) hj]
    exact hb _ _ s
  · have A : matrix_abs_value Γ'' fun π x => f π x ∅ = S (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) ∅ :=
      hK.eq (hC.pull (ρ'.trans ρ)) (coordinate_family_compatible.pullback_of_parameter_condition hf (Hom.exists_root_reflection_matrix Γ'') fun _ => ∅) (hu Γ'' (ρ'.trans ρ))
    have B : matrix_abs_value Γ'' fun π x => ∀ sj : Finset (J (ρ.par (ρ'.par π))) × J (ρ.par (ρ'.par π)), sj.2 ∉ sj.1 →
        f π x (insert sj.2 sj.1) = op (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) (f π x sj.1)
          (φ (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) sj.2) :=
      hD.hom_bound (subgroup_growth_condition.witt_filtration_finset_prod (subgroup_growth_condition.adjoin_descent (blo_104.comp (ρ'.trans ρ).inertia_action_of_finite_order)) (blo_104.comp (ρ'.trans ρ).inertia_action_of_finite_order)) fun h_arg_12648 h_loc_2488 sj =>
        matrix_abs_value.congr (hD.imp (hD.pure (Γ := h_arg_12648) fun π => (sj π).2 ∉ (sj π).1)
          (hK.eq (hC.pull (h_loc_2488.trans (ρ'.trans ρ))) (coordinate_family_compatible.pullback_of_parameter_condition hf h_loc_2488 fun π => insert (sj π).2 (sj π).1)
            (pri_108 h_arg_12648 (h_loc_2488.trans (ρ'.trans ρ)) _ _ (coordinate_family_compatible.pullback_of_parameter_condition hf h_loc_2488 fun π => (sj π).1)
              (coordinate_family_compatible.pullback_of_parameter_condition hφ (h_loc_2488.trans (ρ'.trans ρ)) fun π => (sj π).2)))) fun _ _ => Iff.rfl
    have has_scaled_derivative_denominators : matrix_abs_value Γ'' fun π x => ψ (ρ'.par π) (ρ'.pt x) = f π x Finset.univ :=
      hK.eq (hC.pull (ρ'.trans ρ)) (hψ.pull ρ') (coordinate_family_compatible.pullback_of_parameter_condition hf (Hom.exists_root_reflection_matrix Γ'') fun _ => Finset.univ)
    exact matrix_abs_value.congr (hD.and A (hD.and B has_scaled_derivative_denominators)) fun _ _ => Iff.rfl
  · rw [h2, finset_rec_unique (S (ρ.par π) (ρ.pt x)) f _ _ h0 (fun s j hj => hs _ _ s j hj) fun s j hj => h1 (s, j) hj]

theorem compatible_field_section_sum (h_loc_13041 : intermediate_field_polynomial_condition_8) (hC : TranscendentalParameter Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (blo_104 : subgroup_growth_condition J)
    {φ : ∀ π x, J π → (C π x).K} (hφ : coordinate_family_compatible Γ C J φ) : compatible_field_section Γ C fun π x => ∑ j, φ π x j := by
  obtain ⟨c, scaled_matrix_product_expansion, hc⟩ := hφ.1
  obtain ⟨c', h_arg_14254, hc'⟩ := scaled_matrix_product_expansion.exists_uniform_eventual_bound
  exact compatible_finset_fold hD hK hC blo_104 hφ (fun π x s => ∑ j ∈ s, φ π x j) (fun _ _ a b => a + b)
    (fun _ ρ _ _ ha hb => hK.add (hC.pull ρ) ha hb)
    (fun _ ρ => compatible_field_section.congr (compatible_field_section_zero hT hK (hC.pull ρ)) fun _ _ => Finset.sum_empty)
    (fun π x s j hj => by rw [Finset.sum_insert hj, add_comm]) (blo_104.2.mul h_arg_14254) fun π x s =>
      (filtration_bound_sum h_loc_13041 s _ _ fun j => (hc ⟨π, j⟩ x).trans (hc' π j)).trans
        (Nat.mul_le_mul_right _ ((Finset.card_le_univ s).trans Nat.card_eq_fintype_card.ge))

theorem compatible_field_section_prod (h_loc_13041 : intermediate_field_polynomial_condition_8) (hC : TranscendentalParameter Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (blo_104 : subgroup_growth_condition J)
    {φ : ∀ π x, J π → (C π x).K} (hφ : coordinate_family_compatible Γ C J φ) : compatible_field_section Γ C fun π x => ∏ j, φ π x j := by
  obtain ⟨c, scaled_matrix_product_expansion, hc⟩ := hφ.1
  obtain ⟨c', h_arg_14254, hc'⟩ := scaled_matrix_product_expansion.exists_uniform_eventual_bound
  exact compatible_finset_fold hD hK hC blo_104 hφ (fun π x s => ∏ j ∈ s, φ π x j) (fun _ _ a b => a * b)
    (fun _ ρ _ _ ha hb => hK.mul (hC.pull ρ) ha hb)
    (fun _ ρ => compatible_field_section.congr (compatible_field_section_one hT hK (hC.pull ρ)) fun _ _ => Finset.prod_empty)
    (fun π x s j hj => by rw [Finset.prod_insert hj, mul_comm]) (blo_104.2.mul h_arg_14254) fun π x s =>
      (filtration_bound_prod h_loc_13041 s _ _ fun j => (hc ⟨π, j⟩ x).trans (hc' π j)).trans
        (Nat.mul_le_mul_right _ ((Finset.card_le_univ s).trans Nat.card_eq_fintype_card.ge))

theorem compatible_section_pow (h_loc_13041 : intermediate_field_polynomial_condition_8) (hC : TranscendentalParameter Γ C) {φ : ∀ π x, (C π x).K} (hφ : compatible_field_section Γ C φ) {n : Γ.P → ℕ}
    (first_factor_relation_of_product : SublatticeShiftAndTailConditions n) : compatible_field_section Γ C fun π x => φ π x ^ n π :=
  compatible_field_section.congr (compatible_field_section_prod hD hT hK h_loc_13041 hC (subgroup_growth_condition.fin first_factor_relation_of_product) (φ := fun π x _ => φ π x) (coordinate_family_compatible.intro fun _ ρ _ => hφ.pull ρ))
    fun _ _ => (Fin.prod_const _ _).symm

theorem compatible_section_pow_1 (h_loc_13041 : intermediate_field_polynomial_condition_8) (hC : TranscendentalParameter Γ C) {φ : ∀ π x, (C π x).K} (hφ : compatible_field_section Γ C φ) {n : Γ.P → ℤ}
    (first_factor_relation_of_product : SublatticeShiftAndTailConditions n) : compatible_field_section Γ C fun π x => φ π x ^ n π :=
  compatible_field_section.congr (hK.mul hC (compatible_section_pow hD hT hK h_loc_13041 hC hφ (first_factor_relation_of_product.primrec_nat_abs.hei_100 fun π => by omega))
    (hK.inv hC (compatible_section_pow hD hT hK h_loc_13041 hC hφ (first_factor_relation_of_product.primrec_nat_abs.hei_100 fun π => by omega)))) fun _ _ => zpow_eq_mul_inv_to_nat _ _

theorem compatible_section_of_pair_family (h_loc_13041 : intermediate_field_polynomial_condition_8) (hC : TranscendentalParameter Γ C) {φ ψ : ∀ π x, (C π x).K} {y : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    {D : Γ.P → ℕ} (packing_degree_bound_1 : SublatticeShiftAndTailConditions D) (hφ : compatible_field_section Γ C φ) (hψ : compatible_field_section Γ C ψ) (hy : parameterized_family_condition Γ (fun _ => ℕ × ℕ) y) :
    compatible_field_section Γ C fun π x => aeval ![φ π x, ψ π x] (cont_diff_and_polynomial_of_linear_generators (D π) (y π x)) := by
  have blo_104 : subgroup_growth_condition fun π => Fin (D π + 1) × Fin (D π + 1) :=
    (subgroup_growth_condition.fin (packing_degree_bound_1.add (SublatticeShiftAndTailConditions.const 1))).witt_filtration_finset_prod (subgroup_growth_condition.fin (packing_degree_bound_1.add (SublatticeShiftAndTailConditions.const 1)))
  refine compatible_field_section.congr (compatible_field_section_sum hD hT hK h_loc_13041 hC blo_104 (φ := fun π x j => algebraMap ℂ _ (y π x ((j.1 : ℕ), (j.2 : ℕ))) *
    φ π x ^ (j.1 : ℕ) * ψ π x ^ (j.2 : ℕ)) (coordinate_family_compatible.intro fun Γ' ρ j => ?_)) fun π x => ?_
  · have t1 : SublatticeShiftAndTailConditions fun π => ((j π).1 : ℕ) := (packing_degree_bound_1.comp ρ.inertia_action_of_finite_order).hei_100 fun π => Nat.lt_succ_iff.mp (j π).1.isLt
    have t2 : SublatticeShiftAndTailConditions fun π => ((j π).2 : ℕ) := (packing_degree_bound_1.comp ρ.inertia_action_of_finite_order).hei_100 fun π => Nat.lt_succ_iff.mp (j π).2.isLt
    exact hK.mul (hC.pull ρ) (hK.mul (hC.pull ρ) (hK.const (hC.pull ρ)
      (parameterized_family_condition.pullback_of_parameter_condition hy ρ fun π => (((j π).1 : ℕ), ((j π).2 : ℕ)))) (compatible_section_pow hD hT hK h_loc_13041 (hC.pull ρ) (hφ.pull ρ) t1))
        (compatible_section_pow hD hT hK h_loc_13041 (hC.pull ρ) (hψ.pull ρ) t2)
  · simp only [cont_diff_and_polynomial_of_linear_generators, map_sum, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    rw [Finset.sum_product, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]

end
end PolynomialSubstitution_4
end w_arith.EffectiveForm_1


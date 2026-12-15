module
public import P.DegreeMapDomain_M53249
public import P.RationalEvalOfProjectiveValuation_M62531

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

private theorem algebra_map_smul_tower (c : F) (x : K) :
    algebraMap K L (c • x) = algebraMap F k c • algebraMap K L x := by
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def,
    ← IsScalarTower.algebraMap_apply]

theorem ResidueIndependentFamily.linear_combination_mem_iff_coeff_mem {ι : Type} [Fintype ι] {u : ι → K}
    (hu : R.ResidueIndependentFamily fun i => algebraMap K L (u i)) (c : ι → F) :
    algebraMap K L (∑ i, c i • u i) ∈ R.W ↔ ∀ i, algebraMap F L (c i) ∈ R.W := by
  rw [map_sum]
  simp only [algebra_map_smul_tower (k := k)]
  rw [hu.sum_smul_mem_iff_coeff_mem Finset.univ fun i => algebraMap F k (c i)]
  simp only [Finset.mem_univ, true_implies, ValuationSubring.mem_comap,
    ← IsScalarTower.algebraMap_apply]

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {sp : PadicComplexValuation k L → PadicComplexValuation analytic_growth_bound_of_local_estimates ArithmeticCompatibility} {D : Isr_100 k L}

variable (F) in
theorem specialization_place_condition.point_transfer_of_specialization (commuting_matrix_polynomial_relation : R.specialization_place_condition sp) (h : R.PointTransferHypotheses)
    (hD : 2 * (prime_matrix_condition_of_siegel_geometry k L : ℤ) - 1 ≤ D.degree) {ι : Type} {u : ι → K} (hu : ∀ i, algebraMap K L (u i) ∈ galois_double_theta_translate D)
    (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hs : galois_double_theta_translate (D.mapDomain sp) ≤ Submodule.span analytic_growth_bound_of_local_estimates (Set.range fun i => R.exists_surjective_residue_map_1 (algebraMap K L (u i))))
    {f : K} (hf : algebraMap K L f ∈ galois_double_theta_translate D) (h_mem_1994 : algebraMap K L f ∈ R.W) :
    ∃ c : ι →₀ F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = c.sum fun i a => a • u i := by
  classical
  obtain ⟨κ, a, ha, hlo_136, hli⟩ :=
    exists_linearIndependent' analytic_growth_bound_of_local_estimates fun i => R.exists_surjective_residue_map_1 (algebraMap K L (u i))
  have hon : R.ResidueIndependentFamily fun j => algebraMap K L (u (a j)) := ⟨fun j => hW (a j), hli⟩
  have h_le_7875 : Submodule.span k (Set.range fun j => algebraMap K L (u (a j))) ≤ galois_double_theta_translate D :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hu (a j))
  have : FiniteDimensional k (Submodule.span k (Set.range fun j => algebraMap K L (u (a j)))) :=
    Submodule.finiteDimensional_of_le h_le_7875
  have hres : R.arithmetic_submodule (Submodule.span k (Set.range fun j => algebraMap K L (u (a j)))) =
      galois_double_theta_translate (D.mapDomain sp) := by
    rw [hon.reduction_span_of_residue_independent]
    refine le_antisymm (Submodule.span_le.mpr ?_) (hs.trans_eq hlo_136.symm)
    rintro _ ⟨j, rfl⟩
    exact commuting_matrix_polynomial_relation D _ (hu (a j))
  have hS : Submodule.span k (Set.range fun j => algebraMap K L (u (a j))) = galois_double_theta_translate D := by
    refine Submodule.eq_of_le_of_finrank_eq h_le_7875 ?_
    obtain ⟨t, ht⟩ := h.exists_dedekind_data
    rw [← (ht.finrank_base_change_eq _).2, hres]
    exact h.residual_map_domain_eq hD
  have h_inj_66 : f ∈ Submodule.span F (Set.range fun j => u (a j)) :=
    mem_span_of_map_mem_span_1 (k := k) (L := L) (u := fun j => u (a j)) (hS ▸ hf)
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h_inj_66
  have is_unit_of_matrix_base_change : algebraMap K L f =
      ∑ j ∈ d.support, algebraMap F k (d j) • algebraMap K L (u (a j)) := by
    rw [← hd, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => algebra_map_smul_tower _ _
  have hint : ∀ j ∈ d.support, algebraMap F k (d j) ∈ R.base_valuation_subring :=
    (hon.sum_smul_mem_iff_coeff_mem _ _).mp (is_unit_of_matrix_base_change ▸ h_mem_1994)
  refine ⟨Finsupp.embDomain ⟨a, ha⟩ d, fun i => ?_, ?_⟩
  · by_cases h0 : Finsupp.embDomain ⟨a, ha⟩ d i = 0
    · rw [h0, map_zero]
      exact R.W.zero_mem
    rw [← Ne, ← Finsupp.mem_support_iff, Finsupp.support_embDomain, Finset.mem_map] at h0
    obtain ⟨j, hj, rfl⟩ := h0
    have := hint j hj
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at this
    rwa [Finsupp.embDomain_apply_self]
  · rw [Finsupp.sum_embDomain]
    exact hd.symm

variable (F) in
theorem specialization_place_condition.theta_translate_integrality (commuting_matrix_polynomial_relation : R.specialization_place_condition sp) (h : R.PointTransferHypotheses)
    (hD : 2 * (prime_matrix_condition_of_siegel_geometry k L : ℤ) - 1 ≤ D.degree) {ι : Type} [Fintype ι] {u : ι → K}
    (hu : ∀ i, algebraMap K L (u i) ∈ galois_double_theta_translate D) (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hs : galois_double_theta_translate (D.mapDomain sp) ≤ Submodule.span analytic_growth_bound_of_local_estimates (Set.range fun i => R.exists_surjective_residue_map_1 (algebraMap K L (u i))))
    {f : K} (hf : algebraMap K L f ∈ galois_double_theta_translate D) (h_mem_1994 : algebraMap K L f ∈ R.W) :
    ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • u i := by
  obtain ⟨c, hc, hfc⟩ := commuting_matrix_polynomial_relation.point_transfer_of_specialization F h hD hu hW hs hf h_mem_1994
  exact ⟨c, hc, by rw [hfc, Finsupp.sum_fintype _ _ fun i => zero_smul F (u i)]⟩

theorem specialization_place_condition.exists_basis_of_residue_generation (commuting_matrix_polynomial_relation : R.specialization_place_condition sp) (h : R.ResidueFieldGeneration K)
    (hD : 2 * (prime_matrix_condition_of_siegel_geometry k L : ℤ) - 1 ≤ D.degree) {E : Submodule F K}
    (hE : Submodule.span k (algebraMap K L '' (E : Set K)) = galois_double_theta_translate D) :
    ∃ e : Basis (Fin (finrank F E)) F E, (R.ResidueIndependentFamily fun a => algebraMap K L (e a)) ∧
      Submodule.span analytic_growth_bound_of_local_estimates (Set.range fun a => R.exists_surjective_residue_map_1 (algebraMap K L (e a))) = galois_double_theta_translate (D.mapDomain sp) := by
  have hmem : ∀ x ∈ E, algebraMap K L x ∈ galois_double_theta_translate D := fun x hx =>
    hE ▸ Submodule.subset_span ⟨x, hx, rfl⟩
  have : FiniteDimensional F E := by
    let b := Basis.ofVectorSpace F E
    have hli : LinearIndependent k fun i => algebraMap K L ((b i : E) : K) :=
      linear_independent_algebra_map k L
        (b.linearIndependent.map' E.subtype (Submodule.ker_subtype E))
    have h_linIndep_29 : LinearIndependent k fun i => (⟨_, hmem _ (b i).2⟩ : galois_double_theta_translate D) :=
      LinearIndependent.of_comp (galois_double_theta_translate D).subtype hli
    have := h_linIndep_29.finite_of_isNoetherian
    exact Module.Finite.of_basis b
  obtain ⟨e, he⟩ := h.exists_residue_independent_basis E
  have hlo_136 : Submodule.span k (Set.range fun a => algebraMap K L (e a : K)) = galois_double_theta_translate D := by
    rw [← hE]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, (e a).2, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : x = ∑ a, e.repr ⟨x, hx⟩ a • (e a : K) := by
        have hsum := congrArg Subtype.val (e.sum_repr ⟨x, hx⟩)
        rw [Submodule.coe_sum] at hsum
        simp only [Submodule.coe_smul] at hsum
        exact hsum.symm
      rw [hx', map_sum]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [algebra_map_smul_tower (k := k)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  refine ⟨e, he, ?_⟩
  rw [← he.reduction_span_of_residue_independent, hlo_136, commuting_matrix_polynomial_relation.theta_translate_map_domain h.point_transfer_of_ordered_family_iso hD]

theorem specialization_place_condition.residue_generation_specialization (commuting_matrix_polynomial_relation : R.specialization_place_condition sp) (h : R.ResidueFieldGeneration K)
    (hD : 2 * (prime_matrix_condition_of_siegel_geometry k L : ℤ) - 1 ≤ D.degree) {E : Submodule F K}
    (hE : Submodule.span k (algebraMap K L '' (E : Set K)) = galois_double_theta_translate D) {ι : Type} [Fintype ι] {u : ι → K}
    (hu : ∀ i, u i ∈ E) (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hgen : ∀ f ∈ E, algebraMap K L f ∈ R.W →
      ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • u i) :
    Submodule.span analytic_growth_bound_of_local_estimates (Set.range fun i => R.exists_surjective_residue_map_1 (algebraMap K L (u i))) = galois_double_theta_translate (D.mapDomain sp) := by
  obtain ⟨e, he, hlo_136⟩ := commuting_matrix_polynomial_relation.exists_basis_of_residue_generation h hD hE
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact commuting_matrix_polynomial_relation D _ (hE ▸ Submodule.subset_span ⟨u i, hu i, rfl⟩)
  rw [← hlo_136, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, hc, hce⟩ := hgen (e a) (e a).2 (he.mem a)
  have hm : ∀ i ∈ Finset.univ, algebraMap K L (c i • u i) ∈ R.W ∧
      R.exists_surjective_residue_map_1 (algebraMap K L (c i • u i)) =
        R.constant_growth_data (algebraMap F k (c i)) • R.exists_surjective_residue_map_1 (algebraMap K L (u i)) := by
    intro i _
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact mul_mem_and_residue_eq_smul (mem_iff_valuation_le_one.mp (hc i)) (hW i)
  simp only [SetLike.mem_coe]
  rw [hce, map_sum, residue_sum fun i hi => (hm i hi).1]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [(hm i hi).2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1

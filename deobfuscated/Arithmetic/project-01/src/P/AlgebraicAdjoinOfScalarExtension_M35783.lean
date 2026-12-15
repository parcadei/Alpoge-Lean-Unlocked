module
public import P.ResidueCompEq_M50386

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual IsLocalRing Polynomial arithmetic_scheme_data integral_dual_tangent_family_criterion
open scoped NNReal

namespace valuation_tuple_bound_1
variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra base_field F] [Algebra base_field E] [Algebra base_field Ω]
  (s : AbsoluteValueExtensionPoint) (w : Valuation Ω ℝ≥0) (a : F →ₐ[base_field] Ω) (b : E →ₐ[base_field] Ω)

theorem algebraic_adjoin_of_scalar_extension {k K Y : Type} [Field k] [Field K] [Field Y] [Algebra k K] [Algebra K Y]
    [Algebra k Y] [IsScalarTower k K Y] (S : Set Y) {y : Y} (h : IsAlgebraic (Algebra.adjoin k S) y) :
    IsAlgebraic (Algebra.adjoin K S) y := by
  have hle : Algebra.adjoin k S ≤ (Algebra.adjoin K S).restrictScalars k :=
    Algebra.adjoin_le fun z hz => (Subalgebra.mem_restrictScalars k).2 (Algebra.subset_adjoin hz)
  let φ : Algebra.adjoin k S →+* Algebra.adjoin K S :=
    { toFun := fun z => ⟨z, (Subalgebra.mem_restrictScalars k).1 (hle z.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (Algebra.adjoin k S) (Algebra.adjoin K S) := φ.toAlgebra
  haveI : IsScalarTower (Algebra.adjoin k S) (Algebra.adjoin K S) Y := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact h.extendScalars fun z z' hz => Subtype.ext (show (z : Y) = z' from congrArg Subtype.val hz)

theorem algebraic_independent_of_algebraic_generators {K Y : Type} [Field K] [Field Y] [Algebra K Y] {g : ℕ}
    (u t : Fin g → Y) (hu : AlgebraicIndependent K u)
    (halg : ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range t)) (u i)) : AlgebraicIndependent K t := by
  set M := AlgebraicIndependent.matroid K Y
  have hI : M.Indep (Set.range u) :=
    AlgebraicIndependent.matroid_indep_iff.2 ((algebraicIndependent_subtype_range hu.injective).2 hu)
  have h_mem_1736 : Set.range u ⊆ M.closure (Set.range t) := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact halg i
  have h3 : (Set.range u).encard ≤ M.eRk (Set.range t) := by
    rw [← Matroid.eRk_closure_eq]
    exact hI.encard_le_eRk_of_subset h_mem_1736
  have hu' : (Set.range u).encard = (Set.univ : Set (Fin g)).encard := by
    rw [← Set.image_univ]
    exact hu.injective.encard_image _
  have ht' : (Set.univ.image t).encard ≤ (Set.univ : Set (Fin g)).encard := Set.encard_image_le _ _
  rw [Set.image_univ] at ht'
  have h4 := M.eRk_le_encard (Set.range t)
  have hfin : (Set.univ : Set (Fin g)).encard ≠ ⊤ := Set.encard_ne_top_iff.2 Set.finite_univ
  have heq : (Set.range t).encard = (Set.univ : Set (Fin g)).encard := le_antisymm ht' (hu' ▸ h3.trans h4)
  have hrk : M.eRk (Set.range t) = (Set.range t).encard := le_antisymm h4 (heq ▸ hu' ▸ h3)
  have hS : M.Indep (Set.range t) := (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range t)).2 hrk
  have hinj : Function.Injective t := by
    rw [← Set.injOn_univ]
    refine Set.Finite.injOn_of_encard_image_eq Set.finite_univ ?_
    rw [Set.image_univ]
    exact heq
  exact (algebraicIndependent_subtype_range hinj).1 (AlgebraicIndependent.matroid_indep_iff.1 hS)

theorem independent_triple_of_coordinate_change (h_loc_11879 : independent_triple_valuation_condition) (hW : valuation_compatible s w) (g : ℕ) (T : Fin g → F)
    (hch : valuation_extension_compatible_1 s g (map_of_equiv_add_smul w a)) (hG : valued_embedding_condition b w (a ∘ T)) : IndependentTriple s w a b := by
  obtain ⟨relation_witness_compatible, hme_102⟩ := hch
  have hcF := valuation_map_base_field s w a hW
  have h_loc_15537 := valuation_map_base_field s w b hW
  letI h_loc_19442 : Algebra (extension_carrier s) (ResidueField (map_of_equiv_add_smul w a).valuationSubring) := residue_field_algebra_1 s (map_of_equiv_add_smul w a) hcF
  letI h_arg_9176 : Algebra (extension_carrier s) (ResidueField w.valuationSubring) := residue_field_algebra_1 s w hW.1
  letI h_loc_17204 : Algebra (ResidueField (map_of_equiv_add_smul w b).valuationSubring) (ResidueField w.valuationSubring) :=
    residue_field_comap_algebra w (b : E →+* Ω)
  letI iK : Algebra (extension_carrier s) (ResidueField (map_of_equiv_add_smul w b).valuationSubring) := residue_field_algebra_1 s (map_of_equiv_add_smul w b) h_loc_15537
  haveI : IsScalarTower (extension_carrier s) (ResidueField (map_of_equiv_add_smul w b).valuationSubring)
      (ResidueField w.valuationSubring) := IsScalarTower.of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := residue_surjective c
    change residue _ (polynomial_constant_hom s w hW.1 c) = residue _ (comap_valuation_subring_hom w (b : E →+* Ω) (polynomial_constant_hom s (map_of_equiv_add_smul w b) h_loc_15537 c))
    congr 1
    exact Subtype.ext (b.commutes c).symm
  haveI := extension_field_algebraically_closed s
  let a' : ResidueField (map_of_equiv_add_smul w a).valuationSubring →ₐ[extension_carrier s] ResidueField w.valuationSubring :=
    { ResidueField.map (comap_valuation_subring_hom w (a : F →+* Ω)) with
      commutes' := fun c => by
        obtain ⟨c, rfl⟩ := residue_surjective c
        change residue _ (comap_valuation_subring_hom w (a : F →+* Ω) (polynomial_constant_hom s (map_of_equiv_add_smul w a) hcF c)) = residue _ (polynomial_constant_hom s w hW.1 c)
        congr 1
        exact Subtype.ext (a.commutes c) }
  have ha' : ∀ (y : F) (hy : map_of_equiv_add_smul w a y ≤ 1), a' (residue _ ⟨y, hy⟩) = residue _ ⟨a y, hy⟩ :=
    fun y hy => ResidueField.map_residue _ _
  have h_le_6763 : ∀ i, map_of_equiv_add_smul w a (relation_witness_compatible i) ≤ 1 := hme_102.frame.mem
  set scaled_matrix_product_expansion := residue_coordinates_1 (map_of_equiv_add_smul w a) relation_witness_compatible h_le_6763
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin (extension_carrier s) (Set.range scaled_matrix_product_expansion))
      (ResidueField (map_of_equiv_add_smul w a).valuationSubring) := ⟨fun y => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := residue_surjective y
    obtain ⟨q, hq, h0, h1⟩ := hme_102.valuation_growth_of_transcendental x hx
    exact integral_polynomial_valuation_bound s (map_of_equiv_add_smul w a) hcF relation_witness_compatible h_le_6763 hme_102.pow_dvd_of_mem_sup_span hx q
      (fun i => (Subfield.closure_le (t := (IntermediateField.adjoin base_field (Set.range relation_witness_compatible)).toSubfield).2
        (IntermediateField.subset_adjoin base_field _) (hq i).1)) (fun i => (hq i).2) h0 h1⟩
  have h_le_4924 : ∀ i, w (a (T i)) ≤ 1 := fun i => by
    letI := (b : E →+* Ω).toAlgebra
    have h := hG (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton] at h
    simp at h
    exact h.le
  have hind := integral_tuple_valuation_condition w (b : E →+* Ω) (a ∘ T) h_le_4924 hG
  have h_le_609 : ∀ i, w ((a ∘ relation_witness_compatible) i) ≤ 1 := h_le_6763
  have h_loc_8900 : IntegralValuationPresentation s.v w (a ∘ relation_witness_compatible) := fun P => by
    have h := hme_102.pow_dvd_of_mem_sup_span P
    change w (a (MvPolynomial.aeval relation_witness_compatible P)) = _ at h
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h
  have hres : residue_coordinates_1 w (a ∘ relation_witness_compatible) h_le_609 = a' ∘ scaled_matrix_product_expansion := funext fun j => (ha' (relation_witness_compatible j) (h_le_6763 j)).symm
  have halg : ∀ i, IsAlgebraic (Algebra.adjoin (ResidueField (map_of_equiv_add_smul w b).valuationSubring)
      (Set.range (a' ∘ scaled_matrix_product_expansion))) (residue_coordinates_1 w (a ∘ T) h_le_4924 i) := fun i => by
    obtain ⟨q, hq, h0, h1⟩ := hme_102.valuation_growth_of_transcendental (T i) (h_le_4924 i)
    have nonvanishing_on_closed_ball_of_frequently : Subfield.closure (Set.range relation_witness_compatible) ≤
        (IntermediateField.adjoin base_field (Set.range (a ∘ relation_witness_compatible))).toSubfield.comap (a : F →+* Ω) :=
      Subfield.closure_le.2 fun _ ⟨j, hj⟩ => hj ▸ IntermediateField.subset_adjoin base_field _ ⟨j, rfl⟩
    have he : ∀ p : F[X], (p.map (a : F →+* Ω)).eval (a (T i)) = a (p.eval (T i)) := fun p => by
      rw [Polynomial.eval_map]
      exact Polynomial.eval₂_hom (a : F →+* Ω) (T i)
    have hs := integral_polynomial_valuation_bound s w hW.1 (a ∘ relation_witness_compatible) h_le_609 h_loc_8900 (x := a (T i)) (h_le_4924 i) (q.map (a : F →+* Ω))
      (fun j => by rw [Polynomial.coeff_map]; exact nonvanishing_on_closed_ball_of_frequently (hq j).1) (fun j => by rw [Polynomial.coeff_map]; exact (hq j).2)
      (by rw [he]; exact h0) (by rw [Polynomial.derivative_map, he]; exact h1)
    rw [hres] at hs
    exact algebraic_adjoin_of_scalar_extension (k := extension_carrier s) _
      ((IntermediateField.isAlgebraic_adjoin_iff).1 hs.isIntegral.isAlgebraic)
  have h_loc_11815 : AlgebraicIndependent (ResidueField (map_of_equiv_add_smul w b).valuationSubring) (a' ∘ scaled_matrix_product_expansion) :=
    algebraic_independent_of_algebraic_generators _ _ hind halg
  have hdis := h_loc_11879 (extension_carrier s) (ResidueField (map_of_equiv_add_smul w a).valuationSubring) (ResidueField (map_of_equiv_add_smul w b).valuationSubring)
    (ResidueField w.valuationSubring) a' g scaled_matrix_product_expansion hsep h_loc_11815
  refine valuation_condition_of_integral_tests s w a b hW fun n x h1 hli => ?_
  have h2 := hdis n (residue_coordinates_1 (map_of_equiv_add_smul w a) x h1) hli
  convert h2 using 1
  exact funext fun i => (ha' (x i) (h1 i)).symm

end valuation_tuple_bound_1

public theorem intermediate_valuation_ring_property : ring_extension_condition_1 := by
  intro _ h_loc_11879 F E Ω _ _ _ _ _ _ a b s w hW g T hch hG
  exact valuation_tuple_bound_1.independent_triple_of_coordinate_change s w a b h_loc_11879 hW g T hch hG

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39

import P.SubspaceDegree_M87475

noncomputable section

namespace w_arith.Brody_1

open MvPolynomial NumberField Module Height V V.EffectiveForm_1 HeightTransfer_1 Hyperbolic_1 PolynomialLinearAlgebra_1.Cone PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

namespace finite_span_condition_holds

variable {M : ℕ} (X : EquivariantResidueModel M)

abbrev Base : IntermediateField ℚ X.K := IntermediateField.adjoin ℚ (Set.range (X.x ∘ X.T))

def local_component_lifting (i : Fin X.n) : Base X :=
  ⟨X.x (X.T i), IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

theorem eval_mem_complexity_filtration (y : X.K) (H : MvPolynomial (Option (Fin X.n)) ℤ) :
    Polynomial.aeval y ((optionEquivLeft ℤ (Fin X.n) H).map (aeval (local_component_lifting X)).toRingHom) =
      aeval (fun o : Option (Fin X.n) => o.elim y (X.x ∘ X.T)) H := by
  let f1 : MvPolynomial (Option (Fin X.n)) ℤ →+* X.K :=
    (Polynomial.aeval y).toRingHom.comp ((Polynomial.mapRingHom (aeval (local_component_lifting X)).toRingHom).comp
      (optionEquivLeft ℤ (Fin X.n)).toRingEquiv.toRingHom)
  let f2 : MvPolynomial (Option (Fin X.n)) ℤ →+* X.K :=
    (aeval (fun o : Option (Fin X.n) => o.elim y (X.x ∘ X.T))).toRingHom
  have h : f1 = f2 := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [f1, f2]
    · intro o
      cases o with
      | none => simp [f1, f2, optionEquivLeft_X_none]
      | some i => simp [f1, f2, optionEquivLeft_X_some, local_component_lifting]
  exact congrArg (fun f => f H) h

theorem finrank_span_le_of_generic_relations {g : ℕ} (hX : X.Pol_100 g) (b : Fin (M + 1)) :
    finrank (Base X) (IntermediateField.adjoin (Base X) {X.x b}) ≤ g := by
  obtain ⟨H, h_ne_zero_173, ⟨exists_weighted_homogeneous_monic_relation, -⟩, exi_115⟩ := hX b
  set P : Polynomial (Base X) :=
    (optionEquivLeft ℤ (Fin X.n) H).map (aeval (local_component_lifting X)).toRingHom with h_loc_20177
  have hP : Polynomial.aeval (X.x b) P = 0 := by
    rw [h_loc_20177, eval_mem_complexity_filtration]
    exact exi_115
  have hP0 : P ≠ 0 := by
    intro h
    apply h_ne_zero_173
    have h' : optionEquivLeft ℤ (Fin X.n) H = 0 := by
      ext k : 1
      have hk := congrArg (fun p : Polynomial (Base X) => p.coeff k) h
      simp only [h_loc_20177, Polynomial.coeff_map, Polynomial.coeff_zero] at hk
      set c := (optionEquivLeft ℤ (Fin X.n) H).coeff k
      have hc : aeval (X.x ∘ X.T) c = 0 := by
        have := congrArg (algebraMap (Base X) X.K) hk
        rw [map_zero] at this
        rw [← this]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← MvPolynomial.aeval_algebraMap_apply]
        congr 1
      have hm : aeval (X.x ∘ X.T) (MvPolynomial.map (algebraMap ℤ ℚ) c) = 0 := by
        rw [MvPolynomial.aeval_map_algebraMap]
        exact hc
      have hm0 : MvPolynomial.map (algebraMap ℤ ℚ) c = 0 :=
        X.basis.1 (by rw [hm, map_zero])
      have hinj : Function.Injective (MvPolynomial.map (σ := Fin X.n) (algebraMap ℤ ℚ)) :=
        MvPolynomial.map_injective _ (by
          rw [algebraMap_int_eq]
          exact Int.cast_injective)
      simpa using hinj (hm0.trans (map_zero _).symm)
    simpa using h'
  have hint : IsIntegral (Base X) (X.x b) :=
    (show IsAlgebraic (Base X) (X.x b) from ⟨P, hP0, hP⟩).isIntegral
  rw [IntermediateField.adjoin.finrank hint]
  refine (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hP0 hP)).trans ?_
  refine (Polynomial.natDegree_map_le).trans ?_
  rw [natDegree_optionEquivLeft]
  exact (degreeOf_le_totalDegree H none).trans exists_weighted_homogeneous_monic_relation

theorem finrank_coordinate_compositum_le {g : ℕ} (hX : X.Pol_100 g) (s : Finset (Fin (M + 1))) :
    finrank (Base X) ↥(s.sup fun b => (IntermediateField.adjoin (Base X) {X.x b} :
      IntermediateField (Base X) X.K)) ≤ g ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, IntermediateField.finrank_bot]
    simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha, pow_succ']
    exact (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul (finrank_span_le_of_generic_relations X hX a) ih)

theorem sup_coordinate_fields_eq_top :
    (Finset.univ.sup fun b => (IntermediateField.adjoin (Base X) {X.x b} :
      IntermediateField (Base X) X.K)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ IntermediateField.adjoin ℚ (Set.range X.x) := X.top ▸ IntermediateField.mem_top
  have hle : IntermediateField.adjoin ℚ (Set.range X.x) ≤
      (Finset.univ.sup fun b => IntermediateField.adjoin (Base X) {X.x b}).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    exact (Finset.le_sup (f := fun b => IntermediateField.adjoin (Base X) {X.x b})
      (Finset.mem_univ b)) (IntermediateField.mem_adjoin_simple_self (Base X) (X.x b))
  exact hle hy

end finite_span_condition_holds

theorem finite_span_condition_holds : SubspaceDegree := by
  intro g M X hX
  have h := finite_span_condition_holds.finrank_coordinate_compositum_le X hX Finset.univ
  rw [finite_span_condition_holds.sup_coordinate_fields_eq_top, IntermediateField.finrank_top', Finset.card_univ,
    Fintype.card_fin] at h
  exact h

end w_arith.Brody_1

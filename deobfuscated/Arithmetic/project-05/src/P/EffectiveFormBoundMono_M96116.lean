module
public import P.PairedCoordinateIndex_M97412
public import P.IntermediateFieldPolynomialConditionHo_M60496
public import P.IntermediateFieldLinearIndependence_M45742
public import P.PolynomialSubfieldConditionHolds_M30491

@[expose] public section

noncomputable section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry NumberField Module MvPolynomial w_arith.V.EffectiveForm_1 ProperIntegralSchemeData

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exists_bounded_coordinate_polynomial {σ : Type} (P : MvPolynomial σ ℤ) : ∃ g, Bounded_1 g P :=
  ⟨P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs,
    ⟨Nat.le_add_right _ _, (Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))⟩⟩

private def coordinate_intermediate_field {τ K : Type} [Field K] [CharZero K] (w : τ → K) :
    IntermediateField ℚ K where
  carrier := {x | ∃ a b : MvPolynomial τ ℤ, aeval w b ≠ 0 ∧ aeval w b * x = aeval w a}
  mul_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨a', b', hb', hy⟩
    refine ⟨a * a', b * b', by simpa using mul_ne_zero hb hb', ?_⟩
    simp only [map_mul]
    rw [← hx, ← hy]
    ring
  add_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨a', b', hb', hy⟩
    refine ⟨a * b' + a' * b, b * b', by simpa using mul_ne_zero hb hb', ?_⟩
    simp only [map_mul, map_add]
    rw [← hx, ← hy]
    ring
  algebraMap_mem' := by
    intro q
    refine ⟨C q.num, C (q.den : ℤ), ?_, ?_⟩
    · simp
    · have : (q.den : K) ≠ 0 := by exact_mod_cast q.den_ne_zero
      simp only [map_natCast, eq_ratCast, Rat.cast_def, eq_intCast, map_intCast]
      field_simp
  inv_mem' := by
    rintro x ⟨a, b, hb, hx⟩
    by_cases h0 : x = 0
    · subst h0
      exact ⟨0, 1, by simp, by simp⟩
    · refine ⟨b, a, ?_, ?_⟩
      · rw [← hx]
        exact mul_ne_zero hb h0
      · rw [← hx]
        field_simp

theorem exists_quotient_of_adjoin_eq_top {τ K : Type} [Field K] [CharZero K] {w : τ → K}
    (hw : IntermediateField.adjoin ℚ (Set.range w) = ⊤) (x : K) : ∃ g, Quo_100 g w x := by
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤ coordinate_intermediate_field w := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, 1, by simp, by simp⟩
  obtain ⟨a, b, hb, hab⟩ : x ∈ coordinate_intermediate_field w := hle (hw ▸ IntermediateField.mem_top)
  obtain ⟨ga, hga⟩ := exists_bounded_coordinate_polynomial a
  obtain ⟨gb, hgb⟩ := exists_bounded_coordinate_polynomial b
  exact ⟨max ga gb, a, b, effective_form_bound_mono (le_max_left _ _) hga,
    effective_form_bound_mono (le_max_right _ _) hgb, hb, hab⟩

theorem paired_coordinate_eq_ratio_1 {k : Type} [Field k] [NumberField k] (V : ProperIntegralSchemeData k)
    (θ : 𝓞 k) (i : Fin (V.M + 1)) : V.exists_homogeneous_tensor_poly θ (paired_coordinate_index i) = V.coord i / V.coord 0 := by
  have h2 : (2 * (i : ℕ)) % 2 = 0 := Nat.mul_mod_right 2 _
  have h3 : (⟨2 * (i : ℕ) / 2, by omega⟩ : Fin (V.M + 1)) = i := Fin.ext (by simp)
  simp only [ProperIntegralSchemeData.exists_homogeneous_tensor_poly, integral_parameter_coordinate, paired_coordinate_index, h2, pow_zero, mul_one]
  rw [h3]


private theorem transcendence_basis_reindex {ι ι' F E : Type} [Field F] [Field E]
    [Algebra F E] {x : ι → E} {y : ι' → E} (hx : IsTranscendenceBasis F x)
    (e : ι' → ι) (he : Function.Bijective e) (hy : y = x ∘ e) : IsTranscendenceBasis F y := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  have hr : Set.range y = Set.range x := by rw [hy, he.surjective.range_comp]
  refine ⟨hy ▸ hx.1.comp e he.injective, ?_⟩
  rw [hr]
  exact hx.isAlgebraic

theorem exists_independent_homogeneous_coordinates (hK : number_field_intersection_condition_1) {k : Type} [Field k]
    [NumberField k] (V : ProperIntegralSchemeData k) (θ : 𝓞 k)
    (hθ : IntermediateField.adjoin ℚ (Set.range (V.exists_homogeneous_tensor_poly θ)) = ⊤) :
    ∃ T : Fin V.dim → Fin (V.M + 1),
      AlgebraicIndependent ℚ (fun l => V.exists_homogeneous_tensor_poly θ (paired_coordinate_index (T l))) ∧
      (∀ b, ∃ g, Alg_102 g (fun l => V.exists_homogeneous_tensor_poly θ (paired_coordinate_index (T l))) (V.exists_homogeneous_tensor_poly θ b)) ∧
      Submodule.span V.K (Set.range fun l =>
        KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)) = ⊤ := by
  set S : Set V.K := Set.range fun i : Fin (V.M + 1) => V.coord i / V.coord 0
  have hgen : IntermediateField.adjoin k S = ⊤ := by
    have hle : IntermediateField.adjoin ℚ (Set.range (V.exists_homogeneous_tensor_poly θ)) ≤
        (IntermediateField.adjoin k S).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      change V.exists_homogeneous_tensor_poly θ j ∈ IntermediateField.adjoin k S
      exact mul_mem (IntermediateField.subset_adjoin k S ⟨_, rfl⟩)
        (pow_mem (IntermediateField.algebraMap_mem _ _) _)
    rw [eq_top_iff]
    intro x _
    exact hle (hθ ▸ IntermediateField.mem_top)
  have : Algebra.IsAlgebraic (Algebra.adjoin k S) V.K := by
    refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin k S := hgen ▸ IntermediateField.mem_top
    exact IntermediateField.isAlgebraic_adjoin_iff.1
      (isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k S))
  obtain ⟨t, htS, denominator_mul_height_le_prod⟩ := exists_isTranscendenceBasis_subset (R := k) S
  have htf : t.Finite := (Set.finite_range _).subset htS
  have := htf.fintype
  set g := Fintype.card t
  let e : t ≃ Fin g := Fintype.equivFin t
  let x : Fin g → V.K := fun j => (e.symm j : V.K)
  have hxb : IsTranscendenceBasis k x :=
    transcendence_basis_reindex denominator_mul_height_le_prod e.symm e.symm.bijective rfl
  have hsep : w_arith.AbelianHeights_1.indexed_family_condition k x := by
    refine ⟨hxb, ?_⟩
    have := hxb.isAlgebraic_field
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨hli, commuting_matrix_polynomial_relation⟩ := w_arith.AbelianHeights_1.intermediate_field_polynomial_condition_holds_4 w_arith.AbelianHeights_1.intermediate_field_linear_independence
    w_arith.AbelianHeights_1.polynomial_subfield_condition_holds_1 k V.K g x hsep
  have hg : g = V.dim := by
    have h1 := rank_eq_card_basis (Basis.mk hli commuting_matrix_polynomial_relation.ge)
    rw [hK k V, Fintype.card_fin] at h1
    exact_mod_cast h1.symm
  choose adjoint_relation_of_local_coordinates adj_101 using fun j => htS (e.symm j).2
  have hy : (fun l => V.exists_homogeneous_tensor_poly θ (paired_coordinate_index (adjoint_relation_of_local_coordinates (Fin.cast hg.symm l)))) =
      x ∘ Fin.cast hg.symm := by
    funext l
    rw [paired_coordinate_eq_ratio_1]
    exact adj_101 _
  have hyb : IsTranscendenceBasis k
      (fun l => V.exists_homogeneous_tensor_poly θ (paired_coordinate_index (adjoint_relation_of_local_coordinates (Fin.cast hg.symm l)))) :=
    transcendence_basis_reindex hxb _ (finCongr hg.symm).bijective hy
  have h_loc_22216 := (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 hyb
  refine ⟨fun l => adjoint_relation_of_local_coordinates (Fin.cast hg.symm l), h_loc_22216.1, ?_, ?_⟩
  · intro b
    have hnot : ¬ AlgebraicIndependent ℤ (fun o : Option (Fin V.dim) => o.elim (V.exists_homogeneous_tensor_poly θ b)
        (fun l => V.exists_homogeneous_tensor_poly θ (paired_coordinate_index (adjoint_relation_of_local_coordinates (Fin.cast hg.symm l))))) := by
      intro h
      have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
      exact (AlgebraicIndependent.option_iff.1 (h.extendScalars ℚ)).2
        (h_loc_22216.isAlgebraic.isAlgebraic _)
    rw [AlgebraicIndependent, injective_iff_map_eq_zero] at hnot
    push Not at hnot
    obtain ⟨H, h_ne_zero_173, h_ne_zero_784⟩ := hnot
    obtain ⟨g', hg'⟩ := exists_bounded_coordinate_polynomial H
    exact ⟨g', H, h_ne_zero_784, hg', h_ne_zero_173⟩
  · have hr : (Set.range fun l =>
        KaehlerDifferential.D k V.K (V.coord (adjoint_relation_of_local_coordinates (Fin.cast hg.symm l)) / V.coord 0)) =
        Set.range fun j => KaehlerDifferential.D k V.K (x j) := by
      rw [← ((finCongr hg.symm).bijective).surjective.range_comp
        (fun j => KaehlerDifferential.D k V.K (x j))]
      congr 1
      funext l
      exact congrArg _ (adj_101 _)
    rw [hr]
    exact commuting_matrix_polynomial_relation

end w_arith.V.SchemeSetting_1

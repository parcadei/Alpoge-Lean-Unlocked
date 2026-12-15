module
public import P.ExistsGenericEvaluation_M14739
public import P.AevalSmulOfIsHomogeneous_M44221
public import P.ExistsRangeHom_M05425

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace local_valuation_condition_6
open MvPolynomial HomogeneousCoefficientSystem
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}

theorem homogeneous_addition_base_change (G : ω.CompleteProjectiveAdditionLaws) (hρ : Homogeneous_1 ρ) {E K L : Type} [Field E] [Field K] [Field L]
    [Algebra k E] [Algebra k K] [Algebra k L] [Algebra E K] [Algebra E L] [IsScalarTower k E L] {P : G.FieldValuedPoint K}
    {p : G.FieldValuedPoint E} (h : P.Specialises_1 E p) : P.Specialises_1 E (G.map hρ (IsScalarTower.toAlgHom k E L) p) := by
  intro q e hq h0
  have hm := G.base_change_compatibility_map hρ (IsScalarTower.toAlgHom k E L) (FieldValuedPoint.base_change_compatible_rep p)
  obtain ⟨u, -, hrep⟩ := hm.exists_nonzero_smul_of_common_image (FieldValuedPoint.base_change_compatible_rep (G.map hρ (IsScalarTower.toAlgHom k E L) p))
  rw [hrep, intermediate_field_condition_108.aeval_smul_of_is_homogeneous hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E L) (p.1.rep l)) q = algebraMap E L (aeval p.1.rep q) :=
    intermediate_field_condition_108.aeval_alg_hom_apply (Algebra.ofId E L) _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

theorem aeval_sum_substitution {E T : Type} [Field E] [Algebra k E] [CommRing T] [Algebra k T] [Algebra E T]
    [IsScalarTower k E T] (c : Fin (r + 1) → E) (t : Fin (r + 1) → T)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim (fun m => C (c m)) X) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim (fun m => algebraMap E T (c m)) t) p := by
  have := intermediate_field_condition_108.aeval_alg_hom_apply ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim (fun m => C (c m)) X) p
  have h_loc_24996 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim (fun m => C (c m)) X l)) = Sum.elim (fun m => algebraMap E T (c m)) t := by
    funext s
    cases s <;> simp
  rw [h_loc_24996, AlgHom.restrictScalars_apply] at this
  exact this.symm

theorem exists_alg_hom_ne_zero {E A : Type} [Field E] [IsAlgClosed E] [CommRing A] [IsDomain A]
    [Algebra E A] [Algebra.FiniteType E A] {a : A} (ha : a ≠ 0) : ∃ φ : A →ₐ[E] E, φ a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := E)
  have hbot : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out' _ Ideal.isPrime_bot.isRadical
  have hmem : a ∉ (⊥ : Ideal A).jacobson := by rw [hbot]; exact ha
  obtain ⟨J, ⟨-, blo_104⟩, haJ⟩ : ∃ J ∈ {J : Ideal A | ⊥ ≤ J ∧ J.IsMaximal}, a ∉ J := by
    by_contra! h
    exact hmem (Ideal.mem_sInf.2 fun J blo_104 => h J blo_104)
  letI := Ideal.Quotient.field J
  haveI : Algebra.FiniteType E (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E J) (Ideal.Quotient.mkₐ_surjective E J)
  haveI := finite_of_finite_type_of_isJacobsonRing E (A ⧸ J)
  let ψ : (A ⧸ J) →ₐ[E] E := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ E J), ?_⟩
  rw [AlgHom.comp_apply, Ne, map_eq_zero_iff ψ ψ.toRingHom.injective, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  exact haJ

theorem homogeneous_eval_compatible {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] {V : ω.FieldValuedPoint L}
    {y y' : Fin (r + 1) → L} (hy : V.BaseChangeCompatibility y) (hy' : V.BaseChangeCompatibility y') {Q : MvPolynomial (Fin (r + 1)) E} {e : ℕ}
    (hQ : Q.IsHomogeneous e) (h : aeval y Q ≠ 0) : aeval y' Q ≠ 0 := by
  obtain ⟨u, hu, rfl⟩ := hy.exists_nonzero_smul_of_common_image hy'
  rw [intermediate_field_condition_108.aeval_smul_of_is_homogeneous hQ]
  exact mul_ne_zero (pow_ne_zero _ hu) h

theorem aeval_mem_of_integral_coeffs {E K : Type} [Field E] [Field K] [Algebra E K] (O : ValuationSubring K)
    (hE : ∀ c, algebraMap E K c ∈ O) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ O) (p : MvPolynomial (Fin (r + 1)) E) :
    aeval y p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hE a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy l)

end local_valuation_condition_6

open MvPolynomial HomogeneousCoefficientSystem

theorem local_valuation_condition_holds : local_valuation_condition_6 := by
  intro k _ _ r ι ρ hρ ω G E K _ _ _ _ _ _ _ o ξ P hξ hP hgen
  classical
  obtain ⟨d, L, _, _, _, _, W, auxiliary_coefficient_bound, projection_option_family, h_cont_42, h_loc_10029, h_loc_4118, hmax⟩ := local_valuation_condition_6.exists_generic_evaluation G hρ E
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := intermediate_field_condition_108.exists_common_field_extension k E K L
  let Z : G.FieldValuedPoint K₂ := G.map hρ (i.restrictScalars k) P - G.map hρ (i'.restrictScalars k) W
  obtain ⟨h_loc_18639, z, hz, h_loc_5181⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates hρ Z
  let K₀ := IntermediateField.adjoin E (Set.range z)
  let ζ : Fin (r + 1) → K₀ := fun l => ⟨z l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
  have h_loc_18873 : ω.projective_chart_condition_1 h_loc_18639 ζ := ⟨hz.1, Subtype.ext hz.2.1, fun i => Subtype.val_injective
    ((intermediate_field_condition_108.aeval_alg_hom_apply (K₀.val.restrictScalars k) ζ (ρ i)).symm.trans (hz.2.2 i))⟩
  have h_loc_7188 : IntermediateField.adjoin E (Set.range ζ) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  refine ⟨K₀, inferInstance, inferInstance, inferInstance, inferInstance, h_loc_18639, ζ, h_loc_18873, h_loc_7188, ?_⟩
  intro q hq
  obtain ⟨exists_ring_realization_of_stabilizer, h_le_3097, h_arg_14436⟩ := exists_homogenization_of_total_degree_le q h_loc_18639 q.totalDegree le_rfl
  set Q : MvPolynomial (Fin (r + 1)) E := X h_loc_18639 * exists_ring_realization_of_stabilizer with h_loc_22225
  have hQ : Q.IsHomogeneous (1 + q.totalDegree) := (isHomogeneous_X E h_loc_18639).mul h_le_3097
  have h_loc_3705 : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y h_loc_18639 = 1 → aeval y Q = aeval y q := by
    intro R _ _ y hy
    rw [h_loc_22225, map_mul, aeval_X, hy, one_mul, h_arg_14436 R y hy]
  have h_ne_zero_368 : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y h_loc_18639 = 0 → aeval y Q = 0 := by
    intro R _ _ y hy
    rw [h_loc_22225, map_mul, aeval_X, hy, zero_mul]
  have hQs : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y h_loc_18639 ≠ 0 →
      aeval y Q = y h_loc_18639 ^ (1 + q.totalDegree) * aeval ((y h_loc_18639)⁻¹ • y) q := by
    intro R _ _ y hy
    rw [← h_loc_3705 _ (by simp [hy]), intermediate_field_condition_108.aeval_smul_of_is_homogeneous hQ, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hy, one_pow, one_mul]
  have hQz : aeval z Q ≠ 0 := by
    rw [h_loc_3705 z hz.2.1]
    intro h0
    have h1 : K₀.val (aeval ζ q) = 0 := (intermediate_field_condition_108.aeval_alg_hom_apply K₀.val ζ q).symm.trans h0
    exact hq (by simpa using h1)
  have h_loc_295 : W.Specialises_1 E W := fun _ _ _ h => h
  have constraint_indicator_product : ∀ (p : G.FieldValuedPoint E) (x : Fin (r + 1) → E), P.Specialises_1 E p → p.BaseChangeCompatibility x →
      ∃ (s : G.FieldValuedPoint E) (c : Fin (r + 1) → E) (j : Fin G.n), W.Specialises_1 E s ∧ s.BaseChangeCompatibility c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0 := by
    intro p x hPp hpx
    let local_property_of_uniform_presentations := G.map hρ (IsScalarTower.toAlgHom k E L) p
    have S := G.field_point_specialization_comparison hρ i i' hi (local_valuation_condition_6.homogeneous_addition_base_change G hρ (L := L) hPp) h_loc_295
    obtain ⟨b, δ, x', h_le_7209, hx', h_loc_23814, hxc, -⟩ := S.exists_siegel_combination_matrix hρ
    have hsub : (G.map hρ (IsScalarTower.toAlgHom k E L) p - (local_property_of_uniform_presentations - W)).BaseChangeCompatibility projection_option_family := by
      rw [sub_sub_cancel]; exact h_loc_10029
    have ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤
        Algebra.trdeg E (IntermediateField.adjoin E (Set.range x')) :=
      (hmax K₂ Z b δ h_le_7209 h_loc_23814).trans (h_loc_4118.trans (local_valuation_condition_6.base_change_of_field_point G hρ hx' p hsub h_cont_42.2.1))
    have S' := S.normalized_coordinate_transcendence_bound h_le_7209 hx' h_loc_23814.2.1 hxc.2.1 ht
    have h_ne_zero_448 : aeval Z.1.rep Q ≠ 0 := local_valuation_condition_6.homogeneous_eval_compatible h_loc_5181 (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep Z) hQ hQz
    have hpW : aeval (local_property_of_uniform_presentations - W).1.rep Q ≠ 0 := fun h0 => h_ne_zero_448 (S' Q _ hQ h0)
    have hxL : local_property_of_uniform_presentations.BaseChangeCompatibility fun l => IsScalarTower.toAlgHom k E L (x l) := G.base_change_compatibility_map hρ _ hpx
    obtain ⟨j, analytic_at_of_local_condition, hjl⟩ := G.complete L local_property_of_uniform_presentations W _ _ hxL h_loc_10029
    have module_condition_of_valuation_and_aut := G.sound L local_property_of_uniform_presentations W _ _ hxL h_loc_10029 j analytic_at_of_local_condition hjl
    have hT : aeval (fun l => aeval (Sum.elim (fun l => IsScalarTower.toAlgHom k E L (x l)) projection_option_family) (G.law j l)) Q ≠ 0 :=
      local_valuation_condition_6.homogeneous_eval_compatible (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep _) module_condition_of_valuation_and_aut hQ hpW
    let T : MvPolynomial (Fin (r + 1)) E :=
      bind₁ (fun l => (aeval (Sum.elim (fun m => C (x m)) X) (G.law j l) : MvPolynomial (Fin (r + 1)) E)) Q
    have h_loc_2986 : ∀ {R : Type} [CommRing R] [Algebra k R] [Algebra E R] [IsScalarTower k E R]
        (t : Fin (r + 1) → R),
        aeval t T = aeval (fun l => aeval (Sum.elim (fun m => algebraMap E R (x m)) t) (G.law j l)) Q := by
      intro R _ _ _ _ t
      simp only [T, aeval_bind₁, local_valuation_condition_6.aeval_sum_substitution]
    have hT' : aeval projection_option_family T ≠ 0 := by rw [h_loc_2986]; exact hT
    let A := (aeval projection_option_family : MvPolynomial (Fin (r + 1)) E →ₐ[E] L).range
    let shi_101 : Fin (r + 1) → A := fun l => ⟨projection_option_family l, X l, aeval_X projection_option_family l⟩
    have h_le_2198 : ∀ p : MvPolynomial (Fin (r + 1)) E, ((aeval shi_101 p : A) : L) = aeval projection_option_family p := fun p =>
      (intermediate_field_condition_108.aeval_alg_hom_apply A.val shi_101 p).symm
    haveI : Algebra.FiniteType E A := Algebra.FiniteType.of_surjective
      (aeval projection_option_family : MvPolynomial (Fin (r + 1)) E →ₐ[E] L).rangeRestrict (AlgHom.rangeRestrict_surjective _)
    have h_mem_380 : aeval shi_101 T ≠ 0 := fun h0 => hT' (by rw [← h_le_2198, h0]; rfl)
    obtain ⟨φ, hφ⟩ := local_valuation_condition_6.exists_alg_hom_ne_zero (E := E) h_mem_380
    let c : Fin (r + 1) → E := fun l => φ (shi_101 l)
    have h_ne_zero_883 : φ (aeval shi_101 T) = aeval c T := (intermediate_field_condition_108.aeval_alg_hom_apply φ shi_101 T).symm
    have h_le_4880 : ∀ i, aeval c (ρ i) = 0 := fun i => by
      have h1 : aeval shi_101 (ρ i) = 0 := Subtype.val_injective
        ((intermediate_field_condition_108.aeval_alg_hom_apply (A.val.restrictScalars k) shi_101 (ρ i)).symm.trans (h_cont_42.2.2 i))
      have h2 := intermediate_field_condition_108.aeval_alg_hom_apply (φ.restrictScalars k) shi_101 (ρ i)
      rw [h1, map_zero] at h2
      exact h2
    have hcb : c auxiliary_coefficient_bound = 1 := by
      have : shi_101 auxiliary_coefficient_bound = 1 := Subtype.ext h_cont_42.2.1
      simp [c, this]
    obtain ⟨s, hs⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ h_le_4880 ⟨auxiliary_coefficient_bound, h_cont_42.1, by rw [hcb]; exact one_ne_zero⟩
    have hWs : W.Specialises_1 E s :=
      HomogeneousCoefficientSystem.FieldValuedPoint.point_specialization_of_base_change (A.val) Subtype.val_injective φ shi_101 h_loc_10029 hs
    refine ⟨s, c, j, hWs, hs, ?_⟩
    have h2 := h_loc_2986 (R := E) c
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h2
    rw [← h2, ← h_ne_zero_883]
    exact hφ
  obtain ⟨iterated_ratio_closure, h_le_610, hcov⟩ := local_valuation_condition_6.uniform_bound_on_compact_flats G hρ hP (fun s => W.Specialises_1 E s) Q hQ (by omega) constraint_indicator_product
  refine ⟨iterated_ratio_closure.length, fun j => (iterated_ratio_closure.get j).1, fun j => ((iterated_ratio_closure.get j).2 h_loc_18639)⁻¹ • (iterated_ratio_closure.get j).2, fun j => ?_, ?_⟩
  · obtain ⟨hWs, h_mem_195, h_ne_zero_775⟩ := h_le_610 _ (List.get_mem iterated_ratio_closure j)
    have hy0 : (iterated_ratio_closure.get j).2 h_loc_18639 ≠ 0 := fun h0 => h_ne_zero_775 (h_ne_zero_368 _ h0)
    have hx1 : (((iterated_ratio_closure.get j).2 h_loc_18639)⁻¹ • (iterated_ratio_closure.get j).2) h_loc_18639 = 1 := by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy0]
    have h_loc_17913 := h_mem_195.smul (inv_ne_zero hy0)
    refine ⟨h_loc_17913, ?_, ?_⟩
    · have h_loc_18133 : P.Specialises_1 E P := fun _ _ _ h => h
      have paired_coordinate_locus_1 := G.field_point_specialization_comparison hρ i i' hi h_loc_18133 (local_valuation_condition_6.homogeneous_addition_base_change G hρ (L := K) hWs)
      have h_loc_18154 := (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing h_loc_5181 h_loc_17913 hz.2.1 hx1).1 paired_coordinate_locus_1
      intro q' hq'
      apply h_loc_18154
      have := intermediate_field_condition_108.aeval_alg_hom_apply K₀.val ζ q'
      rw [hq', map_zero] at this
      exact this
    · rw [hQs _ hy0] at h_ne_zero_775
      exact right_ne_zero_of_mul h_ne_zero_775
  · intro O hE hint
    obtain ⟨t, ht, h_mem_1530, h_loc_14689⟩ := hcov O hE hint
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ht
    refine ⟨j, ?_⟩
    obtain ⟨-, -, h_ne_zero_775⟩ := h_le_610 _ ht
    have hy0 : (iterated_ratio_closure.get j).2 h_loc_18639 ≠ 0 := fun h0 => h_ne_zero_775 (h_ne_zero_368 _ h0)
    have h_loc_7748 : aeval (iterated_ratio_closure.get j).2 Q = (iterated_ratio_closure.get j).2 h_loc_18639 * aeval (iterated_ratio_closure.get j).2 exists_ring_realization_of_stabilizer := by
      rw [h_loc_22225, map_mul, aeval_X]
    have ha0 : aeval (iterated_ratio_closure.get j).2 exists_ring_realization_of_stabilizer ≠ 0 := fun h0 => h_ne_zero_775 (by rw [h_loc_7748, h0, mul_zero])
    have hinv : ((iterated_ratio_closure.get j).2 h_loc_18639)⁻¹ ∈ O := by
      have : ((iterated_ratio_closure.get j).2 h_loc_18639)⁻¹ = aeval (iterated_ratio_closure.get j).2 exists_ring_realization_of_stabilizer * (aeval (iterated_ratio_closure.get j).2 Q)⁻¹ := by
        rw [h_loc_7748, mul_inv, mul_left_comm, mul_inv_cancel₀ ha0, mul_one]
      rw [this]
      exact mul_mem (local_valuation_condition_6.aeval_mem_of_integral_coeffs O hE h_mem_1530 exists_ring_realization_of_stabilizer) h_loc_14689
    refine ⟨fun l => ?_, ?_⟩
    · simpa only [Pi.smul_apply, smul_eq_mul] using mul_mem hinv (h_mem_1530 l)
    · have h := hQs _ hy0
      have : (aeval (((iterated_ratio_closure.get j).2 h_loc_18639)⁻¹ • (iterated_ratio_closure.get j).2) q)⁻¹ =
          (iterated_ratio_closure.get j).2 h_loc_18639 ^ (1 + q.totalDegree) * (aeval (iterated_ratio_closure.get j).2 Q)⁻¹ := by
        rw [h, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hy0), one_mul]
      rw [this]
      exact mul_mem (pow_mem (h_mem_1530 h_loc_18639) _) h_loc_14689

end Corollaries_1.LogCotangent_1

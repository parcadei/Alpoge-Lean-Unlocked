module
public import P.NumberFieldValuationHypothesis_M82260
public import P.OneMatrixAction_M60378

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.generating_point_extension_condition
open MvPolynomial Pointwise

variable (S : SmoothHomogeneousPresentation) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem homogeneous_vanishing_at_point {P : S.G.FieldValuedPoint K} {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) (h : ∀ p ∈ S.binary_witt_polynomials P, aeval p.1.rep q = 0) : aeval P.1.rep q = 0 :=
  (S.point_condition_iff_specialises P P).2 (fun _ _ _ h0 => h0) q e hq h

private theorem exists_vanishing_factor {P : S.G.FieldValuedPoint K} {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin (S.r + 1)) S.E) (e : ι → ℕ) (hf : ∀ i ∈ s, (f i).IsHomogeneous (e i))
    (h : ∀ p ∈ S.binary_witt_polynomials P, aeval p.1.rep (∏ i ∈ s, f i) = 0) :
    ∃ i ∈ s, ∀ p ∈ S.binary_witt_polynomials P, aeval p.1.rep (f i) = 0 := by
  have h0 := homogeneous_vanishing_at_point S (IsHomogeneous.prod s f e hf) h
  rw [map_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨i, hi, h0⟩ := h0
  exact ⟨i, hi, fun p hp => hp (f i) (e i) (hf i hi) h0⟩

private theorem exists_homogeneous_separator_2 {P : S.G.FieldValuedPoint K} {p : S.G.FieldValuedPoint S.E} (hp : p ∉ S.binary_witt_polynomials P) :
    ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧
      (∀ p' ∈ S.binary_witt_polynomials P, aeval p'.1.rep q = 0) ∧ aeval p.1.rep q ≠ 0 := by
  have h : ¬ S.point_specialization_condition (S.binary_witt_polynomials P) p := fun h => hp ((S.point_condition_iff_specialises P p).1 h)
  unfold SmoothHomogeneousPresentation.point_specialization_condition at h
  push_neg at h
  exact h

private theorem aeval_map_automorphism (τ : S.E ≃ₐ[S.k] S.E) (x : Fin (S.r + 1) → S.E)
    (q : MvPolynomial (Fin (S.r + 1)) S.E) :
    aeval (fun l => (τ : S.E →ₐ[S.k] S.E) (x l)) (map (τ : S.E →+* S.E) q) = τ (aeval x q) := by
  have h := eval₂_comp_left (τ : S.E →+* S.E) (algebraMap S.E S.E) x q
  rw [aeval_def, aeval_def, eval₂_map]
  refine Eq.trans ?_ h.symm
  congr 1

private theorem homogeneous_vanishing_arithmetic_action_iff (τ : S.E ≃ₐ[S.k] S.E) (p : S.G.FieldValuedPoint S.E)
    {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval (S.arithmeticAction_1 τ p).1.rep (map (τ : S.E →+* S.E) q) = 0 ↔ aeval p.1.rep q = 0 := by
  have hx : (S.arithmeticAction_1 τ p).BaseChangeCompatibility fun l => (τ : S.E →ₐ[S.k] S.E) (p.1.rep l) :=
    S.G.base_change_compatibility_map S.homogeneous _ (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep p)
  obtain ⟨u, hu, hrep⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image hx (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep (S.arithmeticAction_1 τ p))
  rw [hrep, intermediate_field_condition_108.aeval_smul_of_is_homogeneous (hq.map _), mul_eq_zero,
    or_iff_right (pow_ne_zero _ hu)]
  rw [aeval_map_automorphism, map_eq_zero_iff _ τ.injective]

private theorem exists_projective_relation {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    ∃ (O : Finset (MvPolynomial (Fin (S.r + 1)) S.E)) (N : MvPolynomial (Fin (S.r + 1)) S.k) (d : ℕ),
      q ∈ O ∧ (∀ q' ∈ O, ∃ τ : S.E ≃ₐ[S.k] S.E, q' = map (τ : S.E →+* S.E) q) ∧ N.IsHomogeneous d ∧
      map (algebraMap S.k S.E) N = ∏ q' ∈ O, q' := by
  classical
  have hfin : (Set.range fun τ : S.E ≃ₐ[S.k] S.E => map (τ : S.E →+* S.E) q).Finite := by
    refine Set.Finite.of_injOn (f := fun q' (m : q.support) => q'.coeff m.1)
      (t := Set.pi Set.univ fun m : q.support => (minpoly S.k (q.coeff m.1)).rootSet S.E) ?_ ?_
      (Set.Finite.pi fun _ => Polynomial.rootSet_finite _ _)
    · rintro _ ⟨τ, rfl⟩ m _
      have hint : IsIntegral S.k (q.coeff m.1) := Algebra.IsIntegral.isIntegral _
      rw [Polynomial.mem_rootSet]
      refine ⟨minpoly.ne_zero hint, ?_⟩
      have h := Polynomial.aeval_algHom_apply (τ : S.E →ₐ[S.k] S.E) (q.coeff m.1) (minpoly S.k (q.coeff m.1))
      rw [minpoly.aeval, map_zero] at h
      simpa [coeff_map] using h
    · rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩ h
      ext m
      by_cases hm : m ∈ q.support
      · exact congrFun h ⟨m, hm⟩
      · rw [notMem_support_iff] at hm
        simp [coeff_map, hm]
  set O := hfin.toFinset with hO
  have hmem : ∀ q', q' ∈ O ↔ ∃ τ : S.E ≃ₐ[S.k] S.E, map (τ : S.E →+* S.E) q = q' := fun q' => by
    rw [hO, Set.Finite.mem_toFinset, Set.mem_range]
  have h_mem_2459 : q ∈ O := (hmem q).2 ⟨1, by ext m; simp [coeff_map]⟩
  have is_unit_of_matrix_base_change : ∀ σ : S.E ≃ₐ[S.k] S.E, ∀ q' ∈ O, map (σ : S.E →+* S.E) q' ∈ O := by
    intro σ q' hq'
    obtain ⟨τ, rfl⟩ := (hmem q').1 hq'
    exact (hmem _).2 ⟨σ * τ, by ext m; simp [coeff_map]⟩
  have hfix : ∀ σ : S.E ≃ₐ[S.k] S.E, map (σ : S.E →+* S.E) (∏ q' ∈ O, q') = ∏ q' ∈ O, q' := by
    intro σ
    rw [map_prod]
    exact Finset.prod_nbij' (fun q' => map (σ : S.E →+* S.E) q') (fun q' => map ((σ⁻¹ : S.E ≃ₐ[S.k] S.E) : S.E →+* S.E) q')
      (is_unit_of_matrix_base_change σ) (is_unit_of_matrix_base_change σ⁻¹) (fun q' _ => by ext m; simp [coeff_map]) (fun q' _ => by ext m; simp [coeff_map])
      (fun _ _ => rfl)
  haveI : IsGalois S.k S.E := IsAlgClosure.isGalois S.k S.E
  obtain ⟨N, hN⟩ : (∏ q' ∈ O, q') ∈ Set.range (map (algebraMap S.k S.E)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    have h1 : (∏ q' ∈ O, q').coeff m ∈ (⊥ : IntermediateField S.k S.E) := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.mem_fixedField_iff]
      intro σ _
      have h := congrArg (fun P => P.coeff m) (hfix σ)
      simp only [coeff_map] at h
      exact h
    exact IntermediateField.mem_bot.1 h1
  have hhom : (∏ q' ∈ O, q').IsHomogeneous (∑ _q' ∈ O, e) :=
    IsHomogeneous.prod O (fun q' => q') (fun _ => e) fun q' hq' => by
      obtain ⟨τ, rfl⟩ := (hmem q').1 hq'
      exact hq.map _
  refine ⟨O, N, ∑ _q' ∈ O, e, h_mem_2459, fun q' hq' => ?_, ?_, hN⟩
  · obtain ⟨τ, rfl⟩ := (hmem q').1 hq'
    exact ⟨τ, rfl⟩
  · intro m hm
    refine hhom ?_
    rw [← hN, coeff_map]
    exact (map_ne_zero_iff _ (algebraMap S.k S.E).injective).2 hm

theorem exists_subgroup_of_polynomial_vanishing (hC : number_field_valuation_hypothesis_2) {P : S.G.FieldValuedPoint K}
    (hk : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.k) (m : ℕ), q.IsHomogeneous m → aeval P.1.rep q = 0 →
      ∀ p : S.G.FieldValuedPoint S.E, aeval p.1.rep q = 0) :
    ∃ H : AddSubgroup (S.G.FieldValuedPoint S.E), S.binary_witt_polynomials P = (H : Set (S.G.FieldValuedPoint S.E)) ∧
      ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ H, S.arithmeticAction_1 τ p ∈ H := by
  classical
  obtain ⟨G₀, hG₀⟩ := hC S ⊤ fun p _ => AddSubgroup.mem_top p
  obtain ⟨n, hn, h_ne_zero_496⟩ := SmoothHomogeneousPresentation.point_subgroup_condition.exists_smul_mem_bounded_closure S hG₀
  obtain ⟨-, hfi, height_ratio_le, K₀, _, _, _, _, Z, -, int_109⟩ := hG₀
  have hstab : ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ G₀, S.arithmeticAction_1 τ p ∈ G₀ := by
    intro τ p hp
    obtain ⟨p', -, rfl⟩ := height_ratio_le n hn p hp
    rw [map_nsmul]
    exact h_ne_zero_496 _ (AddSubgroup.mem_top _)
  have h_mem_816 : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e → aeval P.1.rep q = 0 →
      ∀ g ∈ G₀, aeval g.1.rep q = 0 := by
    intro q e hq hP0 g hg
    obtain ⟨O, N, d, h_mem_2459, hO, hN, hNO⟩ := exists_projective_relation S hq
    have h_loc_86 : aeval P.1.rep N = 0 := by
      have h := aeval_map_algebraMap (R := S.k) (A := S.E) P.1.rep N
      rw [← h, hNO, map_prod]
      exact Finset.prod_eq_zero h_mem_2459 hP0
    have height_bound_prod : ∀ p ∈ S.binary_witt_polynomials Z, aeval p.1.rep (∏ q' ∈ O, q') = 0 := fun p _ => by
      rw [← hNO, aeval_map_algebraMap]
      exact hk N d hN h_loc_86 p
    obtain ⟨q', h_arg_7075, hq'⟩ := exists_vanishing_factor S O (fun q' => q') (fun _ => e)
      (fun q' h => by obtain ⟨τ, rfl⟩ := hO q' h; exact hq.map _) height_bound_prod
    obtain ⟨τ, rfl⟩ := hO q' h_arg_7075
    rw [← homogeneous_vanishing_arithmetic_action_iff S τ g hq]
    refine hq' _ ?_
    rw [int_109]
    exact hstab τ g hg
  have hsub : ∀ g ∈ G₀, g ∈ S.binary_witt_polynomials P := by
    intro g hg
    by_contra h_loc_5630
    obtain ⟨q, e, hq, h_le_6392, h_loc_9598⟩ := exists_homogeneous_separator_2 S h_loc_5630
    exact h_loc_9598 (h_mem_816 q e hq (homogeneous_vanishing_at_point S hq h_le_6392) g hg)
  have hrel : G₀.relIndex ⊤ ≠ 0 := hfi.index_ne_zero
  rw [AddSubgroup.relIndex_top_right] at hrel
  haveI : G₀.FiniteIndex := ⟨hrel⟩
  haveI : Fintype (S.G.FieldValuedPoint S.E ⧸ G₀) := Fintype.ofFinite _
  have h_loc_10705 : ∀ c p : S.G.FieldValuedPoint S.E, p ∈ S.binary_witt_polynomials (Z + S.const K₀ c) ↔ -c + p ∈ G₀ := by
    intro c p
    rw [SmoothHomogeneousPresentation.IntermediateNumberFields_2.witt_polynomials_add_const, int_109]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨-c + p, h, by simp⟩
  have bounded_field_representation_one : ∃ c : S.G.FieldValuedPoint S.E, ∀ y ∈ S.binary_witt_polynomials P, -c + y ∈ G₀ := by
    by_contra hno
    push_neg at hno
    choose y h_loc_22316 hyc using hno
    choose q e hq hqc h_loc_14388 using fun c => exists_homogeneous_separator_2 S ((h_loc_10705 c (y c)).not.2 (hyc c))
    let T := (Finset.univ : Finset (S.G.FieldValuedPoint S.E ⧸ G₀)).image Quotient.out
    have height_bound_prod : ∀ p ∈ S.binary_witt_polynomials P, aeval p.1.rep (∏ c ∈ T, q c) = 0 := by
      intro p _
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ (p : S.G.FieldValuedPoint S.E ⧸ G₀)))
        (hqc _ p ((h_loc_10705 _ p).2 ?_))
      exact QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
    obtain ⟨c, -, hc⟩ := exists_vanishing_factor S T q e (fun c _ => hq c) height_bound_prod
    exact h_loc_14388 c (hc _ (h_loc_22316 c))
  obtain ⟨c, hc⟩ := bounded_field_representation_one
  have hc0 : -c ∈ G₀ := by simpa using hc 0 (hsub 0 G₀.zero_mem)
  refine ⟨G₀, Set.Subset.antisymm (fun y hy => ?_) hsub, hstab⟩
  simpa using G₀.add_mem (G₀.neg_mem hc0) (hc y hy)

end Corollaries_1.LogCotangent_1.generating_point_extension_condition

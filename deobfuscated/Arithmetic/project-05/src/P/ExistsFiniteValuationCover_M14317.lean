module
public import P.PointSubgroupData_M69911
public import P.OneMatrixAction_M60378

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.valuation_condition_of_theta_locus
open MvPolynomial

variable (S : SmoothHomogeneousPresentation)

theorem exists_finite_valuation_cover_1 {H₀ : AddSubgroup (S.G.FieldValuedPoint S.E)} (hfi : (H₀.addSubgroupOf ⊤).FiniteIndex) :
    ∃ R : Set (S.G.FieldValuedPoint S.E), R.Finite ∧ ∀ p, ∃ c ∈ R, -c + p ∈ H₀ := by
  have : Finite (↥(⊤ : AddSubgroup (S.G.FieldValuedPoint S.E)) ⧸ H₀.addSubgroupOf ⊤) :=
    AddSubgroup.finite_quotient_of_finiteIndex
  refine ⟨Set.range fun a : ↥(⊤ : AddSubgroup (S.G.FieldValuedPoint S.E)) ⧸ H₀.addSubgroupOf ⊤ =>
    ((Quotient.out a : ↥(⊤ : AddSubgroup (S.G.FieldValuedPoint S.E))) : S.G.FieldValuedPoint S.E), Set.finite_range _, fun p => ?_⟩
  let a : ↥(⊤ : AddSubgroup (S.G.FieldValuedPoint S.E)) ⧸ H₀.addSubgroupOf ⊤ :=
    QuotientAddGroup.mk ⟨p, AddSubgroup.mem_top p⟩
  refine ⟨_, ⟨a, rfl⟩, ?_⟩
  have h : (QuotientAddGroup.mk (Quotient.out a) : ↥(⊤ : AddSubgroup (S.G.FieldValuedPoint S.E)) ⧸ H₀.addSubgroupOf ⊤) =
      QuotientAddGroup.mk ⟨p, AddSubgroup.mem_top p⟩ := Quotient.out_eq a
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
  simpa using h

theorem finite_point_family_condition {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.FieldValuedPoint K₀} (int_109 : S.binary_witt_polynomials Z = Set.univ) {R : Set (S.G.FieldValuedPoint S.E)} (hR : R.Finite)
    (A : S.G.FieldValuedPoint S.E → Set (S.G.FieldValuedPoint S.E)) (hcov : ∀ p, ∃ c ∈ R, p ∈ A c) : ∃ c ∈ R, S.point_specialization_condition (A c) Z := by
  classical
  by_contra hno
  push Not at hno
  have hq : ∀ c ∈ R, ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧
      (∀ p ∈ A c, aeval p.1.rep q = 0) ∧ aeval Z.1.rep q ≠ 0 := by
    intro c hc
    have h := hno c hc
    unfold SmoothHomogeneousPresentation.point_specialization_condition at h
    push Not at h
    exact h
  choose! q e h_loc_5649 hqv h_loc_19606 using hq
  have szp_100 : S.point_specialization_condition Set.univ Z := int_109 ▸ (SmoothHomogeneousPresentation.point_condition_iff_specialises S Z Z).2 fun _ _ _ h => h
  have h0 := szp_100 (∏ c ∈ hR.toFinset, q c) (∑ c ∈ hR.toFinset, e c)
    (IsHomogeneous.prod _ _ _ fun c hc => h_loc_5649 c (hR.mem_toFinset.1 hc)) fun p _ => by
      obtain ⟨c, hc, hcp⟩ := hcov p
      rw [map_prod]
      exact Finset.prod_eq_zero (hR.mem_toFinset.2 hc) (hqv c hc p hcp)
  rw [map_prod] at h0
  exact (Finset.prod_ne_zero_iff.2 fun c hc => h_loc_19606 c (hR.mem_toFinset.1 hc)) h0

theorem top_subgroup_condition (hCE : number_field_valuation_hypothesis_2) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.FieldValuedPoint K₀} (int_109 : S.binary_witt_polynomials Z = Set.univ) :
    add_subgroup_condition (⊤ : AddSubgroup (S.G.FieldValuedPoint S.E)) := by
  obtain ⟨H₀, -, hfi, height_ratio_le, K₁, _, _, _, _, Z₀, -, h_le_8020⟩ := hCE S ⊤ fun _ _ => AddSubgroup.mem_top _
  obtain ⟨R, hR, hcov⟩ := exists_finite_valuation_cover_1 S hfi
  obtain ⟨c, -, nonvanishing_on_closed_ball_of_frequently⟩ := finite_point_family_condition S int_109 hR (fun c => S.binary_witt_polynomials (Z₀ + S.const K₁ c)) fun p => by
    obtain ⟨c, hc, hcp⟩ := hcov p
    refine ⟨c, hc, ?_⟩
    rw [SmoothHomogeneousPresentation.IntermediateNumberFields_2.witt_polynomials_add_const, h_le_8020, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact hcp
  have commuting_matrix_polynomial_relation := (SmoothHomogeneousPresentation.point_condition_iff_specialises S _ Z).1 nonvanishing_on_closed_ball_of_frequently
  have hmem : ∀ p, -c + p ∈ H₀ := fun p => by
    have h_mem_666 : p ∈ S.binary_witt_polynomials Z := int_109 ▸ Set.mem_univ p
    have hp : p ∈ S.binary_witt_polynomials (Z₀ + S.const K₁ c) := fun q e hq h => h_mem_666 q e hq (commuting_matrix_polynomial_relation q e hq h)
    rw [SmoothHomogeneousPresentation.IntermediateNumberFields_2.witt_polynomials_add_const, h_le_8020, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hp
    exact hp
  have szp_100 : ∀ p, p ∈ H₀ := fun p => by
    have h := H₀.sub_mem (hmem p) (hmem 0)
    rwa [add_zero, add_sub_cancel_left] at h
  intro m hm s _
  obtain ⟨s', -, hs'⟩ := height_ratio_le m hm s (szp_100 s)
  exact ⟨s', AddSubgroup.mem_top s', hs'⟩

theorem integral_of_empty_locus (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E) (p : S.G.FieldValuedPoint S.E) :
    S.Integral O p := by
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (p.1.rep l)) Finset.univ_nonempty
  have eva_108 : p.1.rep o ≠ 0 := by
    intro h0
    apply (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep p).local_factor_congruence
    funext l
    have h := ho l (Finset.mem_univ l)
    rw [h0, map_zero] at h
    exact (Valuation.zero_iff _).1 (le_antisymm h zero_le)
  refine (SmoothHomogeneousPresentation.is_integral_iff_polynomial_expansion S O (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep p)).2 ⟨o, hΛ o, eva_108, fun l => ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ (ho l (Finset.mem_univ l)) zero_le

end Corollaries_1.LogCotangent_1.valuation_condition_of_theta_locus

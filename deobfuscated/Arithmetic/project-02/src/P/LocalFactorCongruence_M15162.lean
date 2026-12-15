import P.ArithmeticGeometryCondition_M56513

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries_1.LogCotangent_1

namespace arithmetic_geometry_condition_11

variable {K : Ground_1} {A : AbelianVariety_1 K}

theorem local_factor_congruence {m : ℕ} (c : A.AffineRatioCover m) : m ≠ 0 := by
  rintro rfl
  let x : Spec (.of Algebraic_1) := ⟨⊥, Ideal.isPrime_bot⟩
  have h : (1 : A.FieldValuedPoint (algebraMap K Algebraic_1)).left.base x ∈ (⊤ : A.X.left.Opens) := trivial
  rw [← c.cover] at h
  obtain ⟨j, -⟩ := TopologicalSpace.Opens.mem_iSup.1 h
  exact j.elim0

theorem homogeneous_empty_support_case (uniform_basis_bound : abelian_coordinate_compatibility) (presentation : JacobianSystem) {r : ℕ} (c : A.AffineRatioCover (r + 1)) :
    ∃ (n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws)
      (f : Additive (A.FieldValuedPoint (algebraMap K Algebraic_1)) ≃+ G.FieldValuedPoint Algebraic_1), Homogeneous_1 ρ ∧ ω.IntegralSubsetMonomials ∧
      ω.Closed_1 ∧ (∀ b, ω.Λ b = ∅) ∧ ∀ P x, (f (.ofMul P)).BaseChangeCompatibility x ↔ c.affine_ratio_cover_point_coordinates P x := by
  obtain ⟨n, ρ, T, e, hρ, exists_chart_for_parameter_fiber, he⟩ := uniform_basis_bound K A r c
  obtain ⟨ω, G, span, closed, hΛ, hG⟩ := presentation K r (Fin n) ρ hρ T exists_chart_for_parameter_fiber
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := hG Algebraic_1
  exact ⟨n, ρ, ω, G, e.trans e', hρ, span, closed, hΛ, fun P x => (lie_bracket_eq_zero_of_ne _ x).trans (he P x)⟩

variable {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : HomogeneousCoefficientSystem ρ} {G : ω.CompleteProjectiveAdditionLaws}

theorem affine_ratio_cover_compatibility {c : A.AffineRatioCover (r + 1)} {f : Additive (A.FieldValuedPoint (algebraMap K Algebraic_1)) ≃+ G.FieldValuedPoint Algebraic_1}
    (hf : ∀ P x, (f (.ofMul P)).BaseChangeCompatibility x ↔ c.affine_ratio_cover_point_coordinates P x) {X : Set A.X.left} {n' : ℕ}
    {σ : Fin n' → MvPolynomial (Fin (r + 1)) K}
    (hσ : ∀ P y, c.affine_ratio_cover_point_coordinates P y → (Set.range P.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0))
    (P : A.FieldValuedPoint (algebraMap K Algebraic_1)) : (f (.ofMul P)).power_series_evaluation_condition σ ↔ Set.range P.left ⊆ X :=
  (hσ P _ ((hf P _).1 ⟨(f (.ofMul P)).1.rep_nonzero, (f (.ofMul P)).1.mk_rep⟩)).symm

theorem coordinate_height_eq_zero (hΛ : ∀ b, ω.Λ b = ∅) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    ω.filtered_finite_place_log_norm_sum z = 0 := by
  classical
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  rw [finsum_eq_if, if_neg]
  intro h
  obtain ⟨o, ho⟩ := Finite.exists_max fun j => v.valuation F (z j)
  obtain ⟨j, hj⟩ := h o (hΛ o)
  exact absurd (ho j) (not_le.2 hj)

def torus_approximation_of_linear_maps {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (H : AddSubgroup N) : Subgroup M :=
  Subgroup.toAddSubgroup.symm (H.comap f.toAddMonoidHom)

theorem mem_boundary_preimage_iff {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (H : AddSubgroup N)
    (b : M) : b ∈ torus_approximation_of_linear_maps f H ↔ f (.ofMul b) ∈ H :=
  Iff.rfl

end arithmetic_geometry_condition_11

open arithmetic_geometry_condition_11 in
theorem arithmetic_geometry_criterion_2 : arithmetic_geometry_condition_11 := by
  intro uniform_basis_bound cut presentation exists_edge_representatives K _ A m c X hX
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (local_factor_congruence c)
  obtain ⟨n', σ, h_le_7544, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := homogeneous_empty_support_case uniform_basis_bound presentation c
  obtain ⟨A₀, B₀, h⟩ := exists_edge_representatives K r (Fin n) (Fin n') ρ hρ ω G span closed σ h_le_7544
  refine ⟨B₀, fun F _ h_loc_8778 P z hz hP => ?_⟩
  letI : Algebra K F := (IntermediateField.inclusion h_loc_8778).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic_1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic_1 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic_1 z (f (.ofMul P)) ((hf P _).2 hz) ((affine_ratio_cover_compatibility hf hσ P).2 hP) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨torus_approximation_of_linear_maps f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_boundary_preimage_iff, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · rw [← affine_ratio_cover_compatibility hf hσ, ofMul_mul, map_add]
      exact hb _ ((mem_boundary_preimage_iff f H b).1 hb')
  · exact .inr (by simpa [coordinate_height_eq_zero hΛ] using hz')

end AbelianSetting_1

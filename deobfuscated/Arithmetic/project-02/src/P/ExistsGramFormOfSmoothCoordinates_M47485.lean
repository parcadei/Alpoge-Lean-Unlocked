module
public import P.GrowthDualityHypotheses_M48503
public import P.OneMatrixAction_M60378
public import P.SpecializationComparison_M44924

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.SmoothHomogeneousPresentation
open MvPolynomial w_arith.V.EffectiveForm_1

variable (S : SmoothHomogeneousPresentation)

private theorem exists_derivation_over_base_field {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.E Ω]
    (D : Derivation ℚ Ω Ω) : ∃ D' : Derivation S.E Ω Ω, ∀ x, D' x = D x := by
  have hE : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  refine ⟨{ toFun := D
            map_add' := D.map_add
            map_smul' := fun c x => ?_
            map_one_eq_zero' := D.map_one_eq_zero
            leibniz' := D.leibniz }, fun _ => rfl⟩
  have hc : D (algebraMap S.E Ω c) = 0 :=
    IntegralExtensions_2.derivation_zero_of_algebraic_3 D (hE.isAlgebraic c).algebraMap
  rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, hc, smul_zero, add_zero,
    smul_eq_mul]

private theorem exists_rational_derivation_of_derivation {F Ω : Type} [Field F] [Field Ω] [CharZero Ω] [Algebra F Ω]
    (D : Derivation F Ω Ω) : ∃ D' : Derivation ℚ Ω Ω, ∀ x, D' x = D x :=
  ⟨{ toFun := D
     map_add' := D.map_add
     map_smul' := fun c x => map_rat_smul D c x
     map_one_eq_zero' := D.map_one_eq_zero
     leibniz' := D.leibniz }, fun _ => rfl⟩

theorem FieldPointCoordinateData.exists_gram_form_of_smooth_coordinates {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (Γ : S.FieldPointCoordinateData g θ P o ξ C) :
    ∃ t : Fin Γ.p → Fin Γ.a → C, ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.point_derivation_coordinate D P b = ∑ j, algebraMap C Ω (t i j) * D (algebraMap C Ω (Γ.u j)) := by
  classical
  set y : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t with hy
  have hbasis : IsTranscendenceBasis ℚ y := Γ.basis
  obtain ⟨e, he⟩ := IntegralExtensions_2.exists_coordinate_derivation_basis_1 (E := ℚ) (C := Ω) (K := Ω) hbasis
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ (D : Derivation ℚ Ω Ω) x, D x = ∑ k, D (y k) * e k x := by
    intro D x
    have h0 : (D - ∑ k, D (y k) • e k) x = 0 := by
      refine IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin _ ?_ (hbasis.isAlgebraic_field.isAlgebraic x)
      rintro _ ⟨j, rfl⟩
      simp [he, -Fintype.sum_sum_type]
    simpa [sub_eq_zero, -Fintype.sum_sum_type] using h0
  have hcomm : ∀ k l x, e k (e l x) = e l (e k x) := by
    intro k l x
    rw [← sub_eq_zero, ← Derivation.commutator_apply, parabolic_lie_automorphism_exp_of_nilpotent_ad]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Derivation.commutator_apply, he, he]
    split_ifs <;> simp
  choose odd_box_size_mul_square heE using fun k => exists_derivation_over_base_field S (e k)
  have h_loc_21805 : ∀ (D : Derivation S.E Ω Ω) b, S.point_derivation_coordinate D P b = S.ω.value_1 b o ξ (D.restrictScalars S.k) :=
    fun D b => S.G.sum_assignment_terms S.homogeneous b (D.restrictScalars S.k) Γ.is_unit_of_invertible_change Γ.reindex_auxiliary_polynomial
  have h_loc_23292 : ∀ (D : Derivation S.E Ω Ω) b, S.point_derivation_coordinate D P b = ∑ l, aeval ξ (S.ω.c b o l) * D (ξ l) :=
    fun D b => h_loc_21805 D b
  have coefficient_linear_map_3 : ∀ (D : Derivation S.E Ω Ω) i, ∑ b, Γ.lam i b • S.point_derivation_coordinate D P b =
      ∑ k, D (y k) * ∑ b, Γ.lam i b • S.point_derivation_coordinate (odd_box_size_mul_square k) P b := by
    intro D i
    obtain ⟨D₀, h_loc_8654⟩ := exists_rational_derivation_of_derivation D
    have h_ne_zero_305 : ∀ l, D (ξ l) = ∑ k, D (y k) * odd_box_size_mul_square k (ξ l) := fun l => by
      rw [← h_loc_8654, parabolic_lie_automorphism_exp_of_nilpotent_ad]
      simp only [h_loc_8654, heE]
    simp only [h_loc_23292, Algebra.smul_def, h_ne_zero_305, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
  set τ : Fin Γ.p → Fin Γ.a → Ω := fun i j => ∑ b, Γ.lam i b • S.point_derivation_coordinate (odd_box_size_mul_square (Sum.inl j)) P b with hτ
  have h_loc_5061 : ∀ (s : Γ.T) j, odd_box_size_mul_square (Sum.inr s) (algebraMap C Ω (Γ.u j)) = 0 := by
    intro s j
    rw [heE]
    simpa [hy] using he (Sum.inr s) (Sum.inl j)
  have house_zero_2 : ∀ s i, ∑ b, Γ.lam i b • S.point_derivation_coordinate (odd_box_size_mul_square (Sum.inr s)) P b = 0 :=
    fun s => (Γ.kernel _).1 (h_loc_5061 s)
  have complex_function_pairing : ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.point_derivation_coordinate D P b = ∑ j, τ i j * D (algebraMap C Ω (Γ.u j)) := by
    intro D i
    rw [coefficient_linear_map_3, Fintype.sum_sum_type]
    simp only [house_zero_2, mul_zero, Finset.sum_const_zero, add_zero, hy, Sum.elim_inl]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hclosed : ∀ s i j, e (Sum.inr s) (τ i j) = 0 := by
    intro s i j
    have hc : ∀ b, odd_box_size_mul_square (Sum.inr s) (S.point_derivation_coordinate (odd_box_size_mul_square (Sum.inl j)) P b) =
        odd_box_size_mul_square (Sum.inl j) (S.point_derivation_coordinate (odd_box_size_mul_square (Sum.inr s)) P b) := by
      intro b
      have h : odd_box_size_mul_square (Sum.inr s) (S.ω.value_1 b o ξ (odd_box_size_mul_square (Sum.inl j))) -
          odd_box_size_mul_square (Sum.inl j) (S.ω.value_1 b o ξ (odd_box_size_mul_square (Sum.inr s))) =
          S.ω.value_1 b o ξ (fun x => odd_box_size_mul_square (Sum.inr s) (odd_box_size_mul_square (Sum.inl j) x) - odd_box_size_mul_square (Sum.inl j) (odd_box_size_mul_square (Sum.inr s) x)) :=
        S.closed Ω o ξ Γ.reindex_auxiliary_polynomial b ((odd_box_size_mul_square (Sum.inr s)).restrictScalars S.k) ((odd_box_size_mul_square (Sum.inl j)).restrictScalars S.k)
      rw [h_loc_21805, h_loc_21805, ← sub_eq_zero]
      refine h.trans (Finset.sum_eq_zero fun l _ => ?_)
      simp only [heE, hcomm, sub_self, mul_zero]
    rw [← heE, hτ, map_sum]
    calc ∑ b, odd_box_size_mul_square (Sum.inr s) (Γ.lam i b • S.point_derivation_coordinate (odd_box_size_mul_square (Sum.inl j)) P b)
        = ∑ b, odd_box_size_mul_square (Sum.inl j) (Γ.lam i b • S.point_derivation_coordinate (odd_box_size_mul_square (Sum.inr s)) P b) :=
          Finset.sum_congr rfl fun b _ => by rw [Derivation.map_smul, Derivation.map_smul, hc]
      _ = odd_box_size_mul_square (Sum.inl j) (∑ b, Γ.lam i b • S.point_derivation_coordinate (odd_box_size_mul_square (Sum.inr s)) P b) := (map_sum _ _ _).symm
      _ = 0 := by rw [house_zero_2, map_zero]
  have halg : ∀ i j, IsAlgebraic (gen fun j => algebraMap C Ω (Γ.u j)) (τ i j) := by
    intro i j
    have : CharZero (gen fun j => algebraMap C Ω (Γ.u j)) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (gen fun j => algebraMap C Ω (Γ.u j))).injective
    refine IntegralExtensions_2.is_algebraic_of_derivations_zero (fun D => ?_)
    obtain ⟨D₀, h_loc_8654⟩ := exists_rational_derivation_of_derivation D
    have hU : ∀ j, D₀ (algebraMap C Ω (Γ.u j)) = 0 := fun j => by
      rw [h_loc_8654]
      exact D.map_algebraMap ⟨_, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
    rw [← h_loc_8654, parabolic_lie_automorphism_exp_of_nilpotent_ad, Fintype.sum_sum_type]
    simp [hy, hU, hclosed]
  choose t ht using fun i j => RingHom.mem_range.1 ((Γ.closure (τ i j)).2 (halg i j))
  refine ⟨t, fun D i => ?_⟩
  rw [complex_function_pairing]
  simp only [ht]

end Corollaries_1.LogCotangent_1.SmoothHomogeneousPresentation

module
public import P.ArithmeticAction_M10593
public import P.HomogeneousAdditionBaseChange_M03936
public import P.WittHomMapConst_M51495
public import P.DerivationExtensionCompatibility_M64960
public import P.OneMatrixAction_M54858

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.SmoothHomogeneousPresentation
open NumberField MvPolynomial
variable (S : SmoothHomogeneousPresentation) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

instance : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
instance : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective

theorem exists_joint_measure_of_steps {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K) (hi : Function.Injective i)
    (φ : A →ₐ[S.E] L) : ∃ J : AddSubgroup (S.G.FieldValuedPoint K × S.G.FieldValuedPoint L),
      (∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.BaseChangeCompatibility (fun l => i (z l)) ∧ p.BaseChangeCompatibility fun l => φ (z l)) ∧
      ∀ c, (S.const K c, S.const L c) ∈ J := by
  exact IntermediateNumberFields.exists_joint_measure_of_steps S i hi φ

theorem specializes_zsmul {P : S.G.FieldValuedPoint K} {p : S.G.FieldValuedPoint L} (h : P.Specialises_1 S.E p) (n : ℤ) :
    (n • P).Specialises_1 S.E (n • p) := by
  exact IntermediateNumberFields.specializes_zsmul S h n

theorem point_condition_iff_specialises (P : S.G.FieldValuedPoint K) (δ : S.G.FieldValuedPoint L) :
    S.point_specialization_condition (S.binary_witt_polynomials P) δ ↔ P.Specialises_1 S.E δ := by
  exact IntermediateNumberFields.point_condition_iff_specialises S P δ

theorem exists_field_of_definition (P : S.G.FieldValuedPoint K) : ∃ (K₀ : IntermediateField S.E K) (P₀ : S.G.FieldValuedPoint K₀),
    S.projective_polynomial_condition P₀ ∧ S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀ = P := by
  exact IntermediateNumberFields.exists_field_of_definition S P

theorem projective_polynomial_condition.adjoin_eq_top_of_consecutive_orders {P : S.G.FieldValuedPoint K} (h : S.projective_polynomial_condition P) {ξ b} (hξ : P.BaseChangeCompatibility ξ) (hb : ξ b = 1) :
    IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := by
  exact IntermediateNumberFields.projective_polynomial_condition.adjoin_eq_top_of_consecutive_orders S h hξ

theorem witt_polynomials_map_invariant (f : K →ₐ[S.E] L) (P : S.G.FieldValuedPoint K) :
    S.binary_witt_polynomials (S.G.map S.homogeneous (f.restrictScalars S.k) P) = S.binary_witt_polynomials P := by
  exact IntermediateNumberFields.witt_polynomials_map_invariant S f P

theorem projective_polynomial_condition.exists_algebra_hom_on_generated_subalgebra {P : S.G.FieldValuedPoint K} (h : S.projective_polynomial_condition P) {Q : S.G.FieldValuedPoint L} (hPQ : P.Specialises_1 S.E Q)
    (hQP : Q.Specialises_1 S.E P) : ∃ f : K →ₐ[S.E] L, S.G.map S.homogeneous (f.restrictScalars S.k) P = Q := by
  exact IntermediateNumberFields.projective_polynomial_condition.exists_algebra_hom_on_generated_subalgebra S h hPQ hQP

theorem mem_point_subgroup_iff (P : S.G.FieldValuedPoint K) (b : S.G.FieldValuedPoint S.E) :
    b ∈ S.point_subgroup P ↔ ∀ p ∈ S.binary_witt_polynomials P, p + b ∈ S.binary_witt_polynomials P := by
  exact IntermediateNumberFields_2.mem_point_subgroup_iff S P b

theorem projective_polynomial_condition.exists_translation_action {P : S.G.FieldValuedPoint K} (h : S.projective_polynomial_condition P) :
    ∃ τ : Multiplicative (S.point_subgroup P) →* (K ≃ₐ[S.E] K), ∀ b : S.point_subgroup P,
      S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b := by
  exact IntermediateNumberFields_2.projective_polynomial_condition.exists_translation_action S h

theorem _root_.Corollaries_1.LogCotangent_1.add_subgroup_condition.stalk_residue_of_sub_mem_maximal_ideal {A M X : Type} [AddCommGroup A] [Group M] [MulAction M X]
    {H : AddSubgroup A} (hH : add_subgroup_condition H) (τ : Multiplicative H →* M) {x : X}
    (hx : (Set.range fun b => τ b • x).Finite) (b : Multiplicative H) : τ b • x = x := by
  exact ArithmeticGroupActions.smul_eq_self_of_finite_orbit hH τ hx b

theorem point_derivation_coordinate_const (D : Derivation S.E K K) (c : S.G.FieldValuedPoint S.E) : S.point_derivation_coordinate D (S.const K c) = 0 := by
  exact NumberFieldExtension_1.point_derivation_coordinate_const S D c

theorem exists_derivation_iff_mem_span (f : K →ₐ[S.E] L) {n : Type} [Finite n] (P : n → S.G.FieldValuedPoint K) (v : n → Fin S.ω.g → L) :
    (∃ D : Derivation S.E L L, ∀ i, S.point_derivation_coordinate D (S.G.map S.homogeneous (f.restrictScalars S.k) (P i)) = v i) ↔
      v ∈ Submodule.span L (Set.range fun (D : Derivation S.E K K) i a => f (S.point_derivation_coordinate D (P i) a)) := by
  exact NumberFieldExtension_1.exists_derivation_iff_mem_span S f P v

theorem homogeneous_eval_iff_derivation (f : K →ₐ[S.E] L) (P : S.G.FieldValuedPoint K) (v : Fin S.ω.g → S.E) :
    (∃ D : Derivation S.E L L, S.point_derivation_coordinate D (S.G.map S.homogeneous (f.restrictScalars S.k) P) =
      fun a => algebraMap S.E L (v a)) ↔ ∃ D : Derivation S.E K K, S.point_derivation_coordinate D P = fun a => algebraMap S.E K (v a) := by
  exact NumberFieldExtension_1.homogeneous_eval_iff_derivation S f P v

theorem exists_span_description_at_point (P : S.G.FieldValuedPoint K) : ∃ (m p : ℕ) (e : Fin m → Fin S.ω.g → S.E)
    (lam : Fin p → Fin S.ω.g → S.E), LinearIndependent S.E e ∧
      (∀ v, (∃ D, S.point_derivation_coordinate D P = fun a => algebraMap S.E K (v a)) ↔ v ∈ Submodule.span S.E (Set.range e)) ∧
      ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
        v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)) := by
  exact NumberFieldExtension_1.exists_span_description_at_point S P

theorem matrix_mul_action_eq_comp_apply (σ τ : S.E ≃ₐ[S.k] S.E) : S.arithmeticAction_1 (σ * τ) = S.arithmeticAction_1 σ * S.arithmeticAction_1 τ := by
  exact ArithmeticGroupActions.matrix_mul_action_eq_comp_apply S σ τ

theorem one_matrix_action : S.arithmeticAction_1 1 = 1 := by
  exact ArithmeticGroupActions.one_matrix_action S

theorem exists_arithmetic_action_pow_fixed (σ : S.E ≃ₐ[S.k] S.E) (p : S.G.FieldValuedPoint S.E) : ∃ j : ℕ, j ≠ 0 ∧ (S.arithmeticAction_1 σ ^ j) p = p := by
  exact ArithmeticGroupActions.exists_arithmetic_action_pow_fixed S σ p

theorem is_integral_iff_polynomial_expansion (O : ValuationSubring S.E) {p : S.G.FieldValuedPoint S.E} {x} (h : p.BaseChangeCompatibility x) :
    S.Integral O p ↔ IntegralAt_1 S.ω.Λ O x := by
  exact ArithmeticGroupActions.is_integral_iff_polynomial_expansion S O h

theorem point_subgroup_condition.exists_smul_mem_bounded_closure {H₀ H : AddSubgroup (S.G.FieldValuedPoint S.E)} (h : S.point_subgroup_condition H₀ H) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ p ∈ H, n • p ∈ H₀ := by
  exact ArithmeticGroupActions.point_subgroup_condition.exists_smul_mem_bounded_closure S h

end Corollaries_1.LogCotangent_1.SmoothHomogeneousPresentation

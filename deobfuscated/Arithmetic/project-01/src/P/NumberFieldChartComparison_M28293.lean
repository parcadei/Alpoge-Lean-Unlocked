import P.CountableSectionsAffineOpen_M87841
import P.EvalSmulOfHomogeneousTernary_M82021
import P.EvalWeightedHomogeneousScale_M93148
import P.ConjugateRelationIffSubMemLattice_M06991
import P.ExistsPolynomialRelationsOfIntegral_M24090

namespace NumberFieldEmbeddings_1

open CategoryTheory AlgebraicGeometry int_106 PairedCoreHypotheses is_dependent_over_set is_dependent_over_set.DifferentialLieComparison Filter Topology MvPolynomial

variable {K : Equ_100} {A : Abe_100 K} {σ : K →+* ℂ} {α : Type} {P : α → WittCoordinateLift A (RingHom.id K)}

theorem section_relation_of_dense_points (dense : ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j, ⊤ ≤ (P j).derivation_compatibility_of_realizations ⁻¹ᵁ O)
    {O : A.X.left.Opens} {n : ℕ} {s : Fin n → Γ(A.X.left, O)} {c : Fin n → ℂ}
    (h : ∀ j, ⊤ ≤ (P j).derivation_compatibility_of_realizations ⁻¹ᵁ O → ∑ k, c k * σ (ev (P j).derivation_compatibility_of_realizations O (s k)) = 0) {Q : WittCoordinateLift A σ} (hQ : ⊤ ≤ Q.derivation_compatibility_of_realizations ⁻¹ᵁ O) :
    ∑ k, c k * ev Q.derivation_compatibility_of_realizations O (s k) = 0 := by
  refine (finite_place_sum.K.obs_100.annihilator_condition_iff σ _ (fun k j => ev (P j).derivation_compatibility_of_realizations O (s k)) _).2 (fun x hx => by_contra fun ne => ?_) c h
  have value {R : Type} [Field R] {i : K →+* R} (Q : WittCoordinateLift A i) (hQ : ⊤ ≤ Q.derivation_compatibility_of_realizations ⁻¹ᵁ O) : ev Q.derivation_compatibility_of_realizations O
      (∑ k, A.X.hom.appLE ⊤ O le_top ((Scheme.ΓSpecIso (.of K)).inv (x k)) * s k) =
        ∑ k, i (x k) * ev Q.derivation_compatibility_of_realizations O (s k) := by
    rw [eval_eq_quadratic_remainder hQ, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← eval_eq_quadratic_remainder hQ, ← eval_eq_quadratic_remainder hQ, ← WeightedHomogeneousEvaluation.eval_spec_map_1 i, ← show Q.derivation_compatibility_of_realizations ≫ A.X.hom = specMap_1 i from Over.w Q.hom]
    exact congrArg (· * _) (WeightedHomogeneousEvaluation.eval_pull hQ A.X.hom (U := ⊤) le_top _)
  obtain ⟨j, hj⟩ := dense (A.X.left.basicOpen _)
    ⟨Q.derivation_compatibility_of_realizations default, (eventually_ne_of_injective_fderiv hQ _).2 ((value Q hQ).trans_ne ne) (Set.mem_univ default)⟩
  have hj' : ⊤ ≤ (P j).derivation_compatibility_of_realizations ⁻¹ᵁ O := fun y m => A.X.left.basicOpen_le _ (hj m)
  exact (eventually_ne_of_injective_fderiv hj' _).1 hj ((value _ hj').trans (hx j hj'))

theorem number_field_chart_comparison [NumberField K] {g n : ℕ} {U : A.X.left.Opens} {t : Fin g → Γ(A.X.left, U)}
    {u : (Fin g → ℂ) →+ WittCoordinateLift A σ} (hu : AbelianUniformizationCondition t u) {L ι : Type} [Field L] [NumberField L] [Fintype ι] (i : L →+* ℂ)
    {f : (Fin g → ℂ) → ι → ℂ} (hf : Differentiable ℂ f) (ne : ∀ z, f z ≠ 0)
    (fixed : ∀ (τ : RingAut ℂ) z, (∀ x, τ (i x) = i x) → specMap_1 (τ : ℂ →+* ℂ) ≫ (u z).derivation_compatibility_of_realizations = (u z).derivation_compatibility_of_realizations →
      ∀ b c, τ (f z c / f z b) = f z c / f z b)
    (dense : ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j, ⊤ ≤ (P j).derivation_compatibility_of_realizations ⁻¹ᵁ O) {z : α → Fin g → ℂ}
    (hz : ∀ j, (u (z j)).derivation_compatibility_of_realizations = specMap_1 σ ≫ (P j).derivation_compatibility_of_realizations) {Q : MvPolynomial ι ℂ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ j, eval (f (z j)) Q = 0) (w : Fin g → ℂ) : eval (f w) Q = 0 := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (ne 0)
  choose m a W s W₀ hs using fun c => abelian_uniformization_base_change hu i (differentiable_pi.1 hf c)
    (differentiable_pi.1 hf b) (Function.ne_iff.2 ⟨0, hb⟩) fun τ z p q => fixed τ z p q b c
  let O : A.X.left.Opens := ⟨⋂ c, W c, isOpen_iInter_of_finite fun c => (W c).isOpen⟩
  have le (c) : O ≤ W c := Set.iInter_subset (fun c => (W c : Set A.X.left)) c
  have h_loc_21430 : (O : Set A.X.left).Nonempty := ⟨genericPoint _, Set.mem_iInter.2 fun c =>
    ((genericPoint_spec _).mem_open_set_iff (W c).isOpen).2 ((W₀ c).elim fun v => ⟨v.1, trivial, v.2⟩)⟩
  let E : Γ(A.X.left, O) →+* {z // ⊤ ≤ (u z).derivation_compatibility_of_realizations ⁻¹ᵁ O} → ℂ := RingHom.pi fun z => (sections_to_point_ring _ z.2).hom
  let r (c) := ∑ k, i (a c k) • E (A.X.left.presheaf.map (homOfLE (le c)).op (s c k))
  have hr (z : {z // ⊤ ≤ (u z).derivation_compatibility_of_realizations ⁻¹ᵁ O}) : f z = f z b • fun c => r c z := _root_.funext fun c =>
    (hs c z fun y m => le c (z.2 m)).trans (congrArg _ (Eq.symm ((Finset.sum_apply ..).trans
      (Finset.sum_congr rfl fun k _ => congrArg (i (a c k) * ·) ((eval_eq_quadratic_remainder z.2 _).symm.trans (integer_witt_lift_compatible (le c) z.2 _))))))
  have mem : aeval r Q ∈ Algebra.adjoin ℂ (MonoidHom.mrange E : Set _) :=
    eval₂_mem (fun _ _ => algebraMap_mem _ _) fun c =>
      sum_mem fun k _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (by exact ⟨_, rfl⟩)) _
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at mem
  obtain ⟨l, c, v, e⟩ := Submodule.mem_span_set'.1 mem
  choose s' hs' using fun k => (v k).2
  have value (z : {z // ⊤ ≤ (u z).derivation_compatibility_of_realizations ⁻¹ᵁ O}) : eval (f z) Q = f z b ^ n * ∑ k, c k * ev (u z).derivation_compatibility_of_realizations O (s' k) := by
    refine (congrArg (eval · Q) (hr z)).trans ((eval_smul_of_homogeneous_ternary hQ _ _).trans (congrArg _ ?_))
    refine (comp_aeval_apply r (Pi.evalAlgHom ℂ _ z) Q).symm.trans ?_
    rw [← e, map_sum]
    exact Finset.sum_congr rfl fun k _ => congrArg (c k * ·) ((congrFun (hs' k) z).symm.trans (eval_eq_quadratic_remainder z.2 _).symm)
  refine (isClosed_eq ((continuous_eval Q).comp hf.continuous) continuous_const).closure_subset
    (mem_closure_iff_frequently.2 ((DualLieFrames.T.frequently_preimage_top hu h_loc_21430 w).mono fun y hy => (value ⟨y, hy⟩).trans ?_))
  rw [section_relation_of_dense_points dense (fun j hj => ?_) hy, mul_zero]
  obtain ⟨p, q⟩ := SchemeGeometry_5.map_witt_eval_1 hj σ
  rw [← hz] at p q
  simpa only [q] using (mul_eq_zero.1 ((value ⟨_, p⟩).symm.trans (zero j))).resolve_left
    (pow_ne_zero n (left_ne_zero_of_smul ((hr ⟨_, p⟩).symm.trans_ne (ne _))))

end NumberFieldEmbeddings_1

import P.GaloisEquivariantOrbitData_M98976
import P.TenVariableDegreeInduction_M89297
import P.ExistsBihomogeneousCoordinates_M66894
import P.MemGeometricRelationIdealIff_M64859
import P.ExistsLocalCoordinateSections_M38224
import P.IntegralAndFiniteTypeTensor_M78347
import P.EvalWeightedHomogeneousScale_M94554
import P.ExistsValuationAdaptedCoordinates_M57733
import P.ExistsGradingOfHomogeneousKernel_M23563
import P.ExistsDisjointReindexing_M92338

namespace is_dependent_over_set

open CategoryTheory AlgebraicGeometry Limits MvPolynomial int_106 PairedCoreHypotheses MonoidalCategory CartesianMonoidalCategory
section
variable {k Ω G ι : Type} [Field k] [Field Ω] {e : k →+* Ω} [AddCommGroup G] {x : G → ι → Ω}
  {X : Over (Spec (.of k))} {c : SmoothCoordinateFrame X ι} {θ : (spec e ⟶ X) ≃ G} (h₁ : ∀ P, c.EtaleSolution P.left (x (θ P)))
include h₁

end

section
variable {k : Equ_100} {G ι : Type} [AddCommGroup G] {x : G → ι → Alg_100} {X : Over (Spec (.of k))}
  {c : SmoothCoordinateFrame X ι} {θ : (spec (algebraMap k Alg_100) ⟶ X) ≃ G} (h₁ : ∀ P, c.EtaleSolution P.left (x (θ P)))
include h₁

theorem exists_rational_zero_of_projective_invariance (h0 : x 0 ≠ 0)
    (cont_diff_at_smul_fderiv_apply : ∀ g : compatible_group_actions k, ∃ u : Alg_100, u ≠ 0 ∧ (fun i => g.1 (x 0 i)) = u • x 0) :
    ∃ z : 𝟙_ (Over (Spec (.of k))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have m : ∀ i, x 0 i / x 0 j ∈ k := fun i => by
    have := card_common_zeros_le_of_not_dvd.exists_galois_extension_of_solution ℚ
    rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    obtain ⟨u, u0, hu⟩ := cont_diff_at_smul_fderiv_apply ⟨γ.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ⟩
    rw [map_div₀]
    exact (congrArg₂ (· / ·) (congrFun hu i) (congrFun hu j)).trans (mul_div_mul_left _ _ u0)
  have a := h₁ (θ.symm 0)
  rw [Equiv.apply_symm_apply] at a
  obtain ⟨Q, -, hQ⟩ := SmoothCoordinateFrame.EtaleSolution.ten_variable_degree_induction c (RingHom.id k) (algebraMap k Alg_100) (P := θ.symm 0)
    (x := fun i => ⟨_, m i⟩) (a.smul.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
      simp [div_eq_inv_mul, Units.smul_def]⟩)
  have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
  refine ⟨Over.homMk Q.left w, ?_⟩
  rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
    Equiv.apply_symm_apply]

end

theorem EquivariantProjectiveCoordinates.equivariant_addition_criterion {k : Equ_100} {G ι : Type} [Finite ι] [AddCommGroup G] [DistribMulAction (compatible_group_actions k) G]
    {x : G → ι → Alg_100} (h : EquivariantProjectiveCoordinates k x)
    (law : EquivariantRadialContraction (RingHom.id Alg_100) (fun (a : G × G) (j : Fin 2) => x (![a.1, a.2] j))
      fun a => x (a.1 - a.2)) : ∃ (A : Abe_100 k) (c : SmoothCoordinateFrame A.X ι) (θ : TranslatedThresholdFamily A ≃+ G),
      (∀ (g : compatible_group_actions k) P, θ (g • P) = g • θ P) ∧ (∀ P, c.EtaleSolution P.derivation_compatibility_of_realizations (x (θ P))) ∧
      ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R),
        (∃ j, IsUnit (y j)) → ((∃ P : WittCoordinateLift A e, c.EtaleSolution P.derivation_compatibility_of_realizations y) ↔ ∀ (p : MvPolynomial ι k) d,
          p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k Alg_100) (x a) p = 0) → eval₂ e y p = 0) := by
  obtain ⟨X, _, _, c, θ, h₁, h₂⟩ := h.smooth_frame_specialization_1
  have key : ∀ (P : spec (algebraMap k Alg_100) ⟶ X) a, c.EtaleSolution P.left (x a) → θ P = a := fun P a ha => by
    obtain ⟨u, hu⟩ := ha.smul.1 (h₁ P)
    exact h.inj _ _ u hu
  have cont_diff_at_smul_fderiv_apply : ∀ (g : compatible_group_actions k) a, ∃ u : Alg_100, u ≠ 0 ∧ (fun i => g.1 (x a i)) = u • x (g • a) :=
    fun g a => (h.smul g a).imp fun u hu => ⟨fun z => h.ne a (funext fun i => by
      simpa [z] using congrFun hu i), hu⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := integral_and_finite_type_tensor X X
  obtain ⟨_, _⟩ := integral_and_finite_type_tensor (X ⊗ X) X
  have exi_136 : ∀ (T : Over (Spec (.of k))) [LocallyOfFiniteType T.hom],
      residue_polynomial_condition ((·.left) '' (Set.univ : Set (spec (algebraMap k Alg_100) ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact homogeneous_mem_span_of_degree_gt _ T
  have exists_bounded_block_normal_form := law.ten_variable_degree_induction k fun g a => ⟨(g⁻¹ • a.1, g⁻¹ • a.2), fun j => by
    fin_cases j
    · simpa using cont_diff_at_smul_fderiv_apply g (g⁻¹ • a.1)
    · simpa using cont_diff_at_smul_fderiv_apply g (g⁻¹ • a.2), by
    simpa [← smul_sub] using h.smul g (g⁻¹ • (a.1 - a.2))⟩
  obtain ⟨s, hs⟩ := exists_group_hom_of_mul_on_points c (exi_136 (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (exists_local_coordinate_sections h₁ ![fst X X, snd X X] exists_bounded_block_normal_form P.1).imp fun _ a => a.imp fun _ b => ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ := exists_rational_zero_of_projective_invariance h₁ (h.ne 0) fun g => by simpa using cont_diff_at_smul_fderiv_apply g 0
  obtain ⟨grp, hg⟩ := group_law_of_subtraction θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => lift_unique_1 (exi_136 X) fun P _ => e P) fun f g e => lift_unique_1 (exi_136 _) fun P _ => e P
  refine ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨θ, hg⟩, fun g P => key _ _ ?_, h₁, h₂⟩
  obtain ⟨u, u0, hu⟩ := cont_diff_at_smul_fderiv_apply g (θ P)
  refine ((h₁ P).map c (g.1 : Alg_100 →+* Alg_100)).smul.2 ⟨(Units.mk0 u u0)⁻¹, ?_⟩
  exact (eq_inv_smul_iff.2 hu.symm)

end is_dependent_over_set

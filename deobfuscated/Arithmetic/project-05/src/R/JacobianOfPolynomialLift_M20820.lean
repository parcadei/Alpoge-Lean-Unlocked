import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.CoordinateEqAppTop_M08729
import R.SpecMorphismAppTop_M11258
import R.OpenPolynomialMapOverBase_M36733
import R.AppTopCompApply_M92400
import R.AppTopCompApply_M75494
import R.AffineCoordinateEqSpecVariable_M34720
import R.SmoothSpecMapCompIso_M69179
import R.SumSubstitutionConstant_M67550

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem jacobian_of_polynomial_lift (k : Type u) [Field k] (M n q : ℕ)
    (lift : Fin q → MvPolynomial (Fin n) Γ(affine_space k (ULift.{u, 0} (Fin M)), ⊤))
    (s : Fin q → Fin n) :
    affine_coordinate_section_1 k M n q (fun j => homogeneous_matrix_action k M n (lift j)) s =
      homogeneous_matrix_action k M n
        (Matrix.det (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (lift j))) := by
  have key : ∀ i j : Fin q,
      selected_jacobian_matrix k M n q (fun j => homogeneous_matrix_action k M n (lift j)) s i j =
        (polynomial_global_sections_equiv k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm
          (homogeneous_matrix_action k M n (MvPolynomial.pderiv (s i) (lift j))) := by
    intro i j
    have h0 : affine_equation_polynomial k M n q (fun j => homogeneous_matrix_action k M n (lift j)) j
        = (polynomial_global_sections_equiv k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm (homogeneous_matrix_action k M n (lift j)) := rfl
    rw [selected_jacobian_apply, h0]
    exact polynomial_sections_equiv_apply k M n (s i) (lift j)
  have h_loc_21243 : selected_jacobian_matrix k M n q (fun j => homogeneous_matrix_action k M n (lift j)) s =
      ((((polynomial_global_sections_equiv k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm.toRingHom).comp
          (homogeneous_matrix_action k M n)).mapMatrix)
        (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (lift j)) := by
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, RingHom.coe_comp,
      Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    exact key i j
  show polynomial_global_sections_equiv k (ULift.{u, 0} (Fin M ⊕ Fin n))
      (selected_jacobian_matrix k M n q (fun j => homogeneous_matrix_action k M n (lift j)) s).det = _
  rw [h_loc_21243, ← RingHom.map_det]
  simp

theorem closed_embedding_polynomial_lift (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (is_term_of_coordinate_selection : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u, 0} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n q : ℕ) (b : Fin n → B')
    (he : e ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M)) = is_term_of_coordinate_selection)
    (rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤))
    (lift : Fin q → MvPolynomial (Fin n) Γ(affine_space k (ULift.{u, 0} (Fin M)), ⊤))
    (hlift : ∀ j, MvPolynomial.map (e.appTop).hom (lift j) = rel j)
    (s : Fin q → Fin n) :
    (affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b).appTop
        (affine_coordinate_section_1 k M n q (fun j => homogeneous_matrix_action k M n (lift j)) s) =
      (Scheme.ΓSpecIso B').inv
        (Matrix.det (Matrix.of fun i j : Fin q =>
          MvPolynomial.eval₂ σ.hom b ((MvPolynomial.pderiv (s i)) (rel j)))) := by
  have is_unit_of_matrix_base_change : ∀ i j : Fin q,
      (MvPolynomial.map (CommRingCat.Hom.hom (Scheme.Hom.appTop e)))
          (MvPolynomial.pderiv (s i) (lift j)) = MvPolynomial.pderiv (s i) (rel j) := by
    intro i j
    rw [← MvPolynomial.pderiv_map, hlift j]
  have hM1 : ((MvPolynomial.map (CommRingCat.Hom.hom (Scheme.Hom.appTop e))).mapMatrix
        (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (lift j)))
      = Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (rel j) := by
    refine Matrix.ext fun i j => ?_
    simpa [RingHom.mapMatrix_apply] using is_unit_of_matrix_base_change i j
  have hM2 : ((MvPolynomial.eval₂Hom (CommRingCat.Hom.hom σ) b).mapMatrix
        (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (rel j)))
      = Matrix.of fun i j : Fin q =>
          MvPolynomial.eval₂ (CommRingCat.Hom.hom σ) b (MvPolynomial.pderiv (s i) (rel j)) := by
    refine Matrix.ext fun i j => ?_
    simp [RingHom.mapMatrix_apply]
  rw [jacobian_of_polynomial_lift k M n q lift s,
    affine_coordinate_evaluation k A is_term_of_coordinate_selection M e σ n b he]
  congr 1
  rw [RingHom.map_det, hM1]
  show (MvPolynomial.eval₂Hom (CommRingCat.Hom.hom σ) b)
      (Matrix.det (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (rel j))) = _
  rw [RingHom.map_det, hM2]

theorem scheme_field_selection_principle : affine_chart_principle.{u} := by
  intro k _ _ X Y A elimination_ideal self_adjoint_lie_projection_reindex is_term_of_coordinate_selection _ _ _ _ i _ _ M ρ _ hρ r h _ _ y
  have : IsAffine X := isAffine_of_isAffineHom (f := i)
  obtain ⟨V, hyV, h_loc_11180, B', τ, relation_coefficients, hτ, h_lt_1051, hpb⟩ :=
    StandardSmoothChart.exists_local_smooth_chart i r h y
  have := h_lt_1051
  let _ : Algebra Γ(A, ⊤) B' := (CommRingCat.Hom.hom τ).toAlgebra
  have halg : (algebraMap Γ(A, ⊤) B') = CommRingCat.Hom.hom τ := rfl
  obtain ⟨⟨ι, κ, hκ, hι, P, h_arg_2624⟩⟩ := hτ
  have := hι
  have := hκ
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : DecidableEq κ := Classical.decEq κ
  have hA : Algebra.IsStandardSmooth Γ(A, ⊤) B' := ⟨⟨ι, κ, hκ, hι, ⟨P⟩⟩⟩
  have hss : RingHom.IsStandardSmooth (CommRingCat.Hom.hom τ) := hA
  have h_loc_1134 : Smooth (affine_morphism_from_sections A τ) :=
    StandardSmoothChart.smooth_spec_map_comp_iso τ hss
  have := h_loc_1134
  obtain ⟨n, ev, hn⟩ : ∃ (n : ℕ) (_ : ι ≃ Fin n), Nat.card ι = n :=
    ⟨_, Finite.equivFin ι, rfl⟩
  obtain ⟨q, eval_append_rename_right, hq⟩ : ∃ (q : ℕ) (_ : κ ≃ Fin q), Nat.card κ = q :=
    ⟨_, Finite.equivFin κ, rfl⟩
  have h_le_52 : Nat.card ι - Nat.card κ = r := h_arg_2624
  have hle : Nat.card κ ≤ Nat.card ι := Nat.card_le_card_of_injective P.map P.map_inj
  have hnq : n = q + r := by omega
  obtain ⟨b, hb⟩ : ∃ b : Fin n → B', b = fun t => P.val (ev.symm t) := ⟨_, rfl⟩
  obtain ⟨rel, h_arg_3215⟩ : ∃ rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤),
      rel = fun j => MvPolynomial.rename ⇑ev (P.relation (eval_append_rename_right.symm j)) := ⟨_, rfl⟩
  obtain ⟨s, h_arg_4937⟩ : ∃ s : Fin q → Fin n, s = fun j => ev (P.map (eval_append_rename_right.symm j)) := ⟨_, rfl⟩
  have h_inj_46 : Function.Injective s := by
    intro a₁ a₂ hab
    simp only [h_arg_4937] at hab
    exact eval_append_rename_right.symm.injective (P.map_inj (ev.injective hab))
  have h_loc_23964 : (b ∘ ⇑ev) = P.val := by
    funext x
    simp [hb]
  have hvb : (P.val ∘ ⇑ev.symm) = b := by
    funext t
    simp [hb]
  have heval : ∀ p : MvPolynomial ι Γ(A, ⊤),
      MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b (MvPolynomial.rename ⇑ev p) =
        MvPolynomial.aeval P.val p := by
    intro p
    rw [MvPolynomial.eval₂_rename, h_loc_23964, MvPolynomial.aeval_def, halg]
  have hE : ∀ x : MvPolynomial (Fin n) Γ(A, ⊤),
      MvPolynomial.aeval P.val (MvPolynomial.rename ⇑ev.symm x) =
        MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b x := by
    intro x
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_rename, hvb, halg]
  have h_loc_11069 : ∀ x : MvPolynomial ι Γ(A, ⊤),
      MvPolynomial.aeval P.val x = 0 ↔ x ∈ Ideal.span (Set.range P.relation) := by
    intro x
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    simp [RingHom.mem_ker]
  have h_mem_1283 : ∀ j : κ, MvPolynomial.aeval P.val (P.relation j) = 0 := fun j =>
    (h_loc_11069 _).mpr (Ideal.subset_span ⟨j, rfl⟩)
  have hsub : Ideal.map (MvPolynomial.rename ⇑ev) (Ideal.span (Set.range P.relation))
      ≤ Ideal.span (Set.range rel) := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro z ⟨j, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    exact Ideal.subset_span ⟨eval_append_rename_right j, by simp [h_arg_3215]⟩
  have exists_det_difference_representation : RingHom.ker (MvPolynomial.eval₂Hom (CommRingCat.Hom.hom τ) b) =
      Ideal.span (Set.range rel) := by
    apply le_antisymm
    · intro x hx
      have hx' : MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b x = 0 := by
        simpa [RingHom.mem_ker] using hx
      have h1 : MvPolynomial.rename ⇑ev.symm x ∈ Ideal.span (Set.range P.relation) :=
        (h_loc_11069 _).mp (by rw [hE x]; exact hx')
      have h2 := hsub (Ideal.mem_map_of_mem _ h1)
      rw [MvPolynomial.rename_rename, Equiv.self_comp_symm] at h2
      simpa using h2
    · rw [Ideal.span_le]
      rintro z ⟨j, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, h_arg_3215]
      rw [heval]
      exact h_mem_1283 _
  have h_loc_14040 : ∀ i₀ j₀ : Fin q,
      MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b (MvPolynomial.pderiv (s i₀) (rel j₀)) =
        MvPolynomial.aeval P.val (P.jacobiMatrix (eval_append_rename_right.symm i₀) (eval_append_rename_right.symm j₀)) := by
    intro i₀ j₀
    simp only [h_arg_4937, h_arg_3215]
    rw [MvPolynomial.pderiv_rename (f := ⇑ev) ev.injective, heval, P.jacobiMatrix_apply]
  have hj := P.jacobian_eq_jacobiMatrix_det
  have dif_105 : (Matrix.of fun i₀ j₀ : Fin q =>
        MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b
          (MvPolynomial.pderiv (s i₀) (rel j₀))).det = P.jacobian := by
    have h1 : (Matrix.of fun i₀ j₀ : Fin q =>
          MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b
            (MvPolynomial.pderiv (s i₀) (rel j₀)))
        = (P.jacobiMatrix.map ⇑(MvPolynomial.aeval P.val).toRingHom).submatrix
            ⇑eval_append_rename_right.symm ⇑eval_append_rename_right.symm := by
      refine Matrix.ext fun i₀ j₀ => ?_
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.map_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact h_loc_14040 i₀ j₀
    rw [h1, Matrix.det_submatrix_equiv_self, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa [Algebra.Generators.algebraMap_apply] using hj.symm
  have hgen : ∀ x : B', ∃ p : MvPolynomial (Fin n) Γ(A, ⊤),
      MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b p = x := by
    intro x
    refine ⟨MvPolynomial.rename ⇑ev (P.σ x), ?_⟩
    rw [heval]
    exact P.aeval_val_σ x
  choose lift h_arg_3044 using fun j : Fin q => exists_polynomial_representative_1 k A M ρ n q rel j
  have hΔ : IsUnit ((affine_coordinate_specialization k A is_term_of_coordinate_selection M ρ τ n b).appTop
      (affine_coordinate_section_1 k M n q (fun j => homogeneous_matrix_action k M n (lift j)) s)) := by
    rw [closed_embedding_polynomial_lift k A is_term_of_coordinate_selection M ρ τ n q b hρ rel lift h_arg_3044 s]
    have h2 : IsUnit ((Matrix.of fun i₀ j₀ : Fin q =>
        MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b
          ((MvPolynomial.pderiv (s i₀)) (rel j₀))).det) := by
      rw [dif_105]
      exact P.jacobian_isUnit
    exact h2.map ((Scheme.ΓSpecIso B').inv).hom
  have h_loc_13169 : Smooth (affine_morphism_from_sections A τ ≫ is_term_of_coordinate_selection) := by infer_instance
  have h_finite_11 : LocallyOfFiniteType (affine_morphism_from_sections A τ ≫ is_term_of_coordinate_selection) := by infer_instance
  have h_loc_22695 : QuasiCompact (affine_morphism_from_sections A τ ≫ is_term_of_coordinate_selection) := by infer_instance
  refine ⟨V, hyV, h_loc_11180, Spec B', affine_morphism_from_sections A τ ≫ is_term_of_coordinate_selection, inferInstance, h_loc_13169,
    h_finite_11, h_loc_22695, affine_morphism_from_sections A τ, h_loc_1134, rfl, relation_coefficients, h_lt_1051, hpb, n, q, hnq,
    affine_coordinate_specialization k A is_term_of_coordinate_selection M ρ τ n b, ?_, ?_, (fun j => homogeneous_matrix_action k M n (lift j)),
    affine_coordinate_section_1 k M n q (fun j => homogeneous_matrix_action k M n (lift j)) s, ?_, ?_, ?_⟩
  · exact closed_immersion_coordinate_generation k A is_term_of_coordinate_selection M ρ τ n b hρ hgen
  · exact affine_coordinate_extension_unique k A is_term_of_coordinate_selection M ρ τ n b hρ
  · exact closed_embedding_section_lift k A is_term_of_coordinate_selection M ρ τ n b hρ q rel exists_det_difference_representation lift h_arg_3044
  · exact affine_polynomial_evaluation k A is_term_of_coordinate_selection M ρ τ n b _ hΔ
  · exact smooth_open_polynomial_morphism k M n q (fun j => homogeneous_matrix_action k M n (lift j)) s h_inj_46

end SchemeGeometry_7

end

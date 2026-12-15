import Mathlib

universe u

namespace SchemeGeometry_7

variable {R : Type u} [CommRing R] {σ τ : Type u}

noncomputable section

def polynomial_family_type_2 (_f : τ → MvPolynomial σ R) : Type u := MvPolynomial σ R

instance polynomial_family_comm_ring (f : τ → MvPolynomial σ R) : CommRing (polynomial_family_type_2 f) :=
  inferInstanceAs (CommRing (MvPolynomial σ R))

instance polynomial_family_algebra (f : τ → MvPolynomial σ R) : Algebra R (polynomial_family_type_2 f) :=
  inferInstanceAs (Algebra R (MvPolynomial σ R))

def polynomial_presentation_equiv (f : τ → MvPolynomial σ R) : MvPolynomial σ R ≃ₐ[R] polynomial_family_type_2 f :=
  AlgEquiv.refl

def polynomial_family_map_1 (f : τ → MvPolynomial σ R) : MvPolynomial τ R →ₐ[R] polynomial_family_type_2 f :=
  (polynomial_presentation_equiv f).toAlgHom.comp (MvPolynomial.aeval f)

instance polynomial_family_mv_polynomial_algebra (f : τ → MvPolynomial σ R) :
    Algebra (MvPolynomial τ R) (polynomial_family_type_2 f) :=
  (polynomial_family_map_1 f).toRingHom.toAlgebra

theorem algebra_map_eq_equiv_aeval (f : τ → MvPolynomial σ R) (p : MvPolynomial τ R) :
    algebraMap (MvPolynomial τ R) (polynomial_family_type_2 f) p = polynomial_presentation_equiv f (MvPolynomial.aeval f p) :=
  rfl

private theorem family_map_scalar (f : τ → MvPolynomial σ R) (r : R) :
    algebraMap R (polynomial_family_type_2 f) r
      = algebraMap (MvPolynomial τ R) (polynomial_family_type_2 f) (algebraMap R (MvPolynomial τ R) r) := by
  rw [algebra_map_eq_equiv_aeval, AlgHom.commutes, AlgEquiv.commutes]

instance polynomial_family_scalar_tower (f : τ → MvPolynomial σ R) :
    IsScalarTower R (MvPolynomial τ R) (polynomial_family_type_2 f) :=
  IsScalarTower.of_algebraMap_eq (family_map_scalar f)

def graph_relation_polynomial (f : τ → MvPolynomial σ R) (i : τ) : MvPolynomial σ (MvPolynomial τ R) :=
  MvPolynomial.C (MvPolynomial.X i)
    - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (f i)

abbrev graph_ideal (f : τ → MvPolynomial σ R) : Ideal (MvPolynomial σ (MvPolynomial τ R)) :=
  Ideal.span (Set.range (graph_relation_polynomial f))

def polynomial_family_hom (f : τ → MvPolynomial σ R) :
    MvPolynomial σ (MvPolynomial τ R) →ₐ[MvPolynomial τ R] polynomial_family_type_2 f :=
  MvPolynomial.aeval (fun i : σ => polynomial_presentation_equiv f (MvPolynomial.X i))

theorem presentation_map_variable (f : τ → MvPolynomial σ R) (i : σ) :
    polynomial_family_hom f (MvPolynomial.X i) = polynomial_presentation_equiv f (MvPolynomial.X i) :=
  MvPolynomial.aeval_X _ i

private theorem presentation_equiv_aeval (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    polynomial_family_hom f (MvPolynomial.C a) = polynomial_presentation_equiv f (MvPolynomial.aeval f a) := by
  have h : polynomial_family_hom f (MvPolynomial.C a)
      = algebraMap (MvPolynomial τ R) (polynomial_family_type_2 f) a := by
    simp [polynomial_family_hom]
  rw [h, algebra_map_eq_equiv_aeval]

private theorem presentation_map_const (f : τ → MvPolynomial σ R) (p : MvPolynomial σ R) :
    polynomial_family_hom f (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)
      = polynomial_presentation_equiv f p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
      simp only [MvPolynomial.map_C, presentation_equiv_aeval, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.map_X, hp, presentation_map_variable]

theorem family_map_relation (f : τ → MvPolynomial σ R) (i : τ) :
    polynomial_family_hom f (graph_relation_polynomial f i) = 0 := by
  simp only [graph_relation_polynomial, map_sub, presentation_equiv_aeval, presentation_map_const, MvPolynomial.aeval_X, sub_self]

theorem polynomial_family_map_surjective (f : τ → MvPolynomial σ R) :
    Function.Surjective (polynomial_family_hom f) := by
  intro x
  refine ⟨MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) ((polynomial_presentation_equiv f).symm x), ?_⟩
  rw [presentation_map_const, AlgEquiv.apply_symm_apply]

private theorem presentation_equiv_left_inverse (f : τ → MvPolynomial σ R) (x : polynomial_family_type_2 f) :
    polynomial_family_hom f (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
      ((polynomial_presentation_equiv f).symm x)) = x := by
  rw [presentation_map_const, AlgEquiv.apply_symm_apply]

private def substitute_coefficients (f : τ → MvPolynomial σ R) :
    MvPolynomial σ (MvPolynomial τ R) →+* MvPolynomial σ R :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.aeval f : MvPolynomial τ R →ₐ[R] MvPolynomial σ R).toRingHom)
    MvPolynomial.X

private theorem presentation_eval_constant (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    substitute_coefficients f (MvPolynomial.C a) = MvPolynomial.aeval f a := by
  simp [substitute_coefficients]

private theorem presentation_eval_variable (f : τ → MvPolynomial σ R) (i : σ) :
    substitute_coefficients f (MvPolynomial.X i) = MvPolynomial.X i := by
  simp [substitute_coefficients]

private theorem family_map_eq_equiv (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    polynomial_family_hom f p = polynomial_presentation_equiv f (substitute_coefficients f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [presentation_equiv_aeval, presentation_eval_constant]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q i hq => simp only [map_mul, hq, presentation_map_variable, presentation_eval_variable]

private theorem sub_eval_mem_relations (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    MvPolynomial.C a - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
      (MvPolynomial.aeval f a) ∈ graph_ideal f := by
  induction a using MvPolynomial.induction_on with
  | C r =>
      have key : (MvPolynomial.C (MvPolynomial.C r : MvPolynomial τ R) :
            MvPolynomial σ (MvPolynomial τ R))
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
            (MvPolynomial.aeval f (MvPolynomial.C r : MvPolynomial τ R)) = 0 := by
        simp [MvPolynomial.algebraMap_eq]
      rw [key]
      exact Ideal.zero_mem _
  | add p q hp hq =>
      have key : (MvPolynomial.C (p + q) : MvPolynomial σ (MvPolynomial τ R))
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
            (MvPolynomial.aeval f (p + q))
          = (MvPolynomial.C p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
              (MvPolynomial.aeval f p))
            + (MvPolynomial.C q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
              (MvPolynomial.aeval f q)) := by
        simp only [map_add]
        ring
      rw [key]
      exact Ideal.add_mem _ hp hq
  | mul_X p j hp =>
      have hrel : graph_relation_polynomial f j ∈ graph_ideal f := Ideal.subset_span ⟨j, rfl⟩
      have key : (MvPolynomial.C (p * MvPolynomial.X j) : MvPolynomial σ (MvPolynomial τ R))
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
            (MvPolynomial.aeval f (p * MvPolynomial.X j))
          = MvPolynomial.C p * graph_relation_polynomial f j
            + (MvPolynomial.C p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
                (MvPolynomial.aeval f p))
              * MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (f j) := by
        simp only [graph_relation_polynomial, map_mul, MvPolynomial.aeval_X]
        ring
      rw [key]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hrel) (Ideal.mul_mem_right _ _ hp)

private theorem sub_reduction_mem_relations (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (substitute_coefficients f p)
      ∈ graph_ideal f := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      rw [presentation_eval_constant]
      exact sub_eval_mem_relations f a
  | add p q hp hq =>
      have key : p + q
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (substitute_coefficients f (p + q))
          = (p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (substitute_coefficients f p))
            + (q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
                (substitute_coefficients f q)) := by
        simp only [map_add]
        ring
      rw [key]
      exact Ideal.add_mem _ hp hq
  | mul_X q i hq =>
      have key : q * MvPolynomial.X i
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
              (substitute_coefficients f (q * MvPolynomial.X i))
          = (q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (substitute_coefficients f q))
            * MvPolynomial.X i := by
        simp only [map_mul, presentation_eval_variable, MvPolynomial.map_X]
        ring
      rw [key]
      exact Ideal.mul_mem_right _ _ hq

def polynomial_family_generators_1 (f : τ → MvPolynomial σ R) :
    Algebra.Generators (MvPolynomial τ R) (polynomial_family_type_2 f) σ where
  val := fun i => polynomial_presentation_equiv f (MvPolynomial.X i)
  σ' := fun x =>
    MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) ((polynomial_presentation_equiv f).symm x)
  aeval_val_σ' := presentation_equiv_left_inverse f

private theorem mem_presentation_kernel_iff (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    p ∈ (polynomial_family_generators_1 f).ker ↔ polynomial_family_hom f p = 0 := Iff.rfl

private theorem span_relations_eq_ker (f : τ → MvPolynomial σ R) :
    Ideal.span (Set.range (graph_relation_polynomial f)) = (polynomial_family_generators_1 f).ker := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simp only [SetLike.mem_coe]
    exact (mem_presentation_kernel_iff f _).2 (family_map_relation f i)
  · intro p hp
    have hp' : polynomial_family_hom f p = 0 := (mem_presentation_kernel_iff f p).1 hp
    have h0 : substitute_coefficients f p = 0 := by
      have h1 := family_map_eq_equiv f p
      rw [hp'] at h1
      have h2 : polynomial_presentation_equiv f (substitute_coefficients f p) = polynomial_presentation_equiv f 0 := by
        rw [← h1, map_zero]
      exact (polynomial_presentation_equiv f).injective h2
    have hmem := sub_reduction_mem_relations f p
    rwa [h0, map_zero, sub_zero] at hmem

def polynomial_submersive_presentation (f : τ → MvPolynomial σ R) :
    Algebra.Presentation (MvPolynomial τ R) (polynomial_family_type_2 f) σ τ where
  toGenerators := polynomial_family_generators_1 f
  relation := graph_relation_polynomial f
  span_range_relation_eq_ker := span_relations_eq_ker f

def polynomial_presubmersive_presentation (f : τ → MvPolynomial σ R) (v : τ → σ)
    (wed_100 : Function.Injective v) :
    Algebra.PreSubmersivePresentation (MvPolynomial τ R) (polynomial_family_type_2 f) σ τ where
  toPresentation := polynomial_submersive_presentation f
  map := v
  map_inj := wed_100

@[simp] theorem polynomial_presentation_relation (f : τ → MvPolynomial σ R) (v : τ → σ)
    (wed_100 : Function.Injective v) :
    (polynomial_presubmersive_presentation f v wed_100).relation = graph_relation_polynomial f :=
  rfl

@[simp] theorem polynomial_presentation_map (f : τ → MvPolynomial σ R) (v : τ → σ)
    (wed_100 : Function.Injective v) :
    (polynomial_presubmersive_presentation f v wed_100).map = v :=
  rfl

def selected_column_matrix (f : τ → MvPolynomial σ R) (v : τ → σ) : Matrix τ τ (MvPolynomial σ R) :=
  Matrix.of fun i j => MvPolynomial.pderiv (v i) (f j)

theorem selected_column_matrix_apply (f : τ → MvPolynomial σ R) (v : τ → σ) (i j : τ) :
    selected_column_matrix f v i j = MvPolynomial.pderiv (v i) (f j) :=
  rfl

theorem jacobian_matrix_map [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (wed_100 : Function.Injective v) :
    (polynomial_presubmersive_presentation f v wed_100).jacobiMatrix
      = -((selected_column_matrix f v).map
          (fun p => MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)) := by
  ext i j
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  simp only [polynomial_presentation_relation, polynomial_presentation_map,
    graph_relation_polynomial, map_sub, MvPolynomial.pderiv_C, MvPolynomial.pderiv_map, zero_sub,
    Matrix.neg_apply, Matrix.map_apply, selected_column_matrix_apply]

theorem presentation_jacobian_det [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (wed_100 : Function.Injective v) :
    (polynomial_presubmersive_presentation f v wed_100).jacobian
      = (-1 : polynomial_family_type_2 f) ^ Fintype.card τ * polynomial_presentation_equiv f (selected_column_matrix f v).det := by
  have is_unit_of_matrix_base_change : ((selected_column_matrix f v).map
      (fun p => MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)).det
      = MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (selected_column_matrix f v).det :=
    (RingHom.map_det (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R))
      (selected_column_matrix f v)).symm
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
    jacobian_matrix_map, Matrix.det_neg, is_unit_of_matrix_base_change, map_mul, map_pow,
    map_neg, map_one]
  congr 1
  exact presentation_map_const f _

theorem is_unit_jacobian_iff_is_unit_minor [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (wed_100 : Function.Injective v) :
    IsUnit (polynomial_presubmersive_presentation f v wed_100).jacobian ↔ IsUnit (selected_column_matrix f v).det := by
  rw [presentation_jacobian_det]
  constructor
  · intro h
    have h2 := (isUnit_of_mul_isUnit_right h).map (polynomial_presentation_equiv f).symm
    simpa using h2
  · intro h
    exact (isUnit_one.neg.pow (Fintype.card τ)).mul (h.map (polynomial_presentation_equiv f))

end

end SchemeGeometry_7

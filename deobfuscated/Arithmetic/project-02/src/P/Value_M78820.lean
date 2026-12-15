import P.WeightedFramePolynomials_M56032

noncomputable section

open DirectSum HomogeneousLocalization w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.IdealSubspace

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def projective_image_submodule (Y : ProjectiveImageCriterion k K) : Submodule k K := Submodule.span k (Set.range Y.x)

abbrev projective_image_space (Y : ProjectiveImageCriterion k K) : Type := ⨁ d : ℕ, ↥(projective_image_submodule Y ^ d)

def exists_adjoint_grading (Y : ProjectiveImageCriterion k K) (d : ℕ) : Submodule k (projective_image_space Y) :=
  LinearMap.range (DirectSum.lof k ℕ (fun d => ↥(projective_image_submodule Y ^ d)) d)

variable (Y : ProjectiveImageCriterion k K)

lemma direct_sum_of_mem_grading (d : ℕ) (v : ↥(projective_image_submodule Y ^ d)) : DirectSum.of _ d v ∈ exists_adjoint_grading Y d :=
  ⟨v, rfl⟩

instance adjoint_graded_monoid : SetLike.GradedMonoid (exists_adjoint_grading Y) where
  one_mem := ⟨1, rfl⟩
  mul_mem := by
    rintro i j _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨⟨(a : K) * b, SetLike.mul_mem_graded a.2 b.2⟩,
      (DirectSum.of_mul_of (A := fun d => ↥(projective_image_submodule Y ^ d)) a b).symm⟩

def exists_sum_variables_mul : projective_image_space Y →+ ⨁ d, exists_adjoint_grading Y d :=
  DirectSum.toAddMonoid fun d =>
    (DirectSum.of (fun d => ↥(exists_adjoint_grading Y d)) d).comp
      (LinearMap.rangeRestrict (DirectSum.lof k ℕ (fun d => ↥(projective_image_submodule Y ^ d)) d)).toAddMonoidHom

lemma graded_map_of (d : ℕ) (v : ↥(projective_image_submodule Y ^ d)) :
    exists_sum_variables_mul Y (DirectSum.of _ d v) =
      DirectSum.of (fun d => ↥(exists_adjoint_grading Y d)) d ⟨_, direct_sum_of_mem_grading Y d v⟩ := by
  simp [exists_sum_variables_mul]
  rfl

instance adjoint_grading_decomposition : DirectSum.Decomposition (exists_adjoint_grading Y) where
  decompose' := exists_sum_variables_mul Y
  left_inv a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of d v => rw [graded_map_of]; simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  right_inv a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of d v =>
      obtain ⟨v, w, rfl⟩ := v
      rw [DirectSum.coeAddMonoidHom_of]
      exact graded_map_of Y d w
    | add a b ha hb => rw [map_add, map_add, ha, hb]

instance adjoint_graded_ring : GradedRing (exists_adjoint_grading Y) where

lemma exists_direct_sum_of_mem_grading {d : ℕ} {a : projective_image_space Y} (ha : a ∈ exists_adjoint_grading Y d) :
    ∃ v, a = DirectSum.of _ d v := by
  obtain ⟨v, rfl⟩ := ha
  exact ⟨v, rfl⟩

def value_1 : projective_image_space Y →ₐ[k] K := DirectSum.coeAlgHom (fun d => projective_image_submodule Y ^ d)

@[simp] lemma value_direct_sum_of (d : ℕ) (v : ↥(projective_image_submodule Y ^ d)) : value_1 Y (DirectSum.of _ d v) = v :=
  DirectSum.coeAlgHom_of _ _ _

lemma eq_zero_of_graded_value_eq_zero {d : ℕ} {a : projective_image_space Y} (ha : a ∈ exists_adjoint_grading Y d) (h : value_1 Y a = 0) :
    a = 0 := by
  obtain ⟨v, rfl⟩ := exists_direct_sum_of_mem_grading Y ha
  rw [value_direct_sum_of] at h
  rw [show v = 0 from Subtype.ext h, map_zero]

lemma coordinate_mem_projective_span (b : Fin (Y.M + 1)) : Y.x b ∈ projective_image_submodule Y ^ 1 := by
  rw [pow_one]
  exact Submodule.subset_span ⟨b, rfl⟩

def exists_geometric_bound_of_generators (b : Fin (Y.M + 1)) : projective_image_space Y := DirectSum.of _ 1 ⟨Y.x b, coordinate_mem_projective_span Y b⟩

lemma coeff_mem_of_mem_span (b : Fin (Y.M + 1)) : exists_geometric_bound_of_generators Y b ∈ exists_adjoint_grading Y 1 := direct_sum_of_mem_grading Y 1 _

@[simp] lemma value_generator (b : Fin (Y.M + 1)) : value_1 Y (exists_geometric_bound_of_generators Y b) = Y.x b := value_direct_sum_of Y 1 _

end w_arith.Hyperbolic_1.IdealSubspace

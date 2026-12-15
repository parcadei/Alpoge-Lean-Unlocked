import Mathlib

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.analytic_matrix_data
open Matrix Complex Module

def exists_alg_equiv_of_fixed_values {m n : Type} (A : Matrix m n ℂ) : Matrix m n ℂ := A.map (starRingEnd ℂ)

section
variable {l m n : Type}
theorem subspace_image_valuation_add (A B : Matrix m n ℂ) : exists_alg_equiv_of_fixed_values (A + B) = exists_alg_equiv_of_fixed_values A + exists_alg_equiv_of_fixed_values B := by ext; simp [exists_alg_equiv_of_fixed_values]
theorem conjugate_difference_eq_iff (A B : Matrix m n ℂ) : exists_alg_equiv_of_fixed_values (A - B) = exists_alg_equiv_of_fixed_values A - exists_alg_equiv_of_fixed_values B := by ext; simp [exists_alg_equiv_of_fixed_values]
theorem local_matrix_data_pow_zero : exists_alg_equiv_of_fixed_values (0 : Matrix m n ℂ) = 0 := by ext; simp [exists_alg_equiv_of_fixed_values]
theorem subspace_image_inverse (A : Matrix m n ℂ) : exists_alg_equiv_of_fixed_values (exists_alg_equiv_of_fixed_values A) = A := by ext; simp [exists_alg_equiv_of_fixed_values]
theorem adjoint_smul_1 (t : ℂ) (A : Matrix m n ℂ) : exists_alg_equiv_of_fixed_values (t • A) = (starRingEnd ℂ t) • exists_alg_equiv_of_fixed_values A := by ext; simp [exists_alg_equiv_of_fixed_values]
theorem conjugate_imaginary_smul (t : ℝ) (A : Matrix m n ℂ) : exists_alg_equiv_of_fixed_values ((t * I) • A) = -(t * I) • exists_alg_equiv_of_fixed_values A := by ext; simp [exists_alg_equiv_of_fixed_values]
theorem local_matrix_data_mul_1 [Fintype m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) : exists_alg_equiv_of_fixed_values (A * B) = exists_alg_equiv_of_fixed_values A * exists_alg_equiv_of_fixed_values B := Matrix.map_mul

def disjoint_average_norm_dist_bounds (K : Submodule ℂ (Matrix m n ℂ)) : Submodule ℂ (Matrix m n ℂ) where
  carrier := {A | exists_alg_equiv_of_fixed_values A ∈ K}
  add_mem' a b := by rw [Set.mem_setOf_eq, subspace_image_valuation_add]; exact add_mem a b
  zero_mem' := by rw [Set.mem_setOf_eq, local_matrix_data_pow_zero]; exact zero_mem K
  smul_mem' t A a := by rw [Set.mem_setOf_eq, adjoint_smul_1]; exact K.smul_mem _ a

theorem finrank_transformed_space (K : Submodule ℂ (Matrix m n ℂ)) : finrank ℂ (disjoint_average_norm_dist_bounds K) = finrank ℂ K := by
  let e : disjoint_average_norm_dist_bounds K ≃+ K :=
    { toFun := fun A => ⟨exists_alg_equiv_of_fixed_values A.1, A.2⟩
      invFun := fun A => ⟨exists_alg_equiv_of_fixed_values A.1, show exists_alg_equiv_of_fixed_values (exists_alg_equiv_of_fixed_values A.1) ∈ K by rw [subspace_image_inverse]; exact A.2⟩
      left_inv := fun A => Subtype.ext (subspace_image_inverse _)
      right_inv := fun A => Subtype.ext (subspace_image_inverse _)
      map_add' := fun A B => Subtype.ext (subspace_image_valuation_add _ _) }
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) e
    (starRingEnd_self_apply (R := ℂ) |> Function.Involutive.bijective) fun t A => Subtype.ext (adjoint_smul_1 _ _))
end

def ad {n : Type} [Fintype n] [DecidableEq n] (J : Matrix n n ℂ) : End ℂ (Matrix n n ℂ) :=
  LinearMap.mulLeft ℂ J - LinearMap.mulRight ℂ J

theorem ad_apply_eq_sum {n : Type} [Fintype n] [DecidableEq n] (J A : Matrix n n ℂ) : ad J A = J * A - A * J := rfl

theorem ad_cube_of_sq_neg_one {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ} (h : J * J = -1) (A : Matrix n n ℂ) :
    ad J (ad J (ad J A)) = (-4 : ℂ) • ad J A := by
  have : (-4 : ℂ) • ad J A = -(ad J A + ad J A + ad J A + ad J A) := by module
  rw [this]
  simp only [ad_apply_eq_sum]
  linear_combination (norm := noncomm_ring) h * (J * A) - 3 * (h * (A * J)) + 3 * ((J * A) * h) - (A * J) * h

theorem presentation_support_restriction {V : Type} [AddCommGroup V] [Module ℂ V] {t : ℂ} {x : V} (ht : t ≠ 0) (h : t • x = 0) : x = 0 :=
  (smul_eq_zero.1 h).resolve_left ht

theorem finrank_sup_of_disjoint {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (s t : Submodule ℂ V)
    (h : ∀ A ∈ s, A ∈ t → A = 0) : finrank ℂ ↥(s ⊔ t) = finrank ℂ s + finrank ℂ t := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, (Submodule.disjoint_def.2 h).eq_bot, finrank_bot, add_zero]

variable {n m r : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

structure BlockMatrixModel (n m r : Type) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] where
  el : (ℂ × Matrix m m ℂ × Matrix m r ℂ × Matrix r r ℂ) →ₗ[ℂ] Matrix n n ℂ
  bilinear_operation_bound : Matrix m r ℂ →ₗ[ℂ] Matrix m r ℂ →ₗ[ℂ] Matrix r r ℂ
  sp : Submodule ℂ (Matrix m m ℂ)
  h : Submodule ℂ (Matrix n n ℂ)
  alt : ∀ p, bilinear_operation_bound p p = 0
  inj : ∀ c a b S, el (c, a, b, S) = 0 → a = 0 ∧ b = 0 ∧ S = 0
  exists_integral_commutator_expansion : ∀ c a b S c' a' b' S', a ∈ sp → a' ∈ sp → ad (el (c, a, b, S)) (el (c', a', b', S')) =
    el (0, ad a a', a * b' - a' * b + c' • b - c • b', bilinear_operation_bound b b' + (2 * c') • S - (2 * c) • S')
  conj : ∀ c a b S, exists_alg_equiv_of_fixed_values (el (c, a, b, S)) = el (starRingEnd ℂ c, exists_alg_equiv_of_fixed_values a, exists_alg_equiv_of_fixed_values b, exists_alg_equiv_of_fixed_values S)
  ad_mem : ∀ a ∈ sp, ∀ a' ∈ sp, ad a a' ∈ sp
  par : ∀ A ∈ h, ∃ c a b S, a ∈ sp ∧ A = el (c, a, b, S)
  hb : ∀ A ∈ h, ∀ B ∈ h, ad A B ∈ h
  hc : ∀ A ∈ h, exists_alg_equiv_of_fixed_values A ∈ h

namespace BlockMatrixModel
variable (X : BlockMatrixModel n m r)

structure CentralFixedElement (J : Matrix n n ℂ) (j : Matrix m m ℂ) (x : Matrix m r ℂ) (y : Matrix r r ℂ) : Prop where
  eq : J = X.el (I, j, x, y)
  sq : J * J = -1
  sq_le_sum_coeff_mul_sum_norm : j * j = -1
  re : exists_alg_equiv_of_fixed_values j = j
  sp : j ∈ X.sp
  ev : j * x = -I • x

def matrix_submodule (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.h ⊓ LinearMap.ker (ad J * ad J - (2 * I) • ad J)
def coordinate_field (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.h ⊓ LinearMap.ker (ad J - (2 * I) • 1)
def exists_symplectic_action_with_shift : Submodule ℂ (Matrix n n ℂ) :=
  X.h ⊓ LinearMap.range (X.el ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _)
def complex_binary_matrix : Submodule ℂ (Matrix n n ℂ) :=
  X.h ⊓ LinearMap.range (X.el ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _)
def uniform_lie_comparison (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.matrix_submodule J ⊔ X.exists_symplectic_action_with_shift ⊔ disjoint_average_norm_dist_bounds (X.coordinate_field J)
def binary_lie_comparison_property (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.matrix_submodule J ⊓ X.exists_symplectic_action_with_shift ⊔ X.complex_binary_matrix ⊔ disjoint_average_norm_dist_bounds (X.matrix_submodule J ⊓ X.exists_symplectic_action_with_shift)

variable {X} {J : Matrix n n ℂ} {j : Matrix m m ℂ} {x : Matrix m r ℂ} {y : Matrix r r ℂ}

theorem mem_adjoint_submodule_iff {A : Matrix n n ℂ} : A ∈ X.matrix_submodule J ↔ A ∈ X.h ∧ ad J (ad J A) - (2 * I) • ad J A = 0 := Iff.rfl
theorem mem_coordinate_field_iff {A : Matrix n n ℂ} : A ∈ X.coordinate_field J ↔ A ∈ X.h ∧ ad J A - (2 * I) • A = 0 := Iff.rfl
theorem mem_lie_block_iff {A : Matrix n n ℂ} : A ∈ X.exists_symplectic_action_with_shift ↔ A ∈ X.h ∧ ∃ b S, X.el (0, 0, b, S) = A :=
  and_congr_right fun _ => ⟨fun ⟨p, e⟩ => ⟨p.1, p.2, e⟩, fun ⟨b, S, e⟩ => ⟨(b, S), e⟩⟩
theorem mem_binary_matrix_iff {A : Matrix n n ℂ} : A ∈ X.complex_binary_matrix ↔ A ∈ X.h ∧ ∃ S, X.el (0, 0, 0, S) = A := Iff.rfl

theorem inj' {c c' : ℂ} {a a' : Matrix m m ℂ} {b b' : Matrix m r ℂ} {S S' : Matrix r r ℂ}
    (e : X.el (c, a, b, S) = X.el (c', a', b', S')) : a = a' ∧ b = b' ∧ S = S' := by
  rw [← sub_eq_zero, ← map_sub] at e
  simpa only [sub_eq_zero] using X.inj _ _ _ _ e

theorem CentralFixedElement.D (P : X.CentralFixedElement J j x y) (c : ℂ) {a : Matrix m m ℂ} (ha : a ∈ X.sp) (b : Matrix m r ℂ) (S : Matrix r r ℂ) :
    ∃ b' S', ad J (X.el (c, a, b, S)) = X.el (0, ad j a, b', S') := ⟨_, _, by rw [P.eq, X.exists_integral_commutator_expansion _ _ _ _ _ _ _ _ P.sp ha]⟩

theorem CentralFixedElement.ad_on_lower_blocks (P : X.CentralFixedElement J j x y) (b : Matrix m r ℂ) (S : Matrix r r ℂ) :
    ad J (X.el (0, 0, b, S)) = X.el (0, 0, j * b - I • b, X.bilinear_operation_bound x b - (2 * I) • S) := by
  rw [P.eq, X.exists_integral_commutator_expansion _ _ _ _ _ _ _ _ P.sp (zero_mem _)]
  simp

theorem CentralFixedElement.sec_103 (P : X.CentralFixedElement J j x y) (b : Matrix m r ℂ) : j * (j * b) = -b := by
  rw [← Matrix.mul_assoc, P.sq_le_sum_coeff_mul_sum_norm, Matrix.neg_mul, Matrix.one_mul]

theorem CentralFixedElement.transport_operator_add (P : X.CentralFixedElement J j x y) (a : Matrix m m ℂ) : exists_alg_equiv_of_fixed_values (ad j a) = ad j (exists_alg_equiv_of_fixed_values a) := by
  rw [ad_apply_eq_sum, conjugate_difference_eq_iff, local_matrix_data_mul_1, local_matrix_data_mul_1, P.re, ad_apply_eq_sum]

theorem CentralFixedElement.ad_sq_sub_two_i_smul_ad_eq_zero (P : X.CentralFixedElement J j x y) {c : ℂ} {a : Matrix m m ℂ} (ha : a ∈ X.sp) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (c, a, b, S) ∈ X.matrix_submodule J) : ad j (ad j a) - (2 * I) • ad j a = 0 := by
  have := (mem_adjoint_submodule_iff.1 h).2
  obtain ⟨evr_100, S1, e1⟩ := P.D c ha b S
  obtain ⟨blm_100, paired_coordinate_locus_1, e2⟩ := P.D 0 (X.ad_mem _ P.sp _ ha) evr_100 S1
  rw [e1, e2, ← map_smul, ← map_sub] at this
  exact (X.inj _ _ _ _ this).1

theorem CentralFixedElement.analytic_composition_bound (P : X.CentralFixedElement J j x y) {A : Matrix n n ℂ} (h : A ∈ disjoint_average_norm_dist_bounds (X.coordinate_field J)) :
    A ∈ X.h ∧ ∃ a b S, A = X.el (0, a, b, S) ∧ ad j a = -(2 * I) • a ∧ (a = 0 → A = 0) := by
  obtain ⟨h1, h2⟩ := mem_coordinate_field_iff.1 h
  refine ⟨subspace_image_inverse A ▸ X.hc _ h1, ?_⟩
  obtain ⟨c, a, b, S, ha, e⟩ := X.par _ h1
  obtain ⟨evr_100, S1, e1⟩ := P.D c ha b S
  have h3 := h2
  rw [e, e1, sub_eq_zero, ← map_smul] at h3
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := inj' h3
  have i0 : (2 * I : ℂ) ≠ 0 := by simp
  have e2 : exists_alg_equiv_of_fixed_values A = X.el (0, a, b, S) := by
    refine sub_eq_zero.1 (presentation_support_restriction i0 ?_)
    rw [smul_sub, e, ← map_smul, ← h3, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ← map_smul]
    simp
  refine ⟨exists_alg_equiv_of_fixed_values a, exists_alg_equiv_of_fixed_values b, exists_alg_equiv_of_fixed_values S, by rw [← subspace_image_inverse A, e2, X.conj, map_zero], ?_, fun a0 => ?_⟩
  · rw [← P.transport_operator_add, shifted_commutator_sandwich_eq_zero]
    simpa using conjugate_imaginary_smul 2 a
  · have a1 : a = 0 := by rw [← subspace_image_inverse a, a0, local_matrix_data_pow_zero]
    rw [e2, a1, P.ad_on_lower_blocks, ← map_smul, ← map_sub] at h2
    obtain ⟨-, l1, exists_square_decomposition_of_quartic⟩ := X.inj _ _ _ _ h2
    have h_loc_21460 : j * b = (3 * I) • b := by
      have : j * b - I • b - (2 * I) • b = 0 := l1
      linear_combination (norm := module) this
    have exi_122 : b = 0 := by
      have := P.sec_103 b
      rw [h_loc_21460, Matrix.mul_smul, h_loc_21460] at this
      exact presentation_support_restriction (t := 8) (by norm_num) (by linear_combination (norm := module) (9 * I_mul_I) • b - this)
    have h_loc_14838 : X.bilinear_operation_bound x b - (2 * I) • S - (2 * I) • S = 0 := exists_square_decomposition_of_quartic
    rw [exi_122, map_zero] at h_loc_14838
    have S0 : S = 0 := presentation_support_restriction (t := 4 * I) (by simp) (by linear_combination (norm := module) -h_loc_14838)
    rw [← subspace_image_inverse A, e2, a1, exi_122, S0, show X.el (0, 0, 0, 0) = 0 from map_zero _, local_matrix_data_pow_zero]

theorem CentralFixedElement.ad_eigenvector_blocks (P : X.CentralFixedElement J j x y) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : ad J (ad J (X.el (0, 0, b, S))) - (2 * I) • ad J (X.el (0, 0, b, S)) = 0) :
    j * b = I • b ∧ X.bilinear_operation_bound x b = (2 * I) • S := by
  rw [P.ad_on_lower_blocks, P.ad_on_lower_blocks, ← map_smul, ← map_sub] at h
  obtain ⟨-, l1, exists_square_decomposition_of_quartic⟩ := X.inj _ _ _ _ h
  have h_loc_21460 : j * (j * b - I • b) - I • (j * b - I • b) - (2 * I) • (j * b - I • b) = 0 := l1
  have h_loc_14838 : X.bilinear_operation_bound x (j * b - I • b) - (2 * I) • (X.bilinear_operation_bound x b - (2 * I) • S) -
    (2 * I) • (X.bilinear_operation_bound x b - (2 * I) • S) = 0 := exists_square_decomposition_of_quartic
  rw [Matrix.mul_sub, Matrix.mul_smul, P.sec_103] at h_loc_21460
  have k : j * b - I • b = 0 :=
    presentation_support_restriction (t := 4 * I) (by simp) (by linear_combination (norm := module) -h_loc_21460 - I_mul_I • b)
  rw [k, map_zero] at h_loc_14838
  exact ⟨sub_eq_zero.1 k, sub_eq_zero.1 (presentation_support_restriction (t := 4 * I) (by simp)
    (by linear_combination (norm := module) -h_loc_14838))⟩

theorem map_coefficients_of_algebra_compatibility {a : Matrix m m ℂ} (h1 : ad j (ad j a) - (2 * I) • ad j a = 0) (h2 : ad j a = -(2 * I) • a) : a = 0 := by
  rw [h2, map_smul, h2] at h1
  exact presentation_support_restriction (t := 8) (by norm_num) (by linear_combination (norm := module) (8 * I_mul_I) • a - h1)

theorem CentralFixedElement.exists_approx_of_decomposition_invariant (P : X.CentralFixedElement J j x y) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (c, a, b, S) ∈ X.matrix_submodule J ⊔ X.exists_symplectic_action_with_shift) :
    ad j (ad j a) - (2 * I) • ad j a = 0 ∧ ∃ b' S', X.el (c, a, b', S') ∈ X.matrix_submodule J := by
  obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨-, evr_100, S1, rfl⟩ := mem_lie_block_iff.1 hq
  have e1 : p = X.el (c, a, b - evr_100, S - S1) := by
    rw [eq_sub_of_add_eq e, ← map_sub]
    simp
  obtain ⟨c2, a2, blm_100, paired_coordinate_locus_1, ha, e2⟩ := X.par p hp.1
  have := (inj' (e1.symm.trans e2)).1
  subst this
  exact ⟨P.ad_sq_sub_two_i_smul_ad_eq_zero ha (e2 ▸ hp), _, _, e1 ▸ hp⟩

theorem CentralFixedElement.central_fixed_subspace_dimension_bound (P : X.CentralFixedElement J j x y) : X.uniform_lie_comparison J ≤ X.h ∧ finrank ℂ (X.uniform_lie_comparison J) + finrank ℂ ↥(X.matrix_submodule J ⊓ X.exists_symplectic_action_with_shift) =
    finrank ℂ (X.matrix_submodule J) + finrank ℂ X.exists_symplectic_action_with_shift + finrank ℂ (X.coordinate_field J) := by
  refine ⟨sup_le (sup_le inf_le_left inf_le_left) fun A h => (P.analytic_composition_bound h).1, ?_⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (X.matrix_submodule J) X.exists_symplectic_action_with_shift
  have h2 := finrank_sup_of_disjoint (X.matrix_submodule J ⊔ X.exists_symplectic_action_with_shift) (disjoint_average_norm_dist_bounds (X.coordinate_field J)) (by
    intro A a b
    obtain ⟨-, a', b', S', rfl, shifted_commutator_sandwich_eq_zero, mul_106⟩ := P.analytic_composition_bound b
    exact mul_106 (map_coefficients_of_algebra_compatibility (P.exists_approx_of_decomposition_invariant a).1 shifted_commutator_sandwich_eq_zero))
  rw [finrank_transformed_space] at h2
  unfold uniform_lie_comparison
  omega

theorem CentralFixedElement.exists_uniform_bound_of_radical_ideal (P : X.CentralFixedElement J j x y) : X.binary_lie_comparison_property J ≤ X.exists_symplectic_action_with_shift ∧ finrank ℂ (X.binary_lie_comparison_property J) =
    2 * finrank ℂ ↥(X.matrix_submodule J ⊓ X.exists_symplectic_action_with_shift) + finrank ℂ X.complex_binary_matrix := by
  have z : ∀ S, X.el (0, 0, 0, S) ∈ X.matrix_submodule J → X.el (0, 0, 0, S) = 0 := fun S h => by
    have := (P.ad_eigenvector_blocks h.2).2
    rw [map_zero] at this
    rw [presentation_support_restriction (by simp) this.symm]
    exact map_zero _
  refine ⟨sup_le (sup_le inf_le_right fun A ⟨a, S, e⟩ => mem_lie_block_iff.2 ⟨a, 0, S, e⟩) fun A h => ?_, ?_⟩
  · obtain ⟨a, b, S, e⟩ := mem_lie_block_iff.1 h.2
    exact mem_lie_block_iff.2 ⟨subspace_image_inverse A ▸ X.hc _ a, exists_alg_equiv_of_fixed_values b, exists_alg_equiv_of_fixed_values S, by rw [← subspace_image_inverse A, ← e, X.conj, map_zero, local_matrix_data_pow_zero]⟩
  have h1 := finrank_sup_of_disjoint (X.matrix_submodule J ⊓ X.exists_symplectic_action_with_shift) X.complex_binary_matrix (by
    rintro _ a ⟨-, S, rfl⟩
    exact z S a.1)
  have h2 := finrank_sup_of_disjoint (X.matrix_submodule J ⊓ X.exists_symplectic_action_with_shift ⊔ X.complex_binary_matrix) (disjoint_average_norm_dist_bounds (X.matrix_submodule J ⊓ X.exists_symplectic_action_with_shift)) (by
    intro A a b
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 a
    obtain ⟨-, evr_100, S1, rfl⟩ := mem_lie_block_iff.1 hp.2
    obtain ⟨-, paired_coordinate_locus_1, rfl⟩ := mem_binary_matrix_iff.1 hq
    have b' : exists_alg_equiv_of_fixed_values (X.el (0, 0, evr_100, S1) + X.el (0, 0, 0, paired_coordinate_locus_1)) ∈ X.matrix_submodule J := b.1
    have e : exists_alg_equiv_of_fixed_values (X.el (0, 0, evr_100, S1) + X.el (0, 0, 0, paired_coordinate_locus_1)) = X.el (0, 0, exists_alg_equiv_of_fixed_values evr_100, exists_alg_equiv_of_fixed_values (S1 + paired_coordinate_locus_1)) := by
      rw [← map_add]
      simp only [Prod.mk_add_mk, add_zero, X.conj, map_zero, local_matrix_data_pow_zero]
    rw [e] at b'
    have shifted_commutator_sandwich_eq_zero := congrArg exists_alg_equiv_of_fixed_values (P.ad_eigenvector_blocks hp.1.2).1
    rw [local_matrix_data_mul_1, P.re, adjoint_smul_1, conj_I, (P.ad_eigenvector_blocks b'.2).1] at shifted_commutator_sandwich_eq_zero
    have mul_106 : exists_alg_equiv_of_fixed_values evr_100 = 0 := presentation_support_restriction (t := 2 * I) (by simp) (by linear_combination (norm := module) shifted_commutator_sandwich_eq_zero)
    rw [mul_106] at b' e
    rw [← subspace_image_inverse (_ + _), e, z _ b', local_matrix_data_pow_zero])
  rw [finrank_transformed_space] at h2
  unfold binary_lie_comparison_property
  omega

theorem CentralFixedElement.relation_height_data (P : X.CentralFixedElement J j x y) (blo_104 : J ∈ X.h) : X.h ≤ X.uniform_lie_comparison J ∧ X.exists_symplectic_action_with_shift ≤ X.binary_lie_comparison_property J := by
  have hm : ∀ (t : ℂ), ∀ A ∈ X.h, (8 : ℂ)⁻¹ • (ad J (ad J A) - t • ad J A) ∈ X.h := fun t A h =>
    X.h.smul_mem _ (sub_mem (X.hb _ blo_104 _ (X.hb _ blo_104 _ h)) (X.h.smul_mem _ (X.hb _ blo_104 _ h)))
  have com_109 : ∀ A ∈ X.h, A + (8 : ℂ)⁻¹ • (ad J (ad J A) - (2 * I) • ad J A) ∈ X.matrix_submodule J := fun A h =>
    mem_adjoint_submodule_iff.2 ⟨add_mem h (hm _ A h), by
      simp only [map_add, map_smul, map_sub, ad_cube_of_sq_neg_one P.sq]
      linear_combination (norm := module) ((2 : ℂ)⁻¹ * I_mul_I) • ad J (ad J A)⟩
  have shifted_commutator_sandwich_eq_zero : ∀ A ∈ X.h, (8 : ℂ)⁻¹ • (ad J (ad J A) - -(2 * I) • ad J A) ∈ X.coordinate_field J := fun A h =>
    mem_coordinate_field_iff.2 ⟨hm _ A h, by
      simp only [map_smul, map_sub, ad_cube_of_sq_neg_one P.sq]
      linear_combination (norm := module) -(((2 : ℂ)⁻¹ * I_mul_I) • ad J A)⟩
  have sh : ∀ (t : ℂ) c a b S, a ∈ X.sp → ∃ b' S', (8 : ℂ)⁻¹ • (ad J (ad J (X.el (c, a, b, S))) -
      t • ad J (X.el (c, a, b, S))) = X.el (0, (8 : ℂ)⁻¹ • (ad j (ad j a) - t • ad j a), b', S') := by
    intro t c a b S ha
    obtain ⟨evr_100, S1, e1⟩ := P.D c ha b S
    obtain ⟨blm_100, paired_coordinate_locus_1, e2⟩ := P.D 0 (X.ad_mem _ P.sp _ ha) evr_100 S1
    refine ⟨(8 : ℂ)⁻¹ • (blm_100 - t • evr_100), (8 : ℂ)⁻¹ • (paired_coordinate_locus_1 - t • S1), ?_⟩
    rw [e1, e2, ← map_smul, ← map_sub, ← map_smul]
    simp
  have exists_unit_intertwiner_2 : ∀ b S, ∃ S', (8 : ℂ)⁻¹ • (ad J (ad J (X.el (0, 0, b, S))) - (2 * I) • ad J (X.el (0, 0, b, S))) =
      X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') := by
    intro b S
    rw [P.ad_on_lower_blocks, P.ad_on_lower_blocks, ← map_smul, ← map_sub, ← map_smul]
    refine ⟨_, congrArg X.el (Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext ?_ rfl)))⟩
    show (8 : ℂ)⁻¹ • (j * (j * b - I • b) - I • (j * b - I • b) - (2 * I) • (j * b - I • b)) = _
    rw [Matrix.mul_sub, Matrix.mul_smul, P.sec_103]
    linear_combination (norm := module) -(((8 : ℂ)⁻¹ * I_mul_I) • b)
  refine ⟨fun A h => ?_, fun A h => ?_⟩
  · obtain ⟨c, a, b, S, ha, e⟩ := X.par A h
    obtain ⟨c', a', b', S', ha', e'⟩ := X.par _ (X.hc A h)
    have spe_100 : exists_alg_equiv_of_fixed_values a' = a := by
      have := congrArg exists_alg_equiv_of_fixed_values e'
      rw [subspace_image_inverse, e, X.conj] at this
      exact (inj' this).1.symm
    obtain ⟨evr_100, S1, e1⟩ := sh (2 * I) c a b S ha
    obtain ⟨blm_100, paired_coordinate_locus_1, e2⟩ := sh (-(2 * I)) c' a' b' S' ha'
    rw [← e] at e1
    rw [← e'] at e2
    have m1 := com_109 A h
    have dot_product_singleton_words := shifted_commutator_sandwich_eq_zero _ (X.hc A h)
    have ad_cube_apply_eq_ad_apply := hm (2 * I) A h
    rw [e1] at m1 ad_cube_apply_eq_ad_apply
    rw [e2] at dot_product_singleton_words
    have number_field_polynomial_data_2 : exists_alg_equiv_of_fixed_values _ ∈ disjoint_average_norm_dist_bounds (X.coordinate_field J) := show exists_alg_equiv_of_fixed_values (exists_alg_equiv_of_fixed_values _) ∈ X.coordinate_field J by rw [subspace_image_inverse]; exact dot_product_singleton_words
    have core_condition_22 := sub_mem (X.hc _ dot_product_singleton_words.1) ad_cube_apply_eq_ad_apply
    have linear_independence_eq := mem_lie_block_iff.2 ⟨core_condition_22, exists_alg_equiv_of_fixed_values blm_100 - evr_100, exists_alg_equiv_of_fixed_values paired_coordinate_locus_1 - S1, by
      rw [X.conj, ← map_sub, adjoint_smul_1, conjugate_difference_eq_iff, adjoint_smul_1, P.transport_operator_add, P.transport_operator_add, spe_100]
      simp [map_ofNat]⟩
    have := sub_mem (Submodule.mem_sup_left (T := disjoint_average_norm_dist_bounds (X.coordinate_field J)) (Submodule.add_mem_sup m1 linear_independence_eq))
      (Submodule.mem_sup_right number_field_polynomial_data_2)
    unfold uniform_lie_comparison
    convert this using 1
    abel
  · obtain ⟨a, b, S, rfl⟩ := mem_lie_block_iff.1 h
    have transfer_of_algebraic_independent_images : ∀ b S, X.el (0, 0, b, S) ∈ X.h → ∃ S', X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') ∈ X.h ∧
        X.el (0, 0, b, S) + X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') ∈ X.matrix_submodule J ⊓ X.exists_symplectic_action_with_shift := by
      intro b S a
      obtain ⟨S', e⟩ := exists_unit_intertwiner_2 b S
      have m1 := hm (2 * I) _ a
      have dot_product_singleton_words := com_109 _ a
      rw [e] at m1 dot_product_singleton_words
      exact ⟨S', m1, dot_product_singleton_words, add_mem (mem_lie_block_iff.2 ⟨a, _, _, rfl⟩) (mem_lie_block_iff.2 ⟨m1, _, _, rfl⟩)⟩
    obtain ⟨S1, m1, dot_product_singleton_words⟩ := transfer_of_algebraic_independent_images b S a
    have ad_cube_apply_eq_ad_apply := X.hc _ m1
    have e0 := X.conj 0 0 (-(2⁻¹ * I) • (j * b - I • b)) S1
    rw [map_zero, local_matrix_data_pow_zero] at e0
    obtain ⟨paired_coordinate_locus_1, number_field_polynomial_data_2, core_condition_22⟩ := transfer_of_algebraic_independent_images _ _ (e0 ▸ ad_cube_apply_eq_ad_apply)
    have e1 : j * exists_alg_equiv_of_fixed_values (-(2⁻¹ * I) • (j * b - I • b)) - I • exists_alg_equiv_of_fixed_values (-(2⁻¹ * I) • (j * b - I • b)) = 0 := by
      rw [adjoint_smul_1, conjugate_difference_eq_iff, local_matrix_data_mul_1, P.re, adjoint_smul_1, conj_I, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, P.sec_103]
      generalize starRingEnd ℂ _ = t
      linear_combination (norm := module) -((t * I_mul_I) • exists_alg_equiv_of_fixed_values b)
    rw [e1, smul_zero] at number_field_polynomial_data_2 core_condition_22
    rw [← e0] at core_condition_22
    have linear_independence_eq : exists_alg_equiv_of_fixed_values _ ∈ disjoint_average_norm_dist_bounds (X.matrix_submodule J ⊓ X.exists_symplectic_action_with_shift) := show exists_alg_equiv_of_fixed_values (exists_alg_equiv_of_fixed_values _) ∈ X.matrix_submodule J ⊓ X.exists_symplectic_action_with_shift by rw [subspace_image_inverse]; exact core_condition_22
    have analytic_compatibility : exists_alg_equiv_of_fixed_values (X.el (0, 0, 0, paired_coordinate_locus_1)) ∈ X.complex_binary_matrix :=
      mem_binary_matrix_iff.2 ⟨X.hc _ number_field_polynomial_data_2, exists_alg_equiv_of_fixed_values paired_coordinate_locus_1, by rw [X.conj, map_zero, local_matrix_data_pow_zero, local_matrix_data_pow_zero]⟩
    have := sub_mem (Submodule.mem_sup_left (T := disjoint_average_norm_dist_bounds (X.matrix_submodule J ⊓ X.exists_symplectic_action_with_shift)) (Submodule.add_mem_sup dot_product_singleton_words analytic_compatibility))
      (Submodule.mem_sup_right linear_independence_eq)
    rw [subspace_image_valuation_add, subspace_image_inverse] at this
    unfold binary_lie_comparison_property
    convert this using 1
    abel

theorem CentralFixedElement.split (P : X.CentralFixedElement J j x y) (hf : X.h ≤ X.uniform_lie_comparison J) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ}
    {S : Matrix r r ℂ} (h : X.el (c, a, b, S) ∈ X.h) : ∃ z evr_100 S1 blm_100 paired_coordinate_locus_1, X.el (0, z, evr_100, S1) ∈ X.h ∧
      ad j z = -(2 * I) • z ∧ ad j (ad j (a - z)) - (2 * I) • ad j (a - z) = 0 ∧
      X.el (c, a - z, blm_100, paired_coordinate_locus_1) ∈ X.matrix_submodule J := by
  obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 (hf h)
  obtain ⟨com_109, z, evr_100, S1, rfl, shifted_commutator_sandwich_eq_zero, -⟩ := P.analytic_composition_bound hq
  have e1 : p = X.el (c, a - z, b - evr_100, S - S1) := by
    rw [eq_sub_of_add_eq e, ← map_sub]
    simp
  obtain ⟨mul_106, blm_100, paired_coordinate_locus_1, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := P.exists_approx_of_decomposition_invariant (e1 ▸ hp)
  exact ⟨z, evr_100, S1, blm_100, paired_coordinate_locus_1, com_109, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩

theorem CentralFixedElement.norm (P : X.CentralFixedElement J j x y) (hf : X.h ≤ X.uniform_lie_comparison J) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ}
    {S : Matrix r r ℂ} (h : X.el (c, a, b, S) ∈ X.h) : ∃ b' S', X.el (0, ad j a, b', S') ∈ X.h := by
  obtain ⟨z, evr_100, S1, blm_100, paired_coordinate_locus_1, com_109, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := P.split hf h
  obtain ⟨z', def_100, TypeARootRelations, -, -, analytic_at_of_local_condition, l1, exists_square_decomposition_of_quartic, -⟩ := P.split hf (X.conj _ _ _ _ ▸ X.hc _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection.1)
  have h_ne_zero_1027 := X.hc _ analytic_at_of_local_condition
  have h_loc_21460 := congrArg exists_alg_equiv_of_fixed_values l1
  have h_loc_14838 := congrArg exists_alg_equiv_of_fixed_values exists_square_decomposition_of_quartic
  rw [X.conj, map_zero] at h_ne_zero_1027
  simp only [conjugate_difference_eq_iff, adjoint_smul_1, P.transport_operator_add, subspace_image_inverse, local_matrix_data_pow_zero, map_neg, map_mul, conj_I, map_ofNat] at h_loc_21460 h_loc_14838
  simp only [map_sub, h_loc_21460, shifted_commutator_sandwich_eq_zero, map_smul] at mul_106 h_loc_14838
  have e : ad j a = (2 * I) • (exists_alg_equiv_of_fixed_values z' - z) := sub_eq_zero.1 (presentation_support_restriction (t := 4 * I) (by simp)
    (by linear_combination (norm := module) h_loc_14838 - mul_106))
  refine ⟨(2 * I) • (exists_alg_equiv_of_fixed_values def_100 - evr_100), (2 * I) • (exists_alg_equiv_of_fixed_values TypeARootRelations - S1), ?_⟩
  convert X.h.smul_mem (2 * I) (sub_mem h_ne_zero_1027 com_109) using 1
  rw [e, ← map_sub, ← map_smul]
  simp

theorem CentralFixedElement.pow_mul_mem_of_span_mul_le (P : X.CentralFixedElement J j x y) (hf : X.h ≤ X.uniform_lie_comparison J) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (I, j, b, S) ∈ X.h) : J ∈ X.h := by
  obtain ⟨z, -, -, blm_100, paired_coordinate_locus_1, -, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := P.split hf h
  have sec_103 : ad j j = 0 := sub_self _
  have z0 : z = 0 := map_coefficients_of_algebra_compatibility (by
    simp only [map_sub, sec_103, map_zero] at mul_106
    linear_combination (norm := module) -mul_106) shifted_commutator_sandwich_eq_zero
  rw [z0, sub_zero] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  obtain ⟨f, rfl⟩ : ∃ f, blm_100 = x - f := ⟨x - blm_100, by abel⟩
  have e : X.el (0, 0, f, y - paired_coordinate_locus_1) = J - X.el (I, j, x - f, paired_coordinate_locus_1) := by
    rw [P.eq, ← map_sub]
    simp
  obtain ⟨f1, f2⟩ := P.ad_eigenvector_blocks (b := f) (S := y - paired_coordinate_locus_1) (by
    have theta_pair_condition : ad J J = 0 := sub_self _
    rw [e]
    simp only [map_sub, theta_pair_condition, map_zero]
    linear_combination (norm := module) -(mem_adjoint_submodule_iff.1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection).2)
  have x1 := congrArg exists_alg_equiv_of_fixed_values P.ev
  have map_ring_bifiltration_exp_mul_exp := congrArg exists_alg_equiv_of_fixed_values f1
  simp only [local_matrix_data_mul_1, P.re, adjoint_smul_1, map_neg, conj_I] at x1 map_ring_bifiltration_exp_mul_exp
  have u1 := X.hb _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection.1 _ (X.hb _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection.1 _ (X.hc _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection.1))
  rw [X.conj, P.re, X.exists_integral_commutator_expansion _ _ _ _ _ _ _ _ P.sp P.sp, sec_103, X.exists_integral_commutator_expansion _ _ _ _ _ _ _ _ P.sp (zero_mem _)] at u1
  obtain ⟨TypeARootRelations, mem_subfield_of_algebraic_sequence⟩ : ∃ TypeARootRelations, X.el (0, 0, (4 : ℂ) • exists_alg_equiv_of_fixed_values f, TypeARootRelations) ∈ X.h := ⟨_, by
    convert u1 using 5
    · simp
    · simp only [conjugate_difference_eq_iff, conj_I, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, x1, map_ring_bifiltration_exp_mul_exp, f1, P.ev, Matrix.zero_mul]
      linear_combination (norm := module) (4 * I_mul_I) • exists_alg_equiv_of_fixed_values f⟩
  obtain ⟨binary_relation_polynomials, triple_sub_one_mul_eq_zero⟩ : ∃ binary_relation_polynomials, X.el (0, 0, f, binary_relation_polynomials) ∈ X.h := ⟨(4 : ℂ)⁻¹ • exists_alg_equiv_of_fixed_values TypeARootRelations, by
    convert X.h.smul_mem (4 : ℂ)⁻¹ (X.hc _ mem_subfield_of_algebraic_sequence) using 1
    rw [X.conj, ← map_smul]
    simp [adjoint_smul_1, subspace_image_inverse, local_matrix_data_pow_zero, smul_smul, map_ofNat]⟩
  have u4 := X.h.smul_mem (-(2⁻¹ * I)) (X.hb _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection.1 _ triple_sub_one_mul_eq_zero)
  rw [X.exists_integral_commutator_expansion _ _ _ _ _ _ _ _ P.sp (zero_mem _), ← map_smul] at u4
  convert add_mem (add_mem ad_mul_vec_eq_inclusion_mul_ad_mul_projection.1 triple_sub_one_mul_eq_zero) u4 using 1
  rw [P.eq, ← map_add, ← map_add]
  refine congrArg X.el (Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp [f1]) ?_)))
  show y = paired_coordinate_locus_1 + binary_relation_polynomials + -(2⁻¹ * I) • (X.bilinear_operation_bound (x - f) f + (2 * (0 : ℂ)) • paired_coordinate_locus_1 - (2 * I) • binary_relation_polynomials)
  rw [map_sub, LinearMap.sub_apply, X.alt, f2]
  linear_combination (norm := module) I_mul_I • (y - paired_coordinate_locus_1 - binary_relation_polynomials)

theorem CentralFixedElement.power_series_map_of_derivations (P : X.CentralFixedElement J j x y) {J' : Matrix n n ℂ} {j' : Matrix m m ℂ} {x' : Matrix m r ℂ} {y' : Matrix r r ℂ}
    (P' : X.CentralFixedElement J' j' x' y') (blo_104 : J' ∈ X.h) :
    finrank ℂ (X.matrix_submodule J) + finrank ℂ (X.coordinate_field J) ≤ finrank ℂ (X.matrix_submodule J') + finrank ℂ (X.coordinate_field J') ∧
    (finrank ℂ (X.matrix_submodule J') + finrank ℂ (X.coordinate_field J') ≤ finrank ℂ (X.matrix_submodule J) + finrank ℂ (X.coordinate_field J) → X.h ≤ X.uniform_lie_comparison J) := by
  have a1 := Submodule.finrank_mono P.central_fixed_subspace_dimension_bound.1
  have a2 := Submodule.finrank_mono P.exists_uniform_bound_of_radical_ideal.1
  have evr_100 := Submodule.finrank_mono (P'.relation_height_data blo_104).1
  have blm_100 := Submodule.finrank_mono (P'.relation_height_data blo_104).2
  have c1 := P.central_fixed_subspace_dimension_bound.2
  have c2 := P.exists_uniform_bound_of_radical_ideal.2
  have d1 := P'.central_fixed_subspace_dimension_bound.2
  have d2 := P'.exists_uniform_bound_of_radical_ideal.2
  exact ⟨by omega, fun h => (Submodule.eq_of_le_of_finrank_le P.central_fixed_subspace_dimension_bound.1 (by omega)).ge⟩

end BlockMatrixModel
end is_admissible_matrix.analytic_matrix_data

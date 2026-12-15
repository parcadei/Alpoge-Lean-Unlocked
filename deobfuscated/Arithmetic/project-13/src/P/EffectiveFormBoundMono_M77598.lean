import P.MapCoordinateEval_M28009
import P.IndicatorTransformAtSix_M61397
import P.MapNeZeroAndDegreeEq_M35204
import P.EqZeroOfGridVanishing_M39654
import P.WeightSingleOne_M66072

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

namespace support_weight_lower_bound

section scaled_space
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R ι κ : Type} [CommRing R]

private abbrev polynomial_matrix_data_2 (R ι κ : Type) [CommRing R] (m : ℕ) : Type :=
  Pol_101 (Pol_101 (LaurentPolynomial R) fun _ : ι => m + 1) fun _ : κ => m + 1

variable (p m) in
private def laurent_coefficient_map (R ι : Type) [CommRing R] :
    Pol_101 R (fun _ : ι => m + 1) →+* Pol_101 (LaurentPolynomial R) fun _ : ι => m + 1 :=
  (scale_weierstrass_points fun v : RelationTerm (fun _ : ι => m + 1) => LaurentPolynomial.T (-1) ^ p ^ v.1.2).comp
    (MvPolynomial.map LaurentPolynomial.C)

variable (p m) in
private def flatten_polynomial_hom [DecidableEq κ] (k : κ) :
    Pol_101 (Pol_101 R fun _ : ι => m + 1) (fun _ : κ => m + 1) →+* polynomial_matrix_data_2 R ι κ m :=
  (scale_weierstrass_points fun v : RelationTerm (fun _ : κ => m + 1) =>
    C (LaurentPolynomial.T 1) ^ (if v.1.1 = k then p ^ v.1.2 else 0)).comp
    (MvPolynomial.map (laurent_coefficient_map p m R ι))

omit [Fact p.Prime] in
private theorem laurent_coefficient_map_constant (r : R) :
    laurent_coefficient_map p m R ι (C r) = C (LaurentPolynomial.C r) := by
  rw [laurent_coefficient_map, RingHom.comp_apply, map_C, scale_weierstrass_points, eval₂Hom_C]

omit [Fact p.Prime] in
private theorem laurent_coefficient_map_variable (v : RelationTerm fun _ : ι => m + 1) :
    laurent_coefficient_map p m R ι (X v) = C (LaurentPolynomial.T (-1) ^ p ^ v.1.2) * X v := by
  rw [laurent_coefficient_map, RingHom.comp_apply, map_X, scale_weierstrass_points, eval₂Hom_X']

omit [Fact p.Prime] in
private theorem laurent_coefficient_map_const [DecidableEq κ] (k : κ) (s : Pol_101 R fun _ : ι => m + 1) :
    flatten_polynomial_hom p m k (C s : Pol_101 (Pol_101 R fun _ : ι => m + 1) fun _ : κ => m + 1) =
      C (laurent_coefficient_map p m R ι s) := by
  rw [flatten_polynomial_hom, RingHom.comp_apply, map_C, scale_weierstrass_points, eval₂Hom_C]

omit [Fact p.Prime] in
private theorem laurent_scaling_variable [DecidableEq κ] (k : κ) (v : RelationTerm fun _ : κ => m + 1) :
    flatten_polynomial_hom p m k (X v : Pol_101 (Pol_101 R fun _ : ι => m + 1) fun _ : κ => m + 1) =
      C (C (LaurentPolynomial.T 1) ^ (if v.1.1 = k then p ^ v.1.2 else 0)) * X v := by
  rw [flatten_polynomial_hom, RingHom.comp_apply, map_X, scale_weierstrass_points, eval₂Hom_X']

omit [Fact p.Prime] in
private theorem coeff_flatten_polynomial [DecidableEq κ] (k : κ)
    (g : Pol_101 (Pol_101 R fun _ : ι => m + 1) fun _ : κ => m + 1) (I : Mat_100 fun _ : κ => m + 1)
    (c : Mat_100 fun _ : ι => m + 1) :
    ((flatten_polynomial_hom p m k g).coeff I).coeff c = LaurentPolynomial.C ((g.coeff I).coeff c) *
      LaurentPolynomial.T ((exists_ring_maps_with_nilpotent_images p I k : ℤ) -
        (Finsupp.weight (fun v : RelationTerm (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ)) := by
  rw [flatten_polynomial_hom, RingHom.comp_apply, coeff_scale_eq_homogeneous_component, coeff_map,
    prod_pow_eq_pow_weight I (fun v => if v.1.1 = k then p ^ v.1.2 else 0), ← map_pow, coeff_C_mul,
    laurent_coefficient_map, RingHom.comp_apply, coeff_scale_eq_homogeneous_component, coeff_map,
    prod_pow_eq_pow_weight c (fun v => p ^ v.1.2), LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
    sub_eq_add_neg, LaurentPolynomial.T_add]
  simp only [exists_ring_maps_with_nilpotent_images, mul_one, mul_neg]
  ring

end scaled_space

section Bounded
variable {R ι κ : Type} [CommRing R] {m : ℕ}

variable (R ι κ m) in
private def exists_uniform_eval_bound (D : ℤ) : AddSubgroup (polynomial_matrix_data_2 R ι κ m) :=
  polynomials_with_coeffs_in (polynomials_with_coeffs_in (laurent_degree_subgroup R D))

private theorem mv_polynomial_mul_bounded_add {D E : ℤ} {g h : polynomial_matrix_data_2 R ι κ m} (hg : g ∈ exists_uniform_eval_bound R ι κ m D)
    (hh : h ∈ exists_uniform_eval_bound R ι κ m E) : g * h ∈ exists_uniform_eval_bound R ι κ m (D + E) :=
  mul_mem_polynomial_family (fun _ hx _ hy => mul_mem_polynomial_family (fun _ ha _ hb => mul_mem_laurent_degree_subgroup ha hb) hx hy) hg hh

private theorem effective_form_bound_mono {D E : ℤ} (h : D ≤ E) : exists_uniform_eval_bound R ι κ m D ≤ exists_uniform_eval_bound R ι κ m E :=
  coefficient_subgroup_mono (coefficient_subgroup_mono (laurent_degree_subgroup_mono h))

private theorem one_mem_laurent_degree_zero : (1 : LaurentPolynomial R) ∈ laurent_degree_subgroup R 0 := by
  simpa using const_mem_laurent_degree_zero (1 : R)

private theorem constant_mem_laurent_bound {b : LaurentPolynomial R} {D : ℤ} (hb : b ∈ laurent_degree_subgroup R D) :
    (C (C b) : polynomial_matrix_data_2 R ι κ m) ∈ exists_uniform_eval_bound R ι κ m D :=
  constant_mem_coeff_subgroup (constant_mem_coeff_subgroup hb)

private theorem variable_mem_degree_zero (v : RelationTerm fun _ : κ => m + 1) :
    (X v : polynomial_matrix_data_2 R ι κ m) ∈ exists_uniform_eval_bound R ι κ m 0 :=
  variable_mem_coefficient_subgroup (by simpa using constant_mem_coeff_subgroup (σ := RelationTerm fun _ : ι => m + 1) one_mem_laurent_degree_zero) v

private theorem constant_variable_mem_degree_zero (v : RelationTerm fun _ : ι => m + 1) :
    (C (X v) : polynomial_matrix_data_2 R ι κ m) ∈ exists_uniform_eval_bound R ι κ m 0 :=
  constant_mem_coeff_subgroup (variable_mem_coefficient_subgroup one_mem_laurent_degree_zero v)

private theorem pow_mem_scaled_degree {D : ℤ} {g : polynomial_matrix_data_2 R ι κ m} (hg : g ∈ exists_uniform_eval_bound R ι κ m D)
    (e : ℕ) : g ^ e ∈ exists_uniform_eval_bound R ι κ m (e * D) := by
  induction e with
  | zero => simpa using constant_mem_laurent_bound (R := R) (ι := ι) (κ := κ) (m := m) one_mem_laurent_degree_zero
  | succ e ih =>
    rw [pow_succ]
    have := mv_polynomial_mul_bounded_add ih hg
    rwa [show ((e : ℤ) * D + D) = ((e + 1 : ℕ) : ℤ) * D by push_cast; ring] at this

private theorem prod_mem_sum_degree_bound {α : Type} (s : Finset α) (f : α → polynomial_matrix_data_2 R ι κ m)
    (d : α → ℤ) (h : ∀ i ∈ s, f i ∈ exists_uniform_eval_bound R ι κ m (d i)) :
    ∏ i ∈ s, f i ∈ exists_uniform_eval_bound R ι κ m (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant_mem_laurent_bound (R := R) (ι := ι) (κ := κ) (m := m) one_mem_laurent_degree_zero
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mv_polynomial_mul_bounded_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

variable (R ι κ m) in
private def bounded_sequence_subring : Subring (polynomial_matrix_data_2 R ι κ m) where
  carrier := exists_uniform_eval_bound R ι κ m 0
  mul_mem' hg hh := by simpa using mv_polynomial_mul_bounded_add hg hh
  one_mem' := by simpa using constant_mem_laurent_bound (R := R) (ι := ι) (κ := κ) (m := m) one_mem_laurent_degree_zero
  add_mem' := (exists_uniform_eval_bound R ι κ m 0).add_mem
  zero_mem' := (exists_uniform_eval_bound R ι κ m 0).zero_mem
  neg_mem' := (exists_uniform_eval_bound R ι κ m 0).neg_mem

end Bounded

section Points
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R ι κ : Type} [CommRing R] [Fintype κ] [DecidableEq κ]

variable (m) in
private def polynomial_constant_hom (R ι κ : Type) [CommRing R] : R →+* polynomial_matrix_data_2 R ι κ m :=
  C.comp (C.comp LaurentPolynomial.C)

variable (p m) in
private def universal_witt_coordinate_lift (R ι κ : Type) [CommRing R] : WittCoordinateLift p κ (polynomial_matrix_data_2 R ι κ m) :=
  exists_universal_support_polynomial p (fun _ : κ => m + 1) (Pol_101 (LaurentPolynomial R) fun _ : ι => m + 1)

variable (p m) in
private def cone_coordinates (R ι κ : Type) [CommRing R] : WittCoordinateLift p ι (polynomial_matrix_data_2 R ι κ m) :=
  WittCoordinateLift.map C (exists_universal_support_polynomial p (fun _ : ι => m + 1) (LaurentPolynomial R))

variable (p m) in
private def polynomial_matrix_witt_vector (R ι : Type) [CommRing R] (k : κ) : WittVector p (polynomial_matrix_data_2 R ι κ m) :=
  WittVector.teichmuller p (C (C (LaurentPolynomial.T 1)) : polynomial_matrix_data_2 R ι κ m) *
    universal_witt_coordinate_lift p m R ι κ k

variable (p m) in
private def witt_column_lift (x : WittCoordinateLift p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) :
    WittCoordinateLift p ι (polynomial_matrix_data_2 R ι κ m) := fun l =>
  WittVector.map (polynomial_constant_hom m R ι κ) (x l) + cone_coordinates p m R ι κ l * universal_witt_coordinate_lift p m R ι κ k +
    ∑ k' ∈ Finset.univ.erase k, WittVector.map (polynomial_constant_hom m R ι κ) (ν l k') *
      universal_witt_coordinate_lift p m R ι κ k'

omit [Fact p.Prime] [Fintype κ] in
private theorem flatten_comp_constants (k : κ) :
    (flatten_polynomial_hom p m k).comp (C.comp C) = polynomial_constant_hom m R ι κ := by
  refine RingHom.ext fun r => ?_
  simp [laurent_coefficient_map_const, laurent_coefficient_map_constant, polynomial_constant_hom]

omit [Fintype κ] in
private theorem flatten_universal_witt_coordinate [CharP (polynomial_matrix_data_2 R ι κ m) p] (k k' : κ) :
    WittVector.map (flatten_polynomial_hom p m k) (exists_universal_support_polynomial p (fun _ : κ => m + 1) (Pol_101 R fun _ : ι => m + 1) k') =
      if k' = k then polynomial_matrix_witt_vector p m R ι k else universal_witt_coordinate_lift p m R ι κ k' := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, support_polynomial_top_coeff]
  by_cases hk : k' = k
  · subst hk
    simp only [↓reduceIte, polynomial_matrix_witt_vector, teichmuller_mul_coeff_3, universal_witt_coordinate_lift, support_polynomial_top_coeff]
    by_cases hj : j < m + 1
    · simp only [hj, ↓reduceDIte]
      rw [laurent_scaling_variable]
      simp [map_pow]
    · simp [hj]
  · simp only [hk, ↓reduceIte, universal_witt_coordinate_lift, support_polynomial_top_coeff]
    by_cases hj : j < m + 1
    · simp only [hj, ↓reduceDIte]
      rw [laurent_scaling_variable]
      simp [hk]
    · simp [hj]

omit [Fintype κ] in
private theorem map_witt_coordinate_eq_scaled_cone [CharP (polynomial_matrix_data_2 R ι κ m) p] (k : κ) (l : ι) :
    WittVector.map ((flatten_polynomial_hom p m k).comp C) (exists_universal_support_polynomial p (fun _ : ι => m + 1) R l) =
      WittVector.teichmuller p (C (C (LaurentPolynomial.T (-1))) : polynomial_matrix_data_2 R ι κ m) *
        cone_coordinates p m R ι κ l := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, teichmuller_mul_coeff_3, cone_coordinates, WittCoordinateLift.map, WittVector.map_coeff,
    support_polynomial_top_coeff, support_polynomial_top_coeff]
  split_ifs with hj
  · rw [RingHom.comp_apply, laurent_coefficient_map_const, laurent_coefficient_map_variable, map_mul, map_pow, map_pow]
    rfl
  · simp

end Points

section Expansion
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K R ι κ : Type} [Field K] [CommRing R] [Algebra K R]
  [Fintype κ] [DecidableEq κ]

omit [Fact p.Prime] [Fintype κ] in
private theorem map_scalar_eq_algebra_map (k : κ) (r : K) :
    flatten_polynomial_hom p m k (algebraMap K (Pol_101 (Pol_101 R fun _ : ι => m + 1) fun _ : κ => m + 1) r) =
      algebraMap K (polynomial_matrix_data_2 R ι κ m) r := by
  simp [laurent_coefficient_map_const, laurent_coefficient_map_constant,
    LaurentPolynomial.algebraMap_apply]

private theorem flatten_witt_evaluation [CharP (polynomial_matrix_data_2 R ι κ m) p] (Q : AnalyticCoordinateData K (m + 1) ι)
    (x : WittCoordinateLift p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ) :
    flatten_polynomial_hom p m k (map_of_equiv_add_smul p m (WittCoordinateLift.map C x) (witt_column_transform p m a k ν) Q) =
      ev K _ (fun l => witt_column_lift p m x ν k l + (a l : WittVector p _) * polynomial_matrix_witt_vector p m R ι k)
        Q := by
  rw [map_of_equiv_add_smul, map_coordinate_eval _ (map_scalar_eq_algebra_map k)]
  refine congrArg (fun z => ev K _ z Q) (funext fun l => ?_)
  have hBA : WittVector.teichmuller p (C (C (LaurentPolynomial.T (-1))) : polynomial_matrix_data_2 R ι κ m) *
      WittVector.teichmuller p (C (C (LaurentPolynomial.T 1)) : polynomial_matrix_data_2 R ι κ m) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← LaurentPolynomial.T_add]
    simp
  have h_mem_588 : ∑ k' ∈ Finset.univ.erase k, WittVector.map (flatten_polynomial_hom p m k)
      (WittVector.map C (witt_column_transform p m a k ν l k') *
        exists_universal_support_polynomial p (fun _ : κ => m + 1) (Pol_101 R fun _ : ι => m + 1) k') =
      ∑ k' ∈ Finset.univ.erase k, WittVector.map (polynomial_constant_hom m R ι κ) (ν l k') *
        universal_witt_coordinate_lift p m R ι κ k' := by
    refine Finset.sum_congr rfl fun k' hk' => ?_
    have eva_108 := Finset.ne_of_mem_erase hk'
    simp only [witt_column_transform, eva_108, ↓reduceIte, map_mul, witt_map_map_1, flatten_comp_constants,
      flatten_universal_witt_coordinate]
  have hk : WittVector.map (flatten_polynomial_hom p m k) (WittVector.map C (witt_column_transform p m a k ν l k) *
      exists_universal_support_polynomial p (fun _ : κ => m + 1) (Pol_101 R fun _ : ι => m + 1) k) =
      ((a l : WittVector p _) + WittVector.teichmuller p
        (C (C (LaurentPolynomial.T (-1))) : polynomial_matrix_data_2 R ι κ m) * cone_coordinates p m R ι κ l) *
        polynomial_matrix_witt_vector p m R ι k := by
    simp only [witt_column_transform, ↓reduceIte, map_mul, map_add, map_natCast, witt_map_map_1,
      map_witt_coordinate_eq_scaled_cone, flatten_universal_witt_coordinate]
  simp only [WittCoordinateLift.map]
  rw [map_add, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), h_mem_588, hk, witt_map_map_1,
    witt_map_map_1, RingHom.comp_assoc, flatten_comp_constants, witt_column_lift, polynomial_matrix_witt_vector]
  linear_combination (cone_coordinates p m R ι κ l * universal_witt_coordinate_lift p m R ι κ k) * hBA

end Expansion

section Universal
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K R ι κ : Type} [Field K] [CommRing R] [Algebra K R]
  [Fintype κ] [DecidableEq κ]

variable (p m K) in
private def witt_matrix_specialization (x : WittCoordinateLift p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) :
    Pol_101 (Pol_101 K fun _ : ι => m + 1) (fun _ : Unit => m + 1) →+* polynomial_matrix_data_2 R ι κ m :=
  eval₂Hom (aeval fun v : RelationTerm (fun _ : ι => m + 1) => (witt_column_lift p m x ν k v.1.1).coeff v.1.2 :
      Pol_101 K (fun _ : ι => m + 1) →ₐ[K] polynomial_matrix_data_2 R ι κ m).toRingHom
    fun v => (polynomial_matrix_witt_vector p m R ι k).coeff v.1.2

omit [Fact p.Prime] [Fintype κ] [DecidableEq κ] in
private theorem algebra_map_eq_nested_constant (r : K) :
    algebraMap K (polynomial_matrix_data_2 R ι κ m) r = C (C (LaurentPolynomial.C (algebraMap K R r))) := by
  simp [LaurentPolynomial.algebraMap_apply]

private theorem matrix_substitution_fixes_scalars (x : WittCoordinateLift p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ)
    (r : K) : witt_matrix_specialization p m K x ν k (algebraMap K _ r) = algebraMap K _ r := by
  simp [witt_matrix_specialization, MvPolynomial.algebraMap_eq]

private theorem witt_evaluation_universal_formula [CharP (polynomial_matrix_data_2 R ι κ m) p] (Q : AnalyticCoordinateData K (m + 1) ι)
    (x : WittCoordinateLift p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ) :
    witt_matrix_specialization p m K x ν k (map_of_equiv_add_smul p m (exists_universal_support_polynomial p (fun _ : ι => m + 1) K)
        (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q) =
      ev K _ (fun l => WittVector.init (m + 1) (witt_column_lift p m x ν k l) +
        (a l : WittVector p _) * polynomial_matrix_witt_vector p m R ι k) Q := by
  rw [map_of_equiv_add_smul, map_coordinate_eval _ (matrix_substitution_fixes_scalars x ν k)]
  refine congrArg (fun z => ev K _ z Q) (funext fun l => ?_)
  have h1 : WittVector.map (witt_matrix_specialization p m K x ν k)
      (WittVector.map C (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l)) =
      WittVector.init (m + 1) (witt_column_lift p m x ν k l) := by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff, WittVector.map_coeff, support_polynomial_top_coeff, witt_init_coeff_1]
    split_ifs with hj
    · simp [witt_matrix_specialization]
    · simp
  have h2 : ∀ u : Unit, WittVector.map (witt_matrix_specialization p m K x ν k)
      (exists_universal_support_polynomial p (fun _ : Unit => m + 1) (Pol_101 K fun _ : ι => m + 1) u) = polynomial_matrix_witt_vector p m R ι k := by
    intro u
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff, support_polynomial_top_coeff]
    split_ifs with hj
    · simp [witt_matrix_specialization]
    · rw [polynomial_matrix_witt_vector, teichmuller_mul_coeff_3, universal_witt_coordinate_lift, support_polynomial_top_coeff]
      simp [hj]
  simp only [WittCoordinateLift.map, Fintype.sum_unique, Matrix.of_apply, map_add, map_mul, map_natCast, h1, h2]

private theorem witt_column_lift_mem_range (x : WittCoordinateLift p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) (l : ι) :
    witt_column_lift p m x ν k l ∈ (WittVector.map (p := p) (bounded_sequence_subring R ι κ m).subtype).range := by
  have hc : ∀ w : WittVector p R, WittVector.map (polynomial_constant_hom m R ι κ) w ∈
      (WittVector.map (p := p) (bounded_sequence_subring R ι κ m).subtype).range := fun w =>
    mem_map_range_iff_coeff_mem.2 fun j => by
      rw [WittVector.map_coeff]
      exact constant_mem_laurent_bound (const_mem_laurent_degree_zero _)
  have hz : cone_coordinates p m R ι κ l ∈
      (WittVector.map (p := p) (bounded_sequence_subring R ι κ m).subtype).range :=
    mem_map_range_iff_coeff_mem.2 fun j => by
      rw [cone_coordinates, WittCoordinateLift.map, WittVector.map_coeff, support_polynomial_top_coeff]
      split_ifs
      · exact constant_variable_mem_degree_zero _
      · rw [map_zero]
        exact (bounded_sequence_subring R ι κ m).zero_mem
  have hu : ∀ k', universal_witt_coordinate_lift p m R ι κ k' ∈
      (WittVector.map (p := p) (bounded_sequence_subring R ι κ m).subtype).range := fun k' =>
    mem_map_range_iff_coeff_mem.2 fun j => by
      rw [universal_witt_coordinate_lift, support_polynomial_top_coeff]
      split_ifs
      · exact variable_mem_degree_zero _
      · exact (bounded_sequence_subring R ι κ m).zero_mem
  exact add_mem (add_mem (hc _) (mul_mem hz (hu k))) (sum_mem fun k' _ => mul_mem (hc _) (hu k'))

omit [Fact p.Prime] [Fintype κ] [DecidableEq κ] in
private theorem aeval_mem_bounded_subring (g : RelationTerm (fun _ : ι => m + 1) → polynomial_matrix_data_2 R ι κ m)
    (hg : ∀ v, g v ∈ bounded_sequence_subring R ι κ m) (q : Pol_101 K fun _ : ι => m + 1) :
    aeval g q ∈ bounded_sequence_subring R ι κ m := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C, algebra_map_eq_nested_constant]
    exact constant_mem_laurent_bound (const_mem_laurent_degree_zero _)
  | add f h hf hh =>
    rw [map_add]
    exact add_mem hf hh
  | mul_X f v hf =>
    rw [map_mul, aeval_X]
    exact mul_mem hf (hg v)

omit [Fintype κ] [DecidableEq κ] in
private theorem witt_coeff_degree_bound [CharP (polynomial_matrix_data_2 R ι κ m) p] (k : κ) (j : ℕ) :
    (polynomial_matrix_witt_vector p m R ι k).coeff j ∈ exists_uniform_eval_bound R ι κ m ((p ^ j : ℕ) : ℤ) := by
  rw [polynomial_matrix_witt_vector, teichmuller_mul_coeff_3]
  have h1 := pow_mem_scaled_degree (constant_mem_laurent_bound (ι := ι) (κ := κ) (m := m)
    (laurent_monomial_mem_degree (R := R) 1)) (p ^ j)
  have h2 : (universal_witt_coordinate_lift p m R ι κ k).coeff j ∈ exists_uniform_eval_bound R ι κ m 0 := by
    rw [universal_witt_coordinate_lift, support_polynomial_top_coeff]
    split_ifs
    · exact variable_mem_degree_zero _
    · exact (exists_uniform_eval_bound R ι κ m 0).zero_mem
  simpa using mv_polynomial_mul_bounded_add h1 h2

omit [Fact p.Prime] in
private theorem weight_eq_sum_prime_powers (γ : Mat_100 fun _ : Unit => m + 1) :
    ((exists_ring_maps_with_nilpotent_images p γ () : ℕ) : ℤ) = ∑ v ∈ γ.support, (γ v : ℤ) * ((p ^ v.1.2 : ℕ) : ℤ) := by
  simp [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum]

private theorem matrix_substitution_degree_bound [CharP (polynomial_matrix_data_2 R ι κ m) p] (x : WittCoordinateLift p ι R)
    (ν : Matrix ι κ (WittVector p R)) (k : κ) (D : ℕ)
    (P : Pol_101 (Pol_101 K fun _ : ι => m + 1) fun _ : Unit => m + 1)
    (hP : ∀ γ ∈ P.support, exists_ring_maps_with_nilpotent_images p γ () ≤ D) : witt_matrix_specialization p m K x ν k P ∈ exists_uniform_eval_bound R ι κ m D := by
  rw [P.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun γ hγ => ?_
  rw [witt_matrix_specialization, coe_eval₂Hom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have h1 := aeval_mem_bounded_subring (K := K) _
    (fun v => mem_map_range_iff_coeff_mem.1 (witt_column_lift_mem_range x ν k v.1.1) v.1.2) (P.coeff γ)
  have h2 := prod_mem_sum_degree_bound γ.support
    (fun v => (polynomial_matrix_witt_vector p m R ι k).coeff v.1.2 ^ γ v)
    (fun v => (γ v : ℤ) * ((p ^ v.1.2 : ℕ) : ℤ))
    (fun v _ => pow_mem_scaled_degree (witt_coeff_degree_bound k v.1.2) (γ v))
  rw [← weight_eq_sum_prime_powers] at h2
  have h3 := mv_polynomial_mul_bounded_add h1 h2
  rw [zero_add] at h3
  exact effective_form_bound_mono (by exact_mod_cast hP γ hγ) h3

end Universal

end support_weight_lower_bound

open support_weight_lower_bound in
theorem support_weight_ge_bound : support_weight_lower_bound := by
  intro p _ m B T K R ι κ _ _ _ _ _ _ _ Q x ν a k I ha hdir hI c hc
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact absurd (Subsingleton.elim _ _) (mem_support_iff.1 hc)
  have : CharP (polynomial_matrix_data_2 R ι κ m) p := charP_of_injective_algebraMap' K p
  have hmem : flatten_polynomial_hom p m k (map_of_equiv_add_smul p m (WittCoordinateLift.map C x) (witt_column_transform p m a k ν) Q) ∈
      exists_uniform_eval_bound R ι κ m ((T * p ^ m : ℕ) : ℤ) := by
    have e := ev_eq_of_truncate_eq (K := K) (n := m)
      (z := fun l => witt_column_lift p m x ν k l + (a l : WittVector p _) * polynomial_matrix_witt_vector p m R ι k)
      (z' := fun l => WittVector.init (m + 1) (witt_column_lift p m x ν k l) +
        (a l : WittVector p _) * polynomial_matrix_witt_vector p m R ι k)
      (fun _ _ hj => (init_add_coeff_of_lt hj).symm) Q
    rw [flatten_witt_evaluation, e, ← witt_evaluation_universal_formula]
    exact matrix_substitution_degree_bound x ν k _ _ fun γ hγ => hdir a ha γ hγ
  have h_loc_16179 : ∀ n, ((T * p ^ m : ℕ) : ℤ) < n → (((flatten_polynomial_hom p m k
      (map_of_equiv_add_smul p m (WittCoordinateLift.map C x) (witt_column_transform p m a k ν) Q)).coeff I).coeff c).coeff n = 0 :=
    hmem I c
  rw [coeff_flatten_polynomial] at h_loc_16179
  by_contra hle
  have hlt := not_le.1 hle
  have h1 : (((T + 1) * p ^ m : ℕ) : ℤ) ≤ (exists_ring_maps_with_nilpotent_images p I k : ℤ) := by exact_mod_cast hI
  have h2 : ((Finsupp.weight (fun v : RelationTerm (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ) : ℤ) <
      ((p ^ m : ℕ) : ℤ) := by exact_mod_cast hlt
  have h0 := h_loc_16179 ((exists_ring_maps_with_nilpotent_images p I k : ℤ) -
    (Finsupp.weight (fun v : RelationTerm (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ))
    (by push_cast at h1 h2 ⊢; linarith)
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at h0
  exact mem_support_iff.1 hc h0

end w_arith.FixedDegree_1

end

namespace w_arith.FixedDegree_1

theorem multivariate_polynomial_hypothesis_holds_1 : phase_action_mv_polynomial_hypothesis :=
  polynomial_bound_of_prime_matrix witt_polynomial_support_bound support_weight_ge_bound homogeneous_relation_holds prime_submodule_condition_holds prime_matrix_statement_holds

end w_arith.FixedDegree_1

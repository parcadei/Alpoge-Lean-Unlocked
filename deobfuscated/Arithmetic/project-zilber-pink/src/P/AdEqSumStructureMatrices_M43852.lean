import Mathlib
import P.ScaleDominates_M63191

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace finite_scale_index.IntegralValuations
open Matrix

section h_arg_6556
variable {n : ℕ} (L : IntegralLieBracket n)

theorem structure_matrix_commutator_1 (R : Type) [CommRing R] (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
      (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R) =
      ∑ k, ((L.c i k j : ℤ) : R) • (L.c k).map (Int.cast : ℤ → R) := by
  have h := congrArg (fun M => (Int.castRingHom R).mapMatrix M) (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Int.cast_smul_eq_zsmul R]

theorem ad_eq_sum_structure_matrices (R : Type) [CommRing R] (x : Fin n → R) :
    ad L R x = ∑ i, x i • (L.c i).map (Int.cast : ℤ → R) := rfl

theorem ad_add_10 (R : Type) [CommRing R] (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  simp only [ad_eq_sum_structure_matrices, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem ad_smul (R : Type) [CommRing R] (c : R) (x : Fin n → R) : ad L R (c • x) = c • ad L R x := by
  simp only [ad_eq_sum_structure_matrices, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem ad_bracket_eq_commutator_1 (R : Type) [CommRing R] (x y : Fin n → R) :
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have e1 : ad L R x * ad L R y - ad L R y * ad L R x =
      ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
        (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R)) := by
    simp only [ad_eq_sum_structure_matrices, Finset.sum_mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  rw [e1]
  simp only [structure_matrix_commutator_1, Finset.smul_sum, smul_smul]
  rw [ad_eq_sum_structure_matrices]
  have e2 : ∀ k, (ad L R x *ᵥ y) k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : R) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, ad_eq_sum_structure_matrices, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [e2, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem ad_mul_vec_self_2 (K : Type) [Field K] [CharZero K] (x : Fin n → K) : ad L K x *ᵥ x = 0 := by
  funext k
  have e : (ad L K x *ᵥ x) k = ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    simp only [Matrix.mulVec, dotProduct, ad_eq_sum_structure_matrices, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hS : (∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K)) = -∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := congrArg (fun t : ℤ => (t : K)) (L.alt j i k)
    simp only [Int.cast_neg] at h
    simp only [h]
    ring
  rw [e, Pi.zero_apply]
  have h2 : (2 : K) * ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = 0 := by linear_combination hS
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h two_ne_zero
  · exact h

def lie_bracket_space_1 (_L : IntegralLieBracket n) (K : Type) : Type := Fin n → K

variable (K : Type) [Field K] [CharZero K]

instance lie_bracket_space_1.lie_bracket_space_add_comm_group : AddCommGroup (lie_bracket_space_1 L K) := inferInstanceAs (AddCommGroup (Fin n → K))
instance lie_bracket_space_1.lie_bracket_space_module : Module K (lie_bracket_space_1 L K) := inferInstanceAs (Module K (Fin n → K))
instance lie_bracket_space_1.finite_dimensional_bracket_space : FiniteDimensional K (lie_bracket_space_1 L K) := inferInstanceAs (FiniteDimensional K (Fin n → K))

def coordinate_linear_equiv : (Fin n → K) ≃ₗ[K] lie_bracket_space_1 L K := LinearEquiv.refl K _

theorem ad_add_mul_vec (a b c : Fin n → K) : ad L K (a + b) *ᵥ c = ad L K a *ᵥ c + ad L K b *ᵥ c := by
  rw [ad_add_10, Matrix.add_mulVec]

theorem ad_mul_vec_jacobi_1 (a b c : Fin n → K) :
    ad L K a *ᵥ (ad L K b *ᵥ c) = ad L K (ad L K a *ᵥ b) *ᵥ c + ad L K b *ᵥ (ad L K a *ᵥ c) := by
  rw [ad_bracket_eq_commutator_1, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

instance lie_bracket_space_1.lie_ring_bracket_space : LieRing (lie_bracket_space_1 L K) where
  bracket x y := (coordinate_linear_equiv L K) (ad L K ((coordinate_linear_equiv L K).symm x) *ᵥ (coordinate_linear_equiv L K).symm y)
  add_lie x y z := ad_add_mul_vec L K x y z
  lie_add x y z := Matrix.mulVec_add (ad L K x) y z
  lie_self x := ad_mul_vec_self_2 L K x
  leibniz_lie x y z := ad_mul_vec_jacobi_1 L K x y z

instance lie_bracket_space_1.lie_algebra_bracket_space : LieAlgebra K (lie_bracket_space_1 L K) where
  lie_smul c x y := Matrix.mulVec_smul (ad L K x) c y

theorem coordinate_equiv_map_bracket (x y : lie_bracket_space_1 L K) :
    ⁅x, y⁆ = coordinate_linear_equiv L K (ad L K ((coordinate_linear_equiv L K).symm x) *ᵥ (coordinate_linear_equiv L K).symm y) := rfl

end h_arg_6556

section h_arg_9976
variable {n : ℕ} (L : IntegralLieBracket n) (K : Type) [Field K] [CharZero K]

theorem killing_form_eq_trace_ad_mul_1 (x y : lie_bracket_space_1 L K) :
    killingForm K (lie_bracket_space_1 L K) x y =
      Matrix.trace (ad L K ((coordinate_linear_equiv L K).symm x) * ad L K ((coordinate_linear_equiv L K).symm y)) := by
  rw [killingForm_apply_apply]
  have h : LieAlgebra.ad K (lie_bracket_space_1 L K) x ∘ₗ LieAlgebra.ad K (lie_bracket_space_1 L K) y =
      (coordinate_linear_equiv L K).conj (Matrix.toLin' (ad L K ((coordinate_linear_equiv L K).symm x) * ad L K ((coordinate_linear_equiv L K).symm y))) := by
    refine LinearMap.ext fun v => ?_
    exact (Matrix.mulVec_mulVec ((coordinate_linear_equiv L K).symm v) (ad L K ((coordinate_linear_equiv L K).symm x)) (ad L K ((coordinate_linear_equiv L K).symm y)))
  rw [h, LinearMap.trace_conj', LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

theorem trace_ad_mul_eq_dot (x y : Fin n → K) :
    Matrix.trace (ad L K x * ad L K y) = x ⬝ᵥ (scaled_mul_mem_filtration L K *ᵥ y) := by
  have trace_bound_of_entry_bounds : ∀ i j, ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map (Int.cast : ℤ → K)).trace =
      (((L.c i * L.c j).trace : ℤ) : K) := by
    intro i j
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  rw [ad_eq_sum_structure_matrices, ad_eq_sum_structure_matrices, Finset.sum_mul_sum, Matrix.trace_sum]
  simp only [smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, trace_bound_of_entry_bounds, smul_eq_mul, dotProduct, Matrix.mulVec,
    scaled_mul_mem_filtration, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem killing_form_eq_dot (x y : lie_bracket_space_1 L K) :
    killingForm K (lie_bracket_space_1 L K) x y = ((coordinate_linear_equiv L K).symm x) ⬝ᵥ (scaled_mul_mem_filtration L K *ᵥ (coordinate_linear_equiv L K).symm y) := by
  rw [killing_form_eq_trace_ad_mul_1]; exact trace_ad_mul_eq_dot L K _ _

theorem scaled_mul_filtration_eq_int_cast (R : Type) [CommRing R] : scaled_mul_mem_filtration L R = (Int.castRingHom R).mapMatrix (scaled_mul_mem_filtration L ℤ) := by
  ext i j; simp [scaled_mul_mem_filtration]

theorem int_killing_det_ne_zero {J : Fin n → ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) : (scaled_mul_mem_filtration L ℤ).det ≠ 0 := by
  intro h0
  have hp := blo_104.2.det_pos
  rw [Matrix.det_neg, Matrix.det_mul, scaled_mul_filtration_eq_int_cast, ← RingHom.map_det, h0] at hp
  simp at hp

theorem killing_det_ne_zero_2 {J : Fin n → ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) : (scaled_mul_mem_filtration L K).det ≠ 0 := by
  rw [scaled_mul_filtration_eq_int_cast, ← RingHom.map_det]
  exact (Int.cast_ne_zero).mpr (int_killing_det_ne_zero L blo_104)

theorem is_killing_of_integral_structure {J : Fin n → ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) : LieAlgebra.IsKilling K (lie_bracket_space_1 L K) := by
  have dif_105 := killing_det_ne_zero_2 L K blo_104
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  have h1 : scaled_mul_mem_filtration L K *ᵥ ((coordinate_linear_equiv L K).symm x) = 0 := by
    funext i
    have := hx (coordinate_linear_equiv L K (Pi.single i 1)) (LieSubmodule.mem_top _)
    rw [killing_form_eq_dot, LinearEquiv.symm_apply_apply, single_dotProduct, one_mul] at this
    exact this
  have h2 := Matrix.eq_zero_of_mulVec_eq_zero dif_105 h1
  rw [LieSubmodule.mem_bot]
  simpa using h2

end h_arg_9976


section h_arg_3295
open Polynomial

theorem mul_vec_dot_product_eq_dot_transpose {m : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin m) (Fin m) R) (a b : Fin m → R) :
    (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Mᵀ *ᵥ b) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

theorem transpose_pow_mul_of_skew {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ * P = -(P * A)) (k : ℕ) :
    Aᵀ ^ k * P = P * (-A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hA, pow_succ', ← mul_assoc, mul_neg]

theorem transpose_aeval_mul_of_skew_adjoint {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ * P = -(P * A)) (q : ℝ[X]) :
    (aeval A q)ᵀ * P = P * aeval (-A) q := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow, smul_mul_assoc, transpose_pow_mul_of_skew P A hA, mul_smul_comm]

theorem aeval_mul_vec_eq_zero_of_sq {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef) (hA : Aᵀ * P = -(P * A))
    (q : ℝ[X]) (x : Fin m → ℝ) (hx : aeval A q *ᵥ (aeval A q *ᵥ x) = 0) : aeval A q *ᵥ x = 0 := by
  have hA' : (-A)ᵀ * P = -(P * -A) := by
    rw [Matrix.transpose_neg, neg_mul, hA, mul_neg]
  have h1 : (aeval A q)ᵀ * P = P * aeval (-A) q := transpose_aeval_mul_of_skew_adjoint P A hA q
  have h2 : (aeval (-A) q)ᵀ * P = P * aeval A q := by
    have := transpose_aeval_mul_of_skew_adjoint P (-A) hA' q
    rwa [neg_neg] at this
  have hc : aeval A q * aeval (-A) q = aeval (-A) q * aeval A q := by
    have e : aeval (-A) q = aeval A (q.comp (-X)) := by
      rw [aeval_comp, map_neg, aeval_X]
    rw [e, ← map_mul, ← map_mul, mul_comm]
  have key : ∀ w : Fin m → ℝ, w ⬝ᵥ (P *ᵥ w) = 0 → w = 0 := by
    intro w hw
    by_contra eva_108
    have := hP.dotProduct_mulVec_pos eva_108
    simp only [star_trivial] at this
    linarith
  generalize aeval A q = T at h1 h2 hc hx ⊢
  generalize aeval (-A) q = T' at h1 h2 hc
  generalize hu : T *ᵥ x = u at hx ⊢
  have wed_100 : T' *ᵥ u = 0 := by
    apply key
    have e1 : (T' *ᵥ u) ⬝ᵥ (P *ᵥ (T' *ᵥ u)) = u ⬝ᵥ ((T'ᵀ * P * T') *ᵥ u) := by
      rw [mul_vec_dot_product_eq_dot_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]
    rw [e1, h2, mul_assoc, hc, ← mul_assoc, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, dotProduct_zero]
  apply key
  calc u ⬝ᵥ (P *ᵥ u) = (T *ᵥ x) ⬝ᵥ (P *ᵥ u) := by rw [hu]
    _ = x ⬝ᵥ ((Tᵀ * P) *ᵥ u) := by rw [mul_vec_dot_product_eq_dot_transpose,    Matrix.mulVec_mulVec]
    _ = 0 := by rw [h1, ← Matrix.mulVec_mulVec, wed_100, Matrix.mulVec_zero, dotProduct_zero]

theorem map_matrix_aeval {m : ℕ} (K : Type) [Field K] [CharZero K] (A : Matrix (Fin m) (Fin m) ℚ) (p : ℚ[X]) :
    (aeval A p).map (algebraMap ℚ K) = aeval (A.map (algebraMap ℚ K)) (p.map (algebraMap ℚ K)) := by
  rw [aeval_map_algebraMap]
  exact (aeval_algHom_apply ((Algebra.ofId ℚ K).mapMatrix) A p).symm

theorem squarefree_minpoly_of_skew {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (P : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef)
    (hA : (A.map (algebraMap ℚ ℝ))ᵀ * P = -(P * A.map (algebraMap ℚ ℝ))) : Squarefree (minpoly ℚ A) := by
  have hint : IsIntegral ℚ A := Algebra.IsIntegral.isIntegral A
  intro q hq
  obtain ⟨r, hr⟩ := hq
  by_contra h_loc_10071
  have hμ : minpoly ℚ A ≠ 0 := minpoly.ne_zero hint
  have tan_101 : q ≠ 0 := by rintro rfl; apply hμ; rw [hr]; ring
  have hr0 : r ≠ 0 := by rintro rfl; apply hμ; rw [hr]; ring
  have hT : aeval A (q * r) = 0 := by
    have h_loc_10516 : aeval A (q * r) * aeval A (q * r) = 0 := by
      rw [← map_mul, show q * r * (q * r) = (q * q * r) * r by ring, ← hr, map_mul, minpoly.aeval, zero_mul]
    have hR : ∀ x : Fin m → ℝ, (aeval A (q * r)).map (algebraMap ℚ ℝ) *ᵥ x = 0 := by
      intro x
      rw [map_matrix_aeval]
      apply aeval_mul_vec_eq_zero_of_sq P _ hP hA
      rw [← map_matrix_aeval, Matrix.mulVec_mulVec, ← Matrix.map_mul, h_loc_10516, Matrix.map_zero _ (map_zero _),
        Matrix.zero_mulVec]
    have h0 : (aeval A (q * r)).map (algebraMap ℚ ℝ) = 0 := by
      have : Matrix.toLin' ((aeval A (q * r)).map (algebraMap ℚ ℝ)) = 0 := LinearMap.ext fun x => by
        rw [Matrix.toLin'_apply]; exact hR x
      exact Matrix.toLin'.map_eq_zero_iff.mp this
    exact Matrix.map_injective (algebraMap ℚ ℝ).injective (h0.trans (Matrix.map_zero _ (map_zero _)).symm)
  have hd := minpoly.dvd ℚ A hT
  have hle := Polynomial.natDegree_le_of_dvd hd (mul_ne_zero tan_101 hr0)
  rw [hr, Polynomial.natDegree_mul (mul_ne_zero tan_101 tan_101) hr0, Polynomial.natDegree_mul tan_101 tan_101,
    Polynomial.natDegree_mul tan_101 hr0] at hle
  apply h_loc_10071
  have tangent_size_one_of_height_axioms : q.natDegree = 0 := by omega
  rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree tan_101, tangent_size_one_of_height_axioms]
  rfl

theorem semisimple_map_of_squarefree_minpoly {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (h : Squarefree (minpoly ℚ A)) (K : Type) [Field K]
    [CharZero K] : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (A.map (algebraMap ℚ K))) := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    ((PerfectField.separable_iff_squarefree.mpr h).map (f := algebraMap ℚ K)).squarefree
  rw [aeval_algHom_apply, ← map_matrix_aeval, minpoly.aeval, Matrix.map_zero _ (map_zero _), map_zero]

theorem mul_vec_eq_zero_of_pow_semisimple {m : ℕ} (K : Type) [Field K] (M : Matrix (Fin m) (Fin m) K)
    (hM : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' M)) (k : ℕ) (v : Fin m → K) (wed_100 : (M ^ k) *ᵥ v = 0) :
    M *ᵥ v = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at wed_100; simp [wed_100]
  have hmem : v ∈ Module.End.genEigenspace (Matrix.toLinAlgEquiv' M) 0 k := by
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, zero_smul, sub_zero, ← map_pow,
      Matrix.toLinAlgEquiv'_apply]
    exact wed_100
  rw [(Module.End.isFinitelySemisimple_iff_isSemisimple.mpr hM).genEigenspace_eq_eigenspace 0
    (by exact_mod_cast hk), Module.End.mem_eigenspace_iff, zero_smul, Matrix.toLinAlgEquiv'_apply] at hmem
  exact hmem

end h_arg_3295


section h_arg_2015
variable {n : ℕ} (L : IntegralLieBracket n) (K : Type) [Field K] [CharZero K]

def cast_rat_vector {ι : Type} (x : ι → ℚ) : ι → K := fun i => algebraMap ℚ K (x i)

theorem cast_rat_vector_zero {ι : Type} : cast_rat_vector K (0 : ι → ℚ) = 0 := by funext i; simp [cast_rat_vector]

theorem ad_cast_rat_vector (x : Fin n → ℚ) : ad L K (cast_rat_vector K x) = (ad L ℚ x).map (algebraMap ℚ K) := by
  ext a b
  simp [ad_eq_sum_structure_matrices, cast_rat_vector, Matrix.sum_apply, Matrix.map_apply, map_sum, map_mul]

theorem ad_rational_cast_apply (x y : Fin n → ℚ) :
    ad L K (cast_rat_vector K x) *ᵥ cast_rat_vector K y = cast_rat_vector K (ad L ℚ x *ᵥ y) := by
  rw [ad_cast_rat_vector]; funext i
  simp [cast_rat_vector, Matrix.mulVec, dotProduct, map_sum, map_mul]

def ad_linear_map (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun := ad L R
  map_add' := ad_add_10 L R
  map_smul' := ad_smul L R

theorem ad_sum {ι : Type} (s : Finset ι) (f : ι → Fin n → K) :
    ad L K (∑ i ∈ s, f i) = ∑ i ∈ s, ad L K (f i) :=
  map_sum (ad_linear_map L K) f s

theorem ad_mul_vec_antisymm_2 (x y : Fin n → K) : ad L K x *ᵥ y = -(ad L K y *ᵥ x) := by
  have h := ad_mul_vec_self_2 L K (x + y)
  rw [ad_add_10, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.add_mulVec, ad_mul_vec_self_2, ad_mul_vec_self_2] at h
  linear_combination h

theorem exists_independent_rational_decomposition {ι : Type} [Fintype ι] (x : ι → K) : ∃ (d : ℕ) (l : Fin d → K) (v : Fin d → ι → ℚ),
    LinearIndependent ℚ l ∧ x = ∑ k, l k • cast_rat_vector K (v k) := by
  let W := Submodule.span ℚ (Set.range x)
  haveI : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range x)
  let b := Module.finBasis ℚ W
  have hx : ∀ i, x i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  refine ⟨Module.finrank ℚ W, fun k => (b k : K), fun k i => b.repr ⟨x i, hx i⟩ k, ?_, ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · funext i
    simp only [Finset.sum_apply, Pi.smul_apply, cast_rat_vector, smul_eq_mul]
    have h2 := congrArg Subtype.val (b.sum_repr ⟨x i, hx i⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Algebra.smul_def, mul_comm]

theorem independent_combination_coefficients_zero {ι : Type} {d : ℕ} (l : Fin d → K) (hl : LinearIndependent ℚ l) (w : Fin d → ι → ℚ)
    (h : ∑ k, l k • cast_rat_vector K (w k) = 0) : ∀ k, w k = 0 := by
  intro k; funext i
  have hi := congrFun h i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cast_rat_vector] at hi
  have := (Fintype.linearIndependent_iff.mp hl) (fun k => w k i) (by
    rw [← hi]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Algebra.smul_def, mul_comm])
  exact this k

theorem linear_independent_cast_rat {m : ℕ} (b : Fin m → Fin n → ℚ) (hb : LinearIndependent ℚ b) :
    LinearIndependent K (fun j => cast_rat_vector K (b j)) := by
  rw [Fintype.linearIndependent_iff]
  intro μ hμ
  obtain ⟨d, l, v, hl, rfl⟩ := exists_independent_rational_decomposition K μ
  have h1 : ∑ k, l k • cast_rat_vector K (∑ j, v k j • b j) = 0 := by
    rw [← hμ]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cast_rat_vector, map_sum, map_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 := independent_combination_coefficients_zero K l hl _ h1
  have h3 : ∀ k j, v k j = 0 := fun k => (Fintype.linearIndependent_iff.mp hb) (v k) (h2 k)
  intro j
  simp [cast_rat_vector, h3]

variable (𝔱 : Submodule ℚ (Fin n → ℚ))

theorem mem_span_of_centralizes (hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (x : Fin n → K) (hx : ∀ b ∈ 𝔱, ad L K x *ᵥ cast_rat_vector K b = 0) :
    x ∈ Submodule.span K (cast_rat_vector K '' (𝔱 : Set (Fin n → ℚ))) := by
  obtain ⟨d, l, v, hl, rfl⟩ := exists_independent_rational_decomposition K x
  have wed_100 : ∀ k, v k ∈ 𝔱 := by
    intro k
    rw [hc]
    intro b hb
    have h' : ∑ k, l k • cast_rat_vector K (ad L ℚ (v k) *ᵥ b) = 0 := by
      rw [← hx b hb, ad_sum, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ad_smul, Matrix.smul_mulVec, ad_rational_cast_apply]
    exact independent_combination_coefficients_zero K l hl (fun k => ad L ℚ (v k) *ᵥ b) h' k
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v k, wed_100 k, rfl⟩)

def rational_lie_vector (x : Fin n → ℚ) : lie_bracket_space_1 L K := coordinate_linear_equiv L K (cast_rat_vector K x)

def extended_lie_submodule : Submodule K (lie_bracket_space_1 L K) := Submodule.span K (rational_lie_vector L K '' (𝔱 : Set (Fin n → ℚ)))

theorem lie_cast_rat (x y : Fin n → ℚ) : ⁅rational_lie_vector L K x, rational_lie_vector L K y⁆ = rational_lie_vector L K (ad L ℚ x *ᵥ y) :=
  ad_rational_cast_apply L K x y

theorem cast_rat_zero : rational_lie_vector L K (0 : Fin n → ℚ) = 0 := by
  show coordinate_linear_equiv L K (cast_rat_vector K 0) = 0
  rw [cast_rat_vector_zero, map_zero]


theorem bracket_eq_zero_of_centralizer (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (x y : lie_bracket_space_1 L K) (hx : x ∈ extended_lie_submodule L K 𝔱) (hy : y ∈ extended_lie_submodule L K 𝔱) :
    ⁅x, y⁆ = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      rw [lie_cast_rat, hab a ha b hb, cast_rat_zero]
    | zero => exact lie_zero _
    | add y z _ _ h1 h2 => rw [lie_add, h1, h2, add_zero]
    | smul c y _ h => rw [lie_smul, h, smul_zero]
  | zero => exact zero_lie _
  | add x z _ _ h1 h2 => rw [add_lie, h1, h2, add_zero]
  | smul c x _ h => rw [smul_lie, h, smul_zero]

def abelian_lie_subalgebra_1 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) : LieSubalgebra K (lie_bracket_space_1 L K) :=
  { extended_lie_submodule L K 𝔱 with
    lie_mem' := fun {x y} hx hy => by rw [bracket_eq_zero_of_centralizer L K 𝔱 hab x y hx hy]; exact (extended_lie_submodule L K 𝔱).zero_mem }

theorem is_lie_abelian_span (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) : IsLieAbelian (abelian_lie_subalgebra_1 L K 𝔱 hab) :=
  ⟨fun x y => by
    ext
    rw [LieSubalgebra.coe_bracket]
    exact bracket_eq_zero_of_centralizer L K 𝔱 hab x y x.2 y.2⟩

theorem lie_action_pow_coordinates (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (b : Fin n → ℚ) (hb : rational_lie_vector L K b ∈ abelian_lie_subalgebra_1 L K 𝔱 hab) (j : ℕ) (v : lie_bracket_space_1 L K) :
    ((LieModule.toEnd K (abelian_lie_subalgebra_1 L K 𝔱 hab) (lie_bracket_space_1 L K) ⟨rational_lie_vector L K b, hb⟩) ^ j) v =
      coordinate_linear_equiv L K (((ad L ℚ b).map (algebraMap ℚ K)) ^ j *ᵥ (coordinate_linear_equiv L K).symm v) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    show coordinate_linear_equiv L K (ad L K (cast_rat_vector K b) *ᵥ (((ad L ℚ b).map (algebraMap ℚ K)) ^ j *ᵥ (coordinate_linear_equiv L K).symm v)) = _
    rw [ad_cast_rat_vector, Matrix.mulVec_mulVec, ← pow_succ']

theorem is_cartan_of_semisimple_ad (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (hss : ∀ b ∈ 𝔱, Module.End.IsSemisimple (Matrix.toLinAlgEquiv' ((ad L ℚ b).map (algebraMap ℚ K)))) :
    (abelian_lie_subalgebra_1 L K 𝔱 hab).IsCartanSubalgebra := by
  have := is_lie_abelian_span L K 𝔱 hab
  apply LieAlgebra.is_cartan_of_zeroRootSubalgebra_eq
  refine le_antisymm ?_ (LieAlgebra.le_zeroRootSubalgebra K (lie_bracket_space_1 L K) (abelian_lie_subalgebra_1 L K 𝔱 hab))
  intro x hx
  rw [LieAlgebra.mem_zeroRootSubalgebra] at hx
  have h_loc_24000 : ∀ b ∈ 𝔱, ad L K ((coordinate_linear_equiv L K).symm x) *ᵥ cast_rat_vector K b = 0 := by
    intro b hb
    have h_mem_1670 : rational_lie_vector L K b ∈ abelian_lie_subalgebra_1 L K 𝔱 hab := Submodule.subset_span ⟨b, hb, rfl⟩
    obtain ⟨k, hk⟩ := hx ⟨rational_lie_vector L K b, h_mem_1670⟩
    rw [lie_action_pow_coordinates L K 𝔱 hab b h_mem_1670] at hk
    have hk' := (LinearEquiv.map_eq_zero_iff (coordinate_linear_equiv L K)).mp hk
    have h1 := mul_vec_eq_zero_of_pow_semisimple K _ (hss b hb) k _ hk'
    rw [← ad_cast_rat_vector] at h1
    rw [ad_mul_vec_antisymm_2, h1, neg_zero]
  have hx' := mem_span_of_centralizes L K 𝔱 hc _ h_loc_24000
  have h2 := Submodule.apply_mem_span_image_of_mem_span (coordinate_linear_equiv L K).toLinearMap hx'
  simp only [LinearEquiv.coe_coe, Set.image_image, LinearEquiv.apply_symm_apply] at h2
  exact h2

end h_arg_2015


section h_arg_11092
variable {n : ℕ} (L : IntegralLieBracket n)

theorem ad_single_one_1 (R : Type) [CommRing R] (i : Fin n) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  rw [ad_eq_sum_structure_matrices]
  simp [Pi.single_apply]

theorem ad_skew_killing (R : Type) [CommRing R] (x : Fin n → R) :
    (ad L R x)ᵀ * scaled_mul_mem_filtration L R = -(scaled_mul_mem_filtration L R * ad L R x) := by
  have hC : ∀ i, ∑ k, (ad L R x) k i • (L.c k).map (Int.cast : ℤ → R) =
      ad L R x * (L.c i).map (Int.cast : ℤ → R) - (L.c i).map (Int.cast : ℤ → R) * ad L R x := by
    intro i
    rw [← ad_single_one_1 L R i, ← ad_bracket_eq_commutator_1, ad_eq_sum_structure_matrices]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_single_one]
    rfl
  have hk : ∀ i j, scaled_mul_mem_filtration L R i j =
      ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := by
    intro i j
    simp only [scaled_mul_mem_filtration, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Int.cast_sum,
      Int.cast_mul]
  ext i j
  rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, hk]
  have e1 : ∑ k, (ad L R x) k i * ((L.c k).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace =
      ((ad L R x * (L.c i).map (Int.cast : ℤ → R) - (L.c i).map (Int.cast : ℤ → R) * ad L R x) *
        (L.c j).map (Int.cast : ℤ → R)).trace := by
    rw [← hC i, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have e2 : ∑ k, ((L.c i).map (Int.cast : ℤ → R) * (L.c k).map (Int.cast : ℤ → R)).trace * (ad L R x) k j =
      ((L.c i).map (Int.cast : ℤ → R) * (ad L R x * (L.c j).map (Int.cast : ℤ → R) -
        (L.c j).map (Int.cast : ℤ → R) * ad L R x)).trace := by
    rw [← hC j, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  rw [e1, e2]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  have hcyc : (ad L R x * ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R))).trace =
      ((L.c i).map (Int.cast : ℤ → R) * ((L.c j).map (Int.cast : ℤ → R) * ad L R x)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  linear_combination hcyc

theorem ad_skew_cartan_form (J : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hk : Aᵀ * scaled_mul_mem_filtration L ℝ = -(scaled_mul_mem_filtration L ℝ * A))
    (hcomm : A * ad L ℝ J = ad L ℝ J * A) :
    Aᵀ * (-(scaled_mul_mem_filtration L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) = -((-(scaled_mul_mem_filtration L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) * A) := by
  have hc : Commute A (ad L ℝ J) := hcomm
  have nor_101 : Commute A (1 + (2 : ℝ) • ad L ℝ J ^ 2) :=
    (Commute.one_right A).add_right ((hc.pow_right 2).smul_right 2)
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, hk, Matrix.neg_mul, Matrix.neg_mul, neg_neg, neg_neg, Matrix.mul_assoc,
    Matrix.mul_assoc, nor_101.eq]

theorem semisimple_ad_of_commuting_span (J : Fin n → ℝ) (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (𝔱 : Submodule ℚ (Fin n → ℚ))
    (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (hJt : J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (𝔱 : Set (Fin n → ℚ))))
    (K : Type) [Field K] [CharZero K] (b : Fin n → ℚ) (hb : b ∈ 𝔱) :
    Module.End.IsSemisimple (Matrix.toLinAlgEquiv' ((ad L ℚ b).map (algebraMap ℚ K))) := by
  apply semisimple_map_of_squarefree_minpoly _ _ K
  apply squarefree_minpoly_of_skew _ _ blo_104.2
  have hz : ad L ℝ (cast_rat_vector ℝ b) *ᵥ J = 0 := by
    clear blo_104
    induction hJt using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      have e : (fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) a = cast_rat_vector ℝ a := by funext i; simp [cast_rat_vector]
      rw [e, ad_rational_cast_apply, hab b hb a ha, cast_rat_vector_zero]
    | zero => exact Matrix.mulVec_zero _
    | add x y _ _ h1 h2 => rw [Matrix.mulVec_add, h1, h2, add_zero]
    | smul c x _ h => rw [Matrix.mulVec_smul, h, smul_zero]
  have hcomm : ad L ℝ (cast_rat_vector ℝ b) * ad L ℝ J = ad L ℝ J * ad L ℝ (cast_rat_vector ℝ b) := by
    have := ad_bracket_eq_commutator_1 L ℝ (cast_rat_vector ℝ b) J
    rw [hz] at this
    have h0 : ad L ℝ (0 : Fin n → ℝ) = 0 := by simp [ad_eq_sum_structure_matrices]
    rw [h0] at this
    exact (sub_eq_zero.mp this.symm)
  have := ad_skew_cartan_form L J _ (ad_skew_killing L ℝ _) hcomm
  rwa [ad_cast_rat_vector] at this

end h_arg_11092


section card_nonzero_weights_1
open LieModule LieAlgebra Module

variable {K : Type} [Field K] [CharZero K] {galois_double_theta_translate : Type} [LieRing galois_double_theta_translate] [LieAlgebra K galois_double_theta_translate] [LieAlgebra.IsKilling K galois_double_theta_translate]
  [FiniteDimensional K galois_double_theta_translate] (H : LieSubalgebra K galois_double_theta_translate) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H galois_double_theta_translate]

theorem finrank_eq_sum_weight_finrank :
    finrank K galois_double_theta_translate = ∑ χ : Weight K H galois_double_theta_translate, finrank K ((genWeightSpace galois_double_theta_translate χ : LieSubmodule K H galois_double_theta_translate) : Submodule K galois_double_theta_translate) := by
  classical
  have hint : DirectSum.IsInternal
      (fun χ : Weight K H galois_double_theta_translate => ((genWeightSpace galois_double_theta_translate χ : LieSubmodule K H galois_double_theta_translate) : Submodule K galois_double_theta_translate)) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace' K H galois_double_theta_translate), ?_⟩
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top', LieSubmodule.top_toSubmodule]
  let b := hint.collectedBasis
    (fun χ => Module.finBasis K ((genWeightSpace galois_double_theta_translate χ : LieSubmodule K H galois_double_theta_translate) : Submodule K galois_double_theta_translate))
  rw [Module.finrank_eq_card_basis b, Fintype.card_sigma]
  simp only [Fintype.card_fin]

theorem card_nonzero_weights_1 [Nontrivial H] :
    finrank K galois_double_theta_translate = finrank K H.toSubmodule + (Finset.univ.filter (fun χ : Weight K H galois_double_theta_translate => χ.IsNonZero)).card := by
  classical
  have h0 : genWeightSpace galois_double_theta_translate (0 : H → K) = H.toLieSubmodule := rootSpace_zero_eq K galois_double_theta_translate H
  haveI : Nontrivial (genWeightSpace galois_double_theta_translate (0 : H → K)) := by
    rw [h0]
    exact (inferInstance : Nontrivial H)
  rw [finrank_eq_sum_weight_finrank H, Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ (0 : Weight K H galois_double_theta_translate))]
  congr 1
  · show finrank K ((genWeightSpace galois_double_theta_translate (0 : H → K) : LieSubmodule K H galois_double_theta_translate) : Submodule K galois_double_theta_translate) = _
    rw [h0]
    rfl
  · have hs : (Finset.univ \ {(0 : Weight K H galois_double_theta_translate)}) = Finset.univ.filter (fun χ : Weight K H galois_double_theta_translate => χ.IsNonZero) := by
      ext χ
      simp [Weight.isNonZero_iff_ne_zero]
    rw [hs, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    have := LieAlgebra.IsKilling.finrank_rootSpace_eq_one χ (Finset.mem_filter.mp hχ).2
    exact this

end card_nonzero_weights_1


section h_arg_3421
open LieModule LieAlgebra Module LieAlgebra.IsKilling

variable {K : Type} [Field K] [CharZero K] {galois_double_theta_translate : Type} [LieRing galois_double_theta_translate] [LieAlgebra K galois_double_theta_translate] [LieAlgebra.IsKilling K galois_double_theta_translate]
  [FiniteDimensional K galois_double_theta_translate] (H : LieSubalgebra K galois_double_theta_translate) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H galois_double_theta_translate]

def theta_translate_weights : Finset (Weight K H galois_double_theta_translate) :=
  Finset.univ.filter (fun χ => χ.IsNonZero ∧
    Fintype.equivFin (Weight K H galois_double_theta_translate) χ < Fintype.equivFin (Weight K H galois_double_theta_translate) (-χ))

theorem neg_ne_self_of_nonzero_weight (χ : Weight K H galois_double_theta_translate) (h : χ.IsNonZero) : -χ ≠ χ := by
  intro e
  apply h
  have e2 := congrArg (fun w : Weight K H galois_double_theta_translate => (w : H → K)) e
  simp only [Weight.coe_neg] at e2
  show (χ : H → K) = 0
  funext x
  have hx := congrFun e2 x
  simp only [Pi.neg_apply] at hx
  have h2 : (2 : K) * χ x = 0 := by linear_combination -hx
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 two_ne_zero
  · exact h3

theorem theta_translate_weight_nonzero (χ : Weight K H galois_double_theta_translate) (h : χ ∈ theta_translate_weights H) : χ.IsNonZero := by
  simp only [theta_translate_weights, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.1

theorem weight_or_neg_mem (χ : Weight K H galois_double_theta_translate) (h : χ.IsNonZero) : χ ∈ theta_translate_weights H ∨ -χ ∈ theta_translate_weights H := by
  have eva_108 := neg_ne_self_of_nonzero_weight H χ h
  rcases lt_or_gt_of_ne (fun e => eva_108 ((Fintype.equivFin _).injective e).symm) with hl | hl
  · left
    simp only [theta_translate_weights, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h, hl⟩
  · right
    simp only [theta_translate_weights, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg]
    exact ⟨h.neg, hl⟩

theorem false_of_opposite_theta_weights (χ : Weight K H galois_double_theta_translate) (h1 : χ ∈ theta_translate_weights H) (h2 : -χ ∈ theta_translate_weights H) : False := by
  simp only [theta_translate_weights, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg] at h1 h2
  exact absurd (h1.2.trans h2.2) (lt_irrefl _)

theorem card_nonzero_weights :
    (Finset.univ.filter (fun χ : Weight K H galois_double_theta_translate => χ.IsNonZero)).card = 2 * (theta_translate_weights H).card := by
  classical
  have hu : Finset.univ.filter (fun χ : Weight K H galois_double_theta_translate => χ.IsNonZero) =
      theta_translate_weights H ∪ (theta_translate_weights H).image (fun χ => -χ) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · intro h
      rcases weight_or_neg_mem H χ h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨-χ, h', neg_neg χ⟩
    · rintro (h' | ⟨ψ, hψ, rfl⟩)
      · exact theta_translate_weight_nonzero H χ h'
      · exact (theta_translate_weight_nonzero H ψ hψ).neg
  have hd : Disjoint (theta_translate_weights H) ((theta_translate_weights H).image (fun χ => -χ)) := by
    rw [Finset.disjoint_left]
    intro χ h1 h2
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp h2
    exact false_of_opposite_theta_weights H ψ hψ h1
  rw [hu, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ neg_injective, two_mul]

theorem card_weights_eq_rank [Nontrivial H] (hn : finrank K galois_double_theta_translate = 3 * finrank K H.toSubmodule) :
    (theta_translate_weights H).card = finrank K H.toSubmodule := by
  have := card_nonzero_weights_1 H
  rw [card_nonzero_weights] at this
  omega

theorem top_le_span_weight_representatives :
    ⊤ ≤ Submodule.span K (Set.range (fun σ : theta_translate_weights H => Weight.toLinear K H galois_double_theta_translate (σ : Weight K H galois_double_theta_translate))) := by
  rw [← LieAlgebra.IsKilling.span_weight_isNonZero_eq_top (K := K) (L := galois_double_theta_translate) (H := H)]
  apply Submodule.span_le.mpr
  rintro _ ⟨χ, hχ, rfl⟩
  rcases weight_or_neg_mem H χ hχ with h | h
  · exact Submodule.subset_span ⟨⟨χ, h⟩, rfl⟩
  · have e : Weight.toLinear K H galois_double_theta_translate χ = -(Weight.toLinear K H galois_double_theta_translate (-χ)) := by
      ext x; simp
    rw [e]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨-χ, h⟩, rfl⟩)

theorem linear_independent_weight_representatives [Nontrivial H] (hn : finrank K galois_double_theta_translate = 3 * finrank K H.toSubmodule) :
    LinearIndependent K (fun σ : theta_translate_weights H => Weight.toLinear K H galois_double_theta_translate (σ : Weight K H galois_double_theta_translate)) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank (top_le_span_weight_representatives H)
  rw [Fintype.card_coe, card_weights_eq_rank H hn, Subspace.dual_finrank_eq]
  rfl

theorem weight_apply_of_distinct_indices [Nontrivial H] (hn : finrank K galois_double_theta_translate = 3 * finrank K H.toSubmodule) (σ τ : Weight K H galois_double_theta_translate)
    (hσ : σ ∈ theta_translate_weights H) (hτ : τ ∈ theta_translate_weights H) (eva_108 : σ ≠ τ) (ε : K) (hε : ε = 1 ∨ ε = -1)
    (γ : Weight K H galois_double_theta_translate) : (γ : H → K) ≠ ε • (σ : H → K) + τ := by
  classical
  intro hγ
  have hcard : Fintype.card (theta_translate_weights H) = finrank K (Module.Dual K H) := by
    rw [Fintype.card_coe, card_weights_eq_rank H hn, Subspace.dual_finrank_eq]
    rfl
  have : Nonempty (theta_translate_weights H) := ⟨⟨σ, hσ⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank (linear_independent_weight_representatives H hn) hcard
  have hb : ∀ κ, b κ = Weight.toLinear K H galois_double_theta_translate (κ : Weight K H galois_double_theta_translate) := fun κ => by
    simp [b]
  have hστ : (⟨σ, hσ⟩ : theta_translate_weights H) ≠ ⟨τ, hτ⟩ := fun e => eva_108 (congrArg Subtype.val e)
  have key : ∀ (ρ : theta_translate_weights H) (δ : K), (γ : H → K) = δ • ((ρ : Weight K H galois_double_theta_translate) : H → K) → False := by
    intro ρ δ hρ
    have hrel : δ • b ρ = ε • b ⟨σ, hσ⟩ + b ⟨τ, hτ⟩ := by
      rw [hb, hb, hb]
      ext x
      have := congrFun (hρ.symm.trans hγ) x
      simpa using this
    have h1 := congrArg (fun y => b.repr y ⟨τ, hτ⟩) hrel
    have h2 := congrArg (fun y => b.repr y ⟨σ, hσ⟩) hrel
    simp only [map_add, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply,
      smul_eq_mul] at h1 h2
    by_cases h_loc_23429 : ρ = ⟨τ, hτ⟩
    · subst h_loc_23429
      simp only [hστ, Ne.symm hστ, if_true, if_false, mul_zero, mul_one, add_zero] at h2
      rcases hε with rfl | rfl
      · exact one_ne_zero h2.symm
      · exact neg_ne_zero.mpr one_ne_zero h2.symm
    · simp only [h_loc_23429, hστ, if_true, if_false, mul_zero, zero_add] at h1
      exact one_ne_zero h1.symm
  by_cases hz : γ.IsNonZero
  · rcases weight_or_neg_mem H γ hz with h | h
    · exact key ⟨γ, h⟩ 1 (by simp)
    · exact key ⟨-γ, h⟩ (-1) (by ext x; simp)
  · have h0 : ε • (σ : H → K) + τ = 0 := by rw [← hγ]; exact not_not.mp hz
    rcases hε with rfl | rfl
    · apply false_of_opposite_theta_weights H σ hσ
      have e : τ = -σ := Weight.ext fun x => by
        have := congrFun h0 x
        simp only [Pi.add_apply, Pi.smul_apply, one_smul, Pi.zero_apply] at this
        simp only [Weight.coe_neg, Pi.neg_apply]
        linear_combination this
      rw [← e]
      exact hτ
    · apply eva_108
      exact Weight.ext fun x => by
        have := congrFun h0 x
        simp only [Pi.add_apply, Pi.smul_apply, neg_smul, one_smul, Pi.neg_apply, Pi.zero_apply] at this
        linear_combination -this

theorem weight_coroot_eq_zero_of_ne [Nontrivial H] (hn : finrank K galois_double_theta_translate = 3 * finrank K H.toSubmodule) (σ τ : Weight K H galois_double_theta_translate)
    (hσ : σ ∈ theta_translate_weights H) (hτ : τ ∈ theta_translate_weights H) (eva_108 : σ ≠ τ) : τ (coroot σ) = 0 := by
  classical
  have h_le_6533 : (σ : H → K) ≠ 0 := theta_translate_weight_nonzero H σ hσ
  have h_ne_zero_89 : (-(σ : H → K)) ≠ 0 := neg_ne_zero.mpr h_le_6533
  have htop : chainTopCoeff (σ : H → K) τ = 0 := by
    have h1 := chainTopCoeff_add_one (σ : H → K) τ h_le_6533
    have h2 : genWeightSpace galois_double_theta_translate ((1 : ℕ) • (σ : H → K) + (τ : H → K)) = ⊥ := by
      by_contra hne'
      exact weight_apply_of_distinct_indices H hn σ τ hσ hτ eva_108 1 (Or.inl rfl) ⟨_, hne'⟩ (by ext x; simp)
    have h3 : Nat.find (eventually_genWeightSpace_smul_add_eq_bot galois_double_theta_translate (σ : H → K) τ h_le_6533).exists ≤ 1 :=
      Nat.find_le h2
    omega
  have hbot : chainBotCoeff (σ : H → K) τ = 0 := by
    have h1 := chainTopCoeff_add_one (-(σ : H → K)) τ h_ne_zero_89
    have h2 : genWeightSpace galois_double_theta_translate ((1 : ℕ) • (-(σ : H → K)) + (τ : H → K)) = ⊥ := by
      by_contra hne'
      exact weight_apply_of_distinct_indices H hn σ τ hσ hτ eva_108 (-1) (Or.inr rfl) ⟨_, hne'⟩ (by ext x; simp)
    have h3 : Nat.find (eventually_genWeightSpace_smul_add_eq_bot galois_double_theta_translate (-(σ : H → K)) τ h_ne_zero_89).exists ≤ 1 :=
      Nat.find_le h2
    show chainTopCoeff (-(σ : H → K)) τ = 0
    omega
  have hlen := chainTopCoeff_add_chainBotCoeff σ τ
  rw [htop, hbot] at hlen
  rw [apply_coroot_eq_cast', ← hlen, htop]
  simp

end h_arg_3421


section h_arg_1993
open LieModule LieAlgebra Module LieAlgebra.IsKilling

theorem block_basis_bracket_relations {K galois_double_theta_translate : Type} [Field K] [CharZero K] [LieRing galois_double_theta_translate] [LieAlgebra K galois_double_theta_translate] {r : ℕ}
    (e : Fin r × Fin 3 → galois_double_theta_translate)
    (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i)
    (h0 : ∀ σ, e (σ, 0) ≠ 0) (h2 : ∀ σ, e (σ, 2) ≠ 0) : LinearIndependent K e := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ∀ (τ : Fin r) (v : Fin r × Fin 3 → K), ⁅e (τ, 1), ∑ i, v i • e i⁆ =
      ∑ i, (v i * (if τ = i.1 then 1 - ((i.2 : ℕ) : K) else 0)) • e i := by
    intro τ v
    rw [lie_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lie_smul, ht, smul_smul]
  have hA : ∀ (τ : Fin r) (v : Fin r × Fin 3 → K), ⁅e (τ, 1), ∑ i, v i • e i⁆ =
      v (τ, 0) • e (τ, 0) - v (τ, 2) • e (τ, 2) := by
    intro τ v
    rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single τ]
    · simp only [Fin.sum_univ_three, if_true]
      simp
      module
    · intro σ _ hσ
      simp [Ne.symm hσ]
    · simp
  have e1 : ∀ τ, c (τ, 0) • e (τ, 0) - c (τ, 2) • e (τ, 2) = 0 := fun τ => by rw [← hA, hc, lie_zero]
  have e2 : ∀ τ, c (τ, 0) • e (τ, 0) + c (τ, 2) • e (τ, 2) = 0 := by
    intro τ
    have h := hA τ (fun i => c i * (if τ = i.1 then 1 - ((i.2 : ℕ) : K) else 0))
    rw [← hsum, hc, lie_zero, lie_zero] at h
    simp at h
    calc c (τ, 0) • e (τ, 0) + c (τ, 2) • e (τ, 2) =
        c (τ, 0) • e (τ, 0) - (c (τ, 2) * (1 - 2)) • e (τ, 2) := by module
      _ = 0 := h.symm
  have hc0 : ∀ τ, c (τ, 0) = 0 := by
    intro τ
    have h3 : (2 : K) • (c (τ, 0) • e (τ, 0)) = 0 := by
      rw [two_smul]
      calc c (τ, 0) • e (τ, 0) + c (τ, 0) • e (τ, 0) =
          (c (τ, 0) • e (τ, 0) - c (τ, 2) • e (τ, 2)) + (c (τ, 0) • e (τ, 0) + c (τ, 2) • e (τ, 2)) := by abel
        _ = 0 := by rw [e1, e2, add_zero]
    rcases smul_eq_zero.mp h3 with h | h
    · exact absurd h two_ne_zero
    · exact (smul_eq_zero.mp h).resolve_right (h0 τ)
  have nor_101 : ∀ τ, c (τ, 2) = 0 := by
    intro τ
    have h := e1 τ
    rw [hc0 τ, zero_smul, zero_sub, neg_eq_zero] at h
    exact (smul_eq_zero.mp h).resolve_right (h2 τ)
  have hc1 : ∀ τ, c (τ, 1) = 0 := by
    intro τ
    have h := congrArg (fun y => ⁅y, e (τ, 0)⁆) hc
    simp only [sum_lie, zero_lie, smul_lie] at h
    rw [Fintype.sum_prod_type, Finset.sum_eq_single τ] at h
    · simp only [Fin.sum_univ_three, hc0, nor_101, zero_smul, zero_add, add_zero] at h
      rw [ht] at h
      simp at h
      exact h.resolve_right (h0 τ)
    · intro σ _ hσ
      simp only [Fin.sum_univ_three, hc0, nor_101, zero_smul, zero_add, add_zero]
      rw [ht]
      simp [hσ]
    · simp
  intro i
  obtain ⟨τ, k⟩ := i
  fin_cases k
  · exact hc0 τ
  · exact hc1 τ
  · exact nor_101 τ

variable {K : Type} [Field K] [CharZero K] {galois_double_theta_translate : Type} [LieRing galois_double_theta_translate] [LieAlgebra K galois_double_theta_translate] [LieAlgebra.IsKilling K galois_double_theta_translate]
  [FiniteDimensional K galois_double_theta_translate] (H : LieSubalgebra K galois_double_theta_translate) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H galois_double_theta_translate]

theorem exists_root_block_basis [Nontrivial H] (hn : finrank K galois_double_theta_translate = 3 * finrank K H.toSubmodule)
    (hab : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) :
    ∃ (e : Module.Basis (Fin (finrank K H.toSubmodule) × Fin 3) K galois_double_theta_translate) (α : Fin (finrank K H.toSubmodule) → H → K),
      (∀ σ, e (σ, 1) ∈ H) ∧
      (∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i) ∧
      (∀ σ (h : H), ⁅(h : galois_double_theta_translate), e (σ, 0)⁆ = α σ h • e (σ, 0) ∧ ⁅(h : galois_double_theta_translate), e (σ, 2)⁆ = -(α σ h) • e (σ, 2)) ∧
      (∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) := by
  classical
  have hcard := card_weights_eq_rank H hn
  let eqv : Fin (finrank K H.toSubmodule) ≃ theta_translate_weights H :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let α : Fin (finrank K H.toSubmodule) → Weight K H galois_double_theta_translate := fun σ => (eqv σ : Weight K H galois_double_theta_translate)
  have h_loc_1049 : ∀ σ, α σ ∈ theta_translate_weights H := fun σ => (eqv σ).2
  have h_inj_129 : Function.Injective α := fun a b h => eqv.injective (Subtype.ext h)
  choose hT x0 deformed_anticommutator exists_bounded_automorphy_factor_1 h_le_1704 h_mem_2521 using fun σ => exists_isSl2Triple_of_weight_isNonZero (theta_translate_weight_nonzero H _ (h_loc_1049 σ))
  have hx0 : ∀ σ, x0 σ ∈ rootSpace H (α σ) ∧ x0 σ ≠ 0 := fun σ => ⟨h_le_1704 σ, (exists_bounded_automorphy_factor_1 σ).e_ne_zero⟩
  have hx2 : ∀ σ, deformed_anticommutator σ ∈ rootSpace H (-(α σ)) ∧ deformed_anticommutator σ ≠ 0 := fun σ => ⟨h_mem_2521 σ, (exists_bounded_automorphy_factor_1 σ).f_ne_zero⟩
  let hh : Fin (finrank K H.toSubmodule) → galois_double_theta_translate := fun σ => (2⁻¹ : K) • ((coroot (α σ) : H) : galois_double_theta_translate)
  have finite_place_matrix_height : ∀ σ, hh σ ∈ H := fun σ => H.smul_mem _ (coroot (α σ)).2
  have h_loc_7251 : ∀ σ τ, (α τ) (coroot (α σ)) = if σ = τ then 2 else 0 := by
    intro σ τ
    split_ifs with h
    · subst h
      exact root_apply_coroot (theta_translate_weight_nonzero H _ (h_loc_1049 σ))
    · exact weight_coroot_eq_zero_of_ne H hn _ _ (h_loc_1049 σ) (h_loc_1049 τ) (fun e => h (h_inj_129 e))
  have hact : ∀ σ (x : galois_double_theta_translate) (χ : H → K), x ∈ rootSpace H χ → ⁅hh σ, x⁆ = ((2⁻¹ : K) * χ (coroot (α σ))) • x := by
    intro σ x χ hx
    have := lie_eq_smul_of_mem_rootSpace hx (coroot (α σ))
    rw [LieSubalgebra.coe_bracket_of_module] at this
    show ⁅(2⁻¹ : K) • ((coroot (α σ) : H) : galois_double_theta_translate), x⁆ = _
    rw [smul_lie, this, smul_smul]
  let e : Fin (finrank K H.toSubmodule) × Fin 3 → galois_double_theta_translate := fun i => ![x0 i.1, hh i.1, deformed_anticommutator i.1] i.2
  have ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i := by
    intro σ i
    obtain ⟨τ, k⟩ := i
    fin_cases k
    · show ⁅hh σ, x0 τ⁆ = _
      rw [hact σ _ _ (hx0 τ).1, h_loc_7251]
      by_cases h : σ = τ <;> simp [h, e]
    · show ⁅hh σ, hh τ⁆ = _
      rw [hab _ (finite_place_matrix_height σ) _ (finite_place_matrix_height τ)]
      simp
    · show ⁅hh σ, deformed_anticommutator τ⁆ = _
      rw [hact σ _ _ (hx2 τ).1, Pi.neg_apply, h_loc_7251]
      by_cases h : σ = τ
      · simp [h, e]
        norm_num
      · simp [h, e]
  have hli : LinearIndependent K e := block_basis_bracket_relations e ht (fun σ => (hx0 σ).2) (fun σ => (hx2 σ).2)
  have hc : Fintype.card (Fin (finrank K H.toSubmodule) × Fin 3) = finrank K galois_double_theta_translate := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hn, mul_comm]
  have : Nonempty (Fin (finrank K H.toSubmodule) × Fin 3) := ⟨(⟨0, Module.finrank_pos⟩, 0)⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hc, fun σ => α σ, ?_, ?_, ?_, ?_⟩
  · intro σ
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact finite_place_matrix_height σ
  · intro σ i
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact ht σ i
  · intro σ h
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    refine ⟨?_, ?_⟩
    · have := lie_eq_smul_of_mem_rootSpace (hx0 σ).1 h
      rw [LieSubalgebra.coe_bracket_of_module] at this
      exact this
    · have := lie_eq_smul_of_mem_rootSpace (hx2 σ).1 h
      rw [LieSubalgebra.coe_bracket_of_module, Pi.neg_apply] at this
      exact this
  · intro σ
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    show ⁅x0 σ, deformed_anticommutator σ⁆ = (2 : K) • hh σ
    rw [(exists_bounded_automorphy_factor_1 σ).lie_e_f, (exists_bounded_automorphy_factor_1 σ).h_eq_coroot (theta_translate_weight_nonzero H _ (h_loc_1049 σ)) (h_le_1704 σ) (h_mem_2521 σ)]
    simp only [hh, smul_smul]
    norm_num

end h_arg_1993


section h_arg_9087
open LieModule LieAlgebra Module

theorem is_alg_closed_algebraic_numbers : IsAlgClosed (algebraicClosure ℚ ℂ) := IsAlgClosure.isAlgClosed ℚ

variable {n : ℕ} (L : IntegralLieBracket n) (K : Type) [Field K] [CharZero K]

theorem cast_rat_sum_smul {ι : Type} (s : Finset ι) (c : ι → ℚ) (v : ι → Fin n → ℚ) :
    cast_rat_vector K (∑ j ∈ s, c j • v j) = ∑ j ∈ s, algebraMap ℚ K (c j) • cast_rat_vector K (v j) := by
  funext i
  simp [cast_rat_vector, map_sum, map_mul, Finset.sum_apply]

theorem finrank_lie_span_base_change (𝔱 : Submodule ℚ (Fin n → ℚ)) (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) :
    finrank K (abelian_lie_subalgebra_1 L K 𝔱 hab).toSubmodule = finrank ℚ 𝔱 := by
  let b := Module.finBasis ℚ 𝔱
  have hli : LinearIndependent K (fun j => rational_lie_vector L K (b j : Fin n → ℚ)) := by
    have h1 := linear_independent_cast_rat K (fun j => (b j : Fin n → ℚ))
      (b.linearIndependent.map' 𝔱.subtype (Submodule.ker_subtype _))
    exact h1.map' (coordinate_linear_equiv L K).toLinearMap (LinearEquiv.ker _)
  have hlo_136 : Submodule.span K (Set.range fun j => rational_lie_vector L K (b j : Fin n → ℚ)) = extended_lie_submodule L K 𝔱 := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨b j, (b j).2, rfl⟩
    · rw [extended_lie_submodule, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hs := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hs
      have e : rational_lie_vector L K x = ∑ j, algebraMap ℚ K (b.repr ⟨x, hx⟩ j) • rational_lie_vector L K (b j : Fin n → ℚ) := by
        show coordinate_linear_equiv L K (cast_rat_vector K x) = _
        conv_lhs => rw [← hs]
        rw [cast_rat_sum_smul, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        rfl
      rw [e]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  show finrank K (extended_lie_submodule L K 𝔱) = _
  rw [← hlo_136, finrank_span_eq_card hli, Fintype.card_fin]

theorem algebraic_block_basis_data (D : IsHypersurfacePresentation) (𝔱 : RootCorootAxioms D.n) (h : One D 𝔱) (hpos : 0 < finrank ℚ 𝔱) :
    ∃ (r : ℕ) (e : Module.Basis (Fin r × Fin 3) (algebraicClosure ℚ ℂ) (lie_bracket_space_1 D.L (algebraicClosure ℚ ℂ)))
      (α : Fin r → lie_bracket_space_1 D.L (algebraicClosure ℚ ℂ) → algebraicClosure ℚ ℂ), r = finrank ℚ 𝔱 ∧
      (∀ σ, e (σ, 1) ∈ extended_lie_submodule D.L (algebraicClosure ℚ ℂ) 𝔱) ∧
      (∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : algebraicClosure ℚ ℂ) else 0) • e i) ∧
      (∀ σ (x : lie_bracket_space_1 D.L (algebraicClosure ℚ ℂ)), x ∈ extended_lie_submodule D.L (algebraicClosure ℚ ℂ) 𝔱 →
        ⁅x, e (σ, 0)⁆ = α σ x • e (σ, 0) ∧ ⁅x, e (σ, 2)⁆ = -(α σ x) • e (σ, 2)) ∧
      (∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : algebraicClosure ℚ ℂ) • e (σ, 1)) := by
  classical
  have hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := h.1.2.1
  have hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a ha => (hc a).mp ha
  have hJt : D.y₀ ∈ Submodule.span ℝ ((fun (x : Fin D.n → ℚ) (i : Fin D.n) => (x i : ℝ)) '' (𝔱 : Set (Fin D.n → ℚ))) :=
    h.1.1.2.2
  have := is_alg_closed_algebraic_numbers
  have := is_killing_of_integral_structure D.L (algebraicClosure ℚ ℂ) D.mem
  have := is_cartan_of_semisimple_ad D.L (algebraicClosure ℚ ℂ) 𝔱 hab hc
    (fun b hb => semisimple_ad_of_commuting_span D.L D.y₀ D.mem 𝔱 hab hJt (algebraicClosure ℚ ℂ) b hb)
  have hfH := finrank_lie_span_base_change D.L (algebraicClosure ℚ ℂ) 𝔱 hab
  have hnt : Nontrivial (abelian_lie_subalgebra_1 D.L (algebraicClosure ℚ ℂ) 𝔱 hab) :=
    Module.nontrivial_of_finrank_pos (R := algebraicClosure ℚ ℂ) (by
      show 0 < finrank (algebraicClosure ℚ ℂ) (abelian_lie_subalgebra_1 D.L (algebraicClosure ℚ ℂ) 𝔱 hab).toSubmodule
      rw [hfH]; exact hpos)
  have hn3 : D.n = 3 * finrank ℚ 𝔱 := by
    have h3 := h.2.2.2.1
    rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at h3
    exact h3
  have hn : finrank (algebraicClosure ℚ ℂ) (lie_bracket_space_1 D.L (algebraicClosure ℚ ℂ)) =
      3 * finrank (algebraicClosure ℚ ℂ) (abelian_lie_subalgebra_1 D.L (algebraicClosure ℚ ℂ) 𝔱 hab).toSubmodule := by
    rw [hfH, ← hn3]
    exact Module.finrank_fin_fun (algebraicClosure ℚ ℂ)
  obtain ⟨e, α, h1, h2, h3, h4⟩ := exists_root_block_basis (abelian_lie_subalgebra_1 D.L (algebraicClosure ℚ ℂ) 𝔱 hab) hn
    (fun x hx y hy => bracket_eq_zero_of_centralizer D.L (algebraicClosure ℚ ℂ) 𝔱 hab x y hx hy)
  refine ⟨_, e, fun σ x => if hx : x ∈ abelian_lie_subalgebra_1 D.L (algebraicClosure ℚ ℂ) 𝔱 hab then α σ ⟨x, hx⟩ else 0,
    hfH, h1, h2, ?_, h4⟩
  intro σ x hx
  have hxH : x ∈ abelian_lie_subalgebra_1 D.L (algebraicClosure ℚ ℂ) 𝔱 hab := hx
  simp only [dif_pos hxH]
  exact h3 σ ⟨x, hxH⟩

end h_arg_9087

section h_arg_28
open Module
variable {K : Type} [Field K] [CharZero K] {galois_double_theta_translate : Type} [LieRing galois_double_theta_translate] [LieAlgebra K galois_double_theta_translate] {r : ℕ}

abbrev block_coordinate (K : Type) [Field K] {r : ℕ} (σ : Fin r) (i : Fin r × Fin 3) : K :=
  if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0

theorem fin_three_cases_1 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

theorem fin_three_val_two : ((2 : Fin 3) : ℕ) = 2 := rfl

theorem eq_fst_of_block_coordinate_ne_zero {σ : Fin r} {i : Fin r × Fin 3} (h : block_coordinate K σ i ≠ 0) : σ = i.1 := by
  unfold block_coordinate at h
  split_ifs at h with h'
  · exact h'
  · exact absurd rfl h

theorem one_sub_fin_cast_ne_zero (a : Fin 3) (ha : a ≠ 1) : (1 : K) - ((a : ℕ) : K) ≠ 0 := by
  rcases fin_three_cases_1 a with rfl | rfl | rfl
  · simp
  · exact absurd rfl ha
  · rw [fin_three_val_two]; norm_num

theorem eq_first_of_block_coordinate_one (s : Fin r) (i : Fin r × Fin 3) (h : block_coordinate K s i = 1) : i = (s, 0) := by
  obtain ⟨t, k⟩ := i
  unfold block_coordinate at h
  split_ifs at h with hst
  · subst hst
    rcases fin_three_cases_1 k with rfl | rfl | rfl
    · rfl
    · simp at h
    · rw [fin_three_val_two] at h; norm_num at h
  · norm_num at h

theorem eq_last_of_block_coordinate_neg_one (s : Fin r) (i : Fin r × Fin 3) (h : block_coordinate K s i = -1) : i = (s, 2) := by
  obtain ⟨t, k⟩ := i
  unfold block_coordinate at h
  split_ifs at h with hst
  · subst hst
    rcases fin_three_cases_1 k with rfl | rfl | rfl
    · simp at h; norm_num at h
    · simp at h
    · rfl
  · norm_num at h

theorem weight_eq_of_repr_ne_zero (e : Basis (Fin r × Fin 3) K galois_double_theta_translate) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = block_coordinate K σ i • e i)
    (v : galois_double_theta_translate) (l : Fin r → K) (wed_100 : ∀ σ, ⁅e (σ, 1), v⁆ = l σ • v) (i : Fin r × Fin 3) (hi : e.repr v i ≠ 0)
    (σ : Fin r) : block_coordinate K σ i = l σ := by
  have h1 : ⁅e (σ, 1), v⁆ = ∑ j, (e.repr v j * block_coordinate K σ j) • e j := by
    conv_lhs => rw [← e.sum_repr v]
    rw [lie_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lie_smul, ht, smul_smul]
  have h2 := congrArg (fun w => e.repr w i) (wed_100 σ)
  simp only [h1, Basis.repr_sum_self, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
  have h3 : (block_coordinate K σ i - l σ) * e.repr v i = 0 := by linear_combination h2
  rcases mul_eq_zero.mp h3 with h | h
  · linear_combination h
  · exact absurd h hi

theorem lie_equivariant_endomorphism_action (e : Basis (Fin r × Fin 3) K galois_double_theta_translate) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = block_coordinate K σ i • e i)
    (h_ne_143 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1))
    (w : galois_double_theta_translate →ₗ[K] galois_double_theta_translate) (hw : ∀ x y : galois_double_theta_translate, w ⁅x, y⁆ = ⁅x, w y⁆) (s : Fin r) :
    ∀ k, w (e (s, k)) = e.repr (w (e (s, 0))) (s, 0) • e (s, k) := by
  have bounded_field_representation_one : ∀ (k : Fin 3) (c : K), block_coordinate K s (s, k) = c → (∀ i, block_coordinate K s i = c → i = (s, k)) →
      w (e (s, k)) = e.repr (w (e (s, k))) (s, k) • e (s, k) := by
    intro k c hc huniq
    have wed_100 : ∀ σ, ⁅e (σ, 1), w (e (s, k))⁆ = block_coordinate K σ (s, k) • w (e (s, k)) := by
      intro σ; rw [← hw, ht, map_smul]
    have hz : ∀ i, i ≠ (s, k) → e.repr (w (e (s, k))) i = 0 := by
      intro i hi
      by_contra eva_108
      exact hi (huniq i ((weight_eq_of_repr_ne_zero e ht _ _ wed_100 i eva_108 s).trans hc))
    conv_lhs => rw [← e.sum_repr (w (e (s, k)))]
    rw [Finset.sum_eq_single (s, k) (fun i _ hi => by rw [hz i hi, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)]
  have h0 := bounded_field_representation_one 0 1 (by simp [block_coordinate]) (fun i hi => eq_first_of_block_coordinate_one s i hi)
  have h2 := bounded_field_representation_one 2 (-1) (by simp only [block_coordinate]; rw [fin_three_val_two]; norm_num)
    (fun i hi => eq_last_of_block_coordinate_neg_one s i hi)
  set a := e.repr (w (e (s, 0))) (s, 0)
  set b := e.repr (w (e (s, 2))) (s, 2)
  have eva_108 : e (s, 1) ≠ 0 := e.ne_zero _
  have hb : w (e (s, 1)) = b • e (s, 1) := by
    have h5 := hw (e (s, 0)) (e (s, 2))
    rw [h_ne_143, h2, lie_smul, h_ne_143, map_smul, smul_comm b (2 : K)] at h5
    exact smul_right_injective galois_double_theta_translate (two_ne_zero) h5
  have hab : a = b := by
    have h1 := hw (e (s, 2)) (e (s, 0))
    have hl : ⁅e (s, 2), e (s, 0)⁆ = -((2 : K) • e (s, 1)) := by rw [← lie_skew, h_ne_143]
    rw [hl, h0, lie_smul, hl, map_neg, map_smul, hb, smul_neg, smul_smul, smul_smul, neg_inj] at h1
    have abv_100 := smul_left_injective K eva_108 h1
    linear_combination (-(1 : K) / 2) * abv_100
  intro k
  rcases fin_three_cases_1 k with rfl | rfl | rfl
  · exact h0
  · rw [hb, hab]
  · rw [h2, hab]

theorem exists_bracket_smul_block (e : Basis (Fin r × Fin 3) K galois_double_theta_translate) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = block_coordinate K σ i • e i)
    (h_ne_143 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s : Fin r) (a b : Fin 3) :
    ∃ (c : K) (m : Fin 3), ⁅e (s, a), e (s, b)⁆ = c • e (s, m) := by
  rcases fin_three_cases_1 a with rfl | rfl | rfl <;> rcases fin_three_cases_1 b with rfl | rfl | rfl
  · exact ⟨0, 0, by simp⟩
  · exact ⟨-1, 0, by rw [← lie_skew, ht]; simp [block_coordinate]⟩
  · exact ⟨2, 1, h_ne_143 s⟩
  · exact ⟨1, 0, by rw [ht]; simp [block_coordinate]⟩
  · exact ⟨0, 1, by simp⟩
  · exact ⟨-1, 2, by rw [ht]; simp only [block_coordinate]; rw [fin_three_val_two]; norm_num⟩
  · exact ⟨-2, 1, by rw [← lie_skew, h_ne_143, neg_smul]⟩
  · exact ⟨1, 2, by rw [← lie_skew, ht]; simp only [block_coordinate]; rw [fin_three_val_two]; norm_num⟩
  · exact ⟨0, 2, by simp⟩

theorem lie_eq_zero_of_distinct_blocks (e : Basis (Fin r × Fin 3) K galois_double_theta_translate) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = block_coordinate K σ i • e i)
    (s t : Fin r) (hst : s ≠ t) (a b : Fin 3) : ⁅e (s, a), e (t, b)⁆ = 0 := by
  by_cases ha : a = 1
  · subst ha; rw [ht]; simp [block_coordinate, hst]
  by_cases hb : b = 1
  · subst hb; rw [← lie_skew, ht]; simp [block_coordinate, Ne.symm hst]
  have wed_100 : ∀ σ, ⁅e (σ, 1), ⁅e (s, a), e (t, b)⁆⁆ =
      (block_coordinate K σ (s, a) + block_coordinate K σ (t, b)) • ⁅e (s, a), e (t, b)⁆ := by
    intro σ
    rw [leibniz_lie, ht, ht, smul_lie, lie_smul, add_smul]
  apply e.repr.injective
  ext i
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_contra hi
  have j := weight_eq_of_repr_ne_zero e ht _ _ wed_100 i hi
  have h1 : block_coordinate K s i ≠ 0 := by
    rw [j s]; simp only [block_coordinate, if_neg hst, add_zero]; exact one_sub_fin_cast_ne_zero a ha
  have h2 : block_coordinate K t i ≠ 0 := by
    rw [j t]; simp only [block_coordinate, if_neg (Ne.symm hst), zero_add]; exact one_sub_fin_cast_ne_zero b hb
  exact hst ((eq_fst_of_block_coordinate_ne_zero h1).trans (eq_fst_of_block_coordinate_ne_zero h2).symm)

def basis_block_operator (e : Basis (Fin r × Fin 3) K galois_double_theta_translate) (s : Fin r) : galois_double_theta_translate →ₗ[K] galois_double_theta_translate :=
  e.constr K (fun i => if i.1 = s then e i else 0)

theorem block_projection_basis (e : Basis (Fin r × Fin 3) K galois_double_theta_translate) (s : Fin r) (i : Fin r × Fin 3) :
    basis_block_operator e s (e i) = if i.1 = s then e i else 0 := by
  rw [basis_block_operator, Basis.constr_basis]

theorem block_projection_lie (e : Basis (Fin r × Fin 3) K galois_double_theta_translate) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = block_coordinate K σ i • e i)
    (h_ne_143 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s : Fin r) (x y : galois_double_theta_translate) :
    basis_block_operator e s ⁅x, y⁆ = ⁅x, basis_block_operator e s y⁆ := by
  have hb : ∀ i j, basis_block_operator e s ⁅e i, e j⁆ = ⁅e i, basis_block_operator e s (e j)⁆ := by
    rintro ⟨t, a⟩ ⟨t', b⟩
    rw [block_projection_basis]
    by_cases h_loc_16547 : t = t'
    · subst h_loc_16547
      obtain ⟨c, m, commute_adjoin_of_commute_pow⟩ := exists_bracket_smul_block e ht h_ne_143 t a b
      rw [commute_adjoin_of_commute_pow, map_smul, block_projection_basis]
      by_cases polynomial_criterion_of_level_bounds : t = s
      · subst polynomial_criterion_of_level_bounds; simp [commute_adjoin_of_commute_pow]
      · simp [polynomial_criterion_of_level_bounds]
    · rw [lie_eq_zero_of_distinct_blocks e ht t t' h_loc_16547 a b, map_zero]
      split_ifs <;> simp [lie_eq_zero_of_distinct_blocks e ht t t' h_loc_16547 a b]
  rw [← e.sum_repr x, ← e.sum_repr y]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, hb]

end h_arg_28

section h_arg_13555
open Module
variable {n : ℕ} (L : IntegralLieBracket n) (K : Type) [Field K] [CharZero K]

theorem map_ad_2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Fin n → R) :
    (ad L R x).map f = ad L S (fun i => f (x i)) := by
  ext a b
  simp [ad_eq_sum_structure_matrices, Matrix.sum_apply, Matrix.map_apply, map_sum, map_mul]

def rational_matrix_subspace : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) where
  carrier := {W | ∀ i, W * (L.c i).map (Int.cast : ℤ → ℚ) = (L.c i).map (Int.cast : ℤ → ℚ) * W}
  add_mem' {a b} ha hb i := by
    simp only [Set.mem_setOf_eq] at ha hb
    rw [add_mul, mul_add, ha i, hb i]
  zero_mem' i := by simp
  smul_mem' c W hW i := by
    simp only [Set.mem_setOf_eq] at hW
    rw [smul_mul_assoc, mul_smul_comm, hW i]

theorem commutes_iff_commutes_basis (W : Matrix (Fin n) (Fin n) ℚ) :
    W ∈ rational_matrix_subspace L ↔ ∀ i, W * (L.c i).map (Int.cast : ℤ → ℚ) = (L.c i).map (Int.cast : ℤ → ℚ) * W := Iff.rfl

theorem commute_ad_of_commute_generators {R : Type} [CommRing R] (P : Matrix (Fin n) (Fin n) R)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → R) = (L.c i).map (Int.cast : ℤ → R) * P) (x : Fin n → R) :
    P * ad L R x = ad L R x * P := by
  rw [ad_eq_sum_structure_matrices, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, hP i]

theorem structure_matrix_eq_map_rat (i : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) = ((L.c i).map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ K) := by
  ext a b; simp

theorem commute_structure_matrix_base_change (W : Matrix (Fin n) (Fin n) ℚ) (hW : W ∈ rational_matrix_subspace L) (i : Fin n) :
    W.map (algebraMap ℚ K) * (L.c i).map (Int.cast : ℤ → K) =
      (L.c i).map (Int.cast : ℤ → K) * W.map (algebraMap ℚ K) := by
  rw [structure_matrix_eq_map_rat L K, ← Matrix.map_mul, ← Matrix.map_mul, (commutes_iff_commutes_basis L W).mp hW i]

def matrix_lie_endomorphism (P : Matrix (Fin n) (Fin n) K) : lie_bracket_space_1 L K →ₗ[K] lie_bracket_space_1 L K :=
  (coordinate_linear_equiv L K).toLinearMap ∘ₗ P.mulVecLin ∘ₗ (coordinate_linear_equiv L K).symm.toLinearMap

theorem coordinate_endomorphism_apply (P : Matrix (Fin n) (Fin n) K) (v : lie_bracket_space_1 L K) :
    matrix_lie_endomorphism L K P v = coordinate_linear_equiv L K (P *ᵥ (coordinate_linear_equiv L K).symm v) := rfl

theorem matrix_action_smul_left (c : K) (P : Matrix (Fin n) (Fin n) K) (v : lie_bracket_space_1 L K) :
    matrix_lie_endomorphism L K (c • P) v = c • matrix_lie_endomorphism L K P v := by
  rw [coordinate_endomorphism_apply, coordinate_endomorphism_apply, Matrix.smul_mulVec, map_smul]

def matrix_action_at_vector (v : lie_bracket_space_1 L K) : Matrix (Fin n) (Fin n) K →ₗ[K] lie_bracket_space_1 L K where
  toFun P := matrix_lie_endomorphism L K P v
  map_add' P Q := by rw [coordinate_endomorphism_apply, coordinate_endomorphism_apply, coordinate_endomorphism_apply, Matrix.add_mulVec, map_add]
  map_smul' c P := by rw [matrix_action_smul_left, RingHom.id_apply]

theorem matrix_action_lie (P : Matrix (Fin n) (Fin n) K)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P) (x y : lie_bracket_space_1 L K) :
    matrix_lie_endomorphism L K P ⁅x, y⁆ = ⁅x, matrix_lie_endomorphism L K P y⁆ := by
  rw [coordinate_endomorphism_apply, coordinate_endomorphism_apply, coordinate_equiv_map_bracket, coordinate_equiv_map_bracket, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, commute_ad_of_commute_generators L P hP]

theorem exists_commuting_matrix (f : lie_bracket_space_1 L K →ₗ[K] lie_bracket_space_1 L K) (hf : ∀ x y : lie_bracket_space_1 L K, f ⁅x, y⁆ = ⁅x, f y⁆) :
    ∃ P : Matrix (Fin n) (Fin n) K, matrix_lie_endomorphism L K P = f ∧
      ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P := by
  refine ⟨LinearMap.toMatrix' ((coordinate_linear_equiv L K).symm.toLinearMap ∘ₗ f ∘ₗ (coordinate_linear_equiv L K).toLinearMap), ?_, ?_⟩
  · apply LinearMap.ext; intro v
    rw [coordinate_endomorphism_apply, LinearMap.toMatrix'_mulVec]
    rfl
  · intro i
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro y
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    have h := hf (coordinate_linear_equiv L K (Pi.single i 1)) (coordinate_linear_equiv L K y)
    simp only [coordinate_equiv_map_bracket, LinearEquiv.symm_apply_apply, ad_single_one_1] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h, LinearEquiv.symm_apply_apply]

theorem exists_rational_commutant_expansion (P : Matrix (Fin n) (Fin n) K)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P) :
    ∃ (d : ℕ) (l : Fin d → K) (V : Fin d → Matrix (Fin n) (Fin n) ℚ), (∀ k, V k ∈ rational_matrix_subspace L) ∧
      P = ∑ k, l k • (V k).map (algebraMap ℚ K) := by
  obtain ⟨d, l, v, hl, wed_100⟩ := exists_independent_rational_decomposition K (fun p : Fin n × Fin n => P p.1 p.2)
  let V : Fin d → Matrix (Fin n) (Fin n) ℚ := fun k => Matrix.of fun a b => v k (a, b)
  have h_loc_4065 : P = ∑ k, l k • (V k).map (algebraMap ℚ K) := by
    ext a b
    have h1 := congrFun wed_100 (a, b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cast_rat_vector] at h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, V]
    exact h1
  refine ⟨d, l, V, fun k => ?_, h_loc_4065⟩
  rw [commutes_iff_commutes_basis]
  intro i
  have hC := structure_matrix_eq_map_rat L K i
  set C := (L.c i).map (Int.cast : ℤ → ℚ)
  have hsum : ∑ k, l k • (V k * C - C * V k).map (algebraMap ℚ K) = 0 := by
    have e1 : ∀ k, (V k * C - C * V k).map (algebraMap ℚ K) = (V k).map (algebraMap ℚ K) * C.map (algebraMap ℚ K) -
        C.map (algebraMap ℚ K) * (V k).map (algebraMap ℚ K) := fun k => by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]
    have e2 : ∑ k, l k • (V k * C - C * V k).map (algebraMap ℚ K) = P * C.map (algebraMap ℚ K) - C.map (algebraMap ℚ K) * P := by
      rw [h_loc_4065, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [e1, smul_sub, smul_mul_assoc, mul_smul_comm]
    rw [e2, ← hC, hP i, sub_self]
  have hw := independent_combination_coefficients_zero K l hl (fun k (p : Fin n × Fin n) => (V k * C - C * V k) p.1 p.2) (by
    funext p
    have h2 := congrArg (fun M : Matrix (Fin n) (Fin n) K => M p.1 p.2) hsum
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.zero_apply, smul_eq_mul] at h2
    simp only [Finset.sum_apply, Pi.smul_apply, cast_rat_vector, Pi.zero_apply, smul_eq_mul]
    exact h2) k
  exact sub_eq_zero.mp (Matrix.ext fun a b => congrFun hw (a, b))

theorem exists_integral_multiple_matrix (W : Matrix (Fin n) (Fin n) ℚ) :
    ∃ (N : ℕ) (ω : Matrix (Fin n) (Fin n) ℤ), 0 < N ∧ ω.map (Int.cast : ℤ → ℚ) = (N : ℚ) • W := by
  classical
  refine ⟨∏ i, ∏ j, (W i j).den, Matrix.of fun i j => (W i j).num * (((∏ i, ∏ j, (W i j).den) / (W i j).den : ℕ) : ℤ),
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (W i j).den_pos, ?_⟩
  ext i j
  have hd : (W i j).den ∣ ∏ i, ∏ j, (W i j).den :=
    (Finset.dvd_prod_of_mem (fun j => (W i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (W i j).den) (Finset.mem_univ i))
  obtain ⟨k, hk⟩ := hd
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hk, Nat.mul_div_cancel_left _ (W i j).den_pos]
  push_cast
  have h1 := Rat.mul_den_eq_num (W i j)
  linear_combination (-(k : ℚ)) * h1

variable {L K}
variable {r : ℕ} (e : Basis (Fin r × Fin 3) K (lie_bracket_space_1 L K))

def matrix_coordinate_functional (s : Fin r) : Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] K where
  toFun W := e.repr (matrix_lie_endomorphism L K (W.map (algebraMap ℚ K)) (e (s, 0))) (s, 0)
  map_add' W W' := by
    rw [Matrix.map_add _ (map_add _), coordinate_endomorphism_apply, coordinate_endomorphism_apply, coordinate_endomorphism_apply, Matrix.add_mulVec, map_add, map_add,
      Finsupp.add_apply]
  map_smul' c W := by
    have h : (c • W).map (algebraMap ℚ K) = (algebraMap ℚ K c) • W.map (algebraMap ℚ K) := by
      ext a b; simp [Matrix.smul_apply, map_mul]
    rw [h, matrix_action_smul_left, map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def]

theorem weight_eq_basis_coordinate (s : Fin r) (W : Matrix (Fin n) (Fin n) ℚ) :
    matrix_coordinate_functional e s W = e.repr (matrix_lie_endomorphism L K (W.map (algebraMap ℚ K)) (e (s, 0))) (s, 0) := rfl

theorem exists_separating_commutant_pair (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = block_coordinate K σ i • e i)
    (h_ne_143 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s t : Fin r) (hst : s ≠ t) :
    ∃ W ∈ rational_matrix_subspace L, matrix_coordinate_functional e s W ≠ matrix_coordinate_functional e t W := by
  obtain ⟨P, hPf, hPc⟩ := exists_commuting_matrix L K (basis_block_operator e s) (block_projection_lie e ht h_ne_143 s)
  obtain ⟨d, l, V, hV, h_loc_4065⟩ := exists_rational_commutant_expansion L K P hPc
  by_contra szp_100
  push Not at szp_100
  have key : ∀ u : Fin r, basis_block_operator e s (e (u, 0)) = (∑ k, l k * matrix_coordinate_functional e u (V k)) • e (u, 0) := by
    intro u
    rw [← hPf, h_loc_4065]
    have h1 := map_sum (matrix_action_at_vector L K (e (u, 0))) (fun k => l k • (V k).map (algebraMap ℚ K)) Finset.univ
    simp only [matrix_action_at_vector, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [h1, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [matrix_action_smul_left, lie_equivariant_endomorphism_action e ht h_ne_143 _ (matrix_action_lie L K _ (commute_structure_matrix_base_change L K _ (hV k))) u 0,
      smul_smul]
    rfl
  have hs := key s
  have h_loc_16547 := key t
  rw [block_projection_basis, if_pos rfl] at hs
  rw [block_projection_basis, if_neg (Ne.symm hst)] at h_loc_16547
  have c1 := congrArg (fun v => e.repr v (s, 0)) hs
  simp only [Basis.repr_self, map_smul, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at c1
  have c2 : (∑ k, l k * matrix_coordinate_functional e t (V k)) = 0 := by
    rcases smul_eq_zero.mp h_loc_16547.symm with h | h
    · exact h
    · exact absurd h (e.ne_zero _)
  have curve_point_vanishing_of_fiber_hypotheses : (∑ k, l k * matrix_coordinate_functional e s (V k)) = ∑ k, l k * matrix_coordinate_functional e t (V k) :=
    Finset.sum_congr rfl fun k _ => by rw [szp_100 (V k) (hV k)]
  rw [curve_point_vanishing_of_fiber_hypotheses, c2] at c1
  exact one_ne_zero c1

theorem exists_separating_commutant (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = block_coordinate K σ i • e i)
    (h_ne_143 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) :
    ∃ W ∈ rational_matrix_subspace L, ∀ s t : Fin r, s ≠ t → matrix_coordinate_functional e s W ≠ matrix_coordinate_functional e t W := by
  classical
  let p : {q : Fin r × Fin r // q.1 ≠ q.2} → Submodule ℚ (rational_matrix_subspace L) := fun q =>
    LinearMap.ker ((matrix_coordinate_functional e q.1.1 - matrix_coordinate_functional e q.1.2).comp (rational_matrix_subspace L).subtype)
  have hp : ∀ q, p q ≠ ⊤ := by
    intro q hq
    obtain ⟨W, hW, eva_108⟩ := exists_separating_commutant_pair e ht h_ne_143 q.1.1 q.1.2 q.2
    have h1 : (⟨W, hW⟩ : rational_matrix_subspace L) ∈ p q := by rw [hq]; exact Submodule.mem_top
    simp only [p, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply,
      sub_eq_zero] at h1
    exact eva_108 h1
  obtain ⟨W, hW⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨W.1, W.2, fun s t hst h => hW ⟨(s, t), hst⟩ ?_⟩
  simp only [p, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply, sub_eq_zero]
  exact h

theorem exists_integral_regular_commutant (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = block_coordinate K σ i • e i)
    (h_ne_143 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) :
    ∃ (ω : Matrix (Fin n) (Fin n) ℤ) (a : Fin r → K), Function.Injective a ∧
      (∀ x, ω * ad L ℤ x = ad L ℤ x * ω) ∧
      ∀ i, matrix_lie_endomorphism L K (ω.map (Int.cast : ℤ → K)) (e i) = a i.1 • e i := by
  obtain ⟨W, hW, hd⟩ := exists_separating_commutant e ht h_ne_143
  obtain ⟨N, ω, hN, hω⟩ := exists_integral_multiple_matrix W
  have analytic_extension_condition_14 : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  have h_loc_16475 : ω.map (Int.cast : ℤ → K) = (N : K) • W.map (algebraMap ℚ K) := by
    have h1 : ω.map (Int.cast : ℤ → K) = (ω.map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ K) := by
      ext a b; simp
    rw [h1, hω]
    ext a b; simp [Matrix.smul_apply, map_mul]
  have hm : ∀ A B : Matrix (Fin n) (Fin n) ℤ, (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast :=
    fun A B => by simpa using Matrix.map_mul (f := Int.castRingHom ℚ) (L := A) (M := B)
  refine ⟨ω, fun s => (N : K) * matrix_coordinate_functional e s W, ?_, ?_, ?_⟩
  · intro s t h
    by_contra hst
    exact hd s t hst (mul_left_cancel₀ analytic_extension_condition_14 h)
  · intro x
    have h_loc_17032 := commute_ad_of_commute_generators L W ((commutes_iff_commutes_basis L W).mp hW) (fun i => ((x i : ℤ) : ℚ))
    have h_loc_21685 : (ad L ℤ x).map (Int.cast : ℤ → ℚ) = ad L ℚ (fun i => ((x i : ℤ) : ℚ)) := by
      simpa using map_ad_2 L (Int.castRingHom ℚ) x
    refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
    show (ω * ad L ℤ x).map (Int.cast : ℤ → ℚ) = (ad L ℤ x * ω).map (Int.cast : ℤ → ℚ)
    rw [hm, hm, hω, h_loc_21685, smul_mul_assoc, mul_smul_comm, h_loc_17032]
  · rintro ⟨s, k⟩
    have hs := lie_equivariant_endomorphism_action e ht h_ne_143 (matrix_lie_endomorphism L K (W.map (algebraMap ℚ K)))
      (matrix_action_lie L K _ (commute_structure_matrix_base_change L K W hW)) s k
    rw [h_loc_16475, matrix_action_smul_left, hs, smul_smul]
    rfl

end h_arg_13555

section h_arg_9059
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def lift_coordinates {ι : Type} (x : ι → F) : ι → K := fun i => algebraMap F K (x i)

theorem exists_independent_coordinate_expansion {ι : Type} [Fintype ι] (x : ι → K) : ∃ (d : ℕ) (l : Fin d → K) (v : Fin d → ι → F),
    LinearIndependent F l ∧ x = ∑ k, l k • lift_coordinates (K := K) (v k) := by
  let W := Submodule.span F (Set.range x)
  haveI : FiniteDimensional F W := FiniteDimensional.span_of_finite F (Set.finite_range x)
  let b := Module.finBasis F W
  have hx : ∀ i, x i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  refine ⟨Module.finrank F W, fun k => (b k : K), fun k i => b.repr ⟨x i, hx i⟩ k, ?_, ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · funext i
    simp only [Finset.sum_apply, Pi.smul_apply, lift_coordinates, smul_eq_mul]
    have h2 := congrArg Subtype.val (b.sum_repr ⟨x i, hx i⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Algebra.smul_def, mul_comm]

theorem lifted_coefficients_zero_of_independent {ι : Type} {d : ℕ} (l : Fin d → K) (hl : LinearIndependent F l) (w : Fin d → ι → F)
    (h : ∑ k, l k • lift_coordinates (K := K) (w k) = 0) : ∀ k, w k = 0 := by
  intro k; funext i
  have hi := congrFun h i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, lift_coordinates] at hi
  have := (Fintype.linearIndependent_iff.mp hl) (fun k => w k i) (by
    rw [← hi]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Algebra.smul_def, mul_comm])
  exact this k

theorem linear_independent_lift_coordinates {ι' m : Type} [Fintype ι'] [Fintype m] (b : ι' → m → F) (hb : LinearIndependent F b) :
    LinearIndependent K (fun j => lift_coordinates (K := K) (b j)) := by
  rw [Fintype.linearIndependent_iff]
  intro μ hμ
  obtain ⟨d, l, v, hl, rfl⟩ := exists_independent_coordinate_expansion (F := F) μ
  have h1 : ∑ k, l k • lift_coordinates (K := K) (∑ j, v k j • b j) = 0 := by
    rw [← hμ]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lift_coordinates, map_sum, map_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 := lifted_coefficients_zero_of_independent l hl _ h1
  have h3 : ∀ k j, v k j = 0 := fun k => (Fintype.linearIndependent_iff.mp hb) (v k) (h2 k)
  intro j
  simp [lift_coordinates, h3]

theorem lift_coordinates_mul_vec {m : Type} [Fintype m] (A : Matrix m m F) (v : m → F) :
    A.map (algebraMap F K) *ᵥ lift_coordinates (K := K) v = lift_coordinates (K := K) (A *ᵥ v) := by
  funext i
  simp [lift_coordinates, Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem lift_coordinates_smul {m : Type} (c : F) (v : m → F) : lift_coordinates (K := K) (c • v) = algebraMap F K c • lift_coordinates (K := K) v := by
  funext i; simp [lift_coordinates]

theorem lift_coordinates_add {m : Type} (v w : m → F) : lift_coordinates (K := K) (v + w) = lift_coordinates (K := K) v + lift_coordinates (K := K) w := by
  funext i; simp [lift_coordinates]

theorem lift_coordinates_apply {m : Type} (v : m → F) : lift_coordinates (K := K) (-v) = -lift_coordinates (K := K) v := by
  funext i; simp [lift_coordinates]

theorem lift_coordinates_zero {m : Type} : lift_coordinates (K := K) (0 : m → F) = 0 := by
  funext i; simp [lift_coordinates]

theorem rank_map_algebra_map {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m F) : (A.map (algebraMap F K)).rank = A.rank := by
  classical
  let R := LinearMap.range A.mulVecLin
  let b := Module.finBasis F R
  have hli : LinearIndependent K (fun j => lift_coordinates (K := K) (b j : m → F)) :=
    linear_independent_lift_coordinates (K := K) (fun j => (b j : m → F)) (b.linearIndependent.map' R.subtype (Submodule.ker_subtype R))
  have commuting_matrix_polynomial_relation : Submodule.span K (Set.range fun j => lift_coordinates (K := K) (b j : m → F)) =
      LinearMap.range (A.map (algebraMap F K)).mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨v, wed_100⟩ := (b j).2
      refine ⟨lift_coordinates (K := K) v, ?_⟩
      simp only [Matrix.mulVecLin_apply]
      rw [lift_coordinates_mul_vec]
      rw [show A *ᵥ v = (b j : m → F) from wed_100]
    · rintro _ ⟨w, rfl⟩
      simp only [Matrix.mulVecLin_apply]
      have h_loc_13305 : ∀ i, (Pi.single i (1 : K) : m → K) = lift_coordinates (K := K) (Pi.single i (1 : F)) := by
        intro i; funext j; by_cases h : j = i
        · subst h; simp [lift_coordinates]
        · simp [lift_coordinates, Pi.single_apply, h]
      have h_loc_5496 : w = ∑ i, w i • (Pi.single i (1 : K) : m → K) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply, mul_ite]
      have hw : A.map (algebraMap F K) *ᵥ w = ∑ i, w i • lift_coordinates (K := K) (A *ᵥ Pi.single i 1) := by
        conv_lhs => rw [h_loc_5496]
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul, h_loc_13305, lift_coordinates_mul_vec]
      rw [hw]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      have hmem : A *ᵥ Pi.single i 1 ∈ R := ⟨Pi.single i 1, rfl⟩
      have hr' : A *ᵥ Pi.single i 1 = ∑ j, b.repr ⟨_, hmem⟩ j • (b j : m → F) := by
        have hs0 := congrArg Subtype.val (b.sum_repr ⟨_, hmem⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at hs0
        exact hs0.symm
      rw [hr']
      have hs : lift_coordinates (K := K) (∑ j, b.repr ⟨_, hmem⟩ j • (b j : m → F)) =
          ∑ j, algebraMap F K (b.repr ⟨_, hmem⟩ j) • lift_coordinates (K := K) (b j : m → F) := by
        funext t; simp [lift_coordinates, Finset.sum_apply, map_sum, map_mul, Algebra.smul_def]
      rw [hs]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  unfold Matrix.rank
  rw [← commuting_matrix_polynomial_relation, finrank_span_eq_card hli, Fintype.card_fin]

end h_arg_9059

section h_arg_14627
open Module
local notation "𝕜" => algebraicClosure ℚ ℂ

theorem ad_lift_coordinates {n : ℕ} (L : IntegralLieBracket n) (x : Fin n → 𝕜) :
    ad L ℂ (lift_coordinates (K := ℂ) x) = (ad L 𝕜 x).map (algebraMap 𝕜 ℂ) :=
  (map_ad_2 L (algebraMap 𝕜 ℂ) x).symm

theorem complexify_rat_eq_lift_coordinates {n : ℕ} (L : IntegralLieBracket n) (y : Fin n → ℚ) :
    block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y) = lift_coordinates (K := ℂ) ((coordinate_linear_equiv L 𝕜).symm (rational_lie_vector L 𝕜 y)) := by
  funext j
  simp only [rational_lie_vector, LinearEquiv.symm_apply_apply, lift_coordinates, cast_rat_vector, block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]
  rw [← IsScalarTower.algebraMap_apply ℚ 𝕜 ℂ, eq_ratCast (algebraMap ℚ ℂ)]
  simp

theorem lift_coordinates_mem_span {n : ℕ} (L : IntegralLieBracket n) (𝔱 : Submodule ℚ (Fin n → ℚ)) (v : lie_bracket_space_1 L 𝕜)
    (wed_100 : v ∈ extended_lie_submodule L 𝕜 𝔱) : lift_coordinates (K := ℂ) ((coordinate_linear_equiv L 𝕜).symm v) ∈ exists_uniform_bound_of_small_sq_integral 𝔱 := by
  induction wed_100 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    apply Submodule.subset_span
    exact ⟨y, hy, complexify_rat_eq_lift_coordinates L y⟩
  | zero => rw [map_zero, lift_coordinates_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add, lift_coordinates_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul, lift_coordinates_smul]; exact Submodule.smul_mem _ _ hx

theorem lift_block_basis {n : ℕ} (L : IntegralLieBracket n) (𝔱 : Submodule ℚ (Fin n → ℚ))
    (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) {r : ℕ} (hr : r = finrank ℚ 𝔱)
    (e : Module.Basis (Fin r × Fin 3) 𝕜 (lie_bracket_space_1 L 𝕜)) (he : ∀ σ, e (σ, 1) ∈ extended_lie_submodule L 𝕜 𝔱) :
    extended_lie_submodule L 𝕜 𝔱 = Submodule.span 𝕜 (Set.range fun σ => e (σ, 1)) := by
  have hli : LinearIndependent 𝕜 (fun σ => e (σ, 1)) :=
    e.linearIndependent.comp (fun σ => (σ, 1)) (fun a b h => (Prod.mk.inj h).1)
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]; rintro _ ⟨σ, rfl⟩; exact he σ
  · rw [finrank_span_eq_card hli, Fintype.card_fin, hr]
    exact (finrank_lie_span_base_change L 𝕜 𝔱 hab).symm

theorem exists_algebraic_complex_basis (D : IsHypersurfacePresentation) (𝔱 : RootCorootAxioms D.n) (h : One D 𝔱) (hpos : 0 < finrank ℚ 𝔱) :
    ∃ (r : ℕ) (e : Module.Basis (Fin r × Fin 3) ℂ (complex_coordinate_condition D.n ℂ)) (ω : transform_compatible D.n ℤ) (a : Fin r → ℂ),
      (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ σ, e (σ, 1) ∈ exists_uniform_bound_of_small_sq_integral 𝔱) ∧
      (∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i) ∧
      (Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧
        ∀ i, ω.map (Int.cast : ℤ → ℂ) *ᵥ e i = a i.1 • e i) ∧
      ∀ v ∈ exists_uniform_bound_of_small_sq_integral 𝔱, v ∈ Submodule.span ℂ (Set.range fun σ => e (σ, 1)) := by
  classical
  obtain ⟨r, e₀, α, hr, h1, h2, h3, h4⟩ := algebraic_block_basis_data D 𝔱 h hpos
  obtain ⟨ω, a₀, hinj, hcomm, h_le_214⟩ := exists_integral_regular_commutant e₀ h2 h4
  have hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := h.1.2.1
  have hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a ha => (hc a).mp ha
  have hli : LinearIndependent ℂ (fun i => lift_coordinates (K := ℂ) ((coordinate_linear_equiv D.L 𝕜).symm (e₀ i))) :=
    linear_independent_lift_coordinates (K := ℂ) (fun i => (coordinate_linear_equiv D.L 𝕜).symm (e₀ i))
      (e₀.linearIndependent.map' (coordinate_linear_equiv D.L 𝕜).symm.toLinearMap (LinearEquiv.ker _))
  have hn3 : D.n = 3 * finrank ℚ 𝔱 := by
    have h_loc_24669 := h.2.2.2.1
    rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at h_loc_24669
    exact h_loc_24669
  have hcard : Fintype.card (Fin r × Fin 3) = finrank ℂ (complex_coordinate_condition D.n ℂ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Module.finrank_fin_fun, hn3, hr, mul_comm]
  haveI : Nonempty (Fin r × Fin 3) := ⟨(⟨0, hr ▸ hpos⟩, 0)⟩
  have he : ∀ i, (basisOfLinearIndependentOfCardEqFinrank hli hcard) i =
      lift_coordinates (K := ℂ) ((coordinate_linear_equiv D.L 𝕜).symm (e₀ i)) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have hlo_136 := lift_block_basis D.L 𝔱 hab hr e₀ h1
  refine ⟨r, basisOfLinearIndependentOfCardEqFinrank hli hcard, ω, fun s => algebraMap 𝕜 ℂ (a₀ s),
    ?_, ?_, ?_, ⟨?_, hcomm, ?_⟩, ?_⟩
  · intro i j
    rw [he]
    exact mem_algebraicClosure_iff.mp (((coordinate_linear_equiv D.L 𝕜).symm (e₀ i)) j).2
  · intro σ; rw [he]; exact lift_coordinates_mem_span D.L 𝔱 _ (h1 σ)
  · intro σ i
    rw [he, he, ad_lift_coordinates, lift_coordinates_mul_vec]
    have ht := h2 σ i
    rw [coordinate_equiv_map_bracket] at ht
    have ht' : ad D.L 𝕜 ((coordinate_linear_equiv D.L 𝕜).symm (e₀ (σ, 1))) *ᵥ (coordinate_linear_equiv D.L 𝕜).symm (e₀ i) =
        (if σ = i.1 then 1 - ((i.2 : ℕ) : 𝕜) else 0) • (coordinate_linear_equiv D.L 𝕜).symm (e₀ i) := by
      have h5 := congrArg (coordinate_linear_equiv D.L 𝕜).symm ht
      rw [LinearEquiv.symm_apply_apply, map_smul] at h5
      exact h5
    rw [ht', lift_coordinates_smul]
    congr 1
    split_ifs <;> simp
  · exact (algebraMap 𝕜 ℂ).injective.comp hinj
  · intro i
    rw [he]
    have hm : ω.map (Int.cast : ℤ → ℂ) = (ω.map (Int.cast : ℤ → 𝕜)).map (algebraMap 𝕜 ℂ) := by
      ext a b; simp
    rw [hm, lift_coordinates_mul_vec]
    have hi := h_le_214 i
    rw [coordinate_endomorphism_apply] at hi
    have hi' : ω.map (Int.cast : ℤ → 𝕜) *ᵥ (coordinate_linear_equiv D.L 𝕜).symm (e₀ i) = a₀ i.1 • (coordinate_linear_equiv D.L 𝕜).symm (e₀ i) := by
      have h5 := congrArg (coordinate_linear_equiv D.L 𝕜).symm hi
      rw [LinearEquiv.symm_apply_apply, map_smul] at h5
      exact h5
    rw [hi', lift_coordinates_smul]
  · intro v wed_100
    refine (Submodule.span_le.mpr ?_) wed_100
    rintro _ ⟨y, hy, rfl⟩
    show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y) ∈ _
    have h_loc_3987 : rational_lie_vector D.L 𝕜 y ∈ extended_lie_submodule D.L 𝕜 𝔱 := Submodule.subset_span ⟨y, hy, rfl⟩
    rw [hlo_136] at h_loc_3987
    obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp h_loc_3987
    rw [complexify_rat_eq_lift_coordinates D.L y, ← hc', map_sum]
    have hsum : ∀ (w : Fin r → Fin D.n → 𝕜), lift_coordinates (K := ℂ) (∑ σ, w σ) = ∑ σ, lift_coordinates (K := ℂ) (w σ) := by
      intro w; funext j; simp [lift_coordinates, Finset.sum_apply, map_sum]
    rw [hsum]
    refine Submodule.sum_mem _ fun σ _ => ?_
    rw [map_smul, lift_coordinates_smul, ← he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

end h_arg_14627

section h_arg_13715
open Module

def lie_bracket_linear_map {n : ℕ} (L : IntegralLieBracket n) (K : Type) [Field K] (v : Fin n → K) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun x := ad L K x *ᵥ v
  map_add' x y := by rw [ad_add_10, Matrix.add_mulVec]
  map_smul' c x := by rw [ad_smul, Matrix.smul_mulVec, RingHom.id_apply]

theorem block_vector_mem_span {n : ℕ} (U : Submodule ℚ (Fin n → ℚ)) (y : Fin n → ℝ) (hy : y ∈ derivation_residue_set U) : block_mem_lie_algebra_iff y ∈ exists_uniform_bound_of_small_sq_integral U := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero =>
    have h0 : block_mem_lie_algebra_iff (0 : Fin n → ℝ) = 0 := by funext j; simp [block_mem_lie_algebra_iff]
    rw [h0]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h0 : block_mem_lie_algebra_iff (x + y) = block_mem_lie_algebra_iff x + block_mem_lie_algebra_iff y := by funext j; simp [block_mem_lie_algebra_iff]
    rw [h0]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have h0 : block_mem_lie_algebra_iff (c • x) = (c : ℂ) • block_mem_lie_algebra_iff x := by funext j; simp [block_mem_lie_algebra_iff]
    rw [h0]; exact Submodule.smul_mem _ _ hx

theorem rank_eq_card_nonzero_eigenvalues {K : Type} [Field K] {m ι : Type} [Fintype m] [DecidableEq m] [Fintype ι]
    (e : Module.Basis ι K (m → K)) (B : Matrix m m K) (l : ι → K) (T : Finset ι) (hT : ∀ i, i ∈ T ↔ l i ≠ 0)
    (hB : ∀ i, B *ᵥ e i = l i • e i) : B.rank = T.card := by
  have hli : LinearIndependent K (e ∘ (Subtype.val : T → ι)) := e.linearIndependent.comp _ Subtype.val_injective
  have commuting_matrix_polynomial_relation : Submodule.span K (Set.range (e ∘ (Subtype.val : T → ι))) = LinearMap.range B.mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      have ht : l t.1 ≠ 0 := (hT t.1).mp t.2
      refine ⟨(l t.1)⁻¹ • e t.1, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hB, smul_smul, inv_mul_cancel₀ ht, one_smul,
        Function.comp_apply]
    · rintro _ ⟨w, rfl⟩
      simp only [Matrix.mulVecLin_apply]
      rw [← e.sum_repr w, Matrix.mulVec_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Matrix.mulVec_smul, hB, smul_smul]
      by_cases hi : l i = 0
      · rw [hi, mul_zero, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, (hT i).mpr hi⟩, rfl⟩)
  unfold Matrix.rank
  rw [← commuting_matrix_polynomial_relation, finrank_span_eq_card hli, Fintype.card_coe]

theorem card_block_support {r : ℕ} (c : Fin r → ℂ) (T : Finset (Fin r × Fin 3)) (S : Finset (Fin r))
    (hT : ∀ i, i ∈ T ↔ c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0) (hS : ∀ s, s ∈ S ↔ c s ≠ 0) : T.card = 2 * S.card := by
  have h : T = S ×ˢ ({0, 2} : Finset (Fin 3)) := by
    ext ⟨s, k⟩
    rw [hT, Finset.mem_product, hS]
    rcases fin_three_cases_1 k with rfl | rfl | rfl
    · simp
    · simp
    · simp only [fin_three_val_two]; norm_num
  rw [h, Finset.card_product, show ({0, 2} : Finset (Fin 3)).card = 2 by decide, mul_comm]

theorem cube_eq_neg_cases (c : ℂ) (h : c ^ 3 = -c) : c = 0 ∨ c = Complex.I ∨ c = -Complex.I := by
  have h1 : c * ((c - Complex.I) * (c + Complex.I)) = 0 := by
    linear_combination h - c * Complex.I_sq
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact Or.inl h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inr (Or.inl (sub_eq_zero.mp h3))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h3))

theorem pow_mul_vec_of_eigenvector_1 {K m : Type} [Field K] [Fintype m] [DecidableEq m] (B : Matrix m m K) (v : m → K) (μ : K)
    (h : B *ᵥ v = μ • v) : ∀ k : ℕ, (B ^ k) *ᵥ v = μ ^ k • v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul]
    congr 1
    ring

def triple_index_map_1 : Fin 3 → Fin 3 := ![2, 1, 0]

theorem block_index_involution : ∀ k, triple_index_map_1 (triple_index_map_1 k) = k := by decide

theorem neg_imaginary_unit_ne_self : -Complex.I ≠ Complex.I := by
  intro h
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact Complex.I_ne_zero h3

theorem algebraic_basis_weight_relations (D : IsHypersurfacePresentation) (𝔱 : RootCorootAxioms D.n) (h : One D 𝔱) {r : ℕ} (e : Module.Basis (Fin r × Fin 3) ℂ (complex_coordinate_condition D.n ℂ))
    (ω : transform_compatible D.n ℤ) (a : Fin r → ℂ) (halg : ∀ i j, IsAlgebraic ℚ (e i j)) (h_loc_20120 : ∀ σ, e (σ, 1) ∈ exists_uniform_bound_of_small_sq_integral 𝔱)
    (hwt : ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i)
    (center_eq_comap_1 : Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧
      ∀ i, ω.map (Int.cast : ℤ → ℂ) *ᵥ e i = a i.1 • e i)
    (commuting_matrix_polynomial_relation : ∀ v ∈ exists_uniform_bound_of_small_sq_integral 𝔱, v ∈ Submodule.span ℂ (Set.range fun σ => e (σ, 1))) : Nonempty (ArithmeticProjectorData D 𝔱) := by
  classical
  have hy : block_mem_lie_algebra_iff D.y₀ ∈ exists_uniform_bound_of_small_sq_integral 𝔱 := block_vector_mem_span 𝔱 D.y₀ h.1.1.2.2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (commuting_matrix_polynomial_relation _ hy)
  have hB : ∀ i, ad D.L ℂ (block_mem_lie_algebra_iff D.y₀) *ᵥ e i = (c i.1 * (1 - ((i.2 : ℕ) : ℂ))) • e i := by
    intro i
    rw [← hc]
    have h1 := map_sum (lie_bracket_linear_map D.L ℂ (e i)) (fun σ => c σ • e (σ, 1)) Finset.univ
    simp only [lie_bracket_linear_map, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [h1]
    simp only [ad_smul, Matrix.smul_mulVec, hwt, smul_smul]
    rw [Finset.sum_eq_single i.1 (fun σ _ hσ => by rw [if_neg hσ, mul_zero, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  have hm : ad D.L ℂ (block_mem_lie_algebra_iff D.y₀) = (ad D.L ℝ D.y₀).map Complex.ofRealHom :=
    (map_ad_2 D.L Complex.ofRealHom D.y₀).symm
  have finite_module_eq : ad D.L ℂ (block_mem_lie_algebra_iff D.y₀) ^ 3 = -ad D.L ℂ (block_mem_lie_algebra_iff D.y₀) := by
    rw [hm, ← Matrix.map_pow, D.mem.1]
    ext a b; simp
  have h_loc_14487 : ∀ s, c s = 0 ∨ c s = Complex.I ∨ c s = -Complex.I := by
    intro s
    apply cube_eq_neg_cases
    have h0 := hB (s, 0)
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, mul_one] at h0
    have wed_100 := pow_mul_vec_of_eigenvector_1 _ _ _ h0 3
    rw [finite_module_eq, Matrix.neg_mulVec, h0, ← neg_smul] at wed_100
    exact (smul_left_injective ℂ (e.ne_zero (s, 0)) wed_100).symm
  let π : Fin r × Fin 3 → Fin r × Fin 3 := fun i => if c i.1 = Complex.I then (i.1, triple_index_map_1 i.2) else i
  have hπ : Function.Involutive π := by
    intro i
    by_cases hi : c i.1 = Complex.I
    · simp [π, hi, block_index_involution]
    · simp [π, hi]
  have h_loc_6046 : ∀ i, (π i).1 = i.1 := by
    intro i; by_cases hi : c i.1 = Complex.I
    · simp [π, hi]
    · simp [π, hi]
  let u : Fin r × Fin 3 → ℂˣ := fun i => if c i.1 = Complex.I ∧ i.2 = 1 then -1 else 1
  let e' := (e.reindex (hπ.toPerm π)).unitsSMul u
  have lie_bracket_eq_zero_of_ne : ∀ i, e' i = ((u i : ℂˣ) : ℂ) • e (π i) := by
    intro i
    simp only [e', Basis.unitsSMul_apply, Basis.reindex_apply, Function.Involutive.toPerm_symm,
      Function.Involutive.coe_toPerm, Units.smul_def]
  have hσ1 : ∀ σ, e' (σ, 1) = (if c σ = Complex.I then -1 else 1 : ℂ) • e (σ, 1) := by
    intro σ
    rw [lie_bracket_eq_zero_of_ne]
    by_cases hf : c σ = Complex.I
    · simp [u, π, hf, triple_index_map_1]
    · simp [u, π, hf]
  let S := Finset.univ.filter fun s => c s ≠ 0
  have hS : ∀ s, s ∈ S ↔ c s ≠ 0 := fun s => by simp [S]
  let T := Finset.univ.filter fun i : Fin r × Fin 3 => c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0
  have hT : ∀ i, i ∈ T ↔ c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0 := fun i => by simp [T]
  have par_101 : (ad D.L ℝ D.y₀).map (algebraMap ℝ ℂ) = ad D.L ℂ (block_mem_lie_algebra_iff D.y₀) := by
    rw [hm]; rfl
  have hdm : mollify_support_and_fderiv D.L D.y₀ = S.card := by
    show (ad D.L ℝ D.y₀).rank / 2 = S.card
    rw [← rank_map_algebra_map (F := ℝ) (K := ℂ), par_101, rank_eq_card_nonzero_eigenvalues e _ _ T hT hB, card_block_support c T S hT hS]
    omega
  let E : Fin (mollify_support_and_fderiv D.L D.y₀) ≃ S := (finCongr hdm).trans S.equivFin.symm
  refine ⟨⟨r, e', ?_, ?_, ?_, ω, a, ⟨center_eq_comap_1.1, center_eq_comap_1.2.1, ?_⟩,
    ⟨fun j => (E j).1, fun x y hxy => E.injective (Subtype.ext hxy)⟩, ?_⟩⟩
  · intro i j
    rw [lie_bracket_eq_zero_of_ne]
    by_cases hu : c i.1 = Complex.I ∧ i.2 = 1
    · simp only [u, if_pos hu, Units.val_neg, Units.val_one, neg_smul, one_smul, Pi.neg_apply]
      exact (halg _ j).neg
    · simp only [u, if_neg hu, Units.val_one, one_smul]
      exact halg _ j
  · intro σ
    rw [hσ1]
    exact Submodule.smul_mem _ _ (h_loc_20120 σ)
  · rintro σ ⟨s, k⟩
    rw [hσ1, lie_bracket_eq_zero_of_ne, ad_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, hwt, smul_smul, smul_smul, smul_smul]
    congr 1
    by_cases hs : σ = s
    · subst hs
      by_cases hf : c σ = Complex.I
      · rcases fin_three_cases_1 k with rfl | rfl | rfl <;> simp [π, u, hf, triple_index_map_1, fin_three_val_two] <;> norm_num
      · simp [π, u, hf]
    · have h1 : σ ≠ (π (s, k)).1 := by rw [h_loc_6046]; exact hs
      simp [h1, hs]
  · rintro ⟨s, k⟩
    rw [lie_bracket_eq_zero_of_ne, Matrix.mulVec_smul, center_eq_comap_1.2.2, h_loc_6046, smul_comm]
  · have hfin : ∑ j, e' ((E j).1, 1) = ∑ σ ∈ S, e' (σ, 1) := by
      rw [← Finset.sum_coe_sort S]; exact Equiv.sum_comp E (fun x : S => e' (x.1, 1))
    show Complex.I • block_mem_lie_algebra_iff D.y₀ = ∑ j, e' ((E j).1, 1)
    rw [hfin, ← hc, Finset.smul_sum]
    simp only [S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_smul, hσ1]
    rcases h_loc_14487 σ with h0 | h0 | h0
    · simp [h0]
    · simp [h0]
    · simp [h0, neg_imaginary_unit_ne_self]

theorem analytic_regularity_holds_2 : analytic_regularity_1 := by
  intro D 𝔱 h
  by_cases hpos : 0 < finrank ℚ 𝔱
  · obtain ⟨r, e, ω, a, halg, h_loc_20120, hwt, center_eq_comap_1, commuting_matrix_polynomial_relation⟩ := exists_algebraic_complex_basis D 𝔱 h hpos
    exact algebraic_basis_weight_relations D 𝔱 h e ω a halg h_loc_20120 hwt center_eq_comap_1 commuting_matrix_polynomial_relation
  · have h0 : finrank ℚ 𝔱 = 0 := by omega
    have hn : D.n = 0 := by
      have h_loc_24669 := h.2.2.2.1
      rw [finrank_top, Module.finrank_fin_fun, top_inf_eq, h0] at h_loc_24669
      simpa using h_loc_24669
    haveI : IsEmpty (Fin D.n) := by rw [hn]; infer_instance
    have hdm : mollify_support_and_fderiv D.L D.y₀ = 0 := by
      show (ad D.L ℝ D.y₀).rank / 2 = 0
      have h1 := Matrix.rank_le_card_width (ad D.L ℝ D.y₀)
      rw [Fintype.card_fin] at h1
      omega
    exact ⟨⟨0, Module.Basis.empty _, fun i => isEmptyElim i, fun σ => σ.elim0, fun σ => σ.elim0, 0,
      fun σ => σ.elim0, ⟨fun x y _ => Subsingleton.elim x y, fun x => by simp, fun i => isEmptyElim i⟩,
      ⟨fun j => (Fin.cast hdm j).elim0, fun x => (Fin.cast hdm x).elim0⟩, Subsingleton.elim _ _⟩⟩

end h_arg_13715

end finite_scale_index.IntegralValuations

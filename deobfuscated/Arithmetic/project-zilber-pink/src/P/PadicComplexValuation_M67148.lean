import Mathlib
import P.FormalPointLift_M42851
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
noncomputable section
namespace finite_scale_index.PadicLieComparison.NumberFieldIntegers_6

section
open Matrix

variable {n : ℕ} (L : IntegralLieBracket n)

abbrev FilteredCoefficientConditions (R : Type) [CommRing R] (i : Fin n) : Matrix (Fin n) (Fin n) R := (L.c i).map (Int.cast : ℤ → R)

theorem ad_eq_sum (R : Type) [CommRing R] (x : Fin n → R) : ad L R x = ∑ i, x i • FilteredCoefficientConditions L R i := rfl

theorem ad_apply_eq_sum (R : Type) [CommRing R] (x : Fin n → R) (a b : Fin n) :
    ad L R x a b = ∑ i, x i * (L.c i a b : R) := by
  simp [ad, Matrix.sum_apply]

theorem ad_add_3 (R : Type) [CommRing R] (x z : Fin n → R) : ad L R (x + z) = ad L R x + ad L R z := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem ad_smul_of_comm_ring (R : Type) [CommRing R] (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem ad_sum_1 (R : Type) [CommRing R] {ι : Type} (s : Finset ι) (f : ι → Fin n → R) :
    ad L R (∑ k ∈ s, f k) = ∑ k ∈ s, ad L R (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ad]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, ad_add_3, ih]

theorem matrix_commutator_structure_constants (R : Type) [CommRing R] (i j : Fin n) :
    FilteredCoefficientConditions L R i * FilteredCoefficientConditions L R j - FilteredCoefficientConditions L R j * FilteredCoefficientConditions L R i = ∑ k, (L.c i k j : R) • FilteredCoefficientConditions L R k := by
  have h := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply] at h
  simpa [FilteredCoefficientConditions, Int.cast_smul_eq_zsmul] using h

theorem ad_mul_vec_eq_sum (R : Type) [CommRing R] (x z : Fin n → R) :
    ad L R x *ᵥ z = ∑ i, ∑ j, (x i * z j) • (fun k => (L.c i k j : R)) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, ad_apply_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem structure_matrix_commutator (R : Type) [CommRing R] (i j : Fin n) :
    ad L R (fun k => (L.c i k j : R)) = FilteredCoefficientConditions L R i * FilteredCoefficientConditions L R j - FilteredCoefficientConditions L R j * FilteredCoefficientConditions L R i := by
  rw [matrix_commutator_structure_constants]; rfl

theorem ad_bracket_eq_commutator_3 (R : Type) [CommRing R] (x z : Fin n → R) :
    ad L R (ad L R x *ᵥ z) = ad L R x * ad L R z - ad L R z * ad L R x := by
  rw [ad_mul_vec_eq_sum, ad_sum_1]
  simp only [ad_sum_1, ad_smul_of_comm_ring, structure_matrix_commutator]
  rw [ad_eq_sum, ad_eq_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
  have h2 : ∑ i, ∑ j, (z i • FilteredCoefficientConditions L R i) * (x j • FilteredCoefficientConditions L R j) = ∑ i, ∑ j, (z j • FilteredCoefficientConditions L R j) * (x i • FilteredCoefficientConditions L R i) :=
    Finset.sum_comm
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_sub, mul_comm (z j) (x i)]

theorem ad_mul_vec_antisymm (R : Type) [CommRing R] (x z : Fin n → R) : ad L R x *ᵥ z = -(ad L R z *ᵥ x) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, ad_apply_eq_sum, Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [L.alt i j k]; push_cast; ring

theorem pairing_eq_trace_mul (R : Type) [CommRing R] (a b : Fin n) : scaled_mul_mem_filtration L R a b = (FilteredCoefficientConditions L R a * FilteredCoefficientConditions L R b).trace := by
  simp only [scaled_mul_mem_filtration, Matrix.of_apply, FilteredCoefficientConditions, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem ad_skew_adjoint (R : Type) [CommRing R] (x : Fin n → R) :
    (ad L R x)ᵀ * scaled_mul_mem_filtration L R = -(scaled_mul_mem_filtration L R * ad L R x) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, pairing_eq_trace_mul, ad_apply_eq_sum]
  have e1 : ∑ k, (∑ i, x i * (L.c i k a : R)) * (FilteredCoefficientConditions L R k * FilteredCoefficientConditions L R b).trace =
      ∑ i, x i * ((FilteredCoefficientConditions L R i * FilteredCoefficientConditions L R a - FilteredCoefficientConditions L R a * FilteredCoefficientConditions L R i) * FilteredCoefficientConditions L R b).trace := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matrix_commutator_structure_constants, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]; ring
  have e2 : ∑ k, (FilteredCoefficientConditions L R a * FilteredCoefficientConditions L R k).trace * (∑ i, x i * (L.c i k b : R)) =
      ∑ i, x i * (FilteredCoefficientConditions L R a * (FilteredCoefficientConditions L R i * FilteredCoefficientConditions L R b - FilteredCoefficientConditions L R b * FilteredCoefficientConditions L R i)).trace := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matrix_commutator_structure_constants, Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]; ring
  rw [e1, e2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (FilteredCoefficientConditions L R a * (FilteredCoefficientConditions L R b * FilteredCoefficientConditions L R i)).trace = (FilteredCoefficientConditions L R i * (FilteredCoefficientConditions L R a * FilteredCoefficientConditions L R b)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have : ((FilteredCoefficientConditions L R i * FilteredCoefficientConditions L R a - FilteredCoefficientConditions L R a * FilteredCoefficientConditions L R i) * FilteredCoefficientConditions L R b).trace +
      (FilteredCoefficientConditions L R a * (FilteredCoefficientConditions L R i * FilteredCoefficientConditions L R b - FilteredCoefficientConditions L R b * FilteredCoefficientConditions L R i)).trace = 0 := by
    have spe_100 : (FilteredCoefficientConditions L R i * FilteredCoefficientConditions L R a * FilteredCoefficientConditions L R b).trace = (FilteredCoefficientConditions L R i * (FilteredCoefficientConditions L R a * FilteredCoefficientConditions L R b)).trace := by
      rw [Matrix.mul_assoc]
    have finite_prime_condition_of_max_valuation_diff : (FilteredCoefficientConditions L R a * FilteredCoefficientConditions L R i * FilteredCoefficientConditions L R b).trace = (FilteredCoefficientConditions L R a * (FilteredCoefficientConditions L R i * FilteredCoefficientConditions L R b)).trace := by
      rw [Matrix.mul_assoc]
    rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, spe_100, finite_prime_condition_of_max_valuation_diff, hc]; ring
  linear_combination x i * this

end

section
open Matrix Polynomial

variable {n : ℕ}

theorem transpose_pow_mul_of_skew_1 (G A : Matrix (Fin n) (Fin n) ℝ) (h : Aᵀ * G = -(G * A)) (k : ℕ) :
    (A ^ k)ᵀ * G = G * (-A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.transpose_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, pow_succ']
    simp [Matrix.mul_assoc]

theorem transpose_aeval_mul_of_skew_adjoint_1 (G A : Matrix (Fin n) (Fin n) ℝ) (h : Aᵀ * G = -(G * A)) (r : ℚ[X]) :
    (aeval A r)ᵀ * G = G * aeval (-A) r := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_smul, smul_mul_assoc, transpose_pow_mul_of_skew_1 G A h, mul_smul_comm]

theorem quadratic_form_mul_vec (G M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    (M *ᵥ z) ⬝ᵥ (G *ᵥ (M *ᵥ z)) = z ⬝ᵥ ((Mᵀ * G * M) *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec z, Matrix.vecMul_transpose]

theorem aeval_mul_vec_eq_zero_of_square (G A : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (h : Aᵀ * G = -(G * A)) (r : ℚ[X])
    (v : Fin n → ℝ) (wed_100 : (aeval A r) *ᵥ ((aeval A r) *ᵥ v) = 0) : aeval A r *ᵥ v = 0 := by
  set N := aeval A r
  set N' := aeval (-A) r
  have h' : (-A)ᵀ * G = -(G * (-A)) := by
    rw [Matrix.transpose_neg, Matrix.neg_mul, h, Matrix.mul_neg]
  have hN : Nᵀ * G = G * N' := transpose_aeval_mul_of_skew_adjoint_1 G A h r
  have hN' : N'ᵀ * G = G * N := by
    have := transpose_aeval_mul_of_skew_adjoint_1 G (-A) h' r; rwa [neg_neg] at this
  have hcomm : N * N' = N' * N := by
    have e : N' = aeval A (r.comp (-X)) := by simp [N', aeval_comp]
    rw [e]; simp only [N, ← map_mul, mul_comm]
  have hQ : ∀ w, (N *ᵥ w) ⬝ᵥ (G *ᵥ (N *ᵥ w)) = (N' *ᵥ w) ⬝ᵥ (G *ᵥ (N' *ᵥ w)) := by
    intro w
    rw [quadratic_form_mul_vec, quadratic_form_mul_vec, hN, hN', Matrix.mul_assoc, Matrix.mul_assoc, hcomm]
  have pos : ∀ w : Fin n → ℝ, w ⬝ᵥ (G *ᵥ w) = 0 → w = 0 := by
    intro w hw
    by_contra eva_108
    have := hG.dotProduct_mulVec_pos eva_108
    simp only [star_trivial] at this
    linarith
  have h1 : N' *ᵥ (N *ᵥ v) = 0 := by
    apply pos
    rw [← hQ, wed_100]; simp
  apply pos
  rw [quadratic_form_mul_vec, hN, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]
  simp

theorem squarefree_minpoly_of_kernel_stability (A : Matrix (Fin n) (Fin n) ℚ)
    (exists_det_difference_representation : ∀ (r : ℚ[X]) (v : Fin n → ℚ), aeval A r *ᵥ (aeval A r *ᵥ v) = 0 → aeval A r *ᵥ v = 0) :
    Squarefree (minpoly ℚ A) := by
  have hint : IsIntegral ℚ A := Algebra.IsIntegral.isIntegral A
  have eq_zero_of_rat_mul_integral : minpoly ℚ A ≠ 0 := minpoly.ne_zero hint
  intro r hr
  obtain ⟨h, hh⟩ := hr
  have hM : aeval A (r * h) = 0 := by
    ext i j
    have wed_100 : aeval A r *ᵥ (aeval A r *ᵥ (aeval A h *ᵥ Pi.single j 1)) = 0 := by
      have e : aeval A r * aeval A r * aeval A h = aeval A (minpoly ℚ A) := by
        rw [hh]; simp only [map_mul]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e, minpoly.aeval, Matrix.zero_mulVec]
    have := congrFun (exists_det_difference_representation r _ wed_100) i
    rw [Matrix.mulVec_mulVec, ← map_mul] at this
    simpa [Matrix.mulVec_single] using this
  have hd : minpoly ℚ A ∣ r * h := minpoly.dvd ℚ A hM
  rw [hh] at hd eq_zero_of_rat_mul_integral
  have h_loc_1577 : r * h ≠ 0 := by
    intro e; apply eq_zero_of_rat_mul_integral; rw [mul_assoc, e, mul_zero]
  have := Polynomial.natDegree_le_of_dvd hd h_loc_1577
  have hr0 : r ≠ 0 := by rintro rfl; simp at eq_zero_of_rat_mul_integral
  have log_height_linear_family : h ≠ 0 := by rintro rfl; simp at eq_zero_of_rat_mul_integral
  rw [mul_assoc, Polynomial.natDegree_mul hr0 (mul_ne_zero hr0 log_height_linear_family), Polynomial.natDegree_mul hr0 log_height_linear_family] at this
  have exists_weighted_homogeneous_monic_relation : r.natDegree = 0 := by omega
  rw [Polynomial.natDegree_eq_zero] at exists_weighted_homogeneous_monic_relation
  obtain ⟨c, rfl⟩ := exists_weighted_homogeneous_monic_relation
  have hc : c ≠ 0 := by rintro rfl; simp at hr0
  exact (Polynomial.isUnit_C.mpr (IsUnit.mk0 c hc))

end

section
open Polynomial

section LieRepresentationData
variable {K : Type} [Field K] (p : ℕ)

def LieRepresentationData : Set K := {z | ∃ b : ℕ, ¬ p ∣ b ∧ (b : K) * z ∈ integralClosure ℤ K}

variable {p}

theorem integral_closure_mem_lie_data (hp : p.Prime) {z : K} (hz : z ∈ integralClosure ℤ K) : z ∈ LieRepresentationData (K := K) p :=
  ⟨1, hp.not_dvd_one, by simpa using hz⟩

theorem prime_representation_relation (hp : p.Prime) {z w : K} (hz : z ∈ LieRepresentationData (K := K) p) (hw : w ∈ LieRepresentationData (K := K) p) :
    z + w ∈ LieRepresentationData (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  obtain ⟨c, hc, h_loc_8932⟩ := hw
  refine ⟨b * c, fun h => (hp.dvd_mul.mp h).elim hb hc, ?_⟩
  have : ((b * c : ℕ) : K) * (z + w) = (c : K) * ((b : K) * z) + (b : K) * ((c : K) * w) := by
    push_cast; ring
  rw [this]
  exact add_mem (mul_mem (Subalgebra.natCast_mem _ c) hbz) (mul_mem (Subalgebra.natCast_mem _ b) h_loc_8932)

theorem prime_integrality_relation (hp : p.Prime) {z w : K} (hz : z ∈ LieRepresentationData (K := K) p) (hw : w ∈ LieRepresentationData (K := K) p) :
    z * w ∈ LieRepresentationData (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  obtain ⟨c, hc, h_loc_8932⟩ := hw
  refine ⟨b * c, fun h => (hp.dvd_mul.mp h).elim hb hc, ?_⟩
  have : ((b * c : ℕ) : K) * (z * w) = ((b : K) * z) * ((c : K) * w) := by push_cast; ring
  rw [this]; exact mul_mem hbz h_loc_8932

theorem number_field_integrality_of_mem {z : K} (hz : z ∈ LieRepresentationData (K := K) p) : -z ∈ LieRepresentationData (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  exact ⟨b, hb, by rw [mul_neg]; exact neg_mem hbz⟩

theorem prime_representation_condition (hp : p.Prime) {z w : K} (hz : z ∈ LieRepresentationData (K := K) p) (hw : w ∈ LieRepresentationData (K := K) p) :
    z - w ∈ LieRepresentationData (K := K) p := by
  rw [sub_eq_add_neg]; exact prime_representation_relation hp hz (number_field_integrality_of_mem hw)

theorem number_field_integrality_finset (hp : p.Prime) {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ LieRepresentationData (K := K) p) :
    ∑ i ∈ s, f i ∈ LieRepresentationData (K := K) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integral_closure_mem_lie_data hp (zero_mem _)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact prime_representation_relation hp (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem rational_prime_integrality [CharZero K] (hp : p.Prime) (q : ℚ) (hq : algebraMap ℚ K q ∈ LieRepresentationData (K := K) p) : ¬ p ∣ q.den := by
  obtain ⟨b, hb, hbq⟩ := hq
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by rintro rfl; exact hb (dvd_zero p)
  have h1 : IsIntegral ℤ ((b : ℚ) * q) := by
    have : algebraMap ℚ K ((b : ℚ) * q) = (b : K) * algebraMap ℚ K q := by simp
    have h2 : IsIntegral ℤ (algebraMap ℚ K ((b : ℚ) * q)) := by
      rw [this]; exact (mem_integralClosure_iff ℤ K).mp hbq
    exact (isIntegral_algHom_iff ((Algebra.ofId ℚ K).restrictScalars ℤ) (algebraMap ℚ K).injective).mp h2
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hq : q = (t : ℚ) / (b : ℚ) := by
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast analytic_polynomial_condition_of_special_linear
    rw [eq_div_iff hb']; simp at ht; rw [ht]; ring
  intro hpd
  have hd : ((q.den : ℤ)) ∣ (b : ℤ) := by
    have e : (t : ℚ) / (b : ℚ) = Rat.divInt t (b : ℤ) := by rw [Rat.divInt_eq_div]; push_cast; rfl
    rw [hq, e]
    exact Rat.den_dvd t b
  exact hb (Int.natCast_dvd_natCast.mp ((Int.natCast_dvd_natCast.mpr hpd).trans hd))

end LieRepresentationData

section Norm
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : ℕ}

theorem automorphism_mem_integral_closure (σ : K ≃ₐ[ℚ] K) {a : K} (ha : a ∈ integralClosure ℤ K) :
    σ a ∈ integralClosure ℤ K := by
  rw [mem_integralClosure_iff] at *
  exact ha.map ((σ : K →ₐ[ℚ] K).restrictScalars ℤ)

theorem one_add_prime_mul_inv_mem (hp : p.Prime) (m : ℤ) {a : K} (ha : a ∈ integralClosure ℤ K) :
    (1 + ((p : K) * m) * a) ≠ 0 ∧ (1 + ((p : K) * m) * a)⁻¹ ∈ LieRepresentationData (K := K) p := by
  classical
  set s : K := (p : K) * m with hs
  set u : K := 1 + s * a with hu
  have h_mem_2399 : s ∈ integralClosure ℤ K := mul_mem (Subalgebra.natCast_mem _ p) (Subalgebra.intCast_mem _ m)
  have h_loc_11538 : u ∈ integralClosure ℤ K := add_mem (one_mem _) (mul_mem h_mem_2399 ha)
  have hσ : ∀ σ : K ≃ₐ[ℚ] K, σ u = 1 + s * σ a := by intro σ; simp [hu, hs, map_add, map_mul]
  have height_bound_prod : ∀ T : Finset (K ≃ₐ[ℚ] K), ∃ y ∈ integralClosure ℤ K, ∏ σ ∈ T, σ u = 1 + s * y := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | insert τ T hτ ih =>
      obtain ⟨y, hy, e⟩ := ih
      refine ⟨τ a + y + s * τ a * y, add_mem (add_mem (automorphism_mem_integral_closure τ ha) hy)
        (mul_mem (mul_mem h_mem_2399 (automorphism_mem_integral_closure τ ha)) hy), ?_⟩
      rw [Finset.prod_insert hτ, e, hσ]; ring
  obtain ⟨y, hy, hN⟩ := height_bound_prod Finset.univ
  have hnorm : algebraMap ℚ K (Algebra.norm ℚ u) = 1 + s * y :=
    (Algebra.norm_eq_prod_automorphisms ℚ u).trans hN
  set q := Algebra.norm ℚ u with h_arg_1052
  have h_loc_21698 : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have tangent_size_one_of_height_axioms : IsIntegral ℤ ((q - 1) / p) := by
    have e : algebraMap ℚ K ((q - 1) / p) = (m : K) * y := by
      rw [map_div₀, map_sub, hnorm, map_one, map_natCast, hs]
      field_simp; ring
    have h2 : IsIntegral ℤ (algebraMap ℚ K ((q - 1) / p)) := by
      rw [e]; exact (mem_integralClosure_iff ℤ K).mp (mul_mem (Subalgebra.intCast_mem _ m) hy)
    exact (isIntegral_algHom_iff ((Algebra.ofId ℚ K).restrictScalars ℤ) (algebraMap ℚ K).injective).mp h2
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp tangent_size_one_of_height_axioms
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set z : ℤ := 1 + p * t with hz
  have hqt : q = (z : ℚ) := by
    simp only [algebraMap_int_eq, eq_intCast] at ht
    rw [hz]; push_cast; rw [ht]; field_simp; ring
  have hnd : ¬ (p : ℤ) ∣ z := by
    intro h
    have h1 : (p : ℤ) ∣ 1 := (Int.dvd_add_left (dvd_mul_right (p : ℤ) t)).mp h
    have := Int.le_of_dvd one_pos h1
    have := hp.two_le
    omega
  have tan_101 : q ≠ 0 := by
    intro h0; rw [hqt] at h0; apply hnd
    have : z = 0 := by exact_mod_cast h0
    rw [this]; exact dvd_zero _
  have hu0 : u ≠ 0 := by
    intro h0
    have : algebraMap ℚ K q = 0 := by
      rw [h_arg_1052, Algebra.norm_eq_prod_automorphisms]
      exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [h0])
    exact tan_101 ((map_eq_zero_iff _ (algebraMap ℚ K).injective).mp this)
  refine ⟨hu0, z.natAbs, fun h => hnd (Int.natCast_dvd.mpr h), ?_⟩
  have h_loc_17190 : algebraMap ℚ K q = u * ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ u := by
    rw [h_arg_1052, Algebra.norm_eq_prod_automorphisms, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)]; rfl
  have hI : ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ u ∈ integralClosure ℤ K :=
    prod_mem fun σ _ => automorphism_mem_integral_closure σ h_loc_11538
  have hlo_158 : algebraMap ℚ K q = (z : K) := by rw [hqt]; simp
  have e1 : ((z.natAbs : ℕ) : K) = ((|z| : ℤ) : K) := by rw [← Int.natCast_natAbs]; simp
  rcases abs_choice z with h | h <;> rw [e1, h]
  · rw [← hlo_158, h_loc_17190, mul_comm u, mul_assoc, mul_inv_cancel₀ hu0, mul_one]; exact hI
  · push_cast; rw [← hlo_158, h_loc_17190, neg_mul, mul_comm u, mul_assoc, mul_inv_cancel₀ hu0, mul_one]; exact neg_mem hI

theorem pow_torsion_order_eq_one_1 {z : K} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) :
    z ^ NumberField.Units.torsionOrder K = 1 := by
  have hi : IsIntegral ℤ z := IsIntegral.of_pow hm (by rw [hz]; exact isIntegral_one)
  let w : NumberField.RingOfIntegers K := ⟨z, hi⟩
  have hw : w ^ m = 1 := by
    apply NumberField.RingOfIntegers.ext
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow,
      map_one, ← NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact hz
  let v : (NumberField.RingOfIntegers K)ˣ := Units.ofPowEqOne w m hw hm.ne'
  have wed_100 : v ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨m, hm, Units.pow_ofPowEqOne _ _⟩
  have h1 := NumberField.Units.pow_torsionOrder_eq_one (K := K) wed_100
  have h2 : w ^ NumberField.Units.torsionOrder K = 1 := by
    have := congrArg Units.val h1
    rwa [Units.val_pow_eq_pow_val, Units.val_ofPowEqOne, Units.val_one] at this
  have h3 := congrArg (algebraMap (NumberField.RingOfIntegers K) K) h2
  rw [map_pow, map_one, ← NumberField.RingOfIntegers.coe_eq_algebraMap] at h3
  exact h3

end Norm

section RingOperationFiltration
variable {K : Type} [Field K]

theorem finite_exceptional_product_parameters {G : Type} [Fintype G] [DecidableEq G] (a : G → K) (ha : Function.Injective a)
    (ha0 : ∀ σ, a σ ≠ 0) (k : G → ℤ) (h_loc_2974 : G) (hk : k h_loc_2974 ≠ 0) :
    ∃ T : Finset K, ∀ s : K, (∀ σ, 1 + s * a σ ≠ 0) → ∏ σ, (1 + s * a σ) ^ (k σ) = 1 → s ∈ T := by
  classical
  set subset_polynomial : K[X] := ∏ σ, (1 + X * C (a σ)) ^ (k σ).toNat
  set Pm : K[X] := ∏ σ, (1 + X * C (a σ)) ^ (-k σ).toNat
  set tendsto_inv_pow_at_top_zero : K := -(a h_loc_2974)⁻¹
  have hr0 : 1 + tendsto_inv_pow_at_top_zero * a h_loc_2974 = 0 := by simp [tendsto_inv_pow_at_top_zero, ha0 h_loc_2974]
  have h_mem_592 : ∀ σ, σ ≠ h_loc_2974 → 1 + tendsto_inv_pow_at_top_zero * a σ ≠ 0 := by
    intro σ hσ h
    apply hσ; apply ha
    have : a σ = a h_loc_2974 := by
      have h0 := ha0 h_loc_2974
      simp only [tendsto_inv_pow_at_top_zero, neg_mul] at h
      field_simp at h
      linear_combination -h
    exact this
  have eva_108 : subset_polynomial - Pm ≠ 0 := by
    intro h
    have e := congrArg (eval tendsto_inv_pow_at_top_zero) h
    simp only [eval_sub, eval_zero, sub_eq_zero, subset_polynomial, Pm, eval_prod, eval_pow, eval_add, eval_one, eval_mul,
      eval_X, eval_C] at e
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have map_zeta_ratio_inv_action : ∏ σ, (1 + tendsto_inv_pow_at_top_zero * a σ) ^ (-k σ).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ h_loc_2974) (by rw [hr0]; exact zero_pow (by omega))
      have determinant_product_equations_of_fintype : ∏ σ, (1 + tendsto_inv_pow_at_top_zero * a σ) ^ (k σ).toNat ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro σ _
        by_cases hσ : σ = h_loc_2974
        · subst hσ; rw [show (k σ).toNat = 0 by omega]; simp
        · exact pow_ne_zero _ (h_mem_592 σ hσ)
      exact determinant_product_equations_of_fintype (e.trans map_zeta_ratio_inv_action)
    · have map_zeta_ratio_inv_action : ∏ σ, (1 + tendsto_inv_pow_at_top_zero * a σ) ^ (k σ).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ h_loc_2974) (by rw [hr0]; exact zero_pow (by omega))
      have determinant_product_equations_of_fintype : ∏ σ, (1 + tendsto_inv_pow_at_top_zero * a σ) ^ (-k σ).toNat ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro σ _
        by_cases hσ : σ = h_loc_2974
        · subst hσ; rw [show (-k σ).toNat = 0 by omega]; simp
        · exact pow_ne_zero _ (h_mem_592 σ hσ)
      exact determinant_product_equations_of_fintype (e.symm.trans map_zeta_ratio_inv_action)
  refine ⟨(subset_polynomial - Pm).roots.toFinset, fun s hs h1 => ?_⟩
  rw [Multiset.mem_toFinset, mem_roots eva_108, IsRoot, eval_sub, sub_eq_zero]
  have hz : ∀ σ, (1 + s * a σ) ^ (k σ) = (1 + s * a σ) ^ (k σ).toNat * ((1 + s * a σ) ^ (-k σ).toNat)⁻¹ := by
    intro σ
    conv_lhs => rw [← Int.toNat_sub_toNat_neg (k σ)]
    rw [zpow_sub₀ (hs σ), zpow_natCast, zpow_natCast, div_eq_mul_inv]
  rw [Finset.prod_congr rfl (fun σ _ => hz σ), Finset.prod_mul_distrib, Finset.prod_inv_distrib] at h1
  have hm0 : ∏ σ, (1 + s * a σ) ^ (-k σ).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero _ (hs σ)
  rw [mul_inv_eq_one₀ hm0] at h1
  simp only [subset_polynomial, Pm, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_X, eval_C]
  exact h1

end RingOperationFiltration
end

section
open Polynomial

section infinite_zeros_contain_arithmetic_progression
variable {K : Type} [Field K] [DecidableEq K]

def BoundedTranscendenceData (h_le_1061 : Finset K) (ν : K) : K := ∏ μ ∈ h_le_1061.erase ν, (ν - μ)
def PadicComplexValuation (h_le_1061 : Finset K) (ν : K) : K[X] := ∏ μ ∈ h_le_1061.erase ν, (X - C μ)
def exists_polynomial_on_weight_spaces (h_le_1061 : Finset K) (c : K → K) : K[X] := 1 + ∑ ν ∈ h_le_1061, C ((c ν - 1) * (BoundedTranscendenceData h_le_1061 ν)⁻¹) * PadicComplexValuation h_le_1061 ν

variable {h_le_1061 : Finset K}

theorem transcendence_factor_ne_zero {ν : K} : BoundedTranscendenceData h_le_1061 ν ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun μ hμ => sub_ne_zero.mpr (Finset.ne_of_mem_erase hμ).symm

theorem eval_lagrange_numerator (ν ν' : K) : (PadicComplexValuation h_le_1061 ν).eval ν' = ∏ μ ∈ h_le_1061.erase ν, (ν' - μ) := by
  simp [PadicComplexValuation, eval_prod]

theorem eval_lagrange_numerator_self (ν : K) : (PadicComplexValuation h_le_1061 ν).eval ν = BoundedTranscendenceData h_le_1061 ν := by rw [eval_lagrange_numerator]; rfl

theorem eval_lagrange_numerator_ne {ν ν' : K} (hν' : ν' ∈ h_le_1061) (h : ν' ≠ ν) : (PadicComplexValuation h_le_1061 ν).eval ν' = 0 := by
  rw [eval_lagrange_numerator]; exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, hν'⟩) (sub_self _)

theorem eval_weight_interpolant (c : K → K) {ν' : K} (hν' : ν' ∈ h_le_1061) : (exists_polynomial_on_weight_spaces h_le_1061 c).eval ν' = c ν' := by
  simp only [exists_polynomial_on_weight_spaces, eval_add, eval_one, eval_finset_sum, eval_mul, eval_C]
  rw [Finset.sum_eq_single ν']
  · rw [eval_lagrange_numerator_self]; have := transcendence_factor_ne_zero (h_le_1061 := h_le_1061) (ν := ν'); field_simp; ring
  · intro ν _ eva_108; rw [eval_lagrange_numerator_ne hν' (Ne.symm eva_108), mul_zero]
  · intro h; exact absurd hν' h

theorem valuation_polynomial_map_aut (σ : K ≃+* K) (h_mem_2487 : ∀ ν, ν ∈ h_le_1061 ↔ σ ν ∈ h_le_1061) (ν : K) :
    (PadicComplexValuation h_le_1061 ν).map (σ : K →+* K) = PadicComplexValuation h_le_1061 (σ ν) := by
  simp only [PadicComplexValuation, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  refine Finset.prod_nbij' (fun μ => σ μ) (fun μ => σ.symm μ) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    exact Finset.mem_erase.mpr ⟨fun e => h1 (σ.injective e), (h_mem_2487 μ).mp h2⟩
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    refine Finset.mem_erase.mpr ⟨fun e => h1 (by rw [← e]; simp), ?_⟩
    rw [h_mem_2487]; simpa using h2
  · intro μ _; simp
  · intro μ _; simp
  · intro μ _; rfl

theorem interpolation_denominator_map_aut (σ : K ≃+* K) (h_mem_2487 : ∀ ν, ν ∈ h_le_1061 ↔ σ ν ∈ h_le_1061) (ν : K) : σ (BoundedTranscendenceData h_le_1061 ν) = BoundedTranscendenceData h_le_1061 (σ ν) := by
  simp only [BoundedTranscendenceData, map_prod, map_sub]
  refine Finset.prod_nbij' (fun μ => σ μ) (fun μ => σ.symm μ) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    exact Finset.mem_erase.mpr ⟨fun e => h1 (σ.injective e), (h_mem_2487 μ).mp h2⟩
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    refine Finset.mem_erase.mpr ⟨fun e => h1 (by rw [← e]; simp), ?_⟩
    rw [h_mem_2487]; simpa using h2
  · intro μ _; simp
  · intro μ _; simp
  · intro μ _; rfl

theorem weight_polynomial_map_aut (σ : K ≃+* K) (h_mem_2487 : ∀ ν, ν ∈ h_le_1061 ↔ σ ν ∈ h_le_1061) (c : K → K)
    (hc : ∀ ν ∈ h_le_1061, σ (c ν) = c (σ ν)) : (exists_polynomial_on_weight_spaces h_le_1061 c).map (σ : K →+* K) = exists_polynomial_on_weight_spaces h_le_1061 c := by
  simp only [exists_polynomial_on_weight_spaces, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_mul, map_C]
  congr 1
  refine Finset.sum_nbij' (fun ν => σ ν) (fun ν => σ.symm ν) ?_ ?_ ?_ ?_ ?_
  · intro ν hν; exact (h_mem_2487 ν).mp hν
  · intro ν hν; rw [h_mem_2487]; simpa using hν
  · intro ν _; simp
  · intro ν _; simp
  · intro ν hν
    rw [valuation_polynomial_map_aut σ h_mem_2487]
    congr 2
    simp only [RingEquiv.coe_toRingHom, map_mul, map_sub, map_one, map_inv₀, hc ν hν, interpolation_denominator_map_aut σ h_mem_2487]

theorem valuation_polynomial_lifts (h_mem_2487 : ∀ μ ∈ h_le_1061, μ ∈ integralClosure ℤ K) (ν : K) :
    PadicComplexValuation h_le_1061 ν ∈ Polynomial.lifts (algebraMap (integralClosure ℤ K) K) := by
  refine Subsemiring.prod_mem _ fun μ hμ => ?_
  exact Polynomial.mem_lifts _ |>.mpr ⟨X - C ⟨μ, h_mem_2487 μ (Finset.mem_of_mem_erase hμ)⟩, by simp⟩

end infinite_zeros_contain_arithmetic_progression
end

section
open Polynomial
variable {K : Type} [Field K]

theorem differential_weight_eq_map_domain [Algebra ℚ K] [FiniteDimensional ℚ K] (S : Finset K) (hS : (0 : K) ∉ S) :
    ∃ ℓ : K →ₗ[ℚ] ℚ, ∀ x ∈ S, ℓ x ≠ 0 := by
  classical
  let b := Module.finBasis ℚ K
  let P : K → ℚ[X] := fun x => ∑ i, C (b.repr x i) * X ^ (i : ℕ)
  have hP : ∀ x ∈ S, P x ≠ 0 := by
    intro x hx h
    apply hS
    have hr : b.repr x = 0 := by
      ext i
      have h2 := congrArg (fun q : ℚ[X] => q.coeff (i : ℕ)) h
      simp only [P, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at h2
      rw [Finset.sum_eq_single i] at h2
      · simpa using h2
      · intro j _ hj; rw [if_neg]; intro e; exact hj (Fin.ext e.symm)
      · intro h3; exact absurd (Finset.mem_univ i) h3
    have hx0 : x = 0 := b.repr.injective (hr.trans (map_zero _).symm)
    rw [hx0] at hx; exact hx
  have height_bound_prod : ∏ x ∈ S, P x ≠ 0 := Finset.prod_ne_zero_iff.mpr hP
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((∏ x ∈ S, P x).roots.toFinset)
  refine ⟨∑ i : Fin (Module.finrank ℚ K), t ^ (i : ℕ) • b.coord i, fun x hx h0 => ht ?_⟩
  have exi_115 : (∑ i : Fin (Module.finrank ℚ K), t ^ (i : ℕ) • b.coord i) x = (P x).eval t := by
    simp only [P, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      smul_eq_mul, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [Multiset.mem_toFinset, mem_roots height_bound_prod, IsRoot, eval_prod]
  exact Finset.prod_eq_zero hx (by rw [← exi_115]; exact h0)

theorem exists_int_mul_of_den_dvd_2 (q : ℚ) (N : ℕ) (h : q.den ∣ N) : ∃ z : ℤ, (N : ℚ) * q = z := by
  obtain ⟨k, rfl⟩ := h
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  refine ⟨k * q.num, ?_⟩
  push_cast
  calc (q.den : ℚ) * k * q = k * (q.den * (q.num / q.den)) := by rw [Rat.num_div_den]; ring
    _ = k * q.num := by field_simp

theorem exists_additive_nonvanishing_map [Algebra ℚ K] [FiniteDimensional ℚ K] (h_le_1061 : Finset K) :
    ∃ e : K → ℤ, e 0 = 0 ∧ (∀ x ∈ h_le_1061, ∀ y ∈ h_le_1061, x + y ∈ h_le_1061 → e (x + y) = e x + e y) ∧
      (∀ x ∈ h_le_1061, x ≠ 0 → e x ≠ 0) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := differential_weight_eq_map_domain (h_le_1061.erase 0) (by simp)
  set N : ℕ := ∏ x ∈ h_le_1061, (ℓ x).den with hN
  have lie_103 : (N : ℚ) ≠ 0 := by
    have : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => (ℓ x).den_pos.ne'
    exact_mod_cast this
  set galois_coordinate_eq : K →ₗ[ℚ] ℚ := (N : ℚ) • ℓ with h_le_4752
  have hcast : ∀ x ∈ h_le_1061, ((⌊galois_coordinate_eq x⌋ : ℤ) : ℚ) = galois_coordinate_eq x := fun x hx => by
    obtain ⟨z, hz⟩ := exists_int_mul_of_den_dvd_2 (ℓ x) N (Finset.dvd_prod_of_mem _ hx)
    have : galois_coordinate_eq x = z := by simp only [h_le_4752, LinearMap.smul_apply, smul_eq_mul]; exact hz
    rw [this, Int.floor_intCast]
  refine ⟨fun x => ⌊galois_coordinate_eq x⌋, by simp, ?_, ?_⟩
  · intro x hx y hy hxy
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hcast _ hxy, hcast _ hx, hcast _ hy, map_add]
  · intro x hx hx0 h
    have h1 := hcast x hx
    simp only [h, Int.cast_zero] at h1
    have h2 : (N : ℚ) * ℓ x = 0 := by
      have : galois_coordinate_eq x = (N : ℚ) * ℓ x := by simp [h_le_4752]
      rw [← this, ← h1]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact lie_103 h3
    · exact hℓ x (Finset.mem_erase.mpr ⟨hx0, hx⟩) h3

theorem exists_automorphism_determining_element [NumberField K] :
    ∃ x0 ∈ integralClosure ℤ K, x0 ≠ 0 ∧ Function.Injective (fun σ : K ≃ₐ[ℚ] K => σ x0) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have ring_hom_ext_of_surjective_mod : ∀ σ τ : K ≃ₐ[ℚ] K, σ α = τ α → σ = τ := by
    intro σ τ h
    have key := IntermediateField.algHom_ext_of_eq_adjoin (F := ℚ) (E := K) (K := K)
      (S := (⊤ : IntermediateField ℚ K)) (s := {α}) (hS := hα.symm)
      (φ₁ := (σ : K →ₐ[ℚ] K).comp (⊤ : IntermediateField ℚ K).val)
      (φ₂ := (τ : K →ₐ[ℚ] K).comp (⊤ : IntermediateField ℚ K).val)
      (h := fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; simpa using h)
    ext x
    have := AlgHom.congr_fun key ⟨x, IntermediateField.mem_top⟩
    simpa using this
  have halg : IsAlgebraic ℤ α := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic α)
  obtain ⟨y, hy0, hyI⟩ := halg.exists_integral_multiple
  by_cases hα0 : α = 0
  · exact ⟨1, one_mem _, one_ne_zero, fun σ τ _ => ring_hom_ext_of_surjective_mod σ τ (by simp [hα0])⟩
  · refine ⟨y • α, (mem_integralClosure_iff ℤ K).mpr hyI, smul_ne_zero hy0 hα0, fun σ τ h => ring_hom_ext_of_surjective_mod σ τ ?_⟩
    simp only [map_zsmul] at h
    exact smul_right_injective K hy0 h

section NF
variable [NumberField K] [IsGalois ℚ K] [DecidableEq K]

theorem scaled_inverse_denominator_integral (h_le_1061 : Finset K) (hint : ∀ ν ∈ h_le_1061, ν ∈ integralClosure ℤ K) :
    ∃ padic_field_derivation : ℤ, padic_field_derivation ≠ 0 ∧ ∀ ν ∈ h_le_1061, (padic_field_derivation : K) * (BoundedTranscendenceData h_le_1061 ν)⁻¹ ∈ integralClosure ℤ K := by
  classical
  have h_mem_562 : ∀ ν ∈ h_le_1061, BoundedTranscendenceData h_le_1061 ν ∈ integralClosure ℤ K := fun ν hν =>
    prod_mem fun μ hμ => sub_mem (hint ν hν) (hint μ (Finset.mem_of_mem_erase hμ))
  set P := ∏ ν ∈ h_le_1061, BoundedTranscendenceData h_le_1061 ν with h_loc_20177
  have h_mem_2304 : P ∈ integralClosure ℤ K := prod_mem h_mem_562
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ν _ => transcendence_factor_ne_zero
  have hnI : IsIntegral ℤ (Algebra.norm ℚ P) := Algebra.isIntegral_norm ℚ ((mem_integralClosure_iff ℤ K).mp h_mem_2304)
  obtain ⟨padic_field_derivation, hD0⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnI
  have e : (padic_field_derivation : K) = P * ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P := by
    have h1 := Algebra.norm_eq_prod_automorphisms ℚ P
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 1), ← hD0] at h1
    simpa using h1
  refine ⟨padic_field_derivation, ?_, fun ν hν => ?_⟩
  · intro h
    rw [h] at hD0
    exact hP0 (by simpa using hD0.symm)
  · have component_mul_projection_apply : P = BoundedTranscendenceData h_le_1061 ν * ∏ μ ∈ h_le_1061.erase ν, BoundedTranscendenceData h_le_1061 μ := (Finset.mul_prod_erase _ _ hν).symm
    have eva_108 : BoundedTranscendenceData h_le_1061 ν ≠ 0 := transcendence_factor_ne_zero
    rw [e]
    have : P * (∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P) * (BoundedTranscendenceData h_le_1061 ν)⁻¹ =
        (∏ μ ∈ h_le_1061.erase ν, BoundedTranscendenceData h_le_1061 μ) * (∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P) := by
      nth_rewrite 1 [component_mul_projection_apply]; field_simp
    rw [this]
    exact mul_mem (prod_mem fun μ hμ => h_mem_562 μ (Finset.mem_of_mem_erase hμ))
      (prod_mem fun σ _ => automorphism_mem_integral_closure σ h_mem_2304)

end NF

section Num_100
variable (p : ℕ) (s : K)
def Num_100 (z : K) : Prop :=
  z ≠ 0 ∧ (∃ r ∈ LieRepresentationData (K := K) p, z = 1 + s * r) ∧ ∃ r ∈ LieRepresentationData (K := K) p, z⁻¹ = 1 + s * r
variable {p s}
theorem prime_power_window_one (hp : p.Prime) : Num_100 p s (1 : K) :=
  ⟨one_ne_zero, ⟨0, integral_closure_mem_lie_data hp (zero_mem _), by simp⟩, ⟨0, integral_closure_mem_lie_data hp (zero_mem _), by simp⟩⟩
theorem prime_power_window_mul (hp : p.Prime) (hs : s ∈ LieRepresentationData (K := K) p) {z w : K} (hz : Num_100 p s z) (hw : Num_100 p s w) :
    Num_100 p s (z * w) := by
  obtain ⟨h_loc_8439, ⟨a, ha, complex_linear_part_basis⟩, ⟨a', ha', ea'⟩⟩ := hz
  obtain ⟨hw0, ⟨b, hb, antilinear_part_eq⟩, ⟨b', hb', eb'⟩⟩ := hw
  refine ⟨mul_ne_zero h_loc_8439 hw0, ⟨a + b + s * a * b, ?_, ?_⟩, ⟨a' + b' + s * a' * b', ?_, ?_⟩⟩
  · exact prime_representation_relation hp (prime_representation_relation hp ha hb) (prime_integrality_relation hp (prime_integrality_relation hp hs ha) hb)
  · rw [complex_linear_part_basis, antilinear_part_eq]; ring
  · exact prime_representation_relation hp (prime_representation_relation hp ha' hb') (prime_integrality_relation hp (prime_integrality_relation hp hs ha') hb')
  · rw [mul_inv, ea', eb']; ring
theorem prime_power_window_inv {z : K} (hz : Num_100 p s z) : Num_100 p s z⁻¹ := by
  obtain ⟨h_loc_8439, h1, h2⟩ := hz
  exact ⟨inv_ne_zero h_loc_8439, h2, by rw [inv_inv]; exact h1⟩
theorem exponential_term_dominance (hp : p.Prime) (hs : s ∈ LieRepresentationData (K := K) p) {z : K} (hz : Num_100 p s z) (k : ℕ) :
    Num_100 p s (z ^ k) := by
  induction k with
  | zero => simpa using prime_power_window_one hp
  | succ k ih => rw [pow_succ]; exact prime_power_window_mul hp hs ih hz
theorem prime_local_membership_condition (hp : p.Prime) (hs : s ∈ LieRepresentationData (K := K) p) {z : K} (hz : Num_100 p s z) (k : ℤ) :
    Num_100 p s (z ^ k) := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simpa using exponential_term_dominance hp hs hz m
  · rw [zpow_neg, zpow_natCast]; exact prime_power_window_inv (exponential_term_dominance hp hs hz m)
theorem window_multiset_prod (hp : p.Prime) (hs : s ∈ LieRepresentationData (K := K) p) {ι : Type} (t : Finset ι) (f : ι → K)
    (h : ∀ i ∈ t, Num_100 p s (f i)) : Num_100 p s (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using prime_power_window_one hp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi]
    exact prime_power_window_mul hp hs (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Num_100
end

section Char
open Polynomial
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [DecidableEq K]

theorem exists_galois_stable_coefficients {p : ℕ} (hp : p.Prime) (h_le_1061 : Finset K) (h0 : (0 : K) ∈ h_le_1061)
    (hint : ∀ ν ∈ h_le_1061, ν ∈ integralClosure ℤ K)
    (hstab : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν, ν ∈ h_le_1061 ↔ σ ν ∈ h_le_1061) :
    ∃ c : K → K, c 0 = 1 ∧ (∀ ν ∈ h_le_1061, c ν ≠ 0) ∧ (∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ h_le_1061, σ (c ν) = c (σ ν)) ∧
      (∀ a ∈ h_le_1061, ∀ b ∈ h_le_1061, a + b ∈ h_le_1061 → c (a + b) = c a * c b) ∧
      (∀ ν ∈ h_le_1061, ν ≠ 0 → ∀ k : ℕ, 0 < k → c ν ^ k ≠ 1) ∧
      (∀ ν ∈ h_le_1061, (c ν - 1) * (BoundedTranscendenceData h_le_1061 ν)⁻¹ ∈ LieRepresentationData (K := K) p ∧ ((c ν)⁻¹ - 1) * (BoundedTranscendenceData h_le_1061 ν)⁻¹ ∈ LieRepresentationData (K := K) p) := by
  classical
  obtain ⟨e, he0, log_height_add_le_of_finrank_le, eva_108⟩ := exists_additive_nonvanishing_map h_le_1061
  obtain ⟨x0, h_arg_14197, h_ne_zero_63, hinj⟩ := exists_automorphism_determining_element (K := K)
  obtain ⟨padic_field_derivation, h_loc_9954, hD0⟩ := scaled_inverse_denominator_integral h_le_1061 hint
  have hW : 0 < NumberField.Units.torsionOrder K := NumberField.Units.torsionOrder_pos (K := K)
  have hT : ∀ ν ∈ h_le_1061.erase 0, ∃ T : Finset K, ∀ s : K, (∀ σ : K ≃ₐ[ℚ] K, 1 + s * σ x0 ≠ 0) →
      ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) = 1 → s ∈ T := by
    intro ν hν
    obtain ⟨h_loc_5653, h_arg_11276⟩ := Finset.mem_erase.mp hν
    exact finite_exceptional_product_parameters (fun σ : K ≃ₐ[ℚ] K => σ x0) hinj (fun σ => (map_ne_zero σ).mpr h_ne_zero_63)
      (fun σ => (NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) 1
      (mul_ne_zero (by exact_mod_cast hW.ne') (by simpa using eva_108 ν h_arg_11276 h_loc_5653))
  choose! T h_arg_883 using hT
  have h_loc_21698 : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_loc_10820 : Function.Injective (fun j : ℕ => (p : K) * ((padic_field_derivation * (j : ℤ) : ℤ) : K)) := by
    intro j j' h
    have h1 : ((padic_field_derivation * (j : ℤ) : ℤ) : K) = ((padic_field_derivation * (j' : ℤ) : ℤ) : K) := mul_left_cancel₀ h_loc_21698 h
    have h2 : padic_field_derivation * (j : ℤ) = padic_field_derivation * (j' : ℤ) := Int.cast_injective h1
    exact_mod_cast mul_left_cancel₀ h_loc_9954 h2
  obtain ⟨_, ⟨j, rfl⟩, h_le_4432⟩ :=
    Set.Infinite.exists_notMem_finset (Set.infinite_range_of_injective h_loc_10820) ((h_le_1061.erase 0).biUnion T)
  set m : ℤ := padic_field_derivation * (j : ℤ) with hm
  set s : K := (p : K) * (m : K) with hs
  have h_loc_20974 : ∀ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ≠ 0 ∧ (1 + s * σ x0)⁻¹ ∈ LieRepresentationData (K := K) p :=
    fun σ => one_add_prime_mul_inv_mem hp m (automorphism_mem_integral_closure σ h_arg_14197)
  have h_lt_54 : s ∈ LieRepresentationData (K := K) p :=
    integral_closure_mem_lie_data hp (mul_mem (Subalgebra.natCast_mem _ p) (Subalgebra.intCast_mem _ m))
  have hlo_168 : ∀ σ : K ≃ₐ[ℚ] K, Num_100 p s (1 + s * σ x0) := by
    intro σ
    obtain ⟨h1, h2⟩ := h_loc_20974 σ
    refine ⟨h1, ⟨σ x0, integral_closure_mem_lie_data hp (automorphism_mem_integral_closure σ h_arg_14197), rfl⟩,
      ⟨-(σ x0) * (1 + s * σ x0)⁻¹, prime_integrality_relation hp (number_field_integrality_of_mem (integral_closure_mem_lie_data hp (automorphism_mem_integral_closure σ h_arg_14197))) h2, ?_⟩⟩
    field_simp; ring
  let c : K → K := fun ν => ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ e (σ⁻¹ ν)
  have h_loc_10356 : ∀ ν, Num_100 p s (c ν) := fun ν =>
    window_multiset_prod hp h_lt_54 _ _ fun σ _ => prime_local_membership_condition hp h_lt_54 (hlo_168 σ) _
  refine ⟨c, ?_, fun ν _ => (h_loc_10356 ν).1, ?_, ?_, ?_, ?_⟩
  · simp [c, he0]
  · intro τ ν hν
    simp only [c, map_prod, map_zpow₀]
    have h1 : ∀ σ : K ≃ₐ[ℚ] K, τ (1 + s * σ x0) = 1 + s * (τ * σ) x0 := by
      intro σ; simp [hs, AlgEquiv.mul_apply]
    have hinv : ∀ σ : K ≃ₐ[ℚ] K, (τ * σ)⁻¹ (τ ν) = σ⁻¹ ν := by
      intro σ
      rw [mul_inv_rev, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply τ⁻¹ τ, inv_mul_cancel, AlgEquiv.one_apply]
    simp only [h1]
    exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun σ => by rw [Equiv.coe_mulLeft, hinv])
  · intro a ha b hb hab
    simp only [c, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [map_add, log_height_add_le_of_finrank_le _ ((hstab σ⁻¹ a).mp ha) _ ((hstab σ⁻¹ b).mp hb)
      (by rw [← map_add]; exact (hstab σ⁻¹ _).mp hab), zpow_add₀ (h_loc_20974 σ).1]
  · intro ν hν h_loc_5653 k hk ten_101
    have polynomial_condition_6 : c ν ^ NumberField.Units.torsionOrder K = 1 := pow_torsion_order_eq_one_1 hk ten_101
    have hν' : ν ∈ h_le_1061.erase 0 := Finset.mem_erase.mpr ⟨h_loc_5653, hν⟩
    have height_bound_prod : ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) = 1 := by
      have e1 : ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) =
          c ν ^ NumberField.Units.torsionOrder K := by
        simp only [c, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun σ _ => ?_
        rw [mul_comm (NumberField.Units.torsionOrder K : ℤ), zpow_mul, zpow_natCast]
      rw [e1, polynomial_condition_6]
    exact h_le_4432 (Finset.mem_biUnion.mpr ⟨ν, hν', h_arg_883 ν hν' s (fun σ => (h_loc_20974 σ).1) height_bound_prod⟩)
  · intro ν hν
    obtain ⟨_, ⟨r, hr, eval_append_rename_right⟩, ⟨r', hr', h_arg_7927⟩⟩ := h_loc_10356 ν
    have hD : (padic_field_derivation : K) * (BoundedTranscendenceData h_le_1061 ν)⁻¹ ∈ LieRepresentationData (K := K) p := integral_closure_mem_lie_data hp (hD0 ν hν)
    have key : ∀ r ∈ LieRepresentationData (K := K) p, (s * r) * (BoundedTranscendenceData h_le_1061 ν)⁻¹ ∈ LieRepresentationData (K := K) p := by
      intro r hr
      have : (s * r) * (BoundedTranscendenceData h_le_1061 ν)⁻¹ = ((p : K) * (j : K)) * r * ((padic_field_derivation : K) * (BoundedTranscendenceData h_le_1061 ν)⁻¹) := by
        rw [hs, hm]; push_cast; ring
      rw [this]
      exact prime_integrality_relation hp (prime_integrality_relation hp (integral_closure_mem_lie_data hp (mul_mem (Subalgebra.natCast_mem _ p)
        (Subalgebra.natCast_mem _ j))) hr) hD
    constructor
    · rw [eval_append_rename_right, add_sub_cancel_left]; exact key r hr
    · rw [h_arg_7927, add_sub_cancel_left]; exact key r' hr'

end Char

section Mat
open Polynomial Matrix
variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}

theorem laurent_specialization_comparison (b : K) (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) : (b • M) *ᵥ v = b • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem aeval_mul_vec_of_eigenvector_2 (A : Matrix (Fin n) (Fin n) K) (P : K[X]) (v : Fin n → K) (κ : K)
    (h : A *ᵥ v = κ • v) : aeval A P *ᵥ v = P.eval κ • v := by
  have hk : ∀ k : ℕ, (A ^ k) *ᵥ v = κ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Matrix.add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, eval_monomial]
    rw [laurent_specialization_comparison, hk, smul_smul]

def RationalMatrixFamilyBounds (h_le_1061 : Finset K) (ν : K) : K[X] := C (BoundedTranscendenceData h_le_1061 ν)⁻¹ * PadicComplexValuation h_le_1061 ν

theorem eval_lagrange_basis {h_le_1061 : Finset K} {ν ν' : K} (hν' : ν' ∈ h_le_1061) :
    (RationalMatrixFamilyBounds h_le_1061 ν).eval ν' = if ν' = ν then 1 else 0 := by
  unfold RationalMatrixFamilyBounds
  split_ifs with h
  · subst h; rw [eval_mul, eval_C, eval_lagrange_numerator_self]; exact inv_mul_cancel₀ transcendence_factor_ne_zero
  · rw [eval_mul, eval_lagrange_numerator_ne hν' h, mul_zero]

variable (A : Matrix (Fin n) (Fin n) K) (Ω h_le_1061 : Finset K)
  (int_109 : ∀ P : K[X], (∀ ν ∈ Ω, P.eval ν = 0) → aeval A P = 0) (hsub : Ω ⊆ h_le_1061)
include int_109 hsub

theorem sum_aeval_projectors_eq_one : ∑ ν ∈ h_le_1061, aeval A (RationalMatrixFamilyBounds h_le_1061 ν) = 1 := by
  have h := int_109 (∑ ν ∈ h_le_1061, RationalMatrixFamilyBounds h_le_1061 ν - 1) (fun ν' hν' => by
    rw [eval_sub, eval_finset_sum, eval_one, Finset.sum_congr rfl (fun ν _ => eval_lagrange_basis (hsub hν')),
      Finset.sum_ite_eq h_le_1061 ν' (fun _ => (1 : K)), if_pos (hsub hν'), sub_self])
  rw [map_sub, map_sum, map_one, sub_eq_zero] at h
  exact h

theorem proj_eval_witt (P : K[X]) {ν : K} (hν : ν ∈ h_le_1061) :
    aeval A P * aeval A (RationalMatrixFamilyBounds h_le_1061 ν) = P.eval ν • aeval A (RationalMatrixFamilyBounds h_le_1061 ν) := by
  have h := int_109 ((P - C (P.eval ν)) * RationalMatrixFamilyBounds h_le_1061 ν) (fun ν' hν' => by
    rw [eval_mul, eval_lagrange_basis (hsub hν')]
    split_ifs with h
    · subst h; simp
    · simp)
  rw [map_mul, map_sub, aeval_C, sub_mul, sub_eq_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul] at h
  exact h

theorem sum_spectral_projections_eq_self (x : Fin n → K) : x = ∑ ν ∈ h_le_1061, aeval A (RationalMatrixFamilyBounds h_le_1061 ν) *ᵥ x := by
  rw [← Matrix.sum_mulVec, sum_aeval_projectors_eq_one A Ω h_le_1061 int_109 hsub, Matrix.one_mulVec]

theorem aeval_mul_vec_lagrange_projector (P : K[X]) {ν : K} (hν : ν ∈ h_le_1061) (x : Fin n → K) :
    aeval A P *ᵥ (aeval A (RationalMatrixFamilyBounds h_le_1061 ν) *ᵥ x) = P.eval ν • (aeval A (RationalMatrixFamilyBounds h_le_1061 ν) *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, proj_eval_witt A Ω h_le_1061 int_109 hsub P hν, laurent_specialization_comparison]

theorem spectral_projection_eigenvector {ν : K} (hν : ν ∈ h_le_1061) (x : Fin n → K) :
    A *ᵥ (aeval A (RationalMatrixFamilyBounds h_le_1061 ν) *ᵥ x) = ν • (aeval A (RationalMatrixFamilyBounds h_le_1061 ν) *ᵥ x) := by
  have := aeval_mul_vec_lagrange_projector A Ω h_le_1061 int_109 hsub X hν x
  simpa using this

theorem eigenvector_eq_zero_outside_spectrum {w : Fin n → K} {κ : K} (hw : A *ᵥ w = κ • w) (hκ : κ ∉ Ω) : w = 0 := by
  have h := int_109 (∏ ν ∈ Ω, (X - C ν)) (fun ν hν => by
    rw [eval_prod]; exact Finset.prod_eq_zero hν (by simp))
  have h2 := aeval_mul_vec_of_eigenvector_2 A (∏ ν ∈ Ω, (X - C ν)) w κ hw
  rw [h, Matrix.zero_mulVec, eval_prod] at h2
  have eva_108 : ∏ ν ∈ Ω, eval κ (X - C ν) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro ν hν; simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (fun e => hκ (e ▸ hν))
  exact (smul_eq_zero.mp h2.symm).resolve_left eva_108

theorem commutator_expansion_derivation (c : K → K) (hmul : ∀ a ∈ h_le_1061, ∀ b ∈ h_le_1061, a + b ∈ Ω → c (a + b) = c a * c b)
    (exists_integral_commutator_expansion : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (has_deriv_at_radial_eval : ∀ x y, A *ᵥ exists_integral_commutator_expansion x y = exists_integral_commutator_expansion (A *ᵥ x) y + exists_integral_commutator_expansion x (A *ᵥ y)) (x y : Fin n → K) :
    aeval A (exists_polynomial_on_weight_spaces h_le_1061 c) *ᵥ exists_integral_commutator_expansion x y = exists_integral_commutator_expansion (aeval A (exists_polynomial_on_weight_spaces h_le_1061 c) *ᵥ x) (aeval A (exists_polynomial_on_weight_spaces h_le_1061 c) *ᵥ y) := by
  set θ := aeval A (exists_polynomial_on_weight_spaces h_le_1061 c)
  set π := fun ν => aeval A (RationalMatrixFamilyBounds h_le_1061 ν)
  have hx := sum_spectral_projections_eq_self A Ω h_le_1061 int_109 hsub x
  have hy := sum_spectral_projections_eq_self A Ω h_le_1061 int_109 hsub y
  have hθπ : ∀ ν ∈ h_le_1061, ∀ z, θ *ᵥ (π ν *ᵥ z) = c ν • (π ν *ᵥ z) := by
    intro ν hν z; rw [aeval_mul_vec_lagrange_projector A Ω h_le_1061 int_109 hsub _ hν, eval_weight_interpolant c hν]
  have term : ∀ a ∈ h_le_1061, ∀ b ∈ h_le_1061, θ *ᵥ exists_integral_commutator_expansion (π a *ᵥ x) (π b *ᵥ y) = (c a * c b) • exists_integral_commutator_expansion (π a *ᵥ x) (π b *ᵥ y) := by
    intro a ha b hb
    have hw : A *ᵥ exists_integral_commutator_expansion (π a *ᵥ x) (π b *ᵥ y) = (a + b) • exists_integral_commutator_expansion (π a *ᵥ x) (π b *ᵥ y) := by
      rw [has_deriv_at_radial_eval, spectral_projection_eigenvector A Ω h_le_1061 int_109 hsub ha, spectral_projection_eigenvector A Ω h_le_1061 int_109 hsub hb, map_smul, LinearMap.smul_apply,
        map_smul, add_smul]
    by_cases hab : a + b ∈ Ω
    · rw [aeval_mul_vec_of_eigenvector_2 A _ _ _ hw, eval_weight_interpolant c (hsub hab), hmul a ha b hb hab]
    · rw [eigenvector_eq_zero_outside_spectrum A Ω h_le_1061 int_109 hsub hw hab]; simp
  have smooth_bilinear_compact_bound : ∀ f g : K → Fin n → K, exists_integral_commutator_expansion (∑ a ∈ h_le_1061, f a) (∑ b ∈ h_le_1061, g b) = ∑ a ∈ h_le_1061, ∑ b ∈ h_le_1061, exists_integral_commutator_expansion (f a) (g b) := by
    intro f g
    rw [show exists_integral_commutator_expansion (∑ a ∈ h_le_1061, f a) = ∑ a ∈ h_le_1061, exists_integral_commutator_expansion (f a) from map_sum exists_integral_commutator_expansion f h_le_1061, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun a _ => map_sum (exists_integral_commutator_expansion (f a)) g h_le_1061
  have e1 : θ *ᵥ exists_integral_commutator_expansion x y = ∑ a ∈ h_le_1061, ∑ b ∈ h_le_1061, (c a * c b) • exists_integral_commutator_expansion (π a *ᵥ x) (π b *ᵥ y) := by
    conv_lhs => rw [hx, hy]
    rw [smooth_bilinear_compact_bound, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun b hb => term a ha b hb
  have e2 : exists_integral_commutator_expansion (θ *ᵥ x) (θ *ᵥ y) = ∑ a ∈ h_le_1061, ∑ b ∈ h_le_1061, (c a * c b) • exists_integral_commutator_expansion (π a *ᵥ x) (π b *ᵥ y) := by
    conv_lhs => rw [hx, hy]
    rw [Matrix.mulVec_sum, Matrix.mulVec_sum, smooth_bilinear_compact_bound]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [hθπ a ha, hθπ b hb, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  rw [e1, e2]

theorem aeval_weight_polynomial_mul_inverse (c : K → K) (hc : ∀ ν ∈ h_le_1061, c ν ≠ 0) :
    aeval A (exists_polynomial_on_weight_spaces h_le_1061 c) * aeval A (exists_polynomial_on_weight_spaces h_le_1061 (fun ν => (c ν)⁻¹)) = 1 := by
  have h := int_109 (exists_polynomial_on_weight_spaces h_le_1061 c * exists_polynomial_on_weight_spaces h_le_1061 (fun ν => (c ν)⁻¹) - 1) (fun ν hν => by
    rw [eval_sub, eval_mul, eval_weight_interpolant c (hsub hν), eval_weight_interpolant _ (hsub hν), eval_one,
      mul_inv_cancel₀ (hc ν (hsub hν)), sub_self])
  rwa [map_sub, map_mul, map_one, sub_eq_zero] at h

theorem polynomial_pow_fix_iff_mul_vec_zero (c : K → K) (h0 : (0 : K) ∈ h_le_1061) (hc0 : c 0 = 1)
    (scaled_root_bound : ∀ ν ∈ h_le_1061, ν ≠ 0 → ∀ k : ℕ, 0 < k → c ν ^ k ≠ 1) (k : ℕ) (hk : 0 < k) (a : Fin n → K) :
    aeval A (exists_polynomial_on_weight_spaces h_le_1061 c) ^ k *ᵥ a = a ↔ A *ᵥ a = 0 := by
  constructor
  · intro h
    have hπ : ∀ μ ∈ h_le_1061, μ ≠ 0 → aeval A (RationalMatrixFamilyBounds h_le_1061 μ) *ᵥ a = 0 := by
      intro μ hμ hμ0
      have e1 : aeval A (RationalMatrixFamilyBounds h_le_1061 μ) * aeval A (exists_polynomial_on_weight_spaces h_le_1061 c) ^ k = (c μ) ^ k • aeval A (RationalMatrixFamilyBounds h_le_1061 μ) := by
        rw [← map_pow, ← map_mul, mul_comm, map_mul, proj_eval_witt A Ω h_le_1061 int_109 hsub _ hμ, eval_pow, eval_weight_interpolant c hμ]
      have e2 := congrArg (fun M => M *ᵥ a) e1
      simp only [← Matrix.mulVec_mulVec, h, laurent_specialization_comparison] at e2
      have spe_100 : ((c μ) ^ k - 1) • (aeval A (RationalMatrixFamilyBounds h_le_1061 μ) *ᵥ a) = 0 := by rw [sub_smul, one_smul, ← e2, sub_self]
      exact (smul_eq_zero.mp spe_100).resolve_left (sub_ne_zero.mpr (scaled_root_bound μ hμ hμ0 k hk))
    have ha : a = aeval A (RationalMatrixFamilyBounds h_le_1061 0) *ᵥ a := by
      conv_lhs => rw [sum_spectral_projections_eq_self A Ω h_le_1061 int_109 hsub a]
      rw [Finset.sum_eq_single (0 : K)]
      · intro μ hμ hμ0; exact hπ μ hμ hμ0
      · intro h; exact absurd h0 h
    rw [ha, spectral_projection_eigenvector A Ω h_le_1061 int_109 hsub h0, zero_smul]
  · intro h
    have h1 : aeval A (exists_polynomial_on_weight_spaces h_le_1061 c) *ᵥ a = a := by
      rw [aeval_mul_vec_of_eigenvector_2 A _ a 0 (by rw [h, zero_smul]), eval_weight_interpolant c h0, hc0, one_smul]
    clear hk
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h1, ih]

end Mat

section Core
open Polynomial Matrix
variable {n : ℕ}

theorem map_matrix_of_id_eq_map {K : Type} [Field K] [Algebra ℚ K] (A : Matrix (Fin n) (Fin n) ℚ) :
    (Algebra.ofId ℚ K).mapMatrix A = A.map (algebraMap ℚ K) := by
  ext i j; simp

theorem aeval_map_rat_matrix {K : Type} [Field K] [Algebra ℚ K] (A : Matrix (Fin n) (Fin n) ℚ) (q : ℚ[X]) :
    aeval (A.map (algebraMap ℚ K)) (q.map (algebraMap ℚ K)) = (aeval A q).map (algebraMap ℚ K) := by
  rw [aeval_map_algebraMap, ← map_matrix_of_id_eq_map, Polynomial.aeval_algHom_apply, map_matrix_of_id_eq_map]

theorem aeval_on_minpoly_roots {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K] (A : Matrix (Fin n) (Fin n) ℚ)
    (hsep : (minpoly ℚ A).Separable) (h_loc_18939 : Splits ((minpoly ℚ A).map (algebraMap ℚ K))) :
    ∀ P : K[X], (∀ ν ∈ ((minpoly ℚ A).map (algebraMap ℚ K)).roots.toFinset, P.eval ν = 0) →
      aeval (A.map (algebraMap ℚ K)) P = 0 := by
  set complex_function_space := (minpoly ℚ A).map (algebraMap ℚ K) with hfK
  have h_monic_17 : complex_function_space.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral A)).map _
  have hnd : complex_function_space.roots.Nodup := nodup_roots hsep.map
  have height_bound_prod : complex_function_space = (complex_function_space.roots.map fun a => X - C a).prod := h_loc_18939.eq_prod_roots_of_monic h_monic_17
  have eq_zero_of_rat_mul_integral : aeval (A.map (algebraMap ℚ K)) complex_function_space = 0 := by
    rw [hfK, aeval_map_rat_matrix, minpoly.aeval, Matrix.map_zero _ (map_zero _)]
  intro P hP
  by_cases hP0 : P = 0
  · simp [hP0]
  have hdvd : complex_function_space ∣ P := by
    rw [height_bound_prod]
    refine (Multiset.prod_X_sub_C_dvd_iff_le_roots hP0 _).mpr ?_
    rw [Multiset.le_iff_subset hnd]
    intro ν hν
    exact (mem_roots hP0).mpr (hP ν (Multiset.mem_toFinset.mpr hν))
  obtain ⟨Q, hQ⟩ := hdvd
  rw [hQ, map_mul, eq_zero_of_rat_mul_integral, zero_mul]

theorem mem_mapped_roots_iff_aut {K : Type} [Field K] [Algebra ℚ K] (f : ℚ[X]) (hf : f ≠ 0) (σ : K ≃ₐ[ℚ] K) (ν : K) :
    ν ∈ (f.map (algebraMap ℚ K)).roots ↔ σ ν ∈ (f.map (algebraMap ℚ K)).roots := by
  rw [mem_roots_map hf, mem_roots_map hf, ← aeval_def, ← aeval_def, Polynomial.aeval_algHom_apply]
  exact ⟨fun h => by rw [h, map_zero], fun h => σ.injective (by rw [h, map_zero])⟩

theorem integral_of_integer_matrix_minpoly_root {K : Type} [Field K] [Algebra ℚ K] (B : Matrix (Fin n) (Fin n) ℤ) (ν : K)
    (hν : ν ∈ ((minpoly ℚ (B.map (Int.cast : ℤ → ℚ))).map (algebraMap ℚ K)).roots) :
    ν ∈ integralClosure ℤ K := by
  set A := B.map (Int.cast : ℤ → ℚ)
  have eq_zero_of_rat_mul_integral : minpoly ℚ A ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)
  have hch : aeval A (B.charpoly) = 0 := by
    have h1 := Polynomial.aeval_algHom_apply (Algebra.ofId ℤ ℚ).mapMatrix B B.charpoly
    rw [Matrix.aeval_self_charpoly, map_zero] at h1
    have h2 : (Algebra.ofId ℤ ℚ).mapMatrix B = A := by ext i j; simp [A]
    rwa [h2] at h1
  have hdvd : minpoly ℚ A ∣ B.charpoly.map (algebraMap ℤ ℚ) := by
    apply minpoly.dvd; rw [aeval_map_algebraMap]; exact hch
  rw [mem_roots_map eq_zero_of_rat_mul_integral, ← aeval_def] at hν
  obtain ⟨Q, hQ⟩ := hdvd
  have h3 : aeval ν (B.charpoly.map (algebraMap ℤ ℚ)) = 0 := by rw [hQ, map_mul, hν, zero_mul]
  rw [aeval_map_algebraMap] at h3
  exact (mem_integralClosure_iff ℤ K).mpr ⟨B.charpoly, Matrix.charpoly_monic B, by rw [← aeval_def]; exact h3⟩

variable (L : IntegralLieBracket n)

theorem map_matrix_ad (K : Type) [Field K] [Algebra ℚ K] (x : Fin n → ℚ) :
    (ad L ℚ x).map (algebraMap ℚ K) = ad L K (fun i => algebraMap ℚ K (x i)) := by
  ext a b; simp [ad_apply_eq_sum, Matrix.map_apply, map_sum, map_mul]

theorem ad_int_cast_rat (t : Fin n → ℤ) : ad L ℚ (fun i => (t i : ℚ)) = (ad L ℤ t).map (Int.cast : ℤ → ℚ) := by
  ext a b; simp [ad_apply_eq_sum, Matrix.map_apply]

theorem rat_mem_local_of_not_dvd_den {p : ℕ} {q : ℚ} (h : ¬ p ∣ q.den) : q ∈ LieRepresentationData (K := ℚ) p := by
  refine ⟨q.den, h, ?_⟩
  have : (q.den : ℚ) * q = (q.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num q
  rw [this]; exact Subalgebra.intCast_mem _ _

theorem exists_quartic_duplication_matrix (p : ℕ) (hp : p.Prime) (t : Fin n → ℤ)
    (finite_place_sum_of_projective_image : Squarefree (minpoly ℚ (ad L ℚ (fun i => (t i : ℚ))))) :
    ∃ g g' : ℚ[X], aeval (ad L ℚ (fun i => (t i : ℚ))) g * aeval (ad L ℚ (fun i => (t i : ℚ))) g' = 1 ∧
      g.eval 0 = 1 ∧ g'.eval 0 = 1 ∧ (∀ k, ¬ p ∣ (g.coeff k).den) ∧ (∀ k, ¬ p ∣ (g'.coeff k).den) ∧
      (∀ x v : Fin n → ℚ, aeval (ad L ℚ (fun i => (t i : ℚ))) g *ᵥ (ad L ℚ x *ᵥ v) =
        ad L ℚ (aeval (ad L ℚ (fun i => (t i : ℚ))) g *ᵥ x) *ᵥ (aeval (ad L ℚ (fun i => (t i : ℚ))) g *ᵥ v)) ∧
      (∀ x v : Fin n → ℚ, aeval (ad L ℚ (fun i => (t i : ℚ))) g' *ᵥ (ad L ℚ x *ᵥ v) =
        ad L ℚ (aeval (ad L ℚ (fun i => (t i : ℚ))) g' *ᵥ x) *ᵥ (aeval (ad L ℚ (fun i => (t i : ℚ))) g' *ᵥ v)) ∧
      (∀ m : ℕ, 0 < m → ∀ a, aeval (ad L ℚ (fun i => (t i : ℚ))) g ^ m *ᵥ a = a ↔
        ad L ℚ (fun i => (t i : ℚ)) *ᵥ a = 0) := by
  classical
  set A := ad L ℚ (fun i => (t i : ℚ)) with hA
  set f := minpoly ℚ A with h_arg_5757
  have hsep : f.Separable := by
    first
    | exact PerfectField.separable_iff_squarefree.mpr finite_place_sum_of_projective_image
    | exact separable_iff_squarefree.mpr finite_place_sum_of_projective_image
    | exact Polynomial.separable_iff_squarefree.mpr finite_place_sum_of_projective_image
  have eq_zero_of_rat_mul_integral : f ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)
  let K := f.SplittingField
  haveI : NumberField K := ⟨⟩
  haveI : IsGalois ℚ K := IsGalois.of_separable_splitting_field hsep
  set Ω : Finset K := (f.map (algebraMap ℚ K)).roots.toFinset with h_mem_2487
  set h_le_1061 : Finset K := insert 0 Ω with h_ne_zero_348
  have hsub : Ω ⊆ h_le_1061 := Finset.subset_insert _ _
  have h0 : (0 : K) ∈ h_le_1061 := Finset.mem_insert_self _ _
  have hstab : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν, ν ∈ h_le_1061 ↔ σ ν ∈ h_le_1061 := by
    intro σ ν
    simp only [h_ne_zero_348, h_mem_2487, Finset.mem_insert, Multiset.mem_toFinset]
    rw [← mem_mapped_roots_iff_aut f eq_zero_of_rat_mul_integral σ ν, map_eq_zero_iff σ σ.injective]
  have hint : ∀ ν ∈ h_le_1061, ν ∈ integralClosure ℤ K := by
    intro ν hν
    rcases Finset.mem_insert.mp hν with h | h
    · rw [h]; exact zero_mem _
    · have hAB : A = (ad L ℤ t).map (Int.cast : ℤ → ℚ) := by rw [hA]; exact ad_int_cast_rat L t
      have h' : ν ∈ ((minpoly ℚ ((ad L ℤ t).map (Int.cast : ℤ → ℚ))).map (algebraMap ℚ K)).roots := by
        rw [← hAB]; simpa [h_mem_2487, h_arg_5757] using h
      exact integral_of_integer_matrix_minpoly_root (ad L ℤ t) ν h'
  obtain ⟨c, hc0, h_loc_1941, h_loc_5494, h_loc_18593, h_arg_2045, hcR⟩ := exists_galois_stable_coefficients hp h_le_1061 h0 hint hstab
  have log_height_rat_cast_le_1 : ∀ c' : K → K, (∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ h_le_1061, σ (c' ν) = c' (σ ν)) →
      ∃ q : ℚ[X], q.map (algebraMap ℚ K) = exists_polynomial_on_weight_spaces h_le_1061 c' := by
    intro c' hc'
    have hfix : ∀ σ : K ≃ₐ[ℚ] K, (exists_polynomial_on_weight_spaces h_le_1061 c').map (σ.toRingEquiv : K →+* K) = exists_polynomial_on_weight_spaces h_le_1061 c' :=
      fun σ => weight_polynomial_map_aut σ.toRingEquiv (hstab σ) c' (hc' σ)
    have hl : exists_polynomial_on_weight_spaces h_le_1061 c' ∈ lifts (algebraMap ℚ K) := by
      rw [lifts_iff_coeff_lifts]; intro k
      have hk : (exists_polynomial_on_weight_spaces h_le_1061 c').coeff k ∈ (⊥ : IntermediateField ℚ K) := (IsGalois.mem_bot_iff_fixed _).mpr fun σ => by
        have := congrArg (fun P => P.coeff k) (hfix σ); simpa [coeff_map] using this
      exact IntermediateField.mem_bot.mp hk
    exact (mem_lifts _).mp hl
  have h_loc_18811 : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ h_le_1061, σ ((fun ν => (c ν)⁻¹) ν) = (fun ν => (c ν)⁻¹) (σ ν) := by
    intro σ ν hν; simp only [map_inv₀, h_loc_5494 σ ν hν]
  obtain ⟨coordinate_valuation, h_loc_7537⟩ := log_height_rat_cast_le_1 c h_loc_5494
  obtain ⟨h_arg_6704, h_le_1225⟩ := log_height_rat_cast_le_1 _ h_loc_18811
  have h_loc_16179 : ∀ c' : K → K, (∀ ν ∈ h_le_1061, (c' ν - 1) * (BoundedTranscendenceData h_le_1061 ν)⁻¹ ∈ LieRepresentationData (K := K) p) →
      ∀ q : ℚ[X], q.map (algebraMap ℚ K) = exists_polynomial_on_weight_spaces h_le_1061 c' → ∀ k, ¬ p ∣ (q.coeff k).den := by
    intro c' hc' q hq k
    apply rational_prime_integrality (K := K) hp
    have : algebraMap ℚ K (q.coeff k) = (exists_polynomial_on_weight_spaces h_le_1061 c').coeff k := by rw [← hq, coeff_map]
    rw [this]
    simp only [exists_polynomial_on_weight_spaces, coeff_add, coeff_one, finset_sum_coeff, coeff_C_mul]
    refine prime_representation_relation hp ?_ (number_field_integrality_finset hp _ _ fun ν hν => prime_integrality_relation hp (hc' ν hν) (integral_closure_mem_lie_data hp ?_))
    · split_ifs
      · exact integral_closure_mem_lie_data hp (one_mem _)
      · exact integral_closure_mem_lie_data hp (zero_mem _)
    · have hl := valuation_polynomial_lifts (h_le_1061 := h_le_1061) hint ν
      rw [lifts_iff_coeff_lifts] at hl
      obtain ⟨z, hz⟩ := hl k
      rw [← hz]; exact z.2
  have int_109 := aeval_on_minpoly_roots (K := K) A hsep (SplittingField.splits f)
  set h_loc_24847 := A.map (algebraMap ℚ K) with h_arg_4540
  have hAK : h_loc_24847 = ad L K (fun i => (t i : K)) := by
    rw [h_arg_4540, hA, map_matrix_ad]; congr 1 <;> (try funext i) <;> (try simp)
  let exists_integral_commutator_expansion : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) :=
    LinearMap.mk₂ K (fun x y => ad L K x *ᵥ y)
      (fun x x' y => by simp only [ad_add_3, Matrix.add_mulVec])
      (fun a x y => by simp only [ad_smul_of_comm_ring]; exact laurent_specialization_comparison a _ y)
      (fun x y y' => Matrix.mulVec_add _ _ _)
      (fun a x y => Matrix.mulVec_smul _ _ _)
  have h_loc_19016 : ∀ x y, exists_integral_commutator_expansion x y = ad L K x *ᵥ y := fun x y => rfl
  have has_deriv_at_radial_eval : ∀ x y, h_loc_24847 *ᵥ exists_integral_commutator_expansion x y = exists_integral_commutator_expansion (h_loc_24847 *ᵥ x) y + exists_integral_commutator_expansion x (h_loc_24847 *ᵥ y) := by
    intro x y
    simp only [h_loc_19016]
    rw [hAK, ad_bracket_eq_commutator_3, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sub_add_cancel]
  have hmul : ∀ a ∈ h_le_1061, ∀ b ∈ h_le_1061, a + b ∈ Ω → c (a + b) = c a * c b :=
    fun a ha b hb hab => h_loc_18593 a ha b hb (hsub hab)
  have hmul' : ∀ a ∈ h_le_1061, ∀ b ∈ h_le_1061, a + b ∈ Ω → (c (a + b))⁻¹ = (c a)⁻¹ * (c b)⁻¹ :=
    fun a ha b hb hab => by rw [h_loc_18593 a ha b hb (hsub hab), mul_inv]
  have h_inj_71 : Function.Injective (fun v : Fin n → ℚ => fun i => algebraMap ℚ K (v i)) :=
    fun v w h => funext fun i => (algebraMap ℚ K).injective (congrFun h i)
  have h_cont_63 : ∀ (M : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ),
      (fun i => algebraMap ℚ K ((M *ᵥ v) i)) = M.map (algebraMap ℚ K) *ᵥ (fun i => algebraMap ℚ K (v i)) :=
    fun M v => funext fun i => RingHom.map_mulVec _ M v i
  have h_loc_3681 : (aeval A coordinate_valuation).map (algebraMap ℚ K) = aeval h_loc_24847 (exists_polynomial_on_weight_spaces h_le_1061 c) := by
    rw [← h_loc_7537, h_arg_4540, aeval_map_rat_matrix]
  have h_le_3678 : (aeval A h_arg_6704).map (algebraMap ℚ K) = aeval h_loc_24847 (exists_polynomial_on_weight_spaces h_le_1061 (fun ν => (c ν)⁻¹)) := by
    rw [← h_le_1225, h_arg_4540, aeval_map_rat_matrix]
  have h_loc_21347 : ∀ (q : ℚ[X]) (c' : K → K), q.map (algebraMap ℚ K) = exists_polynomial_on_weight_spaces h_le_1061 c' →
      (∀ a ∈ h_le_1061, ∀ b ∈ h_le_1061, a + b ∈ Ω → c' (a + b) = c' a * c' b) →
      ∀ x v : Fin n → ℚ, aeval A q *ᵥ (ad L ℚ x *ᵥ v) = ad L ℚ (aeval A q *ᵥ x) *ᵥ (aeval A q *ᵥ v) := by
    intro q c' hq hm x v
    apply h_inj_71
    have h_loc_11889 : (aeval A q).map (algebraMap ℚ K) = aeval h_loc_24847 (exists_polynomial_on_weight_spaces h_le_1061 c') := by rw [← hq, h_arg_4540, aeval_map_rat_matrix]
    simp only [h_cont_63, map_matrix_ad, h_loc_11889]
    have := commutator_expansion_derivation h_loc_24847 Ω h_le_1061 int_109 hsub c' hm exists_integral_commutator_expansion has_deriv_at_radial_eval (fun i => algebraMap ℚ K (x i)) (fun i => algebraMap ℚ K (v i))
    simp only [h_loc_19016] at this
    rw [this]
  have h_loc_5497 : ∀ (q : ℚ[X]) (c' : K → K), q.map (algebraMap ℚ K) = exists_polynomial_on_weight_spaces h_le_1061 c' → c' 0 = 1 → q.eval 0 = 1 := by
    intro q c' hq h1
    apply (algebraMap ℚ K).injective
    rw [map_one, ← Polynomial.coeff_zero_eq_eval_zero, ← coeff_map, hq, Polynomial.coeff_zero_eq_eval_zero,
      eval_weight_interpolant c' h0, h1]
  refine ⟨coordinate_valuation, h_arg_6704, ?_, h_loc_5497 coordinate_valuation c h_loc_7537 hc0, h_loc_5497 h_arg_6704 _ h_le_1225 (by simp [hc0]),
    h_loc_16179 c (fun ν hν => (hcR ν hν).1) coordinate_valuation h_loc_7537, h_loc_16179 _ (fun ν hν => (hcR ν hν).2) h_arg_6704 h_le_1225,
    h_loc_21347 coordinate_valuation c h_loc_7537 hmul, h_loc_21347 h_arg_6704 _ h_le_1225 hmul', ?_⟩
  · apply Matrix.map_injective (algebraMap ℚ K).injective
    beta_reduce
    rw [Matrix.map_mul, h_loc_3681, h_le_3678, aeval_weight_polynomial_mul_inverse h_loc_24847 Ω h_le_1061 int_109 hsub c h_loc_1941, Matrix.map_one _ (map_zero _) (map_one _)]
  · intro m hm a
    rw [← h_inj_71.eq_iff, ← h_inj_71.eq_iff (b := 0)]
    simp only [h_cont_63, Matrix.map_pow, h_loc_3681]
    have := polynomial_pow_fix_iff_mul_vec_zero h_loc_24847 Ω h_le_1061 int_109 hsub c h0 hc0 h_arg_2045 m hm (fun i => algebraMap ℚ K (a i))
    rw [this]
    simp [h_arg_4540] <;> exact Iff.rfl

end Core

section Dom
open Matrix Polynomial
variable {n : ℕ} (L : IntegralLieBracket n)

theorem ad_zero_1 (R : Type) [CommRing R] : ad L R 0 = 0 := by simp [ad]

theorem ad_apply_single (R : Type) [CommRing R] (l : Fin n) : ad L R (Pi.single l 1) = FilteredCoefficientConditions L R l := by
  rw [ad_eq_sum]; simp [Pi.single_apply]

theorem killing_matrix_dot_eq_trace (a b : Fin n → ℝ) : a ⬝ᵥ (scaled_mul_mem_filtration L ℝ *ᵥ b) = (ad L ℝ a * ad L ℝ b).trace := by
  rw [ad_eq_sum, ad_eq_sum, Finset.sum_mul_sum, Matrix.trace_sum]
  simp only [dotProduct, Matrix.mulVec, pairing_eq_trace_mul, Finset.mul_sum, Matrix.trace_sum, smul_mul_smul_comm,
    Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem killing_congruence_entry_eq_trace (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Mᵀ * scaled_mul_mem_filtration L ℝ * M) i j = (ad L ℝ (fun k => M k i) * ad L ℝ (fun k => M k j)).trace := by
  rw [← killing_matrix_dot_eq_trace]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

local notation "rR" => (algebraMap ℚ ℝ)

theorem map_rat_matrix_mul_1 (M N : Matrix (Fin n) (Fin n) ℚ) : (M * N).map rR = M.map rR * N.map rR :=
  Matrix.map_mul

theorem real_ad_intertwining (θ : Matrix (Fin n) (Fin n) ℚ) (h_linIndep_16 : ∀ x, θ * ad L ℚ x = ad L ℚ (θ *ᵥ x) * θ)
    (x : Fin n → ℝ) : θ.map rR * ad L ℝ x = ad L ℝ (θ.map rR *ᵥ x) * θ.map rR := by
  set h_loc_24370 := θ.map rR
  have hb : ∀ i, h_loc_24370 * FilteredCoefficientConditions L ℝ i = ad L ℝ (fun k => h_loc_24370 k i) * h_loc_24370 := by
    intro i
    have h := congrArg (fun M => M.map rR) (h_linIndep_16 (Pi.single i 1))
    simp only [map_rat_matrix_mul_1, map_matrix_ad] at h
    have e1 : (fun j => rR ((Pi.single i (1 : ℚ) : Fin n → ℚ) j)) = Pi.single i 1 := by
      funext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    have e2 : (fun j => rR ((θ *ᵥ Pi.single i 1) j)) = fun k => h_loc_24370 k i := by
      funext k; simp [h_loc_24370, Matrix.mulVec_single_one]
    rw [e1, e2, ad_apply_single] at h
    exact h
  have h_le_4905 : h_loc_24370 *ᵥ x = ∑ i, x i • (fun k => h_loc_24370 k i) := by
    ext k; simp [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply]
  rw [ad_eq_sum L ℝ x, h_le_4905, ad_sum_1, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ad_smul_of_comm_ring, mul_smul_comm, smul_mul_assoc, hb]

theorem conjugate_pow (θ β X : Matrix (Fin n) (Fin n) ℝ) (h1 : θ * β = 1) (h2 : β * θ = 1) (k : ℕ) :
    (θ * X * β) ^ k = θ * X ^ k * β := by
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc θ * X ^ k * β * (θ * X * β) = θ * X ^ k * (β * θ) * X * β := by simp only [Matrix.mul_assoc]
      _ = θ * (X ^ k * X) * β := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem homogeneous_system_map_aut (θ β : Matrix (Fin n) (Fin n) ℚ) (h_arg_3073 : θ * β = 1) (h_loc_10174 : β * θ = 1)
    (h_linIndep_16 : ∀ x, θ * ad L ℚ x = ad L ℚ (θ *ᵥ x) * θ) (J : Fin n → ℝ) (blo_104 : J ∈ homogeneous_system_of_integral_extension L) :
    θ.map rR *ᵥ J ∈ homogeneous_system_of_integral_extension L := by
  set h_loc_24370 := θ.map rR with h_loc_11596
  set h_loc_7480 := β.map rR with h_mem_1689
  have h1 : h_loc_24370 * h_loc_7480 = 1 := by rw [h_loc_11596, h_mem_1689, ← map_rat_matrix_mul_1, h_arg_3073, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : h_loc_7480 * h_loc_24370 = 1 := by rw [h_loc_11596, h_mem_1689, ← map_rat_matrix_mul_1, h_loc_10174, Matrix.map_one _ (map_zero _) (map_one _)]
  have hconj : ∀ x : Fin n → ℝ, ad L ℝ (h_loc_24370 *ᵥ x) = h_loc_24370 * ad L ℝ x * h_loc_7480 := by
    intro x
    calc ad L ℝ (h_loc_24370 *ᵥ x) = ad L ℝ (h_loc_24370 *ᵥ x) * (h_loc_24370 * h_loc_7480) := by rw [h1, Matrix.mul_one]
      _ = h_loc_24370 * ad L ℝ x * h_loc_7480 := by rw [← Matrix.mul_assoc, ← real_ad_intertwining      L θ h_linIndep_16 x]
  have hK : h_loc_24370ᵀ * scaled_mul_mem_filtration L ℝ * h_loc_24370 = scaled_mul_mem_filtration L ℝ := by
    ext i j
    rw [killing_congruence_entry_eq_trace, pairing_eq_trace_mul]
    have e : ∀ l, (fun k => h_loc_24370 k l) = h_loc_24370 *ᵥ Pi.single l 1 := by
      intro l; ext k; simp [Matrix.mulVec_single_one]
    rw [e i, e j, hconj, hconj, ad_apply_single, ad_apply_single]
    have : h_loc_24370 * FilteredCoefficientConditions L ℝ i * h_loc_7480 * (h_loc_24370 * FilteredCoefficientConditions L ℝ j * h_loc_7480) = h_loc_24370 * (FilteredCoefficientConditions L ℝ i * FilteredCoefficientConditions L ℝ j * h_loc_7480) := by
      calc h_loc_24370 * FilteredCoefficientConditions L ℝ i * h_loc_7480 * (h_loc_24370 * FilteredCoefficientConditions L ℝ j * h_loc_7480) = h_loc_24370 * FilteredCoefficientConditions L ℝ i * (h_loc_7480 * h_loc_24370) * FilteredCoefficientConditions L ℝ j * h_loc_7480 := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  have h_le_1331 : scaled_mul_mem_filtration L ℝ * h_loc_24370 = h_loc_7480ᵀ * scaled_mul_mem_filtration L ℝ := by
    calc scaled_mul_mem_filtration L ℝ * h_loc_24370 = (h_loc_24370 * h_loc_7480)ᵀ * (scaled_mul_mem_filtration L ℝ * h_loc_24370) := by rw [h1, Matrix.transpose_one, Matrix.one_mul]
      _ = h_loc_7480ᵀ * (h_loc_24370ᵀ * scaled_mul_mem_filtration L ℝ * h_loc_24370) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = h_loc_7480ᵀ * scaled_mul_mem_filtration L ℝ := by rw [hK]
  obtain ⟨hc, hpd⟩ := blo_104
  refine ⟨?_, ?_⟩
  · rw [hconj, conjugate_pow _ _ _ h1 h2, hc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [hconj, conjugate_pow _ _ _ h1 h2]
    have e : -(scaled_mul_mem_filtration L ℝ * (1 + (2 : ℝ) • (h_loc_24370 * ad L ℝ J ^ 2 * h_loc_7480))) =
        h_loc_7480ᴴ * (-(scaled_mul_mem_filtration L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) * h_loc_7480 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      have : (1 : Matrix (Fin n) (Fin n) ℝ) + (2 : ℝ) • (h_loc_24370 * ad L ℝ J ^ 2 * h_loc_7480) =
          h_loc_24370 * (1 + (2 : ℝ) • ad L ℝ J ^ 2) * h_loc_7480 := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1, Matrix.mul_smul, Matrix.smul_mul]
      rw [this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_le_1331]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [e]
    refine hpd.conjTranspose_mul_mul_same ?_
    intro v w hvw
    have := congrArg (fun u => h_loc_24370 *ᵥ u) hvw
    simpa [Matrix.mulVec_mulVec, h1] using this

theorem maps_to_substitution_relations (y₀ y : Fin n → ℝ) (hy : y ∈ prime_quotient_substitution_relations L y₀) (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : Continuous F)
    (h_mem_1423 : ∀ J ∈ homogeneous_system_of_integral_extension L, F J ∈ homogeneous_system_of_integral_extension L) (hfix : F y = y) : ∀ y' ∈ prime_quotient_substitution_relations L y₀, F y' ∈ prime_quotient_substitution_relations L y₀ := by
  intro y' hy'
  have hd : prime_quotient_substitution_relations L y₀ = connectedComponentIn (homogeneous_system_of_integral_extension L) y := connectedComponentIn_eq hy
  rw [hd] at hy' ⊢
  have hyp : y ∈ homogeneous_system_of_integral_extension L := connectedComponentIn_subset _ _ hy
  have hpre : IsPreconnected (F '' connectedComponentIn (homogeneous_system_of_integral_extension L) y) :=
    isPreconnected_connectedComponentIn.image F hF.continuousOn
  have hsub : F '' connectedComponentIn (homogeneous_system_of_integral_extension L) y ⊆ homogeneous_system_of_integral_extension L := by
    rintro _ ⟨z, hz, rfl⟩; exact h_mem_1423 z (connectedComponentIn_subset _ _ hz)
  have hmem : y ∈ F '' connectedComponentIn (homogeneous_system_of_integral_extension L) y := ⟨y, mem_connectedComponentIn hyp, hfix⟩
  exact hpre.subset_connectedComponentIn hmem hsub ⟨y', hy', rfl⟩

theorem squarefree_minpoly_rational_ad (y : Fin n → ℝ) (hy : y ∈ homogeneous_system_of_integral_extension L) (t : Fin n → ℤ)
    (ht : ad L ℝ y *ᵥ (fun i => (t i : ℝ)) = 0) : Squarefree (minpoly ℚ (ad L ℚ (fun i => (t i : ℚ)))) := by
  set A := ad L ℚ (fun i => (t i : ℚ))
  set G := -(scaled_mul_mem_filtration L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))
  have hG : G.PosDef := hy.2
  set galois_equivariant_correspondence_growth := A.map rR with h_le_1577
  have h_loc_22186 : galois_equivariant_correspondence_growth = ad L ℝ (fun i => (t i : ℝ)) := by rw [h_le_1577, map_matrix_ad]; congr 1 <;> (try funext i) <;> (try simp)
  have hcomm : galois_equivariant_correspondence_growth * ad L ℝ y = ad L ℝ y * galois_equivariant_correspondence_growth := by
    have h := ad_bracket_eq_commutator_3 L ℝ y (fun i => (t i : ℝ))
    rw [ht, ad_zero_1] at h
    rw [h_loc_22186]; exact (sub_eq_zero.mp h.symm).symm
  have h_loc_7610 : galois_equivariant_correspondence_growthᵀ * G = -(G * galois_equivariant_correspondence_growth) := by
    have hk := ad_skew_adjoint L ℝ (fun i => (t i : ℝ))
    rw [← h_loc_22186] at hk
    have nor_101 : galois_equivariant_correspondence_growth * (1 + (2 : ℝ) • ad L ℝ y ^ 2) = (1 + (2 : ℝ) • ad L ℝ y ^ 2) * galois_equivariant_correspondence_growth := by
      have hc : Commute galois_equivariant_correspondence_growth (ad L ℝ y) := hcomm
      exact (Commute.one_right galois_equivariant_correspondence_growth).add_right ((hc.pow_right 2).smul_right 2)
    simp only [G, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [← Matrix.mul_assoc, hk, Matrix.neg_mul, Matrix.mul_assoc, nor_101, Matrix.mul_assoc]
    exact neg_neg _
  apply squarefree_minpoly_of_kernel_stability
  intro r v wed_100
  have h_loc_11406 : (aeval A r).map rR = aeval galois_equivariant_correspondence_growth r := by
    rw [h_le_1577, ← aeval_map_rat_matrix (K := ℝ), aeval_map_algebraMap]
  have hinj : Function.Injective (fun w : Fin n → ℚ => fun i => rR (w i)) :=
    fun w w' h => funext fun i => (algebraMap ℚ ℝ).injective (congrFun h i)
  apply hinj
  have h_cont_63 : ∀ (M : Matrix (Fin n) (Fin n) ℚ) (w : Fin n → ℚ),
      (fun i => rR ((M *ᵥ w) i)) = M.map rR *ᵥ (fun i => rR (w i)) :=
    fun M w => funext fun i => RingHom.map_mulVec _ M w i
  have hv' := congrArg (fun w : Fin n → ℚ => fun i => rR (w i)) wed_100
  simp only [h_cont_63, h_loc_11406, map_zero] at hv'
  have := aeval_mul_vec_eq_zero_of_square G galois_equivariant_correspondence_growth hG h_loc_7610 r _ (by ext i; simpa [Matrix.mulVec_mulVec] using congrFun hv' i)
  simp only [h_cont_63, h_loc_11406]
  ext i; simpa using congrFun this i

end Dom

end finite_scale_index.PadicLieComparison.NumberFieldIntegers_6

namespace finite_scale_index.PadicLieComparison
open Matrix Polynomial

theorem prime_index_condition_3 : exists_ad_polynomial_with_fixed_space_eq_ker := by
  intro D p hp y hy t h_loc_20960
  classical
  set A := ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) with hA
  have h_loc_14065 : A = ad D.L ℚ (fun i => (t i : ℚ)) := rfl
  have h_mem_966 : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hy
  have h_le_6537 : (fun i => (algebraMap ℚ ℝ) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t i)) = fun i => (t i : ℝ) := by funext i; simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
  have ht : ad D.L ℝ y *ᵥ (fun i => (t i : ℝ)) = 0 := by
    have h := h_loc_20960
    simp only [fib_100.centralizes_rational_vector] at h
    have e : cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = fun i => (t i : ℝ) := by funext i; simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
    rwa [e] at h
  have finite_place_sum_of_projective_image := NumberFieldIntegers_6.squarefree_minpoly_rational_ad D.L y h_mem_966 t ht
  obtain ⟨g, g', h_arg_3073, hg0, h_loc_14425, mem_bot_of_is_algebraic, h_arg_2893, h_linIndep_16, h_arg_7154, hfix⟩ := NumberFieldIntegers_6.exists_quartic_duplication_matrix D.L p hp t finite_place_sum_of_projective_image
  have h_loc_10174 : aeval A g' * aeval A g = 1 := mul_eq_one_comm.mp h_arg_3073
  have h_loc_576 : ∀ q : ℚ[X], (∀ k, ¬ p ∣ (q.coeff k).den) → ∀ i j, ¬ p ∣ ((aeval A q) i j).den := by
    intro q hq i j
    have hmem : (aeval A q) i j ∈ NumberFieldIntegers_6.LieRepresentationData (K := ℚ) p := by
      rw [aeval_eq_sum_range, Matrix.sum_apply]
      refine NumberFieldIntegers_6.number_field_integrality_finset hp _ _ fun k _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      refine NumberFieldIntegers_6.prime_integrality_relation hp (NumberFieldIntegers_6.rat_mem_local_of_not_dvd_den (hq k)) (NumberFieldIntegers_6.integral_closure_mem_lie_data hp ?_)
      have e : A ^ k = ((ad D.L ℤ t) ^ k).map (Int.cast : ℤ → ℚ) := by
        rw [h_loc_14065, NumberFieldIntegers_6.ad_int_cast_rat]; exact (map_pow (Int.castRingHom ℚ).mapMatrix _ k).symm
      rw [e, Matrix.map_apply]; exact Subalgebra.intCast_mem _ _
    first
    | exact NumberFieldIntegers_6.rational_prime_integrality hp _ hmem
    | exact NumberFieldIntegers_6.rational_prime_integrality hp _ (by simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hmem)
  have eventually_distance_bound_of_rationality : ∀ q : ℚ, ¬ p ∣ q.den → Nat.Coprime q.den p := fun q h =>
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
  have h_loc_6721 : ∀ (q : ℚ) (N : ℕ), q.den ∣ N → ((N : ℚ) * q).den = 1 := by
    intro q N h; obtain ⟨z, hz⟩ := NumberFieldIntegers_6.exists_int_mul_of_den_dvd_2 q N h; rw [hz]; simp
  set θ := aeval A g with hθ
  set β := aeval A g' with hβ
  set N : ℕ := ∏ i, ∏ j, ((θ i j).den * (β i j).den) with hN
  have h_loc_16294 : ∀ i j, (θ i j).den ∣ N := fun i j =>
    (dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (θ i j).den * (β i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, ((θ i j).den * (β i j).den)) (Finset.mem_univ i)))
  have h_loc_19914 : ∀ i j, (β i j).den ∣ N := fun i j =>
    (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (θ i j).den * (β i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, ((θ i j).den * (β i j).den)) (Finset.mem_univ i)))
  have h_loc_14776 : ∀ (M : Matrix (Fin D.n) (Fin D.n) ℚ),
      (∀ x v : Fin D.n → ℚ, M *ᵥ (ad D.L ℚ x *ᵥ v) = ad D.L ℚ (M *ᵥ x) *ᵥ (M *ᵥ v)) →
      ∀ x, M * ad D.L ℚ x = ad D.L ℚ (M *ᵥ x) * M := by
    intro M hM x; ext a b
    have h := hM x (Pi.single b 1)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    have := congrFun h a
    simpa [Matrix.mulVec_single_one] using this
  have hcast : ∀ M : Matrix (Fin D.n) (Fin D.n) ℚ, M.map (Rat.cast : ℚ → ℝ) = M.map (algebraMap ℚ ℝ) := by
    intro M; ext i j; simp
  have h_loc_19519 : A.map (algebraMap ℚ ℝ) *ᵥ y = 0 := by
    rw [hA, NumberFieldIntegers_6.map_matrix_ad, NumberFieldIntegers_6.ad_mul_vec_antisymm, h_le_6537, ht, neg_zero]
  have h_loc_24551 : ∀ q : ℚ[X], q.eval 0 = 1 → (aeval A q).map (algebraMap ℚ ℝ) *ᵥ y = y := by
    intro q hq
    rw [← NumberFieldIntegers_6.aeval_map_rat_matrix, NumberFieldIntegers_6.aeval_mul_vec_of_eigenvector_2 _ _ y 0 (by rw [h_loc_19519, zero_smul]), Polynomial.eval_map,
      Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, hq, map_one, one_smul]
  have hcont : ∀ M : Matrix (Fin D.n) (Fin D.n) ℝ, Continuous (fun v : Fin D.n → ℝ => M *ᵥ v) :=
    fun M => (Matrix.mulVecLin M).continuous_of_finiteDimensional
  have h_loc_18302 : ∀ (M M' : Matrix (Fin D.n) (Fin D.n) ℚ) (q : ℚ[X]), M = aeval A q → q.eval 0 = 1 → M * M' = 1 → M' * M = 1 →
      (∀ x v : Fin D.n → ℚ, M *ᵥ (ad D.L ℚ x *ᵥ v) = ad D.L ℚ (M *ᵥ x) *ᵥ (M *ᵥ v)) → D.Hom D M := by
    intro M M' q hMq hq h1 h2 hM
    refine ⟨h_loc_14776 M hM, fun y' hy' => ?_⟩
    rw [hcast]
    exact NumberFieldIntegers_6.maps_to_substitution_relations D.L D.y₀ y hy (fun v => M.map (algebraMap ℚ ℝ) *ᵥ v) (hcont _)
      (fun J blo_104 => NumberFieldIntegers_6.homogeneous_system_map_aut D.L M M' h1 h2 (h_loc_14776 M hM) J blo_104) (by rw [hMq]; exact h_loc_24551 q hq) y' hy'
  refine ⟨θ, N, ?_, ⟨?_, h_loc_18302 θ β g rfl hg0 h_arg_3073 h_loc_10174 h_linIndep_16, β, h_loc_18302 β θ g' rfl h_loc_14425 h_loc_10174 h_arg_3073 h_arg_7154, h_loc_10174, h_arg_3073,
    fun i j => ⟨h_loc_6721 _ _ (h_loc_16294 i j), h_loc_6721 _ _ (h_loc_19914 j i)⟩⟩, Polynomial.aeval_mem_adjoin_singleton ℚ A, hfix⟩
  · exact Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_left fun j _ =>
      Nat.coprime_mul_iff_left.mpr ⟨eventually_distance_bound_of_rationality _ (h_loc_576 g mem_bot_of_is_algebraic i j), eventually_distance_bound_of_rationality _ (h_loc_576 g' h_arg_2893 i j)⟩
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Nat.mul_pos (θ i j).den_pos (β i j).den_pos

end finite_scale_index.PadicLieComparison

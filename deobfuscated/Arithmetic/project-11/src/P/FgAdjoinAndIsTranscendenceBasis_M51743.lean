import Mathlib
import P.HouseTransformLe_M20366

noncomputable section

namespace ExplicitBounds_1

open Polynomial

variable {R : Type} [CommRing R]

def bidegree_le (A T : ℕ) (u : R[X][X]) : Prop := u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T

def exponent_of_fin (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)

def indexed_bivariate_polynomial (e : ℕ × ℕ) : R[X][X] := monomial e.1 (monomial e.2 1)

def projective_coefficient (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

theorem projective_coefficient_add (P Q : R[X][X]) (e : ℕ × ℕ) :
    projective_coefficient (P + Q) e = projective_coefficient P e + projective_coefficient Q e := by
  simp [projective_coefficient]

theorem projective_coefficient_neg (P : R[X][X]) (e : ℕ × ℕ) : projective_coefficient (-P) e = -projective_coefficient P e := by
  simp [projective_coefficient]

theorem projective_coeff_zero (e : ℕ × ℕ) : projective_coefficient (0 : R[X][X]) e = 0 := by
  simp [projective_coefficient]

theorem projective_coeff_sum {ι : Type} (s : Finset ι) (f : ι → R[X][X]) (e : ℕ × ℕ) :
    projective_coefficient (∑ i ∈ s, f i) e = ∑ i ∈ s, projective_coefficient (f i) e := by
  simp [projective_coefficient]

theorem projective_coefficient_const_mul (c : R) (P : R[X][X]) (e : ℕ × ℕ) :
    projective_coefficient (C (C c) * P) e = c * projective_coefficient P e := by
  simp [projective_coefficient, coeff_C_mul]

theorem projective_coeff_monomial (e f : ℕ × ℕ) :
    projective_coefficient (indexed_bivariate_polynomial e : R[X][X]) f = if e = f then 1 else 0 := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨f₁, f₂⟩ := f
  by_cases h₁ : e₁ = f₁ <;> by_cases h₂ : e₂ = f₂ <;>
    simp [projective_coefficient, indexed_bivariate_polynomial, coeff_monomial, h₁, h₂]

theorem projective_coefficient_map {K : Type} [CommRing K] (φ : R →+* K) (P : R[X][X]) (e : ℕ × ℕ) :
    projective_coefficient (P.map (mapRingHom φ)) e = φ (projective_coefficient P e) := by
  simp [projective_coefficient, coeff_map]

theorem map_indexed_bivariate_polynomial {K : Type} [CommRing K] (φ : R →+* K) (e : ℕ × ℕ) :
    (indexed_bivariate_polynomial e : R[X][X]).map (mapRingHom φ) = indexed_bivariate_polynomial e := by
  simp [indexed_bivariate_polynomial]

theorem exponent_of_fin_injective (A T : ℕ) : Function.Injective (exponent_of_fin A T) := by
  intro k l h
  apply finProdFinEquiv.symm.injective
  simp only [exponent_of_fin, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

theorem exponent_of_fin_bounds {A T : ℕ} (k : Fin ((A + 1) * (T + 1))) :
    (exponent_of_fin A T k).1 ≤ A ∧ (exponent_of_fin A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).1.2,
    Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).2.2⟩

theorem exists_exponent_index {A T : ℕ} {e : ℕ × ℕ} (h1 : e.1 ≤ A) (h2 : e.2 ≤ T) :
    ∃ k, exponent_of_fin A T k = e :=
  ⟨finProdFinEquiv (⟨e.1, Nat.lt_succ_of_le h1⟩, ⟨e.2, Nat.lt_succ_of_le h2⟩),
    by simp [exponent_of_fin]⟩

def bivariate_of_vector_1 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : R[X][X] :=
  ∑ k, C (C (v k)) * indexed_bivariate_polynomial (exponent_of_fin A T k)

theorem projective_coeff_eq_fiber_sum (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (e : ℕ × ℕ) :
    projective_coefficient (bivariate_of_vector_1 A T v) e = ∑ k, if exponent_of_fin A T k = e then v k else 0 := by
  simp only [bivariate_of_vector_1, projective_coeff_sum, projective_coefficient_const_mul, projective_coeff_monomial, mul_ite, mul_one,
    mul_zero]

theorem projective_coeff_at_index (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R)
    (k : Fin ((A + 1) * (T + 1))) :
    projective_coefficient (bivariate_of_vector_1 A T v) (exponent_of_fin A T k) = v k := by
  rw [projective_coeff_eq_fiber_sum, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [(exponent_of_fin_injective A T).ne hl]
  · simp

theorem projective_coeff_outside_box {A T : ℕ} (v : Fin ((A + 1) * (T + 1)) → R) {e : ℕ × ℕ}
    (h : ¬ (e.1 ≤ A ∧ e.2 ≤ T)) : projective_coefficient (bivariate_of_vector_1 A T v) e = 0 := by
  rw [projective_coeff_eq_fiber_sum]
  refine Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun hk => absurd ?_ h
  exact hk ▸ exponent_of_fin_bounds k

theorem bidegree_iff_coeff {A T : ℕ} {P : R[X][X]} :
    bidegree_le A T P ↔ ∀ e : ℕ × ℕ, projective_coefficient P e ≠ 0 → e.1 ≤ A ∧ e.2 ≤ T := by
  constructor
  · rintro ⟨h₁, h₂⟩ e he
    refine ⟨not_lt.mp fun h => he ?_, not_lt.mp fun h => he ?_⟩
    · simp [projective_coefficient, coeff_eq_zero_of_natDegree_lt (h₁.trans_lt h)]
    · exact coeff_eq_zero_of_natDegree_lt ((h₂ e.1).trans_lt h)
  · intro h
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_,
      fun i => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_⟩
    · ext j
      by_contra hc
      exact (h (i, j) hc).1.not_gt hi
    · by_contra hc
      exact (h (i, j) hc).2.not_gt hj

theorem bidegree_of_coeff_vector (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) :
    bidegree_le A T (bivariate_of_vector_1 A T v) :=
  bidegree_iff_coeff.mpr fun _ he => by_contra fun h => he (projective_coeff_outside_box v h)

theorem reconstruct_projective_coefficients {A T : ℕ} {P : R[X][X]} (hP : bidegree_le A T P) :
    bivariate_of_vector_1 A T (fun k => projective_coefficient P (exponent_of_fin A T k)) = P := by
  ext i j
  change projective_coefficient _ (i, j) = projective_coefficient P (i, j)
  by_cases h : i ≤ A ∧ j ≤ T
  · obtain ⟨k, hk⟩ := exists_exponent_index (e := (i, j)) h.1 h.2
    rw [← hk, projective_coeff_at_index]
  · rw [projective_coeff_outside_box _ h]
    by_contra hc
    exact h (bidegree_iff_coeff.mp hP (i, j) (Ne.symm hc))

theorem eq_zero_of_indexed_coeff_zero {A T : ℕ} {P : R[X][X]} (hP : bidegree_le A T P)
    (h : ∀ k, projective_coefficient P (exponent_of_fin A T k) = 0) : P = 0 := by
  rw [← reconstruct_projective_coefficients hP]
  simp [h, bivariate_of_vector_1]

theorem zero_bivariate_degree_condition {A T : ℕ} : bidegree_le A T (0 : R[X][X]) :=
  ⟨by simp, fun _ => by simp⟩

theorem indexed_bivariate_degree_condition (e : ℕ × ℕ) : bidegree_le e.1 e.2 (indexed_bivariate_polynomial e : R[X][X]) := by
  refine bidegree_iff_coeff.mpr fun f hf => ?_
  rw [projective_coeff_monomial] at hf
  split_ifs at hf with h
  · exact h ▸ ⟨le_rfl, le_rfl⟩
  · exact absurd rfl hf

theorem bidegree_le.mono {A T A' T' : ℕ} {u : R[X][X]} (h : bidegree_le A T u) (hA : A ≤ A')
    (hT : T ≤ T') : bidegree_le A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

theorem bidegree_le.bound_const_mul {A T : ℕ} {P : R[X][X]} (c : R) (hP : bidegree_le A T P) :
    bidegree_le A T (C (C c) * P) :=
  bidegree_iff_coeff.mpr fun e he =>
    bidegree_iff_coeff.mp hP e (right_ne_zero_of_mul (by rwa [projective_coefficient_const_mul] at he))

theorem bidegree_le.derivative_coeff_bound {A T : ℕ} {u : R[X][X]} (h : bidegree_le A T u) :
    bidegree_le A T (Polynomial.derivative u) := by
  refine ⟨(natDegree_derivative_le u).trans ((Nat.sub_le _ _).trans h.1), fun i => ?_⟩
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← C_add]
  exact (natDegree_mul_C_le _ _).trans (h.2 _)

theorem bidegree_le.house_transform_le {A T : ℕ} {u : R[X][X]} (h : bidegree_le A T u) :
    bidegree_le A T (house_transform_le u) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun i => ?_⟩
  · rw [coeff_derivation, coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hj), derivative_zero]
  · rw [coeff_derivation]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h.2 i))

theorem bidegree_le.add {A T : ℕ} {u v : R[X][X]} (hu : bidegree_le A T u) (wed_100 : bidegree_le A T v) :
    bidegree_le A T (u + v) := by
  refine ⟨natDegree_add_le_of_degree_le hu.1 wed_100.1, fun i => ?_⟩
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hu.2 i) (wed_100.2 i)

theorem bidegree_le.exi_106 {A T : ℕ} {u : R[X][X]} (hu : bidegree_le A T u) : bidegree_le A T (-u) :=
  ⟨(natDegree_neg u).trans_le hu.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hu.2 i⟩

theorem bidegree_le.fg_adjoin_and_is_transcendence_basis {A T : ℕ} {u v : R[X][X]} (hu : bidegree_le A T u) (wed_100 : bidegree_le A T v) :
    bidegree_le A T (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add wed_100.exi_106

theorem bidegree_le.mul {A T A₂ T₂ : ℕ} {u v : R[X][X]} (hu : bidegree_le A T u)
    (wed_100 : bidegree_le A₂ T₂ v) : bidegree_le (A + A₂) (T + T₂) (u * v) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hu.1 wed_100.1), fun i => ?_⟩
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    natDegree_mul_le.trans (add_le_add (hu.2 _) (wed_100.2 _))

def paired_coeff_vector (A T A' T' : ℕ) (u w : R[X][X]) :
    Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R :=
  Fin.addCases (motive := fun _ => R) (fun k => projective_coefficient u (exponent_of_fin A T k))
    (fun k => projective_coefficient w (exponent_of_fin A' T' k))

def first_block_polynomial (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    R[X][X] :=
  bivariate_of_vector_1 A T fun k => v (Fin.castAdd _ k)

def second_block_polynomial (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    R[X][X] :=
  bivariate_of_vector_1 A' T' fun k => v (Fin.natAdd _ k)

section
variable {A T A' T' : ℕ}

theorem first_paired_coeff_vector {u : R[X][X]} (w : R[X][X]) (hu : bidegree_le A T u) :
    first_block_polynomial A T A' T' (paired_coeff_vector A T A' T' u w) = u := by
  simpa only [first_block_polynomial, paired_coeff_vector, Fin.addCases_left] using reconstruct_projective_coefficients hu

theorem second_paired_coeff_vector (u : R[X][X]) {w : R[X][X]} (hw : bidegree_le A' T' w) :
    second_block_polynomial A T A' T' (paired_coeff_vector A T A' T' u w) = w := by
  simpa only [second_block_polynomial, paired_coeff_vector, Fin.addCases_right] using reconstruct_projective_coefficients hw

theorem paired_coeff_vector_inverse (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    paired_coeff_vector A T A' T' (first_block_polynomial A T A' T' v) (second_block_polynomial A T A' T' v) = v := by
  funext c
  refine Fin.addCases (fun k => ?_) (fun k => ?_) c <;>
    simp [paired_coeff_vector, first_block_polynomial, second_block_polynomial, projective_coeff_at_index]

theorem paired_coeff_vector_scalar_mul (c : R) (u w : R[X][X]) :
    c • paired_coeff_vector A T A' T' u w = paired_coeff_vector A T A' T' (C (C c) * u) (C (C c) * w) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [paired_coeff_vector, projective_coefficient_const_mul]

theorem paired_coeff_vector_zero : paired_coeff_vector A T A' T' (0 : R[X][X]) 0 = 0 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [paired_coeff_vector, projective_coeff_zero]

theorem paired_coeff_vector_injective {u w u' w' : R[X][X]} (hu : bidegree_le A T u) (hw : bidegree_le A' T' w)
    (hu' : bidegree_le A T u') (hw' : bidegree_le A' T' w')
    (h : paired_coeff_vector A T A' T' u w = paired_coeff_vector A T A' T' u' w') : u = u' ∧ w = w' :=
  ⟨by rw [← first_paired_coeff_vector w hu, h, first_paired_coeff_vector w' hu'],
    by rw [← second_paired_coeff_vector u hw, h, second_paired_coeff_vector u' hw']⟩

theorem left_block_degree_bound (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    bidegree_le A T (first_block_polynomial A T A' T' v) :=
  bidegree_of_coeff_vector _ _ _

theorem right_block_degree_bound (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    bidegree_le A' T' (second_block_polynomial A T A' T' v) :=
  bidegree_of_coeff_vector _ _ _

end

end ExplicitBounds_1

import P.HouseTransformLe_M94622

noncomputable section
namespace w_arith.D
open Polynomial

section Ring
variable {R : Type} [CommRing R]

lemma projective_coefficient_add (P Q : R[X][X]) (e : ℕ × ℕ) : projective_coefficient (P + Q) e = projective_coefficient P e + projective_coefficient Q e := by
  simp [projective_coefficient]

lemma projective_coefficient_neg (P : R[X][X]) (e : ℕ × ℕ) : projective_coefficient (-P) e = -projective_coefficient P e := by
  simp [projective_coefficient]

lemma projective_coeff_zero (e : ℕ × ℕ) : projective_coefficient (0 : R[X][X]) e = 0 := by
  simp [projective_coefficient]

lemma projective_coeff_sum {ι : Type} (s : Finset ι) (f : ι → R[X][X]) (e : ℕ × ℕ) :
    projective_coefficient (∑ i ∈ s, f i) e = ∑ i ∈ s, projective_coefficient (f i) e := by
  simp [projective_coefficient]

lemma projective_coefficient_const_mul (c : R) (P : R[X][X]) (e : ℕ × ℕ) : projective_coefficient (C (C c) * P) e = c * projective_coefficient P e := by
  simp [projective_coefficient, coeff_C_mul]

lemma coefficient_bidegree_monomial (e f : ℕ × ℕ) : projective_coefficient (bivariate_monomial e : R[X][X]) f = if e = f then 1 else 0 := by
  obtain ⟨e1, e2⟩ := e
  obtain ⟨f1, f2⟩ := f
  simp only [projective_coefficient, bivariate_monomial, coeff_monomial, Prod.mk.injEq]
  by_cases h1 : e1 = f1 <;> by_cases h2 : e2 = f2 <;> simp [h1, h2, coeff_monomial]

lemma decode_bidegree_injective (A T : ℕ) : Function.Injective (decode_bidegree A T) := by
  intro k l h
  apply finProdFinEquiv.symm.injective
  simp only [decode_bidegree, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

private lemma decode_bidegree_bounds (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : (decode_bidegree A T k).1 ≤ A ∧ (decode_bidegree A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).1.2, Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).2.2⟩

lemma exists_decode_bidegree {A T : ℕ} {e : ℕ × ℕ} (h1 : e.1 ≤ A) (h2 : e.2 ≤ T) : ∃ k, decode_bidegree A T k = e :=
  ⟨finProdFinEquiv (⟨e.1, Nat.lt_succ_of_le h1⟩, ⟨e.2, Nat.lt_succ_of_le h2⟩), by simp [decode_bidegree]⟩

def bivariate_of_vector (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : R[X][X] :=
  ∑ k, C (C (v k)) * bivariate_monomial (decode_bidegree A T k)

lemma coefficient_decode_sum (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (e : ℕ × ℕ) :
    projective_coefficient (bivariate_of_vector A T v) e = ∑ k, if decode_bidegree A T k = e then v k else 0 := by
  simp only [bivariate_of_vector, projective_coeff_sum, projective_coefficient_const_mul, coefficient_bidegree_monomial, mul_ite, mul_one, mul_zero]

lemma coefficient_decode_eq (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (k : Fin ((A + 1) * (T + 1))) :
    projective_coefficient (bivariate_of_vector A T v) (decode_bidegree A T k) = v k := by
  rw [coefficient_decode_sum, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [(decode_bidegree_injective A T).ne hl]
  · simp

lemma coefficient_eq_zero_outside_bounds {A T : ℕ} (v : Fin ((A + 1) * (T + 1)) → R) {e : ℕ × ℕ}
    (h : ¬ (e.1 ≤ A ∧ e.2 ≤ T)) : projective_coefficient (bivariate_of_vector A T v) e = 0 := by
  rw [coefficient_decode_sum]
  refine Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun hk => absurd ?_ h
  rw [← hk]
  exact decode_bidegree_bounds A T k

lemma bidegree_le_iff_coeff {A T : ℕ} {P : R[X][X]} :
    bivariate_polynomial_bounds A T P ↔ ∀ e : ℕ × ℕ, projective_coefficient P e ≠ 0 → e.1 ≤ A ∧ e.2 ≤ T := by
  constructor
  · rintro ⟨h1, h2⟩ e he
    refine ⟨?_, ?_⟩
    · by_contra h
      exact he (by simp [projective_coefficient, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 (not_le.mp h))])
    · by_contra h
      exact he (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h2 e.1) (not_le.mp h)))
  · intro h
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_,
      fun i => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_⟩
    · ext j
      rw [coeff_zero]
      by_contra hc
      exact absurd (h (i, j) hc).1 (not_le.mpr hi)
    · by_contra hc
      exact absurd (h (i, j) hc).2 (not_le.mpr hj)

lemma decoded_polynomial_bounds (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : bivariate_polynomial_bounds A T (bivariate_of_vector A T v) :=
  bidegree_le_iff_coeff.mpr fun _ he => by_contra fun h => he (coefficient_eq_zero_outside_bounds v h)

lemma reconstruct_bidegree_coefficients {A T : ℕ} {P : R[X][X]} (hP : bivariate_polynomial_bounds A T P) :
    bivariate_of_vector A T (fun k => projective_coefficient P (decode_bidegree A T k)) = P := by
  ext i j
  change projective_coefficient _ (i, j) = projective_coefficient P (i, j)
  by_cases h : i ≤ A ∧ j ≤ T
  · obtain ⟨k, hk⟩ := exists_decode_bidegree (e := (i, j)) h.1 h.2
    rw [← hk, coefficient_decode_eq]
  · rw [coefficient_eq_zero_outside_bounds _ h]
    by_contra hc
    exact h (bidegree_le_iff_coeff.mp hP (i, j) (Ne.symm hc))

lemma eq_zero_of_decoded_coefficients_zero {A T : ℕ} {P : R[X][X]} (hP : bivariate_polynomial_bounds A T P)
    (h : ∀ k, projective_coefficient P (decode_bidegree A T k) = 0) : P = 0 := by
  rw [← reconstruct_bidegree_coefficients hP]
  simp [h, bivariate_of_vector]

private lemma bivariate_polynomial_bounds.mono {A T A' T' : ℕ} {P : R[X][X]} (h : bivariate_polynomial_bounds A T P) (hA : A ≤ A') (hT : T ≤ T') :
    bivariate_polynomial_bounds A' T' P :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

lemma bivariate_bounds_zero {A T : ℕ} : bivariate_polynomial_bounds A T (0 : R[X][X]) :=
  ⟨by simp, fun i => by simp⟩

lemma bivariate_polynomial_bounds.bound_const_mul {A T : ℕ} {P : R[X][X]} (c : R) (hP : bivariate_polynomial_bounds A T P) : bivariate_polynomial_bounds A T (C (C c) * P) :=
  bidegree_le_iff_coeff.mpr fun e he => bidegree_le_iff_coeff.mp hP e (by rw [projective_coefficient_const_mul] at he; exact right_ne_zero_of_mul he)

private lemma bivariate_polynomial_bounds.add {A T : ℕ} {P Q : R[X][X]} (hP : bivariate_polynomial_bounds A T P) (hQ : bivariate_polynomial_bounds A T Q) : bivariate_polynomial_bounds A T (P + Q) :=
  ⟨natDegree_add_le_of_degree_le hP.1 hQ.1, fun i => by
    rw [coeff_add]; exact natDegree_add_le_of_degree_le (hP.2 i) (hQ.2 i)⟩

private lemma bivariate_polynomial_bounds.exi_106 {A T : ℕ} {P : R[X][X]} (hP : bivariate_polynomial_bounds A T P) : bivariate_polynomial_bounds A T (-P) :=
  ⟨(natDegree_neg P).le.trans hP.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hP.2 i⟩

private lemma bivariate_polynomial_bounds.fg_adjoin_and_is_transcendence_basis {A T : ℕ} {P Q : R[X][X]} (hP : bivariate_polynomial_bounds A T P) (hQ : bivariate_polynomial_bounds A T Q) : bivariate_polynomial_bounds A T (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.exi_106

private lemma bivariate_polynomial_bounds.mul {A T A' T' : ℕ} {P Q : R[X][X]} (hP : bivariate_polynomial_bounds A T P) (hQ : bivariate_polynomial_bounds A' T' Q) :
    bivariate_polynomial_bounds (A + A') (T + T') (P * Q) :=
  ⟨natDegree_mul_le.trans (add_le_add hP.1 hQ.1), fun i => by
    rw [coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hP.2 _) (hQ.2 _))⟩

private lemma bivariate_polynomial_bounds.derivative_coeff_bound {A T : ℕ} {P : R[X][X]} (hP : bivariate_polynomial_bounds A T P) : bivariate_polynomial_bounds (A - 1) T (derivative P) := by
  refine ⟨(natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP.1 1), fun i => ?_⟩
  have hc : ((i : R[X]) + 1) = C ((i : R) + 1) := by simp
  rw [coeff_derivative, hc]
  exact (natDegree_mul_C_le _ _).trans (hP.2 _)

private lemma coeff_derivative_transform_1 (u : R[X][X]) (j : ℕ) : (house_transform_le_1 u).coeff j = derivative (u.coeff j) := by
  simp only [house_transform_le_1, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hj
    simp only [mem_support_iff, not_not] at hj
    simp [hj]

private lemma bivariate_polynomial_bounds.house_transform_le_1 {A T : ℕ} {P : R[X][X]} (hP : bivariate_polynomial_bounds A T P) : bivariate_polynomial_bounds A T (house_transform_le_1 P) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun i => ?_⟩
  · rw [coeff_derivative_transform_1, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP.1 hj), derivative_zero]
  · rw [coeff_derivative_transform_1]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hP.2 i))

lemma bivariate_transform_add_1 (P Q : R[X][X]) : house_transform_le_1 (P + Q) = house_transform_le_1 P + house_transform_le_1 Q := by
  ext1 j; simp [coeff_derivative_transform_1]

lemma bivariate_transform_const_mul (c : R) (P : R[X][X]) : house_transform_le_1 (C (C c) * P) = C (C c) * house_transform_le_1 P := by
  ext1 j; simp [coeff_derivative_transform_1, coeff_C_mul]

lemma bivariate_transform_add_2 (G P Q : R[X][X]) : bivariate_polynomial_transform_6 G (P + Q) = bivariate_polynomial_transform_6 G P + bivariate_polynomial_transform_6 G Q := by
  simp only [bivariate_polynomial_transform_6, bivariate_polynomial_transform, bivariate_transform_add_1, derivative_add]; ring

lemma bivariate_transform_constant_mul (G : R[X][X]) (c : R) (P : R[X][X]) :
    bivariate_polynomial_transform_6 G (C (C c) * P) = C (C c) * bivariate_polynomial_transform_6 G P := by
  simp only [bivariate_polynomial_transform_6, bivariate_polynomial_transform, bivariate_transform_const_mul, derivative_C_mul]; ring

lemma bivariate_transform_sum (G : R[X][X]) {ι : Type} (s : Finset ι) (v : ι → R) (m : ι → R[X][X]) :
    bivariate_polynomial_transform_6 G (∑ k ∈ s, C (C (v k)) * m k) = ∑ k ∈ s, C (C (v k)) * bivariate_polynomial_transform_6 G (m k) := by
  classical
  refine Finset.induction_on s (by simp [bivariate_polynomial_transform_6, bivariate_polynomial_transform, house_transform_le_1]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, bivariate_transform_add_2, bivariate_transform_constant_mul, ih]

lemma bivariate_transform_derivative_eq_zero (G : R[X][X]) : bivariate_polynomial_transform_6 G (derivative G) = 0 := by
  simp [bivariate_polynomial_transform_6]

lemma projective_coefficient_map {K : Type} [CommRing K] (φ : R →+* K) (P : R[X][X]) (e : ℕ × ℕ) :
    projective_coefficient (P.map (mapRingHom φ)) e = φ (projective_coefficient P e) := by
  simp [projective_coefficient, coeff_map]

lemma map_house_transform {K : Type} [CommRing K] (φ : R →+* K) (u : R[X][X]) :
    (house_transform_le_1 u).map (mapRingHom φ) = house_transform_le_1 (u.map (mapRingHom φ)) := by
  ext1 j
  simp [coeff_derivative_transform_1, coeff_map, derivative_map]

lemma map_bivariate_transform_1 {K : Type} [CommRing K] (φ : R →+* K) (G u : R[X][X]) :
    (bivariate_polynomial_transform_6 G u).map (mapRingHom φ) = bivariate_polynomial_transform_6 (G.map (mapRingHom φ)) (u.map (mapRingHom φ)) := by
  simp only [bivariate_polynomial_transform_6, bivariate_polynomial_transform, Polynomial.map_sub, Polynomial.map_mul, map_house_transform, ← derivative_map]

lemma map_bivariate_monomial {K : Type} [CommRing K] (φ : R →+* K) (e : ℕ × ℕ) :
    (bivariate_monomial e : R[X][X]).map (mapRingHom φ) = bivariate_monomial e := by
  simp [bivariate_monomial]

lemma map_fin_add_cases {S : Type} [CommRing S] (ψ : R[X] →+* S[X]) {m n : ℕ} (f₁ : Fin m → R[X][X])
    (f₂ : Fin n → R[X][X]) (c : Fin (m + n)) :
    (Fin.addCases (motive := fun _ => R[X][X]) f₁ f₂ c).map ψ =
      Fin.addCases (motive := fun _ => S[X][X]) (fun i => (f₁ i).map ψ) (fun i => (f₂ i).map ψ) c := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c <;> simp

lemma map_bivariate_coefficient_matrix {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (bivariate_coefficient_matrix a N G).map φ = bivariate_coefficient_matrix a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, bivariate_coefficient_matrix]
  rw [← projective_coefficient_map]
  erw [map_fin_add_cases]
  simp only [map_bivariate_transform_1, map_bivariate_monomial, Polynomial.map_neg, Polynomial.map_mul]

lemma map_bivariate_relation_matrix {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (bivariate_coefficient_matrix_1 a N G).map φ = bivariate_coefficient_matrix_1 a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, bivariate_coefficient_matrix_1]
  rw [← projective_coefficient_map]
  erw [map_fin_add_cases]
  simp only [map_bivariate_monomial, Polynomial.map_mul, derivative_map]

def paired_bivariate_coefficients (A T A' T' : ℕ) (u w : R[X][X]) : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R :=
  Fin.addCases (motive := fun _ => R) (fun k => projective_coefficient u (decode_bidegree A T k)) (fun k => projective_coefficient w (decode_bidegree A' T' k))

def first_bivariate_polynomial (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) : R[X][X] :=
  bivariate_of_vector A T fun k => v (Fin.castAdd _ k)

def second_bivariate_polynomial (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) : R[X][X] :=
  bivariate_of_vector A' T' fun k => v (Fin.natAdd _ k)

section Pair
variable {A T A' T' : ℕ}

lemma decode_left_encode {u : R[X][X]} (w : R[X][X]) (hu : bivariate_polynomial_bounds A T u) :
    first_bivariate_polynomial A T A' T' (paired_bivariate_coefficients A T A' T' u w) = u := by
  simp only [first_bivariate_polynomial, paired_bivariate_coefficients, Fin.addCases_left]
  exact reconstruct_bidegree_coefficients hu

lemma decode_right_encode (u : R[X][X]) {w : R[X][X]} (hw : bivariate_polynomial_bounds A' T' w) :
    second_bivariate_polynomial A T A' T' (paired_bivariate_coefficients A T A' T' u w) = w := by
  simp only [second_bivariate_polynomial, paired_bivariate_coefficients, Fin.addCases_right]
  exact reconstruct_bidegree_coefficients hw

lemma encode_decode_pair (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    paired_bivariate_coefficients A T A' T' (first_bivariate_polynomial A T A' T' v) (second_bivariate_polynomial A T A' T' v) = v := by
  funext c
  refine Fin.addCases (fun k => ?_) (fun k => ?_) c <;>
    simp [paired_bivariate_coefficients, first_bivariate_polynomial, second_bivariate_polynomial, coefficient_decode_eq]

lemma smul_encode_pair (c : R) (u w : R[X][X]) :
    c • paired_bivariate_coefficients A T A' T' u w = paired_bivariate_coefficients A T A' T' (C (C c) * u) (C (C c) * w) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [paired_bivariate_coefficients, projective_coefficient_const_mul]

lemma bivariate_encoding_zero : paired_bivariate_coefficients A T A' T' (0 : R[X][X]) 0 = 0 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [paired_bivariate_coefficients, projective_coeff_zero]

lemma bivariate_encoding_injective {u w u' w' : R[X][X]} (hu : bivariate_polynomial_bounds A T u) (hw : bivariate_polynomial_bounds A' T' w) (hu' : bivariate_polynomial_bounds A T u')
    (hw' : bivariate_polynomial_bounds A' T' w') (h : paired_bivariate_coefficients A T A' T' u w = paired_bivariate_coefficients A T A' T' u' w') : u = u' ∧ w = w' :=
  ⟨by rw [← decode_left_encode w hu, h, decode_left_encode w' hu'],
    by rw [← decode_right_encode u hw, h, decode_right_encode u' hw']⟩

lemma bidegree_le_left_block (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    bivariate_polynomial_bounds A T (first_bivariate_polynomial A T A' T' v) :=
  decoded_polynomial_bounds _ _ _

lemma bidegree_le_right_block (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    bivariate_polynomial_bounds A' T' (second_bivariate_polynomial A T A' T' v) :=
  decoded_polynomial_bounds _ _ _

end Pair

lemma transform_difference_coefficient (a N : ℕ) (G : R[X][X]) (v : Fin (polynomial_coefficient_bound_5 a N) → R)
    (o : Fin ((3 * N + 1) * (3 * a * N + 1))) :
    (bivariate_coefficient_matrix a N G).mulVec v o = projective_coefficient (bivariate_polynomial_transform_6 G (first_bivariate_polynomial (N - 1) (a * N) (2 * N) (2 * a * N) v) -
      G * second_bivariate_polynomial (N - 1) (a * N) (2 * N) (2 * a * N) v) (decode_bidegree (3 * N) (3 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)), bivariate_coefficient_matrix a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [bivariate_coefficient_matrix, Fin.addCases_left, Fin.addCases_right, first_bivariate_polynomial, second_bivariate_polynomial, bivariate_of_vector, bivariate_transform_sum,
    Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, projective_coefficient_add, projective_coeff_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · rw [projective_coefficient_const_mul, mul_comm]
  · rw [mul_left_comm G, projective_coefficient_neg, projective_coefficient_neg, projective_coefficient_const_mul]
    ring

lemma combination_coefficient (a N : ℕ) (G : R[X][X]) (v : Fin (degree_growth_bound_7 a N) → R)
    (o : Fin ((2 * N + 1) * (2 * a * N + 1))) :
    (bivariate_coefficient_matrix_1 a N G).mulVec v o = projective_coefficient (first_bivariate_polynomial (N - 1) (a * N) (N - 1) (a * N) v * G +
      second_bivariate_polynomial (N - 1) (a * N) (N - 1) (a * N) v * derivative G) (decode_bidegree (2 * N) (2 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)), bivariate_coefficient_matrix_1 a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [bivariate_coefficient_matrix_1, Fin.addCases_left, Fin.addCases_right, first_bivariate_polynomial, second_bivariate_polynomial, bivariate_of_vector, Finset.sum_mul,
    mul_assoc, projective_coefficient_add, projective_coeff_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> rw [projective_coefficient_const_mul, mul_comm]

end Ring

section Field
variable {K : Type} [Field K]

lemma transform_relation_iff (G u w : K[X][X]) : polynomial_triple_relation G u w ↔ bivariate_polynomial_transform_6 G u = G * w := Iff.rfl

variable {a N : ℕ} {G : K[X][X]}

lemma bounds_transform_sub_mul (hG : bivariate_polynomial_bounds N (a * N) G) {u w : K[X][X]} (hu : bivariate_polynomial_bounds (N - 1) (a * N) u)
    (hw : bivariate_polynomial_bounds (2 * N) (2 * a * N) w) : bivariate_polynomial_bounds (3 * N) (3 * a * N) (bivariate_polynomial_transform_6 G u - G * w) := by
  have hg := hG.derivative_coeff_bound
  have h_loc_2815 := hG.house_transform_le_1
  have hgt := hg.house_transform_le_1
  have hdu : bivariate_polynomial_bounds (2 * N) (2 * a * N) (bivariate_polynomial_transform G u) :=
    ((hg.mul hu.house_transform_le_1).mono (by omega) (le_of_eq (by ring))).fg_adjoin_and_is_transcendence_basis
      ((h_loc_2815.mul hu.derivative_coeff_bound).mono (by omega) (le_of_eq (by ring)))
  have con_105 : bivariate_polynomial_bounds (2 * N) (2 * a * N) (bivariate_polynomial_transform G (derivative G)) :=
    ((hg.mul hgt).mono (by omega) (le_of_eq (by ring))).fg_adjoin_and_is_transcendence_basis
      ((h_loc_2815.mul hg.derivative_coeff_bound).mono (by omega) (le_of_eq (by ring)))
  exact (((hg.mul hdu).mono (by omega) (le_of_eq (by ring))).fg_adjoin_and_is_transcendence_basis
    ((hu.mul con_105).mono (by omega) (le_of_eq (by ring)))).fg_adjoin_and_is_transcendence_basis ((hG.mul hw).mono (by omega) (le_of_eq (by ring)))

lemma bounds_mul_add_mul_derivative (hG : bivariate_polynomial_bounds N (a * N) G) {x y : K[X][X]} (hx : bivariate_polynomial_bounds (N - 1) (a * N) x)
    (hy : bivariate_polynomial_bounds (N - 1) (a * N) y) : bivariate_polynomial_bounds (2 * N) (2 * a * N) (x * G + y * derivative G) :=
  ((hx.mul hG).mono (by omega) (le_of_eq (by ring))).add
    ((hy.mul hG.derivative_coeff_bound).mono (by omega) (le_of_eq (by ring)))

lemma coefficient_matrix_kernel_iff (hG : bivariate_polynomial_bounds N (a * N) G) (v : Fin (polynomial_coefficient_bound_5 a N) → K) :
    (bivariate_coefficient_matrix a N G).mulVec v = 0 ↔ polynomial_triple_relation G (first_bivariate_polynomial (N - 1) (a * N) (2 * N) (2 * a * N) v)
      (second_bivariate_polynomial (N - 1) (a * N) (2 * N) (2 * a * N) v) := by
  rw [transform_relation_iff]
  constructor
  · intro h
    rw [← sub_eq_zero]
    have hu := bidegree_le_left_block (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
    have hw := bidegree_le_right_block (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
    have hP := bounds_transform_sub_mul hG hu hw
    refine eq_zero_of_decoded_coefficients_zero hP fun o => ?_
    rw [← transform_difference_coefficient, h, Pi.zero_apply]
  · intro h
    funext o
    rw [transform_difference_coefficient, sub_eq_zero.mpr h, projective_coeff_zero, Pi.zero_apply]

lemma relation_matrix_kernel_syzygy (hG : bivariate_polynomial_bounds N (a * N) G) (v : Fin (degree_growth_bound_7 a N) → K) :
    (bivariate_coefficient_matrix_1 a N G).mulVec v = 0 ↔ first_bivariate_polynomial (N - 1) (a * N) (N - 1) (a * N) v * G +
      second_bivariate_polynomial (N - 1) (a * N) (N - 1) (a * N) v * derivative G = 0 := by
  constructor
  · intro h
    refine eq_zero_of_decoded_coefficients_zero (bounds_mul_add_mul_derivative hG (bidegree_le_left_block (A' := N - 1) (T' := a * N) v)
      (bidegree_le_right_block (A := N - 1) (T := a * N) v)) fun o => ?_
    rw [← combination_coefficient, h, Pi.zero_apply]
  · intro h
    funext o
    rw [combination_coefficient, h, projective_coeff_zero, Pi.zero_apply]

lemma rank_add_ker_finrank {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

lemma two_le_finrank_of_independent_pair {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (p : Submodule K V)
    {x y : V} (hx : x ∈ p) (hy : y ∈ p) (hli : LinearIndependent K ![x, y]) : 2 ≤ Module.finrank K p := by
  have commuting_matrix_polynomial_relation : Submodule.span K (Set.range ![x, y]) ≤ p := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have h := Submodule.finrank_mono commuting_matrix_polynomial_relation
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h

lemma one_le_finrank_of_mem_ne_zero {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (p : Submodule K V)
    {x : V} (hx : x ∈ p) (h0 : x ≠ 0) : 1 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rwa [finrank_span_singleton h0] at h

end Field

theorem field_linear_independence : bivariate_matrix_rank_drop_of_common_zero := by
  intro a N R _ G K _ φ hN hG
  rw [map_bivariate_coefficient_matrix, map_bivariate_relation_matrix]
  have : FiniteDimensional K (Fin (polynomial_coefficient_bound_5 a N) → K) := inferInstance
  have : FiniteDimensional K (Fin (degree_growth_bound_7 a N) → K) := inferInstance
  have factor_of_mul_period_eq_zero : ∀ v, v ∈ LinearMap.ker (bivariate_coefficient_matrix a N (G.map (mapRingHom φ))).mulVecLin ↔
      polynomial_triple_relation (G.map (mapRingHom φ)) (first_bivariate_polynomial (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (second_bivariate_polynomial (N - 1) (a * N) (2 * N) (2 * a * N) v) := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, coefficient_matrix_kernel_iff hG]
  have exists_bounded_integer_matrix : ∀ v, v ∈ LinearMap.ker (bivariate_coefficient_matrix_1 a N (G.map (mapRingHom φ))).mulVecLin ↔
      first_bivariate_polynomial (N - 1) (a * N) (N - 1) (a * N) v * G.map (mapRingHom φ) +
        second_bivariate_polynomial (N - 1) (a * N) (N - 1) (a * N) v * derivative (G.map (mapRingHom φ)) = 0 := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, relation_matrix_kernel_syzygy hG]
  have h_loc_23379 : (bivariate_coefficient_matrix a N (G.map (mapRingHom φ))).rank +
      Module.finrank K (LinearMap.ker (bivariate_coefficient_matrix a N (G.map (mapRingHom φ))).mulVecLin) = polynomial_coefficient_bound_5 a N :=
    rank_add_ker_finrank _
  have h_loc_17463 : (bivariate_coefficient_matrix_1 a N (G.map (mapRingHom φ))).rank +
      Module.finrank K (LinearMap.ker (bivariate_coefficient_matrix_1 a N (G.map (mapRingHom φ))).mulVecLin) = degree_growth_bound_7 a N :=
    rank_add_ker_finrank _
  have hg : bivariate_polynomial_bounds (N - 1) (a * N) (derivative (G.map (mapRingHom φ))) := hG.derivative_coeff_bound
  have hg0 : (paired_bivariate_coefficients (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 :
      Fin (polynomial_coefficient_bound_5 a N) → K) ∈ LinearMap.ker (bivariate_coefficient_matrix a N (G.map (mapRingHom φ))).mulVecLin := by
    refine (factor_of_mul_period_eq_zero _).mpr ?_
    rw [decode_left_encode _ hg, decode_right_encode _ bivariate_bounds_zero, transform_relation_iff, bivariate_transform_derivative_eq_zero, mul_zero]
  refine ⟨fun H => ?_, fun hd u w hu hw hR eva_108 => ?_, fun H => ?_, fun x y hx hy hxy eva_108 => ?_⟩
  · have hle : LinearMap.ker (bivariate_coefficient_matrix a N (G.map (mapRingHom φ))).mulVecLin ≤
        Submodule.span K {(paired_bivariate_coefficients (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 :
          Fin (polynomial_coefficient_bound_5 a N) → K)} := by
      intro v wed_100
      rw [factor_of_mul_period_eq_zero] at wed_100
      obtain ⟨hw0, c, hc⟩ := H _ _ (bidegree_le_left_block (A' := 2 * N) (T' := 2 * a * N) v)
        (bidegree_le_right_block (A := N - 1) (T := a * N) v) wed_100
      refine (Submodule.mem_span_singleton (R := K) (M := Fin (polynomial_coefficient_bound_5 a N) → K)).mpr ⟨c, ?_⟩
      have e := encode_decode_pair (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
      rw [hc, hw0, ← mul_zero (C (C c)), ← smul_encode_pair] at e
      exact e
    have hfin : Module.Finite K (Submodule.span K {(paired_bivariate_coefficients (N - 1) (a * N) (2 * N) (2 * a * N)
        (derivative (G.map (mapRingHom φ))) 0 : Fin (polynomial_coefficient_bound_5 a N) → K)}) :=
      FiniteDimensional.finiteDimensional_submodule _
    have h1 := (@Submodule.finrank_mono _ _ _ _ _ _ _ _ hfin hle).trans (finrank_span_le_card _)
    rw [Set.toFinset_singleton, Finset.card_singleton] at h1
    have h_loc_21736 : Module.finrank K (LinearMap.ker (bivariate_coefficient_matrix a N (G.map (mapRingHom φ))).mulVecLin) ≤ 1 := h1
    omega
  · have h1 : (paired_bivariate_coefficients (N - 1) (a * N) (2 * N) (2 * a * N) u w : Fin (polynomial_coefficient_bound_5 a N) → K) ∈
        LinearMap.ker (bivariate_coefficient_matrix a N (G.map (mapRingHom φ))).mulVecLin := by
      refine (factor_of_mul_period_eq_zero _).mpr ?_
      rw [decode_left_encode _ hu, decode_right_encode _ hw]
      exact hR
    have hli : LinearIndependent K ![(paired_bivariate_coefficients (N - 1) (a * N) (2 * N) (2 * a * N) u w : Fin (polynomial_coefficient_bound_5 a N) → K),
        paired_bivariate_coefficients (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0] := by
      refine linearIndependent_fin2.mpr ⟨?_, fun c hc => ?_⟩
      · intro h0
        exact hd (bivariate_encoding_injective hg bivariate_bounds_zero bivariate_bounds_zero bivariate_bounds_zero (h0.trans bivariate_encoding_zero.symm)).1
      · change c • paired_bivariate_coefficients (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 =
          paired_bivariate_coefficients (N - 1) (a * N) (2 * N) (2 * a * N) u w at hc
        rw [smul_encode_pair, mul_zero] at hc
        have huw := bivariate_encoding_injective (hg.bound_const_mul c) bivariate_bounds_zero hu hw hc
        rcases eva_108 with h | h
        · exact h huw.2.symm
        · exact h c huw.1.symm
    have h2 := two_le_finrank_of_independent_pair (V := Fin (polynomial_coefficient_bound_5 a N) → K) _ h1 hg0 hli
    have h2' : 2 ≤ Module.finrank K (LinearMap.ker (bivariate_coefficient_matrix a N (G.map (mapRingHom φ))).mulVecLin) := h2
    omega
  · have hbot : LinearMap.ker (bivariate_coefficient_matrix_1 a N (G.map (mapRingHom φ))).mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      intro v wed_100
      rw [exists_bounded_integer_matrix] at wed_100
      obtain ⟨hx0, hy0⟩ := H _ _ (bidegree_le_left_block (A' := N - 1) (T' := a * N) v)
        (bidegree_le_right_block (A := N - 1) (T := a * N) v) wed_100
      have hv' := encode_decode_pair (A := N - 1) (T := a * N) (A' := N - 1) (T' := a * N) v
      rw [hx0, hy0, bivariate_encoding_zero] at hv'
      exact (Submodule.mem_bot K).mpr hv'.symm
    rw [hbot, finrank_bot] at h_loc_17463
    omega
  · have wed_100 : (paired_bivariate_coefficients (N - 1) (a * N) (N - 1) (a * N) x y : Fin (degree_growth_bound_7 a N) → K) ∈
        LinearMap.ker (bivariate_coefficient_matrix_1 a N (G.map (mapRingHom φ))).mulVecLin := by
      refine (exists_bounded_integer_matrix _).mpr ?_
      rw [decode_left_encode _ hx, decode_right_encode _ hy]
      exact hxy
    have height_cons_one_le_sum : (paired_bivariate_coefficients (N - 1) (a * N) (N - 1) (a * N) x y : Fin (degree_growth_bound_7 a N) → K) ≠ 0 := by
      intro h0
      have hxy0 := bivariate_encoding_injective hx hy bivariate_bounds_zero bivariate_bounds_zero (h0.trans bivariate_encoding_zero.symm)
      rcases eva_108 with h | h
      · exact h hxy0.1
      · exact h hxy0.2
    have h1 := one_le_finrank_of_mem_ne_zero (V := Fin (degree_growth_bound_7 a N) → K) _ wed_100 height_cons_one_le_sum
    have h_loc_21736 : 1 ≤ Module.finrank K (LinearMap.ker (bivariate_coefficient_matrix_1 a N (G.map (mapRingHom φ))).mulVecLin) := h1
    omega

end w_arith.D

import P.ExistsConjugateCompanionOfTraceZero_M57360

section

noncomputable section
namespace w_arith.One
open Polynomial

namespace PolynomialDeterminant

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

theorem polynomial_transform_map_3 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    indexed_polynomial_transform_1 n (g.map (φ : R →+* S)) = (indexed_polynomial_transform_1 n g).map (φ : R →+* S) := by
  ext i
  simp [indexed_polynomial_transform_1, Polynomial.coeff_smul, coeff_derivative, coeff_map, map_mul]

theorem companion_map (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    exists_conjugate_companion_of_trace_zero n (g.map (φ : R →+* S)) = (exists_conjugate_companion_of_trace_zero n g).map φ := by
  ext i j
  simp only [exists_conjugate_companion_of_trace_zero, Matrix.of_apply, Matrix.map_apply, coeff_map]
  split_ifs <;> simp

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem aeval_matrix_map_2 (φ : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    aeval (M.map φ) (p.map φ) = (aeval M p).map φ := by
  have hc : (algebraMap S (Matrix (Fin n) (Fin n) S)).comp φ =
      φ.mapMatrix.comp (algebraMap R (Matrix (Fin n) (Fin n) R)) := by
    ext r i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal,
        Matrix.map_apply,
      Matrix.diagonal_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs <;> simp
  rw [aeval_def, aeval_def, eval₂_map, hc, ← RingHom.mapMatrix_apply]
  exact (hom_eval₂ p _ φ.mapMatrix M).symm

theorem polynomial_transform_map_2 (φ : R →ₐ[ℚ] S) (n k : ℕ) (g : R[X]) :
    polynomial_transform n k (g.map (φ : R →+* S)) = (polynomial_transform n k g).map (φ : R →+* S) := by
  rw [polynomial_transform, polynomial_transform, polynomial_transform_map_3, companion_map, hasseDeriv_map,
    ← Matrix.charpoly_map]
  congr 1
  exact aeval_matrix_map_2 (φ : R →+* S) _ _

theorem recursive_coefficients_map (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    recursive_coefficients n (g.map (φ : R →+* S)) = (recursive_coefficients n g).map φ := by
  induction n generalizing g with
  | zero => simp [recursive_coefficients]
  | succ n ih =>
    simp only [recursive_coefficients, List.map_append, List.map_map, List.map_flatMap, polynomial_transform_map_3, ih,
      polynomial_transform_map_2]
    have hc : (g.map (φ : R →+* S)).coeff = φ ∘ g.coeff := funext fun i => coeff_map _ _
    rw [hc]

theorem recursive_coefficients_length_succ_eq_factorial (n : ℕ) (g : R[X]) : (recursive_coefficients n g).length + 1 = (n + 1).factorial := by
  induction n generalizing g with
  | zero => simp [recursive_coefficients]
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, (n + 1).factorial = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm⟩
    have h : ∀ q : R[X], (recursive_coefficients n q).length = m := fun q => by have := ih q; omega
    simp only [recursive_coefficients, List.length_append, List.length_map, List.length_range,
        List.length_flatMap, h,
      List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.factorial_succ (n + 1), hm]
    ring

theorem polynomial_of_tuple_comp_alg_hom (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    polynomial_of_tuple (φ ∘ t) = (polynomial_of_tuple t).map (φ : R →+* S) := by
  simp [polynomial_of_tuple, Polynomial.map_add, Polynomial.map_sum]

theorem tuple_to_list_map (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    tuple_to_list (φ ∘ t) = (tuple_to_list t).map φ := by
  have h2 : (-1) ^ d * (polynomial_of_tuple (φ ∘ t)).comp (1 - X) =
      ((-1) ^ d * (polynomial_of_tuple t).comp (1 - X)).map (φ : R →+* S) := by
    simp [polynomial_of_tuple_comp_alg_hom, Polynomial.map_mul, Polynomial.map_comp]
  rw [tuple_to_list, tuple_to_list, h2, polynomial_of_tuple_comp_alg_hom, recursive_coefficients_map, recursive_coefficients_map, List.map_append]

theorem length_tuple_to_list_le {d : ℕ} (t : Fin d → R) : (tuple_to_list t).length ≤
    2 * (d + 1).factorial := by
  have h1 := recursive_coefficients_length_succ_eq_factorial d (polynomial_of_tuple t)
  have h2 := recursive_coefficients_length_succ_eq_factorial d ((-1) ^ d * (polynomial_of_tuple t).comp (1 - X))
  rw [tuple_to_list, List.length_append]
  omega

end PolynomialDeterminant
end w_arith.One

end

end

section

noncomputable section
namespace w_arith.One
open Polynomial

namespace PolynomialIdeal_2

variable {σ : Type}

def all_coeff_total_degrees_le (e : ℕ) (p : (MvPolynomial σ ℚ)[X]) : Prop := ∀ i, (p.coeff i).totalDegree ≤ e

theorem all_coeff_total_degrees_le.mono {e e' : ℕ} {p : (MvPolynomial σ ℚ)[X]} (h : all_coeff_total_degrees_le e p) (he : e ≤ e') :
    all_coeff_total_degrees_le e' p := fun i => (h i).trans he

theorem exponent_condition_constant {e : ℕ} {a : MvPolynomial σ ℚ} (ha : a.totalDegree ≤ e) : all_coeff_total_degrees_le e (C a) := by
  intro i
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

theorem exponent_condition_x_pow (k : ℕ) : all_coeff_total_degrees_le 0 ((X : (MvPolynomial σ ℚ)[X]) ^ k) := by
  intro i
  rw [coeff_X_pow]
  split_ifs <;> simp

theorem all_coeff_total_degrees_le.add {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : all_coeff_total_degrees_le e p) (hq : all_coeff_total_degrees_le e q) :
    all_coeff_total_degrees_le e (p + q) := fun i => by
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp i) (hq i))

theorem all_coeff_total_degrees_le.exi_106 {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : all_coeff_total_degrees_le e p) : all_coeff_total_degrees_le e (-p) :=
  fun i => by rw [coeff_neg, MvPolynomial.totalDegree_neg]; exact hp i

theorem all_coeff_total_degrees_le.fg_adjoin_and_is_transcendence_basis {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : all_coeff_total_degrees_le e p) (hq : all_coeff_total_degrees_le e q) :
    all_coeff_total_degrees_le e (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.exi_106

theorem all_coeff_total_degrees_le.mul {e f : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : all_coeff_total_degrees_le e p)
    (hq : all_coeff_total_degrees_le f q) :
    all_coeff_total_degrees_le (e + f) (p * q) := fun i => by
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp _) (hq _))

theorem sum_exponent_condition {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, all_coeff_total_degrees_le e (f i)) : all_coeff_total_degrees_le e (∑ i ∈ s, f i) := fun k => by
  rw [finsetSum_coeff]
  exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => h i hi k)

theorem exponent_condition_prod {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, all_coeff_total_degrees_le e (f i)) : all_coeff_total_degrees_le (s.card * e) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exponent_condition_constant (σ := σ) (a := 1) (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem all_coeff_total_degrees_le.pow {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : all_coeff_total_degrees_le e p) (k : ℕ) :
    all_coeff_total_degrees_le (k * e) (p ^ k) := by
  simpa using exponent_condition_prod (Finset.range k) (fun _ => p) (fun _ _ => hp)

theorem matrix_mul_entry_total_degree_le {n : ℕ} {e f : ℕ} (A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (hB : ∀ i j, (B i j).totalDegree ≤ f) (i j : Fin n) :
    ((A * B) i j).totalDegree ≤ e + f := by
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA i l) (hB l j))

theorem matrix_pow_entry_total_degree_le {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (m : ℕ) (i j : Fin n) : ((A ^ m) i j).totalDegree ≤
        m * e := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact matrix_mul_entry_total_degree_le _ _ ih hA i j

theorem charpoly_exponent_bound {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) : all_coeff_total_degrees_le (n * e) A.charpoly := by
  have h_loc_576 : ∀ i j, all_coeff_total_degrees_le e (A.charmatrix i j) := fun i j => by
    rw [Matrix.charmatrix_apply]
    refine all_coeff_total_degrees_le.fg_adjoin_and_is_transcendence_basis ?_ (exponent_condition_constant (hA i j))
    rw [Matrix.diagonal_apply]
    split_ifs
    · have h1 := (exponent_condition_x_pow (σ := σ) 1).mono (Nat.zero_le e)
      rwa [pow_one] at h1
    · exact fun i => by simp
  rw [Matrix.charpoly, Matrix.det_apply]
  refine sum_exponent_condition _ _ fun p _ => ?_
  have hp : all_coeff_total_degrees_le (n * e) (∏ i, A.charmatrix (p i) i) := by
    simpa using exponent_condition_prod Finset.univ _ fun i _ => h_loc_576 (p i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
  · simpa using hp
  · simpa using hp.exi_106

theorem characteristic_degree_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ)) :
    A.charpoly.natDegree ≤ n := by
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem transform_degree_and_exponent {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : all_coeff_total_degrees_le δ g) : (indexed_polynomial_transform_1 n g).natDegree ≤ n ∧
        all_coeff_total_degrees_le δ (indexed_polynomial_transform_1 n g) := by
  refine ⟨(natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)), fun i => ?_⟩
  rw [indexed_polynomial_transform_1, coeff_smul, coeff_derivative]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((↑i + 1 : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [show (↑i + 1 : MvPolynomial σ ℚ) = MvPolynomial.C ((i : ℚ) + 1) by simp]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.add_zero]
  exact hc _

theorem companion_entry_total_degree_le {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : all_coeff_total_degrees_le δ g)
    (i j : Fin n) :
    (exists_conjugate_companion_of_trace_zero n g i j).totalDegree ≤ δ := by
  simp only [exists_conjugate_companion_of_trace_zero, Matrix.of_apply]
  split_ifs
  · rw [MvPolynomial.totalDegree_neg]; exact hc _
  · simp
  · simp

theorem hasse_deriv_exponent_bound {δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : all_coeff_total_degrees_le δ g) (k : ℕ) :
    all_coeff_total_degrees_le δ (hasseDeriv k g) := fun i => by
  rw [hasseDeriv_coeff]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((((i + k).choose k : ℕ) : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := ℚ))]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.zero_add]
  exact hc _

theorem polynomial_transform_degree_bounds {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : all_coeff_total_degrees_le δ g) (k : ℕ) :
    (polynomial_transform n k g).natDegree ≤ n ∧ all_coeff_total_degrees_le (n * ((n + 2) * δ)) (polynomial_transform n k g) := by
  refine ⟨characteristic_degree_bound _, charpoly_exponent_bound _ fun i j => ?_⟩
  set M := exists_conjugate_companion_of_trace_zero n (indexed_polynomial_transform_1 n g)
  have hM : ∀ i j, (M i j).totalDegree ≤ δ :=
    companion_entry_total_degree_le (transform_degree_and_exponent hg hc).2
  have hh := hasse_deriv_exponent_bound hc k
  have exists_weighted_homogeneous_monic_relation : (hasseDeriv k g).natDegree ≤ n + 1 := (natDegree_hasseDeriv_le g k).trans (by omega)
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [Matrix.smul_apply, smul_eq_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hm' : m ≤ n + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans exists_weighted_homogeneous_monic_relation
  have := matrix_pow_entry_total_degree_le M hM m i j
  calc _ ≤ δ + m * δ := Nat.add_le_add (hh m) this
    _ ≤ δ + (n + 1) * δ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hm') _
    _ = (n + 2) * δ := by ring

theorem recursive_coefficients_degree_le (n δ : ℕ) (g : (MvPolynomial σ ℚ)[X]) (hg : g.natDegree ≤ n)
    (hc : ∀ i, (g.coeff i).totalDegree ≤ δ) : ∀ s ∈ recursive_coefficients n g, s.totalDegree ≤
        n.factorial ^ 2 * δ := by
  induction n generalizing δ g with
  | zero => simp [recursive_coefficients]
  | succ n ih =>
    intro s hs
    simp only [recursive_coefficients, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hs
    have hf : n.factorial ^ 2 ≤ (n + 1).factorial ^ 2 :=
      Nat.pow_le_pow_left (Nat.factorial_le (Nat.le_succ n)) 2
    rcases hs with (⟨i, -, rfl⟩ | hs) | ⟨k, -, hs⟩
    · exact (hc i).trans (Nat.le_mul_of_pos_left _ (pow_pos (Nat.factorial_pos _) _))
    · obtain ⟨h1, h2⟩ := transform_degree_and_exponent hg hc
      exact (ih δ _ h1 h2 s hs).trans (Nat.mul_le_mul_right _ hf)
    · obtain ⟨h1, h2⟩ := polynomial_transform_degree_bounds hg hc k
      refine (ih _ _ h1 h2 s hs).trans ?_
      rw [Nat.factorial_succ]
      have hn : n * (n + 2) ≤ (n + 1) ^ 2 := by nlinarith
      calc n.factorial ^ 2 * (n * ((n + 2) * δ)) = n.factorial ^ 2 * δ * (n * (n + 2)) := by ring
        _ ≤ n.factorial ^ 2 * δ * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hn
        _ = ((n + 1) * n.factorial) ^ 2 * δ := by ring

theorem exponent_condition_variable_tuple (d : ℕ) :
    (polynomial_of_tuple (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).natDegree ≤ d ∧
      all_coeff_total_degrees_le 1 (polynomial_of_tuple (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)) := by
  refine ⟨natDegree_add_le_of_degree_le (natDegree_X_pow_le d)
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.2.le), ?_⟩
  refine ((exponent_condition_x_pow d).mono (Nat.zero_le 1)).add (sum_exponent_condition _ _ fun i _ => ?_)
  simpa using (exponent_condition_constant (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul
      (exponent_condition_x_pow (σ := Fin d) i)

theorem reflected_polynomial_bounds (d : ℕ) :
    ((-1) ^ d * (polynomial_of_tuple (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
        (1 - X)).natDegree ≤ d ∧
      all_coeff_total_degrees_le 1 ((-1) ^ d * (polynomial_of_tuple (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
          (1 - X)) := by
  have hX : all_coeff_total_degrees_le 0 (1 - X : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := exponent_condition_x_pow (σ := Fin d) 0
    have h1 := exponent_condition_x_pow (σ := Fin d) 1
    rw [pow_zero] at h0
    rw [pow_one] at h1
    exact h0.fg_adjoin_and_is_transcendence_basis h1
  have hs : all_coeff_total_degrees_le 0 ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := exponent_condition_x_pow (σ := Fin d) 0
    rw [pow_zero] at h0
    simpa using h0.exi_106.pow d
  have h_loc_10496 : (1 - X : (MvPolynomial (Fin d) ℚ)[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  refine ⟨(natDegree_mul_le).trans ?_, ?_⟩
  · have ha : ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]).natDegree = 0 := by
      rw [← C_1, ← C_neg, ← C_pow, natDegree_C]
    rw [ha, Nat.zero_add]
    refine (natDegree_comp_le).trans ?_
    calc _ ≤ d * 1 := Nat.mul_le_mul (exponent_condition_variable_tuple d).1 h_loc_10496
      _ = d := Nat.mul_one d
  · rw [show (1 : ℕ) = 0 + 1 from rfl]
    refine hs.mul ?_
    rw [polynomial_of_tuple, add_comp, sum_comp, X_pow_comp]
    refine ((hX.pow d).mono (Nat.zero_le 1)).add (sum_exponent_condition _ _ fun i _ => ?_)
    rw [mul_comp, C_comp, X_pow_comp]
    simpa using (exponent_condition_constant (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul (hX.pow i)

theorem variable_list_degree_le_factorial_sq (d : ℕ) :
    ∀ f ∈ tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), f.totalDegree ≤
        d.factorial ^ 2 := by
  intro f hf
  rw [tuple_to_list, List.mem_append] at hf
  rw [← Nat.mul_one (d.factorial ^ 2)]
  rcases hf with hf | hf
  · exact recursive_coefficients_degree_le d 1 _ (exponent_condition_variable_tuple d).1 (exponent_condition_variable_tuple d).2 f hf
  · exact recursive_coefficients_degree_le d 1 _ (reflected_polynomial_bounds d).1 (reflected_polynomial_bounds d).2 f hf

end PolynomialIdeal_2
end w_arith.One

end

end

module
public import P.PolynomialSizeBounds_M51912
public import P.Jump_M35996
public import P.CoefficientHeightMonomialLe_M81379
public import P.TotalDegreePderivLeOfLeSucc_M23340

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1
open MvPolynomial

namespace effective_coset_transfer

open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (coefficient_height coefficient_height_mul_le coefficient_height_sum_le_2 coefficient_height_prod_le coefficient_height_neg coefficient_height_monomial_le coefficient_height_one)

section CommonModulusApproximation_1

variable {σ : Type}

theorem effective_form_bound_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (h : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem bounded_zero_1 (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) := by simp [Bounded_1]

theorem bounded_of_variable_or_constant (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change coefficient_height (1 : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [coefficient_height_one]
  exact Nat.one_le_two_pow

theorem degree_coeff_bound_variable (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  change coefficient_height (monomial (Finsupp.single i 1) (1 : ℤ)) ≤ 2 ^ 1
  rw [coefficient_height_monomial_le]
  norm_num

theorem bounded_neg {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) : Bounded_1 g (-P) := by
  refine ⟨by rw [totalDegree_neg]; exact h.1, ?_⟩
  change coefficient_height (-P) ≤ 2 ^ g
  rw [coefficient_height_neg]
  exact h.2

theorem bounded_unit_smul {g : ℕ} {P : MvPolynomial σ ℤ} (u : ℤˣ) (h : Bounded_1 g P) : Bounded_1 g (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using bounded_neg h

theorem mv_polynomial_mul_bounded_add {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (coefficient_height_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem bounded_finset_prod {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {g : ℕ}
    (h : ∀ i ∈ s, Bounded_1 g (f i)) : Bounded_1 (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, (coefficient_height_prod_le s f).trans ?_⟩
  · calc ∑ i ∈ s, (f i).totalDegree ≤ ∑ _i ∈ s, g := Finset.sum_le_sum fun i hi => (h i hi).1
      _ = s.card * g := by simp
  · calc ∏ i ∈ s, coefficient_height (f i) ≤ ∏ _i ∈ s, 2 ^ g := Finset.prod_le_prod fun i hi => (h i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

theorem bounded_pderiv_3 {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (i : σ) :
    Bounded_1 (2 * g) (pderiv i P) := by
  refine ⟨(w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.GeneratedField.total_degree_pderiv_le_of_le_succ i P).trans (h.1.trans (by omega)), ?_⟩
  calc coefficient_height (pderiv i P) ≤ P.totalDegree * coefficient_height P := w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.GeneratedField.coefficient_height_pderiv_le i P
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (h.1.trans Nat.lt_two_pow_self.le) h.2
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

theorem bounded_det_2 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial σ ℤ)) {g : ℕ}
    (h : ∀ i j, Bounded_1 g (M i j)) : Bounded_1 (Fintype.card ι * (g + Fintype.card ι)) M.det := by
  have h_loc_5629 : ∀ π : Equiv.Perm ι, Bounded_1 (Fintype.card ι * g) (Equiv.Perm.sign π • ∏ i, M (π i) i) :=
    fun π => bounded_unit_smul _ (by simpa using bounded_finset_prod Finset.univ _ fun i _ => h (π i) i)
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => (h_loc_5629 π).1.trans ?_), ?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  calc coefficient_height (∑ π : Equiv.Perm ι, Equiv.Perm.sign π • ∏ i, M (π i) i)
      ≤ ∑ π : Equiv.Perm ι, coefficient_height (Equiv.Perm.sign π • ∏ i, M (π i) i) := coefficient_height_sum_le_2 _ _
    _ ≤ ∑ h_arg_6281 : Equiv.Perm ι, 2 ^ (Fintype.card ι * g) := Finset.sum_le_sum fun π _ => (h_loc_5629 π).2
    _ = (Fintype.card ι).factorial * 2 ^ (Fintype.card ι * g) := by simp [Fintype.card_perm]
    _ ≤ 2 ^ (Fintype.card ι * Fintype.card ι) * 2 ^ (Fintype.card ι * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (Fintype.card ι * (g + Fintype.card ι)) := by rw [← pow_add]; ring_nf

end CommonModulusApproximation_1

section linear_system_solution_quot_size_bound

open Matrix

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

def complement_jacobian (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ) :=
  Matrix.of fun i j => pderiv (.inr j) (ρ i)

def coordinate_jacobian_polynomial (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) (j : ν) : MvPolynomial (σ ⊕ ν) ℤ :=
  (Matrix.of fun i k => if k = j then pderiv (.inl s) (ρ i) else pderiv (.inr k) (ρ i)).det

def exists_cleared_numerator (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) : σ ⊕ ν → MvPolynomial (σ ⊕ ν) ℤ
  | .inl t => if s = t then (complement_jacobian ρ).det else 0
  | .inr j => -coordinate_jacobian_polynomial ρ s j

omit [Fintype σ] [DecidableEq σ] in
theorem pderiv_det_eq_coordinate_det (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) :
    aeval x (complement_jacobian ρ).det = (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det := by
  rw [AlgHom.map_det]
  congr 1

theorem jacobian_det_mul_tangent_eq_eval {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hT : Tangent_1 ρ x v) (s : σ) (l : σ ⊕ ν) : aeval x (complement_jacobian ρ).det * v s l = aeval x (exists_cleared_numerator ρ s l) := by
  rcases l with t | j
  · rw [hT.2.2.1 s t]
    by_cases hst : s = t <;> simp [exists_cleared_numerator, hst]
  · set A : Matrix ν ν F := Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) with hA
    set c : ν → F := fun i => aeval x (pderiv (.inl s) (ρ i)) with hc
    have hw : A *ᵥ (fun j => v s (.inr j)) = -c := by
      funext i
      have h := hT.2.2.2 s i
      rw [Fintype.sum_sum_type] at h
      simp only [hT.2.2.1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
      simp only [Matrix.mulVec, dotProduct, hA, hc, Matrix.of_apply, Pi.neg_apply]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      simpa [mul_comm] using h
    have h_loc_16502 : A.det • (fun j => v s (.inr j)) = -A.cramer c := by
      rw [← map_neg, Matrix.cramer_eq_adjugate_mulVec, ← hw, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have h := congrFun h_loc_16502 j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Matrix.cramer_apply] at h
    rw [pderiv_det_eq_coordinate_det, h]
    simp only [exists_cleared_numerator, coordinate_jacobian_polynomial, map_neg, AlgHom.map_det]
    congr 2
    ext i k
    by_cases hk : k = j <;> simp [AlgHom.mapMatrix_apply, hk, hA, hc]

end linear_system_solution_quot_size_bound

section Quotients

open Matrix

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

omit [Fintype σ] [DecidableEq σ] in
theorem bounded_det_complement_jacobian {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, Bounded_1 g (ρ i)) :
    Bounded_1 (Fintype.card ν * (2 * g + Fintype.card ν)) (complement_jacobian ρ).det :=
  bounded_det_2 _ fun i _ => bounded_pderiv_3 (hρ i) _

omit [Fintype σ] in
theorem cleared_numerator_bounded {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, Bounded_1 g (ρ i)) (s : σ)
    (l : σ ⊕ ν) : Bounded_1 (Fintype.card ν * (2 * g + Fintype.card ν)) (exists_cleared_numerator ρ s l) := by
  rcases l with t | j
  · by_cases hst : s = t
    · simpa [exists_cleared_numerator, hst] using bounded_det_complement_jacobian hρ
    · simpa [exists_cleared_numerator, hst] using bounded_zero_1 (σ := σ ⊕ ν) (Fintype.card ν * (2 * g + Fintype.card ν))
  · refine bounded_neg (bounded_det_2 _ fun i k => ?_)
    simp only [Matrix.of_apply]
    split_ifs <;> exact bounded_pderiv_3 (hρ i) _

theorem jacobian_product_mul_coordinate_minor {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hT : Tangent_1 ρ x v) (I : σ → σ ⊕ ν) (hx : ∀ t, x (I t) ≠ 0) :
    aeval x (∏ t, (complement_jacobian ρ).det * X (I t)) * coordinate_minor x v I =
      aeval x (Matrix.of fun s t => exists_cleared_numerator ρ s (I t)).det := by
  have hD : aeval x (complement_jacobian ρ).det ≠ 0 := by rw [pderiv_det_eq_coordinate_det]; exact hT.2.1
  have h_loc_21243 : (Matrix.of fun s t => v s (I t) / x (I t)) = Matrix.of fun s t =>
      (aeval x (complement_jacobian ρ).det * x (I t))⁻¹ * aeval x (exists_cleared_numerator ρ s (I t)) := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, ← jacobian_det_mul_tangent_eq_eval hT, div_eq_mul_inv, mul_inv]
    field_simp
  have height_bihomogeneous_le := Matrix.det_mul_row (fun t => (aeval x (complement_jacobian ρ).det * x (I t))⁻¹)
    (Matrix.of fun s t => aeval x (exists_cleared_numerator ρ s (I t)))
  simp only [Matrix.of_apply] at height_bihomogeneous_le
  rw [coordinate_minor, h_loc_21243, height_bihomogeneous_le, map_prod, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [map_mul, aeval_X]
  rw [Finset.prod_eq_one fun t _ => mul_inv_cancel₀ (mul_ne_zero hD (hx t)), one_mul, AlgHom.map_det]
  congr 1

theorem cubic_sum_le_self_power (g : ℕ) : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · calc 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ 4 * g ^ 3 + 4 * g ^ 2 + 4 * g + (g ^ 4 + 4 * g ^ 3 + 20 * g ^ 2 + 28 * g + 16) :=
          Nat.le_add_right _ _
      _ = (g + 2) ^ 4 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end Quotients

end effective_coset_transfer

open effective_coset_transfer in
theorem effective_coset_transfer_holds : effective_coset_transfer := by
  intro G G' hG g σ ν F _ _ _ _ _ ρ x v hcard hρ hT
  have hD : aeval x (complement_jacobian ρ).det ≠ 0 := by rw [pderiv_det_eq_coordinate_det]; exact hT.2.1
  rw [Fintype.card_sum] at hcard
  have h1 : G g ≤ G^[99] g := by simpa using hG.1.iterate_le_size_add_mul (i := 1) (j := 99) (b := g) (by norm_num) le_rfl
  have hB : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := ((cubic_sum_le_self_power g).trans (hG.1.2 g)).trans (h1.trans (hG.2 g))
  have hh : Fintype.card ν * (2 * g + Fintype.card ν) ≤ 3 * g ^ 2 := by
    calc Fintype.card ν * (2 * g + Fintype.card ν) ≤ g * (3 * g) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * g ^ 2 := by ring
  have h_loc_16671 : Fintype.card ν * (2 * g + Fintype.card ν) ≤ G' g := by
    refine hh.trans (le_trans ?_ hB)
    calc 3 * g ^ 2 ≤ 3 * g ^ 2 + (4 * g ^ 3 + g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
  refine ⟨fun v' hT' => ?_, fun s l => ⟨_, _, effective_form_bound_mono h_loc_16671 (cleared_numerator_bounded hρ s l),
    effective_form_bound_mono h_loc_16671 (bounded_det_complement_jacobian hρ), hD, jacobian_det_mul_tangent_eq_eval hT s l⟩, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD ((jacobian_det_mul_tangent_eq_eval hT' s l).trans (jacobian_det_mul_tangent_eq_eval hT s l).symm)
  by_cases hz : ∃ t, x (I t) = 0
  · obtain ⟨t, ht⟩ := hz
    refine ⟨0, 1, bounded_zero_1 _, bounded_of_variable_or_constant _, by simp, ?_⟩
    rw [map_one, map_zero, one_mul, coordinate_minor]
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]
  push Not at hz
  refine ⟨_, _, effective_form_bound_mono ?_ (bounded_det_2 _ fun s t => cleared_numerator_bounded hρ s (I t)),
    effective_form_bound_mono ?_ (bounded_finset_prod Finset.univ _ fun t _ => mv_polynomial_mul_bounded_add (bounded_det_complement_jacobian hρ) (degree_coeff_bound_variable (I t))),
    ?_, jacobian_product_mul_coordinate_minor hT I hz⟩
  · calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + Fintype.card σ) ≤ g * (3 * g ^ 2 + g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + g) + (g ^ 3 + 3 * g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · rw [Finset.card_univ]
    calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + 1) ≤ g * (3 * g ^ 2 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + 1) + (g ^ 3 + 4 * g ^ 2 + 3 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · simp only [map_prod, map_mul, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero hD (hz t)

end w_arith.V.EffectiveForm_1

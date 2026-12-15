module
public import P.FieldRangeLeOfRatiosGenerate_M95476
public import P.ModularInversionTwice_M03099
public import P.DedekindArithmeticCondition_M52387

@[expose] public section

open Corollaries_1 UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace PrimeValuations.decode_assignment
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def exi_110 (S : residue_ring_mod_nat p → Prop) (m : ℕ) : ℕ × residue_ring_mod_nat p →₀ ℚ :=
  ∑ X, if S X ∧ (m : ZMod p) = X.det then Finsupp.single (m, X) 1 else 0

theorem reduction_indicator_apply (S : residue_ring_mod_nat p → Prop) (k m : ℕ) (X : residue_ring_mod_nat p) :
    exi_110 S k (m, X) = if k = m ∧ S X ∧ (m : ZMod p) = X.det then 1 else 0 := by
  rw [exi_110, Finsupp.finsetSum_apply, Finset.sum_eq_single X]
  · by_cases h : k = m
    · subst h
      split_ifs <;> simp_all
    · split_ifs <;> simp_all
  · intro Y _ hY
    split_ifs <;> simp [hY]
  · simp

theorem sum_complex_matrix_coeff_eq_cast {lam : (ℕ × residue_ring_mod_nat p →₀ ℚ) →ₗ[ℚ] ℚ}
    (homogeneous_pred : ∀ P ∈ matrix_relation_space p ⊔ modular_relation_submodule p, lam P = 0) (S : residue_ring_mod_nat p → Prop) (m : ℕ) :
    (∑ X, if S X then complex_matrix_coefficient lam m X else 0) = ((lam (exi_110 S m) : ℝ) : ℂ) := by
  rw [exi_110, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases h : (m : ZMod p) = X.det
  · by_cases h' : S X <;> simp [h, h', complex_matrix_coefficient]
  · have := homogeneous_pred _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, h, rfl⟩)))
    simp [h, complex_matrix_coefficient, this]

def exists_multiple_of_eigenvalue_mem (U : Sub p) (j : ℕ) : ℕ × residue_ring_mod_nat p →₀ ℚ :=
  if j % 2 = 0 then exi_110 (· ∈ U) (j / 2 + 1) else exi_110 (tensor_subspace_condition U) (j / 2 + 1)
def labelled_row_pair_induction (p i y j : ℕ) : ℝ := if j % 2 = 0 then weight_add y (j / 2 + 1) else exists_diagonalizing_matrix p i y (j / 2 + 1)

theorem eigenvalue_multiple_even (U : Sub p) (k : ℕ) : exists_multiple_of_eigenvalue_mem U (2 * k) = exi_110 (· ∈ U) (k + 1) := by simp [exists_multiple_of_eigenvalue_mem]
theorem eigenvalue_multiple_odd (U : Sub p) (k : ℕ) : exists_multiple_of_eigenvalue_mem U (2 * k + 1) = exi_110 (tensor_subspace_condition U) (k + 1) := by
  rw [exists_multiple_of_eigenvalue_mem, ite_eq_right (by omega)]; congr 1; omega
theorem paired_weight_even (p i y k : ℕ) : labelled_row_pair_induction p i y (2 * k) = weight_add y (k + 1) := by simp [labelled_row_pair_induction]
theorem paired_weight_odd (p i y k : ℕ) : labelled_row_pair_induction p i y (2 * k + 1) = exists_diagonalizing_matrix p i y (k + 1) := by
  rw [labelled_row_pair_induction, ite_eq_right (by omega)]; congr 1; omega

theorem matrix_coefficient_bound_of_finrank {lam : (ℕ × residue_ring_mod_nat p →₀ ℚ) →ₗ[ℚ] ℚ}
    (homogeneous_pred : ∀ P ∈ matrix_relation_space p ⊔ modular_relation_submodule p, lam P = 0) {G : residue_ring_mod_nat p → ℍ → ℂ}
    (hG : modular_expansion_condition G (complex_matrix_coefficient lam)) {i y : ℕ}
    (hi : i ≤ 4) (hy : 1 ≤ y) {U : Sub p} (hU : finrank (ZMod p) U = i) :
    HasSum (fun j => labelled_row_pair_induction p i y j * (lam (exists_multiple_of_eigenvalue_mem U j) : ℝ))
      (-(lam (exi_110 (· ∈ U) 0 + (y / p ^ (4 - i) : ℚ) • exi_110 (tensor_subspace_condition U) 0) : ℝ)) := by
  obtain ⟨s, h1, h2⟩ := rational_shadow_estimate hG hi hy hU
  simp only [sum_complex_matrix_coeff_eq_cast homogeneous_pred] at h1 h2
  rw [← hasSum_nat_add_iff' 1] at h1 h2
  rw [← Complex.hasSum_ofReal]
  have h := HasSum.even_add_odd (f := fun j => ((labelled_row_pair_induction p i y j * (lam (exists_multiple_of_eigenvalue_mem U j) : ℝ) : ℝ) : ℂ))
    (by simpa only [eigenvalue_multiple_even, paired_weight_even, Complex.ofReal_mul] using h1)
    (by simpa only [eigenvalue_multiple_odd, paired_weight_odd, Complex.ofReal_mul] using h2)
  convert h using 1
  simp [weight_add, exists_diagonalizing_matrix]
  ring

theorem sum_range_double_eq_even_add_odd {A : Type*} [AddCommMonoid A] (f : ℕ → A) (M : ℕ) :
    ∑ j ∈ Finset.range (2 * M), f j = ∑ k ∈ Finset.range M, (f (2 * k) + f (2 * k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih => rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

theorem exists_linear_coefficient_projections (hL : matrix_fourier_inversion_and_hyperplane_sum) (hT : modular_subring_condition) [FiniteDimensional ℚ (bivariate_coefficient_ring p)]
    (h_loc_16134 : ∀ lam : (ℕ × residue_ring_mod_nat p →₀ ℚ) →ₗ[ℚ] ℚ, (∀ P ∈ matrix_relation_space p ⊔ modular_relation_submodule p, lam P = 0) →
      ∃ G, modular_expansion_condition G (complex_matrix_coefficient lam)) {i y : ℕ} (hi : i ≤ 4) (hy : 1 ≤ y) :
    ∃ (M : ℕ) (a b : ℕ → ℚ), p ^ 2 ≤ M ∧ a 0 = 1 ∧ b 0 = y / p ^ (4 - i) ∧ (∀ m, M < m → a m = 0 ∧ b m = 0) ∧
      (∀ m, 0 < m → m ≤ M → (weight_add y m / 2 ≤ a m ∧ a m ≤ 2 * weight_add y m) ∧
        exists_diagonalizing_matrix p i y m / 2 ≤ b m ∧ b m ≤ 2 * exists_diagonalizing_matrix p i y m) ∧
      ∀ U : Sub p, finrank (ZMod p) U = i → ∃ F P, modular_family_condition_3 F ∧ modular_relation F P ∧
        ∀ (m : ℕ) X, (m : ZMod p) = X.det →
          P (m, X) = (if X ∈ U then a m else 0) + if tensor_subspace_condition U X then b m else 0 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have : Finite (Sub p) := Finite.of_injective _ SetLike.coe_injective
  let I := {U : Sub p // finrank (ZMod p) U = i}
  have : Fintype I := Fintype.ofFinite _
  let mk := (matrix_relation_space p ⊔ modular_relation_submodule p).mkQ
  have hpos : ∀ j, 0 < labelled_row_pair_induction p i y j := fun j => by
    unfold labelled_row_pair_induction weight_add exists_diagonalizing_matrix
    split_ifs <;> positivity
  obtain ⟨m₀, hm₀, ⟨M, hM⟩, w, hw, hrel⟩ := hT (I → bivariate_coefficient_ring p)
    (fun U => mk (exi_110 (· ∈ U.1) 0 + (y / p ^ (4 - i) : ℚ) • exi_110 (tensor_subspace_condition U.1) 0)) (fun j U => mk (exists_multiple_of_eigenvalue_mem U.1 j))
    (labelled_row_pair_induction p i y) hpos (fun f => by
      have e : ∀ v : I → bivariate_coefficient_ring p, (f v : ℝ) = ∑ U, (f (Pi.single U (v U)) : ℝ) := fun v => by
        conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
        push_cast; rfl
      rw [e, ← Finset.sum_neg_distrib]
      conv => enter [1, j]; rw [e, Finset.mul_sum]
      refine hasSum_sum fun U _ => ?_
      have homogeneous_pred : ∀ P ∈ matrix_relation_space p ⊔ modular_relation_submodule p,
          (f ∘ₗ LinearMap.single ℚ (fun _ : I => bivariate_coefficient_ring p) U ∘ₗ mk) P = 0 := fun P hP => by
        have : mk P = 0 := (Submodule.Quotient.mk_eq_zero _).2 hP
        simp [this]
      obtain ⟨G, hG⟩ := h_loc_16134 _ homogeneous_pred
      exact matrix_coefficient_bound_of_finrank homogeneous_pred hG hi hy U.2) (2 * p ^ 2) 2 (by norm_num)
  refine ⟨M, fun m => if m = 0 then 1 else if m ≤ M then w (2 * (m - 1)) else 0,
    fun m => if m = 0 then y / p ^ (4 - i) else if m ≤ M then w (2 * (m - 1) + 1) else 0, ?_, by simp, by simp,
    fun m hm => ?_, fun m hm hmM => ?_, fun U hU => ?_⟩
  · generalize p ^ 2 = x at hm₀ ⊢
    omega
  · have h1 : m ≠ 0 := by omega
    have h2 : ¬ m ≤ M := by omega
    simp [h1, h2]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 := hw (2 * k) (by omega)
    have h2 := hw (2 * k + 1) (by omega)
    have h3 := hpos (2 * k)
    have h4 := hpos (2 * k + 1)
    rw [paired_weight_even] at h1 h3
    rw [paired_weight_odd] at h2 h4
    simp only [Nat.succ_ne_zero, hmM, ite_true, ite_false, Nat.add_sub_cancel]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · set P : ℕ × residue_ring_mod_nat p →₀ ℚ := exi_110 (· ∈ U) 0 + (y / p ^ (4 - i) : ℚ) • exi_110 (tensor_subspace_condition U) 0 +
      ∑ k ∈ Finset.range M, (w (2 * k) • exi_110 (· ∈ U) (k + 1) + w (2 * k + 1) • exi_110 (tensor_subspace_condition U) (k + 1)) with hP
    have hmem : P ∈ matrix_relation_space p ⊔ modular_relation_submodule p := by
      have h := congrFun hrel ⟨U, hU⟩
      rw [hM, sum_range_double_eq_even_add_odd] at h
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, eigenvalue_multiple_even, eigenvalue_multiple_odd, Pi.zero_apply] at h
      rw [← Submodule.Quotient.mk_eq_zero]
      change mk P = 0
      rw [← h, hP, map_add mk _ (Finset.sum _ _), map_sum]
      simp only [map_add, map_smul]
    have dif_105 : ∀ X : residue_ring_mod_nat p, (-X).det = X.det := fun X => by simp [Matrix.det_neg]
    obtain ⟨F, hF, h_loc_4848⟩ := exists_modular_family_of_mem_sup hL (P := P) (fun m X => by
        simp only [hP, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, reduction_indicator_apply, dif_105,
          tensor_subspace_condition_neg, neg_mem_iff])
      (fun m X eva_108 => by
        by_contra hc
        apply eva_108
        simp [hP, reduction_indicator_apply, hc]) hmem
    refine ⟨F, P, hF, h_loc_4848, fun m X hX => ?_⟩
    simp only [hP, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, reduction_indicator_apply, hX, and_true,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rcases m with _ | k
    · simp
    · by_cases h1 : X ∈ U <;> by_cases h2 : tensor_subspace_condition U X <;> by_cases h3 : k < M <;>
        simp [h1, h2, h3, Finset.sum_add_distrib]

end
end PrimeValuations.decode_assignment

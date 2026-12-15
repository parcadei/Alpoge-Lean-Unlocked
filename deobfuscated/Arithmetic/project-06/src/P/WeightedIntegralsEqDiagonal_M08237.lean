module
public import P.PairCostLeOfMinimal_M14627
public import Q.Count_M57844

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
open scoped ENNReal

theorem vector_weight_reindex (p : ℕ) {s m : ℕ} (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (siegel_family_bound p) (Finsupp.equivFunOnFinite.symm a) = p * MultivariatePolynomial_2.Mat_100.wt (MultivariatePolynomial_2.vector_weight p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • siegel_family_bound p v) (fun _ => zero_smul ℕ _), MultivariatePolynomial_2.Mat_100.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, siegel_family_bound, MultivariatePolynomial_2.vector_weight, pow_succ]
  ring

theorem coordinate_order_reindex (p : ℕ) {s m : ℕ} (i : Fin s) (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (block_coordinate_index p i) (Finsupp.equivFunOnFinite.symm a) = p * MultivariatePolynomial_2.Mat_100.wt (MultivariatePolynomial_2.coordinate_order p i) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • block_coordinate_index p i v) (fun _ => zero_smul ℕ _), MultivariatePolynomial_2.Mat_100.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, block_coordinate_index, MultivariatePolynomial_2.coordinate_order]
  split_ifs <;> ring

theorem weighted_integrals_eq_diagonal (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin (m + 1) →₀ ℕ) → Prop) :
    monomial_weight_sum p (m := m + 1) x A =
      MultivariatePolynomial_2.paired_integrals_eq_diagonal (n := s) (m := m) (x ^ p) (MultivariatePolynomial_2.vector_weight p) (fun a => A (Finsupp.equivFunOnFinite.symm a)) := by
  unfold monomial_weight_sum MultivariatePolynomial_2.paired_integrals_eq_diagonal
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin (m + 1)) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  by_cases h : A (Finsupp.equivFunOnFinite.symm a)
  · simp only [h, ↓reduceIte, vector_weight_reindex, pow_mul]
  · simp only [h, ↓reduceIte]

theorem two_pow_mul_monomial_weight_sum_bound (p : ℕ) [Fact p.Prime] {s m h u K : ℕ} (hh : m + 1 ≤ 4 ^ h)
    {z : ℝ≥0∞} (hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹) (i : Fin s) (hK : 2 * u * p ^ (m + 1) ≤ K) :
    2 ^ u * monomial_weight_sum p (m := m + 1) (z ^ 2) (fun b => K < Finsupp.weight (block_coordinate_index p i) b) ≤
      2 * 2 ^ h * monomial_weight_sum p (s := s) (m := m + 1) (z ^ 2) (fun _ => True) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hz' : (z ^ p) ^ (2 * p ^ m) = 2⁻¹ := by
    rw [← pow_mul, ← hz]; congr 1; ring
  rw [weighted_integrals_eq_diagonal, weighted_integrals_eq_diagonal, ← pow_mul, mul_comm 2 p, pow_mul]
  calc 2 ^ u * MultivariatePolynomial_2.paired_integrals_eq_diagonal ((z ^ p) ^ 2) (MultivariatePolynomial_2.vector_weight p)
        (fun a => K < Finsupp.weight (block_coordinate_index p i) (Finsupp.equivFunOnFinite.symm a))
      ≤ 2 ^ u * MultivariatePolynomial_2.paired_integrals_eq_diagonal ((z ^ p) ^ 2) (MultivariatePolynomial_2.vector_weight p) (fun a => 2 * u * p ^ m < a.wt (MultivariatePolynomial_2.coordinate_order p i)) := by
        gcongr
        refine MultivariatePolynomial_2.Count_1.weighted_integral_mono _ _ fun a ha => ?_
        rw [coordinate_order_reindex] at ha
        refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
        calc p * (2 * u * p ^ m) = 2 * u * p ^ (m + 1) := by ring
          _ ≤ K := hK
          _ < _ := ha
    _ ≤ _ := MultivariatePolynomial_2.bilinear_form_residue_invariant hp hz' hh i

theorem monomial_weight_sum_bound (p : ℕ) [Fact p.Prime] {s m l y : ℕ} (hm : m ≠ 0)
    (hh : m ≤ 4 ^ ((l + 1) / 2)) {x : ℝ≥0∞} (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ (y / 2) * monomial_weight_sum p (m := m) x (fun b => (l + y) * p ^ m < Finsupp.weight (block_coordinate_index p i) b) ≤
      4 * monomial_weight_sum p (s := s) (m := m) x (fun _ => True) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set z : ℝ≥0∞ := x ^ ((2 : ℝ)⁻¹) with h_arg_1171
  have hz2 : z ^ 2 = x := by
    rw [h_arg_1171, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹ := by rw [pow_mul, hz2, hx]
  have key := two_pow_mul_monomial_weight_sum_bound p (s := s) (u := (l + y) / 2) (K := (l + y) * p ^ (m + 1))
    hh hz i (Nat.mul_le_mul_right _ (by omega))
  rw [hz2] at key
  set A := monomial_weight_sum p (m := m + 1) x (fun b => (l + y) * p ^ (m + 1) < Finsupp.weight (block_coordinate_index p i) b)
  set Z := monomial_weight_sum p (s := s) (m := m + 1) x (fun _ => True)
  have h2 : ((2 : ℝ≥0∞) ^ ((l + 1) / 2)) * 2 ^ (y / 2) ≤ 2 * 2 ^ ((l + y) / 2) := by
    rw [← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have eva_108 : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnt : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine (ENNReal.mul_le_mul_iff_right eva_108 hnt).1 ?_
  calc 2 ^ ((l + 1) / 2) * (2 ^ (y / 2) * A) = (2 ^ ((l + 1) / 2) * 2 ^ (y / 2)) * A := by ring
    _ ≤ (2 * 2 ^ ((l + y) / 2)) * A := by gcongr
    _ = 2 * (2 ^ ((l + y) / 2) * A) := by ring
    _ ≤ 2 * (2 * 2 ^ ((l + 1) / 2) * Z) := by gcongr
    _ = 2 ^ ((l + 1) / 2) * (4 * Z) := by ring

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

theorem w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.witt_auxiliary_weight_bound : ∀ (p : ℕ) [Fact p.Prime], w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.monomial_weight_sum_tail_bound p := by
  intro p _ s l x _ _ _ hx i y
  refine w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.monomial_weight_sum_bound p (pow_ne_zero _ two_ne_zero) ?_ hx i
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

import P.WittCoordinateLift_M74841
import Q.ArithmeticAction_M31110
import Q.AdBracketEigenvalueAdd_M15210

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def filtered_witt_bound {S : Type} [CommRing S] (Φ : Mri_100 S) (α : ℕ) (γ : ℤ) (m : ℕ)
    (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + α * j) * (p : ℤ) ^ j)

def polynomial_relation_hypothesis : Prop := ∀ (S : Type) [CommRing S] [CharP S p] (Φ : Mri_100 S) (α m : ℕ), Monotone Φ.F →
  (∃ Ψ : Mri_100 (WittVector p S), Monotone Ψ.F ∧ ∀ γ a, a ∈ Ψ.F γ ↔ filtered_witt_bound p Φ α γ m a) ∧
  (∀ γ a, witt_coefficient_condition Φ γ m a → filtered_witt_bound p Φ α γ m a ∧ (a.coeff 0 = 0 → filtered_witt_bound p Φ α (γ - α) m a)) ∧
  ∀ γ (ι : Type) (t : Finset ι) (a : ι → WittVector p S), (∀ i ∈ t, filtered_witt_bound p Φ α γ m (a i)) →
    ∀ j, 1 ≤ j → j ≤ m →
      (∑ i ∈ t, a i).coeff j - ∑ i ∈ t, (a i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j)

def polynomial_substitution_condition_26 : Prop := ∀ (Λ W σ : Type) [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ]
    (c : Λ →+* W)
  (Ψ : Mri_100 W) (κ δ g : ℕ) (a h : σ → W) (P : MvPolynomial σ Λ), Monotone Ψ.F → (∀ x, c x ∈ Ψ.F 0) →
  (∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) → P.totalDegree ≤ g →
  eval₂ c a P ∈ Ψ.F ((κ * g : ℕ) : ℤ) ∧
    eval₂ c (a + h) P - eval₂ c a P - ∑ i,
        eval₂ c a (pderiv i P) * h i ∈ Ψ.F ((κ * g : ℕ) - 2 * (δ : ℤ))

def witt_eval_coefficient_formula : Prop := ∀ (Λ S σ : Type) [CommRing Λ] [CommRing S] [CharP S p] [Fintype σ]
    [DecidableEq σ]
  (c : Λ →+* WittVector p S) (a : σ → WittVector p S) (P : MvPolynomial σ Λ) (j : ℕ),
  (eval₂ c a P).coeff (j + 1) = ∑ i, (eval₂ c a (pderiv i P)).coeff 0 ^ p ^ (j + 1) * (a i).coeff
      (j + 1) +
    (eval₂ c (fun i => OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (a i)) P).coeff (j + 1)

def polynomial_iteration_condition_2 : Prop := polynomial_substitution_condition_26 → witt_eval_coefficient_formula p

def prime_characteristic_field_condition : Prop := ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ)
    (i₀ : Fin s) (Q : GradedVanishingFiltration R s m),
  (∀ N, weighted_polynomial_relation_1 (siegel_family_bound p) N Q → weighted_polynomial_relation_1 (siegel_family_bound p) N (graded_coordinate_endomorphism p R m e i₀ Q)) ∧
  (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) → ∀ b, (graded_coordinate_endomorphism p R m e i₀ Q).coeff b ∈ V) ∧
  ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
      eval₂ f v' (graded_coordinate_endomorphism p R m e i₀ Q) =
    eval₂ f (fun v => ((exi_110 p 1 (fun j => v' (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
      (if v.1 = i₀ then 1 else exi_110 p 1 fun j => v' (v.1, j)) :
          WittVector p A)).coeff ((v.2 : ℕ) + 1)) Q

open Classical in
def monomial_weight_sum {s m : ℕ} (x : ENNReal) (A : (Fin s × Fin m →₀ ℕ) → Prop) : ENNReal :=
  ∑' b, if A b then x ^ Finsupp.weight (siegel_family_bound p) b else 0

def exists_finite_nonzero_monomial_weight_sum : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧
    x ^ p ^ 2 ^ l = 2⁻¹ ∧
  monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧
      monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤

def monomial_weight_sum_tail_bound : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 →
    x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * monomial_weight_sum p (m := 2 ^ l) x
        (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (block_coordinate_index p i) b) ≤
      4 * monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True)

def pair_cost_specialization_condition : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 →
    x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ y * monomial_weight_sum p (m := 2 ^ l) x (fun b =>
        Finsupp.weight (block_coordinate_index p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True)

def monomial_weight_sum_inequality : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧
    x ^ p ^ 2 ^ l = 2⁻¹ ∧
  monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧
      monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * monomial_weight_sum p (m := 2 ^ l) x
        (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (block_coordinate_index p i) b) ≤
      4 * monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
    2 ^ y * monomial_weight_sum p (m := 2 ^ l) x (fun b =>
        Finsupp.weight (block_coordinate_index p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True)

def polynomial_system_condition_53 : Prop := ∀ (U R ι : Type) [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup R]
  [Module K R] [Fintype ι] (st : ι → ℕ) (f : ι → U →ₗ[K] R) (W : ι → Submodule K R),
      (∀ n, Module.Finite K (W n)) →
  (∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) →
  ∑ n, Module.finrank K (W n) < Module.finrank K U → ∃ u ≠ 0, ∀ n, f n u = 0

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

end

end

section

noncomputable section
open scoped ENNReal

namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.pair_cost_specialization_condition

theorem wei_101 {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype b (fun i c => c • w i) (fun _ => zero_smul _ _)]
  simp only [smul_eq_mul]

theorem tsum_weight_eq_product_geometric {σ : Type} [Fintype σ] (x : ℝ≥0∞) (w : σ → ℕ) :
    ∑' b : σ →₀ ℕ, x ^ Finsupp.weight w b = ∏ v, (1 - x ^ w v)⁻¹ := by
  rw [← MultivariatePolynomial_2.tsum_prod_pow_eq_prod_inv, ← (Finsupp.equivFunOnFinite (α := σ) (M := ℕ)).symm.tsum_eq]
  refine tsum_congr fun a => ?_
  rw [wei_101, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finsupp.coe_equivFunOnFinite_symm, ← pow_mul, mul_comm]

theorem prod_selected_row_eq_range {M : Type} [CommMonoid M] {s n : ℕ} (i : Fin s) (h : ℕ → M) :
    ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then h v.2 else 1) =
      ∏ j ∈ Finset.range n, h j := by
  rw [Fintype.prod_prod_type, Finset.prod_eq_single i (fun i' _ hi' => by simp [hi']) (by simp),
    Fin.prod_univ_castSucc]
  simpa using Fin.prod_univ_eq_prod_range h n

theorem geometric_tail_sum_le {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : ∑ j ∈ Finset.range n, p ^ (j + 1) ≤
    2 * p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ p n]
    nlinarith [Nat.mul_le_mul_left (p ^ n) hp]

theorem two_pow_mul_monomial_weight_sum_le (p : ℕ) [Fact p.Prime] {s m l y : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1)
    (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ y * monomial_weight_sum p (m := m) x (fun b => Finsupp.weight (block_coordinate_index p i) b + y * p ^ m < l * p ^ m) ≤
      2 ^ l * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (fun v => siegel_family_bound p v + block_coordinate_index p i v) b := by
  unfold monomial_weight_sum
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs with h
  · have hw : Finsupp.weight (fun v => siegel_family_bound p v + block_coordinate_index p i v) b =
        Finsupp.weight (siegel_family_bound p) b + Finsupp.weight (block_coordinate_index p i) b := by
      simp only [wei_101, mul_add, Finset.sum_add_distrib]
    have h_loc_3173 : (2 : ℝ≥0∞) ^ l ≠ 0 := pow_ne_zero _ two_ne_zero
    have h_loc_13580 : (2 : ℝ≥0∞) ^ l ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have h_loc_21959 : (2 : ℝ≥0∞) ^ y ≠ 0 := pow_ne_zero _ two_ne_zero
    have h_loc_21955 : (2 : ℝ≥0∞) ^ y ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have hei_109 : ((2 : ℝ≥0∞) ^ l)⁻¹ ≤ x ^ Finsupp.weight (block_coordinate_index p i) b * ((2 : ℝ≥0∞) ^ y)⁻¹ := by
      calc ((2 : ℝ≥0∞) ^ l)⁻¹ = x ^ (l * p ^ m) := by
            rw [mul_comm, pow_mul, hx, ENNReal.inv_pow]
        _ ≤ x ^ (Finsupp.weight (block_coordinate_index p i) b + y * p ^ m) := pow_le_pow_of_le_one zero_le hx1 h.le
        _ = x ^ Finsupp.weight (block_coordinate_index p i) b * ((2 : ℝ≥0∞) ^ y)⁻¹ := by
            rw [pow_add, mul_comm y, pow_mul, hx, ENNReal.inv_pow]
    have key : (2 : ℝ≥0∞) ^ y ≤ 2 ^ l * x ^ Finsupp.weight (block_coordinate_index p i) b := by
      calc (2 : ℝ≥0∞) ^ y = 2 ^ y * (2 ^ l * (2 ^ l)⁻¹) := by
            rw [ENNReal.mul_inv_cancel h_loc_3173 h_loc_13580, mul_one]
        _ ≤ 2 ^ y * (2 ^ l * (x ^ Finsupp.weight (block_coordinate_index p i) b * (2 ^ y)⁻¹)) := by gcongr
        _ = 2 ^ l * x ^ Finsupp.weight (block_coordinate_index p i) b * (2 ^ y * (2 ^ y)⁻¹) := by ring
        _ = 2 ^ l * x ^ Finsupp.weight (block_coordinate_index p i) b := by
          rw [ENNReal.mul_inv_cancel h_loc_21959 h_loc_21955, mul_one]
    rw [hw, pow_add]
    calc (2 : ℝ≥0∞) ^ y * x ^ Finsupp.weight (siegel_family_bound p) b
        ≤ 2 ^ l * x ^ Finsupp.weight (block_coordinate_index p i) b * x ^ Finsupp.weight (siegel_family_bound p) b := by gcongr
      _ = 2 ^ l * (x ^ Finsupp.weight (siegel_family_bound p) b * x ^ Finsupp.weight (block_coordinate_index p i) b) := by ring
  · simp

theorem weighted_geometric_series_bound (p : ℕ) [Fact p.Prime] {s m : ℕ} (hm : 0 < m) (hmp : 2 * m ≤ p) {x : ℝ≥0∞}
    (hx1 : x < 1) (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    (m : ℝ≥0∞) * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (fun v => siegel_family_bound p v + block_coordinate_index p i v) b ≤
      2 * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (siegel_family_bound p) b := by
  rw [tsum_weight_eq_product_geometric, tsum_weight_eq_product_geometric]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hp : 0 < p := by omega
  have hf : ∀ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 2 : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) else 1) *
        (1 - x ^ (siegel_family_bound p v + block_coordinate_index p i v))⁻¹ ≤
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) *
        (1 - x ^ siegel_family_bound p v)⁻¹ := by
    intro v
    by_cases h : v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1
    · have hD : block_coordinate_index p i v = p ^ ((v.2 : ℕ) + 1) := if_pos h.1
      have hW : siegel_family_bound p v = ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) := rfl
      have hq : 0 < p ^ ((v.2 : ℕ) + 1) := pow_pos hp _
      have hg := MultivariatePolynomial_2.weighted_geometric_ratio_le hx1 (α := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        (β := ((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) (Nat.mul_pos (Nat.succ_pos _) hq)
        (Nat.mul_pos (Nat.succ_pos _) hq)
      rw [if_pos h, if_pos h, hD, hW, show ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) +
          p ^ ((v.2 : ℕ) + 1) =
        ((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1) by ring]
      push_cast at hg ⊢
      have hp0 : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
      have exists_ad_nilpotent_eigenvector_of_row_pairings : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
      rw [← ENNReal.mul_le_mul_iff_right hp0 exists_ad_nilpotent_eigenvector_of_row_pairings]
      convert hg using 1 <;> ring
    · rw [if_neg h, if_neg h, one_mul, one_mul]
      exact ENNReal.inv_le_inv.2
        (tsub_le_tsub_left (pow_le_pow_of_le_one zero_le hx1.le (Nat.le_add_right _ _)) 1)
  have hfac : ∀ k : ℕ, ∏ j ∈ Finset.range k, (j + 2) = (k + 1).factorial := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]; ring
  set E := ∑ j ∈ Finset.range n, (j + 2) * p ^ (j + 1) with h_loc_18443
  have hA : ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 2 : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) else 1) =
      ((n + 1).factorial : ℝ≥0∞) * x ^ E := by
    rw [prod_selected_row_eq_range i (fun j => ((j + 2 : ℕ) : ℝ≥0∞) * x ^ ((j + 2) * p ^ (j + 1)))]
    beta_reduce
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod, hfac]
  have hC : ∏ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) =
      (n.factorial : ℝ≥0∞) := by
    rw [prod_selected_row_eq_range i (fun j => ((j + 1 : ℕ) : ℝ≥0∞))]
    beta_reduce
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have height_bound_prod := Finset.prod_le_prod (fun v (_ : v ∈ Finset.univ) => hf v)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hA, hC] at height_bound_prod
  have hE : E ≤ p ^ (n + 1) := by
    calc E ≤ ∑ j ∈ Finset.range n, (n + 1) * p ^ (j + 1) :=
          Finset.sum_le_sum fun j hj => Nat.mul_le_mul_right _ (by simp at hj; omega)
      _ = (n + 1) * ∑ j ∈ Finset.range n, p ^ (j + 1) := by rw [Finset.mul_sum]
      _ ≤ (n + 1) * (2 * p ^ n) := Nat.mul_le_mul_left _ (geometric_tail_sum_le (by omega) n)
      _ = 2 * (n + 1) * p ^ n := by ring
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hmp
      _ = p ^ (n + 1) := by ring
  have hXE : (2⁻¹ : ℝ≥0∞) ≤ x ^ E := by
    rw [← hx]; exact pow_le_pow_of_le_one zero_le hx1.le hE
  have hF0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [← ENNReal.mul_le_mul_iff_right hF0 (ENNReal.natCast_ne_top n.factorial)]
  calc _ = ((n + 1).factorial : ℝ≥0∞) * ∏ v : Fin s × Fin (n + 1),
        (1 - x ^ (siegel_family_bound p v + block_coordinate_index p i v))⁻¹ := by
        rw [Nat.factorial_succ]; push_cast; ring
    _ = 2 * (2⁻¹ * (((n + 1).factorial : ℝ≥0∞) *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (siegel_family_bound p v + block_coordinate_index p i v))⁻¹)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (x ^ E * (((n + 1).factorial : ℝ≥0∞) *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (siegel_family_bound p v + block_coordinate_index p i v))⁻¹)) := by gcongr
    _ = 2 * (((n + 1).factorial : ℝ≥0∞) * x ^ E *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (siegel_family_bound p v + block_coordinate_index p i v))⁻¹) := by ring
    _ ≤ 2 * ((n.factorial : ℝ≥0∞) * ∏ v : Fin s × Fin (n + 1), (1 - x ^ siegel_family_bound p v)⁻¹) :=
        by first | (gcongr; done) | (gcongr; exact height_bound_prod)
    _ = _ := by ring

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.pair_cost_specialization_condition

open w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.pair_cost_specialization_condition in
theorem w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.auxiliary_specialization_condition : ∀ (p : ℕ) [Fact p.Prime], w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.pair_cost_specialization_condition p := by
  intro p _
  unfold w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.pair_cost_specialization_condition
  intro s l x hp _ hx1 hx i y
  have h1 := two_pow_mul_monomial_weight_sum_le p (l := l) (y := y) hx1.le hx i
  have h2 := weighted_geometric_series_bound p (Nat.two_pow_pos l) hp hx1 hx i
  have h3 : w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True) =
      ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ, x ^ Finsupp.weight (w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.siegel_family_bound p) b := by
    simp [w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.monomial_weight_sum]
  rw [h3]
  refine h1.trans ?_
  rw [show (2 : ℝ≥0∞) ^ l = ((2 ^ l : ℕ) : ℝ≥0∞) by norm_num]
  exact h2

end

end

section

noncomputable section
open scoped ENNReal

namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.MonomialSupport

def count_1 {α : Type} (A : Set α) : ℝ≥0∞ := ∑' a, A.indicator 1 a

theorem ncard_le_count {α : Type} (A : Set α) : (A.ncard : ℝ≥0∞) ≤ count_1 A := by
  classical
  rcases A.finite_or_infinite with hA | hA
  · rw [Set.ncard_eq_toFinset_card A hA, count_1]
    calc ((hA.toFinset.card : ℕ) : ℝ≥0∞) = ∑ a ∈ hA.toFinset, A.indicator 1 a := by
          rw [Finset.sum_congr rfl fun a ha => Set.indicator_of_mem (hA.mem_toFinset.1 ha) _]
          simp
      _ ≤ ∑' a, A.indicator 1 a := ENNReal.sum_le_tsum _
  · rw [hA.ncard]
    simp

theorem ncard_eq_count {α : Type} {A : Set α} (hA : A.Finite) : (A.ncard : ℝ≥0∞) = count_1 A := by
  classical
  rw [Set.ncard_eq_toFinset_card A hA, count_1,
    tsum_eq_sum (s := hA.toFinset) fun a ha => Set.indicator_of_notMem (by simpa using ha) _,
    Finset.sum_congr rfl fun a ha => Set.indicator_of_mem (hA.mem_toFinset.1 ha) _]
  simp

theorem coe_finsum_le_tsum {α : Type} (F : α → ℕ) : ((∑ᶠ a, F a : ℕ) : ℝ≥0∞) ≤ ∑' a,
    (F a : ℝ≥0∞) := by
  by_cases h : (Function.support F).Finite
  · rw [finsum_eq_sum F h]
    push_cast
    exact ENNReal.sum_le_tsum _
  · rw [finsum_of_infinite_support h]
    simp

theorem tsum_geometric_tail (r : ℝ≥0∞) (k : ℕ) :
    ∑' n, (if k ≤ n then r ^ n else 0) = r ^ k * (1 - r)⁻¹ := by
  rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left,
    ← (add_right_injective k).tsum_eq (f := fun n => if k ≤ n then r ^ n else 0)]
  · simp [pow_add]
  · intro n hn
    by_cases h : k ≤ n
    · exact ⟨n - k, by simp only; omega⟩
    · simp [h] at hn

theorem tsum_div_four (h : ℕ → ℝ≥0∞) : ∑' y, h (y / 4) = 4 * ∑' k, h k := by
  rw [← (Nat.divModEquiv 4).symm.tsum_eq]
  have key : ∀ c : ℕ × Fin 4, (Nat.divModEquiv 4).symm c / 4 = c.1 := by
    rintro ⟨k, r⟩
    simp [Nat.divModEquiv] <;> omega
  simp only [key]
  refine (ENNReal.tsum_prod (f := fun a (_ : Fin 4) => h a)).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem geometric_quarter_tail_sum (k : ℕ) :
    ∑' y, (if k ≤ y / 4 then (2⁻¹ : ℝ≥0∞) ^ (y / 4) else 0) = 8 * 2⁻¹ ^ k := by
  rw [tsum_div_four (fun n => if k ≤ n then (2⁻¹ : ℝ≥0∞) ^ n else 0), tsum_geometric_tail,
    ENNReal.one_sub_inv_two, inv_inv]
  ring

theorem integer_geometric_sum_bound : ∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2) ≤ 8 := by
  let φ : ℤ → ℕ := fun n => 2 * n.natAbs + if n < 0 then 1 else 0
  have hφ : Function.Injective φ := by
    intro a b hab
    simp only [φ] at hab
    have h1 : a.natAbs = b.natAbs := by split_ifs at hab <;> omega
    rcases Int.natAbs_eq_natAbs_iff.1 h1 with h | h
    · exact h
    · split_ifs at hab <;> omega
  have height_ratio_le : ∀ n, φ n / 4 = n.natAbs / 2 := by
    intro n
    simp only [φ]
    split_ifs <;> omega
  calc ∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2) = ∑' n : ℤ,
        (fun k => (2⁻¹ : ℝ≥0∞) ^ (k / 4)) (φ n) := by
        simp only [height_ratio_le]
    _ ≤ ∑' k, (2⁻¹ : ℝ≥0∞) ^ (k / 4) := ENNReal.tsum_comp_le_tsum_of_injective hφ
        (fun k => (2⁻¹ : ℝ≥0∞) ^ (k / 4))
    _ = 8 := by
        have := geometric_quarter_tail_sum 0
        simpa using this

theorem empty_tuple_sum (g : ℤ → ℝ≥0∞) : ∀ s : ℕ, ∑' e : Fin s → ℤ, ∏ i, g (e i) = (∑' n, g n) ^ s
  | 0 => by simp
  | s + 1 => by
    rw [← (Fin.consEquiv fun _ => ℤ).tsum_eq]
    refine (ENNReal.tsum_prod (f := fun a b => ∏ i,
        g ((Fin.consEquiv fun _ => ℤ) (a, b) i))).trans ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, empty_tuple_sum g s, pow_succ]
    try ring

theorem right_multiplication_monotone {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : a * c ≤ b * c := by gcongr

theorem ennreal_mul_le_mul_left_1 {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : c * a ≤ c * b := by gcongr

theorem half_pow_mul_two_pow (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ n * 2 ^ n = 1 := by
  rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]

theorem dyadic_rescale (c n t : ℕ) :
    (c : ℝ≥0∞) * 2⁻¹ ^ n = ((c * 2 ^ t : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (t + n) := by
  push_cast
  rw [pow_add, mul_assoc, ← mul_assoc ((2 : ℝ≥0∞) ^ t), mul_comm ((2 : ℝ≥0∞) ^ t),
      half_pow_mul_two_pow,
    one_mul]

theorem dyadic_ratio_le {a b k j : ℕ} (h : a * 2 ^ j ≤ b * 2 ^ k) :
    (a : ℝ≥0∞) * 2⁻¹ ^ k ≤ b * 2⁻¹ ^ j := by
  rw [dyadic_rescale a k j, dyadic_rescale b j k, add_comm k j]
  gcongr

theorem dyadic_cross_multiply {a b k j : ℕ} (h : (a : ℝ≥0∞) * 2⁻¹ ^ k ≤ b * 2⁻¹ ^ j) :
    a * 2 ^ j ≤ b * 2 ^ k := by
  rw [dyadic_rescale a k j, dyadic_rescale b j k, add_comm k j] at h
  have h2 := right_multiplication_monotone h (2 ^ (j + k))
  rw [mul_assoc, mul_assoc, half_pow_mul_two_pow, mul_one, mul_one] at h2
  exact_mod_cast h2

theorem le_mul_inv_pow {a c : ℝ≥0∞} {k : ℕ} (h : 2 ^ k * a ≤ c) : a ≤ c * 2⁻¹ ^ k :=
  calc a = 2⁻¹ ^ k * (2 ^ k * a) := by rw [← mul_assoc, half_pow_mul_two_pow, one_mul]
    _ ≤ 2⁻¹ ^ k * c := by gcongr
    _ = c * 2⁻¹ ^ k := mul_comm _ _

theorem pow_antitone_of_le_one_1 {a : ℝ≥0∞} (ha : a ≤ 1) {i j : ℕ} (h : i ≤ j) : a ^ j ≤ a ^ i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  calc a ^ i * a ^ k ≤ a ^ i * 1 := by gcongr; exact pow_le_one₀ (zero_le) ha
    _ = a ^ i := mul_one _

theorem exists_lt_of_weighted_sum_gap {x Q a b : ℝ≥0∞} (L R : ℕ → ℕ) (h_ne_zero_368 : Q ≠ 0) (h_loc_18107 : Q ≠ ⊤)
    (hL : ∑' w, x ^ w * (L w : ℝ≥0∞) ≤ a * Q) (hR : b * Q ≤ ∑' w, x ^ w * (R w : ℝ≥0∞))
    (hab : a < b) :
    ∃ w, L w < R w := by
  by_contra h
  push_neg at h
  have h1 : b * Q ≤ a * Q :=
    hR.trans ((ENNReal.tsum_le_tsum fun w =>
        ennreal_mul_le_mul_left_1 (Nat.cast_le.2 (h w)) _).trans hL)
  have h2 : b ≤ a := by
    have h3 := right_multiplication_monotone h1 Q⁻¹
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel h_ne_zero_368 h_loc_18107, mul_one, mul_one] at h3
  exact absurd hab (not_lt.2 h2)

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.MonomialSupport

end

end

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

theorem finsupp_bound_of_specialization (hN : exists_finite_nonzero_monomial_weight_sum p) (hU : monomial_weight_sum_tail_bound p) (hL : pair_cost_specialization_condition p) :
    monomial_weight_sum_inequality p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hxp, eva_108, htop⟩ := hN s l hl
  exact ⟨x, hx0, hx1, hxp, eva_108, htop, fun i y =>
      ⟨hU s l x hl hx0 hx1 hxp i y, hL s l x hl hx0 hx1 hxp i y⟩⟩

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

end

end

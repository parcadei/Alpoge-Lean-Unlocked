module
public import P.GeneralPosition_M20894

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc
open MvPolynomial w_arith.exists_symplectic_action_with_shift.Core

variable {γ ι : Type}

def right_exponents (m : γ ⊕ ι →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.comapDomain Sum.inr m (Set.injOn_of_injective Sum.inr_injective)

def sum_indexed_monomial_weight [Fintype γ] (c : γ → ℤ) (m : γ ⊕ ι →₀ ℕ) : ℤ := ∏ g, c g ^ m (Sum.inl g)

def iterated_polynomial_size {σ : Type} (F : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ F.support, (F.coeff m).natAbs

def polynomial_modulus_size {σ : Type} (F : MvPolynomial σ ℤ) (Q : ℕ) : ℕ := 2 * Q * (iterated_polynomial_size F + 1)

def indexed_polynomial_modulus_size (γ : Type) [Fintype γ] {σ : Type} (F : MvPolynomial σ ℤ) (Q : ℕ) : ℕ :=
  2 * Q * F.totalDegree * Fintype.card γ + 1

@[simp] theorem restrict_right_apply (m : γ ⊕ ι →₀ ℕ) (i : ι) : right_exponents m i = m (Sum.inr i) := rfl

theorem restrict_exponents_add (m m' : γ ⊕ ι →₀ ℕ) : right_exponents (m + m') = right_exponents m + right_exponents m' := by
  ext i; simp

theorem specialize_monomial_2 [Fintype γ] (c : γ → ℤ) (m : γ ⊕ ι →₀ ℕ) (r : ℤ) :
    normalized_residue_map c (X : ι → MvPolynomial ι ℤ) (monomial m r) = monomial (right_exponents m) (r * sum_indexed_monomial_weight c m) := by
  classical
  induction m using Finsupp.induction generalizing r with
  | zero =>
    have h0 : right_exponents (0 : γ ⊕ ι →₀ ℕ) = 0 := by ext i; simp
    simp [normalized_residue_map, sum_indexed_monomial_weight, h0]
  | single_add a b f _ _ ih =>
    rw [show monomial (Finsupp.single a b + f) r = X a ^ b * monomial f r by
      rw [X_pow_eq_monomial, monomial_mul, one_mul], map_mul, ih, map_pow, restrict_exponents_add]
    have hw : sum_indexed_monomial_weight c (Finsupp.single a b + f) = sum_indexed_monomial_weight c (Finsupp.single a b) * sum_indexed_monomial_weight c f := by
      simp only [sum_indexed_monomial_weight, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [hw]
    rcases a with g | i
    · have h1 : right_exponents (Finsupp.single (Sum.inl g : γ ⊕ ι) b) = 0 := by ext i; simp
      have h2 : sum_indexed_monomial_weight c (Finsupp.single (Sum.inl g : γ ⊕ ι) b) = c      g ^ b := by
        simp only [sum_indexed_monomial_weight, Finsupp.single_apply, Sum.inl.injEq]
        rw [Finset.prod_eq_single g (fun g' _ h => by simp [Ne.symm h]) (by simp)]
        simp
      rw [h1, h2, zero_add]
      simp only [normalized_residue_map, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [show ((c g : MvPolynomial ι ℤ)) ^ b = C (c g ^ b) by simp, C_mul_monomial]
      congr 1; ring
    · have h1 : right_exponents (Finsupp.single (Sum.inr i : γ ⊕ ι) b) = Finsupp.single i b := by
        ext j; simp [Finsupp.single_apply]
      have h2 : sum_indexed_monomial_weight c (Finsupp.single (Sum.inr i : γ ⊕ ι) b) = 1 := by
        simp [sum_indexed_monomial_weight, Finsupp.single_apply]
      rw [h1, h2]
      simp only [normalized_residue_map, coe_eval₂Hom, eval₂_X, Sum.elim_inr]
      rw [X_pow_eq_monomial, monomial_mul]
      congr 1; ring

theorem residue_map_eq_sum_monomials [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    normalized_residue_map c (X : ι → MvPolynomial ι ℤ) F =
      ∑ m ∈ F.support, monomial (right_exponents m) (F.coeff m * sum_indexed_monomial_weight c m) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => specialize_monomial_2 c m _

theorem restrict_exponents_sum_le (m : γ ⊕ ι →₀ ℕ) : ((right_exponents m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  classical
  change ∑ i ∈ m.support.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective), m (Sum.inr i) ≤
    ∑ x ∈ m.support, m x
  rw [Finset.sum_preimage']
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem exponent_le_total_degree {σ : Type} (m : σ →₀ ℕ) (v : σ) : m v ≤ m.sum fun _ e => e := by
  by_cases h : m v = 0
  · rw [h]; exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h)

theorem total_degree_residue_map_le [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    (normalized_residue_map c (X : ι → MvPolynomial ι ℤ) F).totalDegree ≤ F.totalDegree := by
  rw [residue_map_eq_sum_monomials]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((restrict_exponents_sum_le m).trans (le_totalDegree hm))

theorem abs_specialized_factor_le_prod_pow [Fintype γ] (c : γ → ℤ) {F : MvPolynomial (γ ⊕ ι) ℤ} {m : γ ⊕ ι →₀ ℕ}
    (hm : m ∈ F.support) :
    |(sum_indexed_monomial_weight c m : ℝ)| ≤ ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree := by
  rw [sum_indexed_monomial_weight, Int.cast_prod, Finset.abs_prod]
  gcongr with g
  rw [Int.cast_pow, abs_pow]
  calc |(c g : ℝ)| ^ m (Sum.inl g) ≤ max 1 |(c g : ℝ)| ^ m (Sum.inl g) :=
        pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
    _ ≤ max 1 |(c g : ℝ)| ^ F.totalDegree :=
        pow_le_pow_right₀ (le_max_left _ _) ((exponent_le_total_degree m _).trans (le_totalDegree hm))

theorem abs_coeff_residue_map_le [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) (a : ι →₀ ℕ) :
    |((normalized_residue_map c (X : ι → MvPolynomial ι ℤ) F).coeff a : ℝ)| ≤
      (iterated_polynomial_size F : ℝ) * ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree := by
  classical
  rw [residue_map_eq_sum_monomials, coeff_sum, Int.cast_sum, iterated_polynomial_size, Nat.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [coeff_monomial]
  split_ifs
  · rw [Int.cast_mul, abs_mul, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (abs_specialized_factor_le_prod_pow c hm) (abs_nonneg _)
  · simp only [Int.cast_zero, abs_zero]
    positivity

theorem specialization_size_le [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) (a : ι →₀ ℕ) :
    derivation_finset_prod ((normalized_residue_map c (X : ι → MvPolynomial ι ℤ) F).coeff a) ≤
      (iterated_polynomial_size F : ℝ) + F.totalDegree * ∑ g, derivation_finset_prod (c g) := by
  set P := ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree with hP
  have hP1 : 1 ≤ P := Finset.prod_induction _ (fun t : ℝ => 1 ≤ t)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun g _ => one_le_pow₀ (le_max_left _ _)
  have hL : (0 : ℝ) ≤ iterated_polynomial_size F := Nat.cast_nonneg _
  have hmax : max 1 |((normalized_residue_map c (X : ι → MvPolynomial ι ℤ) F).coeff a : ℝ)| ≤ (iterated_polynomial_size F + 1) * P := by
    refine max_le (by nlinarith) ((abs_coeff_residue_map_le c F a).trans ?_)
    nlinarith
  have hpos : (0 : ℝ) < iterated_polynomial_size F + 1 := by linarith
  calc derivation_finset_prod ((normalized_residue_map c (X : ι → MvPolynomial ι ℤ) F).coeff a)
      ≤ Real.log ((iterated_polynomial_size F + 1) * P) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = Real.log (iterated_polynomial_size F + 1) + F.totalDegree * ∑ g, derivation_finset_prod (c g) := by
        rw [Real.log_mul hpos.ne' (by linarith), hP, Real.log_prod (fun g _ =>
          (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne'), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Real.log_pow, derivation_finset_prod]
    _ ≤ (iterated_polynomial_size F : ℝ) + F.totalDegree * ∑ g, derivation_finset_prod (c g) := by
        have := Real.log_le_sub_one_of_pos hpos
        linarith

private theorem arithmetic_product_nonneg (z : ℤ) : 0 ≤ derivation_finset_prod z := Real.log_nonneg (le_max_left _ _)

theorem negligible_height_specialization [Fintype γ] (F : MvPolynomial (γ ⊕ ι) ℤ) (Q : ℕ) (J : ℝ) (c : γ → ℤ)
    (blo_104 : (polynomial_modulus_size F Q : ℝ) ≤ J) (hc : ∀ g, (indexed_polynomial_modulus_size γ F Q : ℝ) * derivation_finset_prod (c g) ≤ J) :
    has_negligible_height F.totalDegree Q J (normalized_residue_map c MvPolynomial.X F) := by
  refine ⟨total_degree_residue_map_le c F, fun a => ?_⟩
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ F.totalDegree := Nat.cast_nonneg _
  have hS : (0 : ℝ) ≤ ∑ g, derivation_finset_prod (c g) := Finset.sum_nonneg fun g _ => arithmetic_product_nonneg _
  have hstart : 2 * Q * ((iterated_polynomial_size F : ℝ) + 1) ≤ J := by
    simpa [polynomial_modulus_size] using blo_104
  have to_homogeneous_elimination_data : 2 * Q * F.totalDegree * ∑ g, derivation_finset_prod (c g) ≤ J := by
    rcases Nat.eq_zero_or_pos (Fintype.card γ) with hn | hn
    · rw [Fintype.card_eq_zero_iff] at hn
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      nlinarith
    · have hn' : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.2 hn
      have hsum : ∑ g, (2 * Q * F.totalDegree * Fintype.card γ : ℝ) * derivation_finset_prod (c g) ≤ ∑ _g : γ, J := by
        refine Finset.sum_le_sum fun g _ => ?_
        have h1 := hc g
        simp only [indexed_polynomial_modulus_size, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1
        nlinarith [arithmetic_product_nonneg (c g)]
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      nlinarith
  have h := specialization_size_le c F a
  calc (Q : ℝ) * derivation_finset_prod ((normalized_residue_map c MvPolynomial.X F).coeff a)
      ≤ Q * ((iterated_polynomial_size F : ℝ) + F.totalDegree * ∑ g, derivation_finset_prod (c g)) :=
        mul_le_mul_of_nonneg_left h hQ
    _ ≤ J := by nlinarith

end w_arith.exists_symplectic_action_with_shift.Loc

theorem w_arith.exists_symplectic_action_with_shift.Loc.local_symplectic_polynomial_condition : w_arith.exists_symplectic_action_with_shift.Loc.integral_comparison_condition := fun γ _ _ F =>
  ⟨F.totalDegree, fun Q => ⟨w_arith.exists_symplectic_action_with_shift.Loc.polynomial_modulus_size F Q, w_arith.exists_symplectic_action_with_shift.Loc.indexed_polynomial_modulus_size γ F Q,
    fun J c blo_104 hc => w_arith.exists_symplectic_action_with_shift.Loc.negligible_height_specialization F Q J c blo_104 hc⟩⟩

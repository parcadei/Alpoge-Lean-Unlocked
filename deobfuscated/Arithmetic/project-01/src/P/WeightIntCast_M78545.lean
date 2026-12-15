module
public import P.PairCostLeOfMinimal_M14627

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.WittPolynomialWitness_1
open MvPolynomial MultivariatePolynomial_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

theorem mem_filtration_congr {S : Type} [CommRing S] (Ψ : Mri_100 S) {a : S} {x y : ℤ} (h : a ∈ Ψ.F x) (hxy : x = y) :
    a ∈ Ψ.F y := hxy ▸ h

theorem pow_mem_complexity {S : Type} [CommRing S] (Ψ : Mri_100 S) {a : S} {w : ℤ} (h : a ∈ Ψ.F w) (n : ℕ) :
    a ^ n ∈ Ψ.F (n * w) := by
  induction n with
  | zero => simpa using Ψ.one
  | succ n ih =>
    rw [pow_succ]
    exact mem_filtration_congr Ψ (Ψ.mul ih h) (by push_cast; ring)

theorem prod_pow_mem_filtration {S ι : Type} [CommRing S] (Ψ : Mri_100 S) (t : Finset ι) (a : ι → S) (w : ι → ℤ)
    (h : ∀ i ∈ t, a i ∈ Ψ.F (w i)) : ∏ i ∈ t, a i ∈ Ψ.F (∑ i ∈ t, w i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using Ψ.one
  | cons i t hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact Ψ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem pow_mem_growth_filtration {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialGrowthFiltration K R s H) {a : R}
    {g : ℕ} (h : a ∈ Φ.F g) (n : ℕ) : a ^ n ∈ Φ.F (n * g) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]
    exact Φ.mul ih h

theorem exists_matrix_of_nearby_degrees {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialGrowthFiltration K R s H)
    {M M' : R} {g : ℕ} (h_loc_10984 : M * M' = 1) (hM : M ∈ Φ.F g) (hM' : M' ∈ Φ.F g) (N d B : ℕ)
    (h₁ : N ≤ d + B) (h₂ : d ≤ N + B) : ∃ U ∈ Φ.F (g * B), M' ^ N = U * M' ^ d := by
  rcases le_total d N with h | h
  · refine ⟨M' ^ (N - d), Φ.mono ?_ (pow_mem_growth_filtration Φ hM' (N - d)), ?_⟩
    · rw [mul_comm]; exact Nat.mul_le_mul_left g (by omega)
    · rw [← pow_add, Nat.sub_add_cancel h]
  · refine ⟨M ^ (d - N), Φ.mono ?_ (pow_mem_growth_filtration Φ hM (d - N)), ?_⟩
    · rw [mul_comm]; exact Nat.mul_le_mul_left g (by omega)
    · have e : M' ^ d = M' ^ (d - N) * M' ^ N := by rw [← pow_add, Nat.sub_add_cancel h]
      rw [e, ← mul_assoc, ← mul_pow, h_loc_10984, one_pow, one_mul]

theorem constant_pow_weight_eq_finsupp_prod {R σ τ : Type} [CommRing R] (w : σ → ℕ) (a : R) (b : σ →₀ ℕ) :
    (C (a ^ Finsupp.weight w b) : MvPolynomial τ R) = b.prod fun v e => C (a ^ w v) ^ e := by
  have h : ∀ v, (C (a ^ w v) : MvPolynomial τ R) ^ b v = C (a ^ (b v * w v)) := fun v => by
    rw [← map_pow, ← pow_mul, Nat.mul_comm]
  rw [Finsupp.prod, Finset.prod_congr rfl fun v _ => h v, ← map_prod, Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]

theorem weight_int_cast {σ : Type} (w : σ → ℕ) (b : σ →₀ ℕ) :
    (Finsupp.weight w b : ℤ) = ∑ v ∈ b.support, (b v : ℤ) * w v := by
  simp [Finsupp.weight_apply, Finsupp.sum]

variable (p : ℕ)

theorem relation_coeff_eq_prime_power_mul {s m : ℕ} (r : Fin s → ℤ) (v : Fin s × Fin m) :
    ∑ i, r i * (block_coordinate_index p i v : ℤ) = r v.1 * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [block_coordinate_index, mul_ite]

theorem weighted_degree_difference_formula {s m : ℕ} (α g : ℕ) (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    ∑ v ∈ b.support, (b v : ℤ) * ((α * ((v.2 : ℕ) + 1) - relative_degree_index g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) =
      α * (Finsupp.weight (siegel_family_bound p) b : ℤ) - ∑ i, (relative_degree_index g i₀ i : ℤ) * (Finsupp.weight (block_coordinate_index p i) b : ℤ) := by
  simp only [weight_int_cast, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [show ∑ i, (relative_degree_index g i₀ i : ℤ) * ((b v : ℤ) * (block_coordinate_index p i v : ℤ)) =
      (b v : ℤ) * ∑ i, (relative_degree_index g i₀ i : ℤ) * (block_coordinate_index p i v : ℤ) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
    relation_coeff_eq_prime_power_mul p (fun i => (relative_degree_index g i₀ i : ℤ)) v]
  simp only [siegel_family_bound]
  push_cast
  ring

variable (K : Type) [Field K]

theorem graded_vanishing_matrix_bound (hCF : polynomial_degree_condition_21 p K) {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : PolynomialGrowthFiltration K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m → GradedVanishingFiltration R s m) (Q : GradedVanishingFiltration R s m) (h_loc_10984 : M * M' = 1)
    (hM : M ∈ Φ.F g) (hM' : M' ∈ Φ.F g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, filtered_coordinate_coefficients p K Φ g α i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (h_loc_20222 : ∀ b ∈ Q.support, admissible_bidegree p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.F D) (α : ℕ) (hα : α ≥ 8 * g) :
    filtered_coordinate_coefficients p K Φ g α i₀ ((D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
      ∑ i, (relative_degree_index g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m)) (pair_cost_le_of_minimal i₀ η M' (l * p ^ m) Q) := by
  obtain ⟨Ψ, hmono, hiff, h_loc_16681, h_loc_5661⟩ := hCF s H m g α R Φ i₀
  refine (hiff _ _).mp ?_
  have h_loc_8305 : ∀ v : Fin s × Fin m,
      C (M' ^ block_coordinate_index p i₀ v) * (if v.1 = i₀ then η v.2 else X v) ∈
        Ψ.F ((α * ((v.2 : ℕ) + 1) - relative_degree_index g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
    intro v
    by_cases wed_100 : v.1 = i₀
    · have e1 : block_coordinate_index p i₀ v = p ^ ((v.2 : ℕ) + 1) := by simp [block_coordinate_index, wed_100]
      have e2 : relative_degree_index g i₀ v.1 = 4 * g := by simp         [relative_degree_index, wed_100]
      have spe_100 : (if v.1 = i₀ then η v.2 else X v) = η v.2 := by simp [wed_100]
      rw [e1, e2, spe_100]
      have h := (hiff _ _).mpr (hη α hα v.2)
      exact_mod_cast h
    · have e1 : block_coordinate_index p i₀ v = 0 := by simp [block_coordinate_index, wed_100]
      have spe_100 : (if v.1 = i₀ then η v.2 else X v) = X v := by simp [wed_100]
      rw [e1, spe_100, pow_zero, map_one, one_mul]
      exact h_loc_5661 v
  unfold pair_cost_le_of_minimal
  rw [Q.as_sum, map_sum, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  obtain ⟨h_loc_17574, hwt, -⟩ := h_loc_20222 b hb
  obtain ⟨U, hU, h_loc_9715⟩ := exists_matrix_of_nearby_degrees Φ h_loc_10984 hM hM' (l * p ^ m) (Finsupp.weight (block_coordinate_index p i₀) b) (c * p ^ m)
    (by zify; linarith [(abs_le.mp (h_loc_17574 i₀)).1]) (by zify; linarith [(abs_le.mp (h_loc_17574 i₀)).2])
  have hw := constant_pow_weight_eq_finsupp_prod (τ := Fin s × Fin m) (block_coordinate_index p i₀) M' b
  have heq : C (M' ^ (l * p ^ m)) *
      aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) (monomial b (Q.coeff b)) =
      C (Q.coeff b) * C U *
        b.prod (fun v e => (C (M' ^ block_coordinate_index p i₀ v) * (if v.1 = i₀ then η v.2 else X v)) ^ e) := by
    simp only [aeval_monomial, algebraMap_eq, mul_pow, Finsupp.prod_mul, ← hw, h_loc_9715, map_mul]
    ring
  have hle : (D : ℤ) + ((g * (c * p ^ m) : ℕ) : ℤ) + ∑ v ∈ b.support, (b v : ℤ) *
      ((α * ((v.2 : ℕ) + 1) - relative_degree_index g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) ≤
      (D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
        ∑ i, (relative_degree_index g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) := by
    rw [weighted_degree_difference_formula p α g i₀ b]
    have h1 : (α : ℤ) * (Finsupp.weight (siegel_family_bound p) b : ℤ) ≤ α * w₀ :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hwt) (by positivity)
    have h2 : ∑ i, (relative_degree_index g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) ≤
        ∑ i, (relative_degree_index g i₀ i : ℤ) * (Finsupp.weight (block_coordinate_index p i) b : ℤ) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (h_loc_17574 i)).1]) (by positivity)
    push_cast
    linarith
  rw [heq]
  exact hmono hle (Ψ.mul (Ψ.mul (h_loc_16681 D _ (hD b)) (h_loc_16681 _ U hU))
    (prod_pow_mem_filtration Ψ b.support
      (fun v => (C (M' ^ block_coordinate_index p i₀ v) * (if v.1 = i₀ then η v.2 else X v)) ^ b v)
      (fun v => (b v : ℤ) * ((α * ((v.2 : ℕ) + 1) - relative_degree_index g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
      fun v _ => pow_mem_complexity Ψ (h_loc_8305 v) (b v)))

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.WittPolynomialWitness_1

open MvPolynomial MultivariatePolynomial_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial in
theorem w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.witt_auxiliary_polynomial_condition : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.polynomial_frame_bound p K := by
  intro p _ K _ _ hCF s H m g l c w₀ D R _ _ Φ i₀ M M' η Q h_loc_10984 hM hM' hη h_loc_20222 hD
  have key := w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.WittPolynomialWitness_1.graded_vanishing_matrix_bound p K hCF Φ i₀ η Q h_loc_10984 hM hM' hη h_loc_20222 hD
  refine ⟨fun b hb => ?_, fun y hy b hb => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨Z, int_109⟩ : ∃ Z : ℤ, Z = (D : ℤ) + g * (c * (p : ℤ) ^ m) -
        ∑ i, (relative_degree_index g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
        ∑ i, (relative_degree_index g i₀ i : ℤ) * (Finsupp.weight (block_coordinate_index p i) b : ℤ) := ⟨_, rfl⟩
    have hα : 8 * g + Z.toNat + 1 ≥ 8 * g := by omega
    refine (MvPolynomial.mem_support_iff.mp hb) ((key _ hα b).1 ?_)
    have h_le_6929 : Z ≤ (Z.toNat : ℤ) := Int.self_le_toNat Z
    have hw : (w₀ : ℤ) + 1 ≤ (Finsupp.weight (siegel_family_bound p) b : ℤ) := by omega
    have height_bound_prod : ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * ((w₀ : ℤ) + 1) ≤
        ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * (Finsupp.weight (siegel_family_bound p) b : ℤ) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    simp only [multiindex_coefficient_1]
    push_cast at height_bound_prod ⊢
    linarith [Nat.cast_nonneg (α := ℤ) g]
  · refine Φ.mono (Int.toNat_le.mpr ?_) (key (8 * g) le_rfl b).2
    obtain ⟨h_loc_17574, -, exists_norm_reduction⟩ := hb
    have hs : (1 : ℤ) ≤ s := by have := Fin.pos i₀; omega
    have hP : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
    have hg : (0 : ℤ) ≤ g := by positivity
    have hy0 : (0 : ℤ) ≤ y := by positivity
    have h_mem_2362 : (c : ℤ) ≤ y := by exact_mod_cast hy
    have hsum : ∑ i, (relative_degree_index g i₀ i : ℤ) * (Finsupp.weight (block_coordinate_index p i) b : ℤ) ≤
        ∑ i, (relative_degree_index g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
      have hc : ∑ _i : Fin s, (8 * g * ((y + c) * (p : ℤ) ^ m) : ℤ) = s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
        simp
      rw [← hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr0 : (0 : ℤ) ≤ relative_degree_index g i₀ i := by positivity
      have hr : (relative_degree_index g i₀ i : ℤ) ≤ 8 * g := by
        unfold relative_degree_index; split_ifs <;> push_cast <;> linarith
      have hd := (abs_le.mp (h_loc_17574 i)).2
      have h1 := mul_le_mul_of_nonneg_left (show (Finsupp.weight (block_coordinate_index p i) b : ℤ) - ((l : ℤ) - c) * (p : ℤ) ^ m ≤
        (y + c) * (p : ℤ) ^ m by linarith) hr0
      have h2 := mul_le_mul_of_nonneg_right hr (show (0 : ℤ) ≤ (y + c) * (p : ℤ) ^ m by positivity)
      linarith
    have hW : (w₀ : ℤ) ≤ Finsupp.weight (siegel_family_bound p) b + y * (p : ℤ) ^ m := by exact_mod_cast exists_norm_reduction
    have e1 := mul_le_mul_of_nonneg_left (show (w₀ : ℤ) - Finsupp.weight (siegel_family_bound p) b ≤ y * (p : ℤ) ^ m by linarith)
      (show (0 : ℤ) ≤ 8 * g by positivity)
    have e2 : (g : ℤ) * (c * (p : ℤ) ^ m) ≤ g * (y * (p : ℤ) ^ m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_mem_2362 hP) hg
    have spe_100 : (s : ℤ) * (8 * g * ((y + c) * (p : ℤ) ^ m)) ≤ s * (8 * g * ((y + y) * (p : ℤ) ^ m)) := by
      gcongr
    have finite_prime_condition_of_max_valuation_diff : (g : ℤ) * (y * (p : ℤ) ^ m) * 9 ≤ g * (y * (p : ℤ) ^ m) * 9 * s := by
      have : (0 : ℤ) ≤ g * (y * (p : ℤ) ^ m) * 9 := by positivity
      nlinarith
    simp only [multiindex_coefficient_1]
    push_cast at hsum ⊢
    linarith

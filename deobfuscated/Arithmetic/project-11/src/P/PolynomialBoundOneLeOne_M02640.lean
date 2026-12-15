import P.BivariateToIterated_M20549
import P.PolynomialSizeNonneg_M66903
import Mathlib.RingTheory.Polynomial.Resultant.Basic

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module w_arith.D

variable {K : Type} [Field K] [NumberField K]

private theorem bivariate_height_zero_2 : bivariate_polynomial_height_1 (0 : (𝓞 K)[X][X]) = 0 := by
  simp [bivariate_polynomial_height_1]

private theorem polynomial_bound_one_le_one : bivariate_polynomial_height_1 (1 : (𝓞 K)[X][X]) ≤ 1 := by
  simpa using polynomial_norm_pow_le (1 : (𝓞 K)[X][X]) 0

private theorem bivariate_height_neg_1 (P : (𝓞 K)[X][X]) : bivariate_polynomial_height_1 (-P) = bivariate_polynomial_height_1 P := by
  simp [bivariate_polynomial_height_1, house]

private theorem height_const_coeff_le (P : (𝓞 K)[X][X]) (i : ℕ) : bivariate_polynomial_height_1 (C (P.coeff i)) ≤
    bivariate_polynomial_height_1 P := by
  rw [bivariate_height_const_eq_sum_house]
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (f := fun k => ∑ j ∈ (P.coeff k).support,
        house (((P.coeff k).coeff j : 𝓞 K) : K))
      (fun k _ => Finset.sum_nonneg fun _ _ => house_nonneg _) hi
  · rw [notMem_support_iff.mp hi]
    simpa using polynomial_size_nonneg P

private theorem height_const_prod_le {ι : Type*} (s : Finset ι) (f : ι → (𝓞 K)[X]) :
    bivariate_polynomial_height_1 (C (∏ i ∈ s, f i)) ≤ ∏ i ∈ s, bivariate_polynomial_height_1 (C (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomial_bound_one_le_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul]
    exact (polynomial_height_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (polynomial_size_nonneg _))

private theorem factorial_growth_bound_1 {n : ℕ} (M : Matrix (Fin n) (Fin n) (𝓞 K)[X]) (d : ℕ) (H : ℝ)
    (hd : ∀ i j, (M i j).natDegree ≤ d) (hh : ∀ i j, bivariate_polynomial_height_1 (C (M i j)) ≤ H) :
    M.det.natDegree ≤ n * d ∧ bivariate_polynomial_height_1 (C M.det) ≤ (Nat.factorial n : ℝ) * H ^ n := by
  have h_loc_25190 : ∀ (u : ℤˣ) (p : (𝓞 K)[X]), u • p = p ∨ u • p = -p := fun u p => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [Matrix.det_apply]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_, ?_⟩
  · have hp : (∏ i, M (σ i) i).natDegree ≤ n * d :=
      (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => hd (σ i) i).trans (by simp))
    rcases h_loc_25190 (Equiv.Perm.sign σ) (∏ i, M (σ i) i) with h | h <;> rw [h]
    · exact hp
    · rwa [natDegree_neg]
  · rw [map_sum]
    refine (Finset.le_sum_of_subadditive bivariate_polynomial_height_1 bivariate_height_zero_2.le bivariate_polynomial_height_add_le _ _).trans ?_
    calc ∑ σ : Equiv.Perm (Fin n), bivariate_polynomial_height_1 (C (Equiv.Perm.sign σ • ∏ i, M (σ i) i))
        ≤ ∑ _σ : Equiv.Perm (Fin n), H ^ n := Finset.sum_le_sum fun σ _ => by
          have hp : bivariate_polynomial_height_1 (C (∏ i, M (σ i) i)) ≤ H ^ n :=
            (height_const_prod_le _ _).trans ((Finset.prod_le_prod₀ (fun i _ => polynomial_size_nonneg _)
              fun i _ => hh (σ i) i).trans (by simp))
          rcases h_loc_25190 (Equiv.Perm.sign σ) (∏ i, M (σ i) i) with h | h <;> rw [h]
          · exact hp
          · rwa [map_neg, bivariate_height_neg_1]
      _ = (Nat.factorial n : ℝ) * H ^ n := by simp [Fintype.card_perm]

private theorem factorial_exponential_bound (δ n : ℕ) (Λ : ℝ) (hδ : 1 ≤ δ) (hΛ : 0 ≤ Λ) (hn : n ≤ 2 * δ) :
    (Nat.factorial n : ℝ) * ((δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ) ^ n ≤
      Real.exp ((δ + 2) ^ 3 * (Λ + 1)) := by
  have prime_measure_eq_3 : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have he : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have shifted_commutator_sandwich_eq_zero : 2 * (δ : ℝ) * (1 + 3 * (δ + 2)) ≤ ((δ : ℝ) + 2) ^ 3 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ δ) (sq_nonneg ((δ : ℝ) - 1)),
        sq_nonneg ((δ : ℝ) - 1)]
  have mul_106 : 2 * (δ : ℝ) ≤ ((δ : ℝ) + 2) ^ 3 := by nlinarith
  have h_loc_15791 : (δ : ℝ) + 2 ≤ Real.exp (((δ : ℝ) + 2) / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := ((δ : ℝ) + 2) / 2) (by positivity)
    nlinarith [sq_nonneg ((δ : ℝ))]
  have abv_100 : ((δ : ℝ) + 2) ^ 6 ≤ Real.exp (3 * ((δ : ℝ) + 2)) := by
    calc ((δ : ℝ) + 2) ^ 6 ≤ Real.exp (((δ : ℝ) + 2) / 2) ^ 6 :=
          pow_le_pow_left₀ (by positivity) h_loc_15791 6
      _ = Real.exp (3 * ((δ : ℝ) + 2)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hq : 2 * (δ : ℝ) * ((δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2) ≤ 2 * ((δ : ℝ) + 2) ^ 6 := by
    have a : (δ : ℝ) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
    have b : (δ : ℝ) ^ 2 + 1 ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
    have c : (δ : ℝ) ^ 2 * ((δ : ℝ) ^ 2 + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 * (((δ : ℝ) + 2) ^ 2) ^ 2 := by
      gcongr
    nlinarith
  set A := (δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ with hA
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le prime_measure_eq_3 (one_le_pow₀ (by nlinarith))) he
  have h_loc_10225 : 1 ≤ 2 * (δ : ℝ) * A := by nlinarith
  have exists_mvpolynomial_of_bivariate : 2 * (δ : ℝ) * A ≤ Real.exp (1 + 3 * ((δ : ℝ) + 2) + Λ) := by
    calc 2 * (δ : ℝ) * A = 2 * (δ : ℝ) * ((δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2) * Real.exp Λ := by
          rw [hA]; ring
      _ ≤ 2 * ((δ : ℝ) + 2) ^ 6 * Real.exp Λ := by gcongr
      _ ≤ Real.exp 1 * Real.exp (3 * ((δ : ℝ) + 2)) * Real.exp Λ := by gcongr
      _ = Real.exp (1 + 3 * ((δ : ℝ) + 2) + Λ) := by rw [← Real.exp_add, ← Real.exp_add]
  have hfac : (Nat.factorial n : ℝ) ≤ (2 * (δ : ℝ)) ^ n := by
    calc (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ (2 * (δ : ℝ)) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn) n
  calc (Nat.factorial n : ℝ) * A ^ n ≤ (2 * (δ : ℝ)) ^ n * A ^ n := by gcongr
    _ = (2 * (δ : ℝ) * A) ^ n := (mul_pow (2 * (δ : ℝ)) A n).symm
    _ ≤ (2 * (δ : ℝ) * A) ^ (2 * δ) := pow_le_pow_right₀ h_loc_10225 hn
    _ ≤ Real.exp (1 + 3 * ((δ : ℝ) + 2) + Λ) ^ (2 * δ) := pow_le_pow_left₀ (by linarith) exists_mvpolynomial_of_bivariate _
    _ = Real.exp (((2 * δ : ℕ) : ℝ) * (1 + 3 * ((δ : ℝ) + 2) + Λ)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp ((δ + 2) ^ 3 * (Λ + 1)) := by
      rw [Real.exp_le_exp]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left mul_106 hΛ]

private theorem sized_of_coeff_bounds {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (exists_weighted_homogeneous_monic_relation : P.natDegree ≤ n)
    (h : ∀ i, (P.coeff i).natDegree ≤ n ∧ bivariate_polynomial_height_1 (C (P.coeff i)) ≤ Real.exp Λ) : Sized_1 P n Λ := by
  refine ⟨exists_weighted_homogeneous_monic_relation, fun i => ⟨(h i).1, fun j => ?_⟩⟩
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  refine max_le (Real.one_le_exp hΛ) ?_
  have := house_coeff_le_height_1 (C (P.coeff i)) 0 j
  rw [coeff_C_zero] at this
  exact this.trans (h i).2

theorem multiplicative_zero_locus_criterion (g : (𝓞 K)[X][X]) (δ : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (h_monic_17 : g.Monic)
    (hN : 1 ≤ g.natDegree) (h_le_1458 : g.natDegree ≤ δ)
    (hw : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i))
    (hsize : ∀ i j, Real.log (max 1 (house (((g.coeff i).coeff j : 𝓞 K) : K))) ≤ Λ)
    (hsep : ∃ (L : Type) (_ : Field L) (φ : (𝓞 K)[X] →+* L), Function.Injective φ ∧
        (g.map φ).Separable) :
    ∃ (B : (𝓞 K)[X][X]) (Δ : (𝓞 K)[X]), g ∣ B * derivative g - C Δ ∧ Δ ≠ 0 ∧
      Sized_1 B (2 * δ ^ 3) ((δ + 2) ^ 3 * (Λ + 1)) ∧
          Sized_1 (C Δ) (2 * δ ^ 3) ((δ + 2) ^ 3 * (Λ + 1)) := by
  classical
  obtain ⟨L, _, φ, hinj, hsep⟩ := hsep
  set N := g.natDegree with h_loc_22791
  have hδ : 1 ≤ δ := hN.trans h_le_1458
  have prime_measure_eq_3 : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hg' : (derivative g).natDegree ≤ N - 1 := natDegree_derivative_le g
  have hn : N + (N - 1) ≤ 2 * δ := by omega
  have h_le_1512 : δ ≤ δ ^ 3 := Nat.le_self_pow (by norm_num) δ
  have hnd : (N + (N - 1)) * δ ^ 2 ≤ 2 * δ ^ 3 := by
    calc (N + (N - 1)) * δ ^ 2 ≤ (2 * δ) * δ ^ 2 := Nat.mul_le_mul_right _ hn
      _ = 2 * δ ^ 3 := by ring
  have h_loc_20888 : 0 ≤ ((δ : ℝ) + 2) ^ 3 * (Λ + 1) := by positivity
  have hcd : ∀ k, (g.coeff k).natDegree ≤ δ ^ 2 := fun k =>
    (hw k).trans (by rw [sq]; exact Nat.mul_le_mul_left δ ((Nat.sub_le N k).trans h_le_1458))
  have h_le_2114 : ∀ k, ((derivative g).coeff k).natDegree ≤ δ ^ 2 := fun k => by
    rw [coeff_derivative]
    refine (natDegree_mul_le).trans ?_
    rw [show ((k : (𝓞 K)[X]) + 1) = ((k + 1 : ℕ) :
        (𝓞 K)[X]) by push_cast; ring, natDegree_natCast, add_zero]
    exact hcd _
  set A := (δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ with hA
  have hQ : 0 ≤ ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ := by positivity
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le prime_measure_eq_3 (one_le_pow₀ (by nlinarith))) (Real.one_le_exp hΛ)
  have h_ne_zero_861 : 0 ≤ A := zero_le_one.trans hA1
  have hgs : bivariate_polynomial_height_1 g ≤ ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ := by
    have := bivariate_height_le_of_sized (P := g) (n := δ ^ 2) (Λ := Λ)
      ⟨h_le_1458.trans (Nat.le_self_pow two_ne_zero δ), fun i => ⟨hcd i, fun j => hsize i j⟩⟩
    push_cast at this
    exact this
  have hgA : bivariate_polynomial_height_1 g ≤ A := by
    rw [hA, mul_assoc]; nlinarith [mul_le_mul_of_nonneg_right prime_measure_eq_3 hQ]
  have h_mem_2327 : bivariate_polynomial_height_1 (derivative g) ≤ A := by
    refine (bivariate_height_derivative_le g).trans ?_
    rw [hA, mul_assoc]
    exact mul_le_mul (by exact_mod_cast h_le_1458) hgs (polynomial_size_nonneg g) (by positivity)
  set S := sylvester g (derivative g) N (N - 1) with hS
  have house_zero_2 : ((0 : (𝓞 K)[X])).natDegree ≤ δ ^ 2 ∧ bivariate_polynomial_height_1 (C (0 : (𝓞 K)[X])) ≤ A := by
    simp [bivariate_height_zero_2, h_ne_zero_861]
  have hG : ∀ k, (g.coeff k).natDegree ≤ δ ^ 2 ∧ bivariate_polynomial_height_1 (C (g.coeff k)) ≤ A := fun k =>
    ⟨hcd k, (height_const_coeff_le _ _).trans hgA⟩
  have hG' : ∀ k, ((derivative g).coeff k).natDegree ≤ δ ^ 2 ∧
      bivariate_polynomial_height_1 (C ((derivative g).coeff k)) ≤ A :=
    fun k => ⟨h_le_2114 k, (height_const_coeff_le _ _).trans h_mem_2327⟩
  have h_le_5668 : ∀ i j, (S i j).natDegree ≤ δ ^ 2 ∧ bivariate_polynomial_height_1 (C (S i j)) ≤ A := by
    intro i j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [hS, sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      exacts [hG' _, house_zero_2]
    · simp only [hS, sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      exacts [hG _, house_zero_2]
  have h_loc_12675 : ∀ (i j : Fin (N + (N - 1))) a b,
      ((S.updateRow j (Pi.single i 1)) a b).natDegree ≤ δ ^ 2 ∧
        bivariate_polynomial_height_1 (C ((S.updateRow j (Pi.single i 1)) a b)) ≤ A := by
    intro i j a b
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact ⟨by simp, by rw [map_one]; exact polynomial_bound_one_le_one.trans hA1⟩
      · exact house_zero_2
    · exact h_le_5668 a b
  have hadj : ∀ i j, (S.adjugate i j).natDegree ≤ 2 * δ ^ 3 ∧
      bivariate_polynomial_height_1 (C (S.adjugate i j)) ≤ Real.exp (((δ : ℝ) + 2) ^ 3 * (Λ + 1)) := by
    intro i j
    rw [Matrix.adjugate_apply]
    obtain ⟨h1, h2⟩ := factorial_growth_bound_1 (S.updateRow j (Pi.single i 1)) (δ ^ 2) A
      (fun a b => (h_loc_12675 i j a b).1) (fun a b => (h_loc_12675 i j a b).2)
    exact ⟨h1.trans hnd, h2.trans (factorial_exponential_bound δ _ Λ hδ hΛ hn)⟩
  set Δ := resultant g (derivative g) N (N - 1) with hΔ
  have h_ne_zero_918 : Δ = S.det := rfl
  obtain ⟨h_le_6787, h_loc_15054⟩ := factorial_growth_bound_1 S (δ ^ 2) A (fun i j => (h_le_5668 i j).1) (fun i j => (h_le_5668 i j).2)
  rw [← h_ne_zero_918] at h_le_6787 h_loc_15054
  have hpos : 0 < N + (N - 1) := by omega
  have hmem : (1 : (𝓞 K)[X][X]) ∈ degreeLT (𝓞 K)[X] (N + (N - 1)) := by
    rw [mem_degreeLT]
    exact degree_one_le.trans_lt (by exact_mod_cast hpos)
  set v : degreeLT (𝓞 K)[X] (N + (N - 1)) := ⟨1, hmem⟩ with wed_100
  set Y := adjSylvester (m := N) (n := N - 1) g (derivative g) v with hY
  have hlo_102 : ((sylvesterMap g (derivative g) le_rfl hg') Y).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester g (derivative g) le_rfl hg') v).1)
  have h_loc_12193 : g * (Y.2 : (𝓞 K)[X][X]) + derivative g * Y.1 = C Δ := by
    simpa [Algebra.smul_def, wed_100] using hlo_102
  set B : (𝓞 K)[X][X] := (Y.1 : (𝓞 K)[X][X]) with hB
  have h_le_7071 : ∀ k, N ≤ k → B.coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp Y.1.2).trans_le (by exact_mod_cast hk))
  have h_loc_10914 : (((degreeLT.basis (𝓞 K)[X] N).prod (degreeLT.basis (𝓞 K)[X] (N - 1))).reindex
      finSumFinEquiv).repr Y = S.adjugate.mulVec ((degreeLT.basis (𝓞 K)[X] (N + (N - 1))).repr v) :=
    Matrix.repr_toLin _ _ S.adjugate v
  have h_loc_22021 : ∀ k (hk : k < N), ∃ i, B.coeff k = S.adjugate i ⟨0, hpos⟩ := by
    intro k hk
    refine ⟨finSumFinEquiv (Sum.inl ⟨k, hk⟩), ?_⟩
    calc B.coeff k = (degreeLT.basis (𝓞 K)[X] N).repr Y.1 ⟨k, hk⟩ := by rw [degreeLT.basis_repr]
      _ = ((degreeLT.basis (𝓞 K)[X] N).prod (degreeLT.basis (𝓞 K)[X] (N - 1))).repr Y
          (Sum.inl ⟨k, hk⟩) :=
          (Basis.prod_repr_inl _ _ _ _).symm
      _ = ((((degreeLT.basis (𝓞 K)[X] N).prod (degreeLT.basis (𝓞 K)[X] (N - 1))).reindex
            finSumFinEquiv).repr Y) (finSumFinEquiv (Sum.inl ⟨k, hk⟩)) := by
          rw [Basis.repr_reindex_apply, Equiv.symm_apply_apply]
      _ = ∑ j, S.adjugate (finSumFinEquiv (Sum.inl ⟨k, hk⟩)) j * (1 : (𝓞 K)[X][X]).coeff j := by
          rw [h_loc_10914]; simp [Matrix.mulVec, dotProduct, wed_100]
      _ = S.adjugate (finSumFinEquiv (Sum.inl ⟨k, hk⟩)) ⟨0, hpos⟩ := by
          rw [Fintype.sum_eq_single ⟨0, hpos⟩ fun j hj => by
            have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
            simp only [mul_eq_zero]
            exact Or.inr (by simp [coeff_one, hj0])]
          simp
  refine ⟨B, Δ, ⟨-(Y.2 : (𝓞 K)[X][X]), by rw [← h_loc_12193]; ring⟩, ?_, ?_, ?_⟩
  ·
    intro h0
    have hfN : (g.map φ).natDegree = N := h_monic_17.natDegree_map φ
    have has_deriv_at_radial_eval : derivative (g.map φ) = (derivative g).map φ := derivative_map g φ
    have hd' : (derivative (g.map φ)).natDegree ≤ N - 1 := by
      rw [has_deriv_at_radial_eval]; exact natDegree_map_le.trans hg'
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd'
    have hres := resultant_add_right_deg (g.map φ) (derivative (g.map φ)) N
      (derivative (g.map φ)).natDegree k le_rfl
    have hc : (g.map φ).coeff N = 1 := by rw [← hfN]; exact (h_monic_17.map φ).coeff_natDegree
    have h_loc_23034 : φ Δ = resultant (g.map φ) (derivative (g.map φ)) := by
      rw [hΔ, ← resultant_map_map, ← has_deriv_at_radial_eval, hk, hres, hc, one_pow, one_mul, hfN]
    exact resultant_ne_zero _ _ hsep (by rw [← h_loc_23034, h0, map_zero])
  · refine sized_of_coeff_bounds h_loc_20888 ((natDegree_le_iff_coeff_eq_zero).mpr fun k hk => h_le_7071 k (by omega))
      fun k => ?_
    by_cases hk : k < N
    · obtain ⟨i, hi⟩ := h_loc_22021 k hk
      rw [hi]
      exact hadj _ _
    · rw [h_le_7071 k (not_lt.mp hk)]
      exact ⟨by simp, by simpa [bivariate_height_zero_2] using (Real.exp_pos _).le⟩
  · refine sized_of_coeff_bounds h_loc_20888 (by rw [natDegree_C]; exact Nat.zero_le _) fun k => ?_
    rw [coeff_C]
    split_ifs
    · exact ⟨h_le_6787.trans hnd, h_loc_15054.trans (factorial_exponential_bound δ _ Λ hδ hΛ hn)⟩
    · exact ⟨by simp, by simpa [bivariate_height_zero_2] using (Real.exp_pos _).le⟩

end ExplicitBounds_1.NumberFieldPlaces_1

import Mathlib
import P.IteratedPartialDerivativeEqIterateTail_M59773
import P.HalfCharacteristicMemLevel_M09811
import P.WeightedSumOnCountFibre_M57030

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.PowerSeriesIdeal

open MvPowerSeries residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z residue_matrix_condition_6.WeierstrassPolynomials_1.MatrixSubspaces_2 residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferentiation

noncomputable section

section CMFieldProperties_1

variable {B : Type} [CommRing B] [Algebra ℂ B]

theorem zero_multi_index_recursion : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (b : B), iterated_partial_derivative_1 δ 0 b = b
  | 0, _, _ => rfl
  | n + 1, δ, b => by
    rw [iterated_partial_derivative_eq_iterate_tail]
    have : (0 : Fin (n + 1) →₀ ℕ).tail = 0 := by
      ext i
      rfl
    rw [this, zero_multi_index_recursion]
    rfl

theorem iterated_derivation_add_single_2 : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (k : Fin n) (b : B),
    iterated_partial_derivative_1 δ (Finsupp.single k 1) b = δ k b
  | 0, _, k, _ => k.elim0
  | n + 1, δ, k, b => by
    rw [iterated_partial_derivative_eq_iterate_tail]
    refine Fin.cases ?_ (fun k' => ?_) k
    · have ht : (Finsupp.single (0 : Fin (n + 1)) 1).tail = 0 := by
        ext i
        simp [Finsupp.tail_apply]
      rw [ht, zero_multi_index_recursion, Finsupp.single_eq_same]
      rfl
    · have ht : (Finsupp.single k'.succ 1).tail = Finsupp.single k' 1 := by
        ext i
        simp [Finsupp.tail_apply, Finsupp.single_apply, Fin.succ_inj]
      have h0 : (Finsupp.single k'.succ 1 : Fin (n + 1) →₀ ℕ) 0 = 0 := by
        simp [Fin.succ_ne_zero]
      rw [ht, h0, iterated_derivation_add_single_2]
      rfl

theorem iterate_derivation_zero (D : Derivation ℂ B B) : ∀ k : ℕ, (⇑D)^[k] 0 = 0
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, map_zero, iterate_derivation_zero D k]

theorem iterated_derivation_of_ne_zero : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (b : B),
    μ ≠ 0 → (∀ k, δ k b = 0) → iterated_partial_derivative_1 δ μ b = 0
  | 0, _, μ, _, hμ, _ => absurd (Subsingleton.elim μ 0) hμ
  | n + 1, δ, μ, b, hμ, hk => by
    rw [iterated_partial_derivative_eq_iterate_tail]
    by_cases ht : μ.tail = 0
    · rw [ht, zero_multi_index_recursion]
      have h0 : μ 0 ≠ 0 := by
        intro h
        apply hμ
        rw [← Finsupp.cons_tail μ, ht, h, Finsupp.cons_zero_zero]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hj, Function.iterate_succ_apply, hk 0, iterate_derivation_zero]
    · rw [iterated_derivation_of_ne_zero (fun j => δ j.succ) μ.tail b ht (fun k => hk k.succ), iterate_derivation_zero]

end CMFieldProperties_1

variable {l : ℂ} (Λ : PeriodPairCorrespondence l) {m : ℕ}

def projective_residue_value (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) : GeneratedDegreeBound →+* MvPowerSeries (Fin m) ℂ :=
  derivation_taylor_hom_1 (fun j => Λ.exists_monic_division_degree_bound (u j)) (MvPolynomial.aeval (Λ.exists_bounded_degree_map w)).toRingHom

theorem projective_residue_value_eq_series (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : GeneratedDegreeBound) :
    projective_residue_value Λ u w b = series_of_degree_bound Λ u w b := rfl

theorem iterated_derivation_degree_bound_1 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : GeneratedDegreeBound) (μ : Fin m →₀ ℕ) :
    coeff μ (projective_residue_value Λ u w b) =
      MvPolynomial.aeval (Λ.exists_bounded_degree_map w) (multiindex_iterated_derivation (fun j => Λ.exists_monic_division_degree_bound (u j)) μ b) :=
  coeff_derivation_taylor_series_1 _ _ _ _

theorem projective_residue_value_smul (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (c : ℂ) (b : GeneratedDegreeBound) :
    projective_residue_value Λ u w (c • b) = c • projective_residue_value Λ u w b := by
  ext μ
  rw [iterated_derivation_degree_bound_1, iterated_derivation_smul_1, map_smul, coeff_smul, iterated_derivation_degree_bound_1, smul_eq_mul]

theorem aeval_residue_value (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : GeneratedDegreeBound) :
    constantCoeff (projective_residue_value Λ u w b) = MvPolynomial.aeval (Λ.exists_bounded_degree_map w) b := by
  rw [← coeff_zero_eq_constantCoeff_apply, iterated_derivation_degree_bound_1, multiindex_iterated_derivation]
  simp [zero_multi_index_recursion]

theorem weierstrass_directional_evaluation (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : GeneratedDegreeBound) (k : Fin m) :
    coeff (Finsupp.single k 1) (projective_residue_value Λ u w b) = MvPolynomial.aeval (Λ.exists_bounded_degree_map w) (Λ.exists_monic_division_degree_bound (u k) b) := by
  rw [iterated_derivation_degree_bound_1, multiindex_iterated_derivation, iterated_derivation_add_single_2]
  have : (∏ j, (((Finsupp.single k 1 : Fin m →₀ ℕ) j).factorial : ℂ)) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  rw [this, inv_one, one_smul]

theorem constraint_square_residual_zero (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.exists_monic_division_degree_bound v (integer_constraint_entry i ^ 2 - Polynomial.aeval (definable_exists_coordinates i) (Λ.trace_mul_nilpotent_eq_zero i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, aeval_derivative_formula, coordinate_weight_eq]
  simp only [smul_eq_mul, nsmul_eq_mul, MvPolynomial.smul_eq_C_mul]
  push_cast
  ring

theorem coordinate_polynomial_relation (w : Fin 4 → ℂ) (i : Fin 4) (hw : w i ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice) :
    MvPolynomial.aeval (Λ.exists_bounded_degree_map w) (integer_constraint_entry i ^ 2 - Polynomial.aeval (definable_exists_coordinates i) (Λ.trace_mul_nilpotent_eq_zero i)) = 0 := by
  rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
  simp only [integer_constraint_entry, definable_exists_coordinates, MvPolynomial.aeval_X, period_coordinate_cast_add, period_component_apply, Polynomial.coe_aeval_eq_eval]
  rw [PeriodPairCorrespondence.trace_mul_nilpotent_eq_zero, PeriodPairCorrespondence.period_coordinate_eq_ratio, PeriodPairCorrespondence.weierstrass_function_component, eval_shifted_weierstrass_cubic _ _ _ hw, sub_self]

theorem eval_trace_relation_eq_zero (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4)
    (hw : w i ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice) :
    projective_residue_value Λ u w (integer_constraint_entry i ^ 2 - Polynomial.aeval (definable_exists_coordinates i) (Λ.trace_mul_nilpotent_eq_zero i)) = 0 := by
  ext μ
  rw [iterated_derivation_degree_bound_1, map_zero]
  by_cases hμ : μ = 0
  · subst hμ
    simp only [multiindex_iterated_derivation, zero_multi_index_recursion, Finsupp.coe_zero, Pi.zero_apply, Nat.factorial_zero,
      Nat.cast_one, Finset.prod_const_one, inv_one, one_smul]
    exact coordinate_polynomial_relation Λ w i hw
  · rw [multiindex_iterated_derivation, iterated_derivation_of_ne_zero _ μ _ hμ (fun k => constraint_square_residual_zero Λ _ i), smul_zero, map_zero]

theorem not_mem_lattice_of_two_mul_not_mem (L : PeriodPair) (z : ℂ) (h : 2 * z ∉ L.lattice) : z ∉ L.lattice := by
  intro hz
  apply h
  have : (2 : ℂ) * z = z + z := two_mul z
  rw [this]
  exact L.lattice.add_mem hz hz

theorem weierstrass_derivative_ne_zero (hinj : small_range_polynomial_system_hypothesis) (L : PeriodPair) (z : ℂ) (h : 2 * z ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L z ≠ 0 := by
  intro h0
  have hz := not_mem_lattice_of_two_mul_not_mem L z h
  have hz' : -z ∉ L.lattice := fun h' => hz (by simpa using L.lattice.neg_mem h')
  have := hinj L z (-z) hz hz' (PeriodPair.weierstrassP_neg L z).symm
    (by rw [PeriodPair.derivWeierstrassP_neg, h0, neg_zero])
  apply h
  rwa [sub_neg_eq_add, ← two_mul] at this

theorem weierstrass_translate_separation (hinj : small_range_polynomial_system_hypothesis) (J : Finset (Fin 4)) (p1 γ γ' : Fin 4 → ℂ)
    (hγ : γ ∈ coordinate_subspace J) (hγ' : γ' ∈ coordinate_subspace J)
    (hoff : ∀ i ∈ J, p1 i + γ i ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice)
    (h_loc_8203 : ∀ i ∈ J, p1 i + γ' i ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice)
    (hdist : γ - γ' ∈ coordinate_period_subgroup Λ J → γ = γ') (eva_108 : γ ≠ γ') :
    ∃ i ∈ J, Λ.period_coordinate_eq_ratio i (p1 i + γ i) ≠ Λ.period_coordinate_eq_ratio i (p1 i + γ' i) ∨
      Λ.weierstrass_function_component i (p1 i + γ i) ≠ Λ.weierstrass_function_component i (p1 i + γ' i) := by
  by_contra szp_100
  push Not at szp_100
  apply eva_108
  apply hdist
  refine ⟨?_, ?_⟩
  · intro i _
    show (γ - γ') i ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice
    by_cases hi : i ∈ J
    · obtain ⟨hx, hy⟩ := szp_100 i hi
      have hx' : PeriodPair.weierstrassP (Λ.eval_sum_elim_eq_algebra_map_mul i) (p1 i + γ i) =
          PeriodPair.weierstrassP (Λ.eval_sum_elim_eq_algebra_map_mul i) (p1 i + γ' i) := by
        simpa [PeriodPairCorrespondence.period_coordinate_eq_ratio] using hx
      have hy' : PeriodPair.derivWeierstrassP (Λ.eval_sum_elim_eq_algebra_map_mul i) (p1 i + γ i) =
          PeriodPair.derivWeierstrassP (Λ.eval_sum_elim_eq_algebra_map_mul i) (p1 i + γ' i) := by
        simpa [PeriodPairCorrespondence.weierstrass_function_component] using hy
      have := hinj _ _ _ (hoff i hi) (h_loc_8203 i hi) hx' hy'
      simpa [Pi.sub_apply] using this
    · rw [Pi.sub_apply, hγ i hi, hγ' i hi, sub_zero]
      exact (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice.zero_mem
  · intro i hi
    show (γ - γ') i = 0
    rw [Pi.sub_apply, hγ i hi, hγ' i hi, sub_zero]

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.PowerSeriesIdeal

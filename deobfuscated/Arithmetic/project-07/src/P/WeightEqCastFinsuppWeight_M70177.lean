module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
open MvPolynomial
open scoped Polynomial

namespace MvPolynomialDerivative_1

def derivation_index_weight (n : ℕ) : Fin 2 → ℕ := ![n, 1]

theorem weight_eq_cast_finsupp_weight (n : ℕ) (m : Fin 2 →₀ ℕ) :
    wt (n : ℚ) m = ((Finsupp.weight (derivation_index_weight n) m : ℕ) : ℚ) := by
  simp [wt, Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, derivation_index_weight]

def binary_polynomial_pair (n : ℕ) (a s : ℚ) : Fin 2 → BinaryPolynomial_1 := ![C s * X 0 + C a * X 1 ^ n, X 1]

def complement_variable_hom (n : ℕ) (a s : ℚ) : BinaryPolynomial_1 →ₐ[ℚ] BinaryPolynomial_1 := aeval (binary_polynomial_pair n a s)

def binary_substitution_1 (n : ℕ) (a s : ℚ) : BinaryPolynomial_1 →ₐ[ℚ] BinaryPolynomial_1 :=
  aeval ![C s⁻¹ * X 0 - C (s⁻¹ * a) * X 1 ^ n, X 1]

def coordinate_automorphism (n : ℕ) (a s : ℚ) (hs : s ≠ 0) : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1 :=
  AlgEquiv.ofAlgHom (complement_variable_hom n a s) (binary_substitution_1 n a s)
    (by
      have h : C s * C s⁻¹ = (1 : BinaryPolynomial_1) := by rw [← C_mul, mul_inv_cancel₀ hs, C_1]
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · simp only [complement_variable_hom, binary_substitution_1, binary_polynomial_pair, AlgHom.comp_apply, aeval_X, map_sub, map_mul,
          Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, AlgHom.coe_id, id_eq, aeval_C,
          algebraMap_eq, map_pow]
        linear_combination X 0 * h
      · simp [complement_variable_hom, binary_substitution_1, binary_polynomial_pair])
    (by
      have h : C s * C s⁻¹ = (1 : BinaryPolynomial_1) := by rw [← C_mul, mul_inv_cancel₀ hs, C_1]
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · simp only [complement_variable_hom, binary_substitution_1, binary_polynomial_pair, AlgHom.comp_apply, aeval_X, map_add, map_mul,
          Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, AlgHom.coe_id, id_eq, aeval_C,
          algebraMap_eq, map_pow]
        linear_combination (X 0 - C a * X 1 ^ n) * h
      · simp [complement_variable_hom, binary_substitution_1, binary_polynomial_pair])

theorem derivation_index_homogeneous (n : ℕ) (a s : ℚ) (i : Fin 2) :
    IsWeightedHomogeneous (derivation_index_weight n) (binary_polynomial_pair n a s i) (derivation_index_weight n i) := by
  fin_cases i
  · have h1 := ((isWeightedHomogeneous_X ℚ (derivation_index_weight n) 1).pow n).C_mul a
    have h0 := (isWeightedHomogeneous_X ℚ (derivation_index_weight n) 0).C_mul s
    simp only [derivation_index_weight, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      mul_one] at h0 h1
    exact h0.add h1
  · exact isWeightedHomogeneous_X ℚ (derivation_index_weight n) 1

theorem aeval_monomial_weighted_homogeneous {w : Fin 2 → ℕ} (φ : Fin 2 → BinaryPolynomial_1)
    (hφ : ∀ i, IsWeightedHomogeneous w (φ i) (w i)) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    IsWeightedHomogeneous w (aeval φ (monomial m c)) (Finsupp.weight w m) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    algebraMap_eq]
  have hw : Finsupp.weight w m = 0 + (m 0 • w 0 + m 1 • w 1) := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
  rw [hw]
  exact (isWeightedHomogeneous_C w c).mul (((hφ 0).pow _).mul ((hφ 1).pow _))

theorem weighted_component_aeval {w : Fin 2 → ℕ} (φ : Fin 2 → BinaryPolynomial_1)
    (hφ : ∀ i, IsWeightedHomogeneous w (φ i) (w i)) (d : ℕ) (g : BinaryPolynomial_1) :
    weightedHomogeneousComponent w d (aeval φ g) =
      aeval φ (weightedHomogeneousComponent w d g) := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [weightedHomogeneousComponent_of_mem (n := Finsupp.weight w m)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2
          (aeval_monomial_weighted_homogeneous φ hφ m c)),
      weightedHomogeneousComponent_of_mem (n := Finsupp.weight w m)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2
          (isWeightedHomogeneous_monomial w m c rfl))]
    split_ifs <;> simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

theorem weighted_slice_eq_aeval_component (g : BinaryPolynomial_1) (n d : ℕ) :
    divided_difference_bound g n d = aeval ![(Polynomial.X : ℚ[X]), 1]
      (weightedHomogeneousComponent (derivation_index_weight n) d g) := by
  classical
  rw [weightedHomogeneousComponent_apply, map_sum, divided_difference_bound]
  refine Finset.sum_congr ?_ fun m _ => ?_
  · ext m
    simp only [Finset.mem_filter, weight_eq_cast_finsupp_weight, Nat.cast_inj]
  · rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul_X_pow_eq_monomial]

theorem theta_index_eq_nat {g : BinaryPolynomial_1} {n : ℕ} {μ : ℚ} (h : NonvanishingThetaIndex g n μ) : ∃ d : ℕ, μ = d := by
  obtain ⟨m, -, hm⟩ := h.2
  exact ⟨_, hm.symm.trans (weight_eq_cast_finsupp_weight n m)⟩

theorem exists_support_of_component_ne_zero {w : Fin 2 → ℕ} {g : BinaryPolynomial_1} {d : ℕ}
    (h : weightedHomogeneousComponent w d g ≠ 0) :
    ∃ m ∈ g.support, Finsupp.weight w m = d := by
  classical
  obtain ⟨m, hm⟩ := ne_zero_iff.1 h
  rw [coeff_weightedHomogeneousComponent] at hm
  split_ifs at hm with hw
  · exact ⟨m, mem_support_iff.2 hm, hw⟩
  · exact absurd rfl hm

theorem component_ne_zero_of_mem_support {w : Fin 2 → ℕ} {g : BinaryPolynomial_1} {m : Fin 2 →₀ ℕ} (hm : m ∈ g.support) :
    weightedHomogeneousComponent w (Finsupp.weight w m) g ≠ 0 := by
  classical
  intro h
  have := congrArg (fun p : BinaryPolynomial_1 => p.coeff m) h
  simp only [coeff_weightedHomogeneousComponent, ite_true] at this
  exact mem_support_iff.1 hm (by simpa using this)

theorem exists_support_same_weight {n : ℕ} {a s : ℚ} {g : BinaryPolynomial_1} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (complement_variable_hom n a s g).support) :
    ∃ m' ∈ g.support, Finsupp.weight (derivation_index_weight n) m' = Finsupp.weight (derivation_index_weight n) m := by
  classical
  apply exists_support_of_component_ne_zero
  intro h0
  have hc := congrArg (fun p : BinaryPolynomial_1 => p.coeff m)
    (weighted_component_aeval (binary_polynomial_pair n a s) (derivation_index_homogeneous n a s)
      (Finsupp.weight (derivation_index_weight n) m) g)
  rw [coeff_weightedHomogeneousComponent, h0, map_zero] at hc
  exact mem_support_iff.1 hm (by simpa [complement_variable_hom] using hc)

theorem theta_index_complement_substitution {g : BinaryPolynomial_1} {n : ℕ} {μ a s : ℚ} (hs : s ≠ 0) (h : NonvanishingThetaIndex g n μ) :
    NonvanishingThetaIndex (complement_variable_hom n a s g) n μ := by
  classical
  refine ⟨fun m hm => ?_, ?_⟩
  · obtain ⟨m', hm', hw⟩ := exists_support_same_weight hm
    rw [weight_eq_cast_finsupp_weight, ← hw, ← weight_eq_cast_finsupp_weight]
    exact h.1 m' hm'
  · obtain ⟨m₀, hm₀, hμ⟩ := h.2
    set d := Finsupp.weight (derivation_index_weight n) m₀
    have eva_108 : complement_variable_hom n a s (weightedHomogeneousComponent (derivation_index_weight n) d g) ≠ 0 := by
      intro h0
      apply component_ne_zero_of_mem_support (w := derivation_index_weight n) hm₀
      exact (coordinate_automorphism n a s hs).injective (h0.trans (map_zero _).symm)
    rw [complement_variable_hom, ← weighted_component_aeval _ (derivation_index_homogeneous n a s)] at eva_108
    obtain ⟨m, hm⟩ := ne_zero_iff.1 eva_108
    rw [coeff_weightedHomogeneousComponent] at hm
    split_ifs at hm with hw
    · refine ⟨m, mem_support_iff.2 hm, ?_⟩
      rw [weight_eq_cast_finsupp_weight, hw, ← hμ, weight_eq_cast_finsupp_weight]
    · exact absurd rfl hm

theorem divided_difference_affine_comp (g : BinaryPolynomial_1) (n d : ℕ) (a s : ℚ) :
    divided_difference_bound (complement_variable_hom n a s g) n d =
      (divided_difference_bound g n d).comp (Polynomial.C s * Polynomial.X + Polynomial.C a) := by
  rw [weighted_slice_eq_aeval_component, weighted_slice_eq_aeval_component, complement_variable_hom,
    weighted_component_aeval _ (derivation_index_homogeneous n a s), Polynomial.comp_eq_aeval,
    ← AlgHom.comp_apply, comp_aeval, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  fin_cases i <;> simp [binary_polynomial_pair]

theorem trailing_degree_comp_eq_multiplicity (p : ℚ[X]) (a s : ℚ) (hs : s ≠ 0) :
    (p.comp (Polynomial.C s * Polynomial.X + Polynomial.C a)).natTrailingDegree =
      p.rootMultiplicity a := by
  rw [← Polynomial.rootMultiplicity_eq_natTrailingDegree',
    Polynomial.rootMultiplicity_comp_C_mul_X_add_C _ _ _ _ (isUnit_iff_ne_zero.2 hs)]
  simp

theorem short_vector_index_eq_multiplicity (g : BinaryPolynomial_1) (lam μ a : ℚ) :
    encard_ge_of_short_vector g lam μ a = (divided_difference_bound g lam μ).rootMultiplicity a := by
  rw [encard_ge_of_short_vector, Polynomial.eq_rootMultiplicity_map (algebraMap ℚ ℝ).injective a]
  simp

theorem fin_succ_equiv_translation (n : ℕ) (a s : ℚ) (g : BinaryPolynomial_1) :
    finSuccEquiv ℚ 1 (complement_variable_hom n a s g) = (finSuccEquiv ℚ 1 g).comp
      (Polynomial.C (C s) * Polynomial.X + Polynomial.C (C a * X 0 ^ n)) := by
  have hX1 : finSuccEquiv ℚ 1 (X 1) = Polynomial.C (X 0) := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl, finSuccEquiv_X_succ]
  have hC : ∀ r : ℚ, finSuccEquiv ℚ 1 (C r) = Polynomial.C (C r) := fun r => by
    rw [← algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply, algebraMap_eq]
  induction g using MvPolynomial.induction_on with
  | C r => rw [complement_variable_hom, aeval_C, algebraMap_eq, hC, Polynomial.C_comp]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.add_comp]
  | mul_X p i hp =>
    rw [map_mul (complement_variable_hom n a s), map_mul (finSuccEquiv ℚ 1), map_mul (finSuccEquiv ℚ 1) p, hp,
      Polynomial.mul_comp]
    refine congrArg (HMul.hMul _) ?_
    fin_cases i
    · simp [complement_variable_hom, binary_polynomial_pair, hX1, hC, finSuccEquiv_X_zero]
    · simp [complement_variable_hom, binary_polynomial_pair, hX1]

theorem degree_of_complement_variable (n : ℕ) (a s : ℚ) (hs : s ≠ 0) (g : BinaryPolynomial_1) :
    (complement_variable_hom n a s g).degreeOf 0 = g.degreeOf 0 := by
  rw [← natDegree_finSuccEquiv, ← natDegree_finSuccEquiv, fin_succ_equiv_translation,
    Polynomial.natDegree_comp, Polynomial.natDegree_linear (by simpa using hs), mul_one]

theorem total_degree_eq_theta_index {g : BinaryPolynomial_1} {μ : ℚ} (h : NonvanishingThetaIndex g 1 μ) : (g.totalDegree : ℚ) = μ := by
  have hsum : ∀ m : Fin 2 →₀ ℕ, ((m.sum fun _ e => e : ℕ) : ℚ) = wt 1 m := by
    intro m
    simp [wt, Finsupp.sum_fintype, Fin.sum_univ_two]
  obtain ⟨m₀, hm₀, hμ⟩ := h.2
  apply le_antisymm
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup g.support (support_nonempty.2
      (ne_zero_iff.2 ⟨m₀, mem_support_iff.1 hm₀⟩)) (fun m => m.sum fun _ e => e)
    rw [totalDegree, hmax, hsum]
    exact h.1 m hm
  · rw [← hμ, ← hsum]
    exact_mod_cast le_totalDegree hm₀

end MvPolynomialDerivative_1

open MvPolynomialDerivative_1 in
theorem polynomial_value_uniformity_holds : polynomial_value_uniformity_2 := by
  intro f n μ a s hf hn hs
  obtain ⟨d, rfl⟩ := theta_index_eq_nat hf
  refine ⟨coordinate_automorphism n a s hs, fun z => ?_, theta_index_complement_substitution hs hf, ?_, degree_of_complement_variable n a s hs f,
    fun h1 => ?_⟩
  · simp [energy_gap_le_perturbed_norm_sq, ev, coordinate_automorphism, complement_variable_hom, binary_polynomial_pair]
  · change (divided_difference_bound (complement_variable_hom n a s f) n d).natTrailingDegree = _
    rw [divided_difference_affine_comp, trailing_degree_comp_eq_multiplicity _ _ _ hs, short_vector_index_eq_multiplicity]
  · subst h1
    have h1 := theta_index_complement_substitution (a := a) hs hf
    rw [Nat.cast_one] at hf h1
    change (complement_variable_hom 1 a s f).totalDegree = _
    exact_mod_cast (total_degree_eq_theta_index h1).trans (total_degree_eq_theta_index hf).symm

end w_arith.Deduction_1.BinaryValues_1

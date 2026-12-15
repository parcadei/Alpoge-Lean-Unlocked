import P.ArithmeticPolynomialPrinciple_M35633
import P.IsTranscendenceBasisSumElim_M78806

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.K
open MvPolynomial NumberField Filter
open w_arith.V.EffectiveForm_1 (Bounded_1)

theorem eventually_bounded_polynomial_1 {σ : Type} (P : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, ∀ g', g ≤ g' → Bounded_1 g' P :=
  (eventually_ge_atTop (P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs)).mono fun _ h _ h' =>
    ⟨((Nat.le_add_right _ _).trans h).trans h', (((Nat.le_add_left _ _).trans h).trans h').trans Nat.lt_two_pow_self.le⟩

theorem finite_bounded_nonzero_polynomials {σ : Type} [Fintype σ] (e : ℕ) : {H : MvPolynomial σ ℤ | H ≠ 0 ∧ Bounded_1 e H}.Finite := by
  classical
  refine Set.Finite.of_injOn (f := fun H (μ : σ → Fin (e + 1)) => H.coeff (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℕ) : ℤ) (2 ^ e : ℕ)) (fun H h μ _ => ?_) (fun H h H' h' q => ?_)
    (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · generalize (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)) = s
    have : (H.coeff s).natAbs ≤ 2 ^ e := by
      by_cases hs : s ∈ H.support
      · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hs).trans h.2.2
      · simp [notMem_support_iff.1 hs]
    constructor <;> omega
  · ext s
    by_cases hs : ∀ i, s i ≤ e
    · have a := congrFun q fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩
      simpa using a
    · have z : ∀ P : MvPolynomial σ ℤ, P.totalDegree ≤ e → P.coeff s = 0 := fun P d => notMem_support_iff.1 fun m =>
        hs fun i => ((monomial_le_degreeOf i m).trans (degreeOf_le_totalDegree P i)).trans d
      rw [z H h.2.1, z H' h'.2.1]

theorem sum_smul_pderiv_variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (x v : ι → F) (k : ι) (c : F) :
    ∑ l, v l * (aeval x (pderiv l (X k : MvPolynomial ι ℤ)) * c) = v k * c := by
  rw [Finset.sum_eq_single k (fun l _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp), pderiv_X_self]; simp

theorem rational_adjoin_of_height_bound {E : ℕ → ℕ} (h : w_arith.FieldPointFunctor.polynomial_log_height_bound E) : rat_adjoin_element := by
  intro σ ν _ _ _ _ ρ ε ε0
  classical
  obtain ⟨g, ⟨g1, g2⟩, ⟨lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups⟩ := (((eventually_all.2 fun i => eventually_bounded_polynomial_1 (ρ i)).and
    (eventually_all.2 fun l : σ ⊕ ν => eventually_bounded_polynomial_1 (X l))).and (((eventually_all.2 fun l : σ ⊕ ν => eventually_bounded_polynomial_1 (1 + X l)).and
    (eventually_bounded_polynomial_1 (σ := σ ⊕ ν) 1)).and ((eventually_ge_atTop (Fintype.card (σ ⊕ ν) + Fintype.card ((σ ⊕ ν) × Fin 3))).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_le_nhds ε0))))).exists
  refine ⟨_, E g * (3 * (E g).factorial), finite_bounded_nonzero_polynomials (E g), fun a => a.1 rfl, fun F _ _ x v hT => ?_⟩
  refine (h g σ ν ((σ ⊕ ν) × Fin 3) ρ (fun k => ![X k.1, 1 + X k.1, if x k.1 = 0 then 1 else 1 + X k.1] k.2)
    (fun k => ![1, 1, if x k.1 = 0 then 1 else X k.1] k.2) polynomial_bound_of_joint_filtration
    (fun i => g1 i _ (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) ?_ F x v (fun k => transform_polynomial_pair (x k.1) k.2)
    (fun s k => v s k.1 * fderiv_block_component (x k.1) k.2) hT ?_ ?_).imp (fun ⟨H, a, b, c⟩ => ⟨H, ⟨a, b⟩, c⟩) fun a A B A1 vector_submodule_of_matrix =>
      (a A B A1 vector_submodule_of_matrix).trans (add_le_add (mul_le_mul_of_nonneg_right determinant_bounds_of_local_subgroups (Finset.sum_nonneg fun _ _ =>
        Height.zero_le_logHeight₁ _)) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  · rintro ⟨l, i⟩
    fin_cases i
    · exact ⟨g2 l g le_rfl, level_subgroup_of_matrix_and_polynomial g le_rfl⟩
    · exact ⟨lift_compatibility_of_intertwining l g le_rfl, level_subgroup_of_matrix_and_polynomial g le_rfl⟩
    · change Bounded_1 g (if _ then _ else _) ∧ Bounded_1 g (if _ then _ else _)
      split_ifs
      exacts [⟨level_subgroup_of_matrix_and_polynomial g le_rfl, level_subgroup_of_matrix_and_polynomial g le_rfl⟩, ⟨lift_compatibility_of_intertwining l g le_rfl, g2 l g le_rfl⟩]
  · rintro ⟨l, i⟩
    fin_cases i
    · simp [transform_polynomial_pair]
    · simp [transform_polynomial_pair]
    · by_cases z : x l = 0
      · simp [transform_polynomial_pair, z]
      · simp [transform_polynomial_pair, z, mul_add, add_comm]
  · rintro s ⟨l, i⟩
    fin_cases i
    · simpa [fderiv_block_component, -pderiv_X] using (sum_smul_pderiv_variable x (v s) l 1).symm
    · simpa [fderiv_block_component, -pderiv_X] using (sum_smul_pderiv_variable x (v s) l 1).symm
    · by_cases z : x l = 0
      · simp [fderiv_block_component, z]
      · refine Eq.trans ?_ ((sum_smul_pderiv_variable x (v s) l (-(x l)⁻¹)).symm.trans (Finset.sum_congr rfl fun k _ => ?_))
        · simp [fderiv_block_component, z]; field_simp
        · simp [transform_polynomial_pair, z, -pderiv_X, mul_add]
  · have d1 : (1 : ℝ) ≤ Module.finrank ℚ F := Nat.one_le_cast.2 Module.finrank_pos
    have analytic_at_of_local_condition : 0 ≤ Real.log |(discr F : ℝ)| / Module.finrank ℚ F :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (by linarith)
    have f1 : (1 : ℝ) ≤ (E g).factorial := Nat.one_le_cast.2 (Nat.factorial_pos _)
    have h1 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) (E g)
    rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ)))
      (show (0 : ℝ) ≤ Module.finrank ℚ F * (E g).factorial by positivity)
    rw [w_arith.AllDegreesForm_1.recursive_complexity_bound, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    change _ + Real.log |(discr F : ℝ)| / Module.finrank ℚ F ≤ _
    nlinarith

theorem rational_adjoin_criterion : rat_adjoin_element :=
  rational_adjoin_of_height_bound (w_arith.FieldPointFunctor.polynomial_log_height_bound_of_uniform_bounds w_arith.AllDegreesForm_1.height_bound_with_error.number_field_extension_property_4 _ w_arith.FieldPointFunctor.arithmetic_polynomial_principle)

end is_admissible_matrix.galois_equivariant_correspondence_growth.K

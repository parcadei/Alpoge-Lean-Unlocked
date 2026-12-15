import P.DetScaledEvaluationsEqSmul_M97798
import P.IntegralFieldRealization_M34098
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ValuedPolynomialAlgebra.ValuedPolynomialMatrices
open MvPolynomial Submodule Sum ValuedFieldExtensions_3.Moc_101
noncomputable section
variable {Q L ι α β : Type} [Field Q] [Field L] [Algebra Q L] [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq β]
  {d δ t : ℕ} {x : ι → L} {ψ : α → L} {χ : β → L} {a₀ : α}
theorem valuation_le_of_mul_mem (O : ValuationSubring L) (hO : ∀ c, algebraMap Q L c ∈ O) (h0 : ψ a₀ ≠ 0) {u : L} (h : ∀ a, u * ψ a ∈ thi_100 Q x ψ) :
    O.valuation u ≤ level_coordinate_comparison O x := by
  obtain ⟨m, m0, e⟩ := exists_coordinate_attaining_valuation O (Function.ne_iff.2 ⟨a₀, h0⟩)
  have := witt_lift_of_coordinate_congruence O hO (h m) (β := level_coordinate_comparison O x * O.valuation (ψ m)) fun p => by
    rw [map_mul, ← e]; exact mul_le_mul' (valuation_le_coordinate_bound_1 O x _) (valuation_le_coordinate_bound_1 O ψ _)
  rw [map_mul] at this
  exact le_of_mul_le_mul_right this (zero_lt_iff.2 ((map_ne_zero _).2 m0))
theorem linear_coeff_height_le (O : ValuationSubring L) (hO : ∀ c, algebraMap Q L c ∈ O) (c : (Fin d → ι) → Q) (u : ι → L) :
    O.valuation (det_scaled_evaluations_eq_smul (algebraMap Q L ∘ c) u) ≤ level_coordinate_comparison O u ^ d :=
  witt_lift_of_coordinate_congruence O hO ((pow_le_span_theta_addition u).le (exists_bounded_coefficients_iff.2 ⟨c, rfl⟩)) fun ω => by
    rw [map_prod]
    exact (Finset.prod_le_pow_card _ _ _ fun k _ => valuation_le_coordinate_bound_1 O u _).trans_eq (by simp)
theorem homogeneous_relations_change_basis {B : Matrix β β Q} (h : B.det ≠ 0) (ind : LinearIndependent Q χ) : (LinearIndependent Q fun a => ∑ l, B a l • χ l) ∧
    span Q (Set.range fun a => ∑ l, B a l • χ l) = span Q (Set.range χ) :=
  ⟨Fintype.linearIndependent_iff.2 fun g z => congrFun (Matrix.eq_zero_of_vecMul_eq_zero h
    (_root_.funext (Fintype.linearIndependent_iff.1 ind _ ((ope_100 g B χ).symm.trans z)))),
    le_antisymm (Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact (mem_span_range_iff_exists_fun Q).2 ⟨_, rfl⟩))
      (Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact coordinate_mem_span_of_det_ne_zero h χ a))⟩

theorem exists_quartic_duplication_matrix [IsAlgClosed Q] [Nonempty ι] (φ : L →ₐ[Q] L) (h0 : ψ a₀ ≠ 0) (ind : LinearIndependent Q χ)
    (hm : span Q (Set.range χ) = thi_100 Q x ψ) {f : ι → (Fin δ → ι) → Q} (hF : ∀ i, det_scaled_evaluations_eq_smul (algebraMap Q L ∘ f i) x = φ (x i))
    (homogeneous_relation_matrix : ∀ V : Submodule Q L, (∀ a ∈ V, ∀ O : ValuationSubring L, (∀ c, algebraMap Q L c ∈ O) → O.valuation a ≤ level_coordinate_comparison O x) →
      V.map φ.toLinearMap ≤ V ^ δ → V ≤ span Q (Set.range x))
    {y : PeriodIsogenyData ι α β δ t → Q} (e0 : ∀ k, inverse_matrix_relations a₀ y k = 0) (e : ∀ k, E a₀ (algebraMap Q L ∘ y) ψ χ (φ ∘ χ) k = 0) :
    ∃ (g : Matrix ι ι Q) (c : Q) (u : ι → L), g.det ≠ 0 ∧ c ≠ 0 ∧ ∀ i, ∑ j, g i j • x j = u i ∧
      φ (u i) = algebraMap Q L c * admissible_weight_valuation_bound_1 (algebraMap Q L ∘ y) u i ∧
      u i ^ (t + δ) = ∑ j, bilinear_mem_span_of_mem_span (algebraMap Q L ∘ y) u i j * admissible_weight_valuation_bound_1 (algebraMap Q L ∘ y) u j := by
  have e' := fun k => relation_zero_smul a₀ _ (e k) 1 (ψ a₀)⁻¹ (φ (ψ a₀)⁻¹)
  have w : ∀ i, φ (eva_110 a₀ (algebraMap Q L ∘ y) ((ψ a₀)⁻¹ • χ) i) = eva_110 a₀ (algebraMap Q L ∘ y) (φ (ψ a₀)⁻¹ • φ ∘ χ) i := fun i => by
    rw [map_determinant_expression]; congr 1 <;> funext k <;> simp
  have h1 : ∀ i a, eva_110 a₀ (algebraMap Q L ∘ y) ((ψ a₀)⁻¹ • χ) i * ψ a = ∑ l, y (inl (i, a, l)) • χ l := fun i a => by
    have := sub_eq_zero.1 (e (inl (i, a)))
    rw [determinant_expression_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm _ (ψ a), this, inv_mul_cancel_left₀ h0]
    exact Finset.sum_congr rfl fun _ _ => (Algebra.smul_def _ _).symm
  have spe_100 := fun i j => sub_eq_zero.1 (e' (inr (inl (i, j))))
  have finite_prime_condition_of_max_valuation_diff := fun i => sub_eq_zero.1 (e' (inr (inr i)))
  simp only [← w] at spe_100
  clear e' w e
  generalize eva_110 a₀ (algebraMap Q L ∘ y) ((ψ a₀)⁻¹ • χ) = u at h1 spe_100 finite_prime_condition_of_max_valuation_diff
  have h2 : ∀ i a, u i * ψ a ∈ thi_100 Q x ψ := fun i a => hm.le ((mem_span_range_iff_exists_fun Q).2 ⟨_, (h1 i a).symm⟩)
  have h3 : thi_100 Q x ψ ≤ thi_100 Q u ψ := hm.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨l, rfl⟩
    refine (mem_span_range_iff_exists_fun Q).2 ⟨fun p => y (inr (inl (l, p))), ?_⟩
    simp only [h1, ope_100, fun l' => sub_eq_zero.1 (e0 (inl (l, l')))]
    simp))
  have h4 : ∀ v : ι → Q, ∑ i, v i • u i = 0 → v = 0 := fun v z => _root_.funext fun j => by
    have a := Fintype.linearIndependent_iff.1 ind (fun l => ∑ i, v i * y (inl (i, a₀, l))) (by
      simp only [← ope_100, ← h1, ← smul_mul_assoc, ← Finset.sum_mul, z, zero_mul])
    have b : ∑ l, y (inr (inr (inl (j, l)))) * ∑ i, v i * y (inl (i, a₀, l)) = v j := by
      simp only [Finset.mul_sum, mul_left_comm _ (v _)]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, fun i => sub_eq_zero.1 (e0 (inr (j, i)))]
      simp
    simpa [a] using b.symm
  have u0 : u ≠ 0 := fun z => one_ne_zero (h4 1 (by simp [z]))
  have pair_eq_code_of_equality : admissible_weight_valuation_bound_1 (algebraMap Q L ∘ y) u ≠ 0 := fun z => u0 (_root_.funext fun i => eq_zero_of_pow_eq_zero ((finite_prime_condition_of_max_valuation_diff i).trans (by simp [z])))
  obtain ⟨m, hm0⟩ := Function.ne_iff.1 pair_eq_code_of_equality
  have hc : ∀ i, φ (u i) = φ (u m) / admissible_weight_valuation_bound_1 (algebraMap Q L ∘ y) u m * admissible_weight_valuation_bound_1 (algebraMap Q L ∘ y) u i := fun i => by
    rw [div_mul_eq_mul_div, eq_div_iff hm0, mul_comm, spe_100, mul_comm]
  obtain ⟨c, q⟩ := const (Q := Q) (r := φ (u m) / admissible_weight_valuation_bound_1 (algebraMap Q L ∘ y) u m) fun O hO => by
    obtain ⟨n, n0, en⟩ := exists_coordinate_attaining_valuation O pair_eq_code_of_equality
    obtain ⟨s, s0, eval_sum_smul_basis⟩ := exists_coordinate_attaining_valuation O u0
    have a1 : O.valuation (φ (u n)) ≤ level_coordinate_comparison O (φ ∘ x) := valuation_le_of_mul_mem (ψ := φ ∘ ψ) O hO ((map_ne_zero φ).2 h0) fun a => by
      obtain ⟨r, hr⟩ := (mem_span_range_iff_exists_fun Q).1 (h2 n a)
      exact (mem_span_range_iff_exists_fun Q).2 ⟨r, by simpa using congrArg φ hr⟩
    have a2 : level_coordinate_comparison O (φ ∘ x) ≤ level_coordinate_comparison O x ^ δ := Finset.sup_le fun i _ => (congrArg _ (hF i)).ge.trans (linear_coeff_height_le O hO _ x)
    have a3 : level_coordinate_comparison O x ≤ level_coordinate_comparison O u := Finset.sup_le fun i _ => valuation_le_of_mul_mem O hO h0 fun a => h3 (subset_span ⟨(i, a), rfl⟩)
    have le_one_sub_inv_mul : level_coordinate_comparison O u ^ t * level_coordinate_comparison O u ^ δ ≤ level_coordinate_comparison O u ^ t * level_coordinate_comparison O (admissible_weight_valuation_bound_1 (algebraMap Q L ∘ y) u) := by
      rw [← pow_add]
      refine (congrArg (· ^ (t + δ)) eval_sum_smul_basis).trans_le (((map_pow _ _ _).symm.trans (congrArg _ (finite_prime_condition_of_max_valuation_diff s))).trans_le
        (Valuation.map_sum_le _ fun j _ => (map_mul _ _ _).trans_le (mul_le_mul' ?_ (valuation_le_coordinate_bound_1 O _ j))))
      exact linear_coeff_height_le O hO (fun ω => y (inr (inr (inr (inr (s, j, ω)))))) u
    have iterate_two_pow_le_ack := a1.trans (a2.trans ((pow_le_pow_left' a3 δ).trans (le_of_mul_le_mul_left le_one_sub_inv_mul (pow_pos (level_coordinate_comparison_pos O u0) t))))
    rw [en, hc n, map_mul] at iterate_two_pow_le_ack
    exact (O.valuation_le_one_iff _).1 ((mul_le_iff_le_one_left (zero_lt_iff.2 ((map_ne_zero _).2 n0))).1 iterate_two_pow_le_ack)
  rw [← q] at hc
  have h5 := homogeneous_relation_matrix (span Q (Set.range u)) (fun a z O hO => witt_lift_of_coordinate_congruence O hO z fun i => valuation_le_of_mul_mem O hO h0 (h2 i)) (by
    rw [map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine (congrArg (· ∈ span Q (Set.range u) ^ δ) ((hc i).trans (Algebra.smul_def _ _).symm)).mpr (smul_mem _ _ ?_)
    exact exists_bounded_coefficients_iff.2 ⟨fun ω => y (inr (inr (inr (inl (i, ω))))), rfl⟩)
  choose g hg using fun i => (mem_span_range_iff_exists_fun Q).1 (h5 (subset_span ⟨i, rfl⟩))
  refine ⟨g, c, u, fun z => ?_, fun z => u0 (_root_.funext fun i => (map_eq_zero φ).1 ((hc i).trans (by simp [z]))),
    fun i => ⟨hg i, hc i, finite_prime_condition_of_max_valuation_diff i⟩⟩
  obtain ⟨v, v0, wed_100⟩ := Matrix.exists_vecMul_eq_zero_iff.2 z
  have : ∀ j, ∑ i, v i * g i j = 0 := congrFun wed_100
  exact v0 (h4 v (by simp only [← hg, ope_100, this, zero_smul, Finset.sum_const_zero]))

end
end ValuedPolynomialAlgebra.ValuedPolynomialMatrices

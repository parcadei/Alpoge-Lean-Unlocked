import Mathlib

set_option autoImplicit false
noncomputable section
namespace estimate_le_of_index_le.PolynomialSpecialization
open MvPolynomial Classical
variable {ι : Type} {N M : ℕ}
abbrev local_congruence_of_intertwining (w : Fin N → Option ι) : MvPolynomial ι ℂ := ∏ j, (w j).elim 1 X
def coefficient_bound_of_algebraic_independence (w : Fin N → Option ι) : ι →₀ ℕ := ∑ j, (w j).elim 0 (Finsupp.single · 1)
theorem factorial_exp_estimate (w : Fin N → Option ι) : local_congruence_of_intertwining w = monomial (coefficient_bound_of_algebraic_independence w) 1 := by
  rw [coefficient_bound_of_algebraic_independence, monomial_sum_one]
  exact Finset.prod_congr rfl fun j _ => by cases w j <;> rfl
theorem eval_eq_sum_coeff_mul_monomial_1 (w : Fin N → Option ι) (t : ι → ℂ) : eval t (local_congruence_of_intertwining w) = ∏ j, (w j).elim 1 t := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => by cases w j <;> simp
theorem valuation_control_of_series_evaluation (w : Fin N → Option ι) (w' : Fin M → Option ι) : coefficient_bound_of_algebraic_independence w = coefficient_bound_of_algebraic_independence w' ↔ ∀ t : ι → ℂ, ∏ j, (w j).elim 1 t = ∏ j, (w' j).elim 1 t := by
  simp only [← eval_eq_sum_coeff_mul_monomial_1, factorial_exp_estimate]
  exact ⟨fun e t => by rw [e], fun h => monomial_left_injective one_ne_zero (MvPolynomial.funext h)⟩
theorem exists_option_word_of_degree_le (m : ι →₀ ℕ) (h : m.degree ≤ N) : ∃ w : Fin N → Option ι, coefficient_bound_of_algebraic_independence w = m := by
  induction N generalizing m with
  | zero => exact ⟨default, ((Finsupp.degree_eq_zero_iff m).1 (Nat.le_zero.1 h)).symm ▸ rfl⟩
  | succ N ih =>
    by_cases z : m = 0
    · exact ⟨fun _ => none, by simp [coefficient_bound_of_algebraic_independence, z]⟩
    obtain ⟨i, n⟩ := Finsupp.ne_iff.1 z
    have e := Finsupp.sub_add_single_one_cancel n
    obtain ⟨w, hw⟩ := ih (m - .single i 1) (by
      rw [← e, map_add, Finsupp.degree_single] at h
      omega)
    exact ⟨Fin.cons (some i) w, by rw [coefficient_bound_of_algebraic_independence, Fin.sum_univ_succ, add_comm, ← e, ← hw]; rfl⟩
theorem derivation_finset_prod {A κ : Type} [CommRing A] [Algebra ℂ A] [DecidableEq κ] (D : Derivation ℂ A A) (s : Finset κ) (f : κ → A) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) • D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s m ih =>
    rw [Finset.prod_insert m, D.leibniz, ih, Finset.sum_insert m, Finset.erase_insert m, add_comm, Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i q => ?_)
    rw [Finset.erase_insert_of_ne fun e : a = i => m (e ▸ q), Finset.prod_insert fun h => m (Finset.mem_of_mem_erase h), mul_smul]
theorem eval_pderiv_word (w : Fin N → Option ι) (i : ι) (t : ι → ℂ) :
    eval t (pderiv i (local_congruence_of_intertwining w)) = ∑ j, ∏ l, if l = j then (if w l = some i then 1 else 0) else (w l).elim 1 t := by
  rw [derivation_finset_prod, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), if_pos rfl, smul_eq_mul, map_mul, map_prod, mul_comm]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun l m => ?_)
  · cases w j <;> simp [Pi.single_apply, apply_ite]
  · rw [if_neg (Finset.ne_of_mem_erase m)]
    cases w l <;> simp
variable [Fintype ι]
abbrev map_aeval_eq_zero_of_ker_le (c : (Fin N → Option ι) → ℂ) : MvPolynomial ι ℂ := ∑ w, C (c w) * local_congruence_of_intertwining w
theorem scaled_aeval_mem_iff_degree (R : MvPolynomial ι ℂ) : R.totalDegree ≤ N ↔ ∃ c : (Fin N → Option ι) → ℂ, R = map_aeval_eq_zero_of_ker_le c := by
  refine ⟨fun h => ?_, fun ⟨c, e⟩ => e ▸ totalDegree_finsetSum_le fun w _ => (totalDegree_mul _ _).trans ?_⟩
  · have : R ∈ Submodule.span ℂ (Set.range (local_congruence_of_intertwining (ι := ι) (N := N))) := by
      rw [R.as_sum]
      refine sum_mem fun m s => ?_
      obtain ⟨w, e⟩ := exists_option_word_of_degree_le m ((le_totalDegree s).trans h)
      have := Submodule.smul_mem _ (R.coeff m) (Submodule.subset_span (R := ℂ) (Set.mem_range_self (f := local_congruence_of_intertwining (ι := ι) (N := N)) w))
      rwa [factorial_exp_estimate, e, smul_monomial, smul_eq_mul, mul_one] at this
    obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
    exact ⟨c, by simp only [← e, smul_eq_C_mul]⟩
  · rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp))
    cases w j <;> simp
theorem integral_coordinate_specialization (T : Set (MvPolynomial ι ℂ)) (h : ∀ A ∈ T, A.totalDegree ≤ N) : ∃ c : (Fin N → Option ι) × (Fin N → Option ι) → ℂ,
    ∀ x, (∀ A ∈ T, eval x A = 0) ↔ ∀ w, eval x (map_aeval_eq_zero_of_ker_le fun w' => c (w, w')) = 0 := by
  have le : Submodule.span ℂ T ≤ Submodule.span ℂ (Set.range (local_congruence_of_intertwining (ι := ι) (N := N))) := Submodule.span_le.2 fun A m =>
    let ⟨c, e⟩ := (scaled_aeval_mem_iff_degree A).1 (h A m); (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨c, by simp only [e, smul_eq_C_mul]⟩
  have := Module.Finite.span_of_finite ℂ (Set.finite_range (local_congruence_of_intertwining (ι := ι) (N := N)))
  have := Submodule.finiteDimensional_of_le le
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ T
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (Module.finrank ℂ (Submodule.span ℂ T))) (β := Fin N → Option ι)
    ((Fintype.card_fin _).trans_le ((Submodule.finrank_mono le).trans (finrank_range_le_card _)))
  have b : ∀ w, Function.extend e f 0 w ∈ insert 0 T := fun w => by
    by_cases q : ∃ a, e a = w
    · obtain ⟨a, rfl⟩ := q
      rw [e.injective.extend_apply]
      exact .inr (f1 a)
    · exact .inl (Function.extend_apply' _ _ _ q)
  choose c hc using fun w => (scaled_aeval_mem_iff_degree (N := N) (Function.extend e f 0 w)).1 ((b w).elim (fun z => by rw [z, totalDegree_zero]; exact N.zero_le) (h _))
  refine ⟨fun p => c p.1 p.2, fun x => ⟨fun q w => ?_, fun q A m => ?_⟩⟩
  · rw [← hc]
    exact (b w).elim (fun z => by rw [z, map_zero]) (q _)
  · obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (f2.ge (Submodule.subset_span m))
    rw [map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [smul_eval, ← e.injective.extend_apply f 0 a, hc, q, mul_zero]
theorem linearized_chart_map_eval (c : (Fin N → Option ι) → ℂ) (t : ι → ℂ) : eval t (map_aeval_eq_zero_of_ker_le c) = ∑ w, c w * ∏ j, (w j).elim 1 t := by
  simp only [map_sum, map_mul, eval_C, eval_eq_sum_coeff_mul_monomial_1]
theorem eval_partial_derivative_linearized_chart (c : (Fin N → Option ι) → ℂ) (i : ι) (t : ι → ℂ) :
    eval t (pderiv i (map_aeval_eq_zero_of_ker_le c)) = ∑ w, c w * ∑ j, ∏ l, if l = j then (if w l = some i then 1 else 0) else (w l).elim 1 t := by
  simp only [map_sum, pderiv_C_mul, map_mul, eval_C, eval_pderiv_word]
omit [Fintype ι] in
theorem total_degree_pderiv_le_4 (R : MvPolynomial ι ℂ) (i : ι) : (pderiv i R).totalDegree ≤ R.totalDegree := by
  conv_lhs => rw [R.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m s => ?_
  rw [pderiv_monomial]
  exact (totalDegree_monomial_le _ _).trans (le_trans (Finsupp.degree_mono (tsub_le_self (a := m))) (le_totalDegree s))
theorem coeff_linearized_chart_eq_sum (c : (Fin N → Option ι) → ℂ) (u : ℂ) : (∃ m, (map_aeval_eq_zero_of_ker_le c).coeff m = u) ↔
    ¬ ∀ w : Fin (N + 1) → Option ι, ¬ u = ∑ w', if ∀ t : ι → ℂ, ∏ j, (w' j).elim 1 t = ∏ j, (w j).elim 1 t then c w' else 0 := by
  have e : ∀ w : Fin (N + 1) → Option ι, (map_aeval_eq_zero_of_ker_le c).coeff (coefficient_bound_of_algebraic_independence w) = ∑ w', if ∀ t : ι → ℂ, ∏ j, (w' j).elim 1 t = ∏ j, (w j).elim 1 t then c w' else 0 := fun w => by
    simp only [coeff_sum, coeff_C_mul, factorial_exp_estimate, coeff_monomial, valuation_control_of_series_evaluation, mul_ite, mul_one, mul_zero]
  simp only [← e, not_forall, not_not]
  refine ⟨fun ⟨m, q⟩ => ?_, fun ⟨w, q⟩ => ⟨_, q.symm⟩⟩
  by_cases h : m.degree ≤ N + 1
  · obtain ⟨w, rfl⟩ := exists_option_word_of_degree_le m h
    exact ⟨w, q.symm⟩
  have z : ∀ m : ι →₀ ℕ, N < m.degree → (map_aeval_eq_zero_of_ker_le c).coeff m = 0 := fun m h => coeff_eq_zero_of_totalDegree_lt (((scaled_aeval_mem_iff_degree _).2 ⟨c, rfl⟩).trans_lt h)
  obtain ⟨i, -⟩ := Finsupp.ne_iff.1 fun e : m = 0 => h (by simp [e])
  obtain ⟨w, hw⟩ := exists_option_word_of_degree_le (N := N + 1) (.single i (N + 1)) (Finsupp.degree_single _ _).le
  exact ⟨w, by rw [← q, z m (by omega), hw, z _ (by simp)]⟩
theorem is_unit_at_iff_valuation_eq_one (R : MvPolynomial ι ℂ) : IsUnit R ↔ ∀ t, ¬ eval t R = 0 := by
  refine ⟨fun h t => (h.map (eval t)).ne_zero, fun h => ?_⟩
  rw [← Ideal.span_singleton_eq_top, ← Ideal.radical_eq_top, Ideal.eq_top_iff_one, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  intro z hz
  exact (h z (hz R (Ideal.subset_span rfl))).elim
theorem exists_nonunit_chart_pair {R : MvPolynomial ι ℂ} (h : R.totalDegree ≤ N) : Irreducible R ↔ ¬ IsUnit R ∧ ∀ c c' : (Fin N → Option ι) → ℂ,
    ¬ ((∀ t, eval t R = eval t (map_aeval_eq_zero_of_ker_le c) * eval t (map_aeval_eq_zero_of_ker_le c')) ∧ ¬ IsUnit (map_aeval_eq_zero_of_ker_le c) ∧ ¬ IsUnit (map_aeval_eq_zero_of_ker_le c')) := by
  refine ⟨fun i => ⟨i.not_isUnit, fun c c' q => (i.isUnit_or_isUnit (MvPolynomial.funext fun t => (q.1 t).trans (map_mul _ _ _).symm)).elim q.2.1 q.2.2⟩,
    fun ⟨n, q⟩ => ⟨n, fun a b e => by_contra fun z => ?_⟩⟩
  by_cases r : R = 0
  · exact q 0 0 (by simp [r, map_aeval_eq_zero_of_ker_le])
  rw [e] at r
  rw [e, totalDegree_mul_of_isDomain (left_ne_zero_of_mul r) (right_ne_zero_of_mul r)] at h
  obtain ⟨c, rfl⟩ := (scaled_aeval_mem_iff_degree (N := N) a).1 (by omega)
  obtain ⟨c', rfl⟩ := (scaled_aeval_mem_iff_degree (N := N) b).1 (by omega)
  exact q c c' ⟨fun t => by rw [e, map_mul], not_or.1 z⟩
theorem property_iff_linearized_chart_test {R : MvPolynomial ι ℂ} (h : R.totalDegree ≤ N) (Φ : MvPolynomial ι ℂ → Prop) :
    Φ R ↔ ∀ c : (Fin N → Option ι) → ℂ, ¬ ((∀ t, eval t R = eval t (map_aeval_eq_zero_of_ker_le c)) ∧ ¬ Φ (map_aeval_eq_zero_of_ker_le c)) := by
  refine ⟨fun p c q => q.2 (MvPolynomial.funext q.1 ▸ p), fun q => ?_⟩
  obtain ⟨c, rfl⟩ := (scaled_aeval_mem_iff_degree R).1 h
  exact by_contra fun n => q c ⟨fun _ => rfl, n⟩

end estimate_le_of_index_le.PolynomialSpecialization

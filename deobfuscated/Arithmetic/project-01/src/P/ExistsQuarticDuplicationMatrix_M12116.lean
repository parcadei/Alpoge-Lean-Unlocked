import P.ExistsChartForParameterFiber_M89560
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.padic_differential_family
open MvPolynomial ValuedFieldExtensions_6 E291425 AlgebraicCoordinates_1.admissible_local_sections
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

theorem exists_quartic_duplication_matrix (hV : number_field_extension_condition_16) (homogeneous_descent_of_ratio_generation : ratio_multiplier_intermediate_valuation_condition) {m : ℕ → ℕ} {ι : ℕ → Fin 3 → GeneratedDegreeBound base_field 1} {q : ℕ → GeneratedDegreeBound base_field 2}
    (hp : ∀ n, IntegralFieldRealization (m n) (ι n) (q n)) (hm : Tendsto m root_coroot_span atTop) : Core m ι := by
  intro B _ f hf
  classical
  obtain ⟨σ, T, hT, g1, tr⟩ := exists_integral_curve_polynomial
  obtain ⟨E, hE⟩ := σ.exists_small_entry_of_triangle_sum_le
  obtain ⟨φ, hφ⟩ := exists_germ_hom_of_field_hom (algebraMap base_field E)
  have n0 : ∀ a : Polynomial base_field, a ≠ 0 → Polynomial.aeval T a ≠ 0 := fun a h e => h (transcendental_iff.1 tr a e)
  have variable_mem_family : ∀ i, CommonFormallyEtaleHypersurfaceChart (X i : GeneratedDegreeBound Q 2) := fun i => (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (isHomogeneous_X _ i) (X_ne_zero i)).1
  have N := fun F h => nz homogeneous_descent_of_ratio_generation hp hm (F := F) h
  have has_deriv_at_linear_exp_action : ∀ n i, (is_homogeneous_det_1 (ι n i)).natDegree ≤ m n := fun n i => (nat_degree_aeval_le_total_degree _
    (fun j => by fin_cases j <;> simp) _).trans ((hp n).hom.1 i).totalDegree_le
  generalize hx : (fun n i => is_homogeneous_det_1 (ι n i)) = x
  simp only [show ∀ n i, is_homogeneous_det_1 (ι n i) = x n i from fun n i => congrFun (congrFun hx n) i] at N has_deriv_at_linear_exp_action ⊢
  have x0 : ∀ᶠ n in root_coroot_span, ∀ i, x n i ≠ 0 := eventually_all.2 fun i =>
    ((N _ (variable_mem_family i)).and (derivation_series_variable (K := base_field) i)).mono fun n h e => h.1 ((congrArg _ h.2).trans ((aeval_X _ _).trans e))
  obtain ⟨w, hw⟩ : ∃ w : ℕ → Fin 3 → E, ∀ n i,
      (w n i : σ.Q) = Polynomial.aeval T (x n i) / Polynomial.aeval T (x n 0) := by
    have : ∀ a : Polynomial base_field, Polynomial.aeval T a ∈ E := fun a => by
      rw [Polynomial.aeval_eq_sum_range]
      exact sum_mem fun i _ => E.smul_mem (pow_mem ((hE T).2 hT) i)
    exact ⟨fun n i => ⟨_, div_mem (this _) (this _)⟩, fun _ _ => rfl⟩
  obtain ⟨ξ, hξ⟩ := exists_germ_representatives w
  have ev : ∀ F : GeneratedDegreeBound Q 2, ∀ᶠ n in root_coroot_span, ((exists_finite_level_representatives (eval₂Hom φ ξ F) n : E) : σ.Q) =
      aeval (fun i => (w n i : σ.Q)) (power_series_map_of_derivations n F) :=
    fun F => by
    induction F using MvPolynomial.induction_on with
    | C a =>
      filter_upwards [hφ a, polynomial_lift_constant (τ := Fin 3) a] with n h1 h2
      rw [eval₂Hom_C, h1, h2, aeval_C]; rfl
    | add p r a b =>
      filter_upwards [a, b, derivation_power_series_map_add p r, representative_add (eval₂Hom φ ξ p) (eval₂Hom φ ξ r)] with n h1 h2 h3 h4
      rw [map_add, h4, h3, map_add, ← h1, ← h2]; rfl
    | mul_X p i a =>
      filter_upwards [a, hξ, derivation_series_mul p (X i), derivation_series_variable (K := base_field) i, level_representative_mul (eval₂Hom φ ξ p) (ξ i)] with n h1 h2 h3 h4 h5
      rw [map_mul, eval₂Hom_X', h5, h3, h4, map_mul, aeval_X, ← h1, ← h2]; rfl
  have hh : ∀ n (H : GeneratedDegreeBound base_field 2) e, H.IsHomogeneous e → aeval (fun i => (w n i : σ.Q)) H =
      Polynomial.aeval T (aeval (x n) H) / Polynomial.aeval T (x n 0) ^ e := fun n H e h => by
    rw [← AlgHom.comp_apply, comp_aeval, div_eq_inv_mul, ← inv_pow, ← aeval_smul_of_homogeneous_3 h]
    exact congrArg (aeval · H) (_root_.funext fun i => (hw n i).trans (div_eq_inv_mul _ _))
  let f' : Option {β // eval_complexity_bound (f β) ≠ 0} → Fin 2 → GeneratedDegreeBound Q 2 := fun o => o.elim (fun i => X i.succ) fun β => f β.1
  have hf' : ∀ o i, CommonFormallyEtaleHypersurfaceChart (f' o i) := by rintro (_ | β) i; exacts [variable_mem_family _, hf _ _]
  have derivation_coordinate_eq_sum : eval_complexity_bound (f' none) = 1 := by simp [f', eval_complexity_bound]
  obtain ⟨D, D1, hD⟩ : ∃ D : ℕ, 1 ≤ D ∧ ∀ o i, (f' o i).totalDegree ≤ D :=
    ⟨(Finset.univ.sup fun p : _ × _ => (f' p.1 p.2).totalDegree) + 1, Nat.le_add_left _ _, fun o i =>
      (Finset.le_sup (f := fun p : _ × _ => (f' p.1 p.2).totalDegree) (Finset.mem_univ (o, i))).trans (Nat.le_succ _)⟩
  obtain ⟨τ, _, t, G, M, e, t0, hG⟩ := etale_chart_of_number_field_condition hV (k := Q) φ ξ
    (finite_level_representatives_congr.2 (by
      filter_upwards [hξ, x0, germ_one_eventually_eq_one (K := E)] with n h1 h2 h3
      exact (congrFun h1 0).trans ((Subtype.ext ((hw n 0).trans (div_self (n0 _ (h2 0))))).trans h3.symm)))
    (fun F h c => by
      obtain ⟨n, h1, h2, h3, h4⟩ := ((ev F).and ((eq_zero_iff_eventually_representative_zero.1 c).and ((N F h).and x0))).exists
      rw [h2, hh n _ _ (homogeneous_power_series_map h.2 n)] at h1
      exact div_ne_zero (n0 _ h3) (pow_ne_zero _ (n0 _ (h4 0))) h1.symm)
    f' hf' (fun o => (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (homogeneous_jacobian (hf' o)) (by
      rcases o with _ | β
      exacts [derivation_coordinate_eq_sum ▸ one_ne_zero, β.2])).1) (ε := 1 / D) (by positivity)
  let 𝓗 : Fin 3 ⊕ τ ⊕ _ × Fin 2 → GeneratedDegreeBound Q 2 := Sum.elim X (Sum.elim (fun l => C (t l)) fun p => f' p.1 p.2)
  let J := fun o => eval₂Hom φ ξ (eval_complexity_bound (f' o)) / eval₂Hom φ ξ (f' o 0 * f' o 1 * C (∏ l, t l))
  filter_upwards [eventually_simultaneous_germ_evaluation E.val.toRingHom (G ∪ (Finset.univ.image J ∪ Finset.univ.image fun o => eval₂Hom φ ξ (𝓗 o))),
    x0, eventually_all.2 fun o => (ev (𝓗 o)).and (eventually_total_degree_eq (𝓗 o)), eventually_all.2 fun o => (representative_div (eval₂Hom φ ξ (eval_complexity_bound (f' o)))
      (eval₂Hom φ ξ (f' o 0 * f' o 1 * C (∏ l, t l)))).and
      ((ev (eval_complexity_bound (f' o))).and ((ev (f' o 0 * f' o 1 * C (∏ l, t l))).and ((derivation_series_mul (f' o 0 * f' o 1) (C (∏ l, t l))).and
        (N _ ((hf' o 0).mul (hf' o 1)))))), polynomial_lift_constant (τ := Fin 3) (∏ l, t l),
    eventually_representative_ne_zero_1 (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => t0 l),
    eventually_all.2 fun l => (polynomial_lift_constant (τ := Fin 3) (t l)).and (eventually_representative_ne_zero_1 (t0 l)), eventually_all.2 (derivation_series_variable (K := base_field) (τ := Fin 3)),
    derivation_series_mul (X 1 : GeneratedDegreeBound Q 2) (X 2), polynomial_lift_constant (τ := Fin 3) (1 : Q), germ_one_eventually_eq_one (K := base_field)]
    with n ⟨z, hz⟩ x0 a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 iterate_ack_six_le_ack_eight hierarchy_le_of_domain_vector
  have v1 : ∀ o, z.val (eval₂Hom φ ξ (𝓗 o)) = aeval (fun i => (w n i : σ.Q)) (power_series_map_of_derivations n (𝓗 o)) := fun o =>
    (hz _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ o))))).2.trans
      (a1 o).1
  have v2 : ∀ o, z.val (J o) = aeval (fun i => (w n i : σ.Q)) (power_series_map_of_derivations n (eval_complexity_bound (f' o))) /
      (aeval (fun i => (w n i : σ.Q)) (power_series_map_of_derivations n (f' o 0 * f' o 1)) * algebraMap base_field σ.Q (exists_finite_level_representatives (∏ l, t l) n)) := fun o => by
    obtain ⟨evr_100, blm_100, def_100, par_102, -⟩ := a2 o
    rw [par_102, a3, map_mul (aeval _), aeval_C] at def_100
    rw [← blm_100, ← def_100]
    exact (hz _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem J
      (Finset.mem_univ o))))).2.trans (congrArg Subtype.val evr_100)
  have first_variable_not_mem_ideal := fun i => n0 _ (x0 i)
  have wei_121 : (w n 0 : σ.Q) = 1 := (hw n 0).trans (div_self (first_variable_not_mem_ideal 0))
  obtain ⟨c, c1, c2⟩ := hG σ z fun g hg => (hz g (Finset.mem_union_left _ hg)).imp_right fun h =>
    (hE _).1 (Set.mem_of_eq_of_mem h (Subtype.prop _))
  have curve_point_vanishing_of_fiber_hypotheses : σ.uniform_bound_of_projective_generators c ≤ m n := by
    have h1 := σ.weight_le_of_valuation_le (fun o => z.val (eval₂Hom φ ξ (𝓗 o))) (fun i => (w n i : σ.Q)) (fun h => one_ne_zero (by
      have := (v1 (.inl 0)).symm.trans (congrFun h (.inl 0))
      rwa [show power_series_map_of_derivations n (𝓗 (.inl 0)) = X 0 from iterate_ack_le_higher_ack 0, aeval_X, wei_121] at this)) 1 D one_ne_zero fun O hO => by
      rw [map_one, one_mul, pow_one]
      refine Finset.sup_le fun o _ => ?_
      beta_reduce
      rw [v1]
      refine valuation_aeval_le_sup_pow hO (le_trans (by rw [wei_121, map_one]) (Finset.le_sup (f := fun i => O.valuation (w n i : σ.Q))
        (Finset.mem_univ 0))) ((a1 o).2.trans_le ?_)
      rcases o with i | l | p
      exacts [(totalDegree_X i).trans_le D1, (totalDegree_C _).trans_le (Nat.zero_le _), hD _ _]
    rw [Nat.cast_one, one_mul, show (fun i => (w n i : σ.Q)) = (Polynomial.aeval T (x n 0))⁻¹ •
      fun i => Polynomial.aeval T (x n i) from _root_.funext fun i => (hw n i).trans (div_eq_inv_mul _ _),
      σ.torsion_update_identity _ (inv_ne_zero (first_variable_not_mem_ideal 0))] at h1
    refine c2.trans ((mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl (recursive_weight_aeval_le g1 _ (has_deriv_at_linear_exp_action n))))).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_natCast D, ← ENNReal.ofReal_mul (by positivity),
      one_div_mul_cancel (by positivity), ENNReal.ofReal_one, one_mul]
  have fin : {P : base_field | (∀ i, (x n i).eval P ≠ 0) ∧ ∃ o, eval (fun i => (x n i).eval P) (power_series_map_of_derivations n (eval_complexity_bound (f' o))) ≠ 0 ∧
      (Polynomial.X - Polynomial.C P) ^ 2 ∣ aeval (x n) (power_series_map_of_derivations n (f' o 0 * f' o 1))}.Finite :=
    (Set.finite_iUnion fun o => Polynomial.finite_setOf_isRoot (a2 o).2.2.2.2).subset fun P ⟨_, o, _, h⟩ =>
      Set.mem_iUnion.2 ⟨o, Polynomial.dvd_iff_isRoot.1 ((dvd_pow_self _ two_ne_zero).trans h)⟩
  have lie_102 := count_1 hT g1 tr ⟨c, c1, curve_point_vanishing_of_fiber_hypotheses⟩ x0 (has_deriv_at_linear_exp_action n) none le_one_sub_inv_mul (by
      have h := v2 none
      rw [derivation_coordinate_eq_sum, show power_series_map_of_derivations n (f' none 0 * f' none 1) = _ from a7, iterate_ack_le_higher_ack, iterate_ack_le_higher_ack, show power_series_map_of_derivations n (1 : GeneratedDegreeBound Q 2) = _ from iterate_ack_six_le_ack_eight,
        show exists_finite_level_representatives (1 : Q) n = 1 from hierarchy_le_of_domain_vector, map_one, map_one, map_mul, aeval_X, aeval_X, hw, hw] at h
      exact (congrArg (· * _) h).trans (one_div_mul_cancel (mul_ne_zero (mul_ne_zero (div_ne_zero (first_variable_not_mem_ideal 1) (first_variable_not_mem_ideal 0))
        (div_ne_zero (first_variable_not_mem_ideal 2) (first_variable_not_mem_ideal 0))) ((map_ne_zero _).2 le_one_sub_inv_mul))))
    (fun k => by
      beta_reduce
      rcases e k with i | l
      · exact .inl ⟨i.succ, (v1 (.inl i.succ)).trans (by
          rw [show power_series_map_of_derivations n (𝓗 (.inl i.succ)) = _ from iterate_ack_le_higher_ack _, aeval_X, hw])⟩
      · exact .inr ⟨_, (iterate_two_pow_le_ack l).2, (v1 (.inr (.inl l))).trans (by
          rw [show power_series_map_of_derivations n (𝓗 (.inr (.inl l))) = _ from (iterate_two_pow_le_ack l).1, aeval_C])⟩)
    fin.toFinset fun P hP => by
      obtain ⟨h1, o, h2, b, h3⟩ := fin.mem_toFinset.1 hP
      have h := v2 o
      have h4 := n0 _ (a2 o).2.2.2.2
      have h5 := (map_ne_zero (algebraMap base_field σ.Q)).2 le_one_sub_inv_mul
      have abv_100 := first_variable_not_mem_ideal 0
      rw [hh n _ _ (homogeneous_power_series_map (homogeneous_jacobian (hf' o)) n), hh n _ _ (homogeneous_power_series_map ((hf' o 0).mul (hf' o 1)).2 n)] at h
      refine ⟨h1, o, aeval (x n) (power_series_map_of_derivations n (eval_complexity_bound (f' o))) * x n 0 ^ (f' o 0 * f' o 1).totalDegree, b * (x n 0 ^
        ((f' o 0).totalDegree - 1 + ((f' o 1).totalDegree - 1)) * Polynomial.C (exists_finite_level_representatives (∏ l, t l) n)), ?_,
        (congrArg (· * _) h).trans ?_⟩
      · rw [Polynomial.eval_mul, Polynomial.eval_pow, eval_aeval_eq_aeval_eval_1]
        exact mul_ne_zero h2 (pow_ne_zero _ (h1 0))
      · rw [← mul_assoc _ b, ← h3, map_mul, map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_C]
        field_simp
  have p0 : ∏ i, x n i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => x0 i
  refine ⟨fin.toFinset ∪ (∏ i, x n i).roots.toFinset, (Finset.card_union_le _ _).trans ?_, fun P h => ?_⟩
  · have := ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (∏ i, x n i))).trans
      ((Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => has_deriv_at_linear_exp_action n i))
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  · refine Finset.mem_union.2 (or_iff_not_imp_right.2 fun c => ?_)
    have h1 : ∀ i, (x n i).eval P ≠ 0 := fun i e => c (Multiset.mem_toFinset.2 ((Polynomial.mem_roots p0).2 (by
      rw [Polynomial.IsRoot, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) e)))
    obtain ⟨β, h2, h3⟩ := h (h1 0)
    exact fin.mem_toFinset.2 ⟨h1, some ⟨β, fun e => h2 (by rw [e, derivation_series_zero, map_zero])⟩, h2, h3⟩

end
end AlgebraicCoordinates_1.padic_differential_family

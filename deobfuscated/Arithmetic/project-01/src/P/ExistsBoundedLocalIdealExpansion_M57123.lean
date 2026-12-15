import P.ExistsIntegralLiftOfInteger_M40516

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.F.AnalyticNeighborhoods

noncomputable section

open Filter Topology

abbrev sub_mem_iff_valuation_lt (r p N : ℕ) : Type := (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)

lemma complex_linear_map_regularity {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E →ₗ[ℂ] F) (x : E) :
    AnalyticAt ℂ f x := by
  have := (LinearMap.toContinuousLinearMap f).analyticAt x
  simpa using this

lemma linear_equiv_analytic_at {N : ℕ} (B : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (x : Fin N → ℂ) :
    AnalyticAt ℂ (fun t => B t) x := by
  simpa using complex_linear_map_regularity B.toLinearMap x

lemma analytic_at_coordinate_2 {ι : Type} [Fintype ι] (o : ι) (x : ι → ℂ) :
    AnalyticAt ℂ (fun v : ι → ℂ => v o) x :=
  (analyticAt_pi_iff (f := fun (i : ι) (v : ι → ℂ) => v i) (e := x)).mp analyticAt_id o

lemma analytic_coordinate_composition_1 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : Fin N) (x : sub_mem_iff_valuation_lt r p N) :
    AnalyticAt ℂ (fun w : sub_mem_iff_valuation_lt r p N => A w.2.2 i) x := by
  have h1 : AnalyticAt ℂ (fun w : sub_mem_iff_valuation_lt r p N => w.2.2) x := analyticAt_snd.comp analyticAt_snd
  exact (analytic_at_coordinate_2 i _).comp ((linear_equiv_analytic_at A _).comp h1)

lemma specialization_zero_eq_self {N : ℕ} (t : Fin N → ℂ) : exists_zero_free_specialization_1 0 t = t := by
  funext i
  simp [exists_zero_free_specialization_1]

abbrev analytic_parameter_space_1 (r p N k : ℕ) : Type := Fin r ⊕ Fin p ⊕ {i : Fin N // k < (i : ℕ)}

def analytic_parameter_coordinate {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N) (w : sub_mem_iff_valuation_lt r p N) :
    Option (analytic_parameter_space_1 r p N k) → ℂ :=
  fun o => o.elim (A w.2.2 ⟨k, hk⟩) (Sum.elim w.1 (Sum.elim w.2.1 (fun i => A w.2.2 i.1)))

def analytic_parameter_specialization {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (v : Option (analytic_parameter_space_1 r p N k) → ℂ) :
    sub_mem_iff_valuation_lt r p N :=
  (fun a => v (some (Sum.inl a)), fun b => v (some (Sum.inr (Sum.inl b))),
    A.symm (fun i => if (i : ℕ) = k then v none else
      if h : k < (i : ℕ) then v (some (Sum.inr (Sum.inr ⟨i, h⟩))) else 0))

lemma transformed_coordinate_none {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (w : sub_mem_iff_valuation_lt r p N) : analytic_parameter_coordinate A k hk w none = A w.2.2 ⟨k, hk⟩ := rfl

lemma transformed_specialization_eq_tuple {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (w : sub_mem_iff_valuation_lt r p N) : analytic_parameter_specialization A k (analytic_parameter_coordinate A k hk w) = (w.1, w.2.1, A.symm (exists_zero_free_specialization_1 k (A w.2.2))) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = A.symm _
  congr 1
  funext i
  simp only [analytic_parameter_coordinate, exists_zero_free_specialization_1, Option.elim]
  by_cases h1 : (i : ℕ) = k
  · have hi : i = ⟨k, hk⟩ := Fin.ext h1
    subst hi
    simp
  · by_cases h3 : k < (i : ℕ)
    · simp [h1, h3, show ¬ (i : ℕ) < k by omega]
    · simp [h1, h3, show (i : ℕ) < k by omega]

lemma transformed_line_coordinate {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (u : ℂ) :
    analytic_parameter_specialization (r := r) (p := p) A k (fun o => o.elim u fun _ => 0) =
      ((0 : Fin r → ℂ), (0 : Fin p → ℂ), u • A.symm (period_pairing_sequence N k)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = u • A.symm (period_pairing_sequence N k)
  rw [← map_smul]
  congr 1
  funext i
  by_cases h1 : (i : ℕ) = k
  · simp [h1, period_pairing_sequence]
  · by_cases h3 : k < (i : ℕ) <;> simp [h1, h3, period_pairing_sequence]

lemma auxiliary_coordinate_at_zero {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N) :
    analytic_parameter_coordinate A k hk (0 : sub_mem_iff_valuation_lt r p N) = 0 := by
  funext o
  rcases o with _ | (a | b | i) <;> simp [analytic_parameter_coordinate]

lemma parameter_transform_identity {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) :
    analytic_parameter_specialization (r := r) (p := p) A k 0 = 0 := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = 0
  convert map_zero A.symm using 2
  funext i
  simp

lemma auxiliary_coordinate_analytic {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (x : sub_mem_iff_valuation_lt r p N) : AnalyticAt ℂ (analytic_parameter_coordinate A k hk) x := by
  show AnalyticAt ℂ (fun w => fun o => analytic_parameter_coordinate A k hk w o) x
  refine AnalyticAt.pi (f := fun o w => analytic_parameter_coordinate A k hk w o) fun o => ?_
  rcases o with _ | (a | b | i)
  · show AnalyticAt ℂ (fun w : sub_mem_iff_valuation_lt r p N => A w.2.2 ⟨k, hk⟩) x
    exact analytic_coordinate_composition_1 A _ x
  · show AnalyticAt ℂ (fun w : sub_mem_iff_valuation_lt r p N => w.1 a) x
    exact (analytic_at_coordinate_2 a _).comp analyticAt_fst
  · show AnalyticAt ℂ (fun w : sub_mem_iff_valuation_lt r p N => w.2.1 b) x
    exact (analytic_at_coordinate_2 b _).comp (analyticAt_fst.comp analyticAt_snd)
  · show AnalyticAt ℂ (fun w : sub_mem_iff_valuation_lt r p N => A w.2.2 i.1) x
    exact analytic_coordinate_composition_1 A _ x

lemma parameter_transform_analytic_at {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ)
    (v0 : Option (analytic_parameter_space_1 r p N k) → ℂ) :
    AnalyticAt ℂ (fun v => analytic_parameter_specialization (r := r) (p := p) A k v) v0 := by
  simp only [analytic_parameter_specialization]
  refine AnalyticAt.prod ?_ (AnalyticAt.prod ?_ ?_)
  · exact AnalyticAt.pi fun a => analytic_at_coordinate_2 _ _
  · exact AnalyticAt.pi fun b => analytic_at_coordinate_2 _ _
  · refine (linear_equiv_analytic_at A.symm _).comp (AnalyticAt.pi fun i => ?_)
    by_cases h1 : (i : ℕ) = k
    · simp only [if_pos h1]
      exact analytic_at_coordinate_2 _ _
    · simp only [if_neg h1]
      by_cases h3 : k < (i : ℕ)
      · simp only [dif_pos h3]
        exact analytic_at_coordinate_2 _ _
      · simp only [dif_neg h3]
        exact analyticAt_const

lemma analytic_specialization_of_nonvanishing_line (hW : analytic_division_with_remainder) {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (P : sub_mem_iff_valuation_lt r p N → ℂ) (hP : AnalyticAt ℂ P 0) (h_loc_13041 : linear_transform_condition A k P)
    (h_loc_17868 : ¬ ((fun u : ℂ => P (0, 0, u • A.symm (period_pairing_sequence N k))) =ᶠ[𝓝 0] fun _ => 0)) :
    ∃ μ : ℕ, ∀ g : sub_mem_iff_valuation_lt r p N → ℂ, AnalyticAt ℂ g 0 → linear_transform_condition A k g →
      ∃ (h : sub_mem_iff_valuation_lt r p N → ℂ) (R : Fin μ → sub_mem_iff_valuation_lt r p N → ℂ), AnalyticAt ℂ h 0 ∧
        (∀ i, AnalyticAt ℂ (R i) 0 ∧ linear_transform_condition A (k + 1) (R i)) ∧
        g =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, R i w * (A w.2.2 ⟨k, hk⟩) ^ (i : ℕ) := by
  have h_loc_11950 : analyticOrderAt
      (fun u : ℂ => (P ∘ analytic_parameter_specialization A k) (fun o : Option (analytic_parameter_space_1 r p N k) => o.elim u fun _ => 0)) 0 ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    intro h
    apply h_loc_17868
    filter_upwards [h] with u hu
    simpa [transformed_line_coordinate] using hu
  obtain ⟨μ, hμ⟩ := ENat.ne_top_iff_exists.mp h_loc_11950
  refine ⟨μ, fun g hg hgd => ?_⟩
  have h_analytic_34 : AnalyticAt ℂ (P ∘ analytic_parameter_specialization A k) 0 := hP.comp_of_eq (parameter_transform_analytic_at A k 0) (parameter_transform_identity A k)
  have h_loc_21574 : AnalyticAt ℂ (g ∘ analytic_parameter_specialization A k) 0 := hg.comp_of_eq (parameter_transform_analytic_at A k 0) (parameter_transform_identity A k)
  obtain ⟨h, R, hh, hR, heq⟩ := hW (analytic_parameter_space_1 r p N k) (P ∘ analytic_parameter_specialization A k) μ h_analytic_34 hμ.symm (g ∘ analytic_parameter_specialization A k) h_loc_21574
  have pol_110 : Tendsto (analytic_parameter_coordinate A k hk) (𝓝 (0 : sub_mem_iff_valuation_lt r p N)) (𝓝 0) := by
    have := (auxiliary_coordinate_analytic A k hk (0 : sub_mem_iff_valuation_lt r p N)).continuousAt.tendsto
    rwa [auxiliary_coordinate_at_zero] at this
  have heq1 := heq.comp_tendsto pol_110
  have hs : AnalyticAt ℂ (fun w : sub_mem_iff_valuation_lt r p N => fun y => analytic_parameter_coordinate A k hk w (some y)) 0 :=
    AnalyticAt.pi fun y => (analytic_at_coordinate_2 (some y) _).comp (auxiliary_coordinate_analytic A k hk 0)
  refine ⟨h ∘ analytic_parameter_coordinate A k hk, fun i w => R i (fun y => analytic_parameter_coordinate A k hk w (some y)),
    hh.comp_of_eq (auxiliary_coordinate_analytic A k hk 0) (auxiliary_coordinate_at_zero A k hk), fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (hR i).comp_of_eq hs (by funext y; simp [auxiliary_coordinate_at_zero])
  · refine Filter.Eventually.of_forall fun w => ?_
    show R i (fun y => analytic_parameter_coordinate A k hk w (some y)) =
      R i (fun y => analytic_parameter_coordinate A k hk (w.1, w.2.1, A.symm (exists_zero_free_specialization_1 (k + 1) (A w.2.2))) (some y))
    congr 1
    funext y
    rcases y with a | b | ⟨j, hj⟩
    · rfl
    · rfl
    · show A w.2.2 j = A (A.symm (exists_zero_free_specialization_1 (k + 1) (A w.2.2))) j
      rw [LinearEquiv.apply_symm_apply]
      simp only [exists_zero_free_specialization_1]
      rw [if_neg (by omega)]
  · filter_upwards [heq1, hgd, h_loc_13041] with w h1 h2 h3
    simp only [Function.comp_apply, transformed_specialization_eq_tuple, transformed_coordinate_none] at h1
    rw [h2, h1, ← h3]
    rfl

def witt_coefficient_condition {r p N s : ℕ} (P : Fin s → sub_mem_iff_valuation_lt r p N → ℂ) (g : sub_mem_iff_valuation_lt r p N → ℂ) : Prop :=
  ∃ H : Fin s → sub_mem_iff_valuation_lt r p N → ℂ, (∀ j, AnalyticAt ℂ (H j) 0) ∧
    g =ᶠ[𝓝 0] fun w => ∑ j, H j w * P j w

lemma witt_coefficient_condition.congr {r p N s : ℕ} {P : Fin s → sub_mem_iff_valuation_lt r p N → ℂ} {g g' : sub_mem_iff_valuation_lt r p N → ℂ}
    (h : witt_coefficient_condition P g) (e : g =ᶠ[𝓝 0] g') : witt_coefficient_condition P g' := by
  obtain ⟨H, hH, hg⟩ := h
  exact ⟨H, hH, e.symm.trans hg⟩

lemma witt_coefficient_condition.exists_bounded_local_ideal_expansion {r p N s : ℕ} {P : Fin s → sub_mem_iff_valuation_lt r p N → ℂ} : witt_coefficient_condition P (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ => analyticAt_const, Filter.Eventually.of_forall fun w => by simp⟩

lemma witt_coefficient_condition.add {r p N s : ℕ} {P : Fin s → sub_mem_iff_valuation_lt r p N → ℂ} {g1 g2 : sub_mem_iff_valuation_lt r p N → ℂ}
    (h1 : witt_coefficient_condition P g1) (h2 : witt_coefficient_condition P g2) : witt_coefficient_condition P (fun w => g1 w + g2 w) := by
  obtain ⟨H1, hle_101, e1⟩ := h1
  obtain ⟨H2, hle_122, e2⟩ := h2
  refine ⟨fun j w => H1 j w + H2 j w, fun j => (hle_101 j).fun_add (hle_122 j), ?_⟩
  filter_upwards [e1, e2] with w a b
  rw [a, b, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma witt_coefficient_condition.height_one_mul_of_valuation_le_one {r p N s : ℕ} {P : Fin s → sub_mem_iff_valuation_lt r p N → ℂ} {a g : sub_mem_iff_valuation_lt r p N → ℂ}
    (ha : AnalyticAt ℂ a 0) (h : witt_coefficient_condition P g) : witt_coefficient_condition P (fun w => a w * g w) := by
  obtain ⟨H, hH, e⟩ := h
  refine ⟨fun j w => a w * H j w, fun j => ha.fun_mul (hH j), ?_⟩
  filter_upwards [e] with w hw
  rw [hw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma witt_coefficient_condition.gen {r p N s : ℕ} (P : Fin s → sub_mem_iff_valuation_lt r p N → ℂ) (eventually_eq_of_equal_invariants : Fin s) : witt_coefficient_condition P (P eventually_eq_of_equal_invariants) :=
  ⟨fun j _ => if j = eventually_eq_of_equal_invariants then 1 else 0, fun _ => analyticAt_const,
    Filter.Eventually.of_forall fun w => by simp⟩

lemma witt_coefficient_condition.pol_100 {r p N s : ℕ} {P : Fin s → sub_mem_iff_valuation_lt r p N → ℂ} {ι : Type} [Fintype ι]
    (g : ι → sub_mem_iff_valuation_lt r p N → ℂ) (h : ∀ i, witt_coefficient_condition P (g i)) : witt_coefficient_condition P (fun w => ∑ i, g i w) := by
  classical
  have key : ∀ t : Finset ι, witt_coefficient_condition P (fun w => ∑ i ∈ t, g i w) := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · simpa using (witt_coefficient_condition.exists_bounded_local_ideal_expansion : witt_coefficient_condition P (fun _ => 0))
    · intro a t ha ih
      simpa [Finset.sum_insert ha] using (h a).add ih
  exact key Finset.univ

lemma exists_analytic_family (hW : analytic_division_with_remainder) {r p N s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → sub_mem_iff_valuation_lt r p N → ℂ) (hT : linear_coordinate_polynomial_condition A P) :
    ∀ k, k ≤ s → ∃ (ι : Type) (_ : Fintype ι) (M : ι → sub_mem_iff_valuation_lt r p N → ℂ),
      (∀ γ, AnalyticAt ℂ (M γ) 0) ∧
      ∀ Φ : sub_mem_iff_valuation_lt r p N → ℂ, AnalyticAt ℂ Φ 0 → ∃ φ : ι → sub_mem_iff_valuation_lt r p N → ℂ,
        (∀ γ, AnalyticAt ℂ (φ γ) 0 ∧ linear_transform_condition A k (φ γ)) ∧
        witt_coefficient_condition P (fun w => Φ w - ∑ γ, φ γ w * M γ w) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Unit, inferInstance, fun _ _ => 1, fun _ => analyticAt_const,
      fun Φ hΦ => ⟨fun _ => Φ, fun _ => ⟨hΦ, ?_⟩, ?_⟩⟩
    · exact Filter.Eventually.of_forall fun w => by simp [specialization_zero_eq_self]
    · exact witt_coefficient_condition.exists_bounded_local_ideal_expansion.congr (Filter.Eventually.of_forall fun w => by simp)
  | succ k ih =>
    intro galois_compatibility_of_surjective_hom
    have h_lt_496 : k < s := by omega
    have h_loc_21313 : k < N := by have := hT.1; omega
    obtain ⟨ι, hι, M, hM, commuting_matrix_polynomial_relation⟩ := ih (by omega)
    obtain ⟨μ, hμ⟩ := analytic_specialization_of_nonvanishing_line hW A k h_loc_21313 (P ⟨k, h_lt_496⟩) (hT.2 ⟨k, h_lt_496⟩).1
      (hT.2 ⟨k, h_lt_496⟩).2.1 (hT.2 ⟨k, h_lt_496⟩).2.2
    refine ⟨ι × Fin μ, inferInstance, fun q w => M q.1 w * (A w.2.2 ⟨k, h_loc_21313⟩) ^ (q.2 : ℕ),
      fun q => (hM q.1).fun_mul ((analytic_coordinate_composition_1 A _ 0).fun_pow _), fun Φ hΦ => ?_⟩
    obtain ⟨φ, hφ, hI⟩ := commuting_matrix_polynomial_relation Φ hΦ
    choose hq R h_loc_12789 hR heq using fun γ => hμ (φ γ) (hφ γ).1 (hφ γ).2
    refine ⟨fun q => R q.1 q.2, fun q => hR q.1 q.2, ?_⟩
    have hI2 : witt_coefficient_condition P (fun w => ∑ γ, M γ w *
        (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, h_loc_21313⟩) ^ (i : ℕ))) := by
      refine witt_coefficient_condition.pol_100 _ fun γ => witt_coefficient_condition.height_one_mul_of_valuation_le_one (hM γ) ?_
      refine (witt_coefficient_condition.height_one_mul_of_valuation_le_one (h_loc_12789 γ) (witt_coefficient_condition.gen P ⟨k, h_lt_496⟩)).congr ?_
      filter_upwards [heq γ] with w hw
      rw [hw]
      ring
    have key : ∀ w, (Φ w - ∑ γ, φ γ w * M γ w) + ∑ γ, M γ w *
        (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, h_loc_21313⟩) ^ (i : ℕ)) =
        Φ w - ∑ q : ι × Fin μ, R q.1 q.2 w * (M q.1 w * (A w.2.2 ⟨k, h_loc_21313⟩) ^ (q.2 : ℕ)) := by
      intro w
      rw [Fintype.sum_prod_type]
      have e : ∀ γ, M γ w * (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, h_loc_21313⟩) ^ (i : ℕ)) =
          φ γ w * M γ w - ∑ i, R γ i w * (M γ w * (A w.2.2 ⟨k, h_loc_21313⟩) ^ (i : ℕ)) := by
        intro γ
        rw [mul_sub, Finset.mul_sum]
        exact congrArg₂ (· - ·) (mul_comm _ _) (Finset.sum_congr rfl fun _ _ => by ring)
      rw [Finset.sum_congr rfl fun γ _ => e γ, Finset.sum_sub_distrib]
      ring
    exact (hI.add hI2).congr (Filter.Eventually.of_forall fun w => key w)

theorem analytic_condition_of_finite_family (hW : analytic_division_with_remainder) : analytic_decomposition_mod_polynomials := by
  intro r p N s A P hT
  obtain ⟨ι, hι, M, hM, commuting_matrix_polynomial_relation⟩ := exists_analytic_family hW A P hT s le_rfl
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => M (e.symm i), fun i => hM _, fun Φ hΦ => ?_⟩
  obtain ⟨φ, hφ, H, hH, hI⟩ := commuting_matrix_polynomial_relation Φ hΦ
  refine ⟨fun i => φ (e.symm i), H, fun i => hφ _, hH, ?_⟩
  filter_upwards [hI] with w hw
  show Φ w = ∑ i, φ (e.symm i) w * M (e.symm i) w + ∑ j, H j w * P j w
  have hs : ∑ i, φ (e.symm i) w * M (e.symm i) w = ∑ γ, φ γ w * M γ w :=
    Equiv.sum_comp e.symm (fun γ => φ γ w * M γ w)
  rw [hs]
  linear_combination hw

lemma analytic_at_polynomial_eval_1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    (q : MvPolynomial σ ℤ) (F : σ → E → ℂ) (x : E) (hF : ∀ i, AnalyticAt ℂ (F i) x) :
    AnalyticAt ℂ (fun w => MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => F i w) q) x := by
  induction q using MvPolynomial.induction_on
  next a =>
    show AnalyticAt ℂ (fun w => MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => F i w)
      (MvPolynomial.C a)) x
    simp only [MvPolynomial.eval₂_C]
    exact analyticAt_const
  next a b ha hb =>
    simpa using ha.fun_add hb
  next a i ha =>
    simpa using ha.fun_mul (hF i)

lemma analytic_at_charpoly_coeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (F : Fin n → Fin n → E → ℂ) (x : E) (hF : ∀ a b, AnalyticAt ℂ (F a b) x) (i : ℕ) :
    AnalyticAt ℂ (fun w => (Matrix.of fun a b => F a b w).charpoly.coeff i) x := by
  have key : ∀ w, (Matrix.of fun a b => F a b w).charpoly.coeff i =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun norm_bound_operator_action : Fin n × Fin n => F norm_bound_operator_action.1 norm_bound_operator_action.2 w)
        ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) := fun w =>
    (Matrix.charpoly.univ_coeff_eval₂Hom (Fin n) (Int.castRingHom ℂ)
      (fun norm_bound_operator_action : Fin n × Fin n => F norm_bound_operator_action.1 norm_bound_operator_action.2 w) i).symm
  have h_loc_24996 : (fun w => (Matrix.of fun a b => F a b w).charpoly.coeff i) = fun w =>
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun norm_bound_operator_action : Fin n × Fin n => F norm_bound_operator_action.1 norm_bound_operator_action.2 w)
        ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) := funext key
  rw [h_loc_24996]
  exact analytic_at_polynomial_eval_1 ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) (fun norm_bound_operator_action w => F norm_bound_operator_action.1 norm_bound_operator_action.2 w) x
    (fun norm_bound_operator_action => hF norm_bound_operator_action.1 norm_bound_operator_action.2)

open Matrix in
theorem analytic_coordinate_reduction (h4 : analytic_decomposition_mod_polynomials) : analytic_elimination_condition_2 := by
  intro r p N s A P hT Φ hΦ
  obtain ⟨n, M, hM, commuting_matrix_polynomial_relation⟩ := h4 r p N s A P hT
  obtain ⟨ψ, H0, -, -, h1⟩ := commuting_matrix_polynomial_relation (fun _ => 1) analyticAt_const
  choose φ H hφ hH h_le_2486 using fun γ => commuting_matrix_polynomial_relation (fun w => Φ w * M γ w) (hΦ.fun_mul (hM γ))
  refine ⟨n, fun i w => (Matrix.of fun a b => φ a b w).charpoly.coeff (i : ℕ),
    fun i => ⟨analytic_at_charpoly_coeff φ 0 (fun a b => (hφ a b).1) i, ?_⟩, ?_⟩
  · have szp_100 : ∀ᶠ w in 𝓝 (0 : sub_mem_iff_valuation_lt r p N), ∀ a b,
        φ a b w = φ a b (w.1, w.2.1, A.symm (exists_zero_free_specialization_1 s (A w.2.2))) :=
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => (hφ a b).2
    exact szp_100.mono fun w hw => by simp only [hw]
  · filter_upwards [h1, Filter.eventually_all.mpr h_le_2486] with w hw1 h_mem_1975 hP
    set B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => φ a b w with hB
    have hK : (Matrix.scalar (Fin n) (Φ w) - B) *ᵥ (fun γ => M γ w) = 0 := by
      funext γ
      have e1 : (Matrix.scalar (Fin n) (Φ w) *ᵥ (fun γ => M γ w)) γ = Φ w * M γ w := by
        simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
      have e2 : (B *ᵥ fun γ => M γ w) γ = ∑ γ', φ γ γ' w * M γ' w := by
        simp [hB, Matrix.mulVec, dotProduct]
      rw [Matrix.sub_mulVec, Pi.sub_apply, e1, e2, h_mem_1975 γ]
      simp [hP]
    have dif_105 : (Matrix.scalar (Fin n) (Φ w) - B).det = 0 := by
      by_contra hd
      have hz := Matrix.eq_zero_of_mulVec_eq_zero hd hK
      have hz' : ∀ γ, M γ w = 0 := fun γ => congrFun hz γ
      simp [hz', hP] at hw1
    have exi_115 : B.charpoly.eval (Φ w) = 0 := by
      rw [Matrix.eval_charpoly]
      exact dif_105
    have hn : B.charpoly.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hc1 : B.charpoly.coeff n = 1 := by
      have := (Matrix.charpoly_monic B).coeff_natDegree
      rwa [hn] at this
    rw [Polynomial.eval_eq_sum_range, hn, Finset.sum_range_succ, hc1, one_mul] at exi_115
    have hs : ∑ i : Fin n, B.charpoly.coeff (i : ℕ) * Φ w ^ (i : ℕ) =
        ∑ i ∈ Finset.range n, B.charpoly.coeff i * Φ w ^ i :=
      Fin.sum_univ_eq_sum_range (fun i => B.charpoly.coeff i * Φ w ^ i) n
    show Φ w ^ n + ∑ i : Fin n, B.charpoly.coeff (i : ℕ) * Φ w ^ (i : ℕ) = 0
    rw [hs, add_comm]
    exact exi_115

theorem analytic_coordinates_of_finite_family (hW : analytic_division_with_remainder) : analytic_elimination_condition_2 := analytic_coordinate_reduction (analytic_condition_of_finite_family hW)

end

end AnalyticFieldExtensions_1.F.AnalyticNeighborhoods

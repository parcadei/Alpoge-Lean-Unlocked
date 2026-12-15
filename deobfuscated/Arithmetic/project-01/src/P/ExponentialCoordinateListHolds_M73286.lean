import Mathlib
import P.AffineRelationSystem_M11457

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.AnalyticFamilies.AnalyticExtensions_1

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F AnalyticFieldExtensions_1.AnalyticFamilies

theorem eval_eq_of_eq_on_vars {σ : Type} {P : MvPolynomial σ ℂ} {a b : σ → ℂ}
    (h : ∀ i ∈ P.vars, a i = b i) : MvPolynomial.eval a P = MvPolynomial.eval b P := by
  show MvPolynomial.eval₂ (RingHom.id ℂ) a P = MvPolynomial.eval₂ (RingHom.id ℂ) b P
  apply MvPolynomial.eval₂_congr
  intro i c hi hc
  exact h i ((MvPolynomial.mem_vars_iff_mem_support i).2 ⟨c, MvPolynomial.mem_support_iff.2 hc, hi⟩)

theorem eventually_eq_of_finite_range {φ : ℂ → ℂ} (hφ : ContinuousAt φ 0) {R : Set ℂ} (hR : R.Finite)
    (h : ∀ᶠ u in 𝓝 (0 : ℂ), φ u ∈ R) : ∀ᶠ u in 𝓝 (0 : ℂ), φ u = φ 0 := by
  have hc : IsClosed (R \ {φ 0}) := (hR.subset Set.sdiff_subset).isClosed
  have ho : (R \ {φ 0})ᶜ ∈ 𝓝 (φ 0) := hc.isOpen_compl.mem_nhds (by simp)
  filter_upwards [h, hφ.preimage_mem_nhds ho] with u h1 h2
  by_contra eva_108
  exact h2 ⟨h1, eva_108⟩

theorem coeff_specialize_degree_of {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) (c : ι → ℂ)
    (P : MvPolynomial ι ℂ) :
    (MvPolynomial.aeval (fun e => if e = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c e)) P).coeff (P.degreeOf j) = MvPolynomial.eval c (coordinate_derivative_1 j P) := by
  have e1 : MvPolynomial.aeval (fun e => if e = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c e)) P = ∑ μ ∈ P.support, MvPolynomial.aeval (fun e => if e = j then
        (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e)) (MvPolynomial.monomial μ (P.coeff μ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [e1, Polynomial.finsetSum_coeff]
  unfold coordinate_derivative_1
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have h1 : ∏ i ∈ Finset.univ.erase j, (if i = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c i)) ^ μ i = Polynomial.C (∏ i ∈ Finset.univ.erase j, c i ^ μ i) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [if_neg (Finset.ne_of_mem_erase hi), map_pow]
  have h2 : ∏ i ∈ Finset.univ.erase j, c i ^ (Finsupp.update μ j 0) i =
      ∏ i ∈ Finset.univ.erase j, c i ^ μ i :=
    Finset.prod_congr rfl fun i hi => by rw [Finsupp.update_apply, if_neg (Finset.ne_of_mem_erase hi)]
  rw [h1, h2, if_pos rfl, Finsupp.update_apply, if_pos rfl, pow_zero, one_mul,
    Polynomial.algebraMap_eq, mul_left_comm, ← Polynomial.C_mul, mul_comm,
    Polynomial.coeff_C_mul_X_pow]
  by_cases h : μ j = P.degreeOf j
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem finsupp_ext_of_update_eq {ι : Type} [DecidableEq ι] (j : ι) {μ ν : ι →₀ ℕ} (hj : μ j = ν j)
    (h : Finsupp.update μ j 0 = Finsupp.update ν j 0) : μ = ν := by
  ext i
  by_cases hi : i = j
  · subst hi
    exact hj
  · have := congrArg (fun f : ι →₀ ℕ => f i) h
    simp only [Finsupp.update_apply, if_neg hi] at this
    exact this

theorem coordinate_derivative_ne_zero {ι : Type} [DecidableEq ι] (j : ι) {G : MvPolynomial ι ℂ} (hG : G ≠ 0) :
    coordinate_derivative_1 j G ≠ 0 := by
  have eva_108 : G.support.Nonempty := MvPolynomial.support_nonempty.2 hG
  obtain ⟨mu_ne_zero, hμ0, hsup⟩ := Finset.exists_mem_eq_sup G.support eva_108 (fun μ => μ j)
  have hd : mu_ne_zero j = G.degreeOf j := by rw [MvPolynomial.degreeOf_eq_sup, hsup]
  have hmem : mu_ne_zero ∈ G.support.filter (fun μ => μ j = G.degreeOf j) := Finset.mem_filter.2 ⟨hμ0, hd⟩
  intro h0
  have hc := congrArg (fun p : MvPolynomial _ _ => p.coeff (Finsupp.update mu_ne_zero j 0)) h0
  unfold coordinate_derivative_1 at hc
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single mu_ne_zero, MvPolynomial.coeff_monomial, if_pos rfl,
    MvPolynomial.coeff_zero] at hc
  · exact (MvPolynomial.mem_support_iff.1 hμ0) hc
  · intro μ hμ hne'
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    apply hne'
    refine finsupp_ext_of_update_eq j ?_ heq
    rw [(Finset.mem_filter.1 hμ).2, hd]
  · intro h
    exact absurd hmem h

theorem vars_coordinate_derivative_subset {ι : Type} [DecidableEq ι] (j : ι) (G : MvPolynomial ι ℂ) :
    (coordinate_derivative_1 j G).vars ⊆ G.vars.erase j := by
  unfold coordinate_derivative_1
  refine (MvPolynomial.vars_sum_subset _ _).trans ?_
  refine Finset.biUnion_subset.2 fun μ hμ => ?_
  have hμs := (Finset.mem_filter.1 hμ).1
  by_cases hc : G.coeff μ = 0
  · rw [hc, map_zero]
    simp
  · rw [MvPolynomial.vars_monomial hc, Finsupp.support_update_zero]
    intro i hi
    rw [Finset.mem_erase] at hi ⊢
    exact ⟨hi.1, (MvPolynomial.mem_vars_iff_mem_support i).2 ⟨μ, hμs, hi.2⟩⟩

theorem total_degree_coordinate_derivative_le {ι : Type} [DecidableEq ι] (j : ι) (G : MvPolynomial ι ℂ) :
    (coordinate_derivative_1 j G).totalDegree ≤ G.totalDegree := by
  unfold coordinate_derivative_1
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun μ hμ => ?_)
  have hμs := (Finset.mem_filter.1 hμ).1
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have h1 := Finsupp.sum_update_add μ j 0 (fun _ e => e) (fun _ => rfl) (fun _ _ _ => rfl)
  have h2 := MvPolynomial.le_totalDegree hμs
  show (Finsupp.update μ j 0).sum (fun _ e => e) ≤ _
  omega

theorem analytic_at_mv_polynomial_eval_of_coords {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    (P : MvPolynomial σ ℂ) {φ : E → σ → ℂ} {x : E} (hφ : ∀ i, AnalyticAt ℂ (fun v => φ v i) x) :
    AnalyticAt ℂ (fun v => MvPolynomial.eval (φ v) P) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hφ i)

def germ_vanishing_ideal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type} (φ : E → σ → ℂ)
    (x0 : E) : Ideal (MvPolynomial σ ℂ) where
  carrier := {F | ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0}
  zero_mem' := Filter.Eventually.of_forall fun v => by simp
  add_mem' := by
    intro F G hF hG
    filter_upwards [hF, hG] with v h1 h2
    simp [h1, h2]
  smul_mem' := by
    intro c F hF
    filter_upwards [hF] with v h1
    simp [h1]

theorem mem_germ_ideal_iff_eventually_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    {φ : E → σ → ℂ} {x0 : E} {F : MvPolynomial σ ℂ} :
    F ∈ germ_vanishing_ideal φ x0 ↔ ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0 := Iff.rfl

theorem germ_vanishing_ideal_is_prime {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type} [Finite σ]
    {φ : E → σ → ℂ} {x0 : E} (hφ : ∀ i, AnalyticAt ℂ (fun v => φ v i) x0) :
    (germ_vanishing_ideal φ x0).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h
    rw [mem_germ_ideal_iff_eventually_zero] at h
    obtain ⟨v, wed_100⟩ := h.exists
    simp at wed_100
  · intro F G hFG
    rw [mem_germ_ideal_iff_eventually_zero] at hFG ⊢
    rw [mem_germ_ideal_iff_eventually_zero]
    have hA : ∀ᶠ v in 𝓝 x0, ∀ i, AnalyticAt ℂ (fun v => φ v i) v :=
      Filter.eventually_all.2 fun i => (hφ i).eventually_analyticAt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hA.and hFG)
    have h_le_952 : Metric.ball x0 ε ∈ 𝓝 x0 := Metric.ball_mem_nhds x0 hε
    have h_analytic_16 : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (φ v) F) (Metric.ball x0 ε) :=
      fun v wed_100 => analytic_at_mv_polynomial_eval_of_coords F (hball v wed_100).1
    have h_analytic_43 : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (φ v) G) (Metric.ball x0 ε) :=
      fun v wed_100 => analytic_at_mv_polynomial_eval_of_coords G (hball v wed_100).1
    by_cases hF : ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0
    · exact Or.inl hF
    · right
      refine Filter.mem_of_superset h_le_952 fun v wed_100 => ?_
      by_contra hG
      have hco_100 : ∀ᶠ u in 𝓝 v, MvPolynomial.eval (φ u) G ≠ 0 :=
        (h_analytic_43 v wed_100).continuousAt.eventually_ne hG
      have h_loc_15202 : (fun u => MvPolynomial.eval (φ u) F) =ᶠ[𝓝 v] 0 := by
        filter_upwards [hco_100, Metric.isOpen_ball.mem_nhds wed_100] with u h1 h2
        have h3 := (hball u h2).2
        rw [map_mul] at h3
        exact (mul_eq_zero.1 h3).resolve_right h1
      have h_loc_5482 := h_analytic_16.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball x0 ε).isPreconnected wed_100 h_loc_15202
      exact hF (Filter.mem_of_superset h_le_952 fun u hu => h_loc_5482 hu)

theorem eventually_eq_of_polynomial_relations {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    {P Q : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPa : ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, a s] P = 0)
    (hQb : ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, b s] Q = 0) :
    ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![a s, b s] H = 0 := by
  by_contra hcon
  push Not at hcon
  let φ : ℂ → Fin 3 → ℂ := fun s => ![s, a s, b s]
  have hφ : ∀ i, AnalyticAt ℂ (fun s => φ s i) 0 := by
    intro i
    fin_cases i
    · exact analyticAt_id
    · exact ha
    · exact hb
  let I := germ_vanishing_ideal φ 0
  have hIp : I.IsPrime := germ_vanishing_ideal_is_prime hφ
  let A := MvPolynomial (Fin 3) ℂ ⧸ I
  let mk : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ I
  have uniform_intermediate_valuation_condition_1 : ∀ F, mk F = 0 ↔ F ∈ I := fun F => Ideal.Quotient.eq_zero_iff_mem
  have h_loc_18425 : ∀ F, MvPolynomial.aeval (fun i => mk (MvPolynomial.X i)) F = mk F := fun F =>
    (congrArg (fun ψ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A => ψ F) (MvPolynomial.aeval_unique mk)).symm
  have h_loc_25116 : ∀ (f : Fin 2 → Fin 3) (H : MvPolynomial (Fin 2) ℂ),
      MvPolynomial.aeval (fun i => mk (MvPolynomial.X (f i))) H = mk (MvPolynomial.rename f H) := by
    intro f H
    rw [← h_loc_18425, MvPolynomial.aeval_rename]
    rfl
  let h_loc_2974 : A := mk (MvPolynomial.X 0)
  let α : A := mk (MvPolynomial.X 1)
  let β : A := mk (MvPolynomial.X 2)
  let M := AlgebraicIndependent.matroid ℂ A
  have trace_bound_of_entry_bounds : Transcendental ℂ h_loc_2974 := by
    rintro ⟨p, hp, hp0⟩
    apply hp
    have h1 : Polynomial.aeval h_loc_2974 p = mk (Polynomial.aeval (MvPolynomial.X 0) p) :=
      Polynomial.aeval_algHom_apply mk (MvPolynomial.X 0) p
    rw [h1, uniform_intermediate_valuation_condition_1, mem_germ_ideal_iff_eventually_zero] at hp0
    have h2 : ∀ s, MvPolynomial.eval (φ s) (Polynomial.aeval (MvPolynomial.X 0) p) = p.eval s := by
      intro s
      have h3 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (R := ℂ) (φ s)) (MvPolynomial.X 0) p
      rw [MvPolynomial.aeval_X] at h3
      show (MvPolynomial.aeval (R := ℂ) (φ s)) _ = _
      rw [← h3, Polynomial.coe_aeval_eq_eval]
      rfl
    have hpa : AnalyticOnNhd ℂ (fun s => p.eval s) Set.univ := fun s _ =>
      (Polynomial.differentiable p).analyticAt s
    have hz := hpa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) (hp0.mono fun s hs => by
        show Polynomial.eval s p = 0
        rw [← h2 s]
        exact hs)
    exact Polynomial.funext fun r => by simpa using hz (Set.mem_univ r)
  have h_loc_19229 : M.Indep {h_loc_2974} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact (algebraicIndependent_unique_type_iff).2 trace_bound_of_entry_bounds
  have nonvanishing_on_closed_ball_of_frequently : ∀ (c : A) (j : Fin 3) (R : MvPolynomial (Fin 2) ℂ), c = mk (MvPolynomial.X j) → R ≠ 0 →
      (∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, φ s j] R = 0) → c ∈ M.closure {h_loc_2974} := by
    intro c j R hc hR h_loc_23339
    by_cases hcs : c = h_loc_2974
    · rw [hcs]
      exact M.subset_closure {h_loc_2974} (Set.subset_univ _) (Set.mem_singleton _)
    have hnot : ¬ AlgebraicIndepOn ℂ id (insert c {h_loc_2974}) := by
      intro combine_arithmetic_bounds
      let gg : Fin 2 → (insert c {h_loc_2974} : Set A) := ![⟨h_loc_2974, by simp⟩, ⟨c, by simp⟩]
      have hgg : Function.Injective gg := by
        intro ist_101 ite_101 h
        fin_cases ist_101 <;> fin_cases ite_101
        · rfl
        · exact absurd (congrArg Subtype.val h).symm hcs
        · exact absurd (congrArg Subtype.val h) hcs
        · rfl
      have h2 := combine_arithmetic_bounds.comp gg hgg
      have h3 : MvPolynomial.aeval ((fun x : (insert c {h_loc_2974} : Set A) => id (x : A)) ∘ gg) R = 0 := by
        have e : ((fun x : (insert c {h_loc_2974} : Set A) => id (x : A)) ∘ gg) =
            fun i => mk (MvPolynomial.X (![0, j] i)) := by
          funext i
          fin_cases i
          · rfl
          · exact hc
        rw [e, h_loc_25116, uniform_intermediate_valuation_condition_1, mem_germ_ideal_iff_eventually_zero]
        refine h_loc_23339.mono fun s hs => ?_
        rw [MvPolynomial.eval_rename]
        have e2 : φ s ∘ ![0, j] = ![s, φ s j] := by
          funext i
          fin_cases i <;> rfl
        rw [e2]
        exact hs
      exact hR ((algebraicIndependent_iff.1 h2) R h3)
    rw [AlgebraicIndepOn.insert_iff (by simpa using hcs)] at hnot
    have dependent_of_height_axioms : IsAlgebraic (Algebra.adjoin ℂ (id '' {h_loc_2974})) c := by
      by_contra h
      exact hnot ⟨h_loc_19229, h⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    rw [Set.image_id] at dependent_of_height_axioms
    exact dependent_of_height_axioms
  have hα := nonvanishing_on_closed_ball_of_frequently α 1 P rfl hP (hPa.mono fun s hs => hs)
  have hβ := nonvanishing_on_closed_ball_of_frequently β 2 Q rfl hQ (hQb.mono fun s hs => hs)
  have extended_function_family : AlgebraicIndependent ℂ ![α, β] := by
    rw [algebraicIndependent_iff]
    intro H hH
    have e : ![α, β] = fun i => mk (MvPolynomial.X (![1, 2] i)) := by
      funext i
      fin_cases i <;> rfl
    rw [e, h_loc_25116, uniform_intermediate_valuation_condition_1, mem_germ_ideal_iff_eventually_zero] at hH
    by_contra h_ne_zero_173
    exact hcon H h_ne_zero_173 (hH.mono fun s hs => by
      rw [MvPolynomial.eval_rename] at hs
      have e2 : φ s ∘ ![1, 2] = ![a s, b s] := by
        funext i
        fin_cases i <;> rfl
      rw [e2] at hs
      exact fun h => h hs)
  have eva_108 : α ≠ β := fun h => by
    have := extended_function_family.injective (a₁ := 0) (a₂ := 1) (by simpa using h)
    exact absurd this (by decide)
  have hrange : Set.range ![α, β] = {α, β} := by
    ext c
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_insert_iff]
  have h_loc_8504 : M.Indep {α, β} := by
    rw [← hrange, AlgebraicIndependent.matroid_indep_iff]
    exact extended_function_family.to_subtype_range
  have h1 : M.eRk {α, β} = 2 := by rw [h_loc_8504.eRk_eq_encard, Set.encard_pair eva_108]
  have h2 : M.eRk {α, β} ≤ 1 := by
    calc M.eRk {α, β} ≤ M.eRk (M.closure {h_loc_2974}) :=
          M.eRk_mono (Set.pair_subset hα hβ)
      _ = M.eRk {h_loc_2974} := M.eRk_closure_eq _
      _ ≤ ({h_loc_2974} : Set A).encard := M.eRk_le_encard _
      _ = 1 := Set.encard_singleton _
  rw [h1] at h2
  exact absurd h2 (by decide)

theorem analytic_at_linear_map_comp {W E F : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Φ : E →ₗ[ℂ] F) {u : W → E} {w : W} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => Φ (u s)) w := by
  have h := (LinearMap.toContinuousLinearMap Φ).analyticAt (u w)
  have h2 := h.comp hu
  simpa [Function.comp_def] using h2

theorem analytic_at_coordinate_3 {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {GeometricallyPrimeLinearPresentation ℓ : ℕ} (j : Fin GeometricallyPrimeLinearPresentation)
    {u : W → X GeometricallyPrimeLinearPresentation ℓ} {w : W} (hu : AnalyticAt ℂ u w) : AnalyticAt ℂ (fun s => (u s).1 j) w := by
  have := analytic_at_linear_map_comp ((LinearMap.proj j).comp (LinearMap.fst ℂ (Fin GeometricallyPrimeLinearPresentation → ℂ) (Fin ℓ → ℂ))) hu
  simpa using this
theorem aeval_substitution_2 {σ τ B : Type} [CommRing B] [Algebra ℂ B] (ψ : σ → MvPolynomial τ ℂ)
    (z : τ → B) (P : MvPolynomial σ ℂ) :
    MvPolynomial.aeval z (MvPolynomial.aeval ψ P) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval z (ψ i)) P := by
  have h := congrArg (fun φ : MvPolynomial σ ℂ →ₐ[ℂ] B => φ P)
    (MvPolynomial.comp_aeval (R := ℂ) (f := ψ) (MvPolynomial.aeval z))
  exact h

theorem eval_aeval_1 {σ τ : Type} (ψ : σ → MvPolynomial τ ℂ) (z : τ → ℂ)
    (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval z (MvPolynomial.aeval ψ P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval z (ψ i)) P := by
  show MvPolynomial.aeval z (MvPolynomial.aeval ψ P) =
    MvPolynomial.aeval (fun i => MvPolynomial.aeval z (ψ i)) P
  exact aeval_substitution_2 ψ z P

theorem period_coordinate_criterion {ι : Type} [DecidableEq ι] {k : ℕ} {T' : ℝ} (hT' : T' ≠ 0) {h_loc_19206 : Fin k → ι}
    (hinj : Function.Injective h_loc_19206) (period_function_space base : ι → ℂ) {h_arg_11480 : (Fin k → ℂ) → ι → ℂ}
    (blo_104 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), ∀ i,
      h_arg_11480 v (h_loc_19206 i) = period_function_space (h_loc_19206 i) + ((T' : ℝ) : ℂ) * (base (h_loc_19206 i) + v i))
    {F : MvPolynomial ι ℂ} (h_mem_558 : F.vars ⊆ Finset.univ.image h_loc_19206)
    (hF : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), MvPolynomial.eval (h_arg_11480 v) F = 0) : F = 0 := by
  classical
  let w : (Fin k → ℂ) → ι → ℂ := fun v e =>
    if h : ∃ i, h_loc_19206 i = e then period_function_space e + ((T' : ℝ) : ℂ) * (base e + v h.choose) else 0
  have hw : ∀ v i, w v (h_loc_19206 i) = period_function_space (h_loc_19206 i) + ((T' : ℝ) : ℂ) * (base (h_loc_19206 i) + v i) := by
    intro v i
    have h : ∃ i', h_loc_19206 i' = h_loc_19206 i := ⟨i, rfl⟩
    simp only [w, dif_pos h]
    rw [hinj h.choose_spec]
  have h_loc_19329 : ∀ (a b : ι → ℂ), (∀ i, a (h_loc_19206 i) = b (h_loc_19206 i)) →
      MvPolynomial.eval a F = MvPolynomial.eval b F := by
    intro a b hab
    apply eval_eq_of_eq_on_vars
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (h_mem_558 he)
    exact hab i
  have han : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (w v) F) Set.univ := by
    intro v _
    apply analytic_at_mv_polynomial_eval_of_coords
    intro e
    by_cases h : ∃ i, h_loc_19206 i = e
    · simp only [w, dif_pos h]
      have hp : AnalyticAt ℂ (fun v : Fin k → ℂ => v h.choose) v :=
        (ContinuousLinearMap.proj h.choose : (Fin k → ℂ) →L[ℂ] ℂ).analyticAt v
      exact analyticAt_const.add (analyticAt_const.mul (analyticAt_const.add hp))
    · simp only [w, dif_neg h]
      exact analyticAt_const
  have exi_115 : (fun v => MvPolynomial.eval (w v) F) =ᶠ[𝓝 0] 0 := by
    filter_upwards [blo_104, hF] with v h1 h2
    rw [Pi.zero_apply, ← h2]
    exact h_loc_19329 _ _ fun i => by rw [hw, h1]
  have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) exi_115
  apply MvPolynomial.funext
  intro a
  rw [map_zero]
  have h_loc_6026 : ((T' : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT'
  let va : Fin k → ℂ := fun i => (a (h_loc_19206 i) - period_function_space (h_loc_19206 i)) / ((T' : ℝ) : ℂ) - base (h_loc_19206 i)
  have hva : ∀ i, a (h_loc_19206 i) = w va (h_loc_19206 i) := by
    intro i
    rw [hw]
    have hq := mul_div_cancel₀ (a (h_loc_19206 i) - period_function_space (h_loc_19206 i)) h_loc_6026
    simp only [va]
    linear_combination (-1 : ℂ) * hq
  rw [h_loc_19329 a (w va) hva]
  exact hz (Set.mem_univ va)

theorem exists_nonzero_polynomials_with_bounded_vars (hC : AnalyticFieldExtensions_1.B.section_derivative_analytic_chart_condition) {ι : Type} [Fintype ι] [DecidableEq ι] (complex_block_matrix : Finset ι)
    (δ : ℕ) (hδ : 1 ≤ δ) (G : ι → MvPolynomial ι ℂ)
    (hG : ∀ j, j ∉ complex_block_matrix → G j ≠ 0 ∧ (G j).vars ⊆ insert j complex_block_matrix ∧ (G j).totalDegree ≤ δ)
    (Ps : Finset (Ideal (MvPolynomial ι ℂ)))
    (hPs : ∀ P ∈ Ps, P.IsPrime ∧ (∀ j, j ∉ complex_block_matrix → G j ∈ P) ∧
      ∀ F : MvPolynomial ι ℂ, F.vars ⊆ complex_block_matrix → F ∈ P → F = 0) :
    Ps.card ≤ δ ^ (Fintype.card ι) := by
  have hG' : ∀ j, j ∉ complex_block_matrix → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑complex_block_matrix : Set ι)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hG j hj
    refine ⟨h1, ?_, (MvPolynomial.degreeOf_le_totalDegree (G j) j).trans h3⟩
    rw [MvPolynomial.mem_supported, ← Finset.coe_insert]
    exact Finset.coe_subset.mpr h2
  obtain ⟨hfin, hcard⟩ := hC ι complex_block_matrix δ G hG'
  have hsub : (↑Ps : Set (Ideal (MvPolynomial ι ℂ))) ⊆ AnalyticFieldExtensions_1.B.stable_polynomial_ideals complex_block_matrix G := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hPs P hP
    simp only [AnalyticFieldExtensions_1.B.stable_polynomial_ideals, Set.mem_ofPred_eq]
    refine ⟨h1, h2, fun f hf hfP => h3 f ?_ hfP⟩
    rw [MvPolynomial.mem_supported] at hf
    exact Finset.coe_subset.mp hf
  calc Ps.card = (↑Ps : Set (Ideal (MvPolynomial ι ℂ))).ncard := (Set.ncard_coe_finset Ps).symm
    _ ≤ (AnalyticFieldExtensions_1.B.stable_polynomial_ideals complex_block_matrix G).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ δ ^ (Fintype.card ι - complex_block_matrix.card) := hcard
    _ ≤ δ ^ (Fintype.card ι) := Nat.pow_le_pow_right hδ (Nat.sub_le _ _)

section frame

variable {M : ProjectiveImageCriterion} {T : ℕ → ℝ} {S : UltrafilterSpecialization M.K 0} {g : projective_image_data M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {DifferentialGeneratingSystem : EmbeddingParameters M}

theorem analytic_at_quartic_coordinate {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (hF : DifferentialGeneratingSystem.Spec T S g Λ Pm)
    (m : ℕ) {u : W → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ} {w : W} (hu : AnalyticAt ℂ u w) (e : M.ι) :
    AnalyticAt ℂ (fun s => DifferentialGeneratingSystem.quartic_coordinate m (u s) e) w := by
  have eval_product_coeff_relation : (fun s => DifferentialGeneratingSystem.quartic_coordinate m (u s) e) =
      fun s => (DifferentialGeneratingSystem.symmetric_shear_conjugation m e : ℂ) + ((T m : ℝ) : ℂ) * (u s).1 (DifferentialGeneratingSystem.eg e) :=
    funext fun s => hF.coordinate_eq_affine m _ e
  rw [eval_product_coeff_relation]
  exact analyticAt_const.add (analyticAt_const.mul (analytic_at_coordinate_3 _ hu))

theorem exists_local_solution_curve (hF : DifferentialGeneratingSystem.Spec T S g Λ Pm) :
    ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S m, ∀ y : ℂ → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, ContinuousAt y 0 → y 0 = DifferentialGeneratingSystem.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, DifferentialGeneratingSystem.f i m (y s) = 0) ∧ DifferentialGeneratingSystem.h m (y s) = DifferentialGeneratingSystem.h m (DifferentialGeneratingSystem.emb m x) ∧
        DifferentialGeneratingSystem.quartic_coordinate m (y s) = DifferentialGeneratingSystem.quartic_coordinate m (DifferentialGeneratingSystem.emb m x) ∧ DifferentialGeneratingSystem.zeta m (y s) = DifferentialGeneratingSystem.zeta m (DifferentialGeneratingSystem.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = DifferentialGeneratingSystem.emb m x := by
  filter_upwards [hF.eq_of_coefficient_map_eq] with m hm
  intro x hx y hy hy0 exi_115
  have hx' : DifferentialGeneratingSystem.emb m x ∈ DifferentialGeneratingSystem.induced_specialization S m := by
    unfold EmbeddingParameters.induced_specialization
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (DifferentialGeneratingSystem.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), exi_115] with s hs1 det_eq_weight_two_minor
  exact hs1 det_eq_weight_two_minor.1 det_eq_weight_two_minor.2.1 det_eq_weight_two_minor.2.2.1 det_eq_weight_two_minor.2.2.2

theorem specialization_local_embedding (hF : DifferentialGeneratingSystem.Spec T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (h_loc_19206 : Fin k → M.ι) (hinj : Function.Injective h_loc_19206) (y : ℂ → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ)
    (v : Fin k → ℂ)
    (h_loc_14162 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, DifferentialGeneratingSystem.f i m (y s) = 0) ∧
      ∀ i, (y s).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) = (DifferentialGeneratingSystem.emb m x).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) + s * v i)
    (hLc : ∀ j, j ∉ Finset.univ.image h_loc_19206 → (Pm j m).vars ⊆ insert j (Finset.univ.image h_loc_19206) ∧
      MvPolynomial.eval (nat_matrix_cast (g m x)) (coordinate_derivative_1 j (Pm j m)) ≠ 0)
    (e : M.ι) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, DifferentialGeneratingSystem.quartic_coordinate m (y s) e] P = 0 := by
  classical
  set complex_block_matrix := Finset.univ.image h_loc_19206 with h_loc_16021
  set c := DifferentialGeneratingSystem.quartic_coordinate m (DifferentialGeneratingSystem.emb m x) with hc
  have hcx : c = nat_matrix_cast (g m x) := by rw [hc, hF.embedding_eval_eq m x hx]
  let β : M.ι → ℂ := fun e' =>
    if h : ∃ i, h_loc_19206 i = e' then ((T m : ℝ) : ℂ) * v h.choose else 0
  have hβ : ∀ i, β (h_loc_19206 i) = ((T m : ℝ) : ℂ) * v i := by
    intro i
    have h : ∃ i', h_loc_19206 i' = h_loc_19206 i := ⟨i, rfl⟩
    simp only [β, dif_pos h]
    rw [hinj h.choose_spec]
  have blo_104 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e' ∈ complex_block_matrix, DifferentialGeneratingSystem.quartic_coordinate m (y s) e' = c e' + β e' * s := by
    filter_upwards [h_loc_14162] with s hs
    intro e' lie_bracket_eq_zero_of_ne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 lie_bracket_eq_zero_of_ne
    rw [hc, hF.coordinate_eq_affine, hF.coordinate_eq_affine, hs.2 i, hβ]
    ring
  by_cases he : e ∈ complex_block_matrix
  · refine ⟨MvPolynomial.X 1 - MvPolynomial.C (c e) - MvPolynomial.C (β e) * MvPolynomial.X 0,
      ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.eval ![0, c e + 1]) h0
      simp at h1
    · filter_upwards [blo_104] with s hs
      simp [hs e he]
  · obtain ⟨h_mem_558, hlc⟩ := hLc e he
    let ψ : M.ι → MvPolynomial (Fin 2) ℂ := fun e' =>
      if e' = e then MvPolynomial.X 1 else MvPolynomial.C (c e') + MvPolynomial.C (β e') * MvPolynomial.X 0
    refine ⟨MvPolynomial.aeval ψ (Pm e m), ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.aeval (R := ℂ) ![(0 : Polynomial ℂ), Polynomial.X]) h0
      rw [aeval_substitution_2, map_zero] at h1
      have e2 : (fun e' => MvPolynomial.aeval ![(0 : Polynomial ℂ), Polynomial.X] (ψ e')) =
          fun e' => if e' = e then (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e') := by
        funext e'
        by_cases h : e' = e
        · simp [ψ, h]
        · simp [ψ, h]
      rw [e2] at h1
      apply hlc
      rw [← hcx, ← coeff_specialize_degree_of, h1, Polynomial.coeff_zero]
    · filter_upwards [h_loc_14162, blo_104] with s hs hJs
      rw [eval_aeval_1]
      obtain ⟨i0, mul_vec_mem_kernel⟩ := hF.exists_generator_eval_eq e
      rw [← hs.1 i0, mul_vec_mem_kernel]
      apply eval_eq_of_eq_on_vars
      intro e' lie_bracket_eq_zero_of_ne
      rcases Finset.mem_insert.1 (h_mem_558 lie_bracket_eq_zero_of_ne) with h | h
      · subst h
        simp [ψ]
      · by_cases h' : e' = e
        · subst h'
          simp [ψ]
        · simp only [ψ, if_neg h']
          rw [hJs e' h]
          simp [mul_comm]

theorem analytic_presentation_bound (hF : DifferentialGeneratingSystem.Spec T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (h_loc_19206 : Fin k → M.ι) (hinj : Function.Injective h_loc_19206) (Θ : (Fin k → ℂ) → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ)
    (hΘ : AnalyticAt ℂ Θ 0) (h_le_3767 : Θ 0 = DifferentialGeneratingSystem.emb m x)
    (h_arg_4572 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, DifferentialGeneratingSystem.f i m (Θ v) = 0) ∧
      DifferentialGeneratingSystem.h m (Θ v) = DifferentialGeneratingSystem.h m (DifferentialGeneratingSystem.emb m x) ∧
      ∀ i, (Θ v).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) = (DifferentialGeneratingSystem.emb m x).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) + v i)
    (hLc : ∀ j, j ∉ Finset.univ.image h_loc_19206 → (Pm j m).vars ⊆ insert j (Finset.univ.image h_loc_19206) ∧
      MvPolynomial.eval (nat_matrix_cast (g m x)) (coordinate_derivative_1 j (Pm j m)) ≠ 0)
    (h_arg_4664 : ∃ (h_loc_1633 : Fin M.K → ℂ) (to_laurent_series : X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, DifferentialGeneratingSystem.zeta m x = h_loc_1633 + to_laurent_series x)
    (h_arg_5606 : ∀ y : ℂ → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, AnalyticAt ℂ y 0 → y 0 = DifferentialGeneratingSystem.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, DifferentialGeneratingSystem.f i m (y s) = 0) ∧ DifferentialGeneratingSystem.h m (y s) = DifferentialGeneratingSystem.h m (DifferentialGeneratingSystem.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), DifferentialGeneratingSystem.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![DifferentialGeneratingSystem.quartic_coordinate m (y s) e, DifferentialGeneratingSystem.quartic_coordinate m (y s) e'] H = 0) →
      projective_image_local_pair_relations M m x.1)
    (hnA : ¬ projective_image_local_pair_relations M m x.1) :
    ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), DifferentialGeneratingSystem.zeta m (Θ v) = x.1 := by
  obtain ⟨h_loc_1633, to_laurent_series, hζ⟩ := h_arg_4664
  by_contra hnc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.eventually_analyticAt.and h_arg_4572)
  have hex : ∃ v ∈ Metric.ball (0 : Fin k → ℂ) (ε / 2), DifferentialGeneratingSystem.zeta m (Θ v) ≠ x.1 := by
    by_contra h
    push Not at h
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε / 2, by linarith, h⟩)
  obtain ⟨v, wed_100, bounded_specialize_integer_variables⟩ := hex
  let y : ℂ → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ := fun s => Θ (s • v)
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) 2, s • v ∈ Metric.ball (0 : Fin k → ℂ) ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs wed_100 ⊢
    rw [norm_smul]
    nlinarith [norm_nonneg s, norm_nonneg v]
  have hyA : ∀ s ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ y s := fun s hs =>
    AnalyticAt.comp (g := Θ) (f := fun s : ℂ => s • v) (hball _ (hmem s hs)).1
      (analyticAt_id.smul analyticAt_const)
  have hy0 : y 0 = DifferentialGeneratingSystem.emb m x := by simp [y, h_le_3767]
  have coefficient_linear_map_3 : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun s : ℂ => s • v := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have h_loc_14162 := coefficient_linear_map_3.eventually h_arg_4572
  have h_loc_9149 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self (by norm_num)
  apply hnA
  refine h_arg_5606 y (hyA 0 h_loc_9149) hy0 (h_loc_14162.mono fun s hs => ⟨hs.1, hs.2.1⟩) ?_ ?_
  · intro bounded_integral_weighted_coeff
    have h_analytic_18 : AnalyticOnNhd ℂ (fun s => DifferentialGeneratingSystem.zeta m (y s)) (Metric.ball 0 2) := by
      intro s hs
      have e : (fun s => DifferentialGeneratingSystem.zeta m (y s)) = fun s => h_loc_1633 + to_laurent_series (y s) := funext fun s => hζ _
      rw [e]
      exact analyticAt_const.add (analytic_at_linear_map_comp to_laurent_series (hyA s hs))
    have h_loc_5482 := h_analytic_18.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 2).isPreconnected h_loc_9149 bounded_integral_weighted_coeff
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      norm_num
    apply bounded_specialize_integer_variables
    have := h_loc_5482 h1
    simpa [y] using this
  · intro e e'
    have h_loc_21078 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, DifferentialGeneratingSystem.f i m (y s) = 0) ∧
        ∀ i, (y s).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) = (DifferentialGeneratingSystem.emb m x).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) + s * v i := by
      filter_upwards [h_loc_14162] with s hs
      refine ⟨hs.1, fun i => ?_⟩
      have := hs.2.2 i
      simpa [y] using this
    obtain ⟨P, hP, hPe⟩ := specialization_local_embedding hF m x hx k h_loc_19206 hinj y v h_loc_21078 hLc e
    obtain ⟨Q, hQ, hQe⟩ := specialization_local_embedding hF m x hx k h_loc_19206 hinj y v h_loc_21078 hLc e'
    exact eventually_eq_of_polynomial_relations (analytic_at_quartic_coordinate hF m (hyA 0 h_loc_9149) e) (analytic_at_quartic_coordinate hF m (hyA 0 h_loc_9149) e') hP hQ hPe hQe

theorem differential_system_condition_1 (hM : M.AffineRelationSystem) (hF : DifferentialGeneratingSystem.Spec T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m)
    (k : ℕ) (h_loc_19206 : Fin k → M.ι) (hinj : Function.Injective h_loc_19206) (hTm : T m ≠ 0)
    (Θ : (Fin k → ℂ) → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ) (hΘ : AnalyticAt ℂ Θ 0) (h_le_3767 : Θ 0 = DifferentialGeneratingSystem.emb m x)
    (h_arg_4572 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, DifferentialGeneratingSystem.f i m (Θ v) = 0) ∧
      DifferentialGeneratingSystem.h m (Θ v) = DifferentialGeneratingSystem.h m (DifferentialGeneratingSystem.emb m x) ∧
      ∀ i, (Θ v).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) = (DifferentialGeneratingSystem.emb m x).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) + v i)
    (bounded_integral_weighted_coeff : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), DifferentialGeneratingSystem.zeta m (Θ v) = x.1)
    (h_le_2274 : ∀ᶠ x'' in 𝓝 (DifferentialGeneratingSystem.emb m x), (∀ i, DifferentialGeneratingSystem.f i m x'' = 0) →
      DifferentialGeneratingSystem.h m x'' = DifferentialGeneratingSystem.h m (DifferentialGeneratingSystem.emb m x) → M.CanonicalAnticommutationRelations m (DifferentialGeneratingSystem.quartic_coordinate m x'') (DifferentialGeneratingSystem.zeta m x'')) :
    (germ_vanishing_ideal (fun v => DifferentialGeneratingSystem.quartic_coordinate m (Θ v)) 0).IsPrime ∧
    (∀ e, Pm e m ∈ germ_vanishing_ideal (fun v => DifferentialGeneratingSystem.quartic_coordinate m (Θ v)) 0) ∧
    (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ Finset.univ.image h_loc_19206 →
      F ∈ germ_vanishing_ideal (fun v => DifferentialGeneratingSystem.quartic_coordinate m (Θ v)) 0 → F = 0) ∧
    (∀ l, M.R l m x.1 ∈ germ_vanishing_ideal (fun v => DifferentialGeneratingSystem.quartic_coordinate m (Θ v)) 0) ∧
    (∀ F ∈ germ_vanishing_ideal (fun v => DifferentialGeneratingSystem.quartic_coordinate m (Θ v)) 0,
      MvPolynomial.eval (nat_matrix_cast (g m x)) F = 0) := by
  refine ⟨germ_vanishing_ideal_is_prime fun e => analytic_at_quartic_coordinate hF m hΘ e, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨i0, mul_vec_mem_kernel⟩ := hF.exists_generator_eval_eq e
    rw [mem_germ_ideal_iff_eventually_zero]
    filter_upwards [h_arg_4572] with v wed_100
    show MvPolynomial.eval (DifferentialGeneratingSystem.quartic_coordinate m (Θ v)) (Pm e m) = 0
    rw [← mul_vec_mem_kernel]
    exact wed_100.1 i0
  · intro F h_loc_15202 h_monic_9
    refine period_coordinate_criterion hTm hinj (fun e => (DifferentialGeneratingSystem.symmetric_shear_conjugation m e : ℂ)) (fun e => (DifferentialGeneratingSystem.emb m x).1 (DifferentialGeneratingSystem.eg e))
      ?_ h_loc_15202 h_monic_9
    filter_upwards [h_arg_4572] with v wed_100
    intro i
    show DifferentialGeneratingSystem.quartic_coordinate m (Θ v) (h_loc_19206 i) = (DifferentialGeneratingSystem.symmetric_shear_conjugation m (h_loc_19206 i) : ℂ) +
      ((T m : ℝ) : ℂ) * ((DifferentialGeneratingSystem.emb m x).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) + v i)
    rw [hF.coordinate_eq_affine, wed_100.2.2 i]
  · intro l
    rw [mem_germ_ideal_iff_eventually_zero]
    have ht : Tendsto Θ (𝓝 0) (𝓝 (DifferentialGeneratingSystem.emb m x)) := by
      rw [← h_le_3767]
      exact hΘ.continuousAt.tendsto
    filter_upwards [h_arg_4572, bounded_integral_weighted_coeff, ht.eventually h_le_2274] with v wed_100 hz hA
    have hR := hM.eq_zero_iff_of_rel m _ _ (hA wed_100.1 wed_100.2.1) l
    rw [hz] at hR
    exact hR
  · intro F h_monic_9
    have h0 : MvPolynomial.eval (DifferentialGeneratingSystem.quartic_coordinate m (Θ 0)) F = 0 := (mem_germ_ideal_iff_eventually_zero.1 h_monic_9).self_of_nhds
    rw [h_le_3767, hF.embedding_eval_eq m x hx] at h0
    exact h0

end frame

theorem analytic_family_evaluation : AnalyticFieldExtensions_1.AnalyticFamilies.analytic_polynomial_estimate_12 := by
  intro integral_extension_eq M T S g Λ Pm DifferentialGeneratingSystem k h_loc_19206 hT h_loc_20917 hF hLc S' hS' contains_special_linear_2 h_loc_4299
  set complex_block_matrix := Finset.univ.image h_loc_19206 with h_loc_16021
  have h_loc_3169 : ∀ᶠ m in IrreducibleChartCriterion, ∀ j : M.ι, j ∉ complex_block_matrix → ((Pm j m).vars ⊆ insert j complex_block_matrix ∧
      ∀ x ∈ S m, MvPolynomial.eval (nat_matrix_cast (g m x)) (coordinate_derivative_1 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ complex_block_matrix
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨η, -, hcard⟩ := contains_special_linear_2
  obtain ⟨m, h1, h2, h3, h4, h5, abv_100⟩ := ((integral_extension_eq M T S g Λ Pm DifferentialGeneratingSystem hF).and (h_loc_20917.and (h_loc_3169.and
    (h_loc_4299.and (hcard.and (exists_local_solution_curve hF)))))).exists
  have hpos : 0 < ((S' m).card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) h5
  obtain ⟨x', hx'⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  have h_loc_10725 := hS' m hx'
  unfold EmbeddingParameters.induced_specialization at h_loc_10725
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 h_loc_10725
  obtain ⟨y, hyA, hy0, h_loc_14963, h_loc_14162⟩ := h4 x' hx'
  subst hxe
  have hyc : ContinuousAt y 0 := hyA.continuousAt
  set c := DifferentialGeneratingSystem.quartic_coordinate m (DifferentialGeneratingSystem.emb m x) with hc
  have hcx : c = nat_matrix_cast (g m x) := by rw [hc, hF.embedding_eval_eq m x hx]
  have h_loc_4879 : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ e ∈ complex_block_matrix, DifferentialGeneratingSystem.quartic_coordinate m (y u) e = c e := by
    filter_upwards [h_loc_14162] with u hu
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rw [hc, hF.coordinate_eq_affine, hF.coordinate_eq_affine]
    have := congrFun hu.2.2 i
    simp only [Function.comp] at this
    rw [this]
  have h_loc_576 : ∀ e : M.ι, ∀ᶠ u in 𝓝 (0 : ℂ), DifferentialGeneratingSystem.quartic_coordinate m (y u) e = c e := by
    intro e
    by_cases he : e ∈ complex_block_matrix
    · exact h_loc_4879.mono fun u hu => hu e he
    · obtain ⟨h_mem_558, hlc⟩ := h3 e he
      have h_loc_6821 := hlc x hx
      set Q : Polynomial ℂ := MvPolynomial.aeval (fun e' => if e' = e then (Polynomial.X : Polynomial ℂ)
        else Polynomial.C (c e')) (Pm e m) with h_loc_22225
      have hQ : Q ≠ 0 := by
        intro h0
        apply h_loc_6821
        rw [← hcx, ← coeff_specialize_degree_of, ← h_loc_22225, h0, Polynomial.coeff_zero]
      have hφc : ContinuousAt (fun u => DifferentialGeneratingSystem.quartic_coordinate m (y u) e) 0 := by
        have : (fun u => DifferentialGeneratingSystem.quartic_coordinate m (y u) e) =
            fun u => (DifferentialGeneratingSystem.symmetric_shear_conjugation m e : ℂ) + ((T m : ℝ) : ℂ) * (y u).1 (DifferentialGeneratingSystem.eg e) :=
          funext fun u => hF.coordinate_eq_affine m _ e
        rw [this]
        exact continuousAt_const.add (continuousAt_const.mul
          ((continuous_apply _).continuousAt.comp (continuous_fst.continuousAt.comp hyc)))
      have scaled_root_bound : ∀ᶠ u in 𝓝 (0 : ℂ), DifferentialGeneratingSystem.quartic_coordinate m (y u) e ∈ {a : ℂ | Q.IsRoot a} := by
        filter_upwards [h_loc_14162, h_loc_4879] with u hu blo_104
        obtain ⟨i0, mul_vec_mem_kernel⟩ := hF.exists_generator_eval_eq e
        have h0 : MvPolynomial.eval (DifferentialGeneratingSystem.quartic_coordinate m (y u)) (Pm e m) = 0 := by
          rw [← mul_vec_mem_kernel]
          exact hu.1 i0
        show Polynomial.eval _ Q = 0
        rw [← Polynomial.coe_aeval_eq_eval, h_loc_22225, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rw [← h0, ← MvPolynomial.coe_aeval_eq_eval]
        apply eval_eq_of_eq_on_vars
        intro i hi
        rcases Finset.mem_insert.1 (h_mem_558 hi) with h | h
        · subst h
          simp
        · by_cases h_loc_7060 : i = e
          · subst h_loc_7060
            simp
          · simp only [if_neg h_loc_7060, Polynomial.coe_aeval_eq_eval, Polynomial.eval_C]
            exact (blo_104 i h).symm
      have := eventually_eq_of_finite_range hφc (Polynomial.finite_setOfPred_isRoot hQ) scaled_root_bound
      refine this.mono fun u hu => ?_
      rw [hu, hy0]
  have mem_bot_of_is_algebraic : ∀ᶠ u in 𝓝 (0 : ℂ), DifferentialGeneratingSystem.quartic_coordinate m (y u) = DifferentialGeneratingSystem.quartic_coordinate m (DifferentialGeneratingSystem.emb m x) := by
    filter_upwards [Filter.eventually_all.2 h_loc_576] with u hu
    funext e
    exact hu e
  apply (h2 x hx).2
  refine h1 x hx y hyA hy0 ?_ ?_ ?_
  · exact h_loc_14162.mono fun u hu => ⟨hu.1, hu.2.1⟩
  · intro hz
    have h_loc_7969 := abv_100 x hx y hyc hy0 ((h_loc_14162.and (mem_bot_of_is_algebraic.and hz)).mono fun u hu =>
      ⟨hu.1.1, hu.1.2.1, hu.2.1, by rw [hu.2.2, hF.zeta_emb_eq_fst m x hx]⟩)
    apply h_loc_14963
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => DifferentialGeneratingSystem.emb m x) h_loc_7969]
    exact deriv_const _ _
  · intro e e'
    refine ⟨MvPolynomial.X 0 - MvPolynomial.C (c e), ?_, mem_bot_of_is_algebraic.mono fun u hu => by simp [hu, hc]⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => c e + 1)) h0
    simp at h1

theorem analytic_family_polynomial_bound : AnalyticFieldExtensions_1.AnalyticFamilies.polynomial_vanishing_specialization_condition := by
  intro h_arg_11089 M T S g k complex_block_matrix hT h_loc_20917 contains_special_linear_2 h_arg_6004 hcard
  classical
  obtain ⟨δ, hδ, hrel⟩ := h_arg_6004
  let degree_bounded_family : M.ι → ℕ → MvPolynomial M.ι ℂ → Prop := fun j m G =>
    G ≠ 0 ∧ G.vars ⊆ insert j complex_block_matrix ∧ G.totalDegree ≤ δ ∧
      ∀ x ∈ S m, MvPolynomial.eval (nat_matrix_cast (g m x)) G = 0
  let ConvexEquivariantParametrization : M.ι → ℕ → MvPolynomial M.ι ℂ := fun j m =>
    if h : j ∉ complex_block_matrix ∧ ∃ G, degree_bounded_family j m G then h.2.choose else 0
  have h_measurable_43 : ∀ j, j ∉ complex_block_matrix → ∀ᶠ m in IrreducibleChartCriterion, degree_bounded_family j m (ConvexEquivariantParametrization j m) := by
    intro j hj
    have blo_104 : projective_specialization_condition_2 δ S g (insert j complex_block_matrix) := hrel _ (by rw [Finset.card_insert_of_notMem hj, hcard])
    refine blo_104.mono fun m hm => ?_
    have hh : j ∉ complex_block_matrix ∧ ∃ G, degree_bounded_family j m G := ⟨hj, hm⟩
    simp only [ConvexEquivariantParametrization, dif_pos hh]
    exact hh.2.choose_spec
  have exists_weighted_homogeneous_monic_relation : ∀ e m, (ConvexEquivariantParametrization e m).totalDegree ≤ δ := by
    intro e m
    by_cases hh : e ∉ complex_block_matrix ∧ ∃ G, degree_bounded_family e m G
    · simp only [ConvexEquivariantParametrization, dif_pos hh]
      exact hh.2.choose_spec.2.2.1
    · simp only [ConvexEquivariantParametrization, dif_neg hh, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  let F : Option M.ι → analytic_index_family (X M.K 0) := fun o m =>
    match o with
    | none => (S m).filter fun x => ∀ j, j ∉ complex_block_matrix →
        MvPolynomial.eval (nat_matrix_cast (g m x)) (coordinate_derivative_1 j (ConvexEquivariantParametrization j m)) ≠ 0
    | some j => (S m).filter fun x => j ∉ complex_block_matrix ∧
        MvPolynomial.eval (nat_matrix_cast (g m x)) (coordinate_derivative_1 j (ConvexEquivariantParametrization j m)) = 0
  have hcov : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S m, ∃ o, x ∈ F o m := by
    refine Filter.Eventually.of_forall fun m x hx => ?_
    by_cases h : ∀ j, j ∉ complex_block_matrix → MvPolynomial.eval (nat_matrix_cast (g m x)) (coordinate_derivative_1 j (ConvexEquivariantParametrization j m)) ≠ 0
    · exact ⟨none, Finset.mem_filter.2 ⟨hx, h⟩⟩
    · push Not at h
      obtain ⟨j, hj, h0⟩ := h
      exact ⟨some j, Finset.mem_filter.2 ⟨hx, hj, h0⟩⟩
  obtain ⟨o, S', hsub, h_arg_6799, hF⟩ := h_arg_11089 (X M.K 0) T hT.1 S (Option M.ι) F contains_special_linear_2 hcov
  refine ⟨S', hsub, h_arg_6799, ?_⟩
  cases o with
  | none =>
    right
    refine ⟨ConvexEquivariantParametrization, δ, hδ, exists_weighted_homogeneous_monic_relation, ?_, ?_⟩
    · intro e
      by_cases he : e ∈ complex_block_matrix
      · refine Filter.Eventually.of_forall fun m x _ => ?_
        have hh : ¬ (e ∉ complex_block_matrix ∧ ∃ G, degree_bounded_family e m G) := fun h => h.1 he
        simp only [ConvexEquivariantParametrization, dif_neg hh, map_zero]
      · exact (h_measurable_43 e he).mono fun m hm x hx => hm.2.2.2 x (hsub m hx)
    · intro j hj
      refine (h_measurable_43 j hj).mono fun m hm => ⟨hm.2.1, fun x hx => ?_⟩
      exact (Finset.mem_filter.1 (hF m hx)).2 j hj
  | some j =>
    left
    by_cases hj : j ∈ complex_block_matrix
    · exfalso
      have h_loc_12356 : S' = fun _ => (∅ : Finset (X M.K 0)) := by
        funext m
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        exact (Finset.mem_filter.1 (hF m hx)).2.1 hj
      rw [h_loc_12356] at h_arg_6799
      exact not_contains_special_linear_empty T hT.1 h_arg_6799
    · refine ⟨δ, (h_measurable_43 j hj).mono fun m hm => ?_⟩
      refine ⟨coordinate_derivative_1 j (ConvexEquivariantParametrization j m), coordinate_derivative_ne_zero j hm.1, ?_, (total_degree_coordinate_derivative_le j _).trans hm.2.2.1,
        fun x hx => (Finset.mem_filter.1 (hF m hx)).2.2⟩
      intro i hi
      have hi' := vars_coordinate_derivative_subset j _ hi
      rw [Finset.mem_erase] at hi'
      rcases Finset.mem_insert.1 (hm.2.1 hi'.2) with h | h
      · exact absurd h hi'.1
      · exact h

theorem analytic_family_specialization : AnalyticFieldExtensions_1.AnalyticFamilies.analytic_polynomial_uniformity := by
  intro hC integral_extension_eq h_arg_11089 M T S g Λ Pm DifferentialGeneratingSystem k h_loc_19206 δ hM hk hinj hT h_loc_20917 hF hLc hδ exists_weighted_homogeneous_monic_relation S' hS' contains_special_linear_2 h_loc_4299
  classical
  set complex_block_matrix := Finset.univ.image h_loc_19206 with h_loc_16021
  have h_loc_3169 : ∀ᶠ m in IrreducibleChartCriterion, ∀ j : M.ι, j ∉ complex_block_matrix → ((Pm j m).vars ⊆ insert j complex_block_matrix ∧
      ∀ x ∈ S m, MvPolynomial.eval (nat_matrix_cast (g m x)) (coordinate_derivative_1 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ complex_block_matrix
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨C0, hz⟩ := hF.eventually_exists_chart
  have hz' : ∀ᶠ m in IrreducibleChartCriterion, ∃ (h_loc_1633 : Fin M.K → ℂ) (to_laurent_series : X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, DifferentialGeneratingSystem.zeta m x = h_loc_1633 + to_laurent_series x :=
    hz.mono fun m hm => by
      obtain ⟨h_loc_1633, to_laurent_series, h1, -⟩ := hm
      exact ⟨h_loc_1633, to_laurent_series, h1⟩
  let h_loc_4207 : ℕ → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ → (Fin k → ℂ) → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ := fun m x' =>
    if h : AnalyticFieldExtensions_1.GL.coordinate_vanishing_condition DifferentialGeneratingSystem.f DifferentialGeneratingSystem.h (DifferentialGeneratingSystem.eg ∘ h_loc_19206) m x' then h.choose else fun _ => x'
  let pc : ℕ → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ → Ideal (MvPolynomial M.ι ℂ) := fun m x' =>
    germ_vanishing_ideal (fun v => DifferentialGeneratingSystem.quartic_coordinate m (h_loc_4207 m x' v)) 0
  have h_loc_6412 : presentation_transform_compatible (DifferentialGeneratingSystem.pull S S') S := fun m x hx => (Finset.mem_filter.1 hx).1
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ DifferentialGeneratingSystem.pull S S' m,
      (pc m (DifferentialGeneratingSystem.emb m x)).IsPrime ∧ (∀ e, Pm e m ∈ pc m (DifferentialGeneratingSystem.emb m x)) ∧
      (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ complex_block_matrix → F ∈ pc m (DifferentialGeneratingSystem.emb m x) → F = 0) ∧
      (∀ l, M.R l m x.1 ∈ pc m (DifferentialGeneratingSystem.emb m x)) ∧
      (∀ F ∈ pc m (DifferentialGeneratingSystem.emb m x), MvPolynomial.eval (nat_matrix_cast (g m x)) F = 0) := by
    filter_upwards [integral_extension_eq M T S g Λ Pm DifferentialGeneratingSystem hF, h_loc_20917, h_loc_3169, h_loc_4299, hF.encode, hz'] with m h1 h2 h3 h4 h5 abv_100
    intro x hx
    obtain ⟨hxS, h_loc_1283⟩ := Finset.mem_filter.1 hx
    have submodule_criterion : AnalyticFieldExtensions_1.GL.coordinate_vanishing_condition DifferentialGeneratingSystem.f DifferentialGeneratingSystem.h (DifferentialGeneratingSystem.eg ∘ h_loc_19206) m (DifferentialGeneratingSystem.emb m x) := h4 _ h_loc_1283
    have hΘ : h_loc_4207 m (DifferentialGeneratingSystem.emb m x) = submodule_criterion.choose := by simp only [h_loc_4207, dif_pos submodule_criterion]
    have hs := submodule_criterion.choose_spec
    rw [← hΘ] at hs
    obtain ⟨hA, h_ne_zero_861, h_loc_11304⟩ := hs
    have h_loc_8288 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, DifferentialGeneratingSystem.f i m (h_loc_4207 m (DifferentialGeneratingSystem.emb m x) v) = 0) ∧
        DifferentialGeneratingSystem.h m (h_loc_4207 m (DifferentialGeneratingSystem.emb m x) v) = DifferentialGeneratingSystem.h m (DifferentialGeneratingSystem.emb m x) ∧
        ∀ i, (h_loc_4207 m (DifferentialGeneratingSystem.emb m x) v).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) = (DifferentialGeneratingSystem.emb m x).1 (DifferentialGeneratingSystem.eg (h_loc_19206 i)) + v i :=
      h_loc_11304.mono fun v wed_100 => ⟨wed_100.1, wed_100.2.1, fun i => by
        have := congrFun wed_100.2.2 i
        simpa using this⟩
    have h_subset_115 : ∀ j, j ∉ complex_block_matrix → (Pm j m).vars ⊆ insert j complex_block_matrix ∧
        MvPolynomial.eval (nat_matrix_cast (g m x)) (coordinate_derivative_1 j (Pm j m)) ≠ 0 :=
      fun j hj => ⟨(h3 j hj).1, (h3 j hj).2 x hxS⟩
    have bounded_integral_weighted_coeff := analytic_presentation_bound hF m x hxS k h_loc_19206 hinj (h_loc_4207 m (DifferentialGeneratingSystem.emb m x)) hA h_ne_zero_861 h_loc_8288 h_subset_115 abv_100
      (h1 x hxS) (h2 x hxS).2
    have hx' : DifferentialGeneratingSystem.emb m x ∈ DifferentialGeneratingSystem.induced_specialization S m := Finset.mem_image_of_mem _ hxS
    have hTm : T m ≠ 0 := (by linarith [hT.2 m] : (0 : ℝ) < T m).ne'
    exact differential_system_condition_1 hM hF m x hxS k h_loc_19206 hinj hTm (h_loc_4207 m (DifferentialGeneratingSystem.emb m x)) hA h_ne_zero_861 h_loc_8288 bounded_integral_weighted_coeff
      (h5 _ hx')
  have hne' : ∀ᶠ m in IrreducibleChartCriterion, (S' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := contains_special_linear_2
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let Ps : ℕ → Finset (Ideal (MvPolynomial M.ι ℂ)) := fun m =>
    (DifferentialGeneratingSystem.pull S S' m).image fun x => pc m (DifferentialGeneratingSystem.emb m x)
  have hcard : ∀ᶠ m in IrreducibleChartCriterion, (Ps m).card ≤ δ ^ (Fintype.card M.ι) := by
    filter_upwards [exists_ad_nilpotent_eigenvector_of_row_pairings, h_loc_3169, hne'] with m hm hlc hnm
    obtain ⟨x', hx'⟩ := hnm
    have h_loc_10725 := hS' m hx'
    unfold EmbeddingParameters.induced_specialization at h_loc_10725
    obtain ⟨x0, h_arg_4081, -⟩ := Finset.mem_image.1 h_loc_10725
    refine exists_nonzero_polynomials_with_bounded_vars hC complex_block_matrix δ hδ (fun j => Pm j m) ?_ (Ps m) ?_
    · intro j hj
      refine ⟨?_, (hlc j hj).1, exists_weighted_homogeneous_monic_relation j m⟩
      intro h0
      have h_loc_23187 : Pm j m = 0 := h0
      apply (hlc j hj).2 x0 h_arg_4081
      rw [h_loc_23187]
      simp [coordinate_derivative_1]
    · intro P hP
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hp1, hp2, hp3, -, -⟩ := hm x hx
      exact ⟨hp1, fun j _ => hp2 j, fun F h_loc_15202 h_monic_9 => hp3 F h_loc_15202 h_monic_9⟩
  set K := δ ^ (Fintype.card M.ι) with hK
  let col : ℕ → X M.K 0 → ℕ := fun m x => min ((Ps m).toList.idxOf (pc m (DifferentialGeneratingSystem.emb m x))) K
  let AuxiliaryHypotheses : Fin (K + 1) → analytic_index_family (X M.K 0) := fun i m =>
    (DifferentialGeneratingSystem.pull S S' m).filter fun x => col m x = i.val
  have hcov : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ DifferentialGeneratingSystem.pull S S' m, ∃ i, x ∈ AuxiliaryHypotheses i m :=
    Filter.Eventually.of_forall fun m x hx =>
      ⟨⟨col m x, Nat.lt_succ_of_le (min_le_right _ _)⟩, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have h_loc_3390 : ContainsSpecialLinear_1 T (DifferentialGeneratingSystem.pull S S') := by
    obtain ⟨η, hη, hc⟩ := contains_special_linear_2
    refine ⟨η, hη, hc.mono fun m hm => le_trans hm ?_⟩
    have hsub : S' m ⊆ (DifferentialGeneratingSystem.pull S S' m).image (DifferentialGeneratingSystem.emb m) := by
      intro x' hx'
      have h_loc_10725 := hS' m hx'
      unfold EmbeddingParameters.induced_specialization at h_loc_10725
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 h_loc_10725
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hxS, hx'⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨i, S'', hsub, h_arg_9129, hFi⟩ :=
    h_arg_11089 (X M.K 0) T hT.1 (DifferentialGeneratingSystem.pull S S') (Fin (K + 1)) AuxiliaryHypotheses h_loc_3390 hcov
  have h_loc_4804 : ∀ᶠ m in IrreducibleChartCriterion, (S'' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := h_arg_9129
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S'' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let p0 : ℕ → X M.K 0 := fun m => if h : (S'' m).Nonempty then h.choose else 0
  refine ⟨S'', fun m _ => g m (p0 m), hsub, h_arg_9129, ?_, ?_⟩
  · filter_upwards [exists_ad_nilpotent_eigenvector_of_row_pairings, h_loc_20917, hcard, h_loc_4804] with m hm hR hc hn
    intro x hx
    have hp0 : p0 m ∈ S'' m := by
      simp only [p0, dif_pos hn]
      exact hn.choose_spec
    have hxP := hsub m hx
    have h_loc_7802 := hsub m hp0
    have hxS := h_loc_6412 m hxP
    have h_loc_5100 := h_loc_6412 m h_loc_7802
    have h_le_8669 : pc m (DifferentialGeneratingSystem.emb m x) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hxP)
    have hm0 : pc m (DifferentialGeneratingSystem.emb m (p0 m)) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ h_loc_7802)
    have hlt : ∀ P ∈ (Ps m).toList, (Ps m).toList.idxOf P ≤ K := fun P hP =>
      (List.idxOf_lt_length_of_mem hP).le.trans (by rw [Finset.length_toList]; exact hc)
    have c1 := (Finset.mem_filter.1 (hFi m hx)).2
    have c2 := (Finset.mem_filter.1 (hFi m hp0)).2
    simp only [col, min_eq_left (hlt _ h_le_8669), min_eq_left (hlt _ hm0)] at c1 c2
    have h_loc_19963 : pc m (DifferentialGeneratingSystem.emb m x) = pc m (DifferentialGeneratingSystem.emb m (p0 m)) :=
      (List.idxOf_inj h_le_8669).1 (c1.trans c2.symm)
    obtain ⟨h_loc_8825, -⟩ := hR _ h_loc_5100
    obtain ⟨h_arg_12994, h_arg_12656⟩ := hR x hxS
    refine ⟨?_, h_arg_12656⟩
    refine hM.swap m (g m x) (g m (p0 m)) x.1 (p0 m).1 h_arg_12994 h_loc_8825 fun l => ?_
    have hmem := (hm x hxP).2.2.2.1 l
    rw [h_loc_19963] at hmem
    exact (hm _ h_loc_7802).2.2.2.2 _ hmem
  · filter_upwards [h_loc_4804] with m hn
    exact ⟨g m (p0 m), fun x _ => rfl⟩

theorem eventually_nonempty_special_linear {α : Type} {T : ℕ → ℝ} {S : analytic_index_family α} (hT : AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T) (hB : ContainsSpecialLinear_1 T S) :
    ∀ᶠ m in IrreducibleChartCriterion, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  refine h.mono fun m hm => ?_
  have h1 : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith [hT.2 m]) η
  have h2 : (0 : ℝ) < ((S m).card : ℝ) := lt_of_lt_of_le h1 hm
  exact Finset.card_pos.mp (by exact_mod_cast h2)

theorem presentation_compatibility_trans {α : Type} {S₁ S₂ S₃ : analytic_index_family α} (h₁ : presentation_transform_compatible S₁ S₂) (h₂ : presentation_transform_compatible S₂ S₃) :
    presentation_transform_compatible S₁ S₃ :=
  fun m => (h₁ m).trans (h₂ m)

theorem specialization_growth_of_compatible {M : ProjectiveImageCriterion} {S S' : UltrafilterSpecialization M.K 0} {g : projective_image_data M} (h : specialization_growth_condition_1 M S g) (hs : presentation_transform_compatible S' S) :
    specialization_growth_condition_1 M S' g :=
  power_series_condition_restrict h hs

theorem polynomial_bound_of_compatible {M : ProjectiveImageCriterion} {δ : ℕ} {S S' : UltrafilterSpecialization M.K 0} {g : projective_image_data M} {J : Finset M.ι}
    (h : projective_specialization_condition_2 δ S g J) (hs : presentation_transform_compatible S' S) : projective_specialization_condition_2 δ S' g J :=
  h.mono fun m ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3, fun x hx => h4 x (hs m hx)⟩

theorem projective_specialization_mono {M : ProjectiveImageCriterion} {δ δ' : ℕ} {S : UltrafilterSpecialization M.K 0} {g : projective_image_data M} {J : Finset M.ι}
    (h : projective_specialization_condition_2 δ S g J) (hd : δ ≤ δ') : projective_specialization_condition_2 δ' S g J :=
  h.mono fun _ ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3.trans hd, h4⟩

theorem index_condition_of_compatible {M : ProjectiveImageCriterion} {k : ℕ} {S S' : UltrafilterSpecialization M.K 0} {g : projective_image_data M} (h : projective_specialization_condition_3 S g k)
    (hs : presentation_transform_compatible S' S) : projective_specialization_condition_3 S' g k := by
  obtain ⟨δ, hδ, blo_104⟩ := h
  exact ⟨δ, hδ, fun J h_mem_999 => polynomial_bound_of_compatible (blo_104 J h_mem_999) hs⟩

theorem polynomial_condition_of_compatible {M : ProjectiveImageCriterion} {S S' : UltrafilterSpecialization M.K 0} {g : projective_image_data M}
    {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {complex_block_matrix : Finset M.ι} (h : finite_specialization_condition S g Pm complex_block_matrix)
    (hs : presentation_transform_compatible S' S) : finite_specialization_condition S' g Pm complex_block_matrix :=
  fun j hj => (h j hj).mono fun m hm => ⟨hm.1, fun x hx => hm.2 x (hs m hx)⟩

theorem not_empty_index_condition {M : ProjectiveImageCriterion} {T : ℕ → ℝ} {S : UltrafilterSpecialization M.K 0} {g : projective_image_data M} (hT : AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T)
    (hB : ContainsSpecialLinear_1 T S) (h : finite_specialization_condition_1 S g ∅) : False := by
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨m, ⟨G, hne_106, h_loc_10308, -, h_loc_3456⟩, ⟨x, hx⟩⟩ := (hδ.and (eventually_nonempty_special_linear hT hB)).exists
  have hC : G = MvPolynomial.C (G.coeff 0) :=
    MvPolynomial.vars_eq_empty_iff_eq_C.mp (Finset.subset_empty.mp h_loc_10308)
  have hz := h_loc_3456 x hx
  rw [hC, MvPolynomial.eval_C] at hz
  apply hne_106
  rw [hC, hz, map_zero]

theorem analytic_family_polynomial_criterion : AnalyticFieldExtensions_1.AnalyticFamilies.projective_growth_of_affine_relations := by
  intro exists_ring_maps_with_nilpotent_images adjoint_commutator_estimate pf pc n1 h_arg_11662 h_arg_8321 level_subgroup_of_matrix_and_polynomial h_le_1435 h_arg_11917 h_le_1320 h_loc_17596 h_arg_10708 M T hM fr S g k complex_block_matrix hT hR hB hK hk
  subst hk
  classical
  obtain ⟨S1, hs1, hB1, hc1⟩ := h_le_1320 pf M T S g complex_block_matrix.card complex_block_matrix hT hR hB hK rfl
  have hR1 := specialization_growth_of_compatible hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, exists_weighted_homogeneous_monic_relation, h_mem_816, hlc⟩
  · refine ⟨S1, hs1, hB1, ?_, Or.inl hrel⟩
    rcases Nat.eq_zero_or_pos complex_block_matrix.card with h0 | h0
    · exfalso
      rw [Finset.card_eq_zero] at h0
      subst h0
      exact not_empty_index_condition hT hB1 hrel
    · exact h0
  obtain ⟨binary_relation_polynomials, h_le_1065, finsupp_identity, h_le_5598⟩ := n1 M.K T S1 hB1
  have h_le_7490 := specialization_growth_of_compatible hR1 h_le_1065
  obtain ⟨DominatesAckermann, DifferentialGeneratingSystem, h_lt_1280, h_loc_13110, hF⟩ := fr binary_relation_polynomials g hT h_le_7490 finsupp_identity h_le_5598 Pm δ exists_weighted_homogeneous_monic_relation
    (fun e => power_series_condition_restrict (h_mem_816 e) h_le_1065)
  have h_loc_13756 := specialization_growth_of_compatible h_le_7490 h_lt_1280
  have h_loc_25104 : presentation_transform_compatible DominatesAckermann S1 := presentation_compatibility_trans h_lt_1280 h_le_1065
  have h_loc_20564 : presentation_transform_compatible DominatesAckermann S := presentation_compatibility_trans h_loc_25104 hs1
  let h_loc_19206 : Fin complex_block_matrix.card → M.ι := fun i => ((complex_block_matrix.equivFin.symm i : complex_block_matrix) : M.ι)
  have hJi : Function.Injective h_loc_19206 := Subtype.val_injective.comp complex_block_matrix.equivFin.symm.injective
  have h_loc_14788 : Finset.univ.image h_loc_19206 = complex_block_matrix := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (complex_block_matrix.equivFin.symm i).2
    · intro he
      exact ⟨complex_block_matrix.equivFin ⟨e, he⟩, by simp [h_loc_19206]⟩
  have h_loc_24886 : finite_specialization_condition DominatesAckermann g Pm (Finset.univ.image h_loc_19206) := by
    rw [h_loc_14788]
    exact polynomial_condition_of_compatible hlc h_loc_25104
  obtain ⟨h_loc_11024, hInt, positive_matrix_family_data⟩ := h_arg_11662 M T DominatesAckermann g (AnalyticFieldExtensions_1.GL.Loc T binary_relation_polynomials) Pm DifferentialGeneratingSystem hT hF
  obtain ⟨S', hs', hB', hex⟩ := exists_ring_maps_with_nilpotent_images DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ DifferentialGeneratingSystem.nonarchimedean_sum_le_one_mul DifferentialGeneratingSystem.order_1 complex_block_matrix.card T hT.1 (DifferentialGeneratingSystem.induced_specialization DominatesAckermann) (h_loc_11024 h_loc_13110)
    hF.base DifferentialGeneratingSystem.f hF.analytic_generator_condition_1 hF.zero_locus_evaluation DifferentialGeneratingSystem.h hF.length_lower_bound (DifferentialGeneratingSystem.eg ∘ h_loc_19206) (hF.generator_injective.comp hJi)
    (hInt complex_block_matrix.card h_loc_19206)
  obtain ⟨hps, h_monic_25⟩ := positive_matrix_family_data S' hs' hB'
  have hpS : presentation_transform_compatible (DifferentialGeneratingSystem.pull DominatesAckermann S') S := presentation_compatibility_trans hps h_loc_20564
  have hmax : ∀ v, v ∈ AnalyticFieldExtensions_1.GL.Loc T (DifferentialGeneratingSystem.pull DominatesAckermann S') → v ∉ AnalyticFieldExtensions_1.GL.Loc T binary_relation_polynomials → False := by
    intro v wed_100 h_loc_21870
    rw [h_le_5598 _ (presentation_compatibility_trans hps h_lt_1280) h_monic_25] at wed_100
    exact h_loc_21870 wed_100
  rcases hex with hw | ⟨val_151, hrel⟩ | ⟨hlo_200, level_ne_one, nonvanishing_on_closed_ball_of_frequently⟩ | h4 | ⟨val_151, h5⟩
  ·
    obtain ⟨v, h_loc_21870, wed_100⟩ := h_arg_8321 M T DominatesAckermann g (AnalyticFieldExtensions_1.GL.Loc T binary_relation_polynomials) Pm DifferentialGeneratingSystem hT hF S' hs' hw
    exact (hmax v wed_100 h_loc_21870).elim
  ·
    refine ⟨DifferentialGeneratingSystem.pull DominatesAckermann S', hpS, h_monic_25, val_151, Or.inl ?_⟩
    have h2 := h_loc_17596 M T DominatesAckermann g (AnalyticFieldExtensions_1.GL.Loc T binary_relation_polynomials) Pm DifferentialGeneratingSystem hT hF complex_block_matrix.card h_loc_19206 hJi S' hs' hrel
    rwa [h_loc_14788] at h2
  ·
    obtain ⟨v, h_loc_21870, wed_100⟩ := h_arg_10708 M T DominatesAckermann g (AnalyticFieldExtensions_1.GL.Loc T binary_relation_polynomials) Pm DifferentialGeneratingSystem hT hF level_ne_one.symm hlo_200 S' hs' nonvanishing_on_closed_ball_of_frequently
    exact (hmax v wed_100 h_loc_21870).elim
  ·
    exact (h_le_1435 level_subgroup_of_matrix_and_polynomial M T DominatesAckermann g (AnalyticFieldExtensions_1.GL.Loc T binary_relation_polynomials) Pm DifferentialGeneratingSystem complex_block_matrix.card h_loc_19206 hT h_loc_13756 hF h_loc_24886 S' hs' hB' h4).elim
  ·
    obtain ⟨S'', g', hs'', h_le_8646, hR'', hC''⟩ := h_arg_11917 adjoint_commutator_estimate level_subgroup_of_matrix_and_polynomial pf M T DominatesAckermann g (AnalyticFieldExtensions_1.GL.Loc T binary_relation_polynomials) Pm DifferentialGeneratingSystem
      complex_block_matrix.card h_loc_19206 δ hM val_151 hJi hT h_loc_13756 hF h_loc_24886 hδ exists_weighted_homogeneous_monic_relation S' hs' hB' h5
    exact ⟨S'', presentation_compatibility_trans hs'' hpS, h_le_8646, val_151, Or.inr ⟨g', hR'', hC''⟩⟩

theorem exponential_coordinate_list_holds : AnalyticFieldExtensions_1.AnalyticFamilies.exponential_coordinate_list := by
  intro M T hL S g hT hR hB
  classical
  have h0 : ∀ (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M), specialization_growth_condition_1 M S g → ContainsSpecialLinear_1 T S → projective_specialization_condition_3 S g 0 → False := by
    intro S g hR hB hK
    obtain ⟨_, _, _, h1, _⟩ := hL S g 0 ∅ hT hR hB hK Finset.card_empty
    omega
  have key : ∀ (k : ℕ) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M), specialization_growth_condition_1 M S g → ContainsSpecialLinear_1 T S →
      projective_specialization_condition_3 S g k → False := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro S g hR hB hK
      have step : ∀ 𝒥 : Finset (Finset M.ι), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : UltrafilterSpecialization M.K 0) (δ : ℕ), presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, projective_specialization_condition_2 δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, presentation_transform_compatible_refl S, hB, le_rfl, by simp⟩
        · intro J h_arg_12912 _ ih2 hc
          obtain ⟨S1, h_le_8259, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨paired_coordinate_locus_1, det_eq_weight_two_minor, submodule_independence, -, exists_linear_derivation_matrix⟩ := hL S1 g (k + 1) J hT (specialization_growth_of_compatible hR hs1) hB1
            (index_condition_of_compatible hK hs1) (hc J (Finset.mem_insert_self J h_arg_12912))
          rcases exists_linear_derivation_matrix with ⟨directional_and_weierstrass_derivations, hrel⟩ | ⟨g', hR', hC'⟩
          · refine ⟨paired_coordinate_locus_1, max h_le_8259 directional_and_weierstrass_derivations, presentation_compatibility_trans det_eq_weight_two_minor hs1, submodule_independence, le_max_of_le_left hδ1, ?_⟩
            intro J' hJ'
            rcases Finset.mem_insert.mp hJ' with rfl | hJ'
            · exact projective_specialization_mono hrel (le_max_right _ _)
            · exact projective_specialization_mono (polynomial_bound_of_compatible (hr1 J' hJ') det_eq_weight_two_minor) (le_max_left _ _)
          · exact (h0 paired_coordinate_locus_1 g' hR' submodule_independence (AnalyticFieldExtensions_1.AnalyticFamilies.projective_image_bound_at_zero paired_coordinate_locus_1 g' hC')).elim
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J blo_104 => (Finset.mem_powersetCard.mp blo_104).2)
      exact ih S' g (specialization_growth_of_compatible hR hs') hB'
        ⟨δ, hδ, fun J blo_104 => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, blo_104⟩)⟩
  exact key (Fintype.card M.ι) S g hR hB (AnalyticFieldExtensions_1.AnalyticFamilies.projective_image_card_condition S g)

end

end AnalyticFieldExtensions_1.AnalyticFamilies.AnalyticExtensions_1

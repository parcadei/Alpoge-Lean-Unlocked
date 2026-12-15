module
public import Mathlib

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Filter Topology Metric

variable {ι X : Type*} [Fintype ι]

def fiber_values (w : X → ι → ℂ) (y : X → ℂ) (w₀ : ι → ℂ) : Set ℂ := {v | ∃ x, w x = w₀ ∧ y x = v}

omit [Fintype ι] in
theorem eventually_unique_simple_root (P : Polynomial (MvPolynomial ι ℂ)) (w₀ : ι → ℂ) (v : ℂ)
    (wed_100 : (P.map (MvPolynomial.eval w₀)).derivative.eval v ≠ 0) :
    ∀ᶠ q : (ι → ℂ) × ℂ × ℂ in 𝓝 (w₀, v, v), (P.map (MvPolynomial.eval q.1)).eval q.2.1 = 0 →
      (P.map (MvPolynomial.eval q.1)).eval q.2.2 = 0 → q.2.1 = q.2.2 := by
  set n := P.natDegree + 1 with hn
  have exists_weighted_homogeneous_monic_relation : ∀ a : ι → ℂ, (P.map (MvPolynomial.eval a)).natDegree < n :=
    fun a => lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _)
  let R : (ι → ℂ) × ℂ × ℂ → ℂ := fun q => ∑ j ∈ Finset.range n,
    MvPolynomial.eval q.1 (P.coeff j) * ∑ k ∈ Finset.range j, q.2.1 ^ k * q.2.2 ^ (j - 1 - k)
  have hR : Continuous R :=
    continuous_finsetSum _ fun j _ => ((MvPolynomial.continuous_eval _).comp continuous_fst).mul
      (continuous_finsetSum _ fun k _ => by fun_prop)
  have exi_115 : ∀ (a : ι → ℂ) (t : ℂ), (P.map (MvPolynomial.eval a)).eval t =
      ∑ j ∈ Finset.range n, MvPolynomial.eval a (P.coeff j) * t ^ j := by
    intro a t
    rw [Polynomial.eval_eq_sum_range' (exists_weighted_homogeneous_monic_relation a)]
    simp [Polynomial.coeff_map]
  have hlo_118 : R (w₀, v, v) ≠ 0 := by
    convert wed_100 using 1
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) n (exists_weighted_homogeneous_monic_relation w₀)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map, mul_assoc]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => v ^ (j - 1)) fun k hk => by
      rw [← pow_add]
      congr 1
      have := Finset.mem_range.1 hk
      omega]
    simp
  have hsub : ∀ q : (ι → ℂ) × ℂ × ℂ, (P.map (MvPolynomial.eval q.1)).eval q.2.1 -
      (P.map (MvPolynomial.eval q.1)).eval q.2.2 = R q * (q.2.1 - q.2.2) := by
    intro q
    rw [exi_115, exi_115, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, geom_sum₂_mul, mul_sub]
  filter_upwards [hR.continuousAt.eventually_ne hlo_118] with q hq h1 h2
  have h := hsub q
  rw [h1, h2, sub_self] at h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left hq)

theorem elementary_symmetric_norm_bound (s : Finset ℂ) (j : ℕ) {B : ℝ} (h : ∀ v ∈ s, ‖v‖ ≤ B) :
    ‖s.val.esymm j‖ ≤ s.card.choose j * B ^ j := by
  have he := Finset.esymm_map_val id s j
  rw [Multiset.map_id] at he
  rw [he]
  calc ‖∑ t ∈ s.powersetCard j, ∏ i ∈ t, id i‖ ≤ ∑ t ∈ s.powersetCard j, ‖∏ i ∈ t, id i‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ s.powersetCard j, B ^ j := Finset.sum_le_sum fun t ht => by
        have ht' := Finset.mem_powersetCard.1 ht
        rw [norm_prod, ← ht'.2, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => h i (ht'.1 hi)
    _ = s.card.choose j * B ^ j := by rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

private theorem finite_fiber_local_root_control (w : X → ι → ℂ) (y : X → ℂ) (w₀ : ι → ℂ)
    (P : Polynomial (MvPolynomial ι ℂ)) (scaled_root_bound : ∀ x, (P.map (MvPolynomial.eval (w x))).eval (y x) = 0)
    (hfin : (fiber_values w y w₀).Finite)
    (has_deriv_at_radial_eval : ∀ x, w x = w₀ → (P.map (MvPolynomial.eval w₀)).derivative.eval (y x) ≠ 0)
    (hloc : ∀ x, w x = w₀ → ∃ r > 0, ∃ β : (ι → ℂ) → ℂ, DifferentiableOn ℂ β (ball w₀ r) ∧
      β w₀ = y x ∧ ∀ u ∈ ball w₀ r, ∃ x', w x' = u ∧ y x' = β u)
    (h_loc_758 : ∀ s : ℕ → X, Tendsto (fun k => w (s k)) atTop (𝓝 w₀) →
      ∃ x₀, w x₀ = w₀ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => y (s (φ k))) atTop (𝓝 (y x₀))) :
    ∃ (S : Finset ℂ) (β : ℂ → (ι → ℂ) → ℂ), (S : Set ℂ) = fiber_values w y w₀ ∧
      (∀ v ∈ S, DifferentiableAt ℂ (β v) w₀) ∧ ∀ᶠ w₁ in 𝓝 w₀,
        fiber_values w y w₁ = ↑(S.image fun v => β v w₁) ∧ Set.InjOn (fun v => β v w₁) S := by
  classical
  set S := hfin.toFinset with hS
  have h_mem_2400 : (S : Set ℂ) = fiber_values w y w₀ := hfin.coe_toFinset
  have h_loc_19016 : ∀ v ∈ S, ∃ r : ℝ, ∃ β : (ι → ℂ) → ℂ, 0 < r ∧ DifferentiableOn ℂ β (ball w₀ r) ∧ β w₀ = v ∧
      (∀ u ∈ ball w₀ r, ∃ x', w x' = u ∧ y x' = β u) ∧
      (P.map (MvPolynomial.eval w₀)).derivative.eval v ≠ 0 := by
    intro v wed_100
    rw [hfin.mem_toFinset] at wed_100
    obtain ⟨x, hx, rfl⟩ := wed_100
    obtain ⟨r, hr, β, hβ, h_loc_16566, h_mem_1330⟩ := hloc x hx
    exact ⟨r, β, hr, hβ, h_loc_16566, h_mem_1330, has_deriv_at_radial_eval x hx⟩
  choose! r β hr h_loc_17078 h_ne_zero_1056 h_mem_1330 hd using h_loc_19016
  have h_mem_507 : ∀ v ∈ S, DifferentiableAt ℂ (β v) w₀ := fun v wed_100 =>
    (h_loc_17078 v wed_100).differentiableAt (ball_mem_nhds w₀ (hr v wed_100))
  have huniq : ∀ v ∈ S, ∃ η > 0, ∀ (a : ι → ℂ) (t t' : ℂ), dist a w₀ < η → dist t v < η → dist t' v < η →
      (P.map (MvPolynomial.eval a)).eval t = 0 → (P.map (MvPolynomial.eval a)).eval t' = 0 → t = t' := by
    intro v wed_100
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 (eventually_unique_simple_root P w₀ v (hd v wed_100))
    refine ⟨η, hη, fun a t t' ha ht ht' h1 h2 => h (y := (a, t, t')) ?_ h1 h2⟩
    simp only [Prod.dist_eq, max_lt_iff]
    exact ⟨ha, ht, ht'⟩
  choose! η hη h_mem_151 using huniq
  have hsep : ∀ v ∈ S, ∀ v' ∈ S, ∀ᶠ ε in 𝓝 (0 : ℝ), v ≠ v' → 2 * ε < dist v v' := by
    intro v _ v' _
    by_cases h_loc_23247 : v = v'
    · exact Eventually.of_forall fun _ h => absurd h_loc_23247 h
    · have ht : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 0) :=
        (by fun_prop : Continuous fun ε : ℝ => 2 * ε).tendsto' 0 0 (by simp)
      exact (ht.eventually (gt_mem_nhds (dist_pos.2 h_loc_23247))).mono fun _ h _ => h
  obtain ⟨ε, hε, h_arg_9934, h_le_6054⟩ : ∃ ε : ℝ, 0 < ε ∧ (∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → 2 * ε < dist v v') ∧
      ∀ v ∈ S, ε < η v := by
    have szp_100 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ (∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → 2 * ε < dist v v') ∧
        ∀ v ∈ S, ε < η v := by
      refine eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ?_)
      exact ((eventually_all_finset S).2 fun v wed_100 => (eventually_all_finset S).2 fun v' hv' =>
        hsep v wed_100 v' hv').and ((eventually_all_finset S).2 fun v wed_100 => gt_mem_nhds (hη v wed_100))
    exact szp_100.exists
  have h_loc_19040 : ∃ ρ > 0, ∀ x, dist (w x) w₀ < ρ → ∃ v ∈ S, dist (y x) v < ε := by
    by_contra! hcon
    choose s hs1 det_eq_weight_two_minor using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
    have ht : Tendsto (fun k => w (s k)) atTop (𝓝 w₀) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hs1 k).le) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨x₀, hx₀, φ, -, hy⟩ := h_loc_758 s ht
    have hmem : y x₀ ∈ S := by
      rw [hfin.mem_toFinset]
      exact ⟨x₀, hx₀, rfl⟩
    obtain ⟨k, hk⟩ := (hy.eventually (ball_mem_nhds (y x₀) hε)).exists
    exact absurd (det_eq_weight_two_minor (φ k) (y x₀) hmem) (not_le.2 (mem_ball.1 hk))
  obtain ⟨ρ, hρ, h_mem_134⟩ := h_loc_19040
  have hball : ∀ δ > 0, ∀ᶠ w₁ in 𝓝 w₀, dist w₁ w₀ < δ := fun δ hδ =>
    Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun _ h => h⟩
  have exi_115 : ∀ᶠ w₁ in 𝓝 w₀, dist w₁ w₀ < ρ ∧
      ∀ v ∈ S, dist w₁ w₀ < r v ∧ dist w₁ w₀ < η v ∧ dist (β v w₁) v < ε := by
    refine (hball ρ hρ).and ((eventually_all_finset S).2 fun v wed_100 => ?_)
    refine (hball _ (hr v wed_100)).and ((hball _ (hη v wed_100)).and ?_)
    have hc := ((h_mem_507 v wed_100).continuousAt.eventually (ball_mem_nhds (β v w₀) hε))
    exact hc.mono fun w₁ h => by rwa [h_ne_zero_1056 v wed_100] at h
  refine ⟨S, β, h_mem_2400, h_mem_507, exi_115.mono fun w₁ ⟨h1, h2⟩ => ?_⟩
  have hinj : Set.InjOn (fun v => β v w₁) S := by
    intro v wed_100 v' hv' heq
    by_contra eva_108
    have hs := h_arg_9934 v wed_100 v' hv' eva_108
    have a1 := (h2 v wed_100).2.2
    have a2 := (h2 v' hv').2.2
    have h_loc_16003 : dist v v' ≤ dist (β v w₁) v + dist (β v' w₁) v' := by
      calc dist v v' ≤ dist v (β v w₁) + dist (β v w₁) v' := dist_triangle _ _ _
        _ = dist (β v w₁) v + dist (β v' w₁) v' := by
          simp only at heq
          rw [heq, dist_comm v]
    linarith
  refine ⟨Set.ext fun u => ⟨?_, ?_⟩, hinj⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨v, wed_100, h_loc_17015⟩ := h_mem_134 x (by rwa [hx])
    obtain ⟨x', hx', hy'⟩ := h_mem_1330 v wed_100 w₁ (h2 v wed_100).1
    have h1 : (P.map (MvPolynomial.eval w₁)).eval (y x) = 0 := by rw [← hx]; exact scaled_root_bound x
    have h2' : (P.map (MvPolynomial.eval w₁)).eval (β v w₁) = 0 := by rw [← hy', ← hx']; exact scaled_root_bound x'
    have := h_mem_151 v wed_100 w₁ (y x) (β v w₁) (h2 v wed_100).2.1 (h_loc_17015.trans (h_le_6054 v wed_100))
      ((h2 v wed_100).2.2.trans (h_le_6054 v wed_100)) h1 h2'
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨v, wed_100, this.symm⟩
  · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    rintro ⟨v, wed_100, rfl⟩
    exact h_mem_1330 v wed_100 w₁ (h2 v wed_100).1

theorem polynomial_relation_of_pointwise_roots (w : X → ι → ℂ) (y : X → ℂ) {U : Set (ι → ℂ)} (hUo : IsOpen U)
    (hUc : IsPreconnected U) (h_ne_zero_462 : U.Nonempty) (P : Polynomial (MvPolynomial ι ℂ))
    (scaled_root_bound : ∀ x, (P.map (MvPolynomial.eval (w x))).eval (y x) = 0)
    (hP : ∀ w₀ ∈ U, P.map (MvPolynomial.eval w₀) ≠ 0)
    (has_deriv_at_radial_eval : ∀ x, w x ∈ U → (P.map (MvPolynomial.eval (w x))).derivative.eval (y x) ≠ 0)
    (hloc : ∀ x, w x ∈ U → ∃ r > 0, ∃ β : (ι → ℂ) → ℂ, DifferentiableOn ℂ β (ball (w x) r) ∧
      β (w x) = y x ∧ ∀ u ∈ ball (w x) r, ∃ x', w x' = u ∧ y x' = β u)
    (h_loc_758 : ∀ w₀ ∈ U, ∀ s : ℕ → X, Tendsto (fun k => w (s k)) atTop (𝓝 w₀) →
      ∃ x₀, w x₀ = w₀ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => y (s (φ k))) atTop (𝓝 (y x₀))) :
    ∃ K : ℕ, (∀ w₀ ∈ U, ∃ hf : (fiber_values w y w₀).Finite, hf.toFinset.card = K) ∧
      ∀ (j : ℕ) (F : (ι → ℂ) → ℂ), (∀ w₁ ∈ U, ∀ hf : (fiber_values w y w₁).Finite,
        F w₁ = hf.toFinset.val.esymm j) → DifferentiableOn ℂ F U := by
  classical
  have hfin : ∀ w₀ ∈ U, (fiber_values w y w₀).Finite := fun w₀ hw₀ =>
    (Polynomial.finite_setOfPred_isRoot (hP w₀ hw₀)).subset fun v ⟨x, hx, wed_100⟩ => by
      subst hx wed_100
      exact scaled_root_bound x
  have hl : ∀ w₀ ∈ U, ∃ (S : Finset ℂ) (β : ℂ → (ι → ℂ) → ℂ), (S : Set ℂ) = fiber_values w y w₀ ∧
      (∀ v ∈ S, DifferentiableAt ℂ (β v) w₀) ∧ ∀ᶠ w₁ in 𝓝 w₀,
        fiber_values w y w₁ = ↑(S.image fun v => β v w₁) ∧ Set.InjOn (fun v => β v w₁) S :=
    fun w₀ hw₀ => finite_fiber_local_root_control w y w₀ P scaled_root_bound (hfin w₀ hw₀)
      (fun x hx => by subst hx; exact has_deriv_at_radial_eval x hw₀) (fun x hx => by subst hx; exact hloc x hw₀) (h_loc_758 w₀ hw₀)
  have hcard : ∀ w₀ ∈ U, ∀ᶠ w₁ in 𝓝 w₀, (fiber_values w y w₁).ncard = (fiber_values w y w₀).ncard := by
    intro w₀ hw₀
    obtain ⟨S, β, hS, -, exi_115⟩ := hl w₀ hw₀
    filter_upwards [exi_115] with w₁ h
    rw [h.1, ← hS, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_image_of_injOn h.2]
  obtain ⟨w', hw'⟩ := h_ne_zero_462
  refine ⟨(fiber_values w y w').ncard, fun w₀ hw₀ => ⟨hfin w₀ hw₀, ?_⟩, fun j F hF => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ (hfin w₀ hw₀)]
    exact hUc.constant (f := fun a => (fiber_values w y a).ncard)
      (fun a ha => (continuousAt_const.congr ((hcard a ha).mono fun _ h => h.symm)).continuousWithinAt) hw₀ hw'
  · intro w₀ hw₀
    obtain ⟨S, β, -, hβ, exi_115⟩ := hl w₀ hw₀
    have height_bound_prod : ∀ t : Finset ℂ, t ⊆ S → DifferentiableAt ℂ (fun w₁ => ∏ v ∈ t, β v w₁) w₀ := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | insert a t ha ih =>
        intro hsub
        simp only [Finset.prod_insert ha]
        exact (hβ a (hsub (Finset.mem_insert_self a t))).mul (ih ((Finset.subset_insert a t).trans hsub))
    have hG : DifferentiableAt ℂ (fun w₁ => ∑ t ∈ S.powersetCard j, ∏ v ∈ t, β v w₁) w₀ :=
      DifferentiableAt.fun_sum fun t ht => height_bound_prod t (Finset.mem_powersetCard.1 ht).1
    refine (hG.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [exi_115, hUo.mem_nhds hw₀] with w₁ h hw₁
    rw [hF w₁ hw₁ (hfin w₁ hw₁)]
    have ht : (hfin w₁ hw₁).toFinset = S.image fun v => β v w₁ := by
      ext u
      rw [Set.Finite.mem_toFinset, h.1, Finset.mem_coe]
    rw [ht, Finset.image_val_of_injOn h.2, Finset.esymm_map_val]

end w_arith.AbelianHeights_1

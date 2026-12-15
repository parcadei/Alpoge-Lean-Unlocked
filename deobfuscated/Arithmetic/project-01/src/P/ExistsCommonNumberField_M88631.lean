import P.AddHomEqOfEventuallyEq_M87065
import P.DifferentiablePointGermMul_M93021

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix MvPolynomial Filter Topology

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : EquivariantAnalyticCover g q m C Γ} {Y' : EquivariantAnalyticCover g q m' C' Γ}
  {S : Set (C × C')} {G : Fin m' → MvPolynomial (Fin m) ℂ}

private theorem aeval_ternary_specialization {ι κ : Type} (x : κ → ℂ) (H : ι → MvPolynomial κ ℂ) (Q : MvPolynomial ι ℂ) :
    eval x (aeval H Q) = eval (fun i => eval x (H i)) Q := by
  induction Q using MvPolynomial.induction_on <;> simp_all

private theorem differentiable_mv_polynomial_eval {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} (h : Differentiable ℂ f)
    (Q : MvPolynomial ι ℂ) : Differentiable ℂ fun z => eval (f z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p p' a b => simpa only [map_add] using a.fun_add b
  | mul_X p i a => simpa only [map_mul, eval_X] using a.fun_mul (differentiable_pi.1 h i)

private theorem EquivariantAnalyticCover.AnalyticSolutionChart.hom_103 (h : Y.AnalyticSolutionChart Y' d S) {r : ℕ} (hr : r ≤ number_field_degree_bound_2 g q d)
    {Q : MvPolynomial (Fin m) ℂ} (hQ : Q.IsHomogeneous r)
    (z : ∀ a a', (Y.cover.map a, Y'.cover.map a') ∈ S → eval (Y.exists_derivation_test_family a) Q = 0) (a : V (Fin g)) :
    eval (Y.exists_derivation_test_family a) Q = 0 := by
  refine h.dense r hr Q hQ (fun a ⟨p, hp, e⟩ => ?_) a
  obtain ⟨a', e'⟩ := Y'.cover.surjective p.2
  exact z a a' (by rwa [← e, e'])

private theorem EquivariantAnalyticCover.AnalyticSolutionChart.derivation_test_family_smul (h : Y.AnalyticSolutionChart Y' d S) (hG : Y.paired_label_condition Y' d S G) (a : V (Fin g)) :
    ∃ a', ∃ c : ℂ, (fun i => eval (Y.exists_derivation_test_family a) (G i)) = c • Y'.exists_derivation_test_family a' := by
  by_contra! k
  obtain ⟨f, Λ, M⟩ := Y'.invariant_spanning_family_criterion.exists_integral_projective_family
  obtain ⟨P, hP⟩ := Y'.cover.exi_130.exists_continuous_linear_equiv_uniformization
  obtain ⟨Q, Q₁, Q₂, Q₃⟩ := M.exists_auxiliary_of_orbit_approximation Y'.invariant_spanning_family_criterion (y := fun i => eval (Y.exists_derivation_test_family a) (G i))
    (fun e => k 0 0 (e.trans (zero_smul _ _).symm)) fun z c e => by
      obtain ⟨a', rfl⟩ := P.surjective z
      obtain ⟨u, -, hu⟩ := M.value a'
      rw [hP, hu, smul_smul] at e
      exact k a' _ e
  refine Q₃ ((aeval_ternary_specialization _ G Q).symm.trans (h.hom_103 ?_ (Q₁.aeval G hG.1) (fun b b' hb => ?_) a))
  · rw [number_field_degree_bound_2, mul_comm d]
    omega
  · obtain ⟨c, hc⟩ := hG.2.2 b b' hb
    rw [aeval_ternary_specialization, funext hc, eval_binary_form_smul Q₁]
    exact mul_eq_zero_of_right _ (Q₂ _)

private theorem EquivariantAnalyticCover.cover_map_eq_of_dvd (Y : EquivariantAnalyticCover g q m C Γ) : ∃ D : Fin m → MvPolynomial (Fin m) ℂ,
    (∀ i, (D i).IsHomogeneous 4) ∧ ∀ a i, eval (Y.exists_derivation_test_family a) (D i) = Y.exists_derivation_test_family (2 • a) i := by
  obtain ⟨D, hD⟩ := Y.invariant_spanning_family_criterion.cover_map_eq_of_dvd
  exact ⟨D, fun i => (hD i).1, fun a i => ((hD i).2 _).symm.trans (congrArg _ (smul_comm _ _ _))⟩

private theorem EquivariantAnalyticCover.AnalyticSolutionChart.cover_map_eq_of_dvd (h : Y.AnalyticSolutionChart Y' d S) (hG : Y.paired_label_condition Y' d S G) {a a' : V (Fin g)}
    {c : ℂ} (c₀ : c ≠ 0) (e : ∀ i, eval (Y.exists_derivation_test_family a) (G i) = c * Y'.exists_derivation_test_family a' i) :
    ∃ c' : ℂ, ∀ i, eval (Y.exists_derivation_test_family (2 • a)) (G i) = c' * Y'.exists_derivation_test_family (2 • a') i := by
  obtain ⟨D, D₁, D₂⟩ := Y.cover_map_eq_of_dvd
  obtain ⟨D', D₃, D₄⟩ := Y'.cover_map_eq_of_dvd
  have v : ∀ {b b'} {u : ℂ}, (∀ i, eval (Y.exists_derivation_test_family b) (G i) = u * Y'.exists_derivation_test_family b' i) → ∀ i j,
      eval (Y.exists_derivation_test_family b) (aeval D (G i) * aeval G (D' j)) =
        eval (Y.exists_derivation_test_family (2 • b)) (G i) * (u ^ 4 * Y'.exists_derivation_test_family (2 • b') j) := fun hb i j => by
    rw [map_mul, aeval_ternary_specialization, aeval_ternary_specialization, funext (D₂ _), funext hb, eval_binary_form_smul (D₃ j), D₄]
  have w : ∀ i j, (aeval D (G i) * aeval G (D' j)).IsHomogeneous (4 * d + d * 4) := fun i j =>
    ((hG.1 i).aeval D D₁).mul ((D₃ j).aeval G hG.1)
  refine (proportional_iff_cross_mul (EquivariantAnalyticCover.derivation_test_ne_zero _)).2 fun i j => ?_
  have := h.hom_103 (by rw [number_field_degree_bound_2]; omega) ((w i j).sub (w j i)) (fun b b' hb => by
    obtain ⟨u, hu⟩ := hG.2.2 b b' hb
    obtain ⟨u', hu'⟩ := hG.2.2 (2 • b) (2 • b') (by simpa only [map_nsmul, Prod.smul_mk] using h.double _ hb)
    rw [map_sub, v hu, v hu, hu', hu']
    ring) a
  rw [map_sub, v e, v e] at this
  exact mul_left_cancel₀ (pow_ne_zero 4 c₀) (by linear_combination this)

private theorem EquivariantAnalyticCover.AnalyticSolutionChart.exists_common_number_field (h : Y.AnalyticSolutionChart Y' d S) (hG : Y.paired_label_condition Y' d S G) :
    ∃ U : V (Fin g) →ₗ[ℝ] V (Fin g), (∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a, eve_101 Y'.cover.Ω (U a) = T *ᵥ eve_101 Y.cover.Ω a) ∧
      ∀ a, ∃ c : ℂ, ∀ i, eval (Y.exists_derivation_test_family a) (G i) = c * Y'.exists_derivation_test_family (U a) i := by
  obtain ⟨f, Λ, M⟩ := Y.invariant_spanning_family_criterion.exists_integral_projective_family
  obtain ⟨f', Λ', M'⟩ := Y'.invariant_spanning_family_criterion.exists_integral_projective_family
  obtain ⟨P, hP⟩ := Y.cover.exi_130.exists_continuous_linear_equiv_uniformization
  obtain ⟨P', hP'⟩ := Y'.cover.exi_130.exists_continuous_linear_equiv_uniformization
  choose u u₀ hu using M.value
  choose u' h_arg_1085 hu' using M'.value
  rw [← hP] at hu
  rw [← hP'] at hu'
  have e : ∀ a i, eval (f (P a)) (G i) = u a ^ d * eval (Y.exists_derivation_test_family a) (G i) := fun a i => by
    rw [hu]
    exact eval_binary_form_smul (hG.1 i) _ _
  have up : ∀ {a a'} {c : ℂ}, (∀ i, eval (Y.exists_derivation_test_family a) (G i) = c * Y'.exists_derivation_test_family a' i) →
      (fun i => eval (f (P a)) (G i)) = (u a ^ d * c / u' a') • f' (P' a') := fun {a a' c} k => funext fun i => by
    rw [e, k, hu', smul_smul, div_mul_cancel₀ _ (h_arg_1085 a'), ← mul_assoc]
    rfl
  have down : ∀ {a a'} {c : ℂ}, (fun i => eval (f (P a)) (G i)) = c • f' (P' a') →
      ∀ i, eval (Y.exists_derivation_test_family a) (G i) = c * u' a' / u a ^ d * Y'.exists_derivation_test_family a' i := fun {a a' c} k i => by
    have := congrFun k i
    rw [e, hu', smul_smul] at this
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (u₀ a)), mul_comm]
    exact this
  obtain ⟨T, hT⟩ := M'.embeds.local_linearity_of_projective_doubling (Φ := fun z i => eval (f z) (G i))
    (differentiable_pi.2 fun i => differentiable_mv_polynomial_eval M.embeds.differentiable _)
    (fun z => by
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨a', c, k⟩ := h.derivation_test_family_smul hG a
      exact ⟨_, _, up (congrFun k)⟩)
    (fun z => by
      obtain ⟨i, hi⟩ := hG.2.1
      have := e 0 i
      rw [map_zero P] at this
      exact mul_ne_zero (pow_ne_zero _ (u₀ 0)) hi (this.symm.trans (congrFun z i)))
    (by
      obtain ⟨c, k⟩ := hG.2.2 0 0 (by rw [map_zero, map_zero]; exact h.zero)
      exact ⟨_, by simpa only [map_zero] using up k⟩)
    fun z w c c₀ k => by
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨a', rfl⟩ := P'.surjective w
      obtain ⟨c', k'⟩ := h.cover_map_eq_of_dvd hG (div_ne_zero (mul_ne_zero c₀ (h_arg_1085 a')) (pow_ne_zero _ (u₀ a))) (down k)
      exact ⟨_, by simpa only [map_nsmul] using up k'⟩
  refine ⟨P'.symm.toLinearMap ∘ₗ T.restrictScalars ℝ ∘ₗ P.toLinearMap, ⟨LinearMap.toMatrix' T, fun a => ?_⟩, fun a => ?_⟩
  · rw [← hP, ← hP', LinearMap.toMatrix'_mulVec]
    exact P'.apply_symm_apply _
  · obtain ⟨c, k⟩ := hT (P a)
    exact ⟨_, down (k.trans (congrArg (fun w => c • f' w) (P'.apply_symm_apply _).symm))⟩

theorem EquivariantAnalyticCover.AnalyticSolutionChart.bounded_numerator_lift (h : Y.AnalyticSolutionChart Y' d S) (hG : Y.paired_label_condition Y' d S G) :
    ∃ U : V (Fin g) →ₗ[ℝ] V (Fin g), (∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a, eve_101 Y'.cover.Ω (U a) = T *ᵥ eve_101 Y.cover.Ω a) ∧
      (∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0) ∧ Y.paired_label_condition Y' d (Y.lattice_product_comparison Y' U) G := by
  obtain ⟨U, hU, k⟩ := h.exists_common_number_field hG
  have ker : ∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0 := fun a ha => by
    obtain ⟨c, hc⟩ := EquivariantAnalyticCover.cover_eq_iff_proportional.1 (ha.trans (map_zero _).symm)
    have c₀ : c ≠ 0 := fun z => Y.derivation_test_ne_zero a (funext fun i => by simp [hc, z])
    have e : ∀ i, eval (Y.exists_derivation_test_family a) (G i) = c ^ d * eval (Y.exists_derivation_test_family 0) (G i) := fun i => by
      rw [funext hc, eval_binary_form_smul (hG.1 i)]
    obtain ⟨u, hu⟩ := k a
    obtain ⟨w, hw⟩ := k 0
    obtain ⟨j, hj⟩ := hG.2.1
    have u₀ : u ≠ 0 := fun z => mul_ne_zero (pow_ne_zero d c₀) hj (by rw [← e, hu, z, zero_mul])
    refine (EquivariantAnalyticCover.cover_eq_iff_proportional.2 ⟨c ^ d * w / u, fun i => ?_⟩).trans (map_zero _)
    rw [div_mul_eq_mul_div, eq_div_iff u₀, mul_comm, ← hu, e, hw, map_zero U, mul_assoc]
  refine ⟨U, hU, ker, hG.1, hG.2.1, fun a a' ⟨b, hb⟩ => ?_⟩
  obtain ⟨e, e'⟩ := Prod.mk.inj hb
  have := ker (a - b) (by rw [map_sub, e, sub_self])
  rw [map_sub, map_sub, sub_eq_zero, e'] at this
  obtain ⟨c, hc⟩ := EquivariantAnalyticCover.cover_eq_iff_proportional.1 this
  obtain ⟨u, hu⟩ := k a
  exact ⟨u * c, fun i => by rw [hu, hc, mul_assoc]⟩

end NumberFieldEmbeddings_1

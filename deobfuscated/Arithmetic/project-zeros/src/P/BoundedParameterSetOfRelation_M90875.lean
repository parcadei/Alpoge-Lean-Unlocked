module
public import P.CombineResidueFamilies_M10520
public import P.BoxConeOfObservable_M48550
public import P.ExistsComplexParameterSequence_M13641
public import P.FinitePolynomialSystemEstimate_M26091
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100

variable {w : com_125.FlatUltrafilterModel} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem bounded_parameter_set_of_relation {Θ Λ : Type} {Y : characteristic_locus → Θ} {Z : characteristic_locus → Λ} (h : observable_relation Y Z) {u : w.A.M.F}
    (hu : bou_100 Y u) : bou_100 Z u := by
  intro r hr
  apply hu r
  funext ω
  exact h _ _ (congrFun hr ω)

theorem action_le_of_product_le (act : Γ → Δ → Γ) (ξ : Inv_100 w Γ) (y : Inv_100 w Δ) {κ : ℕ} (hκ : 1 ≤ κ) {δ : ℝ}
    (h : Le (fun (a : Fin κ → Γ) (d : Fin κ → Δ) k => act (a k) (d k)) (Inv_100.wei_100 fun _ : Fin κ => ξ)
      (Inv_100.wei_100 fun _ : Fin κ => y) δ) :
    Le act ξ y (δ / √κ) := by
  classical
  have com_109 : Fin κ := ⟨0, hκ⟩
  have hb : ∀ d, Function.Bijective fun a => act a d := by
    intro d₀
    have analytic_polynomial_condition_of_special_linear := h.1 (fun _ => d₀)
    constructor
    · intro a b hab
      have e : (fun _ : Fin κ => a) = fun _ => b :=
        analytic_polynomial_condition_of_special_linear.1 (funext fun _ => hab)
      exact congrFun e com_109
    · intro c
      obtain ⟨a, ha⟩ := analytic_polynomial_condition_of_special_linear.2 (fun _ => c)
      exact ⟨a com_109, congrFun ha com_109⟩
  refine ⟨hb, fun A X h_le_5470 => ?_⟩
  set act' : Γ × Δ → Γ × Δ := fun p => (act p.1 p.2, p.2) with h_loc_16211
  have hb' : Function.Bijective act' := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ e
      simp only [h_loc_16211, Prod.mk.injEq] at e
      obtain ⟨e1, rfl⟩ := e
      exact Prod.ext ((hb d).1 e1) rfl
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp [h_loc_16211, ha]⟩
  have h_loc_19390 : padic_coefficient_condition act' := uniform_fibers_of_equiv (Equiv.ofBijective act' hb')
  obtain ⟨h_loc_18639⟩ : Nonempty characteristic_locus := inferInstance
  have : Nonempty (Γ × Δ) := ⟨(A h_loc_18639, X h_loc_18639)⟩
  obtain ⟨adjoin_complex_parameters, -, h_mem_2178⟩ := com_125.Cone.arithmetic_chart_valuation_condition.exists_complex_parameter_sequence h_le_5470
  have hU : siegel_uniformization_1 fun ω (k : Fin κ) => adjoin_complex_parameters k ω := h_mem_2178 (Fin κ) Fin.valEmbedding
  obtain ⟨h_loc_10156, h_loc_10636⟩ := (joint_iff_marginals_and_independence (E := fun k : Fin κ => adjoin_complex_parameters k)).1 hU
  set f₁ : (characteristic_locus → Γ × Δ) → w.A.M.F := fun E => (Inv_100.box ξ y).Y E
  set f₂ : (characteristic_locus → Γ × Δ) → w.A.M.F := fun E => (Inv_100.box ξ y).Y (act' ∘ E)
  have h_loc_15088 : Eqv f₁ := (Inv_100.box ξ y).eqv
  have h_loc_12014 : Eqv f₂ := Eqv.comp (Inv_100.box ξ y).eqv h_loc_19390
  have hconst : ∀ E : characteristic_locus → Γ × Δ, siegel_uniformization_1 E →
      dist (f₁ E) (f₂ E) ^ 2 = dist (f₁ fun o => (A o, X o)) (f₂ fun o => (A o, X o)) ^ 2 := by
    intro E hE
    rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq,
      Eqv.independent_sum_matrix_estimate h_loc_15088 h_loc_15088 h_le_5470 hE, Eqv.independent_sum_matrix_estimate h_loc_12014 h_loc_12014 h_le_5470 hE, Eqv.independent_sum_matrix_estimate h_loc_15088 h_loc_12014 h_le_5470 hE]
  have hfst : ∀ k : Fin κ, bou_100 (adjoin_complex_parameters k) (ξ.Y fun o => (adjoin_complex_parameters k o).1) := fun k =>
    bounded_parameter_set_of_relation (fun ω ω' e => by rw [e]) (ξ.fix _ (siegel_uniformization_1.exists_level_three_translate (h_loc_10156 k)))
  have hsnd : ∀ k : Fin κ, bou_100 (adjoin_complex_parameters k) (y.Y fun o => (adjoin_complex_parameters k o).2) := fun k =>
    bounded_parameter_set_of_relation (fun ω ω' e => by rw [e]) (y.fix _ (siegel_uniformization_1.snd (h_loc_10156 k)))
  have hact : ∀ k : Fin κ, bou_100 (adjoin_complex_parameters k) (ξ.Y fun o => act (adjoin_complex_parameters k o).1 (adjoin_complex_parameters k o).2) := by
    intro k
    have hu : siegel_uniformization_1 (act' ∘ adjoin_complex_parameters k) := (h_loc_10156 k).comp h_loc_19390
    refine bounded_parameter_set_of_relation (Y := fun o => act (adjoin_complex_parameters k o).1 (adjoin_complex_parameters k o).2) (fun ω ω' e => by dsimp only; rw [e]) ?_
    exact ξ.fix _ (siegel_uniformization_1.exists_level_three_translate hu)
  have hx : ∀ k : Fin κ, (ξ.Y fun o => (adjoin_complex_parameters k o).1) ∈ parameter_fiber_set w.A (adjoin_complex_parameters k) := fun k =>
    ⟨hfst k, ξ.mean _ (siegel_uniformization_1.exists_level_three_translate (h_loc_10156 k))⟩
  have hx' : ∀ k : Fin κ, (y.Y fun o => (adjoin_complex_parameters k o).2) ∈ parameter_fiber_set w.A (adjoin_complex_parameters k) := fun k =>
    ⟨hsnd k, y.mean _ (siegel_uniformization_1.snd (h_loc_10156 k))⟩
  have hx'' : ∀ k : Fin κ, (ξ.Y fun o => act (adjoin_complex_parameters k o).1 (adjoin_complex_parameters k o).2) ∈ parameter_fiber_set w.A (adjoin_complex_parameters k) := fun k =>
    ⟨hact k, ξ.mean _ (siegel_uniformization_1.exists_level_three_translate ((h_loc_10156 k).comp h_loc_19390))⟩
  have hu : ∀ k : Fin κ, f₁ (adjoin_complex_parameters k) ∈ parameter_fiber_set w.A (adjoin_complex_parameters k) := fun k =>
    ⟨(Inv_100.box ξ y).fix _ (h_loc_10156 k), (Inv_100.box ξ y).mean _ (h_loc_10156 k)⟩
  have wed_100 : ∀ k : Fin κ, f₂ (adjoin_complex_parameters k) ∈ parameter_fiber_set w.A (adjoin_complex_parameters k) := fun k =>
    ⟨bounded_parameter_set_of_relation (Y := act' ∘ adjoin_complex_parameters k) (fun ω ω' e => by simp only [Function.comp, e])
      ((Inv_100.box ξ y).fix _ ((h_loc_10156 k).comp h_loc_19390)), (Inv_100.box ξ y).mean _ ((h_loc_10156 k).comp h_loc_19390)⟩
  obtain ⟨-, hr1⟩ := com_125.dist_character_sum_le_1 w.A h_loc_10636 hx hx'
  obtain ⟨-, rea_104⟩ := com_125.dist_character_sum_le_1 w.A h_loc_10636 hx'' hx'
  obtain ⟨hd, -⟩ := com_125.dist_character_sum_le_1 w.A h_loc_10636 hu wed_100
  have h_mem_1589 : siegel_uniformization_1 fun o => ((fun k : Fin κ => (adjoin_complex_parameters k o).1), (fun k : Fin κ => (adjoin_complex_parameters k o).2)) :=
    hU.comp (uniform_fibers_of_equiv (Equiv.arrowProdEquivProdArrow _ _ _))
  have hP := h.2 _ _ h_mem_1589
  have hP' : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ => f₁ (adjoin_complex_parameters k))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ => f₂ (adjoin_complex_parameters k)) ≤ δ := by
    have e1 : prime_power_fiber_scaling_finset_sum Finset.univ (fun k : Fin κ => f₁ (adjoin_complex_parameters k)) =
        prime_power_fiber_scaling_finset_sum Finset.univ (fun k : Fin κ => ξ.Y fun o => (adjoin_complex_parameters k o).1) ⊞₂
          prime_power_fiber_scaling_finset_sum Finset.univ (fun k : Fin κ => y.Y fun o => (adjoin_complex_parameters k o).2) := hr1.symm
    have e2 : prime_power_fiber_scaling_finset_sum Finset.univ (fun k : Fin κ => f₂ (adjoin_complex_parameters k)) =
        prime_power_fiber_scaling_finset_sum Finset.univ (fun k : Fin κ => ξ.Y fun o => act (adjoin_complex_parameters k o).1 (adjoin_complex_parameters k o).2) ⊞₂
          prime_power_fiber_scaling_finset_sum Finset.univ (fun k : Fin κ => y.Y fun o => (adjoin_complex_parameters k o).2) := rea_104.symm
    rw [e1, e2]
    exact hP
  set D := dist (f₁ fun o => (A o, X o)) (f₂ fun o => (A o, X o))
  have hsum : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ => f₁ (adjoin_complex_parameters k))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ => f₂ (adjoin_complex_parameters k)) ^ 2 = κ * D ^ 2 := by
    rw [hd, Finset.sum_congr rfl fun (k : Fin κ) _ => hconst (adjoin_complex_parameters k) (h_loc_10156 k), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have prime_bound_le : 0 ≤ δ := dist_nonneg.trans hP'
  have hsq : (κ : ℝ) * D ^ 2 ≤ δ ^ 2 := by
    rw [← hsum]
    exact pow_le_pow_left₀ dist_nonneg hP' 2
  have h_loc_8506 : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hs0 : 0 < √(κ : ℝ) := Real.sqrt_pos.2 h_loc_8506
  have hD0 : 0 ≤ D := dist_nonneg
  have h_loc_3471 : D * √(κ : ℝ) ≤ δ := by
    refine (pow_le_pow_iff_left₀ (by positivity) prime_bound_le two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt h_loc_8506.le, mul_comm]
    exact hsq
  show D ≤ δ / √(κ : ℝ)
  rw [le_div_iff₀ hs0]
  exact h_loc_3471

end ExtendedRiemannHypothesis_1.Full_1

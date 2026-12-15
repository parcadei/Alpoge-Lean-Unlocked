module

public import P.BijectiveAffineEvaluation_M18135
public import P.MemWindowOfWeightNeZero_M10509

@[expose] public section

namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition

open Real MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

structure AdditivePairingLaws (Φ : (G → ℝ → ℝ) → (G → ℝ → ℝ) → ℝ) : Prop where
  sum_left : ∀ {ι : Type} (s : Finset ι) (f : ι → G → ℝ → ℝ) (g : G → ℝ → ℝ),
    (∀ i ∈ s, SublatticeShiftAndTailConditions (f i)) → SublatticeShiftAndTailConditions g → Φ (∑ i ∈ s, f i) g = ∑ i ∈ s, Φ (f i) g
  sum_right : ∀ {ι : Type} (s : Finset ι) (f : G → ℝ → ℝ) (g : ι → G → ℝ → ℝ),
    SublatticeShiftAndTailConditions f → (∀ i ∈ s, SublatticeShiftAndTailConditions (g i)) → Φ f (∑ i ∈ s, g i) = ∑ i ∈ s, Φ f (g i)
  smul_left : ∀ (c : ℝ) (f g : G → ℝ → ℝ), Φ (c • f) g = c * Φ f g
  smul_right : ∀ (c : ℝ) (f g : G → ℝ → ℝ), Φ f (c • g) = c * Φ f g

theorem truncated_pairing_additive (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) : AdditivePairingLaws (truncated_integral_pairing sh K0 T) :=
  ⟨fun s f _ hf hg => truncated_pairing_sum_left sh K0 T s f hf hg,
    fun s _ g hf hg => truncated_pairing_sum_right sh K0 T s hf g hg,
    truncated_pairing_smul_left sh K0 T, truncated_pairing_smul_right sh K0 T⟩

theorem product_integrals_additive (T : ℝ) :
    AdditivePairingLaws (fun f g : G → ℝ → ℝ => interval_log_integral T f * paired_integrals_eq_diagonal T g) := by
  refine ⟨fun s f g hf _ => ?_, fun s f g _ hg => ?_, fun c f g => ?_, fun c f g => ?_⟩
  · simp only [interval_log_integral_sum T s f hf, Finset.sum_mul]
  · simp only [integral_comparison_of_nonneg T s g hg, Finset.mul_sum]
  · simp only [interval_log_integral_smul, mul_assoc]
  · simp only [diagonal_pairing_smul]
    ring

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def marginal_observable (X : F → G → ℝ → ℝ) : G → ℝ → ℝ :=
  (Fintype.card F : ℝ)⁻¹ • ∑ u, X u

noncomputable def paired_integrand (e : ι → F) (X : ι → F → G → ℝ → ℝ) (norm_bound_operator_action : F × F) : G → ℝ → ℝ :=
  ∑ i, X i (norm_bound_operator_action.1 * e i + norm_bound_operator_action.2)

noncomputable def pair_integral (Φ : F × F → ℝ) : ℝ :=
  ((Fintype.card F : ℝ)⁻¹) ^ 2 * ∑ norm_bound_operator_action, Φ norm_bound_operator_action

theorem pairing_diagonal_finite_sum_bound {Φ : (G → ℝ → ℝ) → (G → ℝ → ℝ) → ℝ} (hΦ : AdditivePairingLaws Φ) (e : ι → F)
    (he : Function.Injective e) (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, SublatticeShiftAndTailConditions (X i u)) :
    pair_integral (fun norm_bound_operator_action => Φ (paired_integrand e X norm_bound_operator_action) (paired_integrand e X norm_bound_operator_action)) =
      Φ (∑ i, marginal_observable (X i)) (∑ i, marginal_observable (X i)) - ∑ i, Φ (marginal_observable (X i)) (marginal_observable (X i)) +
        ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, Φ (X i u) (X i u) := by
  classical
  set c : ℝ := (Fintype.card F : ℝ) with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact_mod_cast Fintype.card_ne_zero
  have hY : ∀ norm_bound_operator_action : F × F, ∀ i, SublatticeShiftAndTailConditions (X i (norm_bound_operator_action.1 * e i + norm_bound_operator_action.2)) := fun norm_bound_operator_action i => hX _ _
  have hm : ∀ i, SublatticeShiftAndTailConditions (marginal_observable (X i)) := fun i =>
    (bounded_sum_absolute_value_sum Finset.univ (X i) fun u _ => hX i u).smul _
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ norm_bound_operator_action : F × F, Φ (paired_integrand e X norm_bound_operator_action) (paired_integrand e X norm_bound_operator_action) =
      ∑ i, ∑ j, Φ (X i (norm_bound_operator_action.1 * e i + norm_bound_operator_action.2)) (X j (norm_bound_operator_action.1 * e j + norm_bound_operator_action.2)) := by
    intro norm_bound_operator_action
    unfold paired_integrand
    rw [hΦ.sum_left _ _ _ (fun i _ => hY norm_bound_operator_action i) (bounded_sum_absolute_value_sum _ _ fun j _ => hY norm_bound_operator_action j)]
    exact Finset.sum_congr rfl fun i _ =>
      hΦ.sum_right _ _ _ (hY norm_bound_operator_action i) (fun j _ => hY norm_bound_operator_action j)
  have hmm : ∀ i j, Φ (marginal_observable (X i)) (marginal_observable (X j)) =
      c⁻¹ * c⁻¹ * ∑ u, ∑ v, Φ (X i u) (X j v) := by
    intro i j
    unfold marginal_observable
    rw [hΦ.smul_left, hΦ.smul_right,
      hΦ.sum_left _ _ _ (fun u _ => hX i u) (bounded_sum_absolute_value_sum _ _ fun v _ => hX j v),
      Finset.sum_congr rfl fun u _ =>
        hΦ.sum_right Finset.univ (X i u) (X j) (hX i u) fun v _ => hX j v]
    ring
  have hsum : Φ (∑ i, marginal_observable (X i)) (∑ i, marginal_observable (X i)) =
      ∑ i, ∑ j, Φ (marginal_observable (X i)) (marginal_observable (X j)) := by
    rw [hΦ.sum_left _ _ _ (fun i _ => hm i) (bounded_sum_absolute_value_sum _ _ fun j _ => hm j)]
    exact Finset.sum_congr rfl fun i _ => hΦ.sum_right _ _ _ (hm i) (fun j _ => hm j)
  unfold pair_integral
  simp only [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  rw [affine_double_sum_eq_diagonal e he (fun i j u v => Φ (X i u) (X j v)), hsum]
  simp only [hmm]
  conv_lhs => rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.mul_sum]
  have key : ∀ j, c⁻¹ ^ 2 * (if i = j then c * ∑ u, Φ (X i u) (X i u)
      else ∑ u, ∑ v, Φ (X i u) (X j v)) =
      c⁻¹ * c⁻¹ * ∑ u, ∑ v, Φ (X i u) (X j v) +
        (if i = j then c⁻¹ * ∑ u, Φ (X i u) (X i u) -
          c⁻¹ * c⁻¹ * ∑ u, ∑ v, Φ (X i u) (X j v) else 0) := by
    intro j
    split_ifs
    · field_simp
      ring
    · ring
  rw [Finset.sum_congr rfl fun j _ => key j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem marginal_support_in_interval {X : F → G → ℝ → ℝ} {A w : ℝ}
    (hA : ∀ u τ v, X u τ v ≠ 0 → A ≤ v ∧ v < A + w) (τ : G) (v : ℝ)
    (h : marginal_observable X τ v ≠ 0) : A ≤ v ∧ v < A + w := by
  have h' : ∑ u, X u τ v ≠ 0 := by
    intro h0
    apply h
    simp [marginal_observable, Finset.sum_apply, h0]
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  exact hA u τ v hu

theorem pairing_of_narrow_support (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (e : ι → F)
    (he : Function.Injective e) (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, SublatticeShiftAndTailConditions (X i u)) {w : ℝ}
    (hw : w ≤ Real.log 2)
    (hA : ∀ i, ∃ A : ℝ, ∀ u τ v, X i u τ v ≠ 0 → A ≤ v ∧ v < A + w) :
    pair_integral (fun norm_bound_operator_action => ExtendedRiemannHypothesis_1.shifted_function_average sh K0 T (paired_integrand e X norm_bound_operator_action)) =
      ExtendedRiemannHypothesis_1.shifted_function_average sh K0 T (∑ i, marginal_observable (X i)) := by
  simp only [shifted_average_eq_diagonal_pairing]
  rw [pairing_diagonal_finite_sum_bound (truncated_pairing_additive sh K0 T) e he X hX]
  have h1 : ∀ i, truncated_integral_pairing sh K0 T (marginal_observable (X i)) (marginal_observable (X i)) = 0 := fun i => by
    obtain ⟨A, hA⟩ := hA i
    exact truncated_pairing_eq_zero sh T hw (marginal_support_in_interval hA) (marginal_support_in_interval hA)
  have h2 : ∀ i u, truncated_integral_pairing sh K0 T (X i u) (X i u) = 0 := fun i u => by
    obtain ⟨A, hA⟩ := hA i
    exact truncated_pairing_eq_zero sh T hw (hA u) (hA u)
  simp [h1, h2]

theorem pairing_eq_product_integrals (T : ℝ) (hT : 0 ≤ T) (e : ι → F) (he : Function.Injective e)
    (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, SublatticeShiftAndTailConditions (X i u)) (hpos : ∀ i u τ v, 0 ≤ X i u τ v) :
    pair_integral (fun norm_bound_operator_action => interval_log_integral T (paired_integrand e X norm_bound_operator_action) * paired_integrals_eq_diagonal T (paired_integrand e X norm_bound_operator_action)) ≤
      interval_log_integral T (∑ i, marginal_observable (X i)) * paired_integrals_eq_diagonal T (∑ i, marginal_observable (X i)) +
        ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, interval_log_integral T (X i u) * paired_integrals_eq_diagonal T (X i u) := by
  rw [pairing_diagonal_finite_sum_bound (product_integrals_additive T) e he X hX]
  have hm : ∀ i τ v, 0 ≤ marginal_observable (X i) τ v := fun i τ v => by
    simp only [marginal_observable, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => hpos i u τ v)
  have hd : 0 ≤ ∑ i, interval_log_integral T (marginal_observable (X i)) * paired_integrals_eq_diagonal T (marginal_observable (X i)) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ ?_
    · exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT
        fun v _ => mul_nonneg (hm i τ v) (Real.exp_pos _).le
    · exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT
        fun v _ => hm i τ v
  linarith

end ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition

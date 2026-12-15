module

public import P.ContinuousDifferentialCondition_M81803
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Polynomial Filter Topology

private theorem exists_polynomial_growth_bound_eval {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    ∃ (K : ℝ) (e : ℕ), 0 ≤ K ∧
      ∀ s : Fin d → ℂ, ‖MvPolynomial.eval s p‖ ≤ K * (1 + ‖s‖) ^ e := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, 0, norm_nonneg _, fun s => by simp⟩
  | add p q hp hq =>
    obtain ⟨K₁, e₁, hK₁, h₁⟩ := hp
    obtain ⟨K₂, e₂, hK₂, h₂⟩ := hq
    refine ⟨K₁ + K₂, e₁ + e₂, add_nonneg hK₁ hK₂, fun s => ?_⟩
    have hs : (1 : ℝ) ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)
    have k₁ : (1 + ‖s‖) ^ e₁ ≤ (1 + ‖s‖) ^ (e₁ + e₂) := pow_le_pow_right₀ hs (by omega)
    have k₂ : (1 + ‖s‖) ^ e₂ ≤ (1 + ‖s‖) ^ (e₁ + e₂) := pow_le_pow_right₀ hs (by omega)
    calc ‖MvPolynomial.eval s (p + q)‖
        ≤ ‖MvPolynomial.eval s p‖ + ‖MvPolynomial.eval s q‖ := by
          rw [map_add]; exact norm_add_le _ _
      _ ≤ K₁ * (1 + ‖s‖) ^ e₁ + K₂ * (1 + ‖s‖) ^ e₂ := add_le_add (h₁ s) (h₂ s)
      _ ≤ K₁ * (1 + ‖s‖) ^ (e₁ + e₂) + K₂ * (1 + ‖s‖) ^ (e₁ + e₂) :=
          add_le_add (mul_le_mul_of_nonneg_left k₁ hK₁) (mul_le_mul_of_nonneg_left k₂ hK₂)
      _ = (K₁ + K₂) * (1 + ‖s‖) ^ (e₁ + e₂) := by ring
  | mul_X p i hp =>
    obtain ⟨K, e, hK, h⟩ := hp
    refine ⟨K, e + 1, hK, fun s => ?_⟩
    have hsi : ‖s i‖ ≤ 1 + ‖s‖ :=
      (norm_le_pi_norm s i).trans (le_add_of_nonneg_left zero_le_one)
    calc ‖MvPolynomial.eval s (p * MvPolynomial.X i)‖
        = ‖MvPolynomial.eval s p‖ * ‖s i‖ := by simp
      _ ≤ K * (1 + ‖s‖) ^ e * (1 + ‖s‖) :=
          mul_le_mul (h s) hsi (norm_nonneg _) (by positivity)
      _ = K * (1 + ‖s‖) ^ (e + 1) := by ring

private theorem norm_root_le_one_add_sum_norm_coeff {p : ℂ[X]} (hp : p.Monic) {y : ℂ} (hy : p.IsRoot y) :
    ‖y‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  have hb : Polynomial.cauchyBound p ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ := by
    rw [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one, add_comm]
    gcongr
    exact Finset.sup_le fun i hi =>
      Finset.single_le_sum (f := fun i => ‖p.coeff i‖₊) (fun _ _ => by positivity) hi
  have h := NNReal.coe_le_coe.mpr ((hy.norm_lt_cauchyBound hp.ne_zero).le.trans hb)
  simpa using h

private theorem exists_polynomial_growth_bound_coeff_sum {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ∃ (K : ℝ) (e : ℕ), 0 ≤ K ∧ ∀ s : Fin d → ℂ,
      1 + ∑ i ∈ Finset.range F.natDegree, ‖MvPolynomial.eval s (F.coeff i)‖ ≤
        K * (1 + ‖s‖) ^ e := by
  choose K e hK h using fun i => exists_polynomial_growth_bound_eval (F.coeff i)
  refine ⟨1 + ∑ i ∈ Finset.range F.natDegree, K i, ∑ i ∈ Finset.range F.natDegree, e i,
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hK i), fun s => ?_⟩
  have hs : (1 : ℝ) ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)
  have hE : ∀ i ∈ Finset.range F.natDegree,
      (1 + ‖s‖) ^ e i ≤ (1 + ‖s‖) ^ (∑ i ∈ Finset.range F.natDegree, e i) := fun i hi =>
    pow_le_pow_right₀ hs (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
  have h1 : (1 : ℝ) ≤ (1 + ‖s‖) ^ (∑ i ∈ Finset.range F.natDegree, e i) := one_le_pow₀ hs
  have h2 : ∑ i ∈ Finset.range F.natDegree, ‖MvPolynomial.eval s (F.coeff i)‖ ≤
      (∑ i ∈ Finset.range F.natDegree, K i) *
        (1 + ‖s‖) ^ (∑ i ∈ Finset.range F.natDegree, e i) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi =>
      (h i s).trans (mul_le_mul_of_nonneg_left (hE i hi) (hK i))
  rw [add_mul, one_mul]
  exact add_le_add h1 h2

private theorem polynomial_evaluation_eq_sum {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) :
    chart_pair_evaluation F s y =
      ∑ i ∈ Finset.range (F.natDegree + 1), MvPolynomial.eval s (F.coeff i) * y ^ i := by
  rw [chart_pair_evaluation, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
  simp only [coeff_map]

private theorem cont_diff_chart_pair {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ContDiff ℂ 1 (fun p : (Fin d → ℂ) × ℂ => chart_pair_evaluation F p.1 p.2) := by
  simp only [polynomial_evaluation_eq_sum]
  refine ContDiff.sum fun i _ => ContDiff.mul ?_ (contDiff_snd.pow i)
  have h : ContDiff ℂ 1 (fun s : Fin d → ℂ => MvPolynomial.eval s (F.coeff i)) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (AnalyticOnNhd.eval_mvPolynomial (F.coeff i) x (Set.mem_univ x)).contDiffAt
  exact h.comp contDiff_fst

private theorem exists_differentiable_simple_root_branch {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s₀ : Fin d → ℂ) (y₀ : ℂ) (h₀ : chart_pair_evaluation F s₀ y₀ = 0)
    (has_deriv_at_radial_eval : ((F.map (MvPolynomial.eval s₀)).derivative).eval y₀ ≠ 0) :
    ∃ g : (Fin d → ℂ) → ℂ, g s₀ = y₀ ∧ DifferentiableAt ℂ g s₀ ∧
      ∀ᶠ s in 𝓝 s₀, chart_pair_evaluation F s (g s) = 0 := by
  set G : (Fin d → ℂ) × ℂ → ℂ := fun p => chart_pair_evaluation F p.1 p.2 with h_loc_7129
  set Φ : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ := fun p => (p.1, G p) with h_arg_2180
  have hco_100 : ContDiff ℂ 1 G := cont_diff_chart_pair F
  have h_cont_19 : ContDiffAt ℂ 1 Φ (s₀, y₀) := (contDiff_fst.prodMk hco_100).contDiffAt
  have h_loc_19712 : HasFDerivAt G (fderiv ℂ G (s₀, y₀)) (s₀, y₀) :=
    (hco_100.differentiable one_ne_zero _).hasFDerivAt
  set L : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ (Fin d → ℂ) ℂ).prod (fderiv ℂ G (s₀, y₀)) with h_loc_21268
  have h_cont_57 : HasFDerivAt Φ L (s₀, y₀) := hasFDerivAt_fst.prodMk h_loc_19712
  have h_loc_17868 : fderiv ℂ G (s₀, y₀) (0, 1) =
      ((F.map (MvPolynomial.eval s₀)).derivative).eval y₀ := by
    have h1 : HasFDerivAt (fun y : ℂ => G (s₀, y))
        ((fderiv ℂ G (s₀, y₀)).comp (ContinuousLinearMap.inr ℂ (Fin d → ℂ) ℂ)) y₀ :=
      h_loc_19712.comp y₀ (hasFDerivAt_prodMk_right s₀ y₀)
    have h2 : HasDerivAt (fun y : ℂ => G (s₀, y))
        (((F.map (MvPolynomial.eval s₀)).derivative).eval y₀) y₀ :=
      Polynomial.hasDerivAt (F.map (MvPolynomial.eval s₀)) y₀
    have := h1.hasDerivAt.unique h2
    simpa using this
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun v wed_100 => ?_
    obtain ⟨u, w⟩ := v
    have hu : u = 0 := by simpa [h_loc_21268] using congrArg Prod.fst wed_100
    subst hu
    have h2 : fderiv ℂ G (s₀, y₀) (0, w) = 0 := by simpa [h_loc_21268] using congrArg Prod.snd wed_100
    have hw : ((0 : Fin d → ℂ), w) = w • ((0 : Fin d → ℂ), (1 : ℂ)) := by simp
    rw [hw, map_smul, h_loc_17868, smul_eq_mul] at h2
    have : w = 0 := (mul_eq_zero.mp h2).resolve_right has_deriv_at_radial_eval
    simp [this]
  let f' : ((Fin d → ℂ) × ℂ) ≃L[ℂ] ((Fin d → ℂ) × ℂ) :=
    (LinearEquiv.ofInjectiveEndo (L : ((Fin d → ℂ) × ℂ) →ₗ[ℂ] ((Fin d → ℂ) × ℂ))
      hinj).toContinuousLinearEquiv
  have hf' : (f' : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ)) = L := by
    ext v <;> rfl
  have hs : HasStrictFDerivAt Φ (f' : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ)) (s₀, y₀) :=
    h_cont_19.hasStrictFDerivAt' (hf' ▸ h_cont_57) one_ne_zero
  have h_loc_3015 : Φ (s₀, y₀) = (s₀, 0) := by simp [h_arg_2180, h_loc_7129, h₀]
  have h_loc_2541 := hs.localInverse_apply_image
  have h_loc_19365 := hs.to_localInverse
  have exi_115 := hs.eventually_right_inverse
  rw [h_loc_3015] at h_loc_2541 h_loc_19365 exi_115
  refine ⟨fun s => (hs.localInverse Φ f' (s₀, y₀) (s, 0)).2, by simp [h_loc_2541], ?_, ?_⟩
  · have combine_arithmetic_bounds : DifferentiableAt ℂ (fun s : Fin d → ℂ => (s, (0 : ℂ))) s₀ :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact (h_loc_19365.differentiableAt.comp s₀ combine_arithmetic_bounds).snd
  · have ht : Tendsto (fun s : Fin d → ℂ => (s, (0 : ℂ))) (𝓝 s₀) (𝓝 (s₀, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto s₀
    filter_upwards [ht.eventually exi_115] with s hs'
    have h1 := congrArg Prod.fst hs'
    have h2 := congrArg Prod.snd hs'
    simp only [h_arg_2180, h_loc_7129] at h1 h2
    rw [h1] at h2
    exact h2

private def fiber_roots {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (u : Set ((Fin d → ℂ) × ℂ)) (s : Fin d → ℂ) : Finset ℂ :=
  open scoped Classical in
  (F.map (MvPolynomial.eval s)).roots.toFinset.filter fun y => (s, y) ∈ u

private def fiber_polynomial {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (u : Set ((Fin d → ℂ) × ℂ)) (s : Fin d → ℂ) : ℂ[X] :=
  ∏ y ∈ fiber_roots F u s, (X - C y)

private theorem analytic_specialization_of_separable {d : ℕ} {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (h_monic_17 : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, MvPolynomial.eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    (s : Fin d → ℂ) (hs : MvPolynomial.eval s D ≠ 0) :
    (F.map (MvPolynomial.eval s)).roots.toFinset.card = F.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots (hsep s hs)),
    IsAlgClosed.card_roots_eq_natDegree, h_monic_17.natDegree_map]

private theorem differentiable_at_coeff_prod_linear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (I : Finset ℂ) (a : ℂ → E → ℂ) {s₀ : E}
    (ha : ∀ y ∈ I, DifferentiableAt ℂ (a y) s₀) (j : ℕ) :
    DifferentiableAt ℂ (fun s => (∏ y ∈ I, (X - C (a y s))).coeff j) s₀ := by
  classical
  induction I using Finset.induction_on generalizing j with
  | empty => simp only [Finset.prod_empty]; exact differentiableAt_const _
  | @insert y I hy ih =>
    have ih' := fun j => ih (fun z hz => ha z (Finset.mem_insert_of_mem hz)) j
    have hay := ha y (Finset.mem_insert_self y I)
    simp only [Finset.prod_insert hy]
    cases j with
    | zero =>
      simp only [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub]
      exact (hay.fun_mul (ih' 0)).fun_neg
    | succ j =>
      simp only [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
      exact (ih' j).fun_sub (hay.fun_mul (ih' (j + 1)))

private theorem separable_root_locus_partition {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (D : MvPolynomial (Fin d) ℂ) (h_monic_17 : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, MvPolynomial.eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    (u v : Set ((Fin d → ℂ) × ℂ)) (hu : IsOpen u) (wed_100 : IsOpen v)
    (hcov : {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 D ≠ 0 ∧ chart_pair_evaluation F p.1 p.2 = 0} ⊆ u ∪ v)
    (hdis : ∀ p : (Fin d → ℂ) × ℂ, MvPolynomial.eval p.1 D ≠ 0 → chart_pair_evaluation F p.1 p.2 = 0 →
      p ∈ u → p ∉ v)
    (s₀ : Fin d → ℂ) (hs₀ : MvPolynomial.eval s₀ D ≠ 0) :
    ∃ (I : Finset ℂ) (g : ℂ → (Fin d → ℂ) → ℂ), (∀ y ∈ I, DifferentiableAt ℂ (g y) s₀) ∧
      ∀ᶠ s in 𝓝 s₀, fiber_roots F u s = I.image (fun y => g y s) ∧
        Set.InjOn (fun y => g y s) I := by
  classical
  set R₀ := (F.map (MvPolynomial.eval s₀)).roots.toFinset with hR₀
  have scaled_root_bound : ∀ y ∈ R₀, chart_pair_evaluation F s₀ y = 0 := fun y hy => by
    rw [hR₀, Multiset.mem_toFinset, mem_roots (h_monic_17.map _).ne_zero] at hy
    exact hy
  have has_deriv_at_radial_eval : ∀ y ∈ R₀, ((F.map (MvPolynomial.eval s₀)).derivative).eval y ≠ 0 := fun y hy => by
    have := (hsep s₀ hs₀).eval₂_derivative_ne_zero (RingHom.id ℂ) (x := y)
      (by rw [eval₂_id]; exact scaled_root_bound y hy)
    rwa [eval₂_id] at this
  have h_loc_19016 : ∀ y, ∃ g : (Fin d → ℂ) → ℂ, y ∈ R₀ →
      g s₀ = y ∧ DifferentiableAt ℂ g s₀ ∧ ∀ᶠ s in 𝓝 s₀, chart_pair_evaluation F s (g s) = 0 := by
    intro y
    by_cases hy : y ∈ R₀
    · obtain ⟨g, h1, h2, h3⟩ := exists_differentiable_simple_root_branch F s₀ y (scaled_root_bound y hy) (has_deriv_at_radial_eval y hy)
      exact ⟨g, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => y, fun h => absurd h hy⟩
  choose g hg using h_loc_19016
  have hU : ∀ᶠ s in 𝓝 s₀, MvPolynomial.eval s D ≠ 0 :=
    (MvPolynomial.continuous_eval D).continuousAt.eventually_ne hs₀
  have hA : ∀ᶠ s in 𝓝 s₀, ∀ y ∈ R₀, chart_pair_evaluation F s (g y s) = 0 :=
    (eventually_all_finset R₀).mpr fun y hy => (hg y hy).2.2
  have hB : ∀ᶠ s in 𝓝 s₀, ∀ y ∈ R₀, ∀ y' ∈ R₀, y ≠ y' → g y s ≠ g y' s := by
    refine (eventually_all_finset R₀).mpr fun y hy =>
      (eventually_all_finset R₀).mpr fun y' hy' => ?_
    by_cases h_loc_7969 : y = y'
    · exact Eventually.of_forall fun _ h => absurd h_loc_7969 h
    · have hc : ContinuousAt (fun s => g y s - g y' s) s₀ :=
        (hg y hy).2.1.continuousAt.sub (hg y' hy').2.1.continuousAt
      have eva_108 : g y s₀ - g y' s₀ ≠ 0 := by
        rw [(hg y hy).1, (hg y' hy').1]; exact sub_ne_zero.mpr h_loc_7969
      filter_upwards [hc.eventually_ne eva_108] with s hs
      exact fun _ => sub_ne_zero.mp hs
  have h_mem_1760 : ∀ y ∈ R₀, Tendsto (fun s => (s, g y s)) (𝓝 s₀) (𝓝 (s₀, y)) := fun y hy => by
    refine Tendsto.prodMk_nhds tendsto_id ?_
    have := (hg y hy).2.1.continuousAt.tendsto
    rwa [(hg y hy).1] at this
  have hC : ∀ᶠ s in 𝓝 s₀, ∀ y ∈ R₀,
      ((s₀, y) ∈ u → (s, g y s) ∈ u) ∧ ((s₀, y) ∉ u → (s, g y s) ∈ v) := by
    refine (eventually_all_finset R₀).mpr fun y hy => ?_
    by_cases h_loc_99 : (s₀, y) ∈ u
    · filter_upwards [(h_mem_1760 y hy).eventually (hu.mem_nhds h_loc_99)] with s hs
      exact ⟨fun _ => hs, fun h => absurd h_loc_99 h⟩
    · have hmem : (s₀, y) ∈
          {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 D ≠ 0 ∧ chart_pair_evaluation F p.1 p.2 = 0} :=
        ⟨hs₀, scaled_root_bound y hy⟩
      have hyv : (s₀, y) ∈ v := (hcov hmem).resolve_left h_loc_99
      filter_upwards [(h_mem_1760 y hy).eventually (wed_100.mem_nhds hyv)] with s hs
      exact ⟨fun h => absurd h h_loc_99, fun _ => hs⟩
  refine ⟨R₀.filter fun y => (s₀, y) ∈ u, g,
    fun y hy => (hg y (Finset.mem_filter.mp hy).1).2.1, ?_⟩
  filter_upwards [hU, hA, hB, hC] with s hsU hsA hsB hsC
  have hinj : Set.InjOn (fun y => g y s) R₀ := fun y hy y' hy' h => by
    by_contra eva_108
    exact hsB y hy y' hy' eva_108 h
  have hsub : R₀.image (fun y => g y s) ⊆ (F.map (MvPolynomial.eval s)).roots.toFinset := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, mem_roots (h_monic_17.map _).ne_zero]
    exact hsA y hy
  have hcard : (F.map (MvPolynomial.eval s)).roots.toFinset.card ≤
      (R₀.image fun y => g y s).card := by
    rw [Finset.card_image_of_injOn hinj, analytic_specialization_of_separable h_monic_17 hsep s hsU,
      hR₀, analytic_specialization_of_separable h_monic_17 hsep s₀ hs₀]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  refine ⟨?_, hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))⟩
  rw [fiber_roots, ← heq, Finset.filter_image]
  congr 1
  apply Finset.filter_congr
  intro y hy
  constructor
  · intro h
    by_contra h_loc_99
    exact hdis (s, g y s) hsU (hsA y hy) h ((hsC y hy).2 h_loc_99)
  · exact (hsC y hy).1

private theorem polynomial_eq_on_principal_open {d : ℕ} {D p q : MvPolynomial (Fin d) ℂ} (hD : D ≠ 0)
    (h : ∀ s : Fin d → ℂ, MvPolynomial.eval s D ≠ 0 →
      MvPolynomial.eval s p = MvPolynomial.eval s q) : p = q := by
  have h' : (p - q) * D = 0 := MvPolynomial.funext fun s => by
    by_cases hs : MvPolynomial.eval s D = 0
    · simp [hs]
    · simp [h s hs]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hD)

private theorem separable_root_locus_component {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (D : MvPolynomial (Fin d) ℂ) (h_monic_17 : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, MvPolynomial.eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    (u : Set ((Fin d → ℂ) × ℂ)) (s : Fin d → ℂ) (hs : MvPolynomial.eval s D ≠ 0) (j : ℕ) :
    ‖(fiber_polynomial F u s).coeff j‖ ≤
      (2 * (1 + ∑ i ∈ Finset.range F.natDegree, ‖MvPolynomial.eval s (F.coeff i)‖)) ^
        F.natDegree := by
  classical
  set B := 1 + ∑ i ∈ Finset.range F.natDegree, ‖MvPolynomial.eval s (F.coeff i)‖ with hB
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have h_monic_39 : (fiber_polynomial F u s).Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have exists_weighted_homogeneous_monic_relation : (fiber_polynomial F u s).natDegree = (fiber_roots F u s).card := by
    rw [fiber_polynomial, Finset.prod_eq_multiset_prod, natDegree_multiset_prod_X_sub_C_eq_card]
    rfl
  have hcard : (fiber_roots F u s).card ≤ F.natDegree := by
    rw [← analytic_specialization_of_separable h_monic_17 hsep s hs, fiber_roots]
    exact Finset.card_filter_le _ _
  have hroots : ∀ z ∈ ((fiber_polynomial F u s).map (RingHom.id ℂ)).roots, ‖z‖ ≤ B := by
    intro z hz
    rw [Polynomial.map_id, fiber_polynomial, roots_prod_X_sub_C] at hz
    have hz' := (Finset.mem_filter.mp hz).1
    rw [Multiset.mem_toFinset, mem_roots (h_monic_17.map _).ne_zero] at hz'
    have := norm_root_le_one_add_sum_norm_coeff (h_monic_17.map (MvPolynomial.eval s)) hz'
    rw [h_monic_17.natDegree_map] at this
    simpa [coeff_map, hB] using this
  have h := coeff_le_of_roots_le j h_monic_39
    (by rw [Polynomial.map_id]; exact IsAlgClosed.splits _) hroots
  rw [Polynomial.map_id, exists_weighted_homogeneous_monic_relation] at h
  calc ‖(fiber_polynomial F u s).coeff j‖
      ≤ B ^ ((fiber_roots F u s).card - j) * ((fiber_roots F u s).card.choose j) := h
    _ ≤ B ^ F.natDegree * 2 ^ F.natDegree := by
        refine mul_le_mul (pow_le_pow_right₀ hB1 (by omega)) ?_ (by positivity) (by positivity)
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans
          (Nat.pow_le_pow_right (by norm_num) hcard)
    _ = (2 * B) ^ F.natDegree := by rw [mul_pow, mul_comm]

theorem differential_continuity_criterion_holds : differential_continuity_of_smoothness_1 := by
  classical
  intro hconn exists_mvpolynomial_of_bivariate d F D h_monic_17 hirr hD hsep
  replace h_monic_17 : F.Monic := h_monic_17
  have hm1 : 1 ≤ F.natDegree := by
    by_contra h
    exact hirr.not_isUnit (by
      rw [h_monic_17.natDegree_eq_zero.mp (by omega)]; exact isUnit_one)
  refine ⟨?_, ?_⟩
  · have hUne : ∃ s : Fin d → ℂ, MvPolynomial.eval s D ≠ 0 := by
      by_contra h
      exact hD (MvPolynomial.funext fun s => by simpa using not_not.mp (not_exists.mp h s))
    obtain ⟨s, hs⟩ := hUne
    obtain ⟨y, hy⟩ := Complex.exists_root (f := F.map (MvPolynomial.eval s)) (by
      rw [degree_eq_natDegree (h_monic_17.map _).ne_zero, h_monic_17.natDegree_map]; exact_mod_cast hm1)
    exact ⟨(s, y), hs, hy⟩
  intro u v hu wed_100 hcov finite_family_of_valuation_bound intermediate_field_valuation_condition_holds_3
  by_contra eva_108
  have hdis : ∀ p : (Fin d → ℂ) × ℂ, MvPolynomial.eval p.1 D ≠ 0 → chart_pair_evaluation F p.1 p.2 = 0 →
      p ∈ u → p ∉ v := fun p h1 h2 hpu h_loc_17970 => eva_108 ⟨p, ⟨h1, h2⟩, hpu, h_loc_17970⟩
  have hloc := separable_root_locus_partition F D h_monic_17 hsep u v hu wed_100 hcov hdis
  have h_loc_7783 : ∀ j s₀, MvPolynomial.eval s₀ D ≠ 0 →
      DifferentiableAt ℂ (fun s => (fiber_polynomial F u s).coeff j) s₀ := by
    intro j s₀ hs₀
    obtain ⟨I, g, hgd, exi_115⟩ := hloc s₀ hs₀
    refine (differentiable_at_coeff_prod_linear I g hgd j).congr_of_eventuallyEq ?_
    filter_upwards [exi_115] with s hs
    rw [fiber_polynomial, hs.1, Finset.prod_image hs.2]
  obtain ⟨K, e, hK, h_le_5319⟩ := exists_polynomial_growth_bound_coeff_sum F
  have hR : ∀ j, ∃ R : MvPolynomial (Fin d) ℂ, ∀ s : Fin d → ℂ, MvPolynomial.eval s D ≠ 0 →
      (fiber_polynomial F u s).coeff j = MvPolynomial.eval s R := by
    intro j
    refine exists_mvpolynomial_of_bivariate d D (fun s => (fiber_polynomial F u s).coeff j) (e * F.natDegree)
      ((2 * K) ^ F.natDegree) hD (fun s hs => (h_loc_7783 j s hs).continuousAt.continuousWithinAt)
      (fun s w hs => ?_) (fun s hs => ?_)
    · have hq := h_loc_7783 j s hs
      rw [← show s + (0 : ℂ) • w = s by simp] at hq
      exact hq.comp (0 : ℂ) ((differentiableAt_const s).add (differentiableAt_id.smul_const w))
    · refine (separable_root_locus_component F D h_monic_17 hsep u s hs j).trans ?_
      calc (2 * (1 + ∑ i ∈ Finset.range F.natDegree, ‖MvPolynomial.eval s (F.coeff i)‖)) ^
            F.natDegree
          ≤ (2 * (K * (1 + ‖s‖) ^ e)) ^ F.natDegree := by
            gcongr
            exact h_le_5319 s
        _ = (2 * K) ^ F.natDegree * (1 + ‖s‖) ^ (e * F.natDegree) := by
            rw [pow_mul]; ring
  choose R hR using hR
  set P : Polynomial (MvPolynomial (Fin d) ℂ) :=
    ∑ j ∈ Finset.range (F.natDegree + 1), monomial j (R j) with hP
  have h_le_3407 : ∀ s, (fiber_polynomial F u s).natDegree = (fiber_roots F u s).card := fun s => by
    rw [fiber_polynomial, Finset.prod_eq_multiset_prod, natDegree_multiset_prod_X_sub_C_eq_card]
    rfl
  have h_le_1129 : ∀ s, MvPolynomial.eval s D ≠ 0 → (fiber_roots F u s).card ≤ F.natDegree :=
    fun s hs => by
      rw [← analytic_specialization_of_separable h_monic_17 hsep s hs, fiber_roots]
      exact Finset.card_filter_le _ _
  have h_monic_26 : ∀ s, (fiber_polynomial F u s).Monic := fun s =>
    monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have hPQ : ∀ s, MvPolynomial.eval s D ≠ 0 → ∀ j,
      MvPolynomial.eval s (P.coeff j) = (fiber_polynomial F u s).coeff j := by
    intro s hs j
    rw [hP, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hj
    · exact (hR j s hs).symm
    · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by rw [h_le_3407]; have := h_le_1129 s hs; omega)]
  have h_ne_zero_571 : ∀ s₀, MvPolynomial.eval s₀ D ≠ 0 →
      ∀ᶠ s in 𝓝 s₀, (fiber_roots F u s).card = (fiber_roots F u s₀).card := by
    intro s₀ hs₀
    obtain ⟨I, g, -, exi_115⟩ := hloc s₀ hs₀
    have h0 := exi_115.self_of_nhds
    filter_upwards [exi_115] with s hs
    rw [hs.1, h0.1, Finset.card_image_of_injOn hs.2, Finset.card_image_of_injOn h0.2]
  have h_cont_126 : ∀ s₁ s₂, MvPolynomial.eval s₁ D ≠ 0 → MvPolynomial.eval s₂ D ≠ 0 →
      (fiber_roots F u s₁).card = (fiber_roots F u s₂).card := by
    intro s₁ s₂ h₁ h₂
    refine (hconn d D hD).isPreconnected.constant (f := fun s => (fiber_roots F u s).card) ?_ h₁ h₂
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, nhds_discrete ℕ, tendsto_pure]
    exact h_ne_zero_571 s hs
  have h_loc_22096 : ∀ p : (Fin d → ℂ) × ℂ, chart_pair_evaluation F p.1 p.2 = 0 →
      p.2 ∈ (F.map (MvPolynomial.eval p.1)).roots.toFinset :=
    fun p hp => Multiset.mem_toFinset.mpr ((mem_roots (h_monic_17.map _).ne_zero).mpr hp)
  obtain ⟨p₁, ⟨h_arg_6501, h_arg_362⟩, h_arg_13549⟩ := finite_family_of_valuation_bound
  set k := (fiber_roots F u p₁.1).card with hk
  have val_151 : 1 ≤ k := Finset.card_pos.mpr
    ⟨p₁.2, by rw [fiber_roots]; exact Finset.mem_filter.mpr ⟨h_loc_22096 p₁ h_arg_362, h_arg_13549⟩⟩
  have hk' : ∀ s, MvPolynomial.eval s D ≠ 0 → (fiber_roots F u s).card = k :=
    fun s hs => h_cont_126 s p₁.1 hs h_arg_6501
  have h_loc_6280 : P.coeff k = 1 := polynomial_eq_on_principal_open hD fun s hs => by
    rw [hPQ s hs, map_one, ← hk' s hs, ← h_le_3407]
    exact (h_monic_26 s).coeff_natDegree
  have h_loc_7879 : ∀ j, k < j → P.coeff j = 0 := fun j hj => polynomial_eq_on_principal_open hD fun s hs => by
    rw [hPQ s hs, map_zero, coeff_eq_zero_of_natDegree_lt (by rw [h_le_3407, hk' s hs]; exact hj)]
  have hle_118 : P.natDegree ≤ k := natDegree_le_iff_coeff_eq_zero.mpr h_loc_7879
  have h_monic_43 : P.Monic := monic_of_natDegree_le_of_coeff_eq_one k hle_118 h_loc_6280
  have hPdeg : P.natDegree = k :=
    natDegree_eq_of_le_of_coeff_ne_zero hle_118 (by rw [h_loc_6280]; exact one_ne_zero)
  have h_loc_6585 : ∀ s, MvPolynomial.eval s D ≠ 0 → P.map (MvPolynomial.eval s) = fiber_polynomial F u s :=
    fun s hs => Polynomial.ext fun j => by rw [coeff_map]; exact hPQ s hs j
  have h_loc_2748 : ∀ s, fiber_polynomial F u s ∣ F.map (MvPolynomial.eval s) := by
    intro s
    refine dvd_trans ?_ (prod_multiset_X_sub_C_dvd _)
    rw [fiber_polynomial, Finset.prod_eq_multiset_prod]
    refine Multiset.prod_dvd_prod_of_le (Multiset.map_le_map ?_)
    exact (Multiset.le_iff_subset (Finset.nodup _)).mpr fun y hy =>
      Multiset.mem_toFinset.mp (Finset.mem_filter.mp hy).1
  have hdvd : P ∣ F := by
    rw [← modByMonic_eq_zero_iff_dvd h_monic_43]
    refine Polynomial.ext fun j => ?_
    rw [coeff_zero]
    refine polynomial_eq_on_principal_open hD fun s hs => ?_
    rw [map_zero, ← coeff_map, map_modByMonic _ h_monic_43, h_loc_6585 s hs,
      (modByMonic_eq_zero_iff_dvd (h_monic_26 s)).mpr (h_loc_2748 s), coeff_zero]
  obtain ⟨G, hG⟩ := hdvd
  have global_bound_of_local_estimates_1 : k = F.natDegree := by
    rcases hirr.isUnit_or_isUnit hG with h | h
    · have := natDegree_eq_zero_of_isUnit h
      omega
    · have h' := congrArg natDegree hG
      rw [h_monic_43.natDegree_mul' h.ne_zero, natDegree_eq_zero_of_isUnit h, hPdeg] at h'
      omega
  obtain ⟨p₂, ⟨h_arg_9436, h_arg_2281⟩, h_ne_zero_620⟩ := intermediate_field_valuation_condition_holds_3
  have h_loc_12449 : fiber_roots F u p₂.1 = (F.map (MvPolynomial.eval p₂.1)).roots.toFinset :=
    Finset.eq_of_subset_of_card_le (by rw [fiber_roots]; exact Finset.filter_subset _ _)
      (by rw [analytic_specialization_of_separable h_monic_17 hsep _ h_arg_9436, hk' _ h_arg_9436, global_bound_of_local_estimates_1])
  have h_mem_260 : p₂ ∈ u := by
    have := h_loc_22096 p₂ h_arg_2281
    rw [← h_loc_12449, fiber_roots] at this
    exact (Finset.mem_filter.mp this).2
  exact hdis p₂ h_arg_9436 h_arg_2281 h_mem_260 h_ne_zero_620

end w_arith.AbelianHeights_1

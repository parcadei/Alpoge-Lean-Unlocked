module

public import P.ChartFunctionRationalRepresentation_M25486
import P.PolynomialEstimate_M96960
import P.DifferentiabilityProperty_M76317
import P.ContDiffChartPair_M57295
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Polynomial Filter Topology

private theorem chart_eval_eq_sum {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) :
    chart_pair_evaluation F s y =
      ∑ i ∈ Finset.range (F.natDegree + 1), MvPolynomial.eval s (F.coeff i) * y ^ i := by
  rw [chart_pair_evaluation, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
  simp only [coeff_map]

private theorem continuous_polynomial_eval_1 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous (fun p : (Fin d → ℂ) × ℂ => chart_pair_evaluation F p.1 p.2) := by
  simp only [chart_eval_eq_sum]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval (F.coeff i)).comp continuous_fst).mul (continuous_snd.pow i)

private theorem continuous_on_chart_pair_eval {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    {f : (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)} (hf : ContinuousOn f U) :
    ContinuousOn (fun s => chart_pair_evaluation F s (f s)) U :=
  (continuous_polynomial_eval_1 F).comp_continuousOn (continuousOn_id.prodMk hf)

private theorem chart_pair_evaluation_mul {d : ℕ} (A B : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) : chart_pair_evaluation (A * B) s y = chart_pair_evaluation A s y * chart_pair_evaluation B s y := by
  simp [chart_pair_evaluation, Polynomial.map_mul]

private def specialized_polynomial_value {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (F.natDegree + 1),
    MvPolynomial.eval s (F.coeff i) * ∑ j ∈ Finset.range i, y ^ j * z ^ (i - 1 - j)

private theorem chart_eval_sub_factorization {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y z : ℂ) :
    chart_pair_evaluation F s y - chart_pair_evaluation F s z = (y - z) * specialized_polynomial_value F s y z := by
  rw [chart_eval_eq_sum, chart_eval_eq_sum, specialized_polynomial_value, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul]
  ring

private theorem continuous_divided_difference_1 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous (fun p : (Fin d → ℂ) × ℂ × ℂ => specialized_polynomial_value F p.1 p.2.1 p.2.2) := by
  simp only [specialized_polynomial_value]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul
      (continuous_finsetSum _ fun j _ =>
        ((continuous_fst.comp continuous_snd).pow j).mul
          ((continuous_snd.comp continuous_snd).pow _))

private theorem divided_difference_self {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) : specialized_polynomial_value F s y y = chart_pair_evaluation (derivative F) s y := by
  rw [specialized_polynomial_value, chart_pair_evaluation, ← derivative_map, derivative_eval,
    sum_over_range' _ (fun n => by simp) (F.natDegree + 1) (Nat.lt_succ_of_le natDegree_map_le)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∑ j ∈ Finset.range i, y ^ j * y ^ (i - 1 - j) = i * y ^ (i - 1) := by
    rw [Finset.sum_congr rfl (g := fun _ => y ^ (i - 1)) fun j hj => by
      rw [← pow_add]
      congr 1
      have := Finset.mem_range.mp hj
      omega]
    simp
  rw [h, coeff_map]
  ring

private theorem exists_resultant_bezout_coeffs {d : ℕ} (A B : Polynomial (MvPolynomial (Fin d) ℂ))
    (hA : A.natDegree ≠ 0)
    (h : IsCoprime
      (A.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))
      (B.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))) :
    ∃ (δ : MvPolynomial (Fin d) ℂ) (p q : Polynomial (MvPolynomial (Fin d) ℂ)), δ ≠ 0 ∧
      A * p + B * q = C δ := by
  obtain ⟨p, q, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant A B le_rfl le_rfl (Or.inl hA)
  refine ⟨_, p, q, ?_, e⟩
  intro h0
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ)
      (FractionRing (MvPolynomial (Fin d) ℂ))) := IsFractionRing.injective _ _
  have hres := resultant_map_map A B A.natDegree B.natDegree
    (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ)))
  rw [h0, map_zero, ← natDegree_map_eq_of_injective hinj A,
    ← natDegree_map_eq_of_injective hinj B] at hres
  exact (resultant_eq_zero_iff.mp hres).2 h

private theorem chart_eval_ne_zero_of_common_root_exclusion {d : ℕ} {A B p q : Polynomial (MvPolynomial (Fin d) ℂ)}
    {δ : MvPolynomial (Fin d) ℂ} (e : A * p + B * q = C δ) {s : Fin d → ℂ}
    (hs : MvPolynomial.eval s δ ≠ 0) {y : ℂ} (hA : chart_pair_evaluation A s y = 0) : chart_pair_evaluation B s y ≠ 0 := by
  intro hB
  have h := congrArg (fun P => chart_pair_evaluation P s y) e
  simp only [chart_pair_evaluation, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add,
    eval_mul, eval_C] at h hA hB
  rw [hA, hB] at h
  exact hs (by simpa using h.symm)

private theorem separable_specialization {d : ℕ} {F p q : Polynomial (MvPolynomial (Fin d) ℂ)}
    {δ : MvPolynomial (Fin d) ℂ} (e : F * p + derivative F * q = C δ) {s : Fin d → ℂ}
    (hs : MvPolynomial.eval s δ ≠ 0) : (F.map (MvPolynomial.eval s)).Separable := by
  have e' := congrArg (Polynomial.map (MvPolynomial.eval s)) e
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map] at e'
  have hC : C (MvPolynomial.eval s δ)⁻¹ * C (MvPolynomial.eval s δ) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hs, C_1]
  refine ⟨p.map (MvPolynomial.eval s) * C (MvPolynomial.eval s δ)⁻¹,
    q.map (MvPolynomial.eval s) * C (MvPolynomial.eval s δ)⁻¹, ?_⟩
  linear_combination C (MvPolynomial.eval s δ)⁻¹ * e' + hC

private theorem vanish_on_principal_open {d : ℕ} {D δ : MvPolynomial (Fin d) ℂ} (hδ : δ ≠ 0)
    {g : (Fin d → ℂ) → ℂ} (hg : ContinuousOn g {s | MvPolynomial.eval s D ≠ 0})
    (h : ∀ s, MvPolynomial.eval s D ≠ 0 → MvPolynomial.eval s δ ≠ 0 → g s = 0) :
    ∀ s, MvPolynomial.eval s D ≠ 0 → g s = 0 := by
  intro s₀ hs₀
  by_contra hg₀
  have hU : IsOpen {s : Fin d → ℂ | MvPolynomial.eval s D ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval D) continuous_const
  have hW := hg.isOpen_inter_preimage hU (isOpen_compl_singleton (x := (0 : ℂ)))
  have exi_115 : (fun s => MvPolynomial.eval s δ) =ᶠ[𝓝 s₀] 0 := by
    filter_upwards [hW.mem_nhds ⟨hs₀, hg₀⟩] with s hs
    by_contra eva_108
    exact hs.2 (h s hs.1 eva_108)
  have szp_100 := (AnalyticOnNhd.eval_mvPolynomial δ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ s₀) exi_115
  exact hδ (MvPolynomial.funext fun s => by simpa using szp_100 (Set.mem_univ s))

private theorem fraction_field_polynomial_map {d : ℕ} {A : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hA : A.Monic) (hirr : Irreducible A) :
    Irreducible
      (A.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ)))) :=
  hA.irreducible_iff_irreducible_map_fraction_map.mp hirr

private theorem nat_degree_ne_zero {d : ℕ}
    {A : Polynomial (MvPolynomial (Fin d) ℂ)} (hA : A.Monic) (hirr : Irreducible A) :
    A.natDegree ≠ 0 := fun h0 =>
  hirr.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hA h0]; exact isUnit_one)

private theorem irreducible_chart_root_condition {d : ℕ} {D : MvPolynomial (Fin d) ℂ}
    {Q : Polynomial (MvPolynomial (Fin d) ℂ)} {f : (Fin d → ℂ) → ℂ} (hD : D ≠ 0) (hQ : Q.Monic)
    (hirr : Irreducible Q)
    (scaled_root_bound : ∀ s, MvPolynomial.eval s D ≠ 0 → chart_pair_evaluation Q s (f s) = 0)
    (hf : ContinuousOn f {s | MvPolynomial.eval s D ≠ 0}) :
    ∃ c : MvPolynomial (Fin d) ℂ, ∀ s, MvPolynomial.eval s D ≠ 0 → f s = MvPolynomial.eval s c := by
  have exists_weighted_homogeneous_monic_relation := nat_degree_ne_zero hQ hirr
  have h_loc_19512 := (fraction_field_polynomial_map hQ hirr).separable
  obtain ⟨δ, p, q, hδ, e⟩ := exists_resultant_bezout_coeffs Q (derivative Q) exists_weighted_homogeneous_monic_relation
    (by rw [← derivative_map]; exact h_loc_19512)
  have h_loc_1940 : D * δ ≠ 0 := mul_ne_zero hD hδ
  have h_mem_2178 : ∀ s, MvPolynomial.eval s (D * δ) ≠ 0 →
      MvPolynomial.eval s D ≠ 0 ∧ MvPolynomial.eval s δ ≠ 0 := fun s hs => by
    rw [map_mul] at hs
    exact ⟨left_ne_zero_of_mul hs, right_ne_zero_of_mul hs⟩
  have hconn := differential_continuity_criterion_holds polynomial_estimate
    differentiability_property d Q (D * δ) hQ hirr h_loc_1940
    (fun s hs => separable_specialization e (h_mem_2178 s hs).2)
  have hV : IsOpen {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0} :=
    isOpen_ne_fun ((MvPolynomial.continuous_eval _).comp continuous_fst) continuous_const
  have hfp : ContinuousOn (fun p : (Fin d → ℂ) × ℂ => f p.1)
      {p | MvPolynomial.eval p.1 (D * δ) ≠ 0} :=
    hf.comp continuous_fst.continuousOn fun p hp => (h_mem_2178 p.1 hp).1
  have hu : IsOpen {p : (Fin d → ℂ) × ℂ |
      MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ specialized_polynomial_value Q p.1 p.2 (f p.1) ≠ 0} :=
    ((continuous_divided_difference_1 Q).comp_continuousOn
      (continuousOn_fst.prodMk (continuousOn_snd.prodMk hfp))).isOpen_inter_preimage hV
      isOpen_compl_singleton
  have wed_100 : IsOpen {p : (Fin d → ℂ) × ℂ |
      MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ p.2 - f p.1 ≠ 0} :=
    (continuousOn_snd.sub hfp).isOpen_inter_preimage hV isOpen_compl_singleton
  have hcover : {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧
      chart_pair_evaluation Q p.1 p.2 = 0} ⊆
      {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ specialized_polynomial_value Q p.1 p.2 (f p.1) ≠ 0} ∪
      {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ p.2 - f p.1 ≠ 0} := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    by_cases hyf : y = f s
    · left
      refine ⟨hs, ?_⟩
      simp only
      rw [← hyf, divided_difference_self]
      exact chart_eval_ne_zero_of_common_root_exclusion e (h_mem_2178 s hs).2 hy
    · exact Or.inr ⟨hs, sub_ne_zero.mpr hyf⟩
  have hdisj : {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧
      chart_pair_evaluation Q p.1 p.2 = 0} ∩
      ({p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ specialized_polynomial_value Q p.1 p.2 (f p.1) ≠ 0} ∩
      {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ p.2 - f p.1 ≠ 0}) = ∅ := by
    ext ⟨s, y⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hs, hy⟩, ⟨-, hH⟩, ⟨-, eva_108⟩⟩
    have h := chart_eval_sub_factorization Q s y (f s)
    rw [hy, scaled_root_bound s (h_mem_2178 s hs).1, sub_zero] at h
    exact (mul_ne_zero eva_108 hH) h.symm
  have szp_100 : ∀ s y, MvPolynomial.eval s (D * δ) ≠ 0 → chart_pair_evaluation Q s y = 0 → y = f s := by
    rcases (isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected) _ _ hu wed_100 hcover
      hdisj with h | h
    · intro s y hs hy
      by_contra eva_108
      have hm : (s, y) ∈ {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧
          chart_pair_evaluation Q p.1 p.2 = 0} ∩
          ({p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧
            specialized_polynomial_value Q p.1 p.2 (f p.1) ≠ 0} ∩
          {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ p.2 - f p.1 ≠ 0}) :=
        ⟨⟨hs, hy⟩, h ⟨hs, hy⟩, hs, sub_ne_zero.mpr eva_108⟩
      rw [hdisj] at hm
      exact hm
    · exfalso
      obtain ⟨⟨s, y⟩, hs, -⟩ := hconn.nonempty
      exact (@h (s, f s) ⟨hs, scaled_root_bound s (h_mem_2178 s hs).1⟩).2 (sub_self _)
  obtain ⟨⟨s₀, y₀⟩, hs₀, -⟩ := hconn.nonempty
  have h_loc_18111 : Q.natDegree = 1 := by
    have hsep := separable_specialization e (h_mem_2178 s₀ hs₀).2
    have eva_108 : Q.map (MvPolynomial.eval s₀) ≠ 0 := (hQ.map _).ne_zero
    have hsub : (Q.map (MvPolynomial.eval s₀)).roots ⊆ {f s₀} := fun x hx => by
      rw [Multiset.mem_singleton]
      exact szp_100 s₀ x hs₀ ((mem_roots eva_108).mp hx)
    have hle := Multiset.card_le_card ((Multiset.le_iff_subset (nodup_roots hsep)).mpr hsub)
    rw [IsAlgClosed.card_roots_eq_natDegree, hQ.natDegree_map, Multiset.card_singleton] at hle
    omega
  refine ⟨-Q.coeff 0, vanish_on_principal_open (g := fun s => f s - MvPolynomial.eval s (-Q.coeff 0))
    hδ (hf.sub (MvPolynomial.continuous_eval _).continuousOn) ?_ |> fun h s hs =>
      sub_eq_zero.mp (h s hs)⟩
  intro s hs h_mem_15
  have h := scaled_root_bound s hs
  rw [chart_pair_evaluation, hQ.eq_X_add_C h_loc_18111] at h
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eval_add, eval_X,
    eval_C] at h
  simp only [map_neg]
  linear_combination h

private theorem coprime_chart_factor_condition {d : ℕ} {D : MvPolynomial (Fin d) ℂ}
    {A B : Polynomial (MvPolynomial (Fin d) ℂ)} {f : (Fin d → ℂ) → ℂ} (hD : D ≠ 0)
    (hA : A.natDegree ≠ 0)
    (hcop : IsCoprime
      (A.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))
      (B.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ)))))
    (scaled_root_bound : ∀ s, MvPolynomial.eval s D ≠ 0 → chart_pair_evaluation (A * B) s (f s) = 0)
    (hf : ContinuousOn f {s | MvPolynomial.eval s D ≠ 0}) :
    (∀ s, MvPolynomial.eval s D ≠ 0 → chart_pair_evaluation A s (f s) = 0) ∨
      (∀ s, MvPolynomial.eval s D ≠ 0 → chart_pair_evaluation B s (f s) = 0) := by
  obtain ⟨δ, p, q, hδ, e⟩ := exists_resultant_bezout_coeffs A B hA hcop
  have h_loc_1940 : D * δ ≠ 0 := mul_ne_zero hD hδ
  have h_mem_2178 : ∀ s, MvPolynomial.eval s (D * δ) ≠ 0 →
      MvPolynomial.eval s D ≠ 0 ∧ MvPolynomial.eval s δ ≠ 0 := fun s hs => by
    rw [map_mul] at hs
    exact ⟨left_ne_zero_of_mul hs, right_ne_zero_of_mul hs⟩
  have hDE : ∀ s, MvPolynomial.eval s D ≠ 0 → MvPolynomial.eval s δ ≠ 0 →
      MvPolynomial.eval s (D * δ) ≠ 0 := fun s h1 h2 => by
    rw [map_mul]
    exact mul_ne_zero h1 h2
  have hconn := polynomial_estimate d (D * δ) h_loc_1940
  have hV : IsOpen {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have h_ne_zero_128 : ContinuousOn f {s | MvPolynomial.eval s (D * δ) ≠ 0} :=
    hf.mono fun s hs => (h_mem_2178 s hs).1
  have hu : IsOpen {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ chart_pair_evaluation A s (f s) ≠ 0} :=
    (continuous_on_chart_pair_eval A h_ne_zero_128).isOpen_inter_preimage hV isOpen_compl_singleton
  have wed_100 : IsOpen {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ chart_pair_evaluation B s (f s) ≠ 0} :=
    (continuous_on_chart_pair_eval B h_ne_zero_128).isOpen_inter_preimage hV isOpen_compl_singleton
  have hcover : {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0} ⊆
      {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ chart_pair_evaluation A s (f s) ≠ 0} ∪
      {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ chart_pair_evaluation B s (f s) ≠ 0} := by
    intro s hs
    by_cases hAs : chart_pair_evaluation A s (f s) = 0
    · exact Or.inr ⟨hs, chart_eval_ne_zero_of_common_root_exclusion e (h_mem_2178 s hs).2 hAs⟩
    · exact Or.inl ⟨hs, hAs⟩
  have hdisj : {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0} ∩
      ({s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ chart_pair_evaluation A s (f s) ≠ 0} ∩
      {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ chart_pair_evaluation B s (f s) ≠ 0}) = ∅ := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hs, ⟨-, hAs⟩, ⟨-, hBs⟩⟩
    have h := scaled_root_bound s (h_mem_2178 s hs).1
    rw [chart_pair_evaluation_mul] at h
    exact mul_ne_zero hAs hBs h
  rcases (isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected) _ _ hu wed_100 hcover
    hdisj with h | h
  · refine Or.inr (vanish_on_principal_open hδ (continuous_on_chart_pair_eval B hf) fun s hs h_mem_15 => ?_)
    have hr := scaled_root_bound s hs
    rw [chart_pair_evaluation_mul] at hr
    exact (mul_eq_zero.mp hr).resolve_left (h (hDE s hs h_mem_15)).2
  · refine Or.inl (vanish_on_principal_open hδ (continuous_on_chart_pair_eval A hf) fun s hs h_mem_15 => ?_)
    have hr := scaled_root_bound s hs
    rw [chart_pair_evaluation_mul] at hr
    exact (mul_eq_zero.mp hr).resolve_right (h (hDE s hs h_mem_15)).2

private theorem exists_monic_irreducible_factor_1 {d : ℕ} {Q : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hQ : Q.Monic) (h0 : Q.natDegree ≠ 0) (hirr : ¬ Irreducible Q) :
    ∃ A B : Polynomial (MvPolynomial (Fin d) ℂ), Q = A * B ∧ A.Monic ∧ B.Monic ∧
      Irreducible A ∧ A.natDegree < Q.natDegree ∧ B.natDegree < Q.natDegree := by
  have hunit : ¬ IsUnit Q := fun hu => h0 (by rw [hQ.isUnit_iff.mp hu, natDegree_one])
  obtain ⟨A₀, hA₀, B₀, h_arg_5206⟩ := WfDvdMonoid.exists_irreducible_factor hunit hQ.ne_zero
  have hlc : A₀.leadingCoeff * B₀.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← h_arg_5206, hQ.leadingCoeff]
  obtain ⟨u, hu⟩ := IsUnit.of_mul_eq_one _ hlc
  have hA : (A₀ * C (↑u⁻¹ : MvPolynomial (Fin d) ℂ)).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← hu, Units.mul_inv]
  have hAB : Q =
      A₀ * C (↑u⁻¹ : MvPolynomial (Fin d) ℂ) * (C (↑u : MvPolynomial (Fin d) ℂ) * B₀) := by
    rw [h_arg_5206, mul_assoc, ← mul_assoc (C _), ← C_mul, Units.inv_mul, C_1, one_mul]
  have hB : (C (↑u : MvPolynomial (Fin d) ℂ) * B₀).Monic := hA.of_mul_monic_left (hAB ▸ hQ)
  have h_irred_20 : Irreducible (A₀ * C (↑u⁻¹ : MvPolynomial (Fin d) ℂ)) :=
    (associated_mul_unit_right A₀ _ (isUnit_C.mpr u⁻¹.isUnit)).irreducible hA₀
  have valuation_test_element := nat_degree_ne_zero hA h_irred_20
  have h_le_2249 : (C (↑u : MvPolynomial (Fin d) ℂ) * B₀).natDegree ≠ 0 := fun h => hirr (by
    rw [hAB, eq_one_of_monic_natDegree_zero hB h, mul_one]
    exact h_irred_20)
  have exists_weighted_homogeneous_monic_relation : Q.natDegree = (A₀ * C (↑u⁻¹ : MvPolynomial (Fin d) ℂ)).natDegree +
      (C (↑u : MvPolynomial (Fin d) ℂ) * B₀).natDegree := by
    rw [hAB]
    exact hA.natDegree_mul hB
  exact ⟨_, _, hAB, hA, hB, h_irred_20, by omega, by omega⟩

private theorem monic_chart_root_induction {d : ℕ} {D : MvPolynomial (Fin d) ℂ}
    {f : (Fin d → ℂ) → ℂ} (hD : D ≠ 0) (hf : ContinuousOn f {s | MvPolynomial.eval s D ≠ 0})
    (n : ℕ) :
    ∀ Q : Polynomial (MvPolynomial (Fin d) ℂ), Q.natDegree = n → Q.Monic →
      (∀ s, MvPolynomial.eval s D ≠ 0 → chart_pair_evaluation Q s (f s) = 0) →
      ∃ c : MvPolynomial (Fin d) ℂ, ∀ s, MvPolynomial.eval s D ≠ 0 →
        f s = MvPolynomial.eval s c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q hn hQ scaled_root_bound
  by_cases hirr : Irreducible Q
  · exact irreducible_chart_root_condition hD hQ hirr scaled_root_bound hf
  by_cases h0 : Q.natDegree = 0
  · refine ⟨0, fun s hs => ?_⟩
    have h := scaled_root_bound s hs
    rw [eq_one_of_monic_natDegree_zero hQ h0] at h
    simp [chart_pair_evaluation] at h
  obtain ⟨A, B, hAB, hA, hB, h_irred_20, valuation_test_element, h_le_2249⟩ := exists_monic_irreducible_factor_1 hQ h0 hirr
  subst hn
  by_cases hdvd : A ∣ B
  · obtain ⟨B₂, hB₂⟩ := hdvd
    refine ih _ h_le_2249 B rfl hB fun s hs => ?_
    have h := scaled_root_bound s hs
    rw [hAB, chart_pair_evaluation_mul, hB₂, chart_pair_evaluation_mul] at h
    rw [hB₂, chart_pair_evaluation_mul]
    rcases mul_eq_zero.mp h with h | h
    · rw [h, zero_mul]
    · exact h
  · have hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ)
        (FractionRing (MvPolynomial (Fin d) ℂ))) := IsFractionRing.injective _ _
    have hcop := (fraction_field_polynomial_map hA h_irred_20).coprime_iff_not_dvd.mpr
      fun h => hdvd ((map_dvd_map _ hinj hA).mp h)
    rcases coprime_chart_factor_condition hD (nat_degree_ne_zero hA h_irred_20) hcop
      (fun s hs => by rw [← hAB]; exact scaled_root_bound s hs) hf with h | h
    · exact ih _ valuation_test_element A rfl hA h
    · exact ih _ h_le_2249 B rfl hB h

public theorem analytic_resultant_condition : continuous_algebraic_branch_polynomial := by
  intro d D Q f hD hQ scaled_root_bound hf
  exact monic_chart_root_induction hD hf _ Q rfl hQ scaled_root_bound

end w_arith.AbelianHeights_1

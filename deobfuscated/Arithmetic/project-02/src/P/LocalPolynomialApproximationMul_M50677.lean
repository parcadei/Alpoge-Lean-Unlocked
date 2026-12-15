import P.ExistsValuationAdaptedCoordinates_M66415

noncomputable section

open Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Core.is_continuous_embedding.ContinuousMvPolynomial

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n} {x : X} {D : ℕ}

def local_polynomial_approximation (U : BoundaryClosedFlags X n) (x : X) (D : ℕ) (f : X → ℂ) (q : MvPolynomial (Fin n) ℂ) : Prop :=
  U.regular_at_point (fun z => f z - MvPolynomial.eval (U.p z - U.p x) q) x D

theorem regular_at_point_add {f g : X → ℂ} (hf : U.regular_at_point f x D) (hg : U.regular_at_point g x D) :
    U.regular_at_point (fun z => f z + g z) x D := by
  obtain ⟨C₁, h₁⟩ := hf
  obtain ⟨C₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, (h₁.and h₂).mono fun z hz => ?_⟩
  calc ‖f z + g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ C₁ * ‖U.p z - U.p x‖ ^ D + C₂ * ‖U.p z - U.p x‖ ^ D := add_le_add hz.1 hz.2
    _ = (C₁ + C₂) * ‖U.p z - U.p x‖ ^ D := by ring

theorem regular_at_sub {f g : X → ℂ} (hf : U.regular_at_point f x D) (hg : U.regular_at_point g x D) :
    U.regular_at_point (fun z => f z - g z) x D := by
  obtain ⟨C₁, h₁⟩ := hf
  obtain ⟨C₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, (h₁.and h₂).mono fun z hz => ?_⟩
  calc ‖f z - g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_sub_le _ _
    _ ≤ C₁ * ‖U.p z - U.p x‖ ^ D + C₂ * ‖U.p z - U.p x‖ ^ D := add_le_add hz.1 hz.2
    _ = (C₁ + C₂) * ‖U.p z - U.p x‖ ^ D := by ring

theorem regular_at_point_congr {f g : X → ℂ} (hfg : ∀ z ∈ U.Ω, f z = g z) (hf : U.regular_at_point f x D) :
    U.regular_at_point g x D := by
  obtain ⟨C, h⟩ := hf
  refine ⟨C, (h.and self_mem_nhdsWithin).mono fun z hz => ?_⟩
  rw [← hfg z hz.2]
  exact hz.1

theorem regular_at_point_mul {f g : X → ℂ} (hg : ContinuousWithinAt g U.Ω x) (hf : U.regular_at_point f x D) :
    U.regular_at_point (fun z => g z * f z) x D := by
  obtain ⟨C, h⟩ := hf
  have hb : ∀ᶠ z in 𝓝[U.Ω] x, ‖g z‖ < ‖g x‖ + 1 := hg.norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨(‖g x‖ + 1) * C, (h.and hb).mono fun z hz => ?_⟩
  have h0 : 0 ≤ C * ‖U.p z - U.p x‖ ^ D := (norm_nonneg _).trans hz.1
  calc ‖g z * f z‖ = ‖g z‖ * ‖f z‖ := norm_mul _ _
    _ ≤ (‖g x‖ + 1) * (C * ‖U.p z - U.p x‖ ^ D) :=
        mul_le_mul hz.2.le hz.1 (norm_nonneg _) (by positivity)
    _ = (‖g x‖ + 1) * C * ‖U.p z - U.p x‖ ^ D := by ring

theorem regular_at_point_of_le (hp : ContinuousWithinAt U.p U.Ω x) {f : X → ℂ} {d : ℕ} (h_loc_20489 : d ≤ D)
    (hf : U.regular_at_point f x D) : U.regular_at_point f x d := by
  obtain ⟨C, h⟩ := hf
  have hq : ContinuousWithinAt (fun z => U.p z - U.p x) U.Ω x := hp.sub continuousWithinAt_const
  have hb : ∀ᶠ z in 𝓝[U.Ω] x, ‖U.p z - U.p x‖ < 1 := by
    have := hq.norm.eventually (gt_mem_nhds (show ‖U.p x - U.p x‖ < 1 by simp))
    exact this
  refine ⟨max C 0, (h.and hb).mono fun z hz => ?_⟩
  calc ‖f z‖ ≤ C * ‖U.p z - U.p x‖ ^ D := hz.1
    _ ≤ max C 0 * ‖U.p z - U.p x‖ ^ D := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * ‖U.p z - U.p x‖ ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hz.2.le h_loc_20489) (le_max_right _ _)

theorem continuous_within_at_eval_difference (hp : ContinuousWithinAt U.p U.Ω x) (q : MvPolynomial (Fin n) ℂ) :
    ContinuousWithinAt (fun z => MvPolynomial.eval (U.p z - U.p x) q) U.Ω x := by
  exact (MvPolynomial.continuous_eval q).continuousAt.comp_continuousWithinAt (hp.sub continuousWithinAt_const)

theorem continuous_within_at_prod_pow {r : ℕ} {g : Fin r → X → ℂ} (hg : ∀ i, ContinuousWithinAt (g i) U.Ω x)
    (β : Fin r → ℕ) : ContinuousWithinAt (fun z => ∏ i, g i z ^ β i) U.Ω x := by
  exact tendsto_finsetProd _ fun i _ => (hg i).pow (β i)

theorem translated_polynomial_evaluation_1 (q : MvPolynomial (Fin n) ℂ) :
    local_polynomial_approximation U x D (fun z => MvPolynomial.eval (U.p z - U.p x) q) q := by
  exact ⟨0, Eventually.of_forall fun z => by simp⟩

theorem polynomial_approximation_congr {f g : X → ℂ} {q : MvPolynomial (Fin n) ℂ} (hfg : ∀ z ∈ U.Ω, f z = g z)
    (h : local_polynomial_approximation U x D f q) : local_polynomial_approximation U x D g q := by
  exact regular_at_point_congr (fun z hz => by simp only [hfg z hz]) h

theorem polynomial_relation_zero : local_polynomial_approximation U x D (fun _ => 0) 0 := by
  exact ⟨0, Eventually.of_forall fun z => by simp⟩

theorem polynomial_relation_add {f g : X → ℂ} {q r : MvPolynomial (Fin n) ℂ} (hf : local_polynomial_approximation U x D f q)
    (hg : local_polynomial_approximation U x D g r) : local_polynomial_approximation U x D (fun z => f z + g z) (q + r) := by
  refine regular_at_point_congr (fun z _ => ?_) (regular_at_point_add hf hg)
  simp only [map_add]
  ring

theorem polynomial_relation_smul (a : ℂ) {f : X → ℂ} {q : MvPolynomial (Fin n) ℂ} (h : local_polynomial_approximation U x D f q) :
    local_polynomial_approximation U x D (fun z => a * f z) (a • q) := by
  refine regular_at_point_congr (fun z _ => ?_) (regular_at_point_mul (g := fun _ => a) continuousWithinAt_const h)
  simp only [MvPolynomial.smul_eval]
  ring

theorem polynomial_relation_sum {ι : Type} (s : Finset ι) {f : ι → X → ℂ} {q : ι → MvPolynomial (Fin n) ℂ}
    (h : ∀ i ∈ s, local_polynomial_approximation U x D (f i) (q i)) : local_polynomial_approximation U x D (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (polynomial_relation_zero : local_polynomial_approximation U x D (fun _ => 0) 0)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact polynomial_relation_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem local_polynomial_approximation_mul (hp : ContinuousWithinAt U.p U.Ω x) {f g : X → ℂ} {q r : MvPolynomial (Fin n) ℂ}
    (hg : ContinuousWithinAt g U.Ω x) (hf : local_polynomial_approximation U x D f q) (hgr : local_polynomial_approximation U x D g r) :
    local_polynomial_approximation U x D (fun z => f z * g z) (q * r) := by
  have h₁ := regular_at_point_mul hg hf
  have h₂ := regular_at_point_mul (continuous_within_at_eval_difference hp q) hgr
  refine regular_at_point_congr (fun z _ => ?_) (regular_at_point_add h₁ h₂)
  simp only [map_mul]
  ring

theorem polynomial_approximation_prod_pow (hp : ContinuousWithinAt U.p U.Ω x) {r : ℕ} {g : Fin r → X → ℂ}
    {G : Fin r → MvPolynomial (Fin n) ℂ} (hg : ∀ i, ContinuousWithinAt (g i) U.Ω x)
    (hG : ∀ i, local_polynomial_approximation U x D (g i) (G i)) (β : Fin r → ℕ) :
    local_polynomial_approximation U x D (fun z => ∏ i, g i z ^ β i) (∏ i, G i ^ β i) := by
  classical
  have ten_101 : ∀ i (k : ℕ), local_polynomial_approximation U x D (fun z => g i z ^ k) (G i ^ k) := by
    intro i k
    induction k with
    | zero => simpa using translated_polynomial_evaluation_1 (U := U) (x := x) (D := D) (1 : MvPolynomial (Fin n) ℂ)
    | succ k ih =>
      simpa only [pow_succ] using local_polynomial_approximation_mul hp (hg i) ih (hG i)
  suffices ∀ s : Finset (Fin r), local_polynomial_approximation U x D (fun z => ∏ i ∈ s, g i z ^ β i) (∏ i ∈ s, G i ^ β i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using translated_polynomial_evaluation_1 (U := U) (x := x) (D := D) (1 : MvPolynomial (Fin n) ℂ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact local_polynomial_approximation_mul hp (tendsto_finsetProd _ fun i _ => (hg i).pow (β i)) (ten_101 a (β a)) ih

end w_arith.PolynomialLinearAlgebra_1.Core.is_continuous_embedding.ContinuousMvPolynomial

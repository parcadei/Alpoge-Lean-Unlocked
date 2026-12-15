module

public import P.NormKroneckerEqMul_M44995
public import P.LineDerivativePairingNonnegative_M66966
import P.ExistsSubquotientOrderHom_M78425
import P.NonemptyFundamentalIntervalMeasure_M66385

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
open EquivariantVectorCovectorFamily
structure DenseEquivariantApproximation (X : EquivariantVectorCovectorFamily a) where
  Λ : Set ℝ≥0
  dense : Dense Λ
  P : ℝ≥0 → EquivariantVectorCovectorFamily a
  smul_polynomial_condition : ∀ l ∈ Λ, CompatibleThetaPair (l • X) (P l)
  base : ∀ l ∈ Λ, theta_transformation_law X (P l)
  compat : ∀ l ∈ Λ, ∀ l' ∈ Λ, theta_transformation_law (P l) (P l')
  mono : ∀ l ∈ Λ, ∀ l' ∈ Λ, 0 < l → l < l' → l' < p * l →
    Le (P l) (P l') ∧ Le (P l') ((p : ℝ≥0) • P l)
private theorem DenseEquivariantApproximation.exists_subquotient_order_hom [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) {X : EquivariantVectorCovectorFamily a}
    (P : DenseEquivariantApproximation X) {l₀ : ℝ≥0} (h₀ : l₀ ∈ P.Λ) (hpos : 0 < l₀) :
    Nonempty (LocalIntegration_2.BasedComparisonFamily X (P.P l₀) l₀
      {t | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ}) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hl : (0 : ℝ) < l₀ := hpos
  have hX l (h : l ∈ P.Λ) := (P.smul_polynomial_condition l h).le hM
  have mat_106 : ∀ t : ℝ, 0 ≤ t → (p * t).toNNReal = (p : ℝ≥0) * t.toNNReal := fun t ht => by
    rw [Real.toNNReal_mul (by positivity), Real.toNNReal_natCast]
  have c₀ := P.base l₀ h₀
  have u₀ : Le (P.P l₀) ((p : ℝ≥0) • P.P l₀) := by
    simpa only [EquivariantVectorCovectorFamily.one_smul_family] using le_smul (P.P l₀) (s := 1) (by exact_mod_cast hp.le)
  let Q : ℝ → EquivariantVectorCovectorFamily a := fun t =>
    if t ≤ l₀ then P.P l₀ else if p * (l₀ : ℝ) ≤ t then (p : ℝ≥0) • P.P l₀ else P.P t.toNNReal
  have cases : ∀ t ∈ {t : ℝ | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ},
      (t ≤ l₀ ∧ Q t = P.P l₀) ∨ (p * (l₀ : ℝ) ≤ t ∧ Q t = (p : ℝ≥0) • P.P l₀) ∨
      (l₀ < t ∧ t < p * l₀ ∧ t.toNNReal ∈ P.Λ ∧ Q t = P.P t.toNNReal) := fun t ht => by
    by_cases h₁ : t ≤ l₀
    · exact .inl ⟨h₁, by simp [Q, h₁]⟩
    by_cases h₂ : p * (l₀ : ℝ) ≤ t
    · exact .inr (.inl ⟨h₂, by simp [Q, h₁, h₂]⟩)
    refine .inr (.inr ⟨not_le.1 h₁, not_le.1 h₂, ?_, by simp [Q, h₁, h₂]⟩)
    exact (ht.resolve_left h₁).resolve_left h₂
  have lt {s t : ℝ} (hs : 0 < s) (h : s < t) : s.toNNReal < t.toNNReal :=
    (Real.toNNReal_lt_toNNReal_iff (hs.trans h)).2 h
  have admissible_polynomial_family_estimate : ∀ t ∈ _, (Le (P.P l₀) (Q t) ∧ Le (Q t) ((p : ℝ≥0) • P.P l₀)) ∧ (Q t).equivariant_pair_condition ∧
      ∃ l ∈ P.Λ, ∃ c : ℝ≥0, Q t = c • P.P l := fun t ht => by
    rcases cases t ht with ⟨-, e⟩ | ⟨-, e⟩ | ⟨h₁, h₂, hΛ, e⟩ <;> rw [e]
    · exact ⟨⟨Le.exists_root_reflection_matrix _, u₀⟩, (P.smul_polynomial_condition l₀ h₀).place_outside, l₀, h₀, 1, (EquivariantVectorCovectorFamily.one_smul_family _).symm⟩
    · exact ⟨⟨u₀, Le.exists_root_reflection_matrix _⟩, (equivariant_pair_smul_iff hM).2 (P.smul_polynomial_condition l₀ h₀).place_outside, l₀, h₀, p, rfl⟩
    refine ⟨P.mono l₀ h₀ _ hΛ hpos ?_ ?_, (P.smul_polynomial_condition _ hΛ).place_outside, _, hΛ, 1, (EquivariantVectorCovectorFamily.one_smul_family _).symm⟩
    · simpa using lt hl h₁
    · simpa [mat_106 _ hl.le] using lt (by linarith) h₂
  refine LocalIntegration_2.exists_subquotient_order_hom hM Q (P.smul_polynomial_condition l₀ h₀).place_outside c₀.symm ?_ ?_
    (fun t h => (admissible_polynomial_family_estimate t h).2.1) (fun t h => (admissible_polynomial_family_estimate t h).1.1) (fun t h => (admissible_polynomial_family_estimate t h).1.2) ?_
    (fun t _ h => by simp [Q, h.le]) (fun t _ h => by simp [Q, h, show ¬ t ≤ l₀ by nlinarith]) ?_ ?_
  · intro t ht
    obtain ⟨l, hl, c, e⟩ := (admissible_polynomial_family_estimate t ht).2.2
    simpa only [e, EquivariantVectorCovectorFamily.one_smul_family] using ((P.base l hl).smul 1 c).symm
  · intro s hs t ht
    obtain ⟨⟨l, hl, c, e⟩, ⟨l', hl', c', e'⟩⟩ := And.intro (admissible_polynomial_family_estimate s hs).2.2 (admissible_polynomial_family_estimate t ht).2.2
    exact e ▸ e' ▸ (P.compat l hl l' hl').smul c c'
  · intro s hs t ht hst
    by_cases h₁ : s ≤ l₀
    · simpa [Q, h₁] using (admissible_polynomial_family_estimate t ht).1.1
    by_cases h₂ : p * (l₀ : ℝ) ≤ t
    · simpa [Q, h₂, show ¬ t ≤ l₀ by nlinarith] using (admissible_polynomial_family_estimate s hs).1.2
    have h₃ : ¬ p * (l₀ : ℝ) ≤ s := fun h => h₂ (h.trans hst)
    simp only [Q, h₁, h₂, h₃, show ¬ t ≤ l₀ by linarith, ↓reduceIte]
    rcases hst.eq_or_lt with rfl | hlt
    · exact Le.exists_root_reflection_matrix _
    refine (P.mono _ ((hs.resolve_left h₁).resolve_left h₃) _
      ((ht.resolve_left (by linarith)).resolve_left h₂) (Real.toNNReal_pos.2 (by linarith))
      (lt (by linarith) hlt) ?_).1
    rw [← mat_106 _ (by linarith)]
    exact lt (by linarith) (by nlinarith)
  · intro t ht
    rcases cases t ht with ⟨h, e⟩ | ⟨h, e⟩ | ⟨-, h, hΛ, e⟩ <;> rw [e]
    · rw [min_eq_left (by nlinarith)]
      exact (le_smul X (Real.toNNReal_le_iff_le_coe.2 h)).trans (hX l₀ h₀).1
        (by simpa only [EquivariantVectorCovectorFamily.one_smul_family] using c₀.smul _ 1)
    · rw [min_eq_right h, mat_106 _ hl.le, Real.toNNReal_coe, ← EquivariantVectorCovectorFamily.smul_smul_1]
      exact (hX l₀ h₀).1.smul _
    · rw [min_eq_left h.le]
      exact (hX _ hΛ).1
  · intro t ht hlt
    rw [mat_106 t (hl.le.trans hlt), ← EquivariantVectorCovectorFamily.smul_smul_1]
    rcases cases t ht with ⟨h, e⟩ | ⟨h, e⟩ | ⟨-, -, hΛ, e⟩ <;> rw [e]
    · rw [le_antisymm h hlt, Real.toNNReal_coe]
      exact (hX l₀ h₀).2
    · have h' : (p : ℝ≥0) * l₀ ≤ t.toNNReal := by
        simpa only [mat_106 _ hl.le, Real.toNNReal_coe] using Real.toNNReal_le_toNNReal h
      refine ((hX l₀ h₀).2.smul p).trans (Le.smul ?_ p) ?_
      · rw [EquivariantVectorCovectorFamily.smul_smul_1]; exact le_smul X h'
      · simpa only [EquivariantVectorCovectorFamily.smul_smul_1] using (c₀.smul (p * t.toNNReal) p).symm
    · exact (hX _ hΛ).2
theorem DenseEquivariantApproximation.nonempty_fundamental_interval_measure [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) {X : EquivariantVectorCovectorFamily a} (P : DenseEquivariantApproximation X) :
    Nonempty (FundamentalIntervalMeasure X) := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨l₀, h₀, h₁, h₂⟩ := P.dense.exists_between hp
  obtain ⟨R⟩ := P.exists_subquotient_order_hom hM h₀ (zero_lt_one.trans h₁)
  have h₁' : (1 : ℝ) < l₀ := by exact_mod_cast h₁
  refine (R.exists_embedding_adjoin_simple hM (Metric.dense_iff.2 fun x r hr => ?_) (P.smul_polynomial_condition l₀ h₀).place_outside).elim
    fun S => S.nonempty_fundamental_interval_measure h₁' (by exact_mod_cast h₂) hM
  rcases le_or_gt x l₀ with hx | hx
  · exact ⟨x, Metric.mem_ball_self hr, .inl hx⟩
  obtain ⟨z, hz, hxz, hzr⟩ := P.dense.exists_between
    ((Real.toNNReal_lt_toNNReal_iff (by linarith)).2 (lt_add_of_pos_right x hr))
  have := (Real.toNNReal_lt_iff_lt_coe (by linarith)).1 hxz
  have := Real.lt_toNNReal_iff_coe_lt.1 hzr
  exact ⟨z, by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, by simp [hz]⟩

end Ari_102.PrimeLocalAnalysis

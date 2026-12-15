import P.ModelLiftingPrinciples_M91906
import P.AevalSmulOfIsHomogeneous_M51295

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3

variable {k K : Type} [Field k] [Field K] [Algebra k K]

variable (k K) in
abbrev polynomial_data_5 : Type := Derivation k K K × K

def polynomial_value_at (w : polynomial_data_5 k K) (y : K) : K := w.1 y + w.2 * y

def chart_prime_subring (Y : ProjectiveImageCriterion k K) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)) :
    Subring K where
  carrier := Y.localRing_1 b q
  mul_mem' := by
    rintro w₁ w₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := mul_mem h₁ h₂
    convert this using 1
    push_cast
    ring
  one_mem' := ⟨1, q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top, by simp⟩
  add_mem' := by
    rintro w₁ w₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := add_mem (mul_mem s₂.2 h₁) (mul_mem s₁.2 h₂)
    convert this using 1
    push_cast
    ring
  zero_mem' := ⟨1, q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top, by simp⟩
  neg_mem' := by
    rintro w ⟨s, hs, h⟩
    exact ⟨s, hs, by simpa using neg_mem h⟩

def projective_chart_value {s : ℕ} (Y₀ : ProjectiveImageCriterion k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y₀.M + 1)) (l : Fin s) : K :=
  aeval Y₀.x (g l) / Y₀.x b₀ ^ d

def chart_polynomial_span {s : ℕ} (Y₀ Y : ProjectiveImageCriterion k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) : Submodule (Y.exists_chart_for_parameter_fiber b) K :=
  Submodule.span (Y.exists_chart_for_parameter_fiber b) (Set.range (projective_chart_value Y₀ g d b₀))

def chart_submodule_1 (Y : ProjectiveImageCriterion k K) (b : Fin (Y.M + 1)) (J : Submodule (Y.exists_chart_for_parameter_fiber b) K) :
    Submodule (Y.exists_chart_for_parameter_fiber b) (polynomial_data_5 k K) where
  carrier := {w | (∀ a ∈ Y.exists_chart_for_parameter_fiber b, w.1 a ∈ Y.exists_chart_for_parameter_fiber b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
    w.2 + w.1 (Y.x b) / Y.x b ∈ Y.exists_chart_for_parameter_fiber b}
  add_mem' := by
    rintro w₁ w₂ ⟨h₁, j₁, e₁⟩ ⟨h₂, j₂, e₂⟩
    refine ⟨fun a ha => ?_, fun h hh => ?_, ?_⟩
    · simpa using add_mem (h₁ a ha) (h₂ a ha)
    · simpa using J.add_mem (j₁ h hh) (j₂ h hh)
    · have := add_mem e₁ e₂
      convert this using 1
      simp only [Prod.snd_add, Prod.fst_add, Derivation.add_apply]
      ring
  zero_mem' := ⟨fun a _ => by simp, fun h _ => by simp, by simp⟩
  smul_mem' := by
    rintro r w ⟨h₁, j₁, e₁⟩
    refine ⟨fun a ha => ?_, fun h hh => ?_, ?_⟩
    · change (r : K) * w.1 a ∈ Y.exists_chart_for_parameter_fiber b
      exact mul_mem r.2 (h₁ a ha)
    · exact J.smul_mem r (j₁ h hh)
    · have := mul_mem r.2 e₁
      convert this using 1
      change (r : K) * w.2 + (r : K) * w.1 (Y.x b) / Y.x b = _
      ring

def polynomial_dual_submodule (Y : ProjectiveImageCriterion k K) (b : Fin (Y.M + 1)) (N : Submodule (Y.exists_chart_for_parameter_fiber b) (polynomial_data_5 k K)) :
    Submodule (Y.exists_chart_for_parameter_fiber b) (Module.Dual K (polynomial_data_5 k K)) where
  carrier := {ω | ∀ w ∈ N, ω w ∈ Y.exists_chart_for_parameter_fiber b}
  add_mem' := by
    intro ω₁ ω₂ h₁ h₂ w hw
    simpa using add_mem (h₁ w hw) (h₂ w hw)
  zero_mem' := fun w _ => by simp
  smul_mem' := by
    intro r ω h w hw
    change (r : K) * ω w ∈ Y.exists_chart_for_parameter_fiber b
    exact mul_mem r.2 (h w hw)

def projective_fiber_condition {n s : ℕ} (Y₀ Y : ProjectiveImageCriterion k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)) (z : Fin n → K)
    (a : Fin n → ℕ) (l : Fin s) : Prop :=
  (∀ i, z i ∈ Y.localRing_1 b q ∧ z i ≠ 0 ∧
      ∀ w ∈ Y.localRing_1 b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.localRing_1 b q →
        w / z i ∈ Y.localRing_1 b q) ∧
    (∀ w ∈ Y.localRing_1 b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.localRing_1 b q) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
    aeval Y₀.x (g l) ≠ 0 ∧ (∏ i, z i ^ a i) / (aeval Y₀.x (g l) / Y₀.x b₀ ^ d) ∈ Y.localRing_1 b q ∧
      ∀ l', aeval Y₀.x (g l') / Y₀.x b₀ ^ d / ∏ i, z i ^ a i ∈ Y.localRing_1 b q

theorem projective_image_polynomial_condition.local {n s d : ℕ} {Y₀ Y : ProjectiveImageCriterion k K}
    {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} (h : projective_image_polynomial_condition Y₀ Y g d n) (b : Fin (Y.M + 1)) :
    Algebra.Smooth k (Y.exists_chart_for_parameter_fiber b) ∧
      ∃ b₀, Y₀.exists_chart_for_parameter_fiber b₀ ≤ Y.exists_chart_for_parameter_fiber b ∧ ∀ q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b), q.asIdeal.IsMaximal →
        ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), projective_fiber_condition Y₀ Y g d b₀ b q z a l :=
  h b

theorem mem_local_ring_of_mem_chart (Y : ProjectiveImageCriterion k K) (b : Fin (Y.M + 1))
    (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)) {w : K} (hw : w ∈ Y.exists_chart_for_parameter_fiber b) : w ∈ Y.localRing_1 b q :=
  ⟨1, q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top, by simpa using hw⟩

theorem div_coordinate_mem_chart_1 (Y : ProjectiveImageCriterion k K) (b i : Fin (Y.M + 1)) : Y.x i / Y.x b ∈ Y.exists_chart_for_parameter_fiber b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem normalized_eval_mem_chart (Y : ProjectiveImageCriterion k K) (b : Fin (Y.M + 1))
    {F : MvPolynomial (Fin (Y.M + 1)) k} {e : ℕ} (hF : F.IsHomogeneous e) :
    aeval Y.x F / Y.x b ^ e ∈ Y.exists_chart_for_parameter_fiber b := by
  have h := PrimeFieldPolynomial.aeval_smul_of_is_homogeneous hF (Y.x b)⁻¹ Y.x
  have hx : (Y.x b)⁻¹ • Y.x = fun i => Y.x i / Y.x b := by
    funext i
    simp [div_eq_inv_mul]
  rw [hx, inv_pow, ← div_eq_inv_mul] at h
  rw [← h, ProjectiveImageCriterion.exists_chart_for_parameter_fiber, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨F, rfl⟩

theorem projective_chart_value_fiber {s : ℕ} {Y₀ Y : ProjectiveImageCriterion k K} {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {d : ℕ}
    (hg : ∀ l, (g l).IsHomogeneous d) {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)}
    (hb : Y₀.exists_chart_for_parameter_fiber b₀ ≤ Y.exists_chart_for_parameter_fiber b) (l : Fin s) : projective_chart_value Y₀ g d b₀ l ∈ Y.exists_chart_for_parameter_fiber b :=
  hb (normalized_eval_mem_chart Y₀ b₀ (hg l))

end w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3

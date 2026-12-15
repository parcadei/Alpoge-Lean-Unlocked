module
public import P.AnalyticMatrixBoundTransfer_M01925
import Mathlib.Tactic.LinearCombination

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory Matrix

section Realize

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F}

private abbrev period_function_eval (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (k : F) (z : Fin g → ℂ) : ℂ :=
  twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ k z

omit [Field F] [Algebra L F] in
private lemma mem_theta_ideal_iff (P : MvPolynomial (Der_100 g M) L) :
    P ∈ period_relation_ideal L i τ M ↔
      ∀ z, MvPolynomial.eval₂ i (fun c => the_102 M τ z c) P = 0 := by
  rw [period_relation_ideal, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => the_102 M τ z c) P
  have hi : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  rw [hi] at h
  exact Iff.of_eq (congrArg (· = (0 : ℂ)) h)

private lemma period_function_eval_fraction (hτ : Siegel_1 τ) (h_loc_2886 : analytic_number_field_transfer_condition)
    (hρ : period_evaluation_compatible L i τ M F ρ) (P Q : MvPolynomial (Der_100 g M) L) (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, MvPolynomial.eval₂ i (fun c => the_102 M τ z c) Q ≠ 0 ∧
      period_function_eval i τ ρ (ρ P / ρ Q) z =
        MvPolynomial.eval₂ i (fun c => the_102 M τ z c) P /
          MvPolynomial.eval₂ i (fun c => the_102 M τ z c) Q := by
  have hnot : ∀ R, ρ R ≠ 0 → R ∉ period_relation_ideal L i τ M := fun R hR hmem =>
    hR (RingHom.mem_ker.mp (hρ ▸ hmem))
  have hex : ∃ PQ : MvPolynomial (Der_100 g M) L × MvPolynomial (Der_100 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ P / ρ Q = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, rfl⟩
  obtain ⟨hQ', hPQ⟩ := hex.choose_spec
  have h_loc_4251 : P * hex.choose.2 - hex.choose.1 * Q ∈ period_relation_ideal L i τ M := by
    rw [← hρ, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
    exact (div_eq_div_iff hQ hQ').mp hPQ
  have exists_ad_nilpotent_eigenvector_of_row_pairings := (mem_theta_ideal_iff _).mp h_loc_4251
  filter_upwards [h_loc_2886 g M τ hτ L i Q (hnot Q hQ),
    h_loc_2886 g M τ hτ L i hex.choose.2 (hnot _ hQ')] with z h₁ h₂
  refine ⟨h₁, ?_⟩
  have h₃ := exists_ad_nilpotent_eigenvector_of_row_pairings z
  simp only [eval₂_sub, eval₂_mul] at h₃
  simp only [period_function_eval, twisted_period_evaluation, hex, ↓reduceDIte, twisted_theta_evaluation, Equiv.refl_apply,
    one_mul]
  rw [div_eq_div_iff h₂ h₁]
  linear_combination -h₃

private lemma exists_local_quotient_1 {hM : 0 < M}
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : Der_100 g M)) ≠ 0)
    (k : F) (hk : k ∈ evaluation_field hM ρ) :
    ∃ P Q : MvPolynomial (Der_100 g M) L, ρ Q ≠ 0 ∧ k = ρ P / ρ Q := by
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨X c, _, h₀, rfl⟩
  | algebraMap a =>
    refine ⟨C a, 1, by simp, ?_⟩
    rw [map_one, div_one, algHom_C]
  | add x y _ _ hx hy =>
    obtain ⟨P₁, Q₁, h₁, rfl⟩ := hx
    obtain ⟨P₂, Q₂, h₂, rfl⟩ := hy
    refine ⟨P₁ * Q₂ + Q₁ * P₂, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ h₁ h₂]
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, inv_div _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P₁, Q₁, h₁, rfl⟩ := hx
    obtain ⟨P₂, Q₂, h₂, rfl⟩ := hy
    refine ⟨P₁ * P₂, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]

end Realize


section Ring

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F}
  {hM : 0 < M}

private lemma period_eval_mul_ae (hτ : Siegel_1 τ) (h_loc_2886 : analytic_number_field_transfer_condition)
    (hρ : period_evaluation_compatible L i τ M F ρ)
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : Der_100 g M)) ≠ 0)
    (k₁ k₂ : evaluation_field hM ρ) :
    ∀ᵐ z, period_function_eval i τ ρ ((k₁ * k₂ : evaluation_field hM ρ) : F) z =
      period_function_eval i τ ρ (k₁ : F) z * period_function_eval i τ ρ (k₂ : F) z := by
  obtain ⟨P₁, Q₁, h₁, e₁⟩ := exists_local_quotient_1 h₀ (k₁ : F) k₁.2
  obtain ⟨P₂, Q₂, h₂, e₂⟩ := exists_local_quotient_1 h₀ (k₂ : F) k₂.2
  have h₁₂ : ρ (Q₁ * Q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero h₁ h₂
  filter_upwards [period_function_eval_fraction hτ h_loc_2886 hρ (P₁ * P₂) _ h₁₂,
    period_function_eval_fraction hτ h_loc_2886 hρ P₁ Q₁ h₁, period_function_eval_fraction hτ h_loc_2886 hρ P₂ Q₂ h₂]
    with z h h₁' h₂'
  have e : ((k₁ * k₂ : evaluation_field hM ρ) : F) = ρ (P₁ * P₂) / ρ (Q₁ * Q₂) := by
    rw [IntermediateField.coe_mul, e₁, e₂, map_mul, map_mul, div_mul_div_comm]
  rw [e, h.2, e₁, h₁'.2, e₂, h₂'.2, eval₂_mul, eval₂_mul, div_mul_div_comm]

private lemma period_eval_add_ae (hτ : Siegel_1 τ) (h_loc_2886 : analytic_number_field_transfer_condition)
    (hρ : period_evaluation_compatible L i τ M F ρ)
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : Der_100 g M)) ≠ 0)
    (k₁ k₂ : evaluation_field hM ρ) :
    ∀ᵐ z, period_function_eval i τ ρ ((k₁ + k₂ : evaluation_field hM ρ) : F) z =
      period_function_eval i τ ρ (k₁ : F) z + period_function_eval i τ ρ (k₂ : F) z := by
  obtain ⟨P₁, Q₁, h₁, e₁⟩ := exists_local_quotient_1 h₀ (k₁ : F) k₁.2
  obtain ⟨P₂, Q₂, h₂, e₂⟩ := exists_local_quotient_1 h₀ (k₂ : F) k₂.2
  have h₁₂ : ρ (Q₁ * Q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero h₁ h₂
  filter_upwards [period_function_eval_fraction hτ h_loc_2886 hρ (P₁ * Q₂ + Q₁ * P₂) _ h₁₂,
    period_function_eval_fraction hτ h_loc_2886 hρ P₁ Q₁ h₁, period_function_eval_fraction hτ h_loc_2886 hρ P₂ Q₂ h₂]
    with z h h₁' h₂'
  have e : ((k₁ + k₂ : evaluation_field hM ρ) : F) = ρ (P₁ * Q₂ + Q₁ * P₂) / ρ (Q₁ * Q₂) := by
    rw [IntermediateField.coe_add, e₁, e₂, map_add, map_mul, map_mul, map_mul,
      div_add_div _ _ h₁ h₂]
  rw [e, h.2, e₁, h₁'.2, e₂, h₂'.2, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul,
    div_add_div _ _ h₁'.1 h₂'.1]

private lemma period_eval_zero_ae (hτ : Siegel_1 τ) (h_loc_2886 : analytic_number_field_transfer_condition)
    (hρ : period_evaluation_compatible L i τ M F ρ) : ∀ᵐ z, period_function_eval i τ ρ (0 : F) z = 0 := by
  filter_upwards [period_function_eval_fraction hτ h_loc_2886 hρ 0 1 (by simp)] with z h
  rw [show (0 : F) = ρ 0 / ρ 1 by simp, h.2, eval₂_zero, zero_div]

private lemma period_eval_one_ae (hτ : Siegel_1 τ) (h_loc_2886 : analytic_number_field_transfer_condition)
    (hρ : period_evaluation_compatible L i τ M F ρ) : ∀ᵐ z, period_function_eval i τ ρ (1 : F) z = 1 := by
  filter_upwards [period_function_eval_fraction hτ h_loc_2886 hρ 1 1 (by simp)] with z h
  rw [show (1 : F) = ρ 1 / ρ 1 by simp, h.2, eval₂_one, div_one]

private lemma period_eval_sum_ae_1 (hτ : Siegel_1 τ) (h_loc_2886 : analytic_number_field_transfer_condition)
    (hρ : period_evaluation_compatible L i τ M F ρ)
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : Der_100 g M)) ≠ 0)
    {ι : Type} [DecidableEq ι] (s : Finset ι) (k : ι → evaluation_field hM ρ) :
    ∀ᵐ z, period_function_eval i τ ρ ((∑ j ∈ s, k j : evaluation_field hM ρ) : F) z =
      ∑ j ∈ s, period_function_eval i τ ρ (k j : F) z := by
  induction s using Finset.induction_on with
  | empty => simpa using period_eval_zero_ae hτ h_loc_2886 hρ
  | insert j s hj ih =>
    filter_upwards [ih, period_eval_add_ae hτ h_loc_2886 hρ h₀ (k j) (∑ j ∈ s, k j)] with z h₁ h₂
    rw [Finset.sum_insert hj, Finset.sum_insert hj, h₂, h₁]

private lemma period_eval_sum_ae (hτ : Siegel_1 τ) (h_loc_2886 : analytic_number_field_transfer_condition)
    (hρ : period_evaluation_compatible L i τ M F ρ)
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : Der_100 g M)) ≠ 0)
    {ι : Type} [DecidableEq ι] (s : Finset ι) (k : ι → evaluation_field hM ρ) :
    ∀ᵐ z, period_function_eval i τ ρ ((∏ j ∈ s, k j : evaluation_field hM ρ) : F) z =
      ∏ j ∈ s, period_function_eval i τ ρ (k j : F) z := by
  induction s using Finset.induction_on with
  | empty => simpa using period_eval_one_ae hτ h_loc_2886 hρ
  | insert j s hj ih =>
    filter_upwards [ih, period_eval_mul_ae hτ h_loc_2886 hρ h₀ (k j) (∏ j ∈ s, k j)] with z h₁ h₂
    rw [Finset.prod_insert hj, Finset.prod_insert hj, h₂, h₁]

private lemma period_eval_pow_ae (hτ : Siegel_1 τ) (h_loc_2886 : analytic_number_field_transfer_condition)
    (hρ : period_evaluation_compatible L i τ M F ρ)
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : Der_100 g M)) ≠ 0)
    (k : evaluation_field hM ρ) (n : ℕ) :
    ∀ᵐ z, period_function_eval i τ ρ ((k ^ n : evaluation_field hM ρ) : F) z =
      period_function_eval i τ ρ (k : F) z ^ n := by
  simpa [Finset.prod_const] using period_eval_sum_ae hτ h_loc_2886 hρ h₀ (Finset.range n) fun _ => k

end Ring

section Disjoint

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F}

private lemma sum_equiv_fin_of_supported {ι X : Type} [Fintype ι] [AddCommMonoid X] (s : Finset ι)
    (f : ι → X) (hf : ∀ j ∉ s, f j = 0) :
    ∑ k : Fin s.card, f (s.equivFin.symm k) = ∑ j, f j := by
  rw [Fintype.sum_equiv s.equivFin.symm (fun k => f (s.equivFin.symm k)) (fun x : s => f x)
    (fun _ => rfl), Finset.sum_coe_sort s f]
  exact Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => hf j hj)

private lemma exists_relation_of_period_relation_ae (hM : 0 < M) (hτ : Siegel_1 τ) (h_loc_2886 : analytic_number_field_transfer_condition)
    (hρ : period_evaluation_compatible L i τ M F ρ)
    (h_loc_10636 : ∀ (n : ℕ) (r : Fin n → evaluation_field hM ρ) (c : Fin n → ℂ), c ≠ 0 →
      (∀ᵐ z, ∑ j, c j * period_function_eval i τ ρ ((r j : evaluation_field hM ρ) : F) z = 0) →
        ∃ e : Fin n → evaluation_field hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
          ∑ j, e j * r j = 0)
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : Der_100 g M)) ≠ 0)
    (b : Der_100 g M) (φ : affine_chart_to_sections hM ρ b →+* ℂ)
    (hφ : ∀ k : affine_chart_to_sections hM ρ b, IsAlgebraic L (k : evaluation_field hM ρ) →
      ∀ᵐ z, period_function_eval i τ ρ (((k : evaluation_field hM ρ)) : F) z = φ k)
    {ι : Type} [Fintype ι] [DecidableEq ι] (r : ι → affine_chart_to_sections hM ρ b) (s : Finset ι) :
    ∀ c : ι → ℂ, (∀ j ∉ s, c j = 0) →
      (∀ᵐ z, ∑ j, c j * period_function_eval i τ ρ ((r j : evaluation_field hM ρ) : F) z = 0) →
        ∑ j, c j * φ (r j) = 0 := by
  induction s using Finset.strongInduction with
  | H s ih =>
  intro c hcs hae
  by_cases hc : c = 0
  · simp [hc]
  have hc' : (fun k => c (s.equivFin.symm k)) ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
    have hjs : j ∈ s := by by_contra h; exact hj (hcs j h)
    intro h
    apply hj
    have := congrFun h (s.equivFin ⟨j, hjs⟩)
    simpa using this
  have h_loc_1162 : ∀ᵐ z, ∑ k, c (s.equivFin.symm k) *
      period_function_eval i τ ρ ((r (s.equivFin.symm k) : evaluation_field hM ρ) : F) z = 0 := by
    filter_upwards [hae] with z hz
    rw [← hz]
    exact sum_equiv_fin_of_supported s
      (fun j => c j * period_function_eval i τ ρ ((r j : evaluation_field hM ρ) : F) z)
      (fun j hj => by simp [hcs j hj])
  obtain ⟨E, h_loc_25211, h_loc_1940, h_mem_1768⟩ :=
    h_loc_10636 s.card (fun k => (r (s.equivFin.symm k) : evaluation_field hM ρ))
      (fun k => c (s.equivFin.symm k)) hc' h_loc_1162
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp h_loc_1940
  set j₀ : ι := (s.equivFin.symm k₀ : ι)
  have degree_budget : j₀ ∈ s := (s.equivFin.symm k₀).2
  let f : ι → evaluation_field hM ρ := fun j =>
    if h : j ∈ s then E (s.equivFin ⟨j, h⟩) / E k₀ else 0
  have hfe : ∀ k, f (s.equivFin.symm k) = E k / E k₀ := fun k => by
    simp [f]
  have hf₀ : f j₀ = 1 := by rw [hfe, div_self hk₀]
  have pairing_sub_left : ∀ j ∉ s, f j = 0 := fun j hj => by simp [f, hj]
  have h_loc_12255 : ∀ j, IsAlgebraic L (f j) := by
    intro j
    by_cases hj : j ∈ s
    · have h₁ := (mem_algebraicClosure_iff (F := L)).mpr (h_loc_25211 (s.equivFin ⟨j, hj⟩))
      have h₂ := (mem_algebraicClosure_iff (F := L)).mpr (h_loc_25211 k₀)
      simpa [f, hj] using mem_algebraicClosure_iff.mp (div_mem h₁ h₂)
    · simpa [f, hj] using (isAlgebraic_zero : IsAlgebraic L (0 : evaluation_field hM ρ))
  let definable_relation_of_terms : ι → affine_chart_to_sections hM ρ b := fun j =>
    ⟨f j, Algebra.subset_adjoin (Set.mem_union_left _ (h_loc_12255 j))⟩
  have h_loc_743 : ∑ j, f j * (r j : evaluation_field hM ρ) = 0 := by
    rw [← sum_equiv_fin_of_supported s (fun j => f j * (r j : evaluation_field hM ρ))
      (fun j hj => by simp [pairing_sub_left j hj])]
    simp only [hfe, div_eq_inv_mul, mul_assoc]
    rw [← Finset.mul_sum, h_mem_1768, mul_zero]
  have h_mem_1513 : ∑ j, definable_relation_of_terms j * r j = 0 := by
    apply Subtype.ext
    simpa [definable_relation_of_terms] using h_loc_743
  have coefficient_linear_map_3 : ∀ᵐ z, ∑ j, φ (definable_relation_of_terms j) *
      period_function_eval i τ ρ ((r j : evaluation_field hM ρ) : F) z = 0 := by
    have szp_100 : ∀ᵐ z, ∀ j, period_function_eval i τ ρ ((definable_relation_of_terms j : evaluation_field hM ρ) : F) z =
        φ (definable_relation_of_terms j) := ae_all_iff.mpr fun j => hφ (definable_relation_of_terms j) (h_loc_12255 j)
    have hmul : ∀ᵐ z, ∀ j, period_function_eval i τ ρ
        ((f j * (r j : evaluation_field hM ρ) : evaluation_field hM ρ) : F) z =
        period_function_eval i τ ρ (f j : F) z *
          period_function_eval i τ ρ ((r j : evaluation_field hM ρ) : F) z :=
      ae_all_iff.mpr fun j => period_eval_mul_ae hτ h_loc_2886 hρ h₀ _ _
    filter_upwards [szp_100, hmul, period_eval_sum_ae_1 hτ h_loc_2886 hρ h₀ Finset.univ
      (fun j => f j * (r j : evaluation_field hM ρ)), period_eval_zero_ae hτ h_loc_2886 hρ]
      with z h₁ h₂ h₃ h₄
    rw [h_loc_743, IntermediateField.coe_zero, h₄] at h₃
    rw [h₃]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h₂ j, ← h₁ j]
  set c' : ι → ℂ := fun j => c j - c j₀ * φ (definable_relation_of_terms j)
  have h_loc_24064 : ∀ j ∉ s.erase j₀, c' j = 0 := by
    intro j hj
    by_cases h_loc_15441 : j = j₀
    · subst h_loc_15441
      have : definable_relation_of_terms j₀ = 1 := Subtype.ext hf₀
      simp [c', this]
    · have hjs : j ∉ s := fun h => hj (Finset.mem_erase.mpr ⟨h_loc_15441, h⟩)
      have : definable_relation_of_terms j = 0 := Subtype.ext (pairing_sub_left j hjs)
      simp [c', this, hcs j hjs]
  have h_loc_19626 : ∀ᵐ z, ∑ j, c' j *
      period_function_eval i τ ρ ((r j : evaluation_field hM ρ) : F) z = 0 := by
    filter_upwards [hae, coefficient_linear_map_3] with z h₁ h₂
    simp only [c', sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, h₁, h₂,
      mul_zero, sub_zero]
  have h_loc_17198 := ih (s.erase j₀) (Finset.erase_ssubset degree_budget) c' h_loc_24064 h_loc_19626
  have h_loc_18500 : ∑ j, φ (definable_relation_of_terms j) * φ (r j) = 0 := by
    simpa [map_sum, map_mul] using congrArg φ h_mem_1513
  simp only [c', sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, h_loc_18500,
    mul_zero, sub_zero] at h_loc_17198
  exact h_loc_17198

end Disjoint

section Periodic

variable {g M : ℕ}

private lemma dot_product_mul_vec_symm {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (x y : Fin g → ℂ) : x ⬝ᵥ τ *ᵥ y = y ⬝ᵥ τ *ᵥ x := by
  have h : x ᵥ* τ = τ *ᵥ x := by simpa [hτ.eq] using vecMul_transpose τ x
  rw [dotProduct_mulVec, h, dotProduct_comm]

private lemma theta_lattice_shift_formula (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (v : Fin g → ℤ) (z : Fin g → ℂ) (c : Der_100 g M) :
    the_102 M τ (z + τ *ᵥ fun j => ((M * v j : ℤ) : ℂ)) c =
      Complex.exp (-(Real.pi * Complex.I * ((fun j => ((M * v j : ℤ) : ℂ)) ⬝ᵥ
        τ *ᵥ fun j => ((M * v j : ℤ) : ℂ))) -
        2 * Real.pi * Complex.I * ((fun j => ((M * v j : ℤ) : ℂ)) ⬝ᵥ z)) *
        the_102 M τ z c := by
  simp only [the_102]
  rw [← tsum_mul_left]
  conv_rhs => rw [← (Equiv.addRight (fun j => (M : ℤ) * v j)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  set m : Fin g → ℂ := fun j => ((M * v j : ℤ) : ℂ) with hm
  set U : Fin g → ℂ := fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M with hU
  set B : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M with hB
  have h₁ : (fun j => (((Equiv.addRight fun j => (M : ℤ) * v j) n j : ℤ) : ℂ) +
      ((c.1 j : ℕ) : ℂ) / M) = U + m := by
    funext j
    simp only [Equiv.coe_addRight, Pi.add_apply, Int.cast_add, U, m]
    ring
  have h₂ : (fun j => (z + τ *ᵥ m) j + ((c.2 j : ℕ) : ℂ) / M) = z + τ *ᵥ m + B := rfl
  have h₃ : (fun j => z j + ((c.2 j : ℕ) : ℂ) / M) = z + B := rfl
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_le_1496 : m ⬝ᵥ B = ((∑ j, v j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [dotProduct, m, B]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hsym := dot_product_mul_vec_symm hτ U m
  rw [h₁, h₂, h₃]
  refine ⟨-(∑ j, v j * ((c.2 j : ℕ) : ℤ)), ?_⟩
  simp only [dotProduct_add, add_dotProduct, mulVec_add]
  push_cast at h_le_1496 ⊢
  linear_combination (Real.pi * Complex.I) * hsym - (2 * Real.pi * Complex.I) * h_le_1496

end Periodic

section GradedScalingLift

variable {g M : ℕ}

private lemma eval_scaled_theta_coordinates (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (j₀ : Fin g) {P : MvPolynomial (Der_100 g M) ℂ}
    (hP : P ∈ period_relation_ideal ℂ (RingHom.id ℂ) τ M) (z : Fin g → ℂ) (t : ℂ) :
    MvPolynomial.eval (fun c => the_102 M τ z c * t) P = 0 := by
  set q : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C
    (fun c => Polynomial.C (the_102 M τ z c) * Polynomial.X) P with h_arg_1052
  have hq : ∀ t, q.eval t = MvPolynomial.eval (fun c => the_102 M τ z c * t) P := by
    intro t
    have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) Polynomial.C
      (fun c => Polynomial.C (the_102 M τ z c) * Polynomial.X) P
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by ext; simp
    rw [hC] at h
    change Polynomial.evalRingHom t q = MvPolynomial.eval₂ (RingHom.id ℂ) _ P
    rw [h_arg_1052, h]
    congr 1
    funext c
    simp
  let m : ℕ → Fin g → ℂ := fun k j => ((M * (Pi.single j₀ (k : ℤ) : Fin g → ℤ) j : ℤ) : ℂ)
  let e : ℕ → ℂ := fun k => Complex.exp (-(Real.pi * Complex.I * (m k ⬝ᵥ τ *ᵥ m k)) -
    2 * Real.pi * Complex.I * (m k ⬝ᵥ z))
  have scaled_root_bound : ∀ k, q.IsRoot (e k) := by
    intro k
    rw [Polynomial.IsRoot.def, hq]
    have hθ : (fun c => the_102 M τ z c * e k) =
        fun c => the_102 M τ (z + τ *ᵥ m k) c := by
      funext c
      rw [theta_lattice_shift_formula hM hτ.1, mul_comm]
    rw [hθ]
    exact (mem_theta_ideal_iff P).mp hP _
  have hinf : (Set.range e).Infinite := by
    intro hfin
    obtain ⟨R, hR⟩ := (hfin.image (fun w : ℂ => ‖w‖)).bddAbove
    have hbound : ∀ k, ‖e k‖ ≤ R := fun k => hR ⟨e k, ⟨k, rfl⟩, rfl⟩
    have hs : 0 < (τ j₀ j₀).im := by simpa using hτ.2.diag_pos (i := j₀)
    have hm : ∀ k, m k = Pi.single j₀ (((M : ℝ) * k : ℝ) : ℂ) := by
      intro k
      funext j
      by_cases hj : j = j₀
      · subst hj; simp [m]
      · simp [m, hj]
    have hnorm : ∀ k, ‖e k‖ = Real.exp (Real.pi * ((M : ℝ) * k) ^ 2 * (τ j₀ j₀).im +
        2 * Real.pi * ((M : ℝ) * k) * (z j₀).im) := by
      intro k
      simp only [e, Complex.norm_exp, hm]
      congr 1
      simp [Complex.mul_re, Complex.mul_im]
      ring
    set s := (τ j₀ j₀).im
    set u := (z j₀).im
    have hπ := Real.pi_pos
    set A := (2 * Real.pi * |u| + |R| + 1) / (Real.pi * s)
    have hA : Real.pi * s * A = 2 * Real.pi * |u| + |R| + 1 := by
      simp only [A]
      field_simp
    set k : ℕ := ⌈A⌉₊ + 1
    have h_loc_24641 : A ≤ k := by
      have := Nat.le_ceil A
      simp only [k]
      push_cast
      linarith
    have val_151 : (1 : ℝ) ≤ k := by
      simp only [k]
      push_cast
      linarith [(Nat.cast_nonneg ⌈A⌉₊ : (0 : ℝ) ≤ ⌈A⌉₊)]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hx1 : (1 : ℝ) ≤ (M : ℝ) * k := by nlinarith
    have hxk : (k : ℝ) ≤ (M : ℝ) * k := by nlinarith
    have hxA : 2 * Real.pi * |u| + |R| + 1 ≤ Real.pi * s * ((M : ℝ) * k) := by
      rw [← hA]
      exact mul_le_mul_of_nonneg_left (h_loc_24641.trans hxk) (by positivity)
    have hle := (Real.add_one_le_exp _).trans ((hnorm k).symm.le.trans (hbound k))
    have hx0 : (0 : ℝ) ≤ (M : ℝ) * k := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxA hx0, mul_nonneg hx0
      (by linarith [neg_abs_le u] : (0 : ℝ) ≤ |u| + u), le_abs_self R, abs_nonneg R]
  have tan_101 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q
    (hinf.mono (by rintro _ ⟨k, rfl⟩; exact scaled_root_bound k))
  rw [← hq, tan_101, Polynomial.eval_zero]

end GradedScalingLift

theorem number_field_measure_estimate : analytic_growth_hypothesis_3 := by
  intro h_loc_25007 _ h_loc_2886 h_arg_4890 h_loc_10636 g
  obtain ⟨M₁, hM₁, h_le_1259⟩ := h_arg_4890 g
  obtain ⟨M₂, hM₂, hIn⟩ := h_loc_10636 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b φ _ hφ => ?_⟩
  have hd₁ : M₁ ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hd₂ : M₂ ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  have hX : ∀ c, ρ (X c) ≠ 0 := by
    intro c h
    obtain ⟨z, hz⟩ := h_loc_25007 g M τ hτ c
    have hmem : (X c : MvPolynomial (Der_100 g M) L) ∈ period_relation_ideal L i τ M := by
      rw [← hρ]
      exact RingHom.mem_ker.mpr h
    exact hz (by simpa using (mem_theta_ideal_iff _).mp hmem z)
  have h₀ := hX ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩))
  have h_loc_18213 : ∀ c, (evaluation_coordinate hM ρ c : F) =
      ρ (X c) / ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩))) := fun c => rfl
  have hxb : evaluation_coordinate hM ρ b ≠ 0 := by
    intro h
    have h' := congrArg (fun k : evaluation_field hM ρ => (k : F)) h
    simp only [h_loc_18213, IntermediateField.coe_zero] at h'
    exact div_ne_zero (hX b) h₀ h'
  let T : Der_100 g M → affine_chart_to_sections hM ρ b := fun c =>
    ⟨evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b,
      Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩
  have hle_123 : φ (T b) = 1 := by
    rw [show T b = 1 from Subtype.ext (div_self hxb), map_one]
  have h_mem_1883 : ∀ c, ((T c : evaluation_field hM ρ) : F) = ρ (X c) / ρ (X b) := by
    intro c
    simp only [T, IntermediateField.coe_div, h_loc_18213]
    rw [div_div_div_cancel_right₀ h₀]
  change ∃ z, the_102 M τ z b ≠ 0 ∧
    ∀ c, φ (T c) = the_102 M τ z c / the_102 M τ z b
  rcases isEmpty_or_nonempty (Fin g) with hg | hg
  · obtain ⟨z, hz⟩ := h_loc_25007 g M τ hτ b
    refine ⟨z, hz, fun c => ?_⟩
    obtain rfl : c = b := Subsingleton.elim _ _
    rw [hle_123, div_self hz]
  obtain ⟨j₀⟩ := hg
  have hrel : ∀ P ∈ period_relation_ideal ℂ (RingHom.id ℂ) τ M,
      MvPolynomial.eval (fun c => φ (T c)) P = 0 := by
    intro P hP
    have h_monic_17 : ∀ α : Der_100 g M →₀ ℕ, ∏ c, φ (T c) ^ α c = φ (∏ c, T c ^ α c) := by
      intro α
      simp [map_prod, map_pow]
    rw [MvPolynomial.eval_eq']
    simp only [h_monic_17]
    rw [← Finset.sum_coe_sort P.support]
    refine exists_relation_of_period_relation_ae hM hτ h_loc_2886 hρ (hIn M hM hd₂ τ hτ L i y hy F ρ hρ) h₀ b φ hφ
      (fun α : P.support => ∏ c, T c ^ (α : Der_100 g M →₀ ℕ) c) Finset.univ
      (fun α => P.coeff (α : Der_100 g M →₀ ℕ)) (by simp) ?_
    have hT : ∀ᵐ z, ∀ c, period_function_eval i τ ρ ((T c : evaluation_field hM ρ) : F) z =
        the_102 M τ z c / the_102 M τ z b := by
      rw [ae_all_iff]
      intro c
      filter_upwards [period_function_eval_fraction hτ h_loc_2886 hρ (X c) (X b) (hX b)] with z h
      rw [h_mem_1883, h.2, eval₂_X, eval₂_X]
    have height_bound_prod : ∀ᵐ z, ∀ α : P.support, period_function_eval i τ ρ
        (((∏ c, T c ^ (α : Der_100 g M →₀ ℕ) c : affine_chart_to_sections hM ρ b) :
          evaluation_field hM ρ) : F) z =
        ∏ c, period_function_eval i τ ρ ((T c : evaluation_field hM ρ) : F) z ^
          (α : Der_100 g M →₀ ℕ) c := by
      rw [ae_all_iff]
      intro α
      have ten_101 : ∀ᵐ z, ∀ c, period_function_eval i τ ρ
          ((((T c : evaluation_field hM ρ)) ^ (α : Der_100 g M →₀ ℕ) c :
            evaluation_field hM ρ) : F) z =
          period_function_eval i τ ρ ((T c : evaluation_field hM ρ) : F) z ^
            (α : Der_100 g M →₀ ℕ) c :=
        ae_all_iff.mpr fun c => period_eval_pow_ae hτ h_loc_2886 hρ h₀ _ _
      filter_upwards [period_eval_sum_ae hτ h_loc_2886 hρ h₀ Finset.univ
        (fun c => (T c : evaluation_field hM ρ) ^ (α : Der_100 g M →₀ ℕ) c), ten_101]
        with z h₁ h₂
      have hc : ((∏ c, T c ^ (α : Der_100 g M →₀ ℕ) c : affine_chart_to_sections hM ρ b) :
          evaluation_field hM ρ) =
          ∏ c, (T c : evaluation_field hM ρ) ^ (α : Der_100 g M →₀ ℕ) c := by
        push_cast
        rfl
      rw [hc, h₁]
      exact Finset.prod_congr rfl fun c _ => h₂ c
    filter_upwards [hT, height_bound_prod] with z h₁ h₂
    have house_zero_2 := eval_scaled_theta_coordinates hM hτ j₀ hP z (the_102 M τ z b)⁻¹
    rw [MvPolynomial.eval_eq', ← Finset.sum_coe_sort P.support] at house_zero_2
    rw [← house_zero_2]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [h₂ α]
    congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [h₁ c, div_eq_mul_inv]
  have hp0 : (fun c => φ (T c)) ≠ 0 := fun h => by simpa [hle_123] using congrFun h b
  obtain ⟨z, κ, _, hz⟩ := h_le_1259 M hM hd₁ τ hτ _ hp0 hrel
  have hb : κ * the_102 M τ z b = 1 := by rw [← hz b, hle_123]
  have h_loc_12994 : the_102 M τ z b ≠ 0 := right_ne_zero_of_mul_eq_one hb
  refine ⟨z, h_loc_12994, fun c => ?_⟩
  rw [hz c, eq_div_iff h_loc_12994, mul_right_comm, hb, one_mul]

end w_arith.AbelianHeights_1

import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.F

noncomputable section

open Filter Topology

abbrev IrreducibleChartCriterion : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

abbrev X (N ℓ : ℕ) : Type := (Fin N → ℂ) × (Fin ℓ → ℂ)

abbrev analytic_index_family (α : Type) : Type := ℕ → Finset α

abbrev UltrafilterSpecialization (N ℓ : ℕ) : Type := analytic_index_family (X N ℓ)

def eval_product_coeff_relation (w : ℂ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)

def RationalMatrixFamilyBounds (T : ℕ → ℝ) (m : ℕ) : ℝ := Real.log (T m) ^ 2

def power_series_evaluation_condition {α : Type} (S : analytic_index_family α) (P : ℕ → α → Prop) : Prop :=
  ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S m, P m x

def ContainsSpecialLinear_1 {α : Type} (T : ℕ → ℝ) (S : analytic_index_family α) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ m in IrreducibleChartCriterion, T m ^ η ≤ ((S m).card : ℝ)

def presentation_transform_compatible {α : Type} (S' S : analytic_index_family α) : Prop := ∀ m, S' m ⊆ S m

def Base {N ℓ : ℕ} (T : ℕ → ℝ) (S : UltrafilterSpecialization N ℓ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ power_series_evaluation_condition S (fun m x => ‖x.1‖ ≤ T m ^ (-η))

structure HomogeneousEliminationData (ℓ : ℕ) where
  r : ℕ
  p : ℕ
  lam : ℕ → Fin r → ℂ
  c : ℕ → Fin p → ℂ
  κ : Fin p → Fin ℓ → ℚ
  map_c_four_cube_ne_c_six_sq : ∀ m j, c m j ≠ 0
  tendsto_lambda_at_top : Tendsto lam IrreducibleChartCriterion (𝓝 0)

def HomogeneousEliminationData.exists_fixed_tripotent_of_idempotent {ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (m : ℕ) (E : Fin ℓ → ℂ) : Fin π.p → ℂ :=
  fun j => π.c m j * eval_product_coeff_relation (∑ i, ((π.κ j i : ℚ) : ℂ) * E i)

abbrev HomogeneousEliminationData.W {ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (N : ℕ) : Type :=
  (Fin π.r → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ)

def HomogeneousEliminationData.arg {N ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (m : ℕ) (x : X N ℓ) : π.W N :=
  (π.lam m, π.exists_fixed_tripotent_of_idempotent m x.2, x.1)

def SmallRangeSequence {N ℓ : ℕ} (T : ℕ → ℝ) (π : HomogeneousEliminationData ℓ) (S : UltrafilterSpecialization N ℓ) : Prop :=
  ∀ C : ℝ, power_series_evaluation_condition S (fun m x => ‖π.exists_fixed_tripotent_of_idempotent m x.2‖ ≤ T m ^ (-C))

def finite_matrix_family_condition {ℓ : ℕ} (π' π : HomogeneousEliminationData ℓ) : Prop :=
  ∃ R : (Fin π'.r → ℂ) × (Fin π'.p → ℂ) → (Fin π.r → ℂ) × (Fin π.p → ℂ),
    AnalyticAt ℂ R 0 ∧ R 0 = 0 ∧
      ∀ᶠ m in IrreducibleChartCriterion, ∀ E : Fin ℓ → ℂ, (π.lam m, π.exists_fixed_tripotent_of_idempotent m E) = R (π'.lam m, π'.exists_fixed_tripotent_of_idempotent m E)

def ultrafilter_function_specialization {N ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (S : UltrafilterSpecialization N ℓ) (Φ : π.W N → ℂ) (f : ℕ → X N ℓ → ℂ) : Prop :=
  AnalyticAt ℂ Φ 0 ∧ ∃ γ : ℕ → ℂ, (∀ m, γ m ≠ 0) ∧
    power_series_evaluation_condition S (fun m x => f m =ᶠ[𝓝 x] fun y => γ m * Φ (π.arg m y))

def specialization_growth_condition_2 {N ℓ : ℕ} (T : ℕ → ℝ) (S : UltrafilterSpecialization N ℓ) (f : ℕ → X N ℓ → ℂ) : Prop :=
  ∃ (π : HomogeneousEliminationData ℓ) (Φ : π.W N → ℂ), SmallRangeSequence T π S ∧ ultrafilter_function_specialization π S Φ f

def exists_zero_free_specialization_1 {N : ℕ} (j : ℕ) (t : Fin N → ℂ) : Fin N → ℂ := fun i => if (i : ℕ) < j then 0 else t i

def period_pairing_sequence (N : ℕ) (j : ℕ) : Fin N → ℂ := fun i => if (i : ℕ) = j then 1 else 0

def linear_transform_condition {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ)
    (Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) : Prop :=
  Φ =ᶠ[𝓝 0] fun w => Φ (w.1, w.2.1, A.symm (exists_zero_free_specialization_1 j (A w.2.2)))

def LaurentChainConditions {N ℓ : ℕ} (T : ℕ → ℝ) (S : UltrafilterSpecialization N ℓ) (s : ℕ) (π : HomogeneousEliminationData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) : Prop :=
  s ≤ N ∧ SmallRangeSequence T π S ∧ ∀ j : Fin s,
    AnalyticAt ℂ (P j) 0 ∧ linear_transform_condition A j (P j) ∧
      ¬ ((fun u : ℂ => P j (0, 0, u • A.symm (period_pairing_sequence N j))) =ᶠ[𝓝 0] fun _ => 0) ∧
      power_series_evaluation_condition S (fun m x => P j (π.arg m x) = 0 ∧
        fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (period_pairing_sequence N j)) ≠ 0)

def Tow_100 {N ℓ : ℕ} (T : ℕ → ℝ) (S : UltrafilterSpecialization N ℓ) (s : ℕ) : Prop :=
  ∃ (π : HomogeneousEliminationData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ), LaurentChainConditions T S s π A P

def integral_matrix_candidates {N ℓ s : ℕ} (π : HomogeneousEliminationData ℓ) (P : Fin s → π.W N → ℂ) (m : ℕ) : Set (X N ℓ) :=
  {y | ∀ j, P j (π.arg m y) = 0}

def specialization_growth_condition {N ℓ : ℕ} (T : ℕ → ℝ) (S : UltrafilterSpecialization N ℓ) : Prop :=
  ∃ κ : Fin ℓ → ℚ, κ ≠ 0 ∧ ∀ᶠ m in IrreducibleChartCriterion, ∃ c : ℝ, ∀ x ∈ S m,
    |(∑ i, ((κ i : ℚ) : ℂ) * x.2 i).im - c| ≤ RationalMatrixFamilyBounds T m

theorem presentation_transform_compatible_refl {α : Type} (S : analytic_index_family α) : presentation_transform_compatible S S := fun _ => subset_rfl

theorem power_series_evaluation_condition_mono {α : Type} {S : analytic_index_family α} {P Q : ℕ → α → Prop} (h : power_series_evaluation_condition S P)
    (hPQ : ∀ m x, P m x → Q m x) : power_series_evaluation_condition S Q :=
  h.mono fun m hm x hx => hPQ m x (hm x hx)

theorem power_series_condition_restrict {α : Type} {S S' : analytic_index_family α} {P : ℕ → α → Prop} (h : power_series_evaluation_condition S P) (hs : presentation_transform_compatible S' S) :
    power_series_evaluation_condition S' P :=
  h.mono fun m hm x hx => hm x (hs m hx)

theorem not_contains_special_linear_empty {α : Type} (T : ℕ → ℝ) (hT : Tendsto T IrreducibleChartCriterion atTop) :
    ¬ ContainsSpecialLinear_1 T (fun _ => (∅ : Finset α)) := by
  rintro ⟨η, -, h⟩
  have h2 : ∀ᶠ m in IrreducibleChartCriterion, 1 ≤ T m := hT.eventually_ge_atTop 1
  obtain ⟨m, hm, h1⟩ := (h.and h2).exists
  have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  simp at hm
  linarith

end

end AnalyticFieldExtensions_1.F

import P.HomogeneousEliminationData_M51396

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.F

noncomputable section

open Filter Topology

def exists_integral_lift_of_integer {NilpotentPeriodMap : Type} {ℓ : ℕ} (κ : NilpotentPeriodMap → Fin ℓ → ℚ) (β : NilpotentPeriodMap →₀ ℕ) : Fin ℓ → ℚ :=
  β.sum fun j n => (n : ℚ) • κ j

def mono {ι : Type} (v : ι → ℂ) (α : ι →₀ ℕ) : ℂ := α.prod fun i n => v i ^ n

def analytic_division_with_remainder : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ), AnalyticAt ℂ P 0 →
    analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞) →
    ∀ f : (Option Y → ℂ) → ℂ, AnalyticAt ℂ f 0 →
      ∃ (h : (Option Y → ℂ) → ℂ) (r : Fin μ → (Y → ℂ) → ℂ),
        AnalyticAt ℂ h 0 ∧ (∀ i, AnalyticAt ℂ (r i) 0) ∧
          f =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, r i (fun y => w (some y)) * w none ^ (i : ℕ)

def finite_monomial_expansion : Prop :=
  ∀ (Λ I NilpotentPeriodMap : Type) [Fintype Λ] [Fintype I] [Fintype NilpotentPeriodMap] (ℓ : ℕ)
    (lt : (NilpotentPeriodMap →₀ ℕ) → (NilpotentPeriodMap →₀ ℕ) → Prop), IsStrictTotalOrder (NilpotentPeriodMap →₀ ℕ) lt →
    (∀ a b c, lt a b → lt (a + c) (b + c)) → (∀ b, b ≠ 0 → lt 0 b) →
    ∀ κ : NilpotentPeriodMap → Fin ℓ → ℚ,
    ∃ (r : ℕ) (β β' : Fin r → (NilpotentPeriodMap →₀ ℕ)),
      (∀ i, lt (β' i) (β i) ∧ exists_integral_lift_of_integer κ (β i) = exists_integral_lift_of_integer κ (β' i)) ∧
      ∀ Φ : (Λ → ℂ) × (I → ℂ) × (NilpotentPeriodMap → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
        ∃ (A : Finset ((I →₀ ℕ) × (NilpotentPeriodMap →₀ ℕ)))
          (a : (I →₀ ℕ) × (NilpotentPeriodMap →₀ ℕ) → (Λ → ℂ) × (Fin r → ℂ) → ℂ)
          (U : (I →₀ ℕ) × (NilpotentPeriodMap →₀ ℕ) → (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (NilpotentPeriodMap → ℂ) → ℂ),
          Set.InjOn (exists_integral_lift_of_integer κ) (Prod.snd '' (A : Set ((I →₀ ℕ) × (NilpotentPeriodMap →₀ ℕ)))) ∧
          (∀ q ∈ A, AnalyticAt ℂ (a q) 0 ∧ AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1) ∧
          ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (NilpotentPeriodMap → ℂ)),
            (∀ i, mono w.2.2.2 (β i) = w.2.1 i * mono w.2.2.2 (β' i)) →
            Φ (w.1, w.2.2.1, w.2.2.2) =
              ∑ q ∈ A, a q (w.1, w.2.1) * mono w.2.2.1 q.1 * mono w.2.2.2 q.2 * U q w

def uniform_polynomial_remainder_bound : Prop :=
  ∀ (Λ NilpotentPeriodMap I : Type) [Fintype Λ] [Fintype NilpotentPeriodMap] [Fintype I] [DecidableEq I]
    (φ : (Λ → ℂ) × (NilpotentPeriodMap → ℂ) × (I → ℂ) → ℂ), AnalyticAt ℂ φ 0 → ∀ n' : ℕ,
    ∃ (C : ℝ) (c : (I → Fin n') → (Λ → ℂ) → ℂ), (∀ α, AnalyticAt ℂ (c α) 0) ∧
      ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (NilpotentPeriodMap → ℂ) × (I → ℂ)), (∀ α, ‖c α w.1‖ ≤ C) ∧
        ‖φ w - ∑ α : I → Fin n',
            (if ∑ i, (α i : ℕ) < n' then c α w.1 * ∏ i, w.2.2 i ^ (α i : ℕ) else 0)‖ ≤
          C * (‖w.2.2‖ ^ n' + ‖w.2.1‖)

def analytic_polynomial_lift_condition : Prop :=
  ∀ (M r : ℕ) (h : (Fin M → ℂ) → (Fin r → ℂ)), AnalyticAt ℂ h 0 →
    (∀ (k : ℕ) (I : Fin k → Fin r) (J : Fin k → Fin M),
      (Matrix.of fun a b => fderiv ℂ h 0 (Pi.single (J b) 1) (I a)).det = 0 →
      ∀ᶠ y in 𝓝 0, (Matrix.of fun a b => fderiv ℂ h y (Pi.single (J b) 1) (I a)).det = 0) →
    Module.finrank ℂ (LinearMap.range (fderiv ℂ h 0).toLinearMap) < M →
    ∃ γ : ℂ → (Fin M → ℂ), AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ u in 𝓝 0, h (γ u) = h 0

def analytic_polynomial_and_relation_conditions : Prop := analytic_division_with_remainder ∧ finite_monomial_expansion ∧ uniform_polynomial_remainder_bound ∧ analytic_polynomial_lift_condition

def analytic_polynomial_regularity_1 : Prop :=
  ∀ (α : Type) (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ (S : analytic_index_family α) (ι : Type) [Fintype ι]
    (F : ι → analytic_index_family α), ContainsSpecialLinear_1 T S → (∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S m, ∃ i, x ∈ F i m) →
    ∃ (i : ι) (S' : analytic_index_family α), presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ presentation_transform_compatible S' (F i)

def analytic_polynomial_estimate_2 : Prop :=
  ∀ (α : Type) (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ (S : analytic_index_family α) (η : ℝ), 0 < η →
    (∀ᶠ m in IrreducibleChartCriterion, T m ^ η ≤ ((S m).card : ℝ)) →
    ∀ local_orbit_comparison : ℕ → Finset (Finset α),
      (∀ᶠ m in IrreducibleChartCriterion, ((local_orbit_comparison m).card : ℝ) ≤ T m ^ (η / 2) ∧ ∀ x ∈ S m, ∃ B ∈ local_orbit_comparison m, x ∈ B) →
      ∃ S' : analytic_index_family α, presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ ∀ᶠ m in IrreducibleChartCriterion, ∃ B ∈ local_orbit_comparison m, S' m ⊆ B

theorem exists_piece_of_eventual_cover (h : analytic_polynomial_regularity_1) (N ℓ : ℕ) (T : ℕ → ℝ) (hT : Tendsto T IrreducibleChartCriterion atTop) (S : UltrafilterSpecialization N ℓ)
    (ι : Type) [Fintype ι] (F : ι → UltrafilterSpecialization N ℓ) (hS : ContainsSpecialLinear_1 T S)
    (hF : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S m, ∃ i, x ∈ F i m) :
    ∃ (i : ι) (S' : UltrafilterSpecialization N ℓ), presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ presentation_transform_compatible S' (F i) :=
  h (X N ℓ) T hT S ι F hS hF

theorem ultrafilter_chart_cardinality_estimate (h : analytic_polynomial_estimate_2) (N ℓ : ℕ) (T : ℕ → ℝ) (hT : Tendsto T IrreducibleChartCriterion atTop) (S : UltrafilterSpecialization N ℓ)
    (η : ℝ) (hη : 0 < η) (hS : ∀ᶠ m in IrreducibleChartCriterion, T m ^ η ≤ ((S m).card : ℝ))
    (local_orbit_comparison : ℕ → Finset (Finset (X N ℓ)))
    (hc : ∀ᶠ m in IrreducibleChartCriterion, ((local_orbit_comparison m).card : ℝ) ≤ T m ^ (η / 2) ∧ ∀ x ∈ S m, ∃ B ∈ local_orbit_comparison m, x ∈ B) :
    ∃ S' : UltrafilterSpecialization N ℓ, presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ ∀ᶠ m in IrreducibleChartCriterion, ∃ B ∈ local_orbit_comparison m, S' m ⊆ B :=
  h (X N ℓ) T hT S η hη hS local_orbit_comparison hc

def eventual_power_series_evaluation_transfer : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ (S : UltrafilterSpecialization N ℓ) (π : HomogeneousEliminationData ℓ) (Q : π.W N → Prop),
    Base T S → SmallRangeSequence T π S → (∀ᶠ w in 𝓝 (0 : π.W N), Q w) →
      power_series_evaluation_condition S (fun m x => ∀ᶠ y in 𝓝 x, Q (π.arg m y))

def finite_matrix_family_condition_trans : Prop := ∀ (ℓ : ℕ) (h_loc_23874 π' π : HomogeneousEliminationData ℓ), finite_matrix_family_condition h_loc_23874 π' → finite_matrix_family_condition π' π → finite_matrix_family_condition h_loc_23874 π

def integral_lift_analytic_polynomial_condition : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S : UltrafilterSpecialization N ℓ) (π₁ π₂ : HomogeneousEliminationData ℓ),
    ∃ π : HomogeneousEliminationData ℓ, finite_matrix_family_condition π π₁ ∧ finite_matrix_family_condition π π₂ ∧ (SmallRangeSequence T π₁ S → SmallRangeSequence T π₂ S → SmallRangeSequence T π S)

def integral_lift_analytic_polynomial_growth : Prop :=
  ∀ (N ℓ : ℕ) (S : UltrafilterSpecialization N ℓ) (π' π : HomogeneousEliminationData ℓ) (Φ : π.W N → ℂ) (f : ℕ → X N ℓ → ℂ),
    finite_matrix_family_condition π' π → ultrafilter_function_specialization π S Φ f → ∃ Φ' : π'.W N → ℂ, ultrafilter_function_specialization π' S Φ' f

def eventual_integral_matrix_candidates_eq : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ (S : UltrafilterSpecialization N ℓ) (s : ℕ) (π' π : HomogeneousEliminationData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    LaurentChainConditions T S s π A P → finite_matrix_family_condition π' π → SmallRangeSequence T π' S →
      ∃ P' : Fin s → π'.W N → ℂ, LaurentChainConditions T S s π' A P' ∧ ∀ᶠ m in IrreducibleChartCriterion, integral_matrix_candidates π' P' m = integral_matrix_candidates π P m

def analytic_polynomial_vanishing_3 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S : UltrafilterSpecialization N ℓ) (π : HomogeneousEliminationData ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ),
    Tendsto μ IrreducibleChartCriterion (𝓝 0) →
      ∃ π' : HomogeneousEliminationData ℓ, finite_matrix_family_condition π' π ∧ (∃ e : Fin k → Fin π'.r, ∀ m i, π'.lam m (e i) = μ m i) ∧
        (SmallRangeSequence T π S → SmallRangeSequence T π' S)

def analytic_polynomial_extension : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ (S : UltrafilterSpecialization N ℓ) (π : HomogeneousEliminationData ℓ) (k : ℕ)
    (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ), (∀ m i, c' m i ≠ 0) →
      ∃ π' : HomogeneousEliminationData ℓ, finite_matrix_family_condition π' π ∧
        (∃ e : Fin k → Fin π'.p, ∀ i, π'.κ (e i) = κ' i ∧ ∀ m, π'.c m (e i) = c' m i) ∧
        (SmallRangeSequence T π S →
          (∀ C : ℝ, power_series_evaluation_condition S (fun m x => ∀ i,
            ‖c' m i * eval_product_coeff_relation (∑ l, ((κ' i l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C))) →
          SmallRangeSequence T π' S)

def analytic_polynomial_representation : Prop :=
  ∀ (ℓ : ℕ) (π : HomogeneousEliminationData ℓ) (j : Fin π.p) (b : ℕ → ℂ), (∀ m, b m ≠ 0) → Tendsto b IrreducibleChartCriterion (𝓝 0) →
    ∃ π' : HomogeneousEliminationData ℓ, finite_matrix_family_condition π' π ∧ (∃ e : Fin π'.r, ∀ m, π'.lam m e = b m) ∧
      ∃ e' : Fin π'.p, π'.κ e' = π.κ j ∧ ∀ m, π'.c m e' = π.c m j / b m

def HomogeneousEliminationData.append_elimination_data {ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (homogeneous_pred : Tendsto (fun m => Fin.append (π.lam m) (b m)) IrreducibleChartCriterion (𝓝 0)) : HomogeneousEliminationData ℓ where
  r := π.r + π.p
  p := π.p
  lam := fun m => Fin.append (π.lam m) (b m)
  c := fun m j => π.c m j / b m j
  κ := π.κ
  map_c_four_cube_ne_c_six_sq := fun m j => div_ne_zero (π.map_c_four_cube_ne_c_six_sq m j) (hb m j)
  tendsto_lambda_at_top := homogeneous_pred

def small_range_sequence_append_elimination : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ (S : UltrafilterSpecialization N ℓ) (π : HomogeneousEliminationData ℓ)
    (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0), Tendsto b IrreducibleChartCriterion (𝓝 0) →
    (∀ᶠ m in IrreducibleChartCriterion, ∀ j, ‖(b m j)⁻¹‖ ≤ T m) →
    ∃ homogeneous_pred : Tendsto (fun m => Fin.append (π.lam m) (b m)) IrreducibleChartCriterion (𝓝 0),
      finite_matrix_family_condition (π.append_elimination_data b hb homogeneous_pred) π ∧ (SmallRangeSequence T π S → SmallRangeSequence T (π.append_elimination_data b hb homogeneous_pred) S)

def analytic_polynomial_bound_2 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ (S : UltrafilterSpecialization N ℓ) (f g : ℕ → X N ℓ → ℂ),
    specialization_growth_condition_2 T S f → specialization_growth_condition_2 T S g → specialization_growth_condition_2 T S (fun m x => f m x + g m x)

def analytic_polynomial_bound_1 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ (S : UltrafilterSpecialization N ℓ) (f g : ℕ → X N ℓ → ℂ),
    specialization_growth_condition_2 T S f → specialization_growth_condition_2 T S g → specialization_growth_condition_2 T S (fun m x => f m x * g m x)

def analytic_polynomial_condition_6 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ (S : UltrafilterSpecialization N ℓ) (a : ℕ → ℂ)
    (f : ℕ → X N ℓ → ℂ), specialization_growth_condition_2 T S f → specialization_growth_condition_2 T S (fun m x => a m * f m x)

def integral_lift_analytic_polynomial_hypothesis_1 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ (S : UltrafilterSpecialization N ℓ) (f : ℕ → X N ℓ → ℂ),
    Base T S → specialization_growth_condition_2 T S f → ∀ v : X N ℓ, specialization_growth_condition_2 T S (fun m x => fderiv ℂ (f m) x v)

def specialization_growth_one_and_coordinates : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ S : UltrafilterSpecialization N ℓ,
    specialization_growth_condition_2 T S (fun _ _ => 1) ∧ ∀ i : Fin N, specialization_growth_condition_2 T S (fun _ x => x.1 i)

def analytic_elimination_condition : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S S' : UltrafilterSpecialization N ℓ) (f : ℕ → X N ℓ → ℂ),
    presentation_transform_compatible S' S → specialization_growth_condition_2 T S f → specialization_growth_condition_2 T S' f

def analytic_polynomial_approximation : Prop :=
  analytic_polynomial_and_relation_conditions → ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ (S : UltrafilterSpecialization N ℓ) (π : HomogeneousEliminationData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) (f : ℕ → X N ℓ → ℂ),
    ContainsSpecialLinear_1 T S → Base T S → LaurentChainConditions T S s π A P → specialization_growth_condition_2 T S f →
    power_series_evaluation_condition S (fun m x => f m x = 0 ∧ ∃ᶠ y in 𝓝[integral_matrix_candidates π P m] x, f m y ≠ 0) →
    ∃ S' : UltrafilterSpecialization N ℓ, presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ (specialization_growth_condition T S' ∨ Tow_100 T S' (s + 1))

def joint_observable_filtration : Prop :=
  ∀ (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ (p : ℕ) (v : ℕ → Fin p → ℝ),
    ∃ s : ℕ → Fin p → ℝ, (∀ j, Tendsto (fun m => s m j) IrreducibleChartCriterion atTop) ∧
      (∀ᶠ m in IrreducibleChartCriterion, ∀ j, s m j ≤ Real.log (T m)) ∧
      ∀ γ : Fin p → ℤ, γ ≠ 0 →
        Tendsto (fun m => |∑ j, (γ j : ℝ) * (v m j - s m j)|) IrreducibleChartCriterion atTop

def linear_coordinate_polynomial_condition {r p N s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) : Prop :=
  s ≤ N ∧ ∀ j : Fin s, AnalyticAt ℂ (P j) 0 ∧ linear_transform_condition A j (P j) ∧
    ¬ ((fun u : ℂ => P j (0, 0, u • A.symm (period_pairing_sequence N j))) =ᶠ[𝓝 0] fun _ => 0)

def analytic_decomposition_mod_polynomials : Prop :=
  ∀ (r p N s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ), linear_coordinate_polynomial_condition A P →
    ∃ (n : ℕ) (M : Fin n → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
      (∀ γ, AnalyticAt ℂ (M γ) 0) ∧
      ∀ Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
        ∃ (φ : Fin n → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ)
          (H : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
          (∀ γ, AnalyticAt ℂ (φ γ) 0 ∧ linear_transform_condition A s (φ γ)) ∧ (∀ j, AnalyticAt ℂ (H j) 0) ∧
          Φ =ᶠ[𝓝 0] fun w => ∑ γ, φ γ w * M γ w + ∑ j, H j w * P j w

def analytic_elimination_condition_2 : Prop :=
  ∀ (r p N s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ), linear_coordinate_polynomial_condition A P →
    ∀ Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
      ∃ (d : ℕ) (c : Fin d → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
        (∀ i, AnalyticAt ℂ (c i) 0 ∧ linear_transform_condition A s (c i)) ∧
        ∀ᶠ w in 𝓝 0, (∀ j, P j w = 0) → Φ w ^ d + ∑ i, c i w * Φ w ^ (i : ℕ) = 0

def uniform_polynomial_bound_2 : Prop :=
  analytic_polynomial_and_relation_conditions → ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ (S : UltrafilterSpecialization N ℓ) (π : HomogeneousEliminationData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) (Φ : π.W N → ℂ),
    ContainsSpecialLinear_1 T S → Base T S → LaurentChainConditions T S s π A P → AnalyticAt ℂ Φ 0 → linear_transform_condition A s Φ →
    power_series_evaluation_condition S (fun m x => Φ (π.arg m x) = 0 ∧ ∃ᶠ y in 𝓝 x, Φ (π.arg m y) ≠ 0) →
    ∃ S' : UltrafilterSpecialization N ℓ, presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ (specialization_growth_condition T S' ∨ Tow_100 T S' (s + 1))

def analytic_polynomial_condition_8 : Prop := joint_observable_filtration → analytic_decomposition_mod_polynomials → analytic_elimination_condition_2 → uniform_polynomial_bound_2 → analytic_polynomial_and_relation_conditions → analytic_polynomial_approximation

def homogeneous_component_function {N ℓ s : ℕ} (π : HomogeneousEliminationData ℓ) (P : Fin s → π.W N → ℂ) (m : ℕ) (j : Fin s) : X N ℓ → ℂ :=
  fun y => P j (π.arg m y)

def linear_equiv_coordinate {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) : X N ℓ := (A.symm (period_pairing_sequence N k), 0)

abbrev analytic_index_type (N s ℓ : ℕ) : Type := Fin (N - s) ⊕ Fin ℓ

def analytic_index_vector {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) : analytic_index_type N s ℓ → X N ℓ :=
  Sum.elim (fun k => (A.symm (period_pairing_sequence N (s + k)), 0)) (fun k => (0, period_pairing_sequence ℓ k))

def transformed_coordinates {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z : X N ℓ) : analytic_index_type N s ℓ → ℂ :=
  Sum.elim (fun k => A z.1 ⟨s + k.1, by have := k.isLt; omega⟩) (fun k => z.2 k)

def elimination_value {N ℓ s : ℕ} (π : HomogeneousEliminationData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (m : ℕ) (y : X N ℓ) : ℂ :=
  (Matrix.of fun j k : Fin s => fderiv ℂ (homogeneous_component_function π P m j) y (linear_equiv_coordinate A k)).det

def analytic_functional_value {N ℓ s : ℕ} (π : HomogeneousEliminationData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (h : X N ℓ →ₗ[ℂ] ℂ) (m : ℕ) (i : analytic_index_type N s ℓ) (y : X N ℓ) : ℂ :=
  (Matrix.of fun a b : Option (Fin s) =>
    a.elim (h (b.elim (analytic_index_vector A s i) fun k => linear_equiv_coordinate A k))
      fun j => fderiv ℂ (homogeneous_component_function π P m j) y (b.elim (analytic_index_vector A s i) fun k => linear_equiv_coordinate A k)).det

def analytic_polynomial_vanishing_2 : Prop :=
  ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ (S : UltrafilterSpecialization N ℓ) (π : HomogeneousEliminationData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → LaurentChainConditions T S s π A P →
    power_series_evaluation_condition S (fun m x => elimination_value π A P m x ≠ 0 ∧
      ∃ Ψ : (analytic_index_type N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ integral_matrix_candidates π P m ∧ transformed_coordinates A s (Ψ y) = transformed_coordinates A s x + y) ∧
        ∀ (h : X N ℓ →ₗ[ℂ] ℂ) (i : analytic_index_type N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) * elimination_value π A P m (Ψ y) =
            analytic_functional_value π A P h m i (Ψ y))

def analytic_polynomial_elimination : Prop :=
  ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ (S : UltrafilterSpecialization N ℓ) (π : HomogeneousEliminationData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → LaurentChainConditions T S s π A P →
    ∀ (h : ℕ → X N ℓ →ₗ[ℂ] ℂ) (i : analytic_index_type N s ℓ), specialization_growth_condition_2 T S (fun m => analytic_functional_value π A P (h m) m i)

def coordinate_threshold_condition {N ℓ k : ℕ} (T : ℕ → ℝ) (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∀ i, ∃ z : ℤ, ((T m : ℝ) : ℂ) * x.1 (J i) = (z : ℂ)

def nondegenerate_matrix_conditions : Prop :=
  analytic_polynomial_and_relation_conditions → ∀ (N ℓ s k : ℕ) (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ (S : UltrafilterSpecialization N ℓ) (π : HomogeneousEliminationData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → LaurentChainConditions T S s π A P → 1 ≤ k → N - s + 1 ≤ k →
    ∀ J : Fin k → Fin N, Function.Injective J → power_series_evaluation_condition S (coordinate_threshold_condition T J) →
      ∃ D : ℕ, ∀ᶠ m in IrreducibleChartCriterion, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
        ∀ x ∈ S m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0

def laurent_chain_obstruction_at_zero : Prop :=
  analytic_polynomial_and_relation_conditions → ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ (S : UltrafilterSpecialization N ℓ) (π : HomogeneousEliminationData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin N → π.W N → ℂ),
    ℓ = 0 → ContainsSpecialLinear_1 T S → Base T S → LaurentChainConditions T S N π A P → False

def special_linear_family_concentration : Prop :=
  analytic_polynomial_and_relation_conditions → ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ (S : UltrafilterSpecialization N ℓ) (π : HomogeneousEliminationData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin N → π.W N → ℂ),
    ContainsSpecialLinear_1 T S → Base T S → LaurentChainConditions T S N π A P →
    ∃ S' : UltrafilterSpecialization N ℓ, presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧
      ∀ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)

def integral_lift_analytic_polynomial_hypothesis : Prop :=
  ∀ (N ℓ a h_loc_15835 k : ℕ) (T : ℕ → ℝ), Tendsto T IrreducibleChartCriterion atTop → ∀ S : UltrafilterSpecialization N ℓ, ContainsSpecialLinear_1 T S → Base T S →
    ∀ f : Fin a → ℕ → X N ℓ → ℂ, (∀ i, specialization_growth_condition_2 T S (f i)) → (∀ i, power_series_evaluation_condition S (fun m x => f i m x = 0)) →
    ∀ h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_loc_15835 → ℂ), h_loc_15835 ≤ ℓ →
    ∀ J : Fin k → Fin N, Function.Injective J → power_series_evaluation_condition S (coordinate_threshold_condition T J) →
    ∃ S' : UltrafilterSpecialization N ℓ, presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧
      (specialization_growth_condition T S' ∨
       (1 ≤ k ∧ ∃ D : ℕ, ∀ᶠ m in IrreducibleChartCriterion, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
          ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0) ∨
       (0 < ℓ ∧ ℓ = h_loc_15835 ∧ ∀ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m,
          ‖x.1 - t0‖ ≤ T m ^ (-C)) ∨
       power_series_evaluation_condition S' (fun m x => ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
               ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
                 (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
       (1 ≤ k ∧ power_series_evaluation_condition S' (fun m x => ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
          ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
            (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i)))

def analytic_image_condition_3 : Prop :=
  analytic_polynomial_and_relation_conditions → analytic_polynomial_regularity_1 → analytic_polynomial_estimate_2 → eventual_power_series_evaluation_transfer → finite_matrix_family_condition_trans → integral_lift_analytic_polynomial_condition → integral_lift_analytic_polynomial_growth → eventual_integral_matrix_candidates_eq → analytic_polynomial_vanishing_3 → analytic_polynomial_extension → analytic_polynomial_representation →
    analytic_polynomial_bound_2 → analytic_polynomial_bound_1 → analytic_polynomial_condition_6 → integral_lift_analytic_polynomial_hypothesis_1 → specialization_growth_one_and_coordinates → analytic_elimination_condition → analytic_polynomial_approximation → analytic_polynomial_vanishing_2 → analytic_polynomial_elimination → nondegenerate_matrix_conditions → laurent_chain_obstruction_at_zero → special_linear_family_concentration → integral_lift_analytic_polynomial_hypothesis

theorem analytic_elimination_condition_holds : analytic_elimination_condition := by
  intro N ℓ T S S' f hs hf
  obtain ⟨π, Φ, hA, hΦ, γ, hγ, h_mem_1067⟩ := hf
  exact ⟨π, Φ, fun C => power_series_condition_restrict (hA C) hs, hΦ, γ, hγ, power_series_condition_restrict h_mem_1067 hs⟩

theorem analytic_polynomial_condition_holds_3 : finite_matrix_family_condition_trans := by
  intro ℓ h_loc_23874 π' π ⟨R₁, hR₁, h_le_6209, h₁⟩ ⟨R₂, hR₂, h_lt_301, h₂⟩
  refine ⟨R₂ ∘ R₁, ?_, by simp [h_le_6209, h_lt_301], ?_⟩
  · exact AnalyticAt.comp (by rw [h_le_6209]; exact hR₂) hR₁
  · filter_upwards [h₁, h₂] with m hm₁ hm₂ E
    rw [hm₂ E, hm₁ E]
    rfl

end

end AnalyticFieldExtensions_1.F

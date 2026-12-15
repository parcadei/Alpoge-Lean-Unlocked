module

public import P.IntegrableOnPositiveRay_M60512

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.ContinuousMeasures
open Con_101 Mri_100
variable {L : Type*} [CompleteValuedLattice L]

theorem theta_sum_eq_map {x y : Mri_100 L} {φ : ℝ → ℝ} (hφ : Measurable φ)
    (h : ∀ b, ((∀ s, b ≤ φ s) ∧ y.step b = ⊤) ∨ ((∀ s, φ s < b) ∧ y.step b = ⊥) ∨
      ∃ c, (∀ s, b ≤ φ s ↔ c ≤ s) ∧ y.step b = x.step c) :
    theta_add_two_smul x y = x.exists_computable_theta_level.map fun s => (s, φ s) := by
  refine Mri_100.joint_measure_eq_of_upper_rectangles x y fun a b => ?_
  rw [measureReal_def, Measure.map_apply (by fun_prop)
    (measurableSet_Ici.prod measurableSet_Ici), mk_preimage_prod, preimage_id']
  rcases h b with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨c, h1, h2⟩
  · simp [(eq_univ_of_forall h1 : φ ⁻¹' Ici b = univ), h2, ← Mri_100.measure_ici_eq_step, measureReal_def]
  · simp [(eq_empty_of_forall_notMem fun s => (h1 s).not_ge : φ ⁻¹' Ici b = ∅), h2, CompleteValuedLattice.val_bot]
  · rw [show φ ⁻¹' Ici b = Ici c from ext h1, Ici_inter_Ici, h2, ← x.anti.map_sup, ← Mri_100.measure_ici_eq_step,
      measureReal_def]

def eq_zero_of_grid_vanishing (A δ s : ℝ) : ℝ := max (-A) (min A (δ * ⌊s / δ⌋))

theorem measurable_grid_vanishing (A δ : ℝ) : Measurable (eq_zero_of_grid_vanishing A δ) := by
  unfold eq_zero_of_grid_vanishing
  fun_prop

theorem joint_measure_eq_map_rounding (x : Mri_100 L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    theta_add_two_smul x ((x.modular_transition δ 0 hδ).prime_weight_bound_of_uniform_estimate A) = x.exists_computable_theta_level.map fun s => (s, eq_zero_of_grid_vanishing A δ s) := by
  refine theta_sum_eq_map (measurable_grid_vanishing _ _) fun b => ?_
  have key (s : ℝ) : b ≤ δ * ⌊s / δ⌋ ↔ δ * ⌈b / δ⌉ ≤ s := by
    rw [← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ]
  simp only [Mri_100.truncated_filtration_step, Mri_100.rounded_filtration_step, zero_add, sub_zero]
  split_ifs with h1 h2
  · exact Or.inl ⟨fun s => h1.trans (le_max_left _ _), rfl⟩
  · exact Or.inr (Or.inr ⟨_, fun s => by simp [eq_zero_of_grid_vanishing, h1, h2, key], rfl⟩)
  · exact Or.inr (Or.inl ⟨fun s => by simp [eq_zero_of_grid_vanishing, not_le.1 h1, not_le.1 h2], rfl⟩)

theorem abs_sub_round_le {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (s : ℝ) :
    |s - eq_zero_of_grid_vanishing A δ s| ≤ δ + max (|s| - A) 0 := by
  have h1 : δ * ⌊s / δ⌋ ≤ s := (le_div_iff₀' hδ).1 (Int.floor_le _)
  have h2 := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one (s / δ))
  rw [abs_le, eq_zero_of_grid_vanishing]
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith [le_abs_self s, neg_abs_le s]

theorem tendsto_integral_rounding_error_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : MemLp (fun s : ℝ => s) 2 μ) :
    Tendsto (fun n : ℕ => ∫ s, (s - eq_zero_of_grid_vanishing n (1 / (n + 1)) s) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hb (n : ℕ) (s : ℝ) : |s - eq_zero_of_grid_vanishing n (1 / (n + 1)) s| ≤ 1 / (n + 1) + max (|s| - n) 0 :=
    abs_sub_round_le n.cast_nonneg (by positivity) s
  simpa using tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => 0)
    (F := fun (n : ℕ) s => (s - eq_zero_of_grid_vanishing n (1 / (n + 1)) s) ^ 2) (fun s => 2 + 2 * s ^ 2)
    (fun n => ((measurable_id.sub (measurable_grid_vanishing _ _)).pow_const 2).aestronglyMeasurable)
    ((integrable_const 2).add (hμ.integrable_sq.const_mul 2))
    (fun n => .of_forall fun s => by
      have h : |s - eq_zero_of_grid_vanishing n (1 / (n + 1)) s| ≤ 1 + |s| := (hb n s).trans (add_le_add
        (div_le_one_of_le₀ (by simp) (by positivity)) (max_le (by simp) (abs_nonneg s)))
      simp only [norm_pow, Real.norm_eq_abs]
      nlinarith [abs_nonneg (s - eq_zero_of_grid_vanishing n (1 / (n + 1)) s), sq_abs s, sq_nonneg (|s| - 1)])
    (.of_forall fun s => by
      have h := squeeze_zero (fun _ => abs_nonneg _) (hb · s) (by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
          (tendsto_nhds_of_eventually_eq
            (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |s|).mono
              fun n hn => max_eq_right (sub_nonpos.2 hn))))
      simpa using h.pow 2)

theorem pairing_sq_eq_integral_rounding_error (x : Mri_100 L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    filtration_pairing_1 x ((x.modular_transition δ 0 hδ).prime_weight_bound_of_uniform_estimate A) ^ 2 = ∫ s, (s - eq_zero_of_grid_vanishing A δ s) ^ 2 ∂x.exists_computable_theta_level := by
  rw [pairing_sq_eq_integral, joint_measure_eq_map_rounding x A hδ]
  exact integral_map (measurable_id.prodMk (measurable_grid_vanishing _ _)).aemeasurable (by fun_prop)

theorem finite_range_rounded_step (x : Mri_100 L) {δ : ℝ} (hδ : 0 < δ) (A : ℝ≥0) :
    (range ((x.modular_transition δ 0 hδ).prime_weight_bound_of_uniform_estimate A).step).Finite := by
  refine (({⊤, ⊥} : Set L).toFinite.union
    ((Set.finite_Icc ⌈-(A : ℝ) / δ⌉ ⌈(A : ℝ) / δ⌉).image fun k : ℤ => x.step (δ * k))).subset ?_
  rintro _ ⟨b, rfl⟩
  simp only [Mri_100.truncated_filtration_step, Mri_100.rounded_filtration_step, zero_add, sub_zero]
  split_ifs with h1 h2 <;> simp
  exact Or.inr ⟨_, ⟨Int.ceil_mono (by gcongr; linarith), Int.ceil_mono (by gcongr)⟩, rfl⟩

theorem exists_finite_step_approximation_1 (x : Mri_100 L) {ε : ℝ} (hε : 0 < ε) : ∃ y : Mri_100 L, (range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ filtration_pairing_1 x y < ε := by
  obtain ⟨n, hn⟩ := ((tendsto_integral_rounding_error_sq (Mri_100.mem_lp_two_id x)).eventually
    (gt_mem_nhds (by positivity : 0 < ε ^ 2))).exists
  have hδ : (0 : ℝ) < 1 / (n + 1) := by positivity
  refine ⟨(x.modular_transition _ 0 hδ).prime_weight_bound_of_uniform_estimate n, finite_range_rounded_step x hδ _, fun a => ?_, ?_⟩
  · simp only [Mri_100.truncated_filtration_step]
    split_ifs <;> simp
  · exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rwa [pairing_sq_eq_integral_rounding_error, NNReal.coe_natCast])

end Ari_102.ContinuousMeasures

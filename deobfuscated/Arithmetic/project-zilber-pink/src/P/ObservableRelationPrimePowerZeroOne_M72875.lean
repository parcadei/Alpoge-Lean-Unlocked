module

public import P.ExistsUniformAdjointResidualBound_M84161

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMeasure_3
open MetricCone

variable {Γ Δ Θ : Type}

theorem frame_weight_nonneg (A : characteristic_locus → Prop) : 0 ≤ thi_100 A := measureReal_nonneg
theorem event_functional_mono {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B := measureReal_mono h
theorem frame_matrix_congr {A B : characteristic_locus → Prop} (h : ∀ ω, A ω ↔ B ω) : thi_100 A = thi_100 B :=
  congrArg thi_100 (funext fun ω => propext (h ω))
theorem measure_eq_zero_of_forall_not_1 {A : characteristic_locus → Prop} (h : ∀ ω, ¬A ω) : thi_100 A = 0 := by simp [thi_100, h]
theorem measure_le_add_of_cover {A B C : characteristic_locus → Prop} {b c : ℝ} (hb : thi_100 B ≤ b) (hc : thi_100 C ≤ c)
    (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : thi_100 A ≤ b + c :=
  calc thi_100 A ≤ thi_100 fun ω => B ω ∨ C ω :=
        event_functional_mono fun ω hA => or_iff_not_imp_left.2 fun hB => not_not.1 fun hC => h ω hB hC hA
    _ ≤ thi_100 B + thi_100 C := measureReal_union_le _ _
    _ ≤ b + c := add_le_add hb hc
theorem measure_or_le {B C : characteristic_locus → Prop} {b c : ℝ} (hb : thi_100 B ≤ b) (hc : thi_100 C ≤ c) :
    thi_100 (fun ω => B ω ∨ C ω) ≤ b + c :=
  measure_le_add_of_cover hb hc fun _ hB hC h => h.elim hB hC
theorem measure_ne_comm (Z Z' : characteristic_locus → Γ) : thi_100 (fun ω => Z ω ≠ Z' ω) = thi_100 fun ω => Z' ω ≠ Z ω :=
  frame_matrix_congr fun _ => ne_comm

macro "analytic_polynomial_condition_holds_2" : tactic =>
  `(tactic| (intro ω ω' h
             simp only [exi_114, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, derivation_residue_set, Prod.mk.injEq, Nat.cast_inj] at h ⊢
             simp [h]))
theorem random_variable_relation_refl (Z : characteristic_locus → Γ) : observable_relation Z Z := fun _ _ e => e
theorem observable_relation_prime_power_zero_one (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z (exi_114 Z Z') := fun _ _ e => (Prod.mk.inj e).1
theorem coordinate_pair_relation (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z' (exi_114 Z Z') :=
  fun _ _ e => (Prod.mk.inj e).2
theorem observable_relation_trans {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {Z'' : characteristic_locus → Θ} (h : observable_relation Z Z')
    (h' : observable_relation Z' Z'') : observable_relation Z Z'' := fun ω ω' e => h ω ω' (h' ω ω' e)
theorem observable_relation_pair_1 {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {Z'' : characteristic_locus → Θ} (h : observable_relation Z Z'')
    (h' : observable_relation Z' Z'') : observable_relation (exi_114 Z Z') Z'' := fun ω ω' e => Prod.ext (h ω ω' e) (h' ω ω' e)
theorem exists_uniform_section_witness [Nonempty Γ] {f : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (h : observable_relation f Z) :
    ∃ κ : Δ → Γ, ∀ ω, f ω = κ (Z ω) :=
  ⟨Function.extend Z f fun _ => Classical.arbitrary Γ,
    fun ω => (Function.FactorsThrough.extend_apply h _ ω).symm⟩
theorem observable_residual_right {q : ℕ} [NeZero q] (X : characteristic_locus → ZMod q) : observable_relation X (exists_uniform_adjoint_residual_bound X) :=
  fun _ _ e => ZMod.val_injective q (Nat.cast_inj.1 e)

theorem indep_of_observable_left {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {Y : characteristic_locus → Θ} (h : Indep Z Z') (hY : observable_relation Y Z) :
    Indep Y Z' := h.mono hY (random_variable_relation_refl Z')
theorem indep_of_observable_relation {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {Y : characteristic_locus → Θ} (h : Indep Z Z') (hY : observable_relation Y Z') :
    Indep Z Y := (indep_of_observable_left h.symm hY).symm
theorem indep_pair_rotate {Z₁ : characteristic_locus → Γ} {Z₂ : characteristic_locus → Δ} {Z₃ : characteristic_locus → Θ} (h : Indep Z₁ (exi_114 Z₂ Z₃))
    (h' : Indep Z₂ Z₃) : Indep Z₃ (exi_114 Z₁ Z₂) := (h.indep_pair_reassoc h').1.symm
theorem uniformization_of_pair_transform [Fintype Γ] [Fintype Δ] {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ} (h : siegel_uniformization_1 E) (h' : siegel_uniformization_1 E')
    (hi : Indep E E') : siegel_uniformization_1 (exi_114 E E') := uniform_pair_iff.2 ⟨h, h', hi⟩
theorem shift [Fintype Γ] [AddCommGroup Γ] {E f : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E)
    (h : Indep E Z) (hf : observable_relation f Z) :
    siegel_uniformization_1 (fun ω => E ω + f ω) ∧ Indep (fun ω => E ω + f ω) Z := by
  obtain ⟨κ, hκ⟩ := exists_uniform_section_witness hf
  simpa only [Equiv.coe_addRight, ← hκ] using h.finite_polynomial_system_estimate hE fun z => Equiv.addRight (κ z)
theorem uniform_independent_sub_observable [Fintype Γ] [AddCommGroup Γ] {E f : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E)
    (h : Indep E Z) (hf : observable_relation f Z) :
    siegel_uniformization_1 (fun ω => E ω - f ω) ∧ Indep (fun ω => E ω - f ω) Z := by
  simpa only [sub_eq_add_neg] using
    shift hE h (f := fun ω => -f ω) fun ω ω' e => congrArg Neg.neg (hf ω ω' e)
theorem uniform_indep_shift_of_observable {q : ℕ} [NeZero q] {X : characteristic_locus → ZMod q} {V : characteristic_locus → ℤ} {Z : characteristic_locus → Δ} (hX : siegel_uniformization_1 X)
    (h : Indep X Z) (hV : observable_relation V Z) : siegel_uniformization_1 (valuation_of_directional_difference X V) ∧ Indep (valuation_of_directional_difference X V) Z :=
  shift hX h (f := fun ω => (V ω : ZMod q)) fun ω ω' e => congrArg _ (hV ω ω' e)
theorem uniformizations_equivalent [Fintype Γ] {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (h' : siegel_uniformization_1 E') :
    residue_families_compatible E E' := fun c => (h.2 c).trans (h'.2 c).symm
theorem observable_trace_bound {A : characteristic_locus → Γ} {B : characteristic_locus → Δ} {E : characteristic_locus → Θ} (h : Indep B A)
    (hE : observable_relation E A) : characteristic_locus_compatibility_1 A (exi_114 B E) E := by
  have h_loc_1938 : Loc E := h.2.1.smooth_curve_pair_function hE
  refine ⟨h.2.1, h.1.exi_114 h_loc_1938, h_loc_1938, fun c ⟨b, e'⟩ e => ?_⟩
  by_cases he : e' = e
  · rw [he]
    have h₁ : thi_100 (fun ω => B ω = b ∧ A ω = c ∧ E ω = e) =
        thi_100 (fun ω => B ω = b) * thi_100 fun ω => A ω = c ∧ E ω = e :=
      FiniteMeasureModels.independent_expectation_mul (h.mono (random_variable_relation_refl B) (observable_relation_pair_1 (random_variable_relation_refl A) hE))
        (· = b) fun x => x.1 = c ∧ x.2 = e
    have h₂ := (h.mono (random_variable_relation_refl B) hE).2.2 b e
    have l : thi_100 (fun ω => A ω = c ∧ exi_114 B E ω = (b, e) ∧ E ω = e) =
        thi_100 fun ω => B ω = b ∧ A ω = c ∧ E ω = e :=
      frame_matrix_congr fun ω => by simp only [exi_114, Prod.mk.injEq]; tauto
    have r : thi_100 (fun ω => exi_114 B E ω = (b, e) ∧ E ω = e) = thi_100 fun ω => B ω = b ∧ E ω = e :=
      frame_matrix_congr fun ω => by simp only [exi_114, Prod.mk.injEq]; tauto
    rw [l, r, h₁, h₂]
    ring
  · have z₁ : thi_100 (fun ω => A ω = c ∧ exi_114 B E ω = (b, e') ∧ E ω = e) = 0 :=
      measure_eq_zero_of_forall_not_1 fun ω hω => he ((congrArg Prod.snd hω.2.1).symm.trans hω.2.2)
    have z₂ : thi_100 (fun ω => exi_114 B E ω = (b, e') ∧ E ω = e) = 0 :=
      measure_eq_zero_of_forall_not_1 fun ω hω => he ((congrArg Prod.snd hω.1).symm.trans hω.2)
    rw [z₁, z₂, zero_mul, mul_zero]
theorem exists_independent_uniform_coupling [Fintype Γ] {A : characteristic_locus → Δ} {B : characteristic_locus → Θ} {V E₀ : characteristic_locus → Γ} (h : Indep A B)
    (hV : observable_relation V A) (h₀ : siegel_uniformization_1 E₀) : ∃ E : characteristic_locus → Γ, siegel_uniformization_1 E ∧ Indep (exi_114 E A) B ∧
      thi_100 (fun ω => E ω ≠ V ω) ≤ thi_100 fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.exi_114 h.2.1
  obtain ⟨I₀, hI₀⟩ := h₀.1
  have hc : Indep E₀ fun _ : characteristic_locus => () :=
    indep_of_disjoint_supports hI₀ (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)
  obtain ⟨E, U, hU, hE, -, hle, hf⟩ := exists_disjoint_independent_frame (h.1.smooth_curve_pair_function hV) h₀ hc I
  have hAB : Indep (fin_110 U) (exi_114 A B) :=
    indep_of_disjoint_supports (FiniteMeasureModels.finite_coordinate_projection_depends_on U) hI hU.symm
  refine ⟨E, hE, (hAB.indep_pair_reassoc h).1.mono (fun ω ω' e => ?_) (random_variable_relation_refl B), hle⟩
  have e₂ : A ω = A ω' := congrArg Prod.snd e
  exact Prod.ext (hf ω ω' (Prod.ext (Prod.ext rfl (hV ω ω' e₂)) (congrArg Prod.fst e))) e₂

theorem integer_lift_mod {q : ℕ} [NeZero q] (X : characteristic_locus → ZMod q) (ω : characteristic_locus) :
    ((exists_uniform_adjoint_residual_bound X ω : ℤ) : ZMod q) = X ω := by simp [exists_uniform_adjoint_residual_bound]
theorem residual_bound_nonneg {q : ℕ} (X : characteristic_locus → ZMod q) (ω : characteristic_locus) : (0 : ℝ) ≤ (exists_uniform_adjoint_residual_bound X ω : ℝ) := by
  unfold exists_uniform_adjoint_residual_bound; positivity
theorem residual_bound_le_modulus {q : ℕ} [NeZero q] (X : characteristic_locus → ZMod q) (ω : characteristic_locus) : (exists_uniform_adjoint_residual_bound X ω : ℝ) ≤ q := by
  unfold exists_uniform_adjoint_residual_bound; exact_mod_cast (ZMod.val_lt (X ω)).le
theorem abs_residue_representative_le_modulus {q : ℕ} [NeZero q] (X : characteristic_locus → ZMod q) (ω : characteristic_locus) : |(exists_uniform_adjoint_residual_bound X ω : ℝ)| ≤ q :=
  (abs_of_nonneg (residual_bound_nonneg X ω)).trans_le (residual_bound_le_modulus X ω)

end Ari_102.PrimeLocalAnalysis.ModularMeasure_3

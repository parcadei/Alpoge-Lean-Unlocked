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
theorem frame_matrix_congr {A B : characteristic_locus → Prop} (h : ∀ ω, A ω ↔ B ω) : thi_100 A = thi_100 B := congrArg thi_100 (funext fun ω => propext (h ω))
theorem measure_eq_zero_of_forall_not_1 {A : characteristic_locus → Prop} (h : ∀ ω, ¬A ω) : thi_100 A = 0 := by
  rw [thi_100, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
theorem measure_le_add_of_cover {A B C : characteristic_locus → Prop} {b c : ℝ} (hb : thi_100 B ≤ b) (hc : thi_100 C ≤ c) (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) :
    thi_100 A ≤ b + c :=
  calc thi_100 A ≤ thi_100 fun ω => B ω ∨ C ω := event_functional_mono fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ thi_100 B + thi_100 C := measureReal_union_le {ω | B ω} {ω | C ω}
    _ ≤ b + c := add_le_add hb hc
theorem measure_or_le {B C : characteristic_locus → Prop} {b c : ℝ} (hb : thi_100 B ≤ b) (hc : thi_100 C ≤ c) : thi_100 (fun ω => B ω ∨ C ω) ≤ b + c :=
  measure_le_add_of_cover hb hc fun _ hB hC => not_or.2 ⟨hB, hC⟩
theorem measure_ne_comm (Z Z' : characteristic_locus → Γ) : thi_100 (fun ω => Z ω ≠ Z' ω) = thi_100 fun ω => Z' ω ≠ Z ω := frame_matrix_congr fun _ => ne_comm

macro "analytic_polynomial_condition_holds_2" : tactic =>
  `(tactic| (intro ω ω' h; simp only [exi_114, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, derivation_residue_set, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))

theorem random_variable_relation_refl (Z : characteristic_locus → Γ) : observable_relation Z Z := fun _ _ h => h
theorem observable_relation_prime_power_zero_one (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z (exi_114 Z Z') := fun _ _ h => congrArg Prod.fst h
theorem coordinate_pair_relation (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z' (exi_114 Z Z') := fun _ _ h => congrArg Prod.snd h
theorem observable_relation_trans {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {Z'' : characteristic_locus → Θ} (h : observable_relation Z Z') (h' : observable_relation Z' Z'') : observable_relation Z Z'' :=
  fun ω ω' e => h ω ω' (h' ω ω' e)
theorem observable_relation_pair_1 {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {Z'' : characteristic_locus → Θ} (h : observable_relation Z Z'') (h' : observable_relation Z' Z'') :
    observable_relation (exi_114 Z Z') Z'' := fun ω ω' e => Prod.ext (h ω ω' e) (h' ω ω' e)
theorem exists_uniform_section_witness [Nonempty Γ] {f : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (h : observable_relation f Z) : ∃ κ : Δ → Γ, ∀ ω, f ω = κ (Z ω) :=
  ⟨Function.extend Z f fun _ => Classical.arbitrary Γ, fun ω => (Function.FactorsThrough.extend_apply
    (fun a b e => h a b e) _ ω).symm⟩
theorem observable_residual_right {q : ℕ} [NeZero q] (X : characteristic_locus → ZMod q) : observable_relation X (exists_uniform_adjoint_residual_bound X) := fun _ _ h =>
  ZMod.val_injective q (Nat.cast_injective (R := ℤ) h)

theorem indep_of_observable_left {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {Y : characteristic_locus → Θ} (h : Indep Z Z') (hY : observable_relation Y Z) : Indep Y Z' :=
  h.mono hY (random_variable_relation_refl _)
theorem indep_of_observable_relation {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {Y : characteristic_locus → Θ} (h : Indep Z Z') (hY : observable_relation Y Z') : Indep Z Y :=
  h.mono (random_variable_relation_refl _) hY
theorem indep_pair_rotate {Z₁ : characteristic_locus → Γ} {Z₂ : characteristic_locus → Δ} {Z₃ : characteristic_locus → Θ} (h : Indep Z₁ (exi_114 Z₂ Z₃)) (h' : Indep Z₂ Z₃) :
    Indep Z₃ (exi_114 Z₁ Z₂) := (h.indep_pair_reassoc h').1.symm
theorem uniformization_of_pair_transform [Fintype Γ] [Fintype Δ] {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ} (h : siegel_uniformization_1 E) (h' : siegel_uniformization_1 E') (hi : Indep E E') :
    siegel_uniformization_1 (exi_114 E E') := uniform_pair_iff.2 ⟨h, h', hi⟩
theorem shift [Fintype Γ] [AddCommGroup Γ] {E f : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (h : Indep E Z)
    (hf : observable_relation f Z) : siegel_uniformization_1 (fun ω => E ω + f ω) ∧ Indep (fun ω => E ω + f ω) Z := by
  obtain ⟨κ, hκ⟩ := exists_uniform_section_witness hf
  simpa only [Equiv.coe_addRight, ← hκ] using h.finite_polynomial_system_estimate hE fun z => Equiv.addRight (κ z)
theorem uniform_independent_sub_observable [Fintype Γ] [AddCommGroup Γ] {E f : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (h : Indep E Z)
    (hf : observable_relation f Z) : siegel_uniformization_1 (fun ω => E ω - f ω) ∧ Indep (fun ω => E ω - f ω) Z := by
  simpa only [sub_eq_add_neg] using shift (f := fun ω => -f ω) hE h fun ω ω' e => congrArg Neg.neg (hf ω ω' e)
theorem uniform_indep_shift_of_observable {q : ℕ} [NeZero q] {X : characteristic_locus → ZMod q} {V : characteristic_locus → ℤ} {Z : characteristic_locus → Δ} (hX : siegel_uniformization_1 X) (h : Indep X Z)
    (hV : observable_relation V Z) : siegel_uniformization_1 (valuation_of_directional_difference X V) ∧ Indep (valuation_of_directional_difference X V) Z :=
  shift hX h fun ω ω' e => congrArg Int.cast (hV ω ω' e)
theorem uniformizations_equivalent [Fintype Γ] {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (h' : siegel_uniformization_1 E') : residue_families_compatible E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
theorem observable_trace_bound {A : characteristic_locus → Γ} {B : characteristic_locus → Δ} {E : characteristic_locus → Θ} (h : Indep B A) (hE : observable_relation E A) :
    characteristic_locus_compatibility_1 A (exi_114 B E) E := by
  have lE := h.2.1.smooth_curve_pair_function hE
  refine ⟨h.2.1, h.1.exi_114 lE, lE, fun c ⟨b, e'⟩ e => ?_⟩
  rcases eq_or_ne e' e with rfl | eva_108
  · have h₁ := (indep_of_observable_relation h (observable_relation_pair_1 (random_variable_relation_refl A) hE)).2.2 b (c, e')
    have h₂ := (indep_of_observable_relation h hE).2.2 b e'
    simp only [exi_114, Prod.mk.injEq] at h₁ ⊢
    rw [frame_matrix_congr (B := fun ω => B ω = b ∧ A ω = c ∧ E ω = e') (by tauto), h₁,
      frame_matrix_congr (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e') (B := fun ω => B ω = b ∧ E ω = e') (by tauto), h₂]
    ring
  · simp only [exi_114, Prod.mk.injEq]
    rw [measure_eq_zero_of_forall_not_1 (A := fun ω => A ω = c ∧ (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h => eva_108 (h.2.1.2.symm.trans h.2.2),
      measure_eq_zero_of_forall_not_1 (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h => eva_108 (h.1.2.symm.trans h.2)]
    ring

theorem exists_independent_uniform_coupling [Fintype Γ] {A : characteristic_locus → Δ} {B : characteristic_locus → Θ} {V E₀ : characteristic_locus → Γ} (h : Indep A B) (hV : observable_relation V A)
    (h₀ : siegel_uniformization_1 E₀) : ∃ E : characteristic_locus → Γ, siegel_uniformization_1 E ∧ Indep (exi_114 E A) B ∧
      thi_100 (fun ω => E ω ≠ V ω) ≤ thi_100 fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.exi_114 h.2.1
  have triv : Indep E₀ fun _ => () := ⟨h₀.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [thi_100]⟩
  obtain ⟨E, U, hU, hE, -, hpr, hf⟩ := exists_disjoint_independent_frame (h.1.smooth_curve_pair_function hV) h₀ triv I
  have hT : Indep (fin_110 U) (exi_114 A B) :=
    indep_of_disjoint_supports (I := U) (fun ω ω' e => funext fun n => e n n.2) hI hU.symm
  refine ⟨E, hE, indep_of_observable_left (hT.indep_pair_reassoc h).1 (observable_relation_pair_1 (observable_relation_trans hf ?_) (coordinate_pair_relation _ _)), hpr⟩
  exact observable_relation_pair_1 (observable_relation_pair_1 (fun _ _ _ => rfl) (observable_relation_trans hV (coordinate_pair_relation _ _))) (observable_relation_prime_power_zero_one _ _)

theorem integer_lift_mod {q : ℕ} [NeZero q] (X : characteristic_locus → ZMod q) (ω : characteristic_locus) : ((exists_uniform_adjoint_residual_bound X ω : ℤ) : ZMod q) = X ω := by simp [exists_uniform_adjoint_residual_bound]
theorem residual_bound_nonneg {q : ℕ} (X : characteristic_locus → ZMod q) (ω : characteristic_locus) : (0 : ℝ) ≤ (exists_uniform_adjoint_residual_bound X ω : ℝ) := by simp [exists_uniform_adjoint_residual_bound]
theorem residual_bound_le_modulus {q : ℕ} [NeZero q] (X : characteristic_locus → ZMod q) (ω : characteristic_locus) : (exists_uniform_adjoint_residual_bound X ω : ℝ) ≤ q := by
  rw [exists_uniform_adjoint_residual_bound, Int.cast_natCast]
  exact_mod_cast (ZMod.val_lt (X ω)).le
theorem abs_residue_representative_le_modulus {q : ℕ} [NeZero q] (X : characteristic_locus → ZMod q) (ω : characteristic_locus) : |(exists_uniform_adjoint_residual_bound X ω : ℝ)| ≤ q := by
  rw [abs_of_nonneg (residual_bound_nonneg X ω)]
  exact residual_bound_le_modulus X ω

end Ari_102.PrimeLocalAnalysis.ModularMeasure_3

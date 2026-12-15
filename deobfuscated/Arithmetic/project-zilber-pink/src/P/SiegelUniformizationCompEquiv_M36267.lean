module

public import P.StableUnderFiberExtension_M01139

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition.ResidueDistributions
open _root_.Ari_102 _root_.Ari_102.number_field_zeta_condition
open PrimeLocalAnalysis

section siegel_uniformization_1
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem siegel_uniformization_comp_equiv {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (e : Γ ≃ Δ) : siegel_uniformization_1 fun ω => e (E ω) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv h e

theorem uniform_single_coordinate {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) : siegel_uniformization_1 fun ω (_ : Unit) => E ω :=
  siegel_uniformization_comp_equiv h (Equiv.funUnique Unit Γ).symm

theorem uniformization_pair_of_ne {E : Fin 2 → characteristic_locus → Γ} : (siegel_uniformization_1 fun ω α => E α ω) ↔ siegel_uniformization_1 (exi_114 (E 0) (E 1)) := by
  refine ⟨fun h => siegel_uniformization_comp_equiv h (piFinTwoEquiv fun _ => Γ), fun h => ?_⟩
  convert siegel_uniformization_comp_equiv h (piFinTwoEquiv fun _ => Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl

theorem uniformization_add_left [AddCommGroup Γ] {A B : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 A B)) :
    siegel_uniformization_1 (exi_114 (fun ω => A ω + B ω) B) :=
  siegel_uniformization_comp_equiv h ((Equiv.prodComm _ _).trans
    ((Equiv.prodShear (Equiv.refl Γ) Equiv.addRight).trans (Equiv.prodComm _ _)))

theorem event_probability_le_card_ratio {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (A : Finset Γ) :
    thi_100 (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  classical
  refine (FiniteMeasureModels.uniform_event_pullback_eq h fun x : Γ => x ∈ A).trans_le ?_
  unfold complex_function_condition_2.thi_100
  gcongr
  exact fun x hx => by simpa using hx

theorem entropy_le_log_card [AddCommGroup Γ] {Z : characteristic_locus → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [FiniteMeasureModels.entropy_eq_finite_restriction hI]
  exact complex_function_condition_2.entropy_le_log_card_of_loc _

end siegel_uniformization_1

theorem frame_weight_nonneg (A : characteristic_locus → Prop) : 0 ≤ thi_100 A := FiniteMeasureModels.frame_weight_nonneg A

theorem event_functional_mono {A A' : characteristic_locus → Prop} (h : ∀ ω, A ω → A' ω) : thi_100 A ≤ thi_100 A' :=
  measureReal_mono fun ω => h ω

theorem entropy_sub_mod_le_log_two {S : characteristic_locus → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  let C : characteristic_locus → Fin 2 := fun ω => ⟨S ω / q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω)⟩
  have hR : Loc fun ω => S ω % q := h.smooth_curve_pair_function fun _ _ e => by simp only [e]
  have hC : Loc C := h.smooth_curve_pair_function fun _ _ e => by simp only [C, e]
  have h₁ : H S ≤ H (exi_114 (fun ω => S ω % q) C) := entropy_le_of_observable (hR.exi_114 hC) fun ω ω' e => by
    simp only [exi_114, C, Prod.mk.injEq, Fin.mk.injEq] at e
    rw [← Nat.div_add_mod (S ω) q, e.1, e.2, Nat.div_add_mod]
  have h₂ := joint_entropy_le_add hR hC
  have h₃ : H C ≤ Real.log 2 := by simpa using entropy_le_log_card hC
  linarith

theorem entropy_error_le_one {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b := by
  have hε0 : 0 ≤ ε := h0.trans h
  have hh := Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨hε0, by linarith⟩ h
  linarith [mul_le_mul h hab ha hε0]

theorem fiber_digit_lt_base {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : characteristic_locus) : stable_under_fiber_extension q l ω < q :=
  (ω (sum_sq_norm_inner_matrix_mul_vec_eq q l)).2.trans_eq (Nat.sub_add_cancel hq)

def zmod_equiv_of_eq (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y : ℕ)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (ZMod.val_cast_of_lt y.2)
def wf_dvd_monoid_comap {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : characteristic_locus) : Fin q := ⟨stable_under_fiber_extension q l ω, fiber_digit_lt_base hq l ω⟩
theorem uniformization_pair_relation {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) : siegel_uniformization_1 (exi_114 (wf_dvd_monoid_comap hq l₁) (wf_dvd_monoid_comap hq l₂)) := by
  have : NeZero q := ⟨by omega⟩
  have hc := uniformization_pair_of_ne.1 (uniformization_row_sum hq ⟨![l₁, l₂], by simp [hl]⟩)
  convert siegel_uniformization_comp_equiv hc ((zmod_equiv_of_eq q).prodCongr (zmod_equiv_of_eq q)) using 1
  funext ω
  exact Prod.ext (Fin.ext (ZMod.val_cast_of_lt (fiber_digit_lt_base hq l₁ ω)).symm)
    (Fin.ext (ZMod.val_cast_of_lt (fiber_digit_lt_base hq l₂ ω)).symm)

def admissible_scale_index_equiv {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]

theorem exists_derivative_of_vanishing {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : characteristic_locus → Γ}
    {X : characteristic_locus → Fin q} {Z : characteristic_locus → Δ} (hu : siegel_uniformization_1 (exi_114 X Z)) (hi : Indep E (exi_114 X Z)) :
    ∃ Y : characteristic_locus → Fin M, siegel_uniformization_1 (exi_114 Y Z) ∧ Indep E (exi_114 Y Z) ∧
      thi_100 (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have hX := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hu
  have tail : thi_100 (fun ω => M ≤ (X ω : ℕ)) ≤ (q - M : ℕ) / q := by
    classical
    refine (event_probability_le_card_ratio hX (Finset.univ.filter fun x : Fin q => M ≤ (x : ℕ))).trans_eq' (by simp)
      |>.trans ?_
    rw [Fintype.card_fin]
    gcongr
    refine (Finset.card_le_card_of_injOn Fin.val (fun x hx => ?_) Fin.val_injective.injOn).trans
      (Nat.card_Ico M q).le
    simp_all
  have off : ∀ Y : characteristic_locus → Fin M, (∀ ω, (X ω : ℕ) < M → (X ω : ℕ) = Y ω) →
      thi_100 (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := fun Y hY =>
    (event_functional_mono fun ω eva_108 => not_lt.1 fun lt => eva_108 (hY ω lt)).trans tail
  obtain rfl | hM2 : M = 1 ∨ 2 ≤ M := by omega
  · refine ⟨fun _ => 0, siegel_uniformization_comp_equiv (FiniteMeasureModels.uniformization_right hu) (Equiv.uniqueProd _ (Fin 1)).symm,
      hi.mono (FiniteMeasureModels.random_variable_relation_refl E) fun ω ω' e => ?_, off _ fun ω lt => by simp; omega⟩
    simp only [exi_114, Prod.mk.injEq] at e
    simp [exi_114, e.2]
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨I, hE, hXZ⟩ := FiniteMeasureModels.exists_common_finite_support_1 hi.1 hi.2.1
  let k := I.sup Prod.snd + 1
  let U : characteristic_locus → Fin M := fun ω => zmod_equiv_of_eq M (exists_geometric_bound_of_generators M k ω)
  have hU : siegel_uniformization_1 U := siegel_uniformization_comp_equiv (siegel_uniformization_comp_equiv
    (uniformization_row_sum hM2 ⟨fun _ : Fin 1 => k, fun _ _ _ => Subsingleton.elim _ _⟩)
    (Equiv.funUnique (Fin 1) (ZMod M))) (zmod_equiv_of_eq M)
  have matrix_relation_complexity_bound : DependsOn U ({sum_sq_norm_inner_matrix_mul_vec_eq M k} : Finset prime_measure_index) := fun ω ω' e => by
    simp only [U, exists_geometric_bound_of_generators, e (sum_sq_norm_inner_matrix_mul_vec_eq M k) (by simp)]
  have disjoint_span_image_1 : Disjoint I {sum_sq_norm_inner_matrix_mul_vec_eq M k} := Finset.disjoint_singleton_right.2 fun hn => by
    exact Nat.not_succ_le_self _ (Finset.le_sup (f := Prod.snd) hn)
  let W := exi_114 (exi_114 X Z) U
  have hW : siegel_uniformization_1 W := uniform_pair_iff.2 ⟨hu, hU, indep_of_disjoint_supports hXZ matrix_relation_complexity_bound disjoint_span_image_1⟩
  have h_loc_14366 : Indep E W :=
    ((indep_of_disjoint_supports matrix_relation_complexity_bound (FiniteMeasureModels.depends_on_trace_pairing hE hXZ) disjoint_span_image_1.symm).indep_pair_reassoc hi).2.mono
      (FiniteMeasureModels.random_variable_relation_refl E) fun ω ω' e => by
        simp only [W, exi_114, Prod.mk.injEq] at e ⊢
        tauto
  let K : (Fin q × Δ) × Fin M ≃ (Fin M × Δ) × Fin q :=
    { toFun := fun w => (((admissible_scale_index_equiv h (w.1.1, w.2)).1, w.1.2), (admissible_scale_index_equiv h (w.1.1, w.2)).2)
      invFun := fun w =>
        ((((admissible_scale_index_equiv h).symm (w.1.1, w.2)).1, w.1.2), ((admissible_scale_index_equiv h).symm (w.1.1, w.2)).2)
      left_inv := fun w => by simp
      right_inv := fun w => by simp }
  refine ⟨fun ω => (admissible_scale_index_equiv h (X ω, U ω)).1, FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (siegel_uniformization_comp_equiv hW K),
    h_loc_14366.mono (FiniteMeasureModels.random_variable_relation_refl E) fun ω ω' e => ?_,
    off _ fun ω lt => by simp [admissible_scale_index_equiv, lt]⟩
  simp only [W, exi_114, Prod.mk.injEq] at e
  simp only [exi_114, e]

theorem exists_local_uniform_crt {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q)
    {E : characteristic_locus → Γ} (hi : Indep E (exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂))) :
    ∃ Y : characteristic_locus → ℕ, (∀ ω, Y ω < q) ∧ siegel_uniformization_1 (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (exi_114 (fun ω => Y ω / N) (stable_under_fiber_extension q l₂)) ∧
      Indep E (exi_114 Y (stable_under_fiber_extension q l₂)) ∧
      thi_100 (fun ω => stable_under_fiber_extension q l₁ ω ≠ Y ω) ≤ N / q := by
  have lie_103 := NeZero.pos N
  have hM : 0 < q / N * N := Nat.mul_pos (Nat.div_pos hN lie_103) lie_103
  have hi' : Indep E (exi_114 (wf_dvd_monoid_comap hq l₁) (wf_dvd_monoid_comap hq l₂)) :=
    hi.mono (FiniteMeasureModels.random_variable_relation_refl E) fun ω ω' e => by
      simp_all [exi_114, wf_dvd_monoid_comap, stable_under_fiber_extension]
  obtain ⟨Y, hu, h_loc_17103, hpr⟩ := exists_derivative_of_vanishing hM (Nat.div_mul_le_self q N) (uniformization_pair_relation hq hl) hi'
  let F := fun ω => finProdFinEquiv.symm (Y ω)
  have hT : siegel_uniformization_1 (exi_114 (fun ω => (F ω).2) (exi_114 (fun ω => (F ω).1) (wf_dvd_monoid_comap hq l₂))) :=
    siegel_uniformization_comp_equiv hu
      (((finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).prodCongr (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _))
  obtain ⟨hm, -, hind⟩ := uniform_pair_iff.1 hT
  have key : ∀ ω, ((Y ω : ℕ) : ZMod N) = (zmod_equiv_of_eq N).symm (F ω).2 := fun ω => by
    simp [zmod_equiv_of_eq, F, finProdFinEquiv, ZMod.natCast_mod]
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), ?_, ?_, ?_, ?_⟩
  · simpa only [key] using siegel_uniformization_comp_equiv hm (zmod_equiv_of_eq N).symm
  · refine hind.mono (fun ω ω' e => by simp only [key, e]) fun ω ω' e => ?_
    simp_all [exi_114, wf_dvd_monoid_comap, stable_under_fiber_extension, F, finProdFinEquiv, Fin.ext_iff]
  · refine h_loc_17103.mono (FiniteMeasureModels.random_variable_relation_refl E) fun ω ω' e => ?_
    simp_all [exi_114, wf_dvd_monoid_comap, stable_under_fiber_extension]
  · refine hpr.trans ?_
    have h₁ := Nat.div_add_mod q N
    have h₂ := Nat.mod_lt q lie_103
    rw [mul_comm] at h₁
    gcongr
    omega

end Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition.ResidueDistributions

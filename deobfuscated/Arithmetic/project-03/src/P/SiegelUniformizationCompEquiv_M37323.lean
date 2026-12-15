module

public import P.StableUnderFiberExtension_M54745

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.ResidueDistributions
open PrimeLocalAnalysis

section siegel_uniformization_1
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem siegel_uniformization_comp_equiv {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (e : Γ ≃ Δ) : siegel_uniformization_1 fun ω => e (E ω) := h.comp (uniform_fibers_of_equiv e)
theorem uniform_single_coordinate {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) : siegel_uniformization_1 fun ω (_ : Unit) => E ω :=
  siegel_uniformization_comp_equiv h (Equiv.funUnique Unit Γ).symm
theorem uniformization_pair_of_ne {E : Fin 2 → characteristic_locus → Γ} : (siegel_uniformization_1 fun ω α => E α ω) ↔ siegel_uniformization_1 (exi_114 (E 0) (E 1)) := by
  refine ⟨fun h => siegel_uniformization_comp_equiv h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert siegel_uniformization_comp_equiv h (finTwoArrowEquiv Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl
theorem uniformization_add_left [AddCommGroup Γ] {A B : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 A B)) : siegel_uniformization_1 (exi_114 (fun ω => A ω + B ω) B) := by
  obtain ⟨hA, hB, hi⟩ := uniform_pair_iff.1 h
  obtain ⟨h₁, h₂⟩ := hi.finite_polynomial_system_estimate hA fun b => Equiv.addRight b
  exact uniform_pair_iff.2 ⟨h₁, hB, h₂⟩
theorem event_probability_le_card_ratio {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (A : Finset Γ) :
    thi_100 (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  have e : {ω | E ω ∈ A} = ⋃ c ∈ A, {ω | E ω = c} := by ext ω; simp
  have one : ∀ c, IntegralFieldRealization.real {ω | E ω = c} = 1 / Fintype.card Γ := h.2
  rw [thi_100, e]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  simp [one, div_eq_mul_inv]
theorem entropy_le_log_card [AddCommGroup Γ] {Z : characteristic_locus → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨E, hE, hi⟩ := exists_independent_subset_rank_bound Γ h
  have hS : siegel_uniformization_1 fun ω => E ω + Z ω := (hi.finite_polynomial_system_estimate hE fun z => Equiv.addRight z).1
  have h₁ : H (exi_114 E Z) ≤ H (exi_114 E fun ω => E ω + Z ω) := entropy_le_of_observable (hE.1.exi_114 hS.1) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_left_cancel (e₂.trans (congrArg (· + Z ω') e₁.symm)))
  have h₂ := joint_entropy_le_add hE.1 hS.1
  rw [hi.H, hE.H] at h₁
  rw [hE.H, hS.H] at h₂
  linarith
end siegel_uniformization_1

theorem frame_weight_nonneg (A : characteristic_locus → Prop) : 0 ≤ thi_100 A := measureReal_nonneg
theorem event_functional_mono {A A' : characteristic_locus → Prop} (h : ∀ ω, A ω → A' ω) : thi_100 A ≤ thi_100 A' := measureReal_mono h

theorem entropy_sub_mod_le_log_two {S : characteristic_locus → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  have h_loc_14524 : Loc fun ω => S ω % q := h.comp (· % q)
  have loc_map_two : Loc fun ω => ((S ω / q : ℕ) : ZMod 2) := h.comp fun s => ((s / q : ℕ) : ZMod 2)
  have h₁ : H S ≤ H (exi_114 (fun ω => S ω % q) fun ω => ((S ω / q : ℕ) : ZMod 2)) :=
    entropy_le_of_observable (h_loc_14524.exi_114 loc_map_two) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      have small : ∀ ω, S ω / q % 2 = S ω / q := fun ω =>
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω))
      rw [ZMod.natCast_eq_natCast_iff', small, small] at e₂
      rw [← Nat.div_add_mod (S ω) q, ← Nat.div_add_mod (S ω') q, e₂, show S ω % q = S ω' % q from e₁]
  have h₂ := joint_entropy_le_add h_loc_14524 loc_map_two
  have h₃ := entropy_le_log_card loc_map_two
  rw [ZMod.card, Nat.cast_ofNat] at h₃
  linarith

theorem entropy_error_le_one {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b :=
  add_le_add (Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h)
    (mul_le_mul h hab ha (h0.trans h))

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
  have inj : Function.Injective ![l₁, l₂] := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have he : ∀ l ω, zmod_equiv_of_eq q (exists_geometric_bound_of_generators q l ω) = wf_dvd_monoid_comap hq l ω := fun l ω => Fin.ext (ZMod.val_cast_of_lt (fiber_digit_lt_base hq l ω))
  have := siegel_uniformization_comp_equiv (uniformization_pair_of_ne.1 (uniformization_row_sum hq ⟨_, inj⟩)) ((zmod_equiv_of_eq q).prodCongr (zmod_equiv_of_eq q))
  simpa [he] using this

def admissible_scale_index_equiv {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]

theorem exists_derivative_of_vanishing {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : characteristic_locus → Γ} {X : characteristic_locus → Fin q}
    {Z : characteristic_locus → Δ} (hu : siegel_uniformization_1 (exi_114 X Z)) (hi : Indep E (exi_114 X Z)) :
    ∃ Y : characteristic_locus → Fin M, siegel_uniformization_1 (exi_114 Y Z) ∧ Indep E (exi_114 Y Z) ∧ thi_100 (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨U, hU, h_loc_24473⟩ := exists_independent_subset_rank_bound (Fin M) (hi.1.exi_114 hu.1)
  have h₁ : siegel_uniformization_1 (exi_114 U (exi_114 X Z)) :=
    uniform_pair_iff.2 ⟨hU, hu, h_loc_24473.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e⟩
  let e : Fin M × Fin q × Δ ≃ (Fin M × Δ) × Fin q :=
    (Equiv.prodAssoc _ _ _).symm.trans (((Equiv.prodComm _ _).trans (admissible_scale_index_equiv h)).prodCongr (Equiv.refl Δ)) |>.trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
        (Equiv.prodAssoc _ _ _).symm))
  refine ⟨fun ω => (admissible_scale_index_equiv h (X ω, U ω)).1, ?_, ?_, ?_⟩
  · exact (uniform_pair_iff (E' := fun ω => (admissible_scale_index_equiv h (X ω, U ω)).2).1 (siegel_uniformization_comp_equiv h₁ e)).1
  · refine (h_loc_24473.indep_pair_reassoc hi).2.mono (fun _ _ e => e) fun ω ω' e => ?_
    simp only [exi_114, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1, e.2.1], e.2.2⟩
  · have hX := (uniform_pair_iff.1 hu).1
    refine (event_functional_mono fun ω hω => ?_).trans ((event_probability_le_card_ratio hX (Finset.univ.filter fun x => M ≤ (x : ℕ))).trans ?_)
    · rw [Finset.mem_filter_univ]
      by_contra hx
      exact hω (by simp [admissible_scale_index_equiv, not_le.1 hx])
    · rw [Fintype.card_fin, ← Nat.card_Ico]
      gcongr
      exact Finset.card_le_card_of_injOn Fin.val (fun x hx => by simpa using hx) Fin.val_injective.injOn

theorem exists_local_uniform_crt {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q) {E : characteristic_locus → Γ}
    (hi : Indep E (exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂))) : ∃ Y : characteristic_locus → ℕ, (∀ ω, Y ω < q) ∧ siegel_uniformization_1 (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (exi_114 (fun ω => Y ω / N) (stable_under_fiber_extension q l₂)) ∧ Indep E (exi_114 Y (stable_under_fiber_extension q l₂)) ∧
      thi_100 (fun ω => stable_under_fiber_extension q l₁ ω ≠ Y ω) ≤ N / q := by
  have lie_103 := NeZero.pos N
  obtain ⟨Y, hu, hY, mab_100⟩ := exists_derivative_of_vanishing (M := q / N * N) (Nat.mul_pos (Nat.div_pos hN lie_103) lie_103)
    (Nat.div_mul_le_self q N) (uniformization_pair_relation hq hl) (hi.mono (fun _ _ e => e) fun ω ω' e => by
      simp only [exi_114, Prod.mk.injEq, wf_dvd_monoid_comap, Fin.mk.injEq] at e ⊢
      exact e)
  let e : Fin (q / N * N) × Fin q ≃ ZMod N × Fin (q / N) × Fin q :=
    ((finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
      ((zmod_equiv_of_eq N).symm.prodCongr (Equiv.refl _)))).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have res : ∀ ω, (zmod_equiv_of_eq N).symm (Y ω).modNat = ((Y ω : ℕ) : ZMod N) := fun ω => ZMod.natCast_mod _ N
  obtain ⟨h₁, -, h₂⟩ := (uniform_pair_iff (E := fun ω => (zmod_equiv_of_eq N).symm (Y ω).modNat)
    (E' := exi_114 (fun ω => (Y ω).divNat) (wf_dvd_monoid_comap hq l₂))).1 (siegel_uniformization_comp_equiv hu e)
  simp only [res] at h₁ h₂
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), h₁,
    h₂.mono (fun _ _ e => e) fun ω ω' e => ?_, hY.mono (fun _ _ e => e) fun ω ω' e => ?_, mab_100.trans ?_⟩
  · simpa only [exi_114, Prod.mk.injEq, wf_dvd_monoid_comap, Fin.ext_iff, Fin.coe_divNat] using e
  · simpa only [exi_114, Prod.mk.injEq, wf_dvd_monoid_comap, Fin.ext_iff] using e
  · gcongr
    have := Nat.lt_div_mul_add (a := q) lie_103
    omega

end Ari_102.number_field_zeta_condition.ResidueDistributions

module
public import P.ResolutionStepOfSmooth_M13433
public import P.LeJumpOfLeIterate_M54223

@[expose] public section

noncomputable section

open NumberField Module
open w_arith.V.EffectiveForm_1

namespace w_arith.scalar_extension_condition_1.symplectic_positivity_condition

private theorem submodule_bound_zero {d c : ℕ} (hc : 1 ≤ c) : dimension_degree_condition 0 d c := by
  intro K _ _ _ E _ _ _ _ _ hE N M _ _
  have hD := one_le_abs_discr K
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hp : (1 : ℝ) ≤ ((discr K).natAbs : ℝ) ^ c := one_le_pow₀ hD
  have h1 : (1 : ℝ) ≤ c * ((discr K).natAbs : ℝ) ^ c := by nlinarith
  refine ⟨Fin 0, inferInstance, Module.finBasisOfFinrankEq K E hE, fun _ => 1, 1, 1,
    ⟨fun a => a.elim0, fun a => a.elim0, le_rfl, fun _ _ a => a.elim0, fun a => a.elim0,
      fun a => a.elim0⟩, le_rfl, ?_, h1⟩
  simpa using h1

private theorem submodule_bound_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {b d : ℕ} (hd : d ≤ b) :
    ∀ m, m ≤ b → dimension_degree_condition m d (G^[18 * m + 1] b) := by
  intro m
  induction m with
  | zero => intro _; exact submodule_bound_zero (hG.one_le_log_norm_discr_sum (i := 0))
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    have h' := h.resolution_step_of_smooth hG (hG.hei_100 _ (by omega)) (hG.hei_100 _ hd)
    have he : 18 * (m + 1) + 1 = 18 + (18 * m + 1) := by ring
    rwa [he, Function.iterate_add_apply]

private theorem mul_pow_mono {D : ℝ} (hD : 1 ≤ D) {a c : ℕ} (h : a ≤ c) :
    (a : ℝ) * D ^ a ≤ (c : ℝ) * D ^ c :=
  mul_le_mul (by exact_mod_cast h) (pow_le_pow_right₀ hD h) (by positivity) (by positivity)

private theorem iterate_sq_add_le_jump {G : ℕ → ℕ} (hG : Num_100 G) {b m : ℕ} (hm : m ≤ b) :
    (G^[18 * m + 1] b) ^ 2 + 2 * G^[18 * m + 1] b ≤ jump_1 G b := by
  set c₀ := G^[18 * m + 1] b
  have h1 : (c₀ + 1) ^ 2 ≤ G^[0 + 1] c₀ :=
    hG.pow_le_iterate_succ_of_prime_power_window (by simp) (by simp)
  have h2 : (c₀ + 1) ^ 2 ≤ G^[18 * m + 2] b := by
    have := hG.le_iterate_add_of_le_iterate (j := 1) (i := 18 * m + 1) (b := b) h1
    rwa [show 1 + (18 * m + 1) = 18 * m + 2 by ring] at this
  have h_le_5742 : 18 ≤ G^[2] b := hG.exists_uniform_auxiliary_threshold (i := 0) (by norm_num)
  have par_101 : m ≤ G^[2] b := hG.hei_100 2 hm
  have h3 : 18 * m ≤ G^[3] b := hG.mat_101 h_le_5742 par_101
  have h4 : 18 * m + 2 ≤ G^[4] b := hG.lev_100 (hG.up h3 (by omega)) (hG.exists_uniform_auxiliary_threshold (i := 1) (by norm_num))
  have h5 : G^[18 * m + 2] b ≤ jump_1 G b := hG.iterate_le_jump_2 (hG.up h4 (by omega))
  nlinarith
theorem number_field_module_rank_bound {G : ℕ → ℕ} (hG : Num_100 G) {b : ℕ} {K : Type} [Field K] [NumberField K] {E : Type}
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E]
    (hd : finrank ℚ K ≤ b) (hm : finrank K E ≤ b) (N : InfinitePlaceSeminorms K E) {M : Submodule (𝓞 K) E} (hM : M.FG)
    (hlo_136 : Submodule.span K (M : Set E) = ⊤) :
    ∃ (u : Basis (Fin (finrank K E)) K E) (lam : Fin (finrank K E) → ℝ) (N₀ : ℕ) (C : ℝ),
      (∀ a, u a ∈ M) ∧ 0 < N₀ ∧ (∀ s ∈ M, ∀ a, IsIntegral ℤ ((N₀ : K) * u.repr s a)) ∧
      (∀ a w, N.toFun w (u a) ≤ lam a) ∧ (∀ a w s, w (u.repr s a) * lam a ≤ C * N.toFun w s) ∧
      (N₀ : ℝ) ≤ (jump_1 G b : ℕ) * ((discr K).natAbs : ℝ) ^ jump_1 G b ∧
      C ≤ (jump_1 G b : ℕ) * ((discr K).natAbs : ℝ) ^ jump_1 G b := by
  have hD := one_le_abs_discr K
  obtain ⟨ι, hι, v, lam, N₀, C, h_loc_10644, integral_finset, hN₀, hC⟩ :=
    submodule_bound_le_iterate hG hd (finrank K E) hm K rfl E rfl N M hM hlo_136
  obtain ⟨h_loc_5876, homogeneous_pred, h_le_7843, hint, noe_100, h_loc_16134⟩ := h_loc_10644
  have hcard : Fintype.card ι = finrank K E := (Module.finrank_eq_card_basis v).symm
  let e : ι ≃ Fin (finrank K E) := Fintype.equivFinOfCardEq hcard
  set c₀ := G^[18 * finrank K E + 1] b
  set D : ℝ := ((discr K).natAbs : ℝ)
  have blo_104 := iterate_sq_add_le_jump hG hm
  have h_loc_15676 : ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * D ^ (c₀ ^ 2 + 2 * c₀) ≤ (jump_1 G b : ℕ) * D ^ jump_1 G b :=
    mul_pow_mono hD blo_104
  have h_loc_18716 : (c₀ : ℝ) * D ^ c₀ ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * D ^ (c₀ ^ 2 + 2 * c₀) :=
    mul_pow_mono hD (by nlinarith)
  have analytic_geometry : (0 : ℝ) ≤ C := by linarith
  refine ⟨v.reindex e, fun a => C * lam (e.symm a), N₀, C ^ 2, fun a => ?_, by omega, fun s hs a => ?_,
    fun a w => ?_, fun a w s => ?_, le_trans hN₀ (h_loc_18716.trans h_loc_15676), ?_⟩
  · rw [Basis.reindex_apply]; exact h_loc_5876 _
  · rw [Basis.repr_reindex_apply]; exact hint s hs _
  · rw [Basis.reindex_apply]; exact (noe_100 _ w).2
  · rw [Basis.repr_reindex_apply]
    have h := h_loc_16134 (e.symm a) w s
    rw [le_div_iff₀ (homogeneous_pred (e.symm a))] at h
    calc w (v.repr s (e.symm a)) * (C * lam (e.symm a))
        = C * (w (v.repr s (e.symm a)) * lam (e.symm a)) := by ring
      _ ≤ C * (C * N.toFun w s) := mul_le_mul_of_nonneg_left h analytic_geometry
      _ = C ^ 2 * N.toFun w s := by ring
  · have h1 : C ^ 2 ≤ ((c₀ : ℝ) * D ^ c₀) ^ 2 := pow_le_pow_left₀ analytic_geometry hC 2
    have h2 : ((c₀ : ℝ) * D ^ c₀) ^ 2 ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * D ^ (c₀ ^ 2 + 2 * c₀) := by
      rw [mul_pow, ← pow_mul]
      have h3 : (c₀ : ℝ) ^ 2 ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) := by push_cast; nlinarith
      have h4 : D ^ (c₀ * 2) ≤ D ^ (c₀ ^ 2 + 2 * c₀) := pow_le_pow_right₀ hD (by nlinarith)
      exact mul_le_mul h3 h4 (by positivity) (by positivity)
    exact h1.trans (h2.trans h_loc_15676)

end w_arith.scalar_extension_condition_1.symplectic_positivity_condition

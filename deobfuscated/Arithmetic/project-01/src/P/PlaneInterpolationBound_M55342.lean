import P.TrdegOfIndependentCoordinatePolynomial_M72208
import P.ExistsActionExtension_M81736
import P.WittFiltrationFinsetProd_M37784

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : SeparatingFormFamily g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

namespace SeparatingFormFamily

private theorem LatticeThetaFunction.add (h : X.LatticeThetaFunction F) (h' : X.LatticeThetaFunction G) : X.LatticeThetaFunction (F + G) :=
  ⟨h.1.add h'.1, fun l hl => funext fun a => by
    have e := congrFun (h.2 l hl) a
    have e' := congrFun (h'.2 l hl) a
    simp only [ComplexArithmetic.K.trdeg_of_independent_coordinate_polynomials, Pi.add_apply] at e e' ⊢
    rw [mul_add, e, e']⟩

private theorem mat_104.add (h : X.mat_104 σ F F') (h' : X.mat_104 σ G G') :
    X.mat_104 σ (F + G) (F' + G') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.add_apply, Pi.add_apply, map_add, h n a a' h₀ h₁ h₂, h' n a a' h₀ h₁ h₂]

private theorem mat_104.smul (h : X.mat_104 σ F F') (c : ℂ) :
    X.mat_104 σ (c • F) (σ.1 c • F') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, h n a a' h₀ h₁ h₂]

private theorem mat_104.symm (h : X.mat_104 σ F F') : X.mat_104 σ⁻¹ F' F :=
  fun n a' a h₀ h₁ h₂ => by
    have e₁ : X.map (n ^ 2 • a) = 0 := by rw [map_nsmul, ← h₂, ← map_nsmul, ← map_nsmul, h₁, map_zero]
    have e₂ : X.action σ (X.map a) = X.map a' := by
      rw [← h₂, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [← h n a a' h₀ e₁ e₂]
    exact σ.1.symm_apply_apply _

private theorem LatticeThetaFunction.ext (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.LatticeThetaFunction F) (h' : X.LatticeThetaFunction G)
    (e : ∀ x, X.map (M • x) = 0 → F x = G x) : F = G := by
  have z := eq_zero_of_lattice_vanishing_1 (h.add (h'.smul (-1))).weighted_frame_of_homogeneous_eval M₀ (by rwa [mul_one]) fun x hx => by
    simp [e x hx]
  rwa [neg_one_smul, add_neg_eq_zero] at z

private theorem mat_104.plane_interpolation_bound (h : X.mat_104 σ F F') (h' : X.mat_104 σ F F'')
    (t : X.LatticeThetaFunction F') (t' : X.LatticeThetaFunction F'') : F' = F'' := by
  have M₀ : 16 * k * k ≠ 0 := by simp [X.ne_zero]
  refine t.ext M₀ dvd_rfl t' fun x hx => ?_
  obtain ⟨y, -, e⟩ := exists_preimage_of_support_lift σ M₀ hx
  rw [e _ _ h, e _ _ h']

variable (X) in
def period_function_space_1 : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | X.LatticeThetaFunction F ∧ ∀ σ : Γ, ∃ F', X.LatticeThetaFunction F' ∧ X.mat_104 σ F F'}
  add_mem' := fun ⟨t, h⟩ ⟨t', h'⟩ => ⟨t.add t', fun σ =>
    let ⟨_, u, v⟩ := h σ
    let ⟨_, u', v'⟩ := h' σ
    ⟨_, u.add u', v.add v'⟩⟩
  zero_mem' := by
    have t : X.LatticeThetaFunction 0 := ⟨by simpa using X.exi_130.integral_of_derivation_valuation_bounds.smul 0, fun l _ => funext fun a => by simp [trdeg_of_independent_coordinate_polynomials]⟩
    exact ⟨t, fun σ => ⟨0, t, fun _ _ _ _ _ _ => by simp⟩⟩
  smul_mem' := fun c _ ⟨t, h⟩ => ⟨t.smul c, fun σ =>
    let ⟨_, u, v⟩ := h σ
    ⟨_, u.smul _, v.smul c⟩⟩

theorem exists_compatible_period (σ : Γ) (w : X.period_function_space_1) :
    ∃ w' : X.period_function_space_1, X.mat_104 σ w.1 w'.1 := by
  obtain ⟨F, t, h⟩ := w.2.2 σ
  refine ⟨⟨F, t, fun τ => ?_⟩, h⟩
  obtain ⟨G, u, v⟩ := w.2.2 (τ * σ)
  exact ⟨G, u, by simpa using h.symm.trans v⟩

theorem exists_equivariant_period_action : ∃ a : Γ → X.period_function_space_1 →+ X.period_function_space_1, (∀ σ w, X.mat_104 σ w.1 (a σ w).1) ∧
    (∀ σ τ w, a (σ * τ) w = a σ (a τ w)) ∧ ∀ σ (c : ℂ) w, a σ (c • w) = σ.1 c • a σ w := by
  choose a ha using exists_compatible_period (X := X)
  have u : ∀ σ (w w' : X.period_function_space_1), X.mat_104 σ w.1 w'.1 → a σ w = w' := fun σ w w' h =>
    Subtype.ext ((ha σ w).plane_interpolation_bound h (a σ w).2.1 w'.2.1)
  exact ⟨fun σ => AddMonoidHom.mk' (a σ) fun w w' => u _ _ _ ((ha σ w).add (ha σ w')), ha,
    fun σ τ w => u _ _ _ ((ha τ w).trans (ha σ _)), fun σ c w => u _ _ _ ((ha σ w).smul c)⟩

private theorem AlgebraicTorsionValues.equivariant_period_action (M₀ : M ≠ 0) (h : X.AlgebraicTorsionValues M B F) (e : X.mat_104 σ F F') :
    X.AlgebraicTorsionValues M B F' where
  is_algebraic_of_is_integral_adjoin n x n₀ hx := by
    obtain ⟨y, hy, e'⟩ := exists_preimage_of_support_lift σ n₀ hx
    rw [e' _ _ e]
    exact (h.is_algebraic_of_is_integral_adjoin n y n₀ hy).algHom σ.1.toRingHom.toRatAlgHom
  low x hx := by
    obtain ⟨y, hy, e'⟩ := exists_preimage_of_support_lift σ M₀ hx
    rw [e' _ _ e]
    exact (h.low y hy).map _

end SeparatingFormFamily

theorem SeparatingFormFamily.norm_transform_of_stabilizer_fixed (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.finite_lattice_configuration M B ω) {c : ℂ} (c₀ : c ≠ 0)
    (low : ∀ b, X.AlgebraicTorsionValues M B (c • X.base_estimate_of_norm_transform b))
    (fixed : ∀ b (σ : Γ), σ.1 ω = ω → ∀ x, X.map (M • x) = 0 → σ.1 (c * X.base_estimate_of_norm_transform b x) = c * X.base_estimate_of_norm_transform b x) :
    ∃ m ≤ (16 * k) ^ (2 * g) * B, ∃ ψ : Fin m → V (Fin g) → ℂ, X.TranslationInvariantForms ψ ∧
      ∀ i, X.AlgebraicTorsionValues M (submodule_bound_of_finite_ring_bounds B B) (ψ i) := by
  obtain ⟨r, hr, s, hs⟩ := exists_action_extension h.orbit
  obtain ⟨a, ha, mul, lin⟩ := exists_equivariant_period_action (X := X)
  let w : FiniteRelationWitnesses (Fin g) (16 * k) → X.period_function_space_1 := fun b =>
    c • ⟨X.base_estimate_of_norm_transform b, base_estimate_is_theta_function b, fun σ => matrix_pair_compatibility_of_transform σ b⟩
  have hw : ∀ b (σ : Γ), σ.1 ω = ω → a σ (w b) = w b := fun b σ e =>
    Subtype.ext ((a σ (w b)).2.1.ext M₀ hM (w b).2.1 fun x hx =>
      ((ha σ (w b)).map_eq_of_torsion M₀ (h.fixed σ e) hx).trans (fixed b σ e x hx))
  let φ : FiniteRelationWitnesses (Fin g) (16 * k) × Fin r → X.period_function_space_1 := fun p =>
    ∑ j, (s j).1 ω ^ (p.2 : ℕ) • a (s j) (w p.1)
  let e := (Fintype.equivFin (FiniteRelationWitnesses (Fin g) (16 * k) × Fin r)).symm
  have lw : ∀ b j, X.AlgebraicTorsionValues M B (a (s j) (w b)).1 := fun b j => (low b).equivariant_period_action M₀ (ha (s j) (w b))
  have val : ∀ p x, (φ p).1 x = ∑ j, (s j).1 ω ^ (p.2 : ℕ) * (a (s j) (w p.1)).1 x := fun p x => by
    simp [φ]
  refine ⟨_, ?_, fun i => (φ (e i)).1, ⟨fun i => (φ (e i)).2.1, fun σ i => ?_, fun b => ?_⟩,
    fun i => ⟨fun n x n₀ hx => ?_, fun x hx => ?_⟩⟩
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    rw [← pow_add, ← two_mul]
    exact Nat.mul_le_mul_left _ hr
  · have k₁ := ha σ (φ (e i))
    rwa [show a σ (φ (e i)) = φ (e i) from (hs _ a mul lin _ (hw _)).1 _ σ] at k₁
  · have k₁ := Submodule.mem_map_of_mem (f := X.period_function_space_1.subtype) (hs _ a mul lin _ (hw b)).2
    rw [Submodule.map_span] at k₁
    have k₂ : X.base_estimate_of_norm_transform b = c⁻¹ • X.period_function_space_1.subtype (w b) := (inv_smul_smul₀ c₀ _).symm
    rw [k₂]
    refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ k₁)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨e.symm (b, i), by simp only [Equiv.apply_symm_apply]; rfl⟩
  · beta_reduce
    rw [val]
    exact Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((h.low.map _).is_algebraic_of_null_ratios.pow _).mul ((lw _ j).is_algebraic_of_is_integral_adjoin n x n₀ hx)
  · beta_reduce
    rw [val]
    exact ArithmeticComplexityBounds.trace hr ((e i).2.2.le.trans hr) (fun j => h.low.map _) fun j => (lw _ j).low x hx

end NumberFieldEmbeddings_1

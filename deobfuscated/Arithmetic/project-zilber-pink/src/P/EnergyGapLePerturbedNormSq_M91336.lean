module

public import P.ExistsRescaledParameterBounds_M77223

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeWeights
open _root_.Ari_102
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Γ : Type} [Fintype Γ] {n : ℕ}

omit [Fintype Γ] in
theorem bounded_real_place_factor {Z : characteristic_locus → Γ} {C : Finset (OnePoint (ZMod p))} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, bou_100 Z (y v)) (s) : bou_100 Z (real_place_factor p C y s) :=
  (closed_fiber_cone_of_bounded Z).fib C y s hy

def energy_gap_le_perturbed_norm_sq (x y : ReductionCompatible W n) (s : OnePoint (ZMod p)) (E : characteristic_locus → ZMod (p ^ n) × ZMod (p ^ n)) : W.M.F :=
  scaled_pair_sum x y (fun ω => (E ω).1) (fun ω => (E ω).2) s

theorem exists_integral_curve_polynomial (n : ℕ) (s : OnePoint (ZMod p)) :
    ∃ e : ZMod (p ^ n) × ZMod (p ^ n) ≃+ ZMod (p ^ n) × ZMod (p ^ n),
      ∀ x y : ReductionCompatible W n, energy_gap_le_perturbed_norm_sq x y s = fun E => exists_rescaled_parameter_bounds x y (e ∘ E) := by
  cases s with
  | infty => exact ⟨AddEquiv.prodComm, fun _ _ => rfl⟩
  | coe t =>
    let c : ZMod (p ^ n) := t.val
    refine ⟨⟨⟨fun a => (a.1 + c * a.2, a.2), fun a => (a.1 - c * a.2, a.2), fun a => by simp,
      fun a => by simp⟩, fun a b => by ext <;> simp only [Prod.fst_add, Prod.snd_add]; ring⟩,
      fun _ _ => rfl⟩

variable {x y x' y' : ReductionCompatible W n}
theorem energy_gap_eqv (hx : Eqv x) (hy : Eqv y) (s) : Eqv (energy_gap_le_perturbed_norm_sq x y s) := fun g E hE => by
  obtain ⟨e, he⟩ := exists_integral_curve_polynomial (W := W) n s
  rw [he]
  exact rescaled_bounds_eqv hx hy g _ (hE.comp (uniform_fibers_of_equiv e.toEquiv))

variable [W.IsDense]
theorem energy_gap_mem_polar_cone (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (s) {E} (hE : siegel_uniformization_1 E) : mem_polar_cone_1 (energy_gap_le_perturbed_norm_sq x y s E) := by
  obtain ⟨e, he⟩ := exists_integral_curve_polynomial (W := W) n s
  rw [he]
  exact (equivariant_assignment_rescale hx hy).preserved_under_nonneg_shift _ (hE.comp (uniform_fibers_of_equiv e.toEquiv))

theorem energy_gap_mono (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') (s) : Le (energy_gap_le_perturbed_norm_sq x y s) (energy_gap_le_perturbed_norm_sq x' y' s) := by
  obtain ⟨e, he⟩ := exists_integral_curve_polynomial (W := W) n s
  rw [he, he]
  exact comparison_comp_equiv e (rescaled_parameters_mono hx hy hx' hy' h₁ h₂)

theorem order_of_energy_gap_le (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (hx' : Eqv x') (hy' : EquivariantFiltrationAssignment y') {s}
    (h : Le (energy_gap_le_perturbed_norm_sq x y s) (energy_gap_le_perturbed_norm_sq x' y' s)) : Le x x' := by
  obtain ⟨e, he⟩ := exists_integral_curve_polynomial (W := W) n s
  rw [he, he] at h
  exact le_of_rescaled_pair_le hx hy hx' hy' (le_of_reindex_add_equiv e h)

theorem equivariant_factor_comparison [AddCommGroup Γ] {θ : ℝ≥0} {C : Finset (OnePoint (ZMod p))} {s}
    {X Y : OnePoint (ZMod p) → (characteristic_locus → Γ) → W.M.F} (hX : ∀ v, Eqv (X v)) (hY : ∀ v, Eqv (Y v))
    (add : ∀ E E', siegel_uniformization_1 (exi_114 E E') →
      real_place_factor p C (fun v => X v E ⊞₂ Y v E') s = real_place_factor p C (fun v => X v E) s ⊞₂ real_place_factor p C (fun v => Y v E') s)
    {Φ Ψ : (characteristic_locus → Γ) → W.M.F} (global_measure_bound : ∀ E, siegel_uniformization_1 E → mem_polar_cone_1 (Φ E)) (h_arg_14193 : ∀ E, siegel_uniformization_1 E → mem_polar_cone_1 (Ψ E))
    (total_degree_X_and_coeff_le_one : ∀ E, siegel_uniformization_1 E → mem_polar_cone_1 (real_place_factor p C (fun v => X v E) s) ∧ mat_100 W θ (real_place_factor p C (fun v => X v E) s) = Φ E)
    (weierstrass_coordinate_data : ∀ E, siegel_uniformization_1 E → mat_100 W θ (real_place_factor p C (fun v => Y v E) s) = Ψ E) (le : ∀ v, Le (X v) (Y v)) :
    Le Φ Ψ := by
  have key : ∀ A B, siegel_uniformization_1 (exi_114 A B) →
      mat_100 W θ (real_place_factor p C (fun v => X v A ⊞₂ Y v B) s) = Φ A ⊞₂ Ψ B := by
    intro A B h
    obtain ⟨n₁, c₁⟩ := total_degree_X_and_coeff_le_one A h.exists_level_three_translate
    have sq := polar_transform_dist_bound h.exists_level_three_translate h.alg_100 (bounded_real_place_factor (C := C) (fun v _ => (hX v).exists_base_coordinates_of_galois_stable_line h.exists_level_three_translate) s)
      (bounded_real_place_factor (C := C) (fun v _ => (hY v).exists_base_coordinates_of_galois_stable_line h.snd) s) θ n₁ (c₁ ▸ global_measure_bound A h.exists_level_three_translate)
    rw [weierstrass_coordinate_data B h.snd, (mem_polar_cone_iff_pairing_eq_zero _).1 (h_arg_14193 B h.snd), prime_local_map_zero, mul_zero] at sq
    rw [add A B h, ← c₁]
    exact dist_le_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm sq (sq_nonneg _))).le
  intro E E' hE
  rw [← key E E' hE, ← key (fun ω => E ω + E' ω) E' (hE.siegel_uniformization_add_right_function id)]
  exact congrArg (fun z => mat_100 W θ (real_place_factor p C z s)) (funext fun v => le v E E' hE)

end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeWeights

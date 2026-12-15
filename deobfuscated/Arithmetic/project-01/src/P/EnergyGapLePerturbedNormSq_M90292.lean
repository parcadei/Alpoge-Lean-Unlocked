module

public import P.ExistsRescaledParameterBounds_M04764

@[expose] public section

open scoped NNReal
noncomputable section
namespace Ari_102.Pri_101.PrimeWeights
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Γ : Type} [Fintype Γ] {n : ℕ}

omit [Fintype Γ] in
theorem bounded_real_place_factor {Z : characteristic_locus → Γ} {C : Finset (OnePoint (ZMod p))} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, bou_100 Z (y v)) (s) : bou_100 Z (real_place_factor p C y s) := fun g hg => by
  rw [smul_real_place_factor]
  exact PrimeMeasureEstimates_1.real_place_factor_congr_1 C (fun v wed_100 => hy v wed_100 g hg) s

def energy_gap_le_perturbed_norm_sq (x y : ReductionCompatible W n) (s : OnePoint (ZMod p)) (E : characteristic_locus → ZMod (p ^ n) × ZMod (p ^ n)) : W.M.F :=
  scaled_pair_sum x y (fun ω => (E ω).1) (fun ω => (E ω).2) s

theorem exists_integral_curve_polynomial (n : ℕ) (s : OnePoint (ZMod p)) :
    ∃ e : ZMod (p ^ n) × ZMod (p ^ n) ≃+ ZMod (p ^ n) × ZMod (p ^ n),
      ∀ x y : ReductionCompatible W n, energy_gap_le_perturbed_norm_sq x y s = fun E => exists_rescaled_parameter_bounds x y (e ∘ E) := by
  cases s with
  | infty => exact ⟨AddEquiv.prodComm, fun _ _ => rfl⟩
  | coe s =>
    refine ⟨{ Equiv.prodCongrLeft fun b => Equiv.addRight ((s.val : ZMod (p ^ n)) * b) with map_add' := ?_ },
      fun _ _ => rfl⟩
    intro a b
    refine Prod.ext ?_ rfl
    change a.1 + b.1 + s.val * (a.2 + b.2) = a.1 + s.val * a.2 + (b.1 + s.val * b.2)
    ring

variable {x y x' y' : ReductionCompatible W n}
theorem energy_gap_eqv (hx : Eqv x) (hy : Eqv y) (s) : Eqv (energy_gap_le_perturbed_norm_sq x y s) := by
  obtain ⟨e, he⟩ := exists_integral_curve_polynomial (W := W) n s
  rw [he]
  exact (rescaled_bounds_eqv hx hy).comp (uniform_fibers_of_equiv e.toEquiv)

variable [W.IsDense]
theorem energy_gap_mem_polar_cone (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (s) {E} (hE : siegel_uniformization_1 E) : mem_polar_cone_1 (energy_gap_le_perturbed_norm_sq x y s E) := by
  obtain ⟨e, he⟩ := exists_integral_curve_polynomial (W := W) n s
  rw [he]
  exact (equivariant_assignment_rescale hx hy).preserved_under_nonneg_shift _ (hE.comp (uniform_fibers_of_equiv e.toEquiv))
theorem energy_gap_mono (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x') (h₂ : Le y y') (s) :
    Le (energy_gap_le_perturbed_norm_sq x y s) (energy_gap_le_perturbed_norm_sq x' y' s) := by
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
    (weierstrass_coordinate_data : ∀ E, siegel_uniformization_1 E → mat_100 W θ (real_place_factor p C (fun v => Y v E) s) = Ψ E) (le : ∀ v, Le (X v) (Y v)) : Le Φ Ψ := by
  have split : ∀ E E', siegel_uniformization_1 (exi_114 E E') →
      mat_100 W θ (real_place_factor p C (fun v => X v E ⊞₂ Y v E') s) = Φ E ⊞₂ Ψ E' := fun E E' hE => by
    obtain ⟨preserved_under_nonneg_shift, h_loc_17838⟩ := total_degree_X_and_coeff_le_one E hE.exists_level_three_translate
    have mab_100 := polar_transform_dist_bound hE.exists_level_three_translate hE.alg_100 (bounded_real_place_factor (fun v _ => (hX v).exists_base_coordinates_of_galois_stable_line hE.exists_level_three_translate) s)
      (bounded_real_place_factor (C := C) (fun v _ => (hY v).exists_base_coordinates_of_galois_stable_line hE.snd) s) θ preserved_under_nonneg_shift (h_loc_17838 ▸ global_measure_bound E hE.exists_level_three_translate)
    rw [h_loc_17838, weierstrass_coordinate_data E' hE.snd, (mem_polar_cone_iff_pairing_eq_zero _).1 (h_arg_14193 E' hE.snd), prime_local_map_zero, mul_zero, ← add E E' hE] at mab_100
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm mab_100 (sq_nonneg _)))
  intro E E' hE
  rw [← split E E' hE, ← split _ E' (hE.siegel_uniformization_add_right_function fun c => c)]
  exact congrArg (fun z => mat_100 W θ (real_place_factor p C z s)) (funext fun v => le v E E' hE)

end Ari_102.Pri_101.PrimeWeights

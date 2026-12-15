import P.UniformSectionFrameBounds_M19725

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

def admissible_pair_residue_condition : Prop := ∀ {Γ Δ Θ : Type} {T : characteristic_locus → Γ} {Z : characteristic_locus → Δ} {E : characteristic_locus → Θ},
    Indep T Z → Loc E →
  ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g T = T ∧ Indep (exi_114 (prime_power_lift_condition_reindex g E) T) Z

def orbit_distance_bound_transfer : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {OrbitChartFamily : prime_measure_space_2 p} {n : ℕ}
    {lam η e : ℝ} {Γ Δ : Type}
  (S : EquivariantResidueModel OrbitChartFamily n lam η) {Z : characteristic_locus → Γ} {T : characteristic_locus → Δ} {y : S.W.M.F} {r : OrbitChartFamily.M.F}, Loc Z → Loc T →
      bou_100 T y →
  (∀ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = Z → dist r (S.exi_102 (g • y)) ≤ e) → dist r (S.exi_102 (filtration_level_condition_bounded_filtration_map Z y)) ≤ e

def admissible_pair_prime_residue_condition_1 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense]
    {Γ Δ : Type} [Fintype Γ]
  [AddCommGroup Γ] {x y : (characteristic_locus → Γ) → W.M.F} {Z : characteristic_locus → Δ} {f : Δ → Γ} {z : W.M.F} {a b : ℝ}, Eqv x →
      EquivariantFiltrationAssignment y → bou_100 Z z →
  observable_family_close a x y → finite_group_approximation_condition b y Z f z → finite_group_approximation_condition (2 * a + 2 * b) x Z f z

def prime_reduction_bound : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense]
    {n j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : CommonMeasureFamily W} (L : FiltrationBreakpoints D η l), RankLevelSizeBounds p n l (nonnegative_scale_1 η l) (nonnegative_scale_3 η l) t J →
      PrimeLocalAnalysis.HomogeneousEliminationData p η l → j < n →
  1 ≤ ρ → EquivariantReductionBounds l (nonnegative_scale_1 η l) (nonnegative_scale_3 η l) t (reduction_compatible_succ (L.G j)) (L.G j) (L.q j) ∧
    EquivariantFiltrationAssignment (bounded_multiplier_of_cell_bounds W l fun E => ρ • L.q j E) ∧ Le (bounded_multiplier_of_cell_bounds W l fun E => ρ • L.q j E) fun E =>
            l • L.G (j + 1) E

def scaled_measure_domination : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense]
    {n j : ℕ} {l ρ : ℝ≥0}
  {t J η η' : ℝ} {D : CommonMeasureFamily W} (L : FiltrationBreakpoints D η' l), RankLevelSizeBounds p n l (nonnegative_scale_1 η l) (nonnegative_scale_3 η l) t J →
      PrimeLocalAnalysis.HomogeneousEliminationData p η l →
  PrimeLocalAnalysis.HomogeneousEliminationData p η' l → 1 ≤ ρ → η = η' + 2 / ρ → j < n →
  ∃ q, EquivariantReductionBounds l (nonnegative_scale_1 η l) (nonnegative_scale_3 η l) t (L.G (j + 1)) (L.G j) q ∧
      Le (fun E => l • L.G (j + 1) E) fun E => ρ • q E

def dense_residue_comparison : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {j : ℕ}
    (θ : ℝ≥0)
  {y : ReductionCompatible W (j + 1)} {y' : ReductionCompatible W j}, 7 ≤ p → Eqv y → Eqv y' → ∃ y₄, reduction_step_compatible θ y y' y₄

def residue_distance_comparison : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {j : ℕ}
    {l θ R : ℝ≥0} {t d π : ℝ}
  {x y q y₄ : ReductionCompatible W (j + 1)} {x' y' : ReductionCompatible W j}, 7 ≤ p → EquivariantReductionBounds l θ R t x x' q → Eqv y → Eqv y' →
      reduction_step_compatible θ y y' y₄ →
  0 ≤ t → (∀ E E₂, siegel_uniformization_1 (exi_114 E E₂) → isi_100 (exi_148 (reduction_comparison_term θ y y' E E₂)) ≤ π) →
  (observable_family_close d (fun E => l • x E) y → observable_family_close d (fun E => l • x' E) y' →
      observable_family_close (6 * d + 2 * √(20 * l * t * π)) q y₄) ∧
  (observable_family_close d y (fun E => l • x E) → observable_family_close d y' (fun E => l • x' E) →
      observable_family_close (6 * d + 2 * √(20 * l * t * π)) y₄ q)

def WeightedLatticeFiltration : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {j : ℕ}
    {l : ℝ≥0} {d η η' ν : ℝ}
  {D : CommonMeasureFamily W} (L : FiltrationBreakpoints D η l) (L' : FiltrationBreakpoints D η' l) {y : ReductionCompatible W j}, PrimeLocalAnalysis.HomogeneousEliminationData p η l →
      PrimeLocalAnalysis.HomogeneousEliminationData p η' l →
  j * det_scaled_evaluations_eq_smul η ≤ 1 → j * det_scaled_evaluations_eq_smul η' ≤ 1 → Eqv y → observable_family_close d (fun E => l • L'.G j E) y →
      (observable_family_close d y fun E => l • L.G j E) →
  (∀ E, siegel_uniformization_1 E → isi_100 (exi_148 (y E)) ≤ ν) → ∀ E, siegel_uniformization_1 E →
  dist (y E) (l • L'.G j E) ^ 2 ≤ l ^ 2 * (j * (det_scaled_evaluations_eq_smul η - det_scaled_evaluations_eq_smul η')) + (d + ν) * (4 * l + (d + ν))

def prime_lifting_condition : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {j : ℕ}
    {c : ℝ≥0} {x x' : ReductionCompatible W j},
  EquivariantFiltrationAssignment x → (Le x fun E => c • witt_lift_matrix_condition W E) → EquivariantFiltrationAssignment x' → ∀ A₁ A₂, siegel_uniformization_1 (exi_114 A₁ A₂) → ∀ s : ℤ,
  pre c x (homogeneous_gluing_base_change A₁ A₂ s) ⊞₂ pre c x' A₂ =
    c • witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ A₁) (admissible_ray_of_local_bounds p 0 ∘ A₂)) ⊞₂
        (x (homogeneous_gluing_base_change (reduce_prime_power p j ∘ A₁) (reduce_prime_power p j ∘ A₂) s) ⊞₂ x' (reduce_prime_power p j ∘ A₂))

def modular_prime_condition_7 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {j : ℕ}
    {c : ℝ≥0} {x : ReductionCompatible W j},
  EquivariantFiltrationAssignment x → (Le x fun E => c • witt_lift_matrix_condition W E) →
  EquivariantFiltrationAssignment (pre c x) ∧ Le (pre c x) (fun E => c • witt_lift_matrix_condition W E) ∧ ∀ x', EquivariantFiltrationAssignment x' → Le x x' →
          Le (pre c x) (pre c x')

def prime_residue_condition_64 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {j : ℕ}
    {l θ R : ℝ≥0} {t : ℝ}
  {x q : ReductionCompatible W (j + 1)} {x' : ReductionCompatible W j}, 7 ≤ p → θ + R = 3 * l → EquivariantReductionBounds l θ R t x x' q →
  EquivariantReductionBounds l θ R t (reduction_compatible_succ x) (reduction_compatible_succ x') (pre R q)

def modular_residue_condition : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {j : ℕ}
    {l R ρ : ℝ≥0} {q : ReductionCompatible W j},
  l ≤ ρ * R → EquivariantFiltrationAssignment q → ∀ E, siegel_uniformization_1 E → bounded_multiplier_of_cell_bounds W l (fun E => ρ • pre R q E) E =
      pre l (bounded_multiplier_of_cell_bounds W l fun E => ρ • q E) E

def modular_vertex_condition : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {j : ℕ}
    {l : ℝ≥0} {η : ℝ}
  {D : CommonMeasureFamily W} (L : FiltrationBreakpoints D η l) (E : characteristic_locus → ZMod (p ^ j)), siegel_uniformization_1 E → compare_local_measure_profiles L j j E = witt_lift_matrix_condition W E

def prime_reduction_compatibility : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense]
    {n i j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : CommonMeasureFamily W} (L : FiltrationBreakpoints D η l), RankLevelSizeBounds p n l (nonnegative_scale_1 η l) (nonnegative_scale_3 η l) t J →
      PrimeLocalAnalysis.HomogeneousEliminationData p η l → 1 ≤ ρ →
  i ≤ j → j < n → ∃ q, EquivariantReductionBounds l (nonnegative_scale_1 η l) (nonnegative_scale_3 η l) t (compare_local_measure_profiles L (i + 1) (j + 1)) (compare_local_measure_profiles L i j) q ∧
    EquivariantFiltrationAssignment (bounded_multiplier_of_cell_bounds W l fun E => ρ • q E) ∧ Le (bounded_multiplier_of_cell_bounds W l fun E => ρ • q E) fun E =>
            l • compare_local_measure_profiles L i (j + 1) E

def exists_residue_approximation_2 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense]
    {j Q : ℕ} [NeZero Q] {Δ : Type}
  (l : ℝ≥0) {J m : ℝ} {Z : characteristic_locus → Δ} {x : Δ → ZMod Q} {a : W.M.F}, Moc_100 Z x a j m J → ∃ Y : ReductionCompatible W j,
      reduction_scale_condition Z x a l Y

def independent_approximation_bound : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : characteristic_locus → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y : ReductionCompatible W j},
      RankLevelSizeBounds p n l θ R t J → j ≤ n →
  Moc_100 Z x a j m J → reduction_scale_condition Z x a l Y → EquivariantAnalyticProjection Z x a j m J d → ∀ V : characteristic_locus → ℤ, Indep V Z →
      (∀ ω, 2 * |(V ω : ℝ)| ≤ m) →
  ∀ E, siegel_uniformization_1 E → thi_100 (fun ω => E ω ≠ derivation_residue_set _ V ω) ≤ J⁻¹ ^ 4 → dist (scaled_integer_observable Z x a l V) (Y E) ≤ d + 1

def modular_approximation_step : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : characteristic_locus → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y : ReductionCompatible W j},
      RankLevelSizeBounds p n l θ R t J → j ≤ n →
  Moc_100 Z x a j m J → reduction_scale_condition Z x a l Y → EquivariantAnalyticProjection Z x a j m J d → observable_family_close (d + 1) Y fun E => l • witt_lift_matrix_condition W E

def observable_closeness_of_local_subgroup_bounds : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : characteristic_locus → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y r : ReductionCompatible W j},
      RankLevelSizeBounds p n l θ R t J → j ≤ n →
  Moc_100 Z x a j m J → reduction_scale_condition Z x a l Y → EquivariantFiltrationAssignment r → (Le r fun E => l • witt_lift_matrix_condition W E) → Moc_103 Z x a r d →
      observable_family_close (d + 1) r Y

def modular_reduction_condition_8 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R ρ : ℝ≥0} {t J m d ν : ℝ} {Z : characteristic_locus → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y q : ReductionCompatible W j},
      RankLevelSizeBounds p n l θ R t J →
  j ≤ n → Moc_100 Z x a j m J → reduction_scale_condition Z x a l Y → EquivariantFiltrationAssignment q → 1 ≤ ρ →
      (∀ E, siegel_uniformization_1 E → isi_100 (q E) ≤ 2 * ρ * l * t) →
  EquivariantFiltrationAssignment (bounded_multiplier_of_cell_bounds W l q) → reduction_parameter_condition Z x a q m J d → (∀ E, siegel_uniformization_1 E → isi_100 (exi_148 (Y E)) ≤ ν) →
  observable_family_close (d + 1 + 2 * √(6 * ρ * l * t * ν)) Y (bounded_multiplier_of_cell_bounds W l q)

def prime_modular_condition_2 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense]
    {n j Q : ℕ} [NeZero Q]
  {l θ R : ℝ≥0} (ρ : ℝ≥0) {t J m e : ℝ} {X : characteristic_locus → ZMod Q} {a : W.M.F} {y : ReductionCompatible W j},
      RankLevelSizeBounds p n l θ R t J → j ≤ n →
  Moc_100 X id a j m J → Eqv y → (p : ℝ) ^ n ≤ m →
  (∀ E : characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 E → thi_100 (fun ω => E ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) →
  EquivariantAnalyticProjection X id (ρ • a) j m J (2 * ρ * e) ∧
  (∀ (r : ReductionCompatible W j) (c : ℝ), Eqv r → Le r (fun E => l • witt_lift_matrix_condition W E) → observable_family_close c r (fun E => ρ • y E) →
    Moc_103 X id (ρ • a) r (c + 2 * ρ * e + 1)) ∧
  ∀ (q : ReductionCompatible W j) (b : ℝ), observable_family_close b y q → reduction_parameter_condition X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e))

def modular_lifting_condition : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n : ℕ}
    {l θ R : ℝ≥0} {t J η : ℝ}
  {D : CommonMeasureFamily W} (L : FiltrationBreakpoints D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : ProjectiveKobayashiChain n q)
  {I : Finset prime_measure_index},
  RankLevelSizeBounds p n l θ R t J → PrimeLocalAnalysis.HomogeneousEliminationData p η l → (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) →
      (∀ i, 2 ≤ q i) →
  (∀ i < n, c.name i ∈ I) →
  UniformSectionFrameBounds L c I 0 (scale_tolerance η l • witt_lift_matrix_condition W fun ω (i : Fin n) => c.X i ω)

def character_sum_eq_term_add_erase : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {σ Γ : Type}
    [Fintype σ] [DecidableEq σ]
  {Z : σ → characteristic_locus → Γ} {x : σ → W.M.F} {s : Finset σ} {i : σ}, joint_observable_condition Z →
      (∀ α, mem_polar_cone_1 (x α) ∧ bou_100 (Z α) (x α)) → i ∈ s →
  prime_power_fiber_scaling_finset_sum s x = x i ⊞₂ prime_power_fiber_scaling_finset_sum (s.erase i) x

def filtration_interpolation_translation : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n j k : ℕ}
    {l : ℝ≥0} {η : ℝ} {Δ : Type}
  {D : CommonMeasureFamily W} (L : FiltrationBreakpoints D η l) {c : Fin k → ℤ} {E : characteristic_locus → ZMod (p ^ n)} {Z : characteristic_locus → Δ}
  {y : Fin k → W.M.F},
  PrimeLocalAnalysis.HomogeneousEliminationData p η l → j ≤ n → (Function.Injective fun i => (c i : ZMod p)) → siegel_uniformization_1 E → Indep E Z →
      (∀ v, bou_100 Z (y v)) →
  ∀ (α : ℝ≥0) (s : ℤ), int_109 p c (fun v => α • (L.G j).up n E ⊞₂ y v) s =
      ((k : ℝ≥0) * α) • (L.G j).up n E ⊞₂ int_109 p c y s

def prime_residue_bound_5 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n j k : ℕ}
    {l : ℝ≥0} {η : ℝ} {Δ : Type}
  {D : CommonMeasureFamily W} (L : FiltrationBreakpoints D η l) {c : Fin k → ℤ} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} {Z : characteristic_locus → Δ}
  {y : Fin k → W.M.F}
  {x : ℤ → W.M.F}, PrimeLocalAnalysis.HomogeneousEliminationData p η l → j < n → 3 ≤ k →
      (Function.Injective fun i => (c i : ZMod p)) →
  siegel_uniformization_1 (exi_114 E₁ E₂) → Indep (exi_114 E₁ E₂) Z → (∀ v, bou_100 Z (y v)) →
  (∀ s, x s = scale_tolerance η l • (L.G (j + 1)).up n (homogeneous_gluing_base_change E₁ E₂ s) ⊞₂ scale_tolerance η l • (L.G j).up n E₂) → ∀ s : ℤ,
  int_109 p c (fun v => x (c v) ⊞₂ y v) s = int_109 p c (fun v => x (c v)) s ⊞₂ int_109 p c y s ∧
    dist (int_109 p c (fun v => x (c v)) s) ((k : ℝ≥0) • x s) ^ 2 = specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2

def admissible_pair_of_weight_nonpos {N n : ℕ} (E : characteristic_locus → Fin (n + 1) → ZMod N) (i : Fin n) (v : ℤ) : characteristic_locus → Fin n → ZMod N :=
  fun ω a => if a = i then E ω a.castSucc + v * E ω i.succ else E ω a.castSucc

def residue_average_dist_bound : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n k : ℕ}
    {l : ℝ≥0} {t η : ℝ}
  {Δ : Type} {D : CommonMeasureFamily W} (L : FiltrationBreakpoints D η l) {c : Fin k → ℤ} {E : characteristic_locus → Fin (n + 1) → ZMod (p ^ n)}
  {Z : characteristic_locus → Δ}
  {y : Fin k → W.M.F} (i : Fin n), PrimeLocalAnalysis.HomogeneousEliminationData p η l → 0 < t → η ≤ t⁻¹ ^ 2 → 3 ≤ k → (l : ℝ) ≤ k →
  (Function.Injective fun a => (c a : ZMod p)) → siegel_uniformization_1 E → Indep E Z → (∀ v, bou_100 Z (y v)) →
  dist ((k : ℝ≥0)⁻¹ • int_109 p c (fun v => truncated_geometric_transform L n (admissible_pair_of_weight_nonpos E i (c v)) ⊞₂ y v) 0)
    (truncated_geometric_transform L n (admissible_pair_of_weight_nonpos E i 0) ⊞₂ (k : ℝ≥0)⁻¹ • int_109 p c y 0) ≤ 2 / t

def admissible_pair_prime_congruence_condition : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n : ℕ}
    {l θ R : ℝ≥0}
  {t J η δ : ℝ} {D : CommonMeasureFamily W} (L : FiltrationBreakpoints D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : ProjectiveKobayashiChain n q)
  {I : Finset prime_measure_index}
  {u : W.M.F} (i : Fin n) (v : ℕ) {E : characteristic_locus → Fin (n + 1) → ZMod (p ^ n)}, RankLevelSizeBounds p n l θ R t J →
      PrimeLocalAnalysis.HomogeneousEliminationData p η l →
  (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) → (∀ i ≤ n, c.name i ∈ I) →
      bou_100 (fin_110 I) u →
  UniformSectionFrameBounds L c I δ u → (v : ℝ) ≤ J ^ 40 → siegel_uniformization_1 E → Indep E (fin_110 I) →
  dist (truncated_geometric_transform L n (admissible_pair_of_weight_nonpos (fun ω a => E ω a + derivation_residue_set _ (exists_uniform_adjoint_residual_bound (c.X a)) ω) i v) ⊞₂ (c.box i).g v • u)
    (truncated_geometric_transform L n (admissible_pair_of_weight_nonpos E i v) ⊞₂ (c.box i).g v • u) ≤ δ + 1 / 2

def prime_reduction_condition : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n k : ℕ}
    {l θ R : ℝ≥0}
  {t J η δ : ℝ} {D : CommonMeasureFamily W} (L : FiltrationBreakpoints D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : ProjectiveKobayashiChain n q)
  {I : Finset prime_measure_index}
  {u : W.M.F} (i : Fin n) (v : Fin k → ℕ), RankLevelSizeBounds p n l θ R t J → PrimeLocalAnalysis.HomogeneousEliminationData p η l →
  (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) → η ≤ t⁻¹ ^ 2 →
      (∀ i ≤ n, c.name i ∈ I) → bou_100 (fin_110 I) u →
  UniformSectionFrameBounds L c I δ u → 3 ≤ k → (l : ℝ) ≤ k → (∀ a, (v a : ℝ) ≤ J ^ 40) →
      (Function.Injective fun a => (v a : ZMod p)) →
  bou_100 (fin_110 I) ((k : ℝ≥0)⁻¹ • int_109 p (fun a => (v a : ℤ)) (fun a => (c.box i).g (v a) • u) 0) ∧
    UniformSectionFrameBounds L c I (δ + 2) ((k : ℝ≥0)⁻¹ • int_109 p (fun a => (v a : ℤ)) (fun a => (c.box i).g (v a) • u) 0)

def admissible_pair_prime_residue_condition : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n : ℕ}
    {l θ R : ℝ≥0}
  {t J m η δ e : ℝ} {D : CommonMeasureFamily W} (L : FiltrationBreakpoints D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)]
  (c : ProjectiveKobayashiChain n q) {I : Finset prime_measure_index}
  {u : W.M.F}, RankLevelSizeBounds p n l θ R t J → PrimeLocalAnalysis.HomogeneousEliminationData p η l →
      (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) →
  (∀ i, 2 ≤ q i) → (∀ i < n, c.name i ∈ I) → c.name n ∉ I → bou_100 (fin_110 I) u → UniformSectionFrameBounds L c I δ u →
  (∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e) → m * J ^ 5 ≤ q n → (n : ℝ) ≤ J →
      ∀ (i : Fin n) (x : _ → ZMod (q i)),
  x ∘ fin_110 (insert (c.name n) I) = c.X i →
  EquivariantAnalyticProjection (fin_110 (insert (c.name n) I)) x ((l / scale_tolerance η l) • u) (n - i) m J (4 * n * e) ∧
    Moc_103 (fin_110 (insert (c.name n) I)) x ((l / scale_tolerance η l) • u) (fun E => l • L.G (n - i) E) (2 * δ)

end w_arith.E.PrimePowerResidues

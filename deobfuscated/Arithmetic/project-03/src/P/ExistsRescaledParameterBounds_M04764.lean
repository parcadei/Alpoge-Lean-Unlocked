module

public import P.TransferPairSumEqCardSmul_M69044
import P.EventuallyNormSubFderivLeSecondVariabl_M36795

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102.Pri_101.PrimeWeights
open MetricCone PrimeLocalAnalysis FiniteWeights_9
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def exists_rescaled_parameter_bounds (x : (characteristic_locus → Γ) → W.M.F) (y : (characteristic_locus → Δ) → W.M.F) (E : characteristic_locus → Γ × Δ) : W.M.F :=
  x (fun ω => (E ω).1) ⊞₂ y fun ω => (E ω).2

theorem uniformization_pair_interchange {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {A : characteristic_locus → Γ} {B : characteristic_locus → Δ} {A' : characteristic_locus → Γ'} {B' : characteristic_locus → Δ'}
    (h : siegel_uniformization_1 (exi_114 (exi_114 A B) (exi_114 A' B'))) :
    siegel_uniformization_1 (exi_114 (exi_114 A A') (exi_114 B B')) := h.comp (uniform_fibers_of_equiv (Equiv.prodProdProdComm _ _ _ _))

variable {x x' : (characteristic_locus → Γ) → W.M.F} {y y' : (characteristic_locus → Δ) → W.M.F}
theorem rescaled_bounds_eqv (hx : Eqv x) (hy : Eqv y) : Eqv (exists_rescaled_parameter_bounds x y) := fun g E hE => by
  have u : siegel_uniformization_1 (exi_114 (fun ω => (E ω).1) fun ω => (E ω).2) := hE
  rw [exists_rescaled_parameter_bounds, smul_box_add, hx g _ u.exists_level_three_translate, hy g _ u.snd]
  rfl

section Limits
variable [AddCommGroup Γ]
theorem limit_le_add_card_mul {xs : ℕ → (characteristic_locus → Γ) → W.M.F} (h : ∀ n, Le (xs n) x')
    (lim : ∀ E, siegel_uniformization_1 E → Tendsto (fun n => xs n E) atTop (𝓝 (x E))) : Le x x' := fun E E' hE => by
  have box : ∀ L, siegel_uniformization_1 L → Tendsto (fun n => xs n L ⊞₂ x' E') atTop (𝓝 (x L ⊞₂ x' E')) := fun L hL => by
    simpa only [Function.comp_def] using
      (continuous_pair_add.tendsto (x L, x' E')).comp ((lim L hL).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique (box _ (hE.siegel_uniformization_add_right_function id).exists_level_three_translate) ((box E hE.exists_level_three_translate).congr fun n => (h n E E' hE).symm)
theorem le_of_smul_le {c : ℝ≥0} (hc : c ≠ 0) (h : Le (fun E => c • x E) fun E => c • x' E) : Le x x' := by
  simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹
theorem le_congr_on_uniformizations {x'' : (characteristic_locus → Γ) → W.M.F} (h : Le x x') (e : ∀ E, siegel_uniformization_1 E → x' E = x'' E) : Le x x'' :=
  fun E E' hE => e E' hE.snd ▸ h E E' hE
variable [AddCommGroup Δ]
theorem comparison_comp_equiv (e : Δ ≃+ Γ) (h : Le x x') : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E) := fun E E' hE => by
  simpa only [Function.comp_def, map_add] using
    h (e ∘ E) (e ∘ E') (hE.comp (uniform_fibers_of_equiv (e.toEquiv.prodCongr e.toEquiv)))
theorem le_of_reindex_add_equiv (e : Δ ≃+ Γ) (h : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E)) : Le x x' := by
  simpa only [Function.comp_def, AddEquiv.apply_symm_apply] using comparison_comp_equiv e.symm h
end Limits

variable [W.IsDense]
theorem sum_mem_polar_cone_1 (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) {A : characteristic_locus → Γ} {B : characteristic_locus → Δ} (u : siegel_uniformization_1 (exi_114 A B)) : mem_polar_cone_1 (x A ⊞₂ y B) :=
  (indep_sum_polar_properties u.alg_100 (hx.preserved_under_nonneg_shift _ u.exists_level_three_translate) (hx.eqv.exists_base_coordinates_of_galois_stable_line u.exists_level_three_translate) (hy.eqv.exists_base_coordinates_of_galois_stable_line u.snd)).2 (hy.preserved_under_nonneg_shift _ u.snd)
theorem equivariant_assignment_rescale (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) : EquivariantFiltrationAssignment (exists_rescaled_parameter_bounds x y) :=
  ⟨rescaled_bounds_eqv hx.eqv hy.eqv, fun E hE => sum_mem_polar_cone_1 hx hy (A := fun ω => (E ω).1) (B := fun ω => (E ω).2) hE⟩

theorem add_interchange (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (hx' : Eqv x') (hy' : Eqv y') {A A' : characteristic_locus → Γ} {B B' : characteristic_locus → Δ}
    (h : siegel_uniformization_1 (exi_114 (exi_114 A B) (exi_114 A' B'))) :
    (x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B') = (x A ⊞₂ x' A') ⊞₂ (y B ⊞₂ y' B') := by
  obtain ⟨u, u', ind⟩ := uniform_pair_iff.1 h
  exact (polar_cone_of_indep ind (hx.preserved_under_nonneg_shift _ u.exists_level_three_translate) (hy.preserved_under_nonneg_shift _ u.snd) (sum_mem_polar_cone_1 hx hy u)
    ((hx.eqv.exists_base_coordinates_of_galois_stable_line u.exists_level_three_translate).mono (observable_relation_prime_power_zero_one A B)) ((hy.eqv.exists_base_coordinates_of_galois_stable_line u.snd).mono (coordinate_pair_relation A B))
    ((hx'.exists_base_coordinates_of_galois_stable_line u'.exists_level_three_translate).mono (observable_relation_prime_power_zero_one A' B')) ((hy'.exists_base_coordinates_of_galois_stable_line u'.snd).mono (coordinate_pair_relation A' B'))).2.2.symm

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem rescaled_parameters_mono (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x') (h₂ : Le y y') :
    Le (exists_rescaled_parameter_bounds x y) (exists_rescaled_parameter_bounds x' y') := fun E E' hE => by
  have cross := uniformization_pair_interchange (A := fun ω => (E ω).1) (B := fun ω => (E ω).2) hE
  refine (add_interchange hx hy hx' hy' (hE.siegel_uniformization_add_right_function id)).trans (.trans ?_ (add_interchange hx hy hx' hy' hE).symm)
  exact congrArg₂ (· ⊞₂ ·) (h₁ _ _ cross.exists_level_three_translate) (h₂ _ _ cross.snd)

omit [AddCommGroup Γ] [AddCommGroup Δ] in
theorem filtration_map_add_pairs (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (hx' : Eqv x') (hy' : EquivariantFiltrationAssignment y') {A A' : characteristic_locus → Γ} {B B' : characteristic_locus → Δ}
    (h : siegel_uniformization_1 (exi_114 (exi_114 A B) (exi_114 A' B'))) :
    filtration_level_condition_bounded_filtration_map (exi_114 A A') ((x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B')) = x A ⊞₂ x' A' := by
  have cross := uniformization_pair_interchange h
  have fix : bou_100 (exi_114 A A') (x A ⊞₂ x' A') := (rescaled_bounds_eqv hx.eqv hx').exists_base_coordinates_of_galois_stable_line cross.exists_level_three_translate
  have fix' : bou_100 (exi_114 B B') (y B ⊞₂ y' B') := (rescaled_bounds_eqv hy.eqv hy'.eqv).exists_base_coordinates_of_galois_stable_line cross.snd
  rw [add_interchange hx hy hx' hy'.eqv h, binary_sum_comm,
    filtration_add_independent cross.alg_100.symm (random_variable_relation_refl _) (sum_mem_polar_cone_1 hy hy' cross.snd) fix' fix]
  exact Had_100.pro_108 ((box_cone_and_is_closed_of_bounded_parameters _).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters _).2) fix

omit [Fintype Γ] [W.IsDense] in
theorem filtration_map_add_left (A A' : characteristic_locus → Γ) (u : W.M.F) : filtration_level_condition_bounded_filtration_map (exi_114 (fun ω => A ω + A' ω) A') u = filtration_level_condition_bounded_filtration_map (exi_114 A A') u :=
  filtration_map_eq_of_mutual_observability (observable_relation_comp_1 (fun c : Γ × Γ => (c.1 + c.2, c.2)) (exi_114 A A')) (fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂) u

theorem le_of_rescaled_pair_le (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (hx' : Eqv x') (hy' : EquivariantFiltrationAssignment y') (h : Le (exists_rescaled_parameter_bounds x y) (exists_rescaled_parameter_bounds x' y')) :
    Le x x' := fun A A' hA => by
  obtain ⟨B, hB, ind⟩ := exists_independent_subset_rank_bound (Δ × Δ) hA.1
  have all : siegel_uniformization_1 (exi_114 (exi_114 A fun ω => (B ω).1) (exi_114 A' fun ω => (B ω).2)) :=
    uniformization_pair_interchange (uniform_pair_iff.2 ⟨hA, (hB :), ind.symm⟩ : siegel_uniformization_1 (exi_114 (exi_114 A A') B))
  have exists_full_root_presentation : siegel_uniformization_1 (exi_114 (exi_114 (fun ω => A ω + A' ω) fun ω => (B ω).1 + (B ω).2) (exi_114 A' fun ω => (B ω).2)) :=
    all.siegel_uniformization_add_right_function id
  rw [← filtration_map_add_pairs hx hy hx' hy' all, ← filtration_map_add_pairs hx hy hx' hy' exists_full_root_presentation, filtration_map_add_left]
  have fixed := h _ _ all
  exact congrArg (filtration_level_condition_bounded_filtration_map (exi_114 A A')) fixed

end Ari_102.Pri_101.PrimeWeights

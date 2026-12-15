module

public import P.TransferPairSumEqCardSmul_M37220
import P.EventuallyNormSubFderivLeSecondVariabl_M36795

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeWeights
open _root_.Ari_102
open MetricCone PrimeLocalAnalysis FiniteWeights_9
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def exists_rescaled_parameter_bounds (x : (characteristic_locus → Γ) → W.M.F) (y : (characteristic_locus → Δ) → W.M.F) (E : characteristic_locus → Γ × Δ) : W.M.F :=
  x (fun ω => (E ω).1) ⊞₂ y fun ω => (E ω).2

theorem uniformization_pair_interchange {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {A : characteristic_locus → Γ} {B : characteristic_locus → Δ}
    {A' : characteristic_locus → Γ'} {B' : characteristic_locus → Δ'} (h : siegel_uniformization_1 (exi_114 (exi_114 A B) (exi_114 A' B'))) :
    siegel_uniformization_1 (exi_114 (exi_114 A A') (exi_114 B B')) :=
  h.comp (uniform_fibers_of_equiv (Equiv.prodProdProdComm Γ Δ Γ' Δ'))

variable {x x' : (characteristic_locus → Γ) → W.M.F} {y y' : (characteristic_locus → Δ) → W.M.F}
theorem rescaled_bounds_eqv (hx : Eqv x) (hy : Eqv y) : Eqv (exists_rescaled_parameter_bounds x y) := fun g E hE => by
  obtain ⟨a, b, -⟩ := uniform_pair_iff.1 hE
  rw [exists_rescaled_parameter_bounds, smul_box_add, hx g _ a, hy g _ b]
  rfl

section Limits
variable [AddCommGroup Γ]
theorem limit_le_add_card_mul {xs : ℕ → (characteristic_locus → Γ) → W.M.F} (h : ∀ n, Le (xs n) x')
    (lim : ∀ E, siegel_uniformization_1 E → Tendsto (fun n => xs n E) atTop (𝓝 (x E))) :
    Le x x' := fun E E' hE => by
  obtain ⟨u, -, i⟩ := uniform_pair_iff.1 hE
  have t := fun (D : characteristic_locus → Γ) (hD : siegel_uniformization_1 D) =>
    (continuous_pair_add.tendsto (x D, x' E')).comp ((lim D hD).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique ((t _ (shift u i fun c => c).1).congr fun n => h n E E' hE) (t E u)

theorem le_of_smul_le {c : ℝ≥0} (hc : c ≠ 0) (h : Le (fun E => c • x E) fun E => c • x' E) :
    Le x x' := by
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h.smul c⁻¹

theorem le_congr_on_uniformizations {x'' : (characteristic_locus → Γ) → W.M.F} (h : Le x x')
    (e : ∀ E, siegel_uniformization_1 E → x' E = x'' E) : Le x x'' :=
  fun E E' hE => e E' (uniform_pair_iff.1 hE).2.1 ▸ h E E' hE

variable [AddCommGroup Δ]
theorem comparison_comp_equiv (e : Δ ≃+ Γ) (h : Le x x') : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E) :=
  fun E E' hE => by
    simpa only [Function.comp_def, map_add] using
      h (e ∘ E) (e ∘ E') (hE.comp (uniform_fibers_of_equiv (e.toEquiv.prodCongr e.toEquiv)))

theorem le_of_reindex_add_equiv (e : Δ ≃+ Γ) (h : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E)) :
    Le x x' := by
  simpa only [Function.comp_def, AddEquiv.apply_symm_apply] using comparison_comp_equiv e.symm h

end Limits

variable [W.IsDense]
theorem sum_mem_polar_cone_1 (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) {A : characteristic_locus → Γ} {B : characteristic_locus → Δ} (u : siegel_uniformization_1 (exi_114 A B)) :
    mem_polar_cone_1 (x A ⊞₂ y B) :=
  let ⟨a, b, i⟩ := uniform_pair_iff.1 u
  (indep_sum_polar_properties i (hx.preserved_under_nonneg_shift A a) (hx.eqv.exists_base_coordinates_of_galois_stable_line a) (hy.eqv.exists_base_coordinates_of_galois_stable_line b)).2 (hy.preserved_under_nonneg_shift B b)

theorem equivariant_assignment_rescale (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) : EquivariantFiltrationAssignment (exists_rescaled_parameter_bounds x y) :=
  ⟨rescaled_bounds_eqv hx.eqv hy.eqv, fun _ hE => sum_mem_polar_cone_1 hx hy hE⟩

theorem add_interchange (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (hx' : Eqv x') (hy' : Eqv y') {A A' : characteristic_locus → Γ}
    {B B' : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 (exi_114 A B) (exi_114 A' B'))) :
    (x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B') = (x A ⊞₂ x' A') ⊞₂ (y B ⊞₂ y' B') := by
  obtain ⟨u, u', i⟩ := uniform_pair_iff.1 h
  obtain ⟨⟨a, b, -⟩, a', b', -⟩ := And.intro (uniform_pair_iff.1 u) (uniform_pair_iff.1 u')
  exact (polar_cone_of_indep i (hx.preserved_under_nonneg_shift A a) (hy.preserved_under_nonneg_shift B b) (sum_mem_polar_cone_1 hx hy u)
    ((hx.eqv.exists_base_coordinates_of_galois_stable_line a).mono (observable_relation_prime_power_zero_one _ _)) ((hy.eqv.exists_base_coordinates_of_galois_stable_line b).mono (coordinate_pair_relation _ _))
    ((hx'.exists_base_coordinates_of_galois_stable_line a').mono (observable_relation_prime_power_zero_one _ _)) ((hy'.exists_base_coordinates_of_galois_stable_line b').mono (coordinate_pair_relation _ _))).2.2.symm

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem rescaled_parameters_mono (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') : Le (exists_rescaled_parameter_bounds x y) (exists_rescaled_parameter_bounds x' y') := fun E E' hE => by
  obtain ⟨u, u', i⟩ := uniform_pair_iff.1 hE
  have s := shift u i fun c => c
  obtain ⟨p, q, -⟩ := uniform_pair_iff.1 (uniformization_pair_interchange hE)
  simp only [exists_rescaled_parameter_bounds, Prod.fst_add, Prod.snd_add]
  rw [add_interchange hx hy hx' hy' (uniform_pair_iff.2 ⟨s.1, u', s.2⟩), h₁ _ _ p, h₂ _ _ q,
    add_interchange hx hy hx' hy' hE]

omit [AddCommGroup Γ] [AddCommGroup Δ] in
theorem filtration_map_add_pairs (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (hx' : Eqv x') (hy' : EquivariantFiltrationAssignment y') {A A' : characteristic_locus → Γ}
    {B B' : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 (exi_114 A B) (exi_114 A' B'))) :
    filtration_level_condition_bounded_filtration_map (exi_114 A A') ((x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B')) = x A ⊞₂ x' A' := by
  obtain ⟨u, u', i⟩ := uniform_pair_iff.1 (uniformization_pair_interchange h)
  obtain ⟨⟨a, a', -⟩, b, b', -⟩ := And.intro (uniform_pair_iff.1 u) (uniform_pair_iff.1 u')
  have transformed_component := (box_cone_and_is_closed_of_bounded_parameters (exi_114 A A')).1.box _
    ((hx.eqv.exists_base_coordinates_of_galois_stable_line a).mono (observable_relation_prime_power_zero_one _ _)) _ ((hx'.exists_base_coordinates_of_galois_stable_line a').mono (coordinate_pair_relation _ _))
  have spec_sup_to_inverse := (box_cone_and_is_closed_of_bounded_parameters (exi_114 B B')).1.box _
    ((hy.eqv.exists_base_coordinates_of_galois_stable_line b).mono (observable_relation_prime_power_zero_one _ _)) _ ((hy'.eqv.exists_base_coordinates_of_galois_stable_line b').mono (coordinate_pair_relation _ _))
  rw [add_interchange hx hy hx' hy'.eqv h, binary_sum_comm, filtration_add_independent i.symm (fun _ _ e => e)
    (sum_mem_polar_cone_1 hy hy' u') spec_sup_to_inverse transformed_component, filtration_level_condition_bounded_filtration_map]
  exact Had_100.pro_108 ((box_cone_and_is_closed_of_bounded_parameters _).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters _).2) transformed_component

omit [Fintype Γ] [W.IsDense] in
theorem filtration_map_add_left (A A' : characteristic_locus → Γ) (u : W.M.F) :
    filtration_level_condition_bounded_filtration_map (exi_114 (fun ω => A ω + A' ω) A') u = filtration_level_condition_bounded_filtration_map (exi_114 A A') u :=
  filtration_map_eq_of_mutual_observability (fun _ _ e => by simp_all) (fun _ _ e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e; simp_all) u

theorem le_of_rescaled_pair_le (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (hx' : Eqv x') (hy' : EquivariantFiltrationAssignment y')
    (h : Le (exists_rescaled_parameter_bounds x y) (exists_rescaled_parameter_bounds x' y')) : Le x x' := fun A A' hA => by
  obtain ⟨F, hF, i⟩ := exists_independent_subset_rank_bound (Δ × Δ) hA.1
  have u : siegel_uniformization_1 (exi_114 (exi_114 A fun ω => (F ω).1) (exi_114 A' fun ω => (F ω).2)) :=
    uniformization_pair_interchange (uniform_pair_iff.2 ⟨hA, hF, i.symm⟩)
  obtain ⟨v, w, j⟩ := uniform_pair_iff.1 u
  have s := shift v j fun c => c
  have e := congrArg (filtration_level_condition_bounded_filtration_map (exi_114 (fun ω => A ω + A' ω) A')) (h _ _ u)
  simp only [exists_rescaled_parameter_bounds, Prod.fst_add, Prod.snd_add] at e
  rwa [filtration_map_add_pairs hx hy hx' hy' (uniform_pair_iff.2 ⟨s.1, w, s.2⟩), filtration_map_add_left,
    filtration_map_add_pairs hx hy hx' hy' u] at e

end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeWeights

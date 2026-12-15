module
public import P.SpecializationBound_M67548

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialMeasure
open MetricCone Had_100 weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ}

def node_set_condition (nd : Fin k ↪ OnePoint K) (N : Finset (OnePoint K)) : Prop := ∀ v, v ∈ N ↔ v ∈ Set.range nd

def exists_weighted_enumeration (N : Finset (OnePoint K)) : Fin N.card ↪ OnePoint K := N.equivFin.symm.toEmbedding.trans (.subtype _)

omit [Field K] in
theorem finite_selection_spec (N : Finset (OnePoint K)) : node_set_condition (exists_weighted_enumeration N) N := fun v =>
  ⟨fun wed_100 => ⟨N.equivFin ⟨v, wed_100⟩, by simp [exists_weighted_enumeration]⟩, fun ⟨i, hi⟩ => hi ▸ (N.equivFin.symm i).2⟩

variable {nd : Fin k ↪ OnePoint K} {N : Finset (OnePoint K)}

section Sets
omit [Field K]
theorem node_set_condition.pow_mul_mem_of_span_mul_le (h : node_set_condition nd N) (i : Fin k) : nd i ∈ N := (h _).2 ⟨i, rfl⟩

theorem node_set_condition.trace_dual_embedding_orthogonality (h : node_set_condition nd N) (F : OnePoint K → ℝ) : ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  rw [show N = Finset.univ.map nd from Finset.ext fun v => by simp [h v], Finset.sum_map]

theorem node_set_condition.rational_functions_take_values_comp_spec [DecidableEq (OnePoint K)] (h : node_set_condition nd N) (r : OnePoint K ↪ OnePoint K) :
    node_set_condition (nd.trans r) (N.image r) := by
  intro v
  simp [h _]

theorem node_set_condition.exists_embedding_of_subset {k' : ℕ} {eq_zero_of_pairing_vanishes_1 : Fin k' ↪ OnePoint K} {N' : Finset (OnePoint K)} (h : node_set_condition nd N)
    (h' : node_set_condition eq_zero_of_pairing_vanishes_1 N') (sub : N ⊆ N') : ∃ e : Fin k ↪ Fin k', (∀ v, eq_zero_of_pairing_vanishes_1 (e v) = nd v) ∧
      ∀ w ∉ Set.range e, eq_zero_of_pairing_vanishes_1 w ∉ N := by
  have hx : ∀ v, ∃ w, eq_zero_of_pairing_vanishes_1 w = nd v := fun v => (h' (nd v)).1 (sub (h.pow_mul_mem_of_span_mul_le v))
  choose f hf using hx
  refine ⟨⟨f, fun a b hab => nd.injective (by rw [← hf a, ← hf b, hab])⟩, hf, ?_⟩
  intro w hw hN
  obtain ⟨i, hi⟩ := (h _).1 hN
  exact hw ⟨i, eq_zero_of_pairing_vanishes_1.injective ((hf i).trans hi)⟩
end Sets

variable [Infinite K] (h : node_set_condition nd N) (z : OnePoint K → BoundedLieFiltration M) (s : OnePoint K)
include h

theorem node_set_condition.interpolation_data_estimate (R : ℕ) : filtered_interpolant N z R s = interpolate_filtration nd (fun v => z (nd v)) R s := by
  obtain ⟨e, he, hout⟩ := h.exists_embedding_of_subset (finite_selection_spec N) subset_rfl
  refine (fiber_eq_interpolate_filtration (exists_weighted_enumeration N) (fun v => z (exists_weighted_enumeration N v)) R s (projective_filtration_data N z R)
    (fun v => fraction_generator_vanishes (exists_weighted_enumeration N) (fun v => z (exists_weighted_enumeration N v)) R v) fun _ => rfl).trans ?_
  refine interpolate_filtration_congr nd _ R s e he (fun v => by simp only [he]) fun w hw => ?_
  exact absurd ((finite_selection_spec N).pow_mul_mem_of_span_mul_le w) (hout w hw)

theorem node_set_condition.backward_orbit_weight_eq_interpolation (Λ : ThresholdIndexedPath K) : backward_orbit_weight Λ N z s = interpolate_at_node Λ nd (fun v => z (nd v)) s := by
  classical
  funext f
  have key := (h.rational_functions_take_values_comp_spec (one_point_embedding Λ f)).interpolation_data_estimate (fun v => Λ.Q f • z (Λ.up f v)) (Λ.coordinate_derivative_of_simple_root f s) (f * Λ.q ^ f)
  refine congrArg (fun x => (Λ.Q f)⁻¹ • x) (key.trans (congrArg
    (fun y => interpolate_filtration (nd.trans (one_point_embedding Λ f)) y (f * Λ.q ^ f) (Λ.coordinate_derivative_of_simple_root f s)) (funext fun v => ?_)))
  show Λ.Q f • z (Λ.up f (Λ.coordinate_derivative_of_simple_root f (nd v))) = Λ.Q f • z (nd v)
  rw [Λ.up_specialization]

theorem node_set_condition.weighted_filtration_transfer (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    finite_point_modification p N z s = canonical_lie_filtration p nd (fun v => z (nd v)) s := by
  unfold finite_point_modification canonical_lie_filtration
  rw [h.backward_orbit_weight_eq_interpolation z s]

end Ari_102.PrimeLocalAnalysis.PolynomialMeasure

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
  ⟨fun h => ⟨N.equivFin ⟨v, h⟩, by simp [exists_weighted_enumeration]⟩, by rintro ⟨i, rfl⟩; exact (N.equivFin.symm i).2⟩

variable {nd : Fin k ↪ OnePoint K} {N : Finset (OnePoint K)}

section Sets
omit [Field K]
theorem node_set_condition.pow_mul_mem_of_span_mul_le (h : node_set_condition nd N) (i : Fin k) : nd i ∈ N := (h _).2 ⟨i, rfl⟩

theorem node_set_condition.trace_dual_embedding_orthogonality (h : node_set_condition nd N) (F : OnePoint K → ℝ) : ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  have : N = Finset.univ.map nd := Finset.ext fun v => by simpa using h v
  rw [this, Finset.sum_map]

theorem node_set_condition.rational_functions_take_values_comp_spec [DecidableEq (OnePoint K)] (h : node_set_condition nd N) (r : OnePoint K ↪ OnePoint K) :
    node_set_condition (nd.trans r) (N.image r) := fun v => by
  simp only [Finset.mem_image, h _, Set.mem_range, exists_exists_eq_and, Function.Embedding.trans_apply]

theorem node_set_condition.exists_embedding_of_subset {k' : ℕ} {eq_zero_of_pairing_vanishes_1 : Fin k' ↪ OnePoint K} {N' : Finset (OnePoint K)} (h : node_set_condition nd N)
    (h' : node_set_condition eq_zero_of_pairing_vanishes_1 N') (sub : N ⊆ N') : ∃ e : Fin k ↪ Fin k', (∀ v, eq_zero_of_pairing_vanishes_1 (e v) = nd v) ∧
      ∀ w ∉ Set.range e, eq_zero_of_pairing_vanishes_1 w ∉ N := by
  choose e he using fun v => (h' _).1 (sub (h.pow_mul_mem_of_span_mul_le v))
  refine ⟨⟨e, fun v w hvw => nd.injective (by rw [← he, ← he, hvw])⟩, he, fun w hw hN => ?_⟩
  obtain ⟨v, wed_100⟩ := (h _).1 hN
  exact hw ⟨v, eq_zero_of_pairing_vanishes_1.injective ((he v).trans wed_100)⟩
end Sets

variable [Infinite K] (h : node_set_condition nd N) (z : OnePoint K → BoundedLieFiltration M) (s : OnePoint K)
include h

theorem node_set_condition.interpolation_data_estimate (R : ℕ) : filtered_interpolant N z R s = interpolate_filtration nd (fun v => z (nd v)) R s := by
  obtain ⟨e, he, exists_theta_mem_mul_with_smul_identity⟩ := h.exists_embedding_of_subset (finite_selection_spec N) subset_rfl
  exact interpolate_filtration_congr (eq_zero_of_pairing_vanishes_1 := exists_weighted_enumeration N) (y' := fun v => z (exists_weighted_enumeration N v)) _ _ _ _ e he (fun v => by rw [he])
    fun w hw => (exists_theta_mem_mul_with_smul_identity w hw ((finite_selection_spec N).pow_mul_mem_of_span_mul_le w)).elim

theorem node_set_condition.backward_orbit_weight_eq_interpolation (Λ : ThresholdIndexedPath K) : backward_orbit_weight Λ N z s = interpolate_at_node Λ nd (fun v => z (nd v)) s := funext fun f => by
  classical
  have := (h.rational_functions_take_values_comp_spec (one_point_embedding Λ f)).interpolation_data_estimate (fun v => Λ.Q f • z (Λ.up f v)) (Λ.coordinate_derivative_of_simple_root f s) (f * Λ.q ^ f)
  simp only [Function.Embedding.trans_apply, one_point_embedding, Function.Embedding.coeFn_mk, Λ.up_specialization] at this
  exact congrArg ((Λ.Q f)⁻¹ • ·) this

theorem node_set_condition.weighted_filtration_transfer (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    finite_point_modification p N z s = canonical_lie_filtration p nd (fun v => z (nd v)) s := by
  rw [finite_point_modification, h.backward_orbit_weight_eq_interpolation, canonical_lie_filtration]

end Ari_102.PrimeLocalAnalysis.PolynomialMeasure

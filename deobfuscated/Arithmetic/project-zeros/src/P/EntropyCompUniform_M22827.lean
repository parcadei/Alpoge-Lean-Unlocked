module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.ExistsBoundedProjectiveScaling_M83858

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.FiniteFiberFilter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

private theorem entropy_comp_uniform {Γ β : Type} [Fintype Γ] {X : characteristic_locus → Γ} (hX : siegel_uniformization_1 X) (f : Γ → β) :
    H (fun o => f (X o)) = Ari_102.complex_function_condition_2.H f := by
  classical
  unfold Ari_102.PrimeLocalAnalysis.H Ari_102.complex_function_condition_2.H
  have hp : ∀ c, (Ari_102.PrimeLocalAnalysis.thi_100 fun o => f (X o) = c) = Ari_102.complex_function_condition_2.thi_100 fun g => f g = c :=
    fun c => FiniteMeasureModels.uniform_event_pullback_eq hX (fun g => f g = c)
  simp_rw [hp]
  apply finsum_eq_sum_of_support_subset
  intro c hc
  rw [Function.mem_support] at hc
  rw [Finset.mem_coe, Finset.mem_image]
  by_contra h
  apply hc
  have h0 : Ari_102.complex_function_condition_2.thi_100 (fun g : Γ => f g = c) = 0 := by
    unfold Ari_102.complex_function_condition_2.thi_100
    rw [Finset.filter_false_of_mem]
    · simp
    · intro g _ hg
      exact h ⟨g, Finset.mem_univ g, hg⟩
  rw [h0, Real.negMulLog_zero]

private def split_coordinate_equiv {κ m N : ℕ} (E : Finset (Fin κ → Fin (m + 1) → ℤ)) :
    E × (Fin κ → Fin (m + 1) → ZMod N) ≃ EquivariantDomainMap (normalized_weight_forms E) N :=
  Equiv.prodCongr
    ((Equiv.curry (Fin κ) (Fin (m + 1)) ℤ).symm.subtypeEquiv (fun a => by simp [normalized_weight_forms]))
    (Equiv.curry (Fin κ) (Fin (m + 1)) (ZMod N)).symm

private theorem killing_representation_bilinear_form {m : ℕ} (v : Fin 3) (Z : Fin (m + 1) → ℤ) : fiber_transform (faithful_killing_representation v) Z = bilinear_map_mem_of_compatible v Z := by
  fin_cases v
  · rfl
  · rfl
  · funext j
    simp [fiber_transform, bilinear_map_mem_of_compatible, generator_matrix, faithful_killing_representation, Matrix.mulVec, dotProduct]

theorem entropy_identity_product {κ m N : ℕ} [NeZero N] (E : Finset (Fin κ → Fin (m + 1) → ℤ))
    (X : characteristic_locus → EquivariantDomainMap (normalized_weight_forms E) N) (hX : siegel_uniformization_1 X) :
    H X = Ari_102.complex_function_condition_2.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) := by
  rw [show H X = H (fun o => id (X o)) from rfl, entropy_comp_uniform hX,
    ← Ari_102.complex_function_condition_2.entropy_reindex_equiv (split_coordinate_equiv (N := N) E) id]
  exact Ari_102.complex_function_condition_2.entropy_eq_of_same_fibers (fun ω ω' => by simp)

theorem normalized_weight_vector_apply {κ m N : ℕ} [NeZero N] (E : Finset (Fin κ → Fin (m + 1) → ℤ))
    (X : characteristic_locus → EquivariantDomainMap (normalized_weight_forms E) N) (hX : siegel_uniformization_1 X) (v : Fin 3) (i : Fin m) :
    H (fun o => restrict_initial_coordinates (faithful_killing_representation v) (i : ℕ) (domain_weight_vector (normalized_weight_forms E) N (X o))) =
      Ari_102.complex_function_condition_2.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
        fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
          bilinear_map_mem_of_compatible v (lift_residue_array (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) := by
  have key : ∀ (ω : E × (Fin κ → Fin (m + 1) → ZMod N)) (p : Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ (i : ℕ)}),
      restrict_initial_coordinates (faithful_killing_representation v) (i : ℕ) (domain_weight_vector (normalized_weight_forms E) N (split_coordinate_equiv E ω)) p = bilinear_map_mem_of_compatible v (lift_residue_array (N := N) ω.1.1 ω.2 p.1) p.2.1 := by
    intro ω p
    simp only [restrict_initial_coordinates, ← killing_representation_bilinear_form]
    rfl
  rw [entropy_comp_uniform hX (fun g => restrict_initial_coordinates (faithful_killing_representation v) (i : ℕ) (domain_weight_vector (normalized_weight_forms E) N g)),
    ← Ari_102.complex_function_condition_2.entropy_reindex_equiv (split_coordinate_equiv (N := N) E)]
  apply Ari_102.complex_function_condition_2.entropy_eq_of_same_fibers
  intro ω ω'
  constructor
  · intro h
    funext p
    simp only [Function.comp_apply, key]
    have hp : (p.2.1 : ℕ) < (i : ℕ) + 1 := Nat.lt_succ_of_le p.2.2
    have := congrFun (congrFun h p.1) ⟨p.2.1, hp⟩
    simpa using this
  · intro h
    funext k l
    have hl : ((Fin.castLE (Nat.succ_le_succ i.2.le) l : Fin (m + 1)) : ℕ) ≤ (i : ℕ) := by
      simp only [Fin.val_castLE]
      exact Nat.lt_succ_iff.mp l.2
    have := congrFun h (k, ⟨Fin.castLE (Nat.succ_le_succ i.2.le) l, hl⟩)
    simp only [Function.comp_apply, key] at this
    exact this

end ExtendedRiemannHypothesis_1.Filter.FiniteFiberFilter

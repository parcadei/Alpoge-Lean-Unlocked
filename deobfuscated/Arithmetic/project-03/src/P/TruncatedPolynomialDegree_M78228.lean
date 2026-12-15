module
public import P.ConstantHasDegreeZero_M75388
public import P.AevalScaledAlgebraMapOfHomogeneous_M28587

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

theorem rational_polynomial_subalgebra_induction {M : ℕ} {p : polynomial_index_space_1 g → Prop}
    (root : p (algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M))) (rat : ∀ q : ℚ, p (algebraMap ℚ (polynomial_index_space_1 g) q))
    (theta : ∀ c, p (theta_constant M c)) (gradient : ∀ E, p (rank_index_polynomial M E))
    (add : ∀ F G, F ∈ rational_polynomial_subalgebra g M → G ∈ rational_polynomial_subalgebra g M → p F → p G → p (F + G))
    (mul : ∀ F G, F ∈ rational_polynomial_subalgebra g M → G ∈ rational_polynomial_subalgebra g M → p F → p G → p (F * G))
    (jacobian : ∀ F, F ∈ rational_polynomial_subalgebra g M → p F → ∀ (f : Frame g M) (i : polynomial_grid g),
      p (combine_polynomial_indices (Function.update (fun s => theta_constant M (f s)) i F))) :
    ∀ F ∈ rational_polynomial_subalgebra g M, p F := by
  let S : Subalgebra ℚ (polynomial_index_space_1 g) :=
    { carrier := {F | F ∈ rational_polynomial_subalgebra g M ∧ p F}
      mul_mem' := fun {F G} hF hG => ⟨mul_mem hF.1 hG.1, mul F G hF.1 hG.1 hF.2 hG.2⟩
      add_mem' := fun {F G} hF hG => ⟨add_mem hF.1 hG.1, add F G hF.1 hG.1 hF.2 hG.2⟩
      algebraMap_mem' := fun q => ⟨Subalgebra.algebraMap_mem _ q, rat q⟩ }
  have hS : rational_polynomial_subalgebra g M ≤ S := by
    refine sInf_le ⟨⟨residue_character_mem_subalgebra M, root⟩, fun c => ⟨derivation_matrix_mem M c, theta c⟩,
      fun E => ⟨rank_index_mem_subalgebra M E, gradient E⟩, fun F hF f i => ?_⟩
    exact ⟨theta_update_mem_subalgebra hF.1 f i, jacobian F hF.1 hF.2 f i⟩
  exact fun F hF => (hS hF).2

private def finite_period_degree_decomposition (g M : ℕ) (F : polynomial_index_space_1 g) : Prop :=
  ∃ (D : ℕ) (G : ℕ → polynomial_index_space_1 g),
    (∀ d, G d ∈ rational_polynomial_subalgebra g M ∧ period_degree_condition d (G d)) ∧ F = ∑ d ∈ Finset.range D, G d

private theorem finite_bound_of_period_degree {M k : ℕ} {H : polynomial_index_space_1 g} (hH : H ∈ rational_polynomial_subalgebra g M)
    (hk : period_degree_condition k H) : finite_period_degree_decomposition g M H := by
  refine ⟨k + 1, fun j => if j = k then H else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs with hj
    · exact ⟨hH, hj ▸ hk⟩
    · exact ⟨zero_mem _, period_degree_zero j⟩
  · rw [Finset.sum_ite_eq']
    simp

private theorem period_bound_zero (M : ℕ) : finite_period_degree_decomposition g M 0 :=
  finite_bound_of_period_degree (zero_mem _) (period_degree_zero 0)

private theorem sum_range_extend_zero (D E : ℕ) (G : ℕ → polynomial_index_space_1 g) :
    ∑ d ∈ Finset.range (D + E), (if d < D then G d else 0) = ∑ d ∈ Finset.range D, G d := by
  rw [Finset.sum_range_add]
  have h : ∑ x ∈ Finset.range E, (if D + x < D then G (D + x) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [h, add_zero]
  exact Finset.sum_congr rfl fun d hd => by simp [Finset.mem_range.mp hd]

private theorem truncated_polynomial_degree {M D : ℕ} {G : ℕ → polynomial_index_space_1 g}
    (h : ∀ d, G d ∈ rational_polynomial_subalgebra g M ∧ period_degree_condition d (G d)) (d : ℕ) :
    (if d < D then G d else 0) ∈ rational_polynomial_subalgebra g M ∧ period_degree_condition d (if d < D then G d else 0) := by
  split_ifs
  · exact h d
  · exact ⟨zero_mem _, period_degree_zero d⟩

private theorem finite_period_degree_decomposition.add {M : ℕ} {F G : polynomial_index_space_1 g} (hF : finite_period_degree_decomposition g M F) (hG : finite_period_degree_decomposition g M G) :
    finite_period_degree_decomposition g M (F + G) := by
  obtain ⟨D, A, hA, rfl⟩ := hF
  obtain ⟨E, B, hB, rfl⟩ := hG
  refine ⟨D + E, fun d => (if d < D then A d else 0) + (if d < E then B d else 0), fun d => ?_, ?_⟩
  · exact ⟨add_mem (truncated_polynomial_degree hA d).1 (truncated_polynomial_degree hB d).1, (truncated_polynomial_degree hA d).2.add (truncated_polynomial_degree hB d).2⟩
  · rw [Finset.sum_add_distrib, sum_range_extend_zero, add_comm D E, sum_range_extend_zero]

private theorem polynomial_condition_finset_sum {M : ℕ} {ι : Type*} (s : Finset ι) (f : ι → polynomial_index_space_1 g)
    (h : ∀ i ∈ s, finite_period_degree_decomposition g M (f i)) : finite_period_degree_decomposition g M (∑ i ∈ s, f i) :=
  Finset.sum_induction f (finite_period_degree_decomposition g M) (fun _ _ => finite_period_degree_decomposition.add) (period_bound_zero M) h

private theorem combine_update_add (v : polynomial_grid g → polynomial_index_space_1 g) (i : polynomial_grid g)
    (F G : polynomial_index_space_1 g) : combine_polynomial_indices (Function.update v i (F + G)) =
      combine_polynomial_indices (Function.update v i F) + combine_polynomial_indices (Function.update v i G) := by
  have key : ∀ H : polynomial_index_space_1 g, holomorphic_subalgebra.complement_jacobian (Function.update v i H) =
      (Matrix.updateRow (Matrix.of fun s t : polynomial_grid g => holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (v s))
        i (fun t => holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) H)).det := by
    intro H
    unfold holomorphic_subalgebra.complement_jacobian
    congr 1
    ext s t
    rcases eq_or_ne s i with rfl | hs
    · simp
    · simp [Matrix.updateRow_ne hs, Function.update_of_ne hs]
  have height_bihomogeneous_le : (fun t => holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (F + G)) =
      (fun t => holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) F) +
        fun t => holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) G := by
    ext1 t
    simp
  unfold combine_polynomial_indices
  rw [key, key, key, height_bihomogeneous_le, Matrix.det_updateRow_add, mul_add, smul_add]

private theorem combine_update_sum (v : polynomial_grid g → polynomial_index_space_1 g) (i : polynomial_grid g) {ι : Type*}
    (s : Finset ι) (A : ι → polynomial_index_space_1 g) : combine_polynomial_indices (Function.update v i (∑ d ∈ s, A d)) =
      ∑ d ∈ s, combine_polynomial_indices (Function.update v i (A d)) :=
  map_sum (AddMonoidHom.mk' (fun F => combine_polynomial_indices (Function.update v i F))
    (combine_update_add v i)) A s

private theorem period_degree_rat (q : ℚ) : period_degree_condition 0 (algebraMap ℚ (polynomial_index_space_1 g) q) := by
  rw [IsScalarTower.algebraMap_apply ℚ ℂ (polynomial_index_space_1 g)]
  exact constant_has_degree_zero _

theorem finite_level_condition_holds (g M : ℕ) : relative_polynomial_condition_2 g M := by
  intro F hF
  refine rational_polynomial_subalgebra_induction (p := finite_period_degree_decomposition g M)
    (finite_bound_of_period_degree (residue_character_mem_subalgebra M) (constant_has_degree_zero _))
    (fun q => finite_bound_of_period_degree (Subalgebra.algebraMap_mem _ q) (period_degree_rat q))
    (fun c => finite_bound_of_period_degree (derivation_matrix_mem M c) (theta_constant_period_degree M c))
    (fun E => finite_bound_of_period_degree (rank_index_mem_subalgebra M E) (period_degree_of_rank_index_polynomial M E))
    (fun _ _ _ _ hF hG => hF.add hG) ?_ ?_ F hF
  · rintro _ _ _ _ ⟨D, A, hA, rfl⟩ ⟨E, B, hB, rfl⟩
    rw [Finset.sum_mul_sum]
    exact polynomial_condition_finset_sum _ _ fun d _ => polynomial_condition_finset_sum _ _ fun e _ =>
      finite_bound_of_period_degree (mul_mem (hA d).1 (hB e).1) ((hA d).2.mul (hB e).2)
  · rintro _ _ ⟨D, A, hA, rfl⟩ f i
    rw [combine_update_sum]
    refine polynomial_condition_finset_sum _ _ fun d _ => finite_bound_of_period_degree (theta_update_mem_subalgebra (hA d).1 f i)
      (period_degree_combine (d := Function.update (fun _ => 1) i d) fun s => ?_)
    rcases eq_or_ne s i with rfl | hs
    · simpa using (hA d).2
    · simpa [Function.update_of_ne hs] using theta_constant_period_degree M (f s)

def bounded_monomial_span (g M d : ℕ) : Submodule ℂ (polynomial_index_space_1 g) :=
  Submodule.span ℂ {F | F ∈ rational_polynomial_subalgebra g M ∧ period_degree_condition d F}

end w_arith.AbelianHeights_1

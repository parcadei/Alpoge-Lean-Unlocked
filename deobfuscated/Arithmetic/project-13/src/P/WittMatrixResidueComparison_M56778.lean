import P.ModularPrimeCongruenceCondition_M23115
import P.LiftedBasisRowTransform_M24598

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace has_root_mod_prime

variable {p : ℕ} [Fact p.Prime]

theorem injective_of_injective_mod {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective fun v => (N v : ZMod p)) :
    Function.Injective fun v => residue_point_over_closure (N v : ZMod p) := by
  intro v v' h
  refine hN ?_
  have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v') := Option.some_injective _ h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective h'

theorem residue_interpolant_identity {W : PrimeLocalAnalysis.prime_measure_space_2 p} {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective fun v => (N v : ZMod p)) (u z : Fin k → W.M.F)
    (s : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    dist (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) u s) (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) z s) ≤
      ∑ v, dist (u v) (z v) := by
  classical
  have hi := injective_of_injective_mod hN
  refine (PrimeLocalAnalysis.dist_finite_modification_le p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hi.injOn]
  simp only [hi.extend_apply]

theorem witt_matrix_residue_comparison [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n}
    {ξ : local_measure_index W n} {κ : ℝ}
    (hR : SumPullbackCompatibility ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → characteristic_locus → ZMod (p ^ n)) {w w' : Matrix σ A (witt_vector_ring p)} (a : σ × Fin n → ℝ≥0)
    (int_109 : siegel_uniformization_1 (fun ω α => Z α ω))
    (hw : IntegralDifferentialBasis w) (hw' : IntegralDifferentialBasis w') : isi_100 (ξ Z w a) = isi_100 (ξ Z w' a) := by
  have h := hR.gram Z w a a int_109 hw
  have h' := hR.gram Z w' a a int_109 hw'
  rw [ContinuousWeights.pairing_self_eq_norm_sq] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (ContinuousWeights.matrix_norm_nonneg _) (ContinuousWeights.matrix_norm_nonneg _) two_ne_zero).1 h

end has_root_mod_prime

open has_root_mod_prime in
theorem exists_root_mod_prime : has_root_mod_prime := by
  intro p _ _ W n ξ κ ζ hR hE A σ B _ _ _ _ _ Z w a top bot k N u s int_109 hw hinj hI hN hs
  set z : witt_vector_ring p → W.M.F := fun t => ξ Z (paired_row_transform top bot t w) a
  set X := isi_100 (ξ Z w a)
  have hX : 0 ≤ X := ContinuousWeights.matrix_norm_nonneg _
  have hzs : isi_100 (z s) = X :=
    witt_matrix_residue_comparison hR Z a int_109 (NumberFieldPrimeSets.prime_ramification_condition_2.lifted_basis_row_transform hinj s hw) hw
  have hex := hE Z w a top bot k N s int_109 hw hinj hI hN hs
  have hd := residue_interpolant_identity hN u (fun v => z (N v : witt_vector_ring p)) (witt_to_projective_point s)
  have hip := pairing_sub_le_dist_mul_norm (z s) (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) (fun v => z (N v : witt_vector_ring p))
      (witt_to_projective_point s))
    (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) u (witt_to_projective_point s))
  rw [matrix_family_pairing_comm (z s), matrix_family_pairing_comm (z s), hzs, dist_comm] at hip
  have hsum : ∑ v, X * (X - dist (u v) (z (N v : witt_vector_ring p))) = k * X ^ 2 - X * ∑ v,
      dist (u v) (z (N v : witt_vector_ring p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    ring
  change ∑ v, X * (X - dist (u v) (z (N v : witt_vector_ring p))) - weighted_edge_functional κ top bot a ≤ _
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hd hX
  unfold weighted_edge_functional at hex ⊢
  linarith

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace residue_approximation_transfer

theorem independence_character_bound {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ}
    {ζ : IndependentSum W n}
    {ξ : local_measure_index W n} {κ : ℝ} (hR : SumPullbackCompatibility ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A]
        [Fintype σ]
    [DecidableEq σ] {Z : A → characteristic_locus → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 (fun ω α => Z α ω))
    {w w' : Matrix σ A (witt_vector_ring p)}
    (hw : IntegralDifferentialBasis w) (hw' : IntegralDifferentialBasis w') (a : σ × Fin n → ℝ≥0) :
    matrix_family_bilinear_form (ξ Z w' a) (ξ Z w' a) = isi_100 (ξ Z w a) ^ 2 := by
  rw [← pairing_self_eq_norm_sq, hR.gram Z w' a a int_109 hw', hR.gram Z w a a int_109 hw]

theorem frobenius_transport_property {p : ℕ} [Fact p.Prime] (W : PrimeLocalAnalysis.prime_measure_space_2 p) {k : ℕ}
    {N : Fin k → OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)} (hN : Function.Injective N) (u : Fin k → W.M.F)
    (c : weighted_atlas_transform.TranscendentalParameter (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) W.M) (hc : c.transcendental_parameter_condition)
    (s : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    ∑ v, c.estimate_of_single_depth_weight (N v) (u v) - c.coefficient_bound_of_algebraic_independence ≤ matrix_family_bilinear_form (perfect_field_interpolant p N u s) (c.exi_113 s) := by
  classical
  have hle := (PrimeLocalAnalysis.transcendental_submodule_condition p (Finset.univ.image N) (Function.extend N u 0)).le c hc
  rw [weighted_atlas_transform.TranscendentalParameter.PolynomialGrowthFiltration, Finset.sum_image hN.injOn] at hle
  simp only [hN.extend_apply] at hle
  have hlo_133 := weighted_atlas_transform.TranscendentalParameter.bilinear_form_le_specialization c (PrimeLocalAnalysis.linear_relation_space p (Finset.univ.image N) (Function.extend N u 0)) s
  rw [PrimeLocalAnalysis.finite_fiber_map_eq_modification] at hlo_133
  unfold perfect_field_interpolant
  rw [matrix_family_pairing_comm]
  linarith

end residue_approximation_transfer

open residue_approximation_transfer in
theorem transfer_residue_approximation : residue_approximation_transfer := by
  intro p _ _ W n ξ κ ζ hR hW A σ B _ _ _ _ _ Z w a top bot k N s int_109 hw hinj hI hN hs
  obtain ⟨c, hc⟩ := hW Z w a top bot k N s int_109 hw hinj hI hN hs
  have hK : Function.Injective (fun v => residue_point_over_closure (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  have key := frobenius_transport_property W hK (fun v => ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) a) c hc.fin
      (witt_to_projective_point s)
  rw [hc.fib] at key
  have exists_weighted_homogeneous_monic_relation := hc.deg
  simp only [independence_character_bound hR int_109 hw (NumberFieldPrimeSets.prime_ramification_condition_2.lifted_basis_row_transform hinj _ hw), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at exists_weighted_homogeneous_monic_relation
  linarith

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace prime_congruence_condition

theorem injective_sum_elim_of_ne {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

section valuation_tower_compatibility_4

variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}

theorem sum_ite_top_eq {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot))
    (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ eva_108
    have h : top β' ≠ top β := fun h => eva_108 (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp

theorem paired_row_transform_eq_operation (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : witt_vector_ring p)
    (w : Matrix σ A (witt_vector_ring p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    paired_row_transform top bot t w α = witt_row_operation (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [paired_row_transform, witt_row_operation, sum_ite_top_eq hinj β]
    simp
  · simp [paired_row_transform, witt_row_operation, hsep]

theorem row_operation_sub_after_transform (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : witt_vector_ring p)
    (w : Matrix σ A (witt_vector_ring p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    witt_row_operation (top β) (bot β) (t' - u) (paired_row_transform top bot u w) α =
        witt_row_operation (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [paired_row_transform, witt_row_operation, sum_ite_top_eq hinj β]
    simp [hsep]
    ring
  · simp [paired_row_transform, witt_row_operation, hsep]

end valuation_tower_compatibility_4

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n}
  {ξ : local_measure_index W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → characteristic_locus → ZMod (p ^ n)}

theorem lifted_basis_congr (hr : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (S : σ → Prop)
    [DecidablePred S]
    {M M' : Matrix σ A (witt_vector_ring p)} (hM : IntegralDifferentialBasis M) (hM' : IntegralDifferentialBasis M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a int_109 hM hs,
      hr.sub Z M' (Function.Embedding.subtype S) a int_109 hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l

end prime_congruence_condition

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition

end

end

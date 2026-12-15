import P.AffineRelationSystem_M41489
import P.HomogeneousEliminationData_M87227
import P.AlgebraicRelationOfCofiniteSpecializat_M39030
import P.ProjectiveGeneratorsTrdegBound_M25469
import P.CongruentUpToUnitTransfer_M63703
import P.ValuationConditionOfHeights_M37789
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.SubfieldPolynomial
end ValuedPolynomialAlgebra.SubfieldPolynomial
namespace AlgebraicCoordinates.SubfieldPolynomial
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.SubfieldPolynomial
variable [lie_coordinate_transform]
open MvPolynomial Set ArithmeticPolynomials_5 ArithmeticPolynomials_5.B ArithmeticPolynomials_5.B.Z AlgebraicCoordinates.M w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality w_arith.IntegralPolynomialCoordinates
open w_arith.V (FieldValuedPoint)
open Fintype (card)
theorem adjoint_intertwining (k : ℕ) : 2 ^ k ≤ T 1 k := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images

theorem analytic_pullback_of_unit_mul : polynomial_method_condition_1 := fun ι K F _ _ _ _ _ _ g β b P t ⟨τ, κ, _, _, Y, c, index_scale, h⟩ => by
  obtain ⟨μ, R, -, n, r, k⟩ := ArithmeticPolynomials_5.finrank_add_one_of_cyclic_ker ι τ κ F g g Y b c index_scale
  have x : ∀ {j}, Le j (T 0 g) g := .measure_singleton_eq_zero (le_iterate 0 g)
  have l : integrality_degree_bound_2 g g ≤ T 8 g := by
    unfold integrality_degree_bound_2
    exact flat_local_transfer_1 8 0 (.pow (.add (.add x x) .exists_exponential_counting_parameters) (.mul .exists_exponential_counting_parameters (.pow (.add x .exists_exponential_counting_parameters) .exists_exponential_counting_parameters)))
  rw [h, h]
  exact k K β (fun o => n (t.1 μ o)) fun q m => t.2 q (bounded_mv_polynomial_mono (r q m).1 l) (r q m).2

variable {K σ : Type} [Field K] {z : FieldValuedPoint K matrix_index_space}
theorem eigenvalue_valuation_eq_of_integral_left_mul (a : z.A) : z.val a = z.φ a := dif_pos a.2
theorem torsion_valuation_of_unit_order : z.val 0 = 0 := (eigenvalue_valuation_eq_of_integral_left_mul 0).trans (map_zero _)
theorem nz {c : K} (m : c ∈ z.A) (m' : c⁻¹ ∈ z.A) (o : z.val c = 0) : c = 0 := by_contra fun n => by
  have := congrArg z.φ (Subtype.ext (mul_inv_cancel₀ n) : (⟨c, m⟩ : z.A) * ⟨_, m'⟩ = 1)
  rw [map_mul, (eigenvalue_valuation_eq_of_integral_left_mul ⟨c, m⟩).symm.trans o, zero_mul, map_one] at this
  exact zero_ne_one this
theorem aeval_mem_and_val_eq {x : σ → K} {b : σ → matrix_index_space} (v : ∀ i, x i ∈ z.A ∧ z.val (x i) = b i) (P : MvPolynomial σ ℤ) :
    aeval x P ∈ z.A ∧ z.val (aeval x P) = aeval b P := by
  let x' : σ → z.A := fun i => ⟨x i, (v i).1⟩
  have image_mem_of_dual_frames : ((aeval x' P : z.A) : K) = aeval x P := polynomial_intertwine_of_linear z.A.subtype x' P
  rw [← image_mem_of_dual_frames, eigenvalue_valuation_eq_of_integral_left_mul, polynomial_intertwine_of_linear]
  exact ⟨(aeval x' P).2, congrArg (aeval · P) (funext fun i => (eigenvalue_valuation_eq_of_integral_left_mul (x' i)).symm.trans (v i).2)⟩
theorem fg_adjoin_and_is_transcendence_basis (x : σ → K) : ∃ (Ω : Type) (_ : Field Ω) (φ : Ω →+* K) (β : σ → Ω), φ ∘ β = x ∧ Subfield.closure (range β) = ⊤ := by
  let β : σ → Subfield.closure (range x) := fun i => ⟨x i, Subfield.subset_closure ⟨i, rfl⟩⟩
  refine ⟨_, inferInstance, Subfield.subtype _, β, rfl, top_unique fun a _ => ?_⟩
  obtain ⟨a', m, e⟩ := Subfield.closure_le (t := (Subfield.closure (range β)).map (Subfield.subtype _)).2
    (range_subset_iff.2 fun i => ⟨β i, Subfield.subset_closure ⟨i, rfl⟩, rfl⟩) a.2
  exact Subtype.ext e ▸ m
theorem uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2 := by
  intro ι _ b S k G hk hG a e
  classical
  have trace_ad_mul_ad_eq_dot_product := le_iterate 2 k
  have derivation_pairing : 65536 ≤ T 2 k := contains_special_linear_growth 2 k
  choose ρ h_le_7188 r d using fun i => PolynomialElimination_1.congruent_up_to_unit_transfer matrix_index_space S _ (b i) k (fun h => e (exceptional_mono_genus h (exists_alg_hom_of_relations 10))) (a i)
  obtain ⟨K, _, _, x, z, lc, v, s, i⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (x : ι → K) (z : FieldValuedPoint K matrix_index_space), ChartedDeformationData z ∧
      (∀ i, x i ∈ z.A ∧ z.val (x i) = b i) ∧ (∀ i ∉ S, aeval (fun o : Option S => o.elim (x i) fun t : S => x t) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ fun t : S => x t := by
    obtain ⟨K, _, c, x, z, lc, v, s, i⟩ := Z.lift (π := Empty) (Sum.elim b Empty.elim) ρ r d
    exact ⟨K, _, c, x ∘ .inl, z, lc, fun i => v (.inl i), s, i.comp Sum.inl Sum.inl_injective⟩
  have A : ∀ i, Alg_102 (T 2 k) (fun t : S => x t) (x i) := fun i => if m : i ∈ S then exceptional_mono_genus (alg_of_size_generator (fun t : S => x t) ⟨i, m⟩) (by omega) else
    ⟨ρ i, fun o => d i (by simp [o]), bounded_mv_polynomial_mono (h_le_7188 i) (flat_local_transfer_1 1 1 (Le.mul (j := 0) (.measure_singleton_eq_zero (adjoint_intertwining k)) (.measure_singleton_eq_zero (le_iterate 1 k)))), s i m⟩
  have c : card S + card ι ≤ T 2 k := by
    have : card S ≤ card ι := Fintype.card_le_of_injective _ Subtype.val_injective
    omega
  have ty : ∀ R, Bounded_1 G R → aeval b R = 0 → aeval x R = 0 := fun R h_loc_15100 h => by_contra fun n => n (nz (aeval_mem_and_val_eq v R).1
    (quotient_mem_of_not_exceptional lc v (ε := Subtype.val) ⟨i, c.trans hG, fun i => exceptional_mono_genus (A i) hG⟩ (fun h => e (exceptional_mono_genus h (transform_mono (by omega) le_rfl)))
      ⟨1, R, evr_100, h_loc_15100, n, by rw [map_one, mul_inv_cancel₀ n]⟩) ((aeval_mem_and_val_eq v R).2.trans h))
  obtain ⟨Ω, _, φ, β, rfl, top⟩ := fg_adjoin_and_is_transcendence_basis x
  have := φ.charZero
  have tr : ∀ i (P : MvPolynomial _ ℤ), φ (aeval (fun o : Option S => o.elim (β i) fun t : S => β t) P) =
      aeval (fun o : Option S => o.elim ((φ ∘ β) i) fun t : S => (φ ∘ β) t) P := fun i P => (polynomial_intertwine_of_linear φ _ P).trans (by rw [comp_option_elim]; rfl)
  have h_loc_5247 : AlgebraicIndependent ℚ fun t : S => β t := .of_comp φ.toRatAlgHom i
  have h_loc_833 : ∀ i, Alg_102 (T 2 k) (fun t : S => β t) (β i) := fun i => (A i).imp fun H h => ⟨h.1, h.2.1, (map_eq_zero φ).1 ((tr i H).trans h.2.2)⟩
  refine ⟨Ω, inferInstance, this, β, top_unique fun a _ => Subfield.closure_le (t := (IntermediateField.adjoin ℚ (range β)).toSubfield).2
    (IntermediateField.subset_adjoin _ _) (top.ge (Subfield.mem_top a)), ⟨h_loc_5247, c, h_loc_833⟩, fun f h => ?_,
    fun R h_loc_15100 h => (map_eq_zero φ).1 ((polynomial_intertwine_of_linear φ β R).trans (ty R h_loc_15100 h))⟩
  · exact (aeval_mem_and_val_eq v f).2.symm.trans (by rw [← polynomial_intertwine_of_linear, h, map_zero, torsion_valuation_of_unit_order])

end AlgebraicCoordinates.SubfieldPolynomial

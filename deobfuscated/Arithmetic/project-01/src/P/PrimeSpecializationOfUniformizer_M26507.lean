import P.ReductionAndAtlasHypotheses_M18148
import P.SumFiberEqSumSigma_M05034
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces_1 Matrix

namespace ProjectiveVarieties_1
namespace ValuationExtension_5
open SmoothHypersurfaces_1.IntermediateValuations

def derivation_matrix_inverse_valuation_condition (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := ∀ (s N n d a b p : ℕ) (J : Type) [Finite J]
  (τ : Fin p → L) (F : matrix_coordinate_polynomial s N L) (h : J → GL (Fin N) L), 0 < a → 0 < b → 0 < p → AlgebraicIndependent k τ →
  cone_transform_condition n d a b F → (∀ (D : Derivation k L L) Y, derive_matrix_polynomial D F = transform_matrix_polynomial Y F → ∀ a, D (τ a) = 0) →
  (∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → derive_matrix_polynomial D F = 0 ∧ ∀ j i i', D ((h j).val i i') = 0) →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O →
    (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
      (∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
        ∀ i (I : Fin m → Fin p), tendsto_of_flat_valuation_transfer τ i * sum_bilinear_columns_mul_transpose π (fun t => M' (I t)) ∈ O) ∧
    ∀ j, iterated_derivative_bound (N - (n + 1)) d O (matrix_action_on_polynomial (h j).val F) → ∃ (α : Fin p → RelationTerm s N →₀ ℕ) (M M' : Matrix (Fin p) (Fin p) L),
      M' * Mᵀ = 1 ∧ (∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((matrix_action_on_polynomial (h j).val F).coeff (α b))) ∧
        ∀ i (I : Fin m → Fin p), tendsto_of_flat_valuation_transfer τ i * sum_bilinear_columns_mul_transpose π (fun t => M' (I t)) ∈ O

theorem valuation_matrix_of_algebraic_closure (ci : valuation_compatibility_condition) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (inst : Algebra ℚ L) :
    @derivation_matrix_inverse_valuation_condition ℚ L _ _ inst := by
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  intro s N n d a b p J _
  exact ci s N n d a b p L J

theorem valuation_multilinear_expansion {k K L : Type} [Field k] [Field K] [Field L] [Algebra k L] [Algebra K L] {p m : ℕ}
    {O : ValuationSubring L} {Z : Set K} {τ : Fin p → K} {π : (Fin m → Fin p) → L} {ι : Type} [Fintype ι] (z : ι → K)
    (c : Fin p → ι → L) (M M' : Matrix (Fin p) (Fin p) L) (h1 : ∀ i, z i ≠ 0 ∧ z i ∈ Z) (h2 : ∀ b i, c b i ∈ O)
    (h3 : ∀ (D : Derivation k L L) (b : Fin p), ∑ a, M b a * D (algebraMap K L (τ a)) =
      ∑ i, c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))) (h4 : M' * Mᵀ = 1)
    (h5 : ∀ i (I : Fin m → Fin p), algebraMap K L (tendsto_of_flat_valuation_transfer τ i) * sum_bilinear_columns_mul_transpose π (fun t => M' (I t)) ∈ O) : log_derivation_matrix_integrality k O Z τ π :=
  ⟨Fintype.card ι, fun i => z ((Fintype.equivFin ι).symm i), fun b i => c b ((Fintype.equivFin ι).symm i), M, M',
    fun _ => h1 _, fun b _ => h2 b _, fun D b => (h3 D b).trans ((Fintype.equivFin ι).symm.sum_comp
      fun i => c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))).symm, h4, h5⟩

theorem prime_specialization_of_uniformizer (o : ReductionAndAtlasHypotheses) (nd : valuation_extension_condition_100) (k K : Type) [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (ci : derivation_matrix_inverse_valuation_condition k (AlgebraicClosure K)) (s' N n d a' b' : ℕ) (F : matrix_coordinate_polynomial s' N K) (𝒯 : Set (Set K)) (a0 : 0 < a') (exi_122 : 0 < b')
    (graded_generator_bound : cone_transform_condition n d a' b' F) (fin : 𝒯.Finite)
    (mod : ∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → extension_height_condition (N - (n + 1)) d O F) :
    ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (g : GL (Fin N) (AlgebraicClosure K)),
      AlgebraicIndependent k τ ∧ π ≠ 0 ∧
      (∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
        ((matrix_action_on_polynomial g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∧
      ∀ O : ValuationSubring K, Over k O → valuation_subring_expansion_condition k O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π := by
  have exists_subst_hom_preserving_constant := o.matrix_action_on_polynomial s' N
  have sl := o.polynomial_valuation_condition_7
  have local_property_of_uniform_presentations := ((o.finite_field_condition_2 s' N n d a' b' K F).2 _ (algebraMap K (AlgebraicClosure K))).2 graded_generator_bound
  have growth_coordinate_locus := (o.finite_field_condition_2 s' N n d a' b' _ _).1 local_property_of_uniform_presentations
  obtain ⟨p, τ, g1, sublattice_degree_inequalities, ind, s1, hD⟩ := o.base s' N (N - (n + 1)) d k K F growth_coordinate_locus.2.2
  obtain ⟨q, g, hs, hO⟩ := o.dyadic_power_le_rpow s' N (N - (n + 1)) d k K F 𝒯 graded_generator_bound.multiadditive_extension fin mod
  have h_loc_20399 := (growth_coordinate_locus.1 g1).1
  clear growth_coordinate_locus local_property_of_uniform_presentations
  generalize map (algebraMap K (AlgebraicClosure K)) F = ComplexMatrixIdentities at s1 hD hs hO h_loc_20399 ⊢
  have alg : ∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((matrix_action_on_polynomial g1.val ComplexMatrixIdentities).coeff α) := fun α => ((o.smooth_hypersurface_condition_1 k _).1 _ _).2 fun D h => by
    rw [← ((exists_subst_hom_preserving_constant _ (matrix_action_on_polynomial g1.val ComplexMatrixIdentities)).2.2.2.2.2.2.2.2.2 k D).1 α, (hD D).1 fun a => h _ ⟨a, rfl⟩]
    rfl
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, fun _ => 1, g1, ind, fun z => one_ne_zero (congrFun z Fin.elim0), alg, fun O _ =>
      ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0, fun _ a => a.elim0, fun i I => ?_⟩⟩
    have e : tendsto_of_flat_valuation_transfer τ i = 1 := Fin.cases (motive := fun i => tendsto_of_flat_valuation_transfer τ i = 1) rfl (fun a => a.elim0) i
    rw [e, one_mul]
    unfold sum_bilinear_columns_mul_transpose
    exact sum_mem fun _ _ => mul_mem O.one_mem (prod_mem fun t _ => t.elim0)
  have e : ∀ j, matrix_action_on_polynomial (g1⁻¹ * g j).val (matrix_action_on_polynomial g1.val ComplexMatrixIdentities) = matrix_action_on_polynomial (g j).val ComplexMatrixIdentities := fun j => by
    rw [(exists_subst_hom_preserving_constant _ ComplexMatrixIdentities).2.1, ← Units.val_mul, mul_inv_cancel_left]
  obtain ⟨m, π, h_loc_21154, core⟩ := ci s' N n d a' b' p (Fin q) (fun a => algebraMap K _ (τ a)) (matrix_action_on_polynomial g1.val ComplexMatrixIdentities)
    (fun j => g1⁻¹ * g j) a0 exi_122 p0
    (ind.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective) h_loc_20399
    (fun D Y h => (hD D).2 ((sl s' N k _ ⊤ ComplexMatrixIdentities g1 sublattice_degree_inequalities s1 fun _ => ValuationSubring.mem_top _).2.2 D Y h))
    fun D h => ⟨(hD D).1 h, fun j => by
      obtain ⟨I, hI⟩ := hs j
      have t : integral_substitution_with_unit_det k ⊤ (matrix_action_on_polynomial g1.val ComplexMatrixIdentities) (g1⁻¹ * g j) I :=
        ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, by rw [e]; exact hI.2⟩
      exact (sl s' N k _ ⊤ _ _ I t fun _ => ValuationSubring.mem_top _).2.1 D ((hD D).1 h)⟩
  simp only [e, valuation_extension_algebra_map] at core
  obtain ⟨r, f, pair_eq_code_of_equality, hn⟩ := nd k K p m τ π h_loc_21154
  refine ⟨p, r, τ, f, g1, ind, pair_eq_code_of_equality, alg, fun O exists_invariant_of_bounded_degree => hn O _ ?_⟩
  rintro O' rfl
  have h_loc_9410 : Over k O' := fun a => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
    exact exists_invariant_of_bounded_degree a
  obtain ⟨⟨y, M, M', v1, v2, v3⟩, c2⟩ := core O' h_loc_9410
  by_cases hT : ∃ T ∈ 𝒯, T ⊆ O'.comap (algebraMap K (AlgebraicClosure K))
  · obtain ⟨j, good, q', z, hz, hc⟩ := hO O' h_loc_9410 hT
    obtain ⟨α, M₁, M₂, tez_100, twm_100, analytic_tensor_entry⟩ := c2 j good
    choose c c1 curve_point_vanishing_of_fiber_hypotheses using hc
    refine valuation_multilinear_expansion z (fun b => c (α b)) M₁ M₂ (fun l => ⟨fun z0 => ?_, fun _ => hz l⟩) (fun b => c1 (α b))
      (fun D b => (twm_100 D b).trans (curve_point_vanishing_of_fiber_hypotheses (α b) D)) tez_100 analytic_tensor_entry
    have h := hz l
    rw [z0, map_zero] at h
    exact zero_ne_one h
  · choose q' z c c1 curve_point_vanishing_of_fiber_hypotheses using fun b => o.hypersurface_valuation_condition_2 k K O' (y b) h_loc_9410
    refine valuation_multilinear_expansion (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M M'
      (fun x => ⟨(c1 x.1 x.2).1, fun h => absurd h hT⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (curve_point_vanishing_of_fiber_hypotheses b D)).trans (sum_fiber_eq_sum_sigma c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1 v3
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O'.zero_mem

theorem rational_algebra_structure_congr {L : Type} [Field L] (i i' : Algebra ℚ L) (S : Set L) (x : L)
    (h : letI := i; IsAlgebraic (IntermediateField.adjoin ℚ S) x) :
    letI := i'; IsAlgebraic (IntermediateField.adjoin ℚ S) x := by
  obtain rfl : i = i' := Subsingleton.elim _ _
  exact h

end ValuationExtension_5

theorem intermediate_valuation_of_matrix_and_field : ReductionAndAtlasHypotheses → valuation_compatibility_condition → valuation_extension_condition_100 → local_expansion_over_valuation_subrings := by
  intro o ci nd s N n d a b K _ _ F 𝒯 a0 exi_122 graded_generator_bound fin mod
  obtain ⟨p, m, τ, π, g, h1, h2, h3, h4⟩ := ValuationExtension_5.prime_specialization_of_uniformizer o nd ℚ K (ValuationExtension_5.valuation_matrix_of_algebraic_closure ci _ _) s N n d a b F 𝒯 a0 exi_122 graded_generator_bound fin mod
  exact ⟨p, m, τ, π, g, h1, h2, fun α => ValuationExtension_5.rational_algebra_structure_congr _ _ _ _ (h3 α), h4⟩

end ProjectiveVarieties_1

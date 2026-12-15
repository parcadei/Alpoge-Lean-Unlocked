import P.DerivationEmbeddingInvariance_M42459
import P.ContDiffClmApplyOfContDiff_M80173
import P.LocalizedIndicatorWeightSubEq_M09232
import P.ExistsLatticeReprOfMem_M83603
import P.TrdegOfIndependentCoordinatePolynomial_M73764
import P.IsTranscendenceBasisSumElim_M53942
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P.SchemeDifferential
open Matrix
open DualLieFrames.T (PeriodPairCorrespondence LocalProjectiveCoordinates ThetaTransformationLaw ProjectiveLatticeEmbedding weighted_product_bound BranchedFiberData)
open ComplexArithmetic.K (Adj_101 V eve_101 sym)

theorem exists_finite_projective_embedding {g : ℕ} {ι : Type} [Fintype ι] {Λ : AddSubgroup (Fin g → ℂ)} {X : (Fin g → ℂ) → ι → ℂ} (h : ProjectiveLatticeEmbedding (RingHom.id ℂ) Λ X) :
    ∃ (n : ℕ) (f : (Fin g → ℂ) → Fin n → ℂ), ProjectiveLatticeEmbedding (RingHom.id ℂ) Λ f := by
  obtain ⟨h1, h2, h3⟩ := differentiable_reindexing (Fintype.equivFin ι).symm h.diff
  exact ⟨_, fun z => X z ∘ (Fintype.equivFin ι).symm, h1, fun z e => h.ne z ((h2 (X z) 0).1 e),
    fun z w => (exists_congr fun c => h2 (X z) (c • X w)).trans (h.inj z w),
    fun z t c e => h.scalar_eq_zero_of_tangent_relation z t c ((h2 _ (c • X z)).1 ((h3 z t).symm.trans e)), h.exists_finite_valuation_cover_2,
    fun z _ _ _ => ⟨1, X z ∘ (Fintype.equivFin ι).symm, (one_smul ℂ (X z ∘ (Fintype.equivFin ι).symm)).symm⟩⟩

theorem tor (exists_residue_matrix_witness : CanonicalHeights_1.even_theta_relations_condition_2) {g m : ℕ} {T : Type} [AddGroup T] (u : (Fin g → ℂ) →+ T) (k : PeriodPairCorrespondence u.ker) (mem : T → Fin m → Prop) (val : T → Fin m → Fin m → ℂ)
    (h0 : ∀ P, ∃ j, mem P j) (h1 : ∀ P j, mem P j → val P j j = 1) (h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i)
    (h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k) (h4 : ∀ P Q j, mem P j → mem Q j → (∀ i, val P j i = val Q j i) → P = Q)
    (h5 : ∀ j i, IsOpen {z | mem (u z) j} ∧ DifferentiableOn ℂ (fun z => val (u z) j i) {z | mem (u z) j}) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (n : ℕ) (j : V (Fin g) →+ T) (Λ : AddSubgroup (Fin g → ℂ)) (H : Matrix (Fin g) (Fin g) ℂ) (ϑ : (Fin g → ℂ) → Fin m → ℂ),
      Adj_101 Ω ∧ N.det ≠ 0 ∧ n ≠ 0 ∧ (∀ a, j a = u (N *ᵥ eve_101 Ω a)) ∧ j.ker ≤ BranchedFiberData g ∧ (∀ l ∈ BranchedFiberData g, j (n • l) = 0) ∧ (∀ z, z ∈ Λ ↔ u (N *ᵥ z) = 0) ∧ PeriodPairCorrespondence Λ ∧
      (∃ (n : ℕ) (Λ' : AddSubgroup (Fin g → ℂ)) (f : (Fin g → ℂ) → Fin n → ℂ), Λ ≤ Λ' ∧ ProjectiveLatticeEmbedding (RingHom.id ℂ) Λ' f) ∧ ThetaTransformationLaw Λ H ϑ ∧
      (∀ a b, (weighted_product_bound H (eve_101 Ω a) (eve_101 Ω b)).im = sym a b) ∧ (∀ z, ϑ z ≠ 0) ∧ (∀ z w (κ : ℂ), ϑ z = κ • ϑ w → z - w ∈ Λ) ∧
      ∀ z i, mem (u (N *ᵥ z)) i → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • val (u (N *ᵥ z)) i := by
  have matrix_reduction_of_auxiliary_bounds : LocalProjectiveCoordinates u.ker fun (W : Set (Fin g → ℂ)) (q : (Fin g → ℂ) → Fin m → ℂ) => ∃ j, W = {z | mem (u z) j} ∧ q = fun z => val (u z) j := by
    refine ⟨fun x => ?_, ?_, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := h0 (u x)
      exact ⟨{z | mem (u z) j}, fun z => val (u z) j, hj, j, rfl, rfl⟩
    · rintro _ _ ⟨j, rfl, rfl⟩
      exact ⟨(h5 j j).1, differentiableOn_pi.2 fun i => (h5 j i).2, shear_residue_pair (j := j) (h5 j j).1 fun z hz => h1 (u z) j hz⟩
    · rintro _ _ _ _ ⟨j, rfl, rfl⟩ ⟨j', rfl, rfl⟩
      exact ⟨fun z => val (u z) j' j, (h5 j' j).2.mono Set.inter_subset_right, fun z hz => funext fun i => h3 (u z) j j' i hz.1 hz.2⟩
    · rintro l hl _ _ ⟨j, rfl, rfl⟩
      have e : ∀ z, u (z + l) = u z := fun z => by rw [map_add, show u l = 0 from hl, add_zero]
      exact ⟨j, Set.ext fun z => iff_of_eq (congrArg (mem · j) (e z)), funext fun z => congrArg (val · j) (e z)⟩
  obtain ⟨H, ϑ, aeval_mem_span_of_quotient_span, theta_pos_1⟩ := matrix_reduction_of_auxiliary_bounds.exists_aeval_compatible_specialization k
  have t1 : ∀ z i, mem (u z) i → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • val (u z) i := fun z i p => theta_pos_1 _ _ ⟨i, rfl, rfl⟩ z p
  have t2 : ∀ z, ϑ z ≠ 0 := fun z e => by
    obtain ⟨j, hj⟩ := h0 (u z)
    obtain ⟨κ, n, p⟩ := t1 z j hj
    have e1 : κ * val (u z) j j = 0 := congrFun (p.symm.trans e) j
    rw [h1 _ j hj, mul_one] at e1
    exact n e1
  have matrix_submodule_bound_combined : ∀ z w (κ : ℂ), ϑ z = κ • ϑ w → u z = u w := fun z w κ e => by
    obtain ⟨i, hi⟩ := h0 (u z)
    obtain ⟨j, hj⟩ := h0 (u w)
    obtain ⟨a, ha, p⟩ := t1 z i hi
    obtain ⟨b, -, q⟩ := t1 w j hj
    rw [p, q] at e
    exact exists_bounded_integral_realization mem val h1 h2 h3 h4 hi hj ha e
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := aeval_mem_span_of_quotient_span.localized_indicator_weight_sub_eq k fun e => t2 0 (congrFun e 0)
  obtain ⟨Ω, N, n, sg, dt, n0, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_residue_matrix_witness g u.ker H k (deriv_eval_eq_sum_linear_coeff_mul_deriv u.ker k.1 p1 fun v wed_100 =>
    (matrix_submodule_bound_combined v 0 1 (by rw [one_smul, ← projection_eq_of_bracket_eq_zero v wed_100 0, zero_add])).trans (map_zero u)) p2
  obtain ⟨P, hP⟩ := sg.exists_continuous_linear_equiv_uniformization
  obtain ⟨j, Λ, hj, hΛ⟩ := hom u N P
  rw [hP] at hj
  obtain ⟨Λ', l1, exists_square_decomposition_of_quartic⟩ := DualLieFrames.T.projective_lattice_embedding_weierstrass sg
  obtain ⟨n', f, exi_119⟩ := exists_finite_projective_embedding exists_square_decomposition_of_quartic
  have e : ∀ z y, weighted_product_bound (Nᴴ * H * N) z y = weighted_product_bound H (N *ᵥ z) (N *ᵥ y) := exists_homogeneous_of_bounded_polynomial H N
  refine ⟨Ω, N, n, j, Λ, Nᴴ * H * N, fun z => ϑ (N *ᵥ z), sg, dt, n0, hj, fun a ha => f1 a ((hj a).symm.trans ha), fun l hl => (hj _).trans (f2 l hl), hΛ,
    exists_kernel_vector_or_bounded_multiplier dt u.ker Λ hΛ k, ⟨n', Λ', f, fun z hz => ?_, exi_119⟩, ⟨isHermitian_conjTranspose_mul_mul N aeval_mem_span_of_quotient_span.norm_pairing_le_of_orthogonal, abs_val_form_le N aeval_mem_span_of_quotient_span.diff, fun l hl => ?_⟩,
    fun a b => by rw [e, map_ring_bifiltration_exp_mul_exp], fun z => t2 _, fun z w κ q => (hΛ _).2 ?_, fun z i => t1 _ i⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP] at hz ⊢
    exact (l1 a).2 (f1 a ((hΛ _).1 hz))
  · obtain ⟨χ, c1, c2⟩ := aeval_mem_span_of_quotient_span.eve_101 (N *ᵥ l) ((hΛ l).1 hl)
    refine ⟨χ, c1, fun z => ?_⟩
    rw [e, e]
    exact (congrArg ϑ (mulVec_add N z l)).trans (c2 _)
  · rw [mulVec_sub, map_sub, matrix_submodule_bound_combined _ _ κ q, sub_self]

end CanonicalHeights_1.P.SchemeDifferential

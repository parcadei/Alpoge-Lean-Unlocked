import P.ScaledBallMeanLeIntegral_M52004
import P.SkewPairingOfTendsto_M62452
import P.BranchedFiberData_M63081
import P.PrimeQuotientSubstitutionRelations_M39144
import P.DistLeOfRareResidueError_M44587

namespace DualLieFrames.T

open CategoryTheory AlgebraicGeometry Matrix int_106 ComplexArithmetic.K is_dependent_over_set Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : Equ_100} {e : Alg_100 →+* ℂ} {B : Abe_100 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ PairedCoreHypotheses.WittCoordinateLift B (e.comp (algebraMap M Alg_100))} {σ : RingAut ℂ}

theorem mem_lattice_iff_exists_embedding {x : V (Fin g)} : x ∈ BranchedFiberData g ↔ ∃ l, x = exists_kernel_vector_or_bounded_multiplier l := by
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => AddSubgroup.subset_closure ⟨l, h.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => exact h.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [exists_kernel_vector_or_bounded_multiplier]⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨m, rfl⟩ := b
    exact ⟨l + m, by ext <;> simp [exists_kernel_vector_or_bounded_multiplier]⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [exists_kernel_vector_or_bounded_multiplier]⟩

def index_to_vector (g : ℕ) : auxiliary_index_type (Fin g) →+ V (Fin g) := AddMonoidHom.mk' chain_of_injective_reindexing fun a b => by ext <;> simp [chain_of_injective_reindexing]

theorem mem_branched_fiber_iff {n : ℕ} {a : auxiliary_index_type (Fin g)} : n • chain_of_injective_reindexing a ∈ BranchedFiberData g ↔ n • a ∈ NondegenerateAdjointRepresentation _ := by
  rw [IntegralPolynomials_4.mem_adjoint_representation_iff, ← mem_lattice_iff_exists_embedding]
  exact iff_of_eq (congrArg _ (map_nsmul (index_to_vector g) n a).symm)

theorem mem_branched_fiber_iff_1 {a : auxiliary_index_type (Fin g)} : chain_of_injective_reindexing a ∈ BranchedFiberData g ↔ a ∈ NondegenerateAdjointRepresentation _ := by simpa using mem_branched_fiber_iff (n := 1)

theorem exists_preimage_of_multiple_mem {n : ℕ} (hn : n ≠ 0) {x : V (Fin g)} (h : n • x ∈ BranchedFiberData g) : ∃ a, chain_of_injective_reindexing a = x := by
  obtain ⟨l, hl⟩ := mem_lattice_iff_exists_embedding.1 h
  exact IntegralPolynomials_4.exists_preimage_of_is_rat ⟨n, l, hn, by rw [Nat.cast_smul_eq_nsmul, hl]⟩

theorem exists_compatible_representation_maps {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : ∀ l ∈ BranchedFiberData g, U l ∈ BranchedFiberData g) :
    ∃ U' : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g), (∀ a, chain_of_injective_reindexing (U' a) = U (chain_of_injective_reindexing a)) ∧ ∀ l ∈ NondegenerateAdjointRepresentation _, U' l ∈ NondegenerateAdjointRepresentation _ := by
  choose f hf using fun a : auxiliary_index_type (Fin g) => show ∃ b, index_to_vector g b = U (index_to_vector g a) by
    obtain ⟨m, m0, hm⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    exact exists_preimage_of_multiple_mem m0 (map_nsmul U m _ ▸ h _ (mem_branched_fiber_iff.2 hm))
  refine ⟨(AddMonoidHom.mk' f fun a b => IntegralPolynomials_4.chain_reindex_injective (show index_to_vector g _ = index_to_vector g _ by
    simp only [map_add, hf])).toRatLinearMap, hf, fun l hl => mem_branched_fiber_iff_1.1 ?_⟩
  exact (congrArg (· ∈ BranchedFiberData g) (hf l)).mpr (h _ (mem_branched_fiber_iff_1.2 hl))

open IntegralPolynomials_4 in
theorem norm_identity_of_congruent_action (h : Adj_101 Ω) {n : ℕ} (hn : n ≠ 0) {U : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g)}
    (hU : ∀ a, (2 * n ^ 2) • a ∈ NondegenerateAdjointRepresentation _ → U a - a ∈ NondegenerateAdjointRepresentation _) {a : auxiliary_index_type (Fin g)} (ha : n • a ∈ NondegenerateAdjointRepresentation _) :
    EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (U a)) = EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a) := by
  have n0 : ((2 * n : ℕ) : ℚ) ≠ 0 := by positivity
  obtain ⟨b, rfl⟩ : ∃ b, a = (2 * n) • b := ⟨((2 * n : ℕ) : ℚ)⁻¹ • a, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ n0]⟩
  have hμ := hU b (by rwa [smul_smul, show n * (2 * n) = 2 * n ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := adjoint_pairings_integral ha hμ
  have := (automorphic_norm_of_orbit_approximation h one_ne_zero).eve_101 ((2 * n) • b) _ (nsmul_mem hμ (2 * n))
  rw [smul_sub, add_sub_cancel, ← smul_sub, ← map_nsmul] at this
  rw [this]
  generalize (2 * n) • b = a at e1
  generalize U b - b = l at e1 e2
  have : ((2 * n) • l).1 ⬝ᵥ ((2 * n) • l).2 + auxiliary_polynomial_substitution_1 a ((2 * n) • l) = 2 * (2 * n ^ 2 * t + s) := by
    rw [← e1, ← e2]
    simp only [auxiliary_polynomial_substitution_1, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [this, AdjointGeneratingTriple.ex_eq_of_sub_even (t := 0) (2 * n ^ 2 * t + s) (by push_cast; ring), AdjointGeneratingTriple.ex_zero_2, one_mul]

end DualLieFrames.T

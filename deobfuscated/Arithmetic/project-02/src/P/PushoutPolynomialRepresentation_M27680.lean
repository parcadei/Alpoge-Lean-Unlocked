module
public import P.FramePoleHypothesesHold_M87857
public import P.LinearIndependentPowersOfTranscendenta_M49385
public import P.FiniteBivariatePolynomialsOfBoundedHei_M02102
public import P.IrreducibleDvdOfCommonZero_M12194
public import P.NonemptyAlgEquivOfAevalKer_M14703

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open NumberField IsDedekindDomain IntermediateField Module

def integral_lattice_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))), 2 ≤ g →
    ∃ T : Finset (MvPolynomial (Fin 2) F),
      ∀ (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L] [Algebra (AlgebraicClosure F) L]
        [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L],
        Algebra.IsPushout F K (AlgebraicClosure F) L → has_bounded_polynomial_representation.V.Mie_100 (AlgebraicClosure F) L →
        has_bounded_polynomial_representation.V.prime_matrix_condition_of_siegel_geometry (AlgebraicClosure F) L = g → (∀ l ∉ S, prime_field_compatibility K (AlgebraicClosure F) L l) →
          ∃ G ∈ T, Irreducible G ∧ Nonempty (K ≃ₐ[F] FractionRing (MvPolynomial (Fin 2) F ⧸ Ideal.span {G}))

theorem pushout_polynomial_representation {F K k L σ : Type} [Field F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L]
    [IsScalarTower F k L] [Algebra.IsPushout F K k L] [has_bounded_polynomial_representation.V.Mie_100 k L] {z : σ → K}
    (hz : adjoin F (Set.range z) = ⊤) : ∃ i, Transcendental F (z i) := by
  by_contra! h
  have htop := adjoin_image_eq_top k L hz
  have hle : adjoin k (algebraMap K L '' Set.range z) ≤ algebraicClosure k L := by
    rw [adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact mem_algebraicClosure_iff.mpr
      (((not_not.mp (h i)).algebraMap (A := L)).tower_top k)
  obtain ⟨t, ht, -⟩ := has_bounded_polynomial_representation.V.Mie_100.ex (k := k) (F := L)
  have hmem : t ∈ algebraicClosure k L := hle (htop ▸ mem_top)
  exact ht (mem_algebraicClosure_iff.mp hmem)

theorem height_one_of_dedekind_bound (h : effective_shafarevich_condition) : integral_lattice_condition := by
  intro F _ _ g S hg
  obtain ⟨A, hA⟩ := h g (finrank ℚ F) hg
  refine ⟨(finite_bivariate_polynomials_of_bounded_height F (8 * g - 8) (A * prime_set_weight F S)).toFinset, ?_⟩
  intro K L _ _ _ _ _ _ _ _ hp hf hgen hS
  obtain ⟨z, G, hz, hG, h0, hd, hh⟩ := hA F rfl K L hp hf hgen S hS
  refine ⟨G, (Set.Finite.mem_toFinset _).2 ⟨hd, hh⟩, hG, nonempty_alg_equiv_of_aeval_ker hz ?_⟩
  exact ker_aeval_of_irreducible_relation
    (pushout_polynomial_representation (k := AlgebraicClosure F) (L := L) hz) hG h0

theorem height_one_of_polynomial_bound (h : padic_number_field_polynomial_condition) : integral_lattice_condition :=
  height_one_of_dedekind_bound (dedekind_of_polynomial_bound_1 h)

end w_arith.scalar_extension_condition_1

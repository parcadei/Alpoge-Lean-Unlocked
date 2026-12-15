import P.FinitePolynomialSystemEstimate_M74569

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private def mixed_space_linear_map (x : mixedSpace F) (ε : ℝ) :
    mixedSpace F × mixedSpace F →ₗ[ℝ] complex_field_data F where
  toFun q := WithLp.toLp 2 ((euclidean.toMixed F).symm (ε • q.1),
    (euclidean.toMixed F).symm (ε⁻¹ • (q.2 + x * q.1)))
  map_add' q r := by
    rw [← WithLp.toLp_add]
    congr 1
    ext1
    · simp [smul_add]
    · simp only [Prod.fst_add, Prod.snd_add, mul_add, smul_add, map_add]
      abel
  map_smul' c q := by
    rw [← WithLp.toLp_smul]
    congr 1
    ext1
    · simp [smul_comm c ε]
    · simp [smul_add, smul_comm c ε⁻¹]

private theorem mixed_space_map_injective (x : mixedSpace F) {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective (mixed_space_linear_map x ε) := by
  intro q r h
  have h' := congrArg WithLp.ofLp h
  simp only [mixed_space_linear_map, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Prod.mk.injEq,
    EmbeddingLike.apply_eq_iff_eq] at h'
  obtain ⟨h1, h2⟩ := h'
  have h_loc_21736 : q.1 = r.1 := smul_right_injective _ hε h1
  have h2' : q.2 + x * q.1 = r.2 + x * r.1 := smul_right_injective _ (inv_ne_zero hε) h2
  rw [h_loc_21736] at h2'
  exact Prod.ext h_loc_21736 (add_right_cancel h2')

private theorem mem_span_iff_exists_preimage {N M : Type*} [AddCommGroup N] [AddCommGroup M] {ι : Type*}
    (v : Basis ι ℤ N) (Ψ : N →+ M) (z : M) :
    z ∈ Submodule.span ℤ (Set.range fun i => Ψ (v i)) ↔ ∃ p, Ψ p = z := by
  have h : (Set.range fun i => Ψ (v i)) = Ψ.toIntLinearMap '' Set.range v := by
    rw [← Set.range_comp]
    rfl
  rw [h, ← Submodule.map_span, v.span_eq, Submodule.map_top, LinearMap.mem_range]
  rfl

private def integer_pair_embedding : 𝓞 F × 𝓞 F →+ F × F :=
  AddMonoidHom.prodMap (algebraMap (𝓞 F) F).toAddMonoidHom (algebraMap (𝓞 F) F).toAddMonoidHom

theorem linear_independent_of_coordinates (x : mixedSpace F) {ε : ℝ} (hε : ε ≠ 0) {ι : Type}
    (v : Basis ι ℤ (𝓞 F × 𝓞 F)) :
    LinearIndependent ℝ fun i => finite_polynomial_system_estimate F x ε (((v i).1 : F), ((v i).2 : F)) := by
  have : Finite ι := Module.Finite.finite_basis v
  have : Fintype ι := Fintype.ofFinite ι
  let Φ : 𝓞 F × 𝓞 F →+ mixedSpace F × mixedSpace F :=
    AddMonoidHom.prodMap (mixedEmbedding F).toAddMonoidHom
        (mixedEmbedding F).toAddMonoidHom |>.comp integer_pair_embedding
  have hw : LinearIndependent ℝ fun i => Φ (v i) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
    · have int_109 : ∀ p, Φ p ∈ Submodule.span ℝ (Set.range fun i => Φ (v i)) := fun p =>
        Submodule.span_le_restrictScalars ℤ ℝ _ ((mem_span_iff_exists_preimage v Φ _).mpr ⟨p, rfl⟩)
      let B := (latticeBasis F).prod (latticeBasis F)
      rw [← B.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rcases j with j | j
      · have hj : B (Sum.inl j) = Φ (RingOfIntegers.basis F j, 0) := by
          simp [B, Φ, integer_pair_embedding, integralBasis_apply]
        rw [hj]
        exact int_109 _
      · have hj : B (Sum.inr j) = Φ (0, RingOfIntegers.basis F j) := by
          simp [B, Φ, integer_pair_embedding, integralBasis_apply]
        rw [hj]
        exact int_109 _
    · rw [← Module.finrank_eq_card_basis v, Module.finrank_prod, Module.finrank_prod,
        RingOfIntegers.rank, mixedEmbedding.finrank]
  exact hw.map' (mixed_space_linear_map x ε) (LinearMap.ker_eq_bot.mpr (mixed_space_map_injective x hε))

theorem exists_integral_pair_iff (x : mixedSpace F) (ε : ℝ) {ι : Type} (v : Basis ι ℤ (𝓞 F × 𝓞 F))
    (z : complex_field_data F) :
    z ∈ Submodule.span ℤ (Set.range fun i => finite_polynomial_system_estimate F x ε (((v i).1 : F), ((v i).2 : F))) ↔
      ∃ p : 𝓞 F × 𝓞 F, finite_polynomial_system_estimate F x ε ((p.1 : F), (p.2 : F)) = z :=
  mem_span_iff_exists_preimage v ((finite_polynomial_system_estimate F x ε).comp integer_pair_embedding) z

end w_arith.AllDegreesForm_1

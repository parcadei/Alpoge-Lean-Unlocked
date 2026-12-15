import P.ExistsBoundedNonzeroPolynomial_M56930
import P.ExistsUniformThetaExtension_M12506
import P.MemPeriodRelationIdealIff_M63178

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1 NumberField Module MvPolynomial IntermediateField

variable {g M : ℕ}

private theorem sized_polynomial_coordinate_bound {L R : Type} [Field L] [CommRing R] [Algebra L R] (I : Ideal R) [I.IsPrime] :
    ∃ (K : Type) (_ : Field K) (_ : Algebra L K) (π : R →ₐ[L] K), ∀ G, π G = 0 ↔ G ∈ I :=
  ⟨FractionRing (R ⧸ I), inferInstance, inferInstance, (IsScalarTower.toAlgHom L (R ⧸ I) _).comp (Ideal.Quotient.mkₐ L I),
    fun _ => (FaithfulSMul.algebraMap_eq_zero_iff (R ⧸ I) _).trans Ideal.Quotient.eq_zero_iff_mem⟩

theorem theta_coordinate_field_extension (hM : 0 < M) (hL : matrix_dimension_bound_1 g ≤ M) (h₄ : 4 ∣ M) : ∃ δ : ℕ,
    ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel_1 Ω → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
      (y : Der_100 g M → L), embedded_coordinate_condition i (theta_value_at_level M Ω) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F), period_evaluation_compatible L i Ω M F ρ →
      ∀ (L'' : Type) [Field L''] [Algebra L L''] (K'' : Type) [Field K''] [Algebra L'' K'']
        [Algebra (evaluation_field hM ρ) K''] [Algebra L K''] [IsScalarTower L L'' K'']
        [IsScalarTower L (evaluation_field hM ρ) K''] (a : Fin (g + 1) → Der_100 g M → L'')
        (u : Fin (g + 1) → K''), (∀ j, u j = ∑ c, algebraMap L'' K'' (a j c) *
          algebraMap (evaluation_field hM ρ) K'' ⟨_, subset_adjoin _ _ ⟨c, rfl⟩⟩) →
        adjoin L'' (Set.range (algebraMap (evaluation_field hM ρ) K'')) = ⊤ →
        AlgebraicIndependent L'' (fun j : Fin g => u j.succ / u 0) →
        FiniteDimensional (adjoin L'' (Set.range fun j : Fin g => u j.succ / u 0)) K'' ∧
          finrank (adjoin L'' (Set.range fun j : Fin g => u j.succ / u 0)) K'' ≤ δ := by
  obtain ⟨t, ht⟩ : ∃ t, t = ((g + 1) * M ^ 2) ^ g := ⟨_, rfl⟩
  have hk : (g + 1) * t ≠ 0 := by rw [ht]; positivity
  obtain ⟨m, hm⟩ := exists_uniform_theta_extension hL h₄ hk
  refine ⟨m * t ^ Fintype.card (Der_100 g M),
    fun Ω h_mem_2487 L _ _ i y hy F _ _ ρ hρ L'' _ _ K'' _ _ _ _ _ _ a u hu top free => ?_⟩
  obtain ⟨L', _, _, _, z, rfl, rfl, d⟩ := hm Ω h_mem_2487 L i y hy
  have := period_relation_ideal_prime_1 (M := M) z.i h_mem_2487
  obtain ⟨K', _, _, π, ker⟩ := sized_polynomial_coordinate_bound (L := L') (period_relation_ideal L' z.i z.Ω M)
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := .of_algebraMap_eq' rfl
  let o : Der_100 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨φ, hφ⟩ := exists_adjoin_map_of_ker_eq ρ ((π.restrictScalars L).comp (mapAlgHom (Algebra.ofId L L')))
    (hρ.trans (Ideal.ext fun G => by
      rw [RingHom.mem_ker (f := AlgHom.comp _ _), AlgHom.comp_apply, AlgHom.restrictScalars_apply, ker,
        period_relation_ideal, period_relation_ideal, RingHom.mem_ker, RingHom.mem_ker, coe_eval₂Hom, coe_eval₂Hom,
        mapAlgHom_apply, eval₂_map]
      rfl)) o
  have ρ₀ : ρ (X o) ≠ 0 := fun e => variable_not_mem_period_relation_ideal _ h_mem_2487 o (hρ.le e)
  have π₀ : π (X o) ≠ 0 := mt (ker _).1 (variable_not_mem_period_relation_ideal _ h_mem_2487 o)
  let _ : Algebra (evaluation_field hM ρ) K' := φ.toAlgebra
  have : IsScalarTower L (evaluation_field hM ρ) K' := .of_algebraMap_eq fun c => (φ.commutes c).symm
  refine (finite_extension_tower_bound (L := L) (L' := L') (K' := K') (t := t) (o := o)
    (x := fun c => (⟨_, subset_adjoin _ _ ⟨c, rfl⟩⟩ : evaluation_field hM ρ)) ?_ (Subtype.ext (div_self ρ₀)) ?_
    L'' K'' hu top free).imp_right fun h => h.trans (Nat.mul_le_mul_right _ d)
  · refine lift_injective _ ?_
    rw [lift_top, lift_adjoin, ← Set.range_comp]
    rfl
  · obtain ⟨κ, s, hs, span, ind⟩ := exists_linearIndependent' L' fun f : Fin ((g + 1) * t) → Der_100 g M =>
      ∏ j, algebraMap (evaluation_field hM ρ) K' ⟨_, subset_adjoin _ _ ⟨f j, rfl⟩⟩
    let _ := Fintype.ofInjective s hs
    rw [← span, finrank_span_eq_card ind]
    refine lt_of_le_of_lt (not_lt.1 fun h => ?_) (Nat.pow_lt_pow_left t.lt_succ_self g.succ_ne_zero)
    obtain ⟨c, c₀, hc⟩ := hom_102 z hM.ne' (even_iff_two_dvd.2 (.trans (by decide) h₄)) hk
      (G := fun b => ∏ j, X (s b j)) (fun b => by
        simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X L' (s b j))
      (h.trans_eq' (by rw [mul_right_comm, mul_pow, ← ht, pow_succ']))
    refine c₀ (funext (Fintype.linearIndependent_iff.1 ind c ?_))
    have e := congrArg (· / π (X o) ^ ((g + 1) * t)) ((ker _).2 hc)
    simp only [map_sum, map_smul, map_prod, zero_div, Finset.sum_div, smul_div_assoc] at e
    refine .trans (Finset.sum_congr rfl fun b _ => congrArg _ ?_) e
    rw [← Fin.prod_const, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ => (hφ _).trans (by simp)

end NumberFieldEmbeddings_1

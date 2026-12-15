module
public import P.UniformBasisBound_M84485
public import P.UniformBasisBound_M24525
public import P.LeJumpOfLeIterate_M54223
public import P.WeightedBasisChangeBound_M67234
public import P.ExistsScaledBasisBound_M56287
public import P.ArithmeticChartSizeBound_M88496
public import P.PrimePowerWindowSelfPow_M63309

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {G : ℕ → ℕ} {s : WeightedBasisData} {d b : ℕ} {Ω : Type}

theorem WeightedTranslationFamily.UniformBasisBound.exists_local_height_family (hG : Num_100 G) (hT : FramePoleHypotheses) (hs : s.UniformBasisBound b) (hd : d ≤ b)
    {V : WeightedTranslationFamily s d Ω} (hV : V.UniformBasisBound b) :
    ∃ W : LocalHeightFamily hT s d Ω, W.toWeightedTranslationFamily = V ∧ W.UniformBasisBound (jump_1^[6] G b) := by
  have h_ne_zero_1195 : b ≤ jump_1^[5] G b := hG.le_iterate_jump 5 le_rfl
  have key : ∀ (k : ValuationUnitChart s.σ.g) (o : Ω), ∃ (f : Fin (two_mul_sub_one_mul_pred s.σ.g k.1) → (V.X o).K)
      (lam : Fin (two_mul_sub_one_mul_pred s.σ.g k.1) → ℝ),
      WeightedLatticeBasis ((V.X o).exists_etale_factorization_1 k.1) (((V.C o).presentation_relation hT).dis_101 ((V.X o).exists_etale_factorization_1 k.1) k.1)
        (((V.C o).presentation_relation hT).norm s.unimodular_tuple_pair_height_weight k.1)
        ((jump_1^[5] G (jump_1^[5] G b) : ℕ) * ((discr (V.X o).F).natAbs : ℝ) ^ jump_1^[5] G (jump_1^[5] G b)) f lam ∧
      ∀ a, (V.X o).SmallSectionCondition (V.J o) (V.e o) (V.eq_zero_of_grid_vanishing s.σ.subfield_degree_condition_holds_1) k.1 (jump_1^[5] G (jump_1^[5] G b)) (f a) ∧
        0 < lam a ∧ |Real.log (lam a)| ≤ (jump_1^[5] G (jump_1^[5] G b) : ℕ) * V.J o := fun k o =>
    (hV.chart_size_of_uniform_basis_bound hG hs hd o).exists_scaled_basis_bound hG (hs.mono h_ne_zero_1195) hT (hd.trans h_ne_zero_1195) (V.bounded_section_generators o)
      (V.size_le o) k
  choose f lam hf using key
  have hL : jump_1^[5] G (jump_1^[5] G b) ≤ jump_1^[6] G b := by
    have h1 := hG.le_iterate_jump_succ (i := 1) (k := 5) (l := 5) (b := b)
      (x := jump_1^[5] G ((jump_1^[5] G)^[1] b)) le_rfl le_rfl
    rw [Function.iterate_one] at h1
    exact hG.le_jump_succ_of_le_iterate (k := 5) (n := 1 + 1) (by norm_num) h1
  generalize jump_1^[5] G (jump_1^[5] G b) = L at hf hL
  refine ⟨{ toWeightedTranslationFamily := V
            f := fun o i => f i.1 o i.2
            lam := fun o i => lam i.1 o i.2
            local_log_height := L
            eventually_transfer_to_alg_closed_fields := (L : ℝ)
            reduced := fun o k => (hf k o).1
            bounded := fun i => small_section_family_bound fun o => ((hf i.1 o).2 i.2).1
            eventually_lambda_pos := fun o i => ((hf i.1 o).2 i.2).2.1
            log_lambda_le := fun o i => ((hf i.1 o).2 i.2).2.2 }, rfl, ?_⟩
  exact ⟨hV.mono (hG.le_iterate_jump 6 le_rfl), fun o i => ((hf i.1 o).2 i.2).1.mono hL, hL, Nat.cast_le.2 hL⟩

end w_arith.scalar_extension_condition_1

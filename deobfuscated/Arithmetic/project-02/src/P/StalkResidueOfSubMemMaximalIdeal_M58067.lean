import P.SumSqNormInnerMatrixMulVecEq_M26794

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module NumberField DynamicalSetting_1
open scoped Classical

namespace absolute_value_of_dedekind_1

open IsDedekindDomain
open scoped WithZero

variable {F : Type} [Field F] [NumberField F]

lemma stalk_residue_of_sub_mem_maximal_ideal (l : FinitePlace F) (x : F) :
    l x = (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero l.maximalIdeal)
      (l.maximalIdeal.valuation F x) : ℝ) := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding']

lemma discrete_value_le_exp_neg_one {m : ℤᵐ⁰} (h : m < 1) : m ≤ WithZero.exp (-1 : ℤ) := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [← WithZero.exp_log hm] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]
    omega

end absolute_value_of_dedekind_1

theorem absolute_value_of_dedekind_1 : factorial_global_absolute_value_bound := by
  intro F _ _
  have key : ∀ l : FinitePlace F, ∃ p : ℕ, p.Prime ∧ l (p : F) < 1 ∧ Real.log p ≤ sum_sq_norm_inner_matrix_mul_vec_eq l := by
    intro l
    let P := l.maximalIdeal.asIdeal
    have : P.IsMaximal := l.maximalIdeal.isPrime.isMaximal l.maximalIdeal.ne_bot
    let : Field (𝓞 F ⧸ P) := Ideal.Quotient.field P
    have : Finite (𝓞 F ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient l.maximalIdeal.ne_bot
    let : Fintype (𝓞 F ⧸ P) := Fintype.ofFinite _
    obtain ⟨p, hc, n, hp, hcard⟩ := FiniteField.card' (𝓞 F ⧸ P)
    refine ⟨p, hp, ?_, ?_⟩
    · have hmem : (p : 𝓞 F) ∈ P := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
        exact CharP.cast_eq_zero _ p
      have h := (FinitePlace.norm_lt_one_iff_mem F l.maximalIdeal (p : 𝓞 F)).mpr hmem
      rw [FinitePlace.norm_embedding_eq] at h
      simpa using h
    · unfold sum_sq_norm_inner_matrix_mul_vec_eq
      have hN : Ideal.absNorm P = p ^ (n : ℕ) := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hcard]
      change Real.log p ≤ Real.log (Ideal.absNorm P : ℝ)
      rw [hN]
      apply Real.log_le_log (by exact_mod_cast hp.pos)
      exact_mod_cast le_self_pow hp.one_lt.le n.ne_zero
  choose p hprime hlt hle using key
  have eventually_norm_sub_fderiv_le_second_variable : ∀ l : FinitePlace F, ∃ π : F,
      l.maximalIdeal.valuation F π = WithZero.exp (-1 : ℤ) :=
    fun l ↦ l.maximalIdeal.valuation_exists_uniformizer F
  choose π hπ using eventually_norm_sub_fderiv_le_second_variable
  have hsize : ∀ l : FinitePlace F, l (π l) = Real.exp (-sum_sq_norm_inner_matrix_mul_vec_eq l) := by
    intro l
    rw [absolute_value_of_dedekind_1.stalk_residue_of_sub_mem_maximal_ideal, hπ, WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
    have hN : (0 : ℝ) < (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm l.maximalIdeal).le.trans_lt' one_pos
    unfold sum_sq_norm_inner_matrix_mul_vec_eq
    rw [Real.exp_neg, Real.exp_log hN]
    have he : (WithZero.unzero (WithZero.exp_ne_zero (a := (-1 : ℤ)))).toAdd = -1 := rfl
    simp only [NNReal.coe_zpow, NNReal.coe_natCast]
    rw [he, zpow_neg_one]
  refine ⟨⟨p, π, hprime, hlt, hle, hsize, ?_⟩⟩
  intro l a ha
  have h1 : l (π l) = (WithZeroMulInt.toNNReal
      (HeightOneSpectrum.absNorm_ne_zero l.maximalIdeal) (WithZero.exp (-1 : ℤ)) : ℝ) := by
    rw [absolute_value_of_dedekind_1.stalk_residue_of_sub_mem_maximal_ideal, hπ]
  rw [h1, absolute_value_of_dedekind_1.stalk_residue_of_sub_mem_maximal_ideal]
  rw [absolute_value_of_dedekind_1.stalk_residue_of_sub_mem_maximal_ideal] at ha
  have wed_100 : l.maximalIdeal.valuation F a < 1 := by
    have ha' : WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero l.maximalIdeal)
        (l.maximalIdeal.valuation F a) < 1 := by exact_mod_cast ha
    exact (WithZeroMulInt.toNNReal_lt_one_iff
      (HeightOneSpectrum.one_lt_absNorm_nnreal l.maximalIdeal)).mp ha'
  exact_mod_cast (WithZeroMulInt.toNNReal_strictMono
    (HeightOneSpectrum.one_lt_absNorm_nnreal l.maximalIdeal)).monotone
    (absolute_value_of_dedekind_1.discrete_value_le_exp_neg_one wed_100)

end w_arith.ValuedFieldExtensions_5.valued_extension_condition

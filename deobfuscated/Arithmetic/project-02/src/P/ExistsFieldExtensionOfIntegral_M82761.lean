import P.SumSqNormInnerMatrixMulVecEq_M26794

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module NumberField DynamicalSetting_1
open scoped Classical

namespace finite_place_restriction_1

open IsDedekindDomain

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def rank_preserving_evaluation_bound (w : FinitePlace E) : FinitePlace F :=
  FinitePlace.mk (HeightOneSpectrum.under (𝓞 F) w.maximalIdeal)

def exists_polynomial_gl_curve_of_nilpotent (w : FinitePlace E) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)

lemma exponential_growth_on_strip (w : FinitePlace E) : 0 < exists_polynomial_gl_curve_of_nilpotent (F := F) w :=
  mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 F))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 F))

lemma place_map_eq_pow (w : FinitePlace E) (a : F) :
    w (algebraMap F E a) = rank_preserving_evaluation_bound w a ^ exists_polynomial_gl_curve_of_nilpotent (F := F) w := by
  have : w.maximalIdeal.asIdeal.LiesOver
      (HeightOneSpectrum.under (𝓞 F) w.maximalIdeal).asIdeal := ⟨rfl⟩
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
    (HeightOneSpectrum.under (𝓞 F) w.maximalIdeal) w.maximalIdeal a
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding_eq] at h
  rw [h]
  rfl

def height_one_prime_over (l : FinitePlace F) (q : l.maximalIdeal.asIdeal.primesOver (𝓞 E)) :
    HeightOneSpectrum (𝓞 E) :=
  ⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver l.maximalIdeal.ne_bot q.2⟩

def exists_field_extension_of_integral (l : FinitePlace F) : Finset (FinitePlace E) :=
  Finset.univ.image fun q => FinitePlace.mk (height_one_prime_over (E := E) l q)

lemma integral_iff_prime_contraction_eq (l : FinitePlace F) (w : FinitePlace E) :
    w ∈ exists_field_extension_of_integral l ↔ rank_preserving_evaluation_bound w = l := by
  constructor
  · intro hw
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hw
    have h2 := q.2.2
    unfold rank_preserving_evaluation_bound
    apply FinitePlace.maximalIdeal_injective
    dsimp only
    rw [FinitePlace.maximalIdeal_mk, FinitePlace.maximalIdeal_mk]
    ext1
    exact (Ideal.over_def q.1 l.maximalIdeal.asIdeal).symm
  · intro hw
    have h1 : w.maximalIdeal.asIdeal.under (𝓞 F) = l.maximalIdeal.asIdeal := by
      rw [← hw]
      unfold rank_preserving_evaluation_bound
      rw [FinitePlace.maximalIdeal_mk]
      rfl
    refine Finset.mem_image.mpr ⟨⟨w.maximalIdeal.asIdeal, w.maximalIdeal.isPrime, ⟨h1.symm⟩⟩,
      Finset.mem_univ _, ?_⟩
    apply FinitePlace.maximalIdeal_injective
    dsimp only
    rw [FinitePlace.maximalIdeal_mk]
    rfl

lemma exists_finite_place_set (l : FinitePlace F) :
    ∑ w ∈ exists_field_extension_of_integral (E := E) l, exists_polynomial_gl_curve_of_nilpotent (F := F) w = finrank F E := by
  unfold exists_field_extension_of_integral
  rw [Finset.sum_image]
  · have key := Ideal.sum_ramification_inertia_eq_finrank l.maximalIdeal.asIdeal (𝓞 E)
    rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E] at key
    rw [← key]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold exists_polynomial_gl_curve_of_nilpotent
    rw [FinitePlace.maximalIdeal_mk]
    rfl
  · intro q _ q' _ h
    rw [FinitePlace.mk_eq_iff] at h
    exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)

end finite_place_restriction_1

theorem finite_place_restriction_2 : finite_place_restriction_1 := by
  intro F E _ _ _ _ _
  exact ⟨finite_place_restriction_1.rank_preserving_evaluation_bound, finite_place_restriction_1.exists_polynomial_gl_curve_of_nilpotent, finite_place_restriction_1.exponential_growth_on_strip, finite_place_restriction_1.place_map_eq_pow,
    fun l => ⟨finite_place_restriction_1.exists_field_extension_of_integral l, finite_place_restriction_1.integral_iff_prime_contraction_eq l, finite_place_restriction_1.exists_finite_place_set l⟩⟩

end w_arith.ValuedFieldExtensions_5.valued_extension_condition

import P.Bounded_M84505

noncomputable section
namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V Module IntermediateField Polynomial WithZero SmoothCurve_1 separates_subsets PolynomialLinearAlgebra_1
open scoped Classical LaurentSeries

namespace IntermediateFieldPolynomial_5
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem coordinate_derivative_of_simple_root (P : PadicComplexValuation K L) {t : L} {a : K} (h : P.1 (t - algebraMap K L a) < 1) {q : K[X]} (hq : P.1 (aeval t q) < 1) :
    q.eval a = 0 := by
  obtain ⟨r, e⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := q)
  refine constant_eq_of_valuation_sub_lt_one P (f := aeval t q) ?_ (by simpa using hq)
  have := congrArg (aeval t) e
  simp only [map_sub, map_mul, aeval_C, aeval_X] at this
  rw [this, map_mul]
  exact (mul_le_of_le_one_right' (valuation_aeval_le_one_of_le_one_1 P (valuation_le_one_of_close_constant P h) r)).trans_lt h

theorem exists_branched_fibers_and_pullback [IsAlgClosed K] [Mie_100 K L] {t : L} (ht : K⟮t⟯ = ⊤) {x : PadicComplexValuation K L} (hx : ¬ x.1 t ≤ 1) : x.valuation_pow_degree_le_of_total_degree_le t = -1 ∧
    (∀ P ≠ x, P.1 t ≤ 1) ∧ ∀ P ≠ x, ∀ Q ≠ x, P.ev t = Q.ev t → P = Q := by
  obtain ⟨e, e1, e2⟩ := exists_generator_ratio_family ht
  have s : ∀ a, (e (some a)).1 (t - algebraMap K L a) < 1 := fun a => by
    have : (e (some a)).valuation_pow_degree_le_of_total_degree_le (t - algebraMap K L a) = 1 := by rw [← local_order_eq_valuation_exponent, e2]; simp
    exact ((e (some a)).valuation_factor_pos_of_finite fun c => by simp [c, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at this).1 (by omega)
  obtain ⟨_ | a, rfl⟩ := e.surjective x
  swap
  · exact (hx (valuation_le_one_of_close_constant _ (s a))).elim
  refine ⟨e1, fun P hP => ?_, fun P hP Q hQ h => ?_⟩
  · obtain ⟨_ | a, rfl⟩ := e.surjective P
    exacts [(hP rfl).elim, valuation_le_one_of_close_constant _ (s a)]
  · obtain ⟨_ | a, rfl⟩ := e.surjective P
    · exact (hP rfl).elim
    obtain ⟨_ | b, rfl⟩ := e.surjective Q
    · exact (hQ rfl).elim
    rw [PadicComplexValuation.eval_eq_quadratic_remainder _ (s a), PadicComplexValuation.eval_eq_quadratic_remainder _ (s b)] at h
    rw [h]

end IntermediateFieldPolynomial_5
open IntermediateFieldPolynomial_5

theorem archimedean_condition_of_pair_and_glue (_h : IndexedSpanHypotheses) : FiniteSpanBounds.archimedean_place_condition_1 := by
  intro K L _ _ _ _ _ _ F _ _ _ _ P ι m x y u f G hf
  obtain ⟨tez_100, twm_100⟩ := (bound_index.field_compatibility F).1 P
  have ht : K⟮ι u⟯ = ⊤ := by
    rw [eq_top_iff, ← G.top, adjoin_le_iff]
    rintro _ ⟨z, rfl⟩
    have hz : z ∈ F⟮u⟯ := hf.1 ▸ mem_top
    induction hz using adjoin_induction with
    | mem _ h => exact h ▸ mem_adjoin_simple_self K _
    | algebraMap c => exact G.const c ▸ IntermediateField.algebraMap_mem _ _
    | add _ _ _ _ h h' => exact map_add ι _ _ ▸ add_mem h h'
    | inv _ _ h => exact map_inv₀ ι _ ▸ inv_mem h
    | mul _ _ _ _ h h' => exact map_mul ι _ _ ▸ mul_mem h h'
  obtain ⟨h1, h2, h3⟩ := exists_branched_fibers_and_pullback ht fun c => hf.2.1 ((G.point u).1 c)
  have ne : ∀ j, y j ≠ x := fun j e => G.exists_uniform_weight_relation.1 ⟨j, e⟩
  have inj : Function.Injective fun j => (y j).ev (ι u) := fun a b e => G.exists_uniform_weight_relation.2 (h3 _ (ne a) _ (ne b) e)
  have definable_coordinate_bounds : ∀ j, aeval ((y j).ev (ι u)) f = 0 := fun j => by
    rw [← eval_map_algebraMap]
    refine coordinate_derivative_of_simple_root (y j) ((y j).from_spec_eval_of_is_affine_open (h2 _ (ne j))) ?_
    rw [← map_aeval_eq_aeval_map (φ := algebraMap F K) (ψ := ι) (RingHom.ext fun c => (G.const c).symm)]
    exact G.divisor _ ((hf.2.2.2 f).1 dvd_rfl) j
  refine ⟨tez_100.2 ⟨u, f, hf⟩, mem_divisor_space_iff.2 fun Q => ?_, h1, inj, fun a => ⟨fun ha => ?_, fun ⟨j, e⟩ => e ▸ definable_coordinate_bounds j⟩⟩
  · rcases eq_or_ne Q x with rfl | c
    · rw [Q.valuation_eq_exp_neg_valuation_exponent fun c => by simp [c, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at h1, h1]
      simp
    · simpa [c] using h2 Q c
  · have mem : ∀ b : K, b ∈ (f.aroots K).toFinset ↔ aeval b f = 0 := fun b => by
      simp [hf.2.2.1.ne_zero]
    have : Finset.univ.image (fun j => (y j).ev (ι u)) = (f.aroots K).toFinset := by
      refine Finset.eq_of_subset_of_card_le (fun b hb => ?_) ?_
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
        exact (mem _).2 (definable_coordinate_bounds j)
      · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
        refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
        rw [natDegree_map, (twm_100 u f hf).2, G.degree]
    obtain ⟨j, -, e⟩ := Finset.mem_image.1 (this ▸ (mem a).2 ha)
    exact ⟨j, e.symm⟩

end w_arith.UniformTestBounds.FiniteSpanBounds

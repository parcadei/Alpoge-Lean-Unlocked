import P.Core_M92971
import P.InvariantSiegelFamily_M19391
import P.FieldRangeLeOfRatiosGenerate_M47174
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArithmeticPolynomials_5.B
open MvPolynomial IntegralPolynomials.EffectiveForm_1 IntegralPolynomials.IntegralPolynomialCoordinates Z Set
open Fintype (card)
namespace Z
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem bounded_mv_polynomial_mono (h : Bounded_1 g P) (l : g ≤ g' := by omega) : Bounded_1 g' P := (block_diagonal_adjoint σ σ g g' P P).1 l h
theorem variable_degree_and_coeff_sum_le (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) := (block_diagonal_adjoint σ σ 0 0 0 0).2.2.1 i
theorem bounded_constant {m : ℤ} (h : m.natAbs ≤ 2 ^ g) : Bounded_1 g (C m : MvPolynomial σ ℤ) := (block_diagonal_adjoint σ σ g 0 0 0).2.2.2.1 m h
theorem exi_122 : Bounded_1 g (0 : MvPolynomial σ ℤ) := (block_diagonal_adjoint σ σ g 0 0 0).2.1
theorem evr_100 : Bounded_1 g (1 : MvPolynomial σ ℤ) := bounded_constant Nat.one_le_two_pow
theorem bounded_sub_of_same_bound (h : Bounded_1 g P) (h' : Bounded_1 g Q) : Bounded_1 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]; exact (block_diagonal_adjoint σ σ g 0 P _).2.2.2.2.2.1 h ((block_diagonal_adjoint σ σ g 0 Q 0).2.2.2.2.1 h')
theorem matrix_bound_mul_1 (h : Bounded_1 g P) (h' : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) := (block_diagonal_adjoint σ σ g g' P Q).2.2.2.2.2.2.1 h h'
theorem bounded_mv_polynomial_rename (h : Bounded_1 g P) (f : σ → τ) : Bounded_1 g (rename f P) := (block_diagonal_adjoint σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 h f
theorem bounded_option_coeff {R : MvPolynomial (Option σ) ℤ} (h : Bounded_1 g R) (j) : Bounded_1 g ((optionEquivLeft ℤ σ R).coeff j) :=
  ((block_diagonal_adjoint σ σ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R h).2 j
variable {A : Type} [CommRing A] {t : τ → A}
theorem eventually_common_zero_condition {f : σ → τ} (i : f.Injective) (h : Exceptional_1 g (t ∘ f)) (l : g ≤ g') : Exceptional_1 g' t :=
  let ⟨H, a, b, c⟩ := h; ⟨_, (map_ne_zero_iff _ (rename_injective f i)).2 a, bounded_mv_polynomial_mono (bounded_mv_polynomial_rename b f), (aeval_rename _ _ _).trans c⟩
theorem exceptional_mono_genus (h : Exceptional_1 g t) (l : g ≤ g') : Exceptional_1 g' t := let ⟨H, a, b, c⟩ := h; ⟨H, a, bounded_mv_polynomial_mono b, c⟩
theorem quot_size_generator (i : τ) [Nontrivial A] (l : 1 ≤ g) : Quo_100 g t (t i) := ⟨X i, 1, bounded_mv_polynomial_mono (variable_degree_and_coeff_sum_le i), evr_100, by simp, by simp⟩
theorem quot_size_reindex_mono (f : σ → τ) {a} (h : Quo_100 g (t ∘ f) a) (l : g ≤ g') : Quo_100 g' t a :=
  let ⟨p, q, a, b, c, d⟩ := h
  ⟨_, _, bounded_mv_polynomial_mono (bounded_mv_polynomial_rename a f), bounded_mv_polynomial_mono (bounded_mv_polynomial_rename b f), by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩
end Z

theorem rel : siegel_family_number_field_valuation_condition := by
  intro γ ι κ _ _ M g Y hM hY h
  obtain ⟨Ω₀, _, _, _, c₀, i⟩ := gen γ
  obtain ⟨μ, R, b, n, r, k⟩ := finrank_add_one_of_cyclic_ker γ ι κ Ω₀ M g Y c₀ hM hY
  refine ⟨μ, fun e => n (by rw [e, map_zero]), bounded_mv_polynomial_mono b, ?_⟩
  rintro Ω _ _ c ⟨y, s⟩
  by_contra o
  obtain ⟨Ω', _, _, _, φ, -⟩ := vanishing_of_monomial_relations Ω
  refine h Ω₀ c₀ ((k Ω' (φ ∘ c) ?_ fun q m => ?_).1 ⟨φ ∘ y, fun l => ?_⟩) (algebraic_independent_iff_eval_matrix.2 i)
  · rwa [← polynomial_intertwine_of_linear, map_ne_zero]
  · rw [algebraicIndependent_iff.1 i q (r q m).2, map_zero]
  · rw [← Sum.comp_elim, ← polynomial_intertwine_of_linear, s, map_zero]

variable {L τ κ σ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype σ] {g k M : ℕ} {y : τ → L} {w : κ → L} {u : σ → L}
theorem Inv_100.homogeneous_mem_span_of_degree_gt (F : Inv_100 g y w) (q : ∀ i, Quo_100 k (Sum.elim y w) (u i)) (bounded_analytic_chart_of_prime : g ≤ k) (c : card τ < card σ)
    (hM : card τ + card κ + (card κ + card σ) ≤ M) : Exceptional_1 (integrality_degree_bound_2 M (k + 2)) u := by
  choose H H0 finite_feature_condition lattice_hermite_polynomial using F.2.2
  choose a b ha hb n using q
  obtain ⟨μ, o, m, h⟩ := rel σ _ _ M (k + 2) (exists_bounded_rational_witness H a b) (by simpa only [Fintype.card_sum] using hM) (by
    rintro ((l | l) | i | i)
    · exact bounded_mv_polynomial_mono (bounded_mv_polynomial_rename (finite_feature_condition l) _)
    · exact bounded_mv_polynomial_mono (bounded_sub_of_same_bound (matrix_bound_mul_1 (bounded_mv_polynomial_rename (bounded_option_coeff (finite_feature_condition l) _) _) (variable_degree_and_coeff_sum_le _)) evr_100)
    · exact bounded_sub_of_same_bound (matrix_bound_mul_1 (bounded_mv_polynomial_rename (hb i) _) (variable_degree_and_coeff_sum_le _)) (bounded_mv_polynomial_mono (bounded_mv_polynomial_rename (ha i) _))
    · exact bounded_sub_of_same_bound (matrix_bound_mul_1 (bounded_mv_polynomial_rename (hb i) _) (variable_degree_and_coeff_sum_le _)) evr_100)
    fun Ω _ _ c' s i => c.not_ge (by simpa only [Nat.card_eq_fintype_card] using card_le_of_algebraic_independent s i)
  exact ⟨μ, o, m, h L u (exists_polynomial_system_nonzero_leading.2 ⟨y, w, fun l => ⟨lattice_hermite_polynomial l, lead F.1 (H0 l)⟩, n⟩)⟩
theorem Inv_100.exists_polynomial_relation_of_finrank_lt (F : Inv_100 g y w) (q : ∀ i, Quo_100 k w (u i)) (bounded_analytic_chart_of_prime : g < k) (c : card σ ≤ g) (h : ¬ AlgebraicIndependent ℤ u) :
    Exceptional_1 (integrality_degree_bound_2 (3 * g) (k + 2)) u := by
  classical
  obtain ⟨T, i, n⟩ := analytic_bound_of_exponential_estimate (algebraic_independent_iff_eval_matrix.1 F.1) h
  have := F.2.1
  have : card T ≤ card τ := Fintype.card_le_of_injective _ Subtype.val_injective
  obtain ⟨μ, o, b, e⟩ := F.homogeneous_mem_span_of_degree_gt (u := Sum.elim (fun t : T => y t) u) (M := 3 * g) (by
    rintro (t | l)
    exacts [quot_size_generator (t := Sum.elim y w) (.inl t) (by omega), quot_size_reindex_mono (t := Sum.elim y w) .inr (q l) le_rfl]) bounded_analytic_chart_of_prime.le
    (by simpa only [Nat.card_eq_fintype_card] using n) (by rw [Fintype.card_sum]; omega)
  obtain ⟨a, m⟩ := ne_zero_iff.1 ((map_ne_zero_iff _ (sumAlgEquiv ℤ T σ).injective).2 o)
  exact ⟨_, m, (block_diagonal_adjoint T σ _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ b a, exists_nonzero_coeff_expansion i e a⟩

theorem hypersurface_bound_of_jacobian : alg_of_size_of_invariant_siegel_quot := by
  intro L τ κ _ _ _ _ g y w a F q
  have := F.2.1
  refine exceptional_mono_genus (F.homogeneous_mem_span_of_degree_gt (u := fun o : Option τ => o.elim a y) (k := g + 1) (M := 2 * g + 1) ?_ (by omega) (by simp) (by rw [Fintype.card_option]; omega)) ?_
  · rintro (_ | t)
    exacts [quot_size_reindex_mono (t := Sum.elim y w) .inr q (by omega), quot_size_generator (t := Sum.elim y w) (.inl t) (by omega)]
  · have x : ∀ {j}, Le j (T 0 g) g := .measure_singleton_eq_zero (le_iterate 0 g)
    unfold integrality_degree_bound_2
    exact flat_local_transfer_1 8 0 (.pow (.add (.add (.add (.add x .exists_exponential_counting_parameters) .exists_exponential_counting_parameters) (.add (.mul .exists_exponential_counting_parameters x) .exists_exponential_counting_parameters)) .exists_exponential_counting_parameters)
      (.mul .exists_exponential_counting_parameters (.pow (.add (.add (.mul .exists_exponential_counting_parameters x) .exists_exponential_counting_parameters) .exists_exponential_counting_parameters) .exists_exponential_counting_parameters)))

end ArithmeticPolynomials_5.B

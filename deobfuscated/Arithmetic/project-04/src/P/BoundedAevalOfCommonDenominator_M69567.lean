import P.Core_M92971
import P.WeightedDegreeSequenceCondition_M01073
import P.EventuallyReduceMulSpanPow_M70710
set_option autoImplicit false

namespace FieldCoordinates_2
open MvPolynomial IntegralPolynomials.EffectiveForm_1 IntegralPolynomials.IntegralPolynomialCoordinates ArithmeticPolynomials_5 ArithmeticPolynomials_5.B.Z
open Fintype (card)
namespace NaturalScalarFamilyCondition
theorem bounded_aeval_of_common_denominator {j R M k : ℕ} (hM : Le j R M) (hk : Le j R k) : Le (j + 4 + 2) R (integrality_degree_bound_2 M k) := by
  unfold integrality_degree_bound_2
  exact .pow (Le.mono (.add (.add hk hM) .exists_exponential_counting_parameters) (by omega)) (.mul .exists_exponential_counting_parameters (.pow (.add hM .exists_exponential_counting_parameters) .exists_exponential_counting_parameters))
theorem bounded_variable_sub_1 {σ : Type} (a b : σ) : Bounded_1 1 (X a - X b : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp), (Finset.sum_le_card_nsmul _ _ 1 fun a _ => ?_).trans ?_⟩
  · simp only [coeff_sub, X, coeff_monomial]
    split_ifs <;> simp
  · simpa using (Finset.card_le_card (support_sub ..)).trans ((Finset.card_union_le _ _).trans (by simp [support_X]) : _ ≤ 2)
theorem exceptional_map {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {t : σ → A} (h : Exceptional_1 g t) : Exceptional_1 g (φ ∘ t) :=
  let ⟨H, a, b, c⟩ := h; ⟨H, a, b, (polynomial_intertwine_of_linear φ t H).symm.trans (by rw [c, map_zero])⟩

variable {L τ κ : Type} [Field L] [CharZero L]
noncomputable def auxiliary_polynomial_substitution_1 (H : κ → MvPolynomial (Option τ) ℤ) (R : MvPolynomial (Option κ) ℤ) (j : ℕ) :
    Option κ ⊕ Option κ → MvPolynomial (Option τ ⊕ κ ⊕ Option κ) ℤ
  | .inl (some l) => rename (fun o : Option τ => o.elim (.inr (.inl l)) fun t => .inl (some t)) (H l)
  | .inl none => rename (fun o : Option κ => o.elim (.inl none) fun l => .inr (.inl l)) R
  | .inr (some l) => rename (.inl ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff * X (.inr (.inr (some l))) - 1
  | .inr none => rename (.inr ∘ .inl) ((optionEquivLeft ℤ κ R).coeff j) * X (.inr (.inr none)) - 1
variable {H : κ → MvPolynomial (Option τ) ℤ} {R : MvPolynomial (Option κ) ℤ} {j : ℕ}
omit [CharZero L] in
theorem inverse_system_zero_iff {c : Option τ → L} : (∃ z, ∀ i, aeval (Sum.elim c z) (auxiliary_polynomial_substitution_1 H R j i) = 0) ↔ ∃ w : κ → L,
    (∀ l, aeval (fun o : Option τ => o.elim (w l) (c ∘ some)) (H l) = 0 ∧ aeval (c ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff ≠ 0) ∧
      aeval (fun o : Option κ => o.elim (c none) w) R = 0 ∧ aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0 := by
  have E : ∀ (z : κ ⊕ Option κ → L) l, (Sum.elim c z ∘ fun o : Option τ => o.elim (.inr (.inl l)) fun t => .inl (some t)) =
    fun o => o.elim (z (.inl l)) (c ∘ some) := fun z l => funext (by rintro (_ | _) <;> rfl)
  have E' : ∀ z : κ ⊕ Option κ → L, (Sum.elim c z ∘ fun o : Option κ => o.elim (.inl none) fun l => .inr (.inl l)) =
    fun o => o.elim (c none) (z ∘ .inl) := fun z => funext (by rintro (_ | _) <;> rfl)
  simp only [Sum.forall, Option.forall, auxiliary_polynomial_substitution_1, Sum.elim_inr, map_sub, map_mul, aeval_rename, aeval_X, map_one, sub_eq_zero, E, E']
  exact ⟨fun ⟨z, s⟩ => ⟨z ∘ .inl, fun l => ⟨s.1.2 l, left_ne_zero_of_mul_eq_one (s.2.2 l)⟩, s.1.1, left_ne_zero_of_mul_eq_one s.2.1⟩,
    fun ⟨w, p, q⟩ => ⟨Sum.elim w fun o => o.elim (aeval w ((optionEquivLeft ℤ κ R).coeff j))⁻¹
      fun l => (aeval (c ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff)⁻¹, ⟨q.1, fun l => (p l).1⟩, mul_inv_cancel₀ q.2,
        fun l => mul_inv_cancel₀ (p l).2⟩⟩
theorem coordinate_derivative_of_simple_root [Fintype τ] [Fintype κ] {y : τ → L} {w : κ → L} {a : L} {k M : ℕ} (i : AlgebraicIndependent ℚ y) (h : ∀ l, Alg_102 k y (w l))
    (b : Bounded_1 k R) (e : aeval (fun o : Option κ => o.elim a w) R = 0) (n : aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0)
    (hM : card κ + (card κ + 1) ≤ M) : Alg_102 (integrality_degree_bound_2 M (k + 2)) y a := by
  choose H H0 finite_feature_condition lattice_hermite_polynomial using h
  obtain ⟨μ, o, m, h⟩ := B.rel (Option τ) _ _ M (k + 2) (auxiliary_polynomial_substitution_1 H R j) (by simpa only [Fintype.card_sum, Fintype.card_option] using hM) (by
    rintro ((_ | l) | (_ | l))
    · exact bounded_mv_polynomial_mono (bounded_mv_polynomial_rename b _)
    · exact bounded_mv_polynomial_mono (bounded_mv_polynomial_rename (finite_feature_condition l) _)
    · exact bounded_sub_of_same_bound (matrix_bound_mul_1 (bounded_mv_polynomial_rename (bounded_option_coeff b _) _) (variable_degree_and_coeff_sum_le _)) evr_100
    · exact bounded_sub_of_same_bound (matrix_bound_mul_1 (bounded_mv_polynomial_rename (bounded_option_coeff (finite_feature_condition l) _) _) (variable_degree_and_coeff_sum_le _)) evr_100)
    fun Ω _ _ c s i => by
      obtain ⟨w, p, q, r⟩ := inverse_system_zero_iff.1 s
      have := lie_102 (u := c ∘ some) (algebraic_independent_iff_eval_matrix.1 i) (by
        rintro (_ | t)
        exacts [dependence_transitive (by rintro _ ⟨l, rfl⟩; exact dependent_of_aeval_eq_zero (p l).1 (p l).2) (dependent_of_aeval_eq_zero q r), dependent_of_mem ⟨t, rfl⟩])
      simp at this
  exact ⟨μ, o, m, h L _ (inverse_system_zero_iff.2 ⟨w, fun l => ⟨lattice_hermite_polynomial l, lead i (H0 l)⟩, e, n⟩)⟩
end NaturalScalarFamilyCondition

theorem hypersurface_bound_of_jacobian : alg_of_size_of_invariant_siegel_quot := fun L τ κ _ _ _ _ g y w i card_ne_of_card_eq_succ h_loc_9676 h => by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap PolynomialExtensions_1.Alg_100 L).injective
  have : Algebra.IsAlgebraic ℤ PolynomialExtensions_1.Alg_100 := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 (AlgebraicClosure.isAlgebraic ℚ)
  have exi_145 : ∀ {σ : Type} {u : σ → L}, AlgebraicIndependent PolynomialExtensions_1.Alg_100 u → AlgebraicIndependent ℚ u := fun i =>
    algebraic_independent_iff_eval_matrix.2 (i.restrictScalars (algebraMap ℤ PolynomialExtensions_1.Alg_100).injective_int)
  have x : ∀ {j}, Le j (T 0 g) g := .measure_singleton_eq_zero (le_iterate 0 g)
  have cubic_parameter_bound : Le 3 (T 0 g) (2 * g + 1 + 2) := .add (.add (.mul .exists_exponential_counting_parameters x) .exists_exponential_counting_parameters) .exists_exponential_counting_parameters
  have F : B.Inv_100 (2 * g) y w := ⟨exi_145 i, by omega, fun l => exceptional_mono_genus (h l).2 (by omega)⟩
  have definable_coordinate_bounds : ∀ (R : MvPolynomial (Option κ) ℤ) (a : L) (j : ℕ), Bounded_1 (2 * g + 1) R → aeval (fun o : Option κ => o.elim a w) R = 0 →
      aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0 → PolynomialExpressionBound y (T 20 g) a := fun R a j b e n =>
    ⟨card_ne_of_card_eq_succ.trans (le_iterate _ _), exceptional_mono_genus (NaturalScalarFamilyCondition.coordinate_derivative_of_simple_root (M := 2 * g + 1) (exi_145 i) (fun l => exceptional_mono_genus (h l).2 (by omega)) b e n (by omega))
      (flat_local_transfer_1 (3 + 4 + 2) 0 (NaturalScalarFamilyCondition.bounded_aeval_of_common_denominator (cubic_parameter_bound.hei_100 (by omega)) cubic_parameter_bound))⟩
  refine ⟨fun P a b n e => ?_, fun a q => ⟨card_ne_of_card_eq_succ.trans (le_iterate _ _), exceptional_mono_genus (B.hypersurface_bound_of_jacobian L τ κ _ y w a F (quot_size_reindex_mono (t := w) id q (by omega)))
      (flat_local_transfer_1 (8 + (3 + 1)) 0 (Le.T 8 (cubic_parameter_bound.hei_100 (by omega))))⟩,
    fun a differential_subsystem_condition ⟨_, H, H0, b, e⟩ => definable_coordinate_bounds H a (optionEquivLeft ℤ κ H).natDegree (bounded_mv_polynomial_mono b) e (lead (exi_145 differential_subsystem_condition) H0),
    fun n => exceptional_mono_genus (F.exists_polynomial_relation_of_finrank_lt (u := w) (k := 2 * g + 1) (fun l => quot_size_generator l (by omega)) (by omega) (by omega) fun i => n (i.extendScalars PolynomialExtensions_1.Alg_100))
      (flat_local_transfer_1 (3 + 4 + 2) 0 (NaturalScalarFamilyCondition.bounded_aeval_of_common_denominator (.mul .exists_exponential_counting_parameters (.mul .exists_exponential_counting_parameters x)) cubic_parameter_bound)),
    fun g1 t => ⟨card_ne_of_card_eq_succ, X none - X (some t), sub_ne_zero.2 (X_injective.ne nofun), bounded_mv_polynomial_mono (NaturalScalarFamilyCondition.bounded_variable_sub_1 _ _), by simp⟩,
    fun c e => ⟨card_ne_of_card_eq_succ, eventually_common_zero_condition (f := fun _ : Unit => none) (fun _ _ _ => rfl) (NaturalScalarFamilyCondition.exceptional_map (algebraMap PolynomialExtensions_1.Alg_100 L) e) le_rfl⟩⟩
  obtain ⟨j, hj⟩ : ∃ j, aeval w (P.coeff j) ≠ 0 := not_forall.1 fun z => n (Polynomial.ext fun j => by rw [Polynomial.coeff_map]; exact z j)
  obtain ⟨R, rfl⟩ := (optionEquivLeft ℤ κ).surjective P
  exact definable_coordinate_bounds R a j ((block_diagonal_adjoint κ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R b) ((aeval_rename_option_1 a w R).symm.trans e) hj
end FieldCoordinates_2

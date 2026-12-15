import P.FieldRangeLeOfRatiosGenerate_M86899
import P.EventuallyExistsAlgebraicModel_M24468
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.PolynomialDescent_1
open MvPolynomial Set
open Filter hiding map
open SmoothHypersurfaces_1.EffectiveForm_1 (Val bounded_family_relation NaturalScalarFamilyCondition LocalPeriodChart)
theorem uniform_points_of_uniform_bounds {K L ι : Type} [Field K] [Field L] (φ : K →+* L) (y : ι → K) (P : MvPolynomial ι ℤ) : aeval (φ ∘ y) P = φ (aeval y P) := (comp_aeval_apply y φ.toIntAlgHom P).symm

theorem algebraic_bound_of_polynomial_bound (wd : SmoothHypersurfaces_1.EffectiveForm_1.dedekind_arithmetic_condition_11) (grw : UniformPoints_1.eventual_polynomial_data_of_algebraicity) (uniform_points_polynomial_condition_1 : UniformPoints_1.subfield_generation_condition) (exists_finite_coefficients_of_mem_adjoin : UniformPoints_1.eventual_chain_matrix_conditions_after_map) : UniformPoints_1.intermediate_field_polynomial_condition_3 := by
  intro k K _ _ _ _ _ φ ι _ y s r η m f e top alg ⟨η', q, χ, A, B, i, D, top', exists_valuation_comparison_family, minimal_relation_of_independent_eval, h1, h2, h3, h4, h5, abv_100⟩
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := exists_valuation_comparison_family.tb.isAlgebraic
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined⟩ := ((eventually_all.2 fun o => valuation_eval_degree_bound (top.ge (IntermediateField.mem_top (x := η' o)))).and ((eventually_all.2 fun o =>
    valuation_eval_degree_bound (top'.ge (IntermediateField.mem_top (x := η o)))).and (eventually_all.2 fun j => eventually_exists_algebraic_model exists_valuation_comparison_family.dual (Algebra.IsAlgebraic.isAlgebraic (η (.inr j)))))).exists
  have cf := (exists_finite_coefficients_of_mem_adjoin k K φ ι y).2 (Option (Fin r)) |>.2 e alg
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = φ.comp (algebraMap k K) := ⟨_, rfl⟩
  change ∀ᶠ n in atTop, Int_100 n (Sum.elim (φ.comp (algebraMap k K) ∘ y) (pre (φ.comp (algebraMap k K) ∘ e) n)) (φ ∘ η) m (φ f)
  rw [← hψ] at cf ⊢
  have qq : ∀ {σ : Type} [Fintype σ] {x : σ → K} {t : K}, (∃ P Q : MvPolynomial σ ℤ, aeval x P ≠ 0 ∧ aeval x Q = aeval x P * t) → ∀ᶠ n in atTop, bounded_family_relation n (φ ∘ x) (φ t) :=
    fun ⟨P, Q, a, b⟩ => ((wd _ P 0).2.1.and (wd _ Q 0).2.1).mono fun n h => ⟨_, (map_ne_zero φ).2 a, ⟨P, h.1, uniform_points_of_uniform_bounds φ _ P⟩, Q, h.2, by rw [uniform_points_of_uniform_bounds, b, map_mul]⟩
  have rr : ∀ j, ∀ᶠ n in atTop, ∃ v : T → K, LocalPeriodChart n (φ ∘ complex_of_rooted_direction_system T (η' ∘ some)) (φ (η (.inr j))) (φ ∘ Sum.elim v (D · (η (.inr j)))) := fun j => by
    obtain ⟨R, v, a, b, c⟩ := matrix_submodule_bound_combined j
    refine (wd _ R 0).2.1.mono fun n h => ⟨v, R, h, ?_⟩
    rw [show (fun o : Option _ => o.elim (φ (η (.inr j))) (φ ∘ complex_of_rooted_direction_system T (η' ∘ some))) = φ ∘ fun o : Option _ => o.elim (η (.inr j)) (complex_of_rooted_direction_system T (η' ∘ some)) from
      _root_.funext fun o => by cases o <;> rfl]
    simp only [uniform_points_of_uniform_bounds]
    exact ⟨by rw [a, map_zero], (map_ne_zero φ).2 b, fun o => by rw [Function.comp_apply, ← map_mul, ← map_add, c, map_zero]⟩
  have directional_valuation_bounds : ∀ c, ∀ᶠ n in atTop, NaturalScalarFamilyCondition n (Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n)) (ψ c) := fun c => (((grw k ι y c).2 e).2 (alg.isAlgebraic c)).mono fun n ⟨a, a0, v, z⟩ => by
    rw [show Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n) = ψ ∘ Sum.elim y (pre e n) from (Sum.comp_elim ψ _ _).symm]
    exact ⟨ψ ∘ a, fun o => a0 (_root_.funext fun l => (map_eq_zero ψ).1 (congrFun o l)), fun l => (v l).imp fun P p => ⟨p.1, (uniform_points_of_uniform_bounds ψ _ P).trans (congrArg ψ p.2)⟩,
      by simpa only [map_sum, map_mul, map_pow, map_zero, Function.comp_apply] using congrArg ψ z⟩
  have ev : ∀ P, eval (φ ∘ η') (map ψ P) = φ (aeval η' P) := fun P => by rw [eval_map, aeval_def, eval₂_comp_left, hψ]
  have ir : Irreducible (map ψ χ) := by
    let _ := ψ.toAlgebra
    exact ((uniform_points_polynomial_condition_1 k ℂ _).1 ‹_› χ).2 minimal_relation_of_independent_eval
  filter_upwards [eventually_ge_atTop T.card, directional_valuation_bounds 0, T.eventually_all.2 fun c _ => directional_valuation_bounds c, eventually_all.2 fun o => directional_valuation_bounds (q o), eventually_all.2 fun o => qq (t1 o),
    eventually_all.2 fun o => qq (t2 o), eventually_all.2 rr, cf χ, cf A, cf B] with n l a0 a1 a2 bracket_quadratic_form_le definable_formula_exists_arrays r1 c1 c2 curve_point_vanishing_of_fiber_hypotheses
  obtain ⟨a, u, e1, e2⟩ := generic_point_degree_comparison T l
  have g := fun (σ : Type) [Fintype σ] (x : σ → K) t => (grw ℂ _ (φ ∘ complex_of_rooted_direction_system T x) t).1 _ (Sum.elim (ψ ∘ a) (φ ∘ x)) (u.sumMap (.refl σ)) n n le_rfl
    (_root_.funext (Sum.forall.2 ⟨fun t => (congrArg ψ (e1 t)).trans (by rw [hψ]; rfl), fun _ => rfl⟩))
  refine ⟨ψ ∘ a, φ ∘ η', ψ ∘ q, map ψ χ, map ψ A, map ψ B, i, fun i j => φ (D i (η (.inr j))), fun l => (e2 l).elim (fun o => by rw [Function.comp_apply, o]; exact a0) (a1 _),
    fun o => ⟨a2 o, (g _ η _).2.1 (bracket_quadratic_form_le o)⟩, fun o => (g _ η' _).2.1 (definable_formula_exists_arrays o), c1, c2, curve_point_vanishing_of_fiber_hypotheses, ir, by rw [ev, h1, map_zero], by rw [← map_eval, h2, map_zero],
    by rw [pderiv_map, ← map_eval]; exact (map_ne_zero ψ).2 h3, by rw [← map_eval]; exact (map_ne_zero ψ).2 h4, (congrArg ψ h5).trans (map_zero ψ), fun j => ?_, ?_⟩
  · obtain ⟨v, h⟩ := r1 j
    obtain ⟨w, b, h⟩ := (g _ (η' ∘ some) _).2.2.2 _ h
    refine ⟨w ∘ .inl, ?_⟩
    rw [show Sum.elim (w ∘ .inl) (fun i => φ (D i (η (.inr j)))) = w from _root_.funext (Sum.forall.2 ⟨fun _ => rfl, fun i => (congrFun b (.inr i)).symm⟩)]
    exact h
  · rw [ev, ev, abv_100, map_mul, map_mul, map_mul, map_pow, ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound, φ.map_det]
    rfl
end UniformPoints_1.PolynomialDescent_1

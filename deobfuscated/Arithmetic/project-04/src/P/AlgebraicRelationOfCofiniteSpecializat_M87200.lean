import P.PowerSeriesEvaluationCondition_M24435
import P.IsDependentOverSetMono_M79974

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.K.P
open MvPolynomial Finset AckermannBounds_1 Complex
attribute [local irreducible] exists_uniform_valuation_bound_of_is_algebraic

section
variable {K α β γ ι : Type} [Field K] [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K β] [WeightedAutomorphyFactor K γ] {R R' : ℕ} {f : α → β} {T : EvenAutomorphicFunctionConditions K} {t : Finset ι}
theorem mono (h : GeneratedDegreeBound K R f) (l : R ≤ R') : GeneratedDegreeBound K R' f := fun j => (h j).imp fun _ k => ⟨closed_projective_embedding_mono k.1 l, k.2⟩
theorem eqv_mono {w w'} {a a' : α} (h : Eqv T R' w a w' a') (l : R ≤ R') : Eqv T R w a w' a' :=
  fun P Q p q => h P Q (closed_projective_embedding_mono p l) (closed_projective_embedding_mono q l)
theorem is_symm_smul_single_zero {w w'} {a a' : α} (h : Eqv T R w a w' a') : Eqv T R w' a' w a := fun P Q p q => (h P Q p q).symm
theorem expression_bound_condition_mono {S : T.W → α → Prop} (h : expression_bound_condition T R S) (l : R ≤ R') : expression_bound_condition T R' S := fun _ _ _ _ e => h _ _ _ _ (eqv_mono e l)
theorem co (h : GeneratedDegreeBound K R f) (j) : GeneratedDegreeBound K R fun a => WeightedAutomorphyFactor.e (K := K) (f a) j := fun _ => h j
theorem of_fn_eq_sub_leading_term (h : ∀ j, GeneratedDegreeBound K R fun a => WeightedAutomorphyFactor.e (K := K) (f a) j) : GeneratedDegreeBound K R f := fun j => h j ()
theorem generated_degree_bound_id (l : 1 ≤ R) : GeneratedDegreeBound K R fun a : α => a := fun j => ⟨X j, zero_free_polydisc_variable l j, fun _ => (eval_X _).symm⟩
theorem algebraic_relation_of_cofinite_specializations {b : β} (h : dependent_automorphy_entries K R b) : GeneratedDegreeBound K R fun _ : α => b := fun j => ⟨C _, zero_free_polydisc_const (h j), fun _ => (eval_C _).symm⟩
theorem rel {f g : α → K} (h : GeneratedDegreeBound K R f) (k : GeneratedDegreeBound K R g) : expression_bound_condition T R fun w a => T.r w (f a) (g a) := fun w a w' a' e r => by
  obtain ⟨⟨P, p, h⟩, Q, q, k⟩ := h (), k ()
  exact (congrArg₂ _ (h a') (k a')).mpr ((e P Q p q).1 ((congrArg₂ _ (h a) (k a)).mp r))
theorem pol_100 {f : ι → α → K} (c : t.card ≤ R) (h : ∀ i ∈ t, GeneratedDegreeBound K R (f i)) : GeneratedDegreeBound K (exists_uniform_valuation_bound_of_is_algebraic^[4] R) fun a => ∑ i ∈ t, f i a := fun _ => by
  choose! P p e using fun i m => h i m ()
  exact ⟨_, monomial_sum_bound c p, fun a => (sum_congr rfl fun i m => e i m a).trans (map_sum (eval _) _ _).symm⟩
variable (n : smooth_transition_chain_rule K α ≤ R)
include n
theorem witt_filtration_finset_prod {f : ι → α → K} (c : t.card ≤ R) (h : ∀ i ∈ t, GeneratedDegreeBound K R (f i)) : GeneratedDegreeBound K (exists_uniform_valuation_bound_of_is_algebraic^[8] R) fun a => ∏ i ∈ t, f i a := fun _ => by
  choose! P p e using fun i m => h i m ()
  exact ⟨_, polynomial_bounds_prod n c p, fun a => (prod_congr rfl fun i m => e i m a).trans (map_prod (eval _) _ _).symm⟩
variable (n' : smooth_transition_chain_rule K β ≤ R) (l : 2 ≤ R) (h : GeneratedDegreeBound K R f)
include n' l h
theorem is_homogeneous_bind_bihomogeneous : ∃ φ : MvPolynomial (WeightedAutomorphyFactor.ι K β) K → MvPolynomial (WeightedAutomorphyFactor.ι K α) K, ∀ P, (ZeroFreePolydisc R P → ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[28] R) (φ P)) ∧
    ∀ a, ev (f a) P = ev a (φ P) := by
  choose P p e using h
  exact ⟨bind₁ P, fun Q => ⟨zero_free_polydisc_bind_1 n n' l p, fun a => (congrArg (eval · Q) (_root_.funext (e · a))).trans (eval₂Hom_bind₁ _ _ _ _).symm⟩⟩
theorem comp {g : β → γ} (k : GeneratedDegreeBound K R g) : GeneratedDegreeBound K (exists_uniform_valuation_bound_of_is_algebraic^[28] R) fun a => g (f a) := fun j =>
  let ⟨_, u⟩ := is_homogeneous_bind_bihomogeneous n n' l h; let ⟨P, p, e⟩ := k j; ⟨_, (u P).1 p, fun a => (e _).trans ((u P).2 a)⟩
theorem expression_bound_comp {S : T.W → β → Prop} (k : expression_bound_condition T R S) : expression_bound_condition T (exists_uniform_valuation_bound_of_is_algebraic^[28] R) fun w a => S w (f a) := fun w a w' a' e =>
  let ⟨_, u⟩ := is_homogeneous_bind_bihomogeneous n n' l h
  k _ _ _ _ fun P Q p q => by simpa only [(u _).2] using e _ _ ((u P).1 p) ((u Q).1 q)
end
theorem exists_rescaled_parameter_bounds {R : ℕ} (b : ContainsSpecialLinear_1 R) {k : ℕ} (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem cont_diff_and_polynomial_of_linear_generators (K : Type) [Field K] : field_valuation_hypothesis K := fun α β _ _ _ b n n' => ⟨generated_degree_bound_id (exists_rescaled_parameter_bounds b), fun j => generated_degree_bound_id (K := K) (α := α × β) (exists_rescaled_parameter_bounds b) (Sum.inl j),
  fun j => generated_degree_bound_id (K := K) (α := α × β) (exists_rescaled_parameter_bounds b) (Sum.inr j),
  fun _ => algebraic_relation_of_cofinite_specializations, fun _ _ _ _ h k => mono (comp n n' (exists_rescaled_parameter_bounds b) h k) (special_linear_small_rank b), fun _ _ _ c h => ⟨mono (pol_100 c h) (special_linear_small_rank b),
    mono (witt_filtration_finset_prod n c h) (special_linear_small_rank b)⟩, fun _ _ _ h k => expression_bound_condition_mono (expression_bound_comp n n' (exists_rescaled_parameter_bounds b) h k) (special_linear_small_rank b)⟩

theorem dependent_map {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) {R : ℕ} {z : K} (h : is_dependent_over_set R z) : is_dependent_over_set R (φ z) :=
  h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (Polynomial.aeval_algHom_apply φ.toIntAlgHom z P).trans (by rw [k.2.2.2, map_zero])⟩
theorem dependent_of_injective_map {K L : Type} [Field K] [CommRing L] [Nontrivial L] (φ : K →+* L) {R : ℕ} {z : K} (h : is_dependent_over_set R (φ z)) : is_dependent_over_set R z :=
  h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (map_eq_zero φ).1 ((Polynomial.aeval_algHom_apply φ.toIntAlgHom z P).symm.trans k.2.2.2)⟩
theorem dependent_of_quartic_eq_one {K : Type} [CommRing K] {R : ℕ} {z : K} (b : ContainsSpecialLinear_1 R) (c : ℕ) (l : c ≤ 16) (h : c * z ^ 4 = 1) : is_dependent_over_set R z := by
  have k : ∀ i, (Polynomial.monomial 4 (c : ℤ) - 1).coeff i = (if 4 = i then (c : ℤ) else 0) - if i = 0 then 1 else 0 := fun i => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_monomial, Polynomial.coeff_one]
  have := exists_rescaled_parameter_bounds b (k := 20)
  refine ⟨Polynomial.monomial 4 (c : ℤ) - 1, fun e => by simpa [e] using k 0, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i u => by
    rw [k, if_neg (by omega), if_neg (by omega), sub_zero], fun i => ?_, by simp [Polynomial.aeval_monomial, h]⟩
  rw [k, abs_le]
  split_ifs <;> omega
section
variable {α ι : Type} [WeightedAutomorphyFactor ℝ α] {R : ℕ} (b : ContainsSpecialLinear_1 R)
include b
theorem valuation_condition_of_dependence {z : ℂ} (h : is_dependent_over_set R z) : dependent_automorphy_entries ℝ (exists_uniform_valuation_bound_of_is_algebraic^[8] R) z := fun j => by
  have k : ∀ c : ℂ, 16 * c ^ 4 = 1 → is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[8] R) (z * c + starRingEnd ℂ (z * c)) := fun c u =>
    have := dependent_mul h (dependent_of_quartic_eq_one b 16 le_rfl u) (exists_rescaled_parameter_bounds b)
    dependent_add_1 this (dependent_map _ this) ((exists_rescaled_parameter_bounds b).trans (le_iterate_bounded_step 4 R))
  refine dependent_of_injective_map ofRealHom ?_
  fin_cases j
  · convert k (1 / 2) (by norm_num) using 1
    rw [add_conj]; exact congrArg ofReal (show z.re = _ by simp; ring)
  · convert k (-I / 2) (by rw [div_pow, neg_pow, I_pow_four]; norm_num) using 1
    rw [add_conj]; exact congrArg ofReal (show z.im = _ by simp; ring)
theorem generated_degree_bound_of_zero_free_polydisc {P : MvPolynomial (WeightedAutomorphyFactor.ι ℝ α) ℂ} (h : ZeroFreePolydisc R P) : GeneratedDegreeBound ℝ (exists_uniform_valuation_bound_of_is_algebraic^[8] R) fun a : α => eval (fun i => (WeightedAutomorphyFactor.e (K := ℝ) a i : ℂ)) P := fun j => by
  classical
  refine ⟨∑ m ∈ P.support, monomial m (WeightedAutomorphyFactor.e (K := ℝ) (P.coeff m) j), ⟨(totalDegree_finsetSum_le fun m u => (totalDegree_monomial_le _ _).trans
    ((le_totalDegree u).trans h.1)).trans (le_iterate_bounded_step _ _), fun m => ?_⟩, fun a => ?_⟩
  · simp only [coeff_sum, coeff_monomial, sum_ite_eq']
    split_ifs
    exacts [valuation_condition_of_dependence b (h.2 m) j, zero_is_dependent ((exists_rescaled_parameter_bounds b).trans (le_iterate_bounded_step _ _))]
  · simp only [ev, map_sum, eval_monomial]
    rw [eval_eq]
    simp only [← ofReal_pow, ← ofReal_prod]
    fin_cases j
    exacts [(re_sum _ _).trans (sum_congr rfl fun _ _ => re_mul_ofReal _ _), (im_sum _ _).trans (sum_congr rfl fun _ _ => im_mul_ofReal _ _)]
variable (n : smooth_transition_chain_rule ℝ α ≤ R)
include n
theorem toC {f : α → ℂ} (h : GeneratedDegreeBound ℝ R f) : ∃ P, ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[12] R) P ∧ ∀ a, f a = eval (fun i => (WeightedAutomorphyFactor.e (K := ℝ) a i : ℂ)) P := by
  choose P p e using h
  have k : ∀ j, ZeroFreePolydisc R (map ofRealHom (P j)) := fun j => ⟨(Finset.sup_mono (support_map_subset _ _)).trans (p j).1, fun m =>
    (coeff_map ofRealHom _ m).symm ▸ dependent_map _ ((p j).2 m)⟩
  refine ⟨∑ j : Fin 2, map ofRealHom (P j) * C (I ^ j.1), monomial_sum_bound (R := exists_uniform_valuation_bound_of_is_algebraic^[8] R) ((exists_rescaled_parameter_bounds b (k := 2)).trans (le_iterate_bounded_step 8 R)) fun j _ => zero_free_polydisc_mul_1 n (k j)
    (zero_free_polydisc_const (dependent_of_quartic_eq_one b 1 (by omega) (by rw [← pow_mul, mul_comm j.1, pow_mul]; simp))) (exists_rescaled_parameter_bounds b), fun a => ?_⟩
  have u : ∀ j, eval (fun i => (WeightedAutomorphyFactor.e (K := ℝ) a i : ℂ)) (map ofRealHom (P j)) = (WeightedAutomorphyFactor.e (K := ℝ) (f a) j : ℂ) := fun j => by
    rw [e, eval_map]; exact (eval₂_comp ofRealHom _ _).symm
  rw [Fin.sum_univ_two, map_add, map_mul, map_mul, u, u, eval_C, eval_C]
  exact (re_add_im (f a)).symm.trans (congrArg₂ _ (mul_one _).symm (congrArg _ (pow_one _).symm))
theorem generated_degree_bound_prod_1 {t : Finset ι} {f : ι → α → ℂ} (c : t.card ≤ R) (h : ∀ i ∈ t, GeneratedDegreeBound ℝ R (f i)) :
    GeneratedDegreeBound ℝ (exists_uniform_valuation_bound_of_is_algebraic^[28] R) fun a => ∏ i ∈ t, f i a := by
  choose! P p e using fun i m => toC b n (h i m)
  simpa only [map_prod, ← Function.iterate_add_apply, fun a => prod_congr rfl fun i m => e i m a] using
    generated_degree_bound_of_zero_free_polydisc (b.trans ((le_iterate_bounded_step 12 R).trans (le_iterate_bounded_step 8 _))) (polynomial_bounds_prod (n.trans (le_iterate_bounded_step 12 R)) (c.trans (le_iterate_bounded_step 12 R)) p)
end
class CompatibleRealComplexCoordinates (α : Type) [WeightedAutomorphyFactor ℂ α] [WeightedAutomorphyFactor ℝ α] : Prop where
  a : ∀ j b, ∃ j', ∀ x : α, WeightedAutomorphyFactor.e (K := ℝ) (WeightedAutomorphyFactor.e (K := ℂ) x j) b = WeightedAutomorphyFactor.e (K := ℝ) x j'
  b : ∀ j', ∃ j b, ∀ x : α, WeightedAutomorphyFactor.e (K := ℝ) (WeightedAutomorphyFactor.e (K := ℂ) x j) b = WeightedAutomorphyFactor.e (K := ℝ) x j'
section
variable {α β σ τ : Type} [WeightedAutomorphyFactor ℂ α] [WeightedAutomorphyFactor ℝ α] [u : CompatibleRealComplexCoordinates α] [Fintype σ] [Fintype τ] {R : ℕ}
instance : CompatibleRealComplexCoordinates ℂ := ⟨fun _ b => ⟨b, fun _ => rfl⟩, fun b => ⟨(), b, fun _ => rfl⟩⟩
instance : CompatibleRealComplexCoordinates Unit := ⟨(·.elim), (·.elim)⟩
instance [WeightedAutomorphyFactor ℂ β] [WeightedAutomorphyFactor ℝ β] [v : CompatibleRealComplexCoordinates β] : CompatibleRealComplexCoordinates (α × β) := ⟨Sum.rec (fun j b => (u.a j b).elim fun k e => ⟨.inl k, (e ·.1)⟩) fun j b => (v.a j b).elim fun k e => ⟨.inr k, (e ·.2)⟩,
  Sum.rec (fun k => let ⟨j, b, e⟩ := u.b k; ⟨.inl j, b, (e ·.1)⟩) fun k => let ⟨j, b, e⟩ := v.b k; ⟨.inr j, b, (e ·.2)⟩⟩
instance : CompatibleRealComplexCoordinates (σ → α) := ⟨fun j b => (u.a j.2 b).elim fun k e => ⟨(j.1, k), fun x => e (x j.1)⟩,
  fun k => let ⟨j, b, e⟩ := u.b k.2; ⟨(k.1, j), b, fun x => e (x k.1)⟩⟩
instance : CompatibleRealComplexCoordinates (Matrix σ τ α) := inferInstanceAs (CompatibleRealComplexCoordinates (σ → τ → α))
variable (b : ContainsSpecialLinear_1 R) (n' : smooth_transition_chain_rule ℂ α ≤ R) (n : smooth_transition_chain_rule ℝ α ≤ R)
include b n n'
theorem generated_degree_bound_of_free_polydisc {P : MvPolynomial (WeightedAutomorphyFactor.ι ℂ α) ℂ} (h : ZeroFreePolydisc R P) : GeneratedDegreeBound ℝ (exists_uniform_valuation_bound_of_is_algebraic^[48] R) fun a : α => ev a P := by
  choose Q q e using fun j => toC b n (f := fun a : α => WeightedAutomorphyFactor.e (K := ℂ) a j) fun c => (u.a j c).elim fun k e =>
    ⟨X k, zero_free_polydisc_variable (exists_rescaled_parameter_bounds b) k, fun a => (e a).trans (eval_X _).symm⟩
  have l := le_iterate_bounded_step 12 R
  exact (congrArg _ (_root_.funext fun a => (congrArg (eval · P) (_root_.funext (e · a))).trans (eval₂Hom_bind₁ _ _ _ _).symm)).mpr
    (generated_degree_bound_of_zero_free_polydisc (b.trans (l.trans (le_iterate_bounded_step 28 _))) (zero_free_polydisc_bind_1 (n.trans l) (n'.trans l) ((exists_rescaled_parameter_bounds b).trans l) q (closed_projective_embedding_mono h l)))
theorem siegel_lattice_integrality [WeightedAutomorphyFactor ℂ β] [WeightedAutomorphyFactor ℝ β] [v : CompatibleRealComplexCoordinates β] {f : α → β} (h : GeneratedDegreeBound ℂ R f) : GeneratedDegreeBound ℝ (exists_uniform_valuation_bound_of_is_algebraic^[48] R) f := fun k =>
  let ⟨j, c, e⟩ := v.b k; let ⟨_, p, q⟩ := h j
  (generated_degree_bound_of_free_polydisc b n' n p c).imp fun _ r => ⟨r.1, fun a => ((e _).symm.trans (congrArg (WeightedAutomorphyFactor.e (K := ℝ) · c) (q a))).trans (r.2 a)⟩
theorem pointed_differential_algebra_of_automorphy {S : α → Prop} (h : bounded_automorphy_condition R S) : PointedDifferentialAlgebra (exists_uniform_valuation_bound_of_is_algebraic^[48] R) S := fun _ a _ a' e => h () a () a' fun P Q p q => by
  have k : ∀ {a a' : α}, Eqv complex_series_value (exists_uniform_valuation_bound_of_is_algebraic^[48] R) () a () a' → ev a P = ev a Q → ev a' P = ev a' Q := fun e r => (WeightedAutomorphyFactor.e (K := ℝ)).injective
    (_root_.funext fun c => le_antisymm (rel (T := complex_series_value) (co (generated_degree_bound_of_free_polydisc b n' n p) c) (co (generated_degree_bound_of_free_polydisc b n' n q) c) _ _ _ _ e (congrArg (WeightedAutomorphyFactor.e · c) r).le)
      (rel (T := complex_series_value) (co (generated_degree_bound_of_free_polydisc b n' n q) c) (co (generated_degree_bound_of_free_polydisc b n' n p) c) _ _ _ _ e (congrArg (WeightedAutomorphyFactor.e · c) r).ge))
  exact ⟨k e, k (is_symm_smul_single_zero e)⟩
end
theorem valuation_condition_of_automorphy {α : Type} [WeightedAutomorphyFactor ℂ α] {R : ℕ} (b : ContainsSpecialLinear_1 R) (n' : smooth_transition_chain_rule ℂ α ≤ R) {S : α → Prop} (h : bounded_automorphy_condition R S) : valuation_subring_family_condition (exists_uniform_valuation_bound_of_is_algebraic^[12] R) fun _ => S := fun O a O' a' e => h () a () a' fun P Q p q => by
  have l := le_iterate_bounded_step 8 R
  have k : ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[4] (exists_uniform_valuation_bound_of_is_algebraic^[8] R)) (∑ i, cond i P (C ((-1 : ℤ) : ℂ) * Q)) := monomial_sum_bound ((exists_rescaled_parameter_bounds b (k := 2)).trans l)
    fun | true, _ => closed_projective_embedding_mono p l | false, _ => zero_free_polydisc_mul_1 n' (zero_free_polydisc_const (exists_int_eq_coordinate (by simpa using exists_rescaled_parameter_bounds b (k := 1)) (exists_rescaled_parameter_bounds b))) q (exists_rescaled_parameter_bounds b)
  have := e _ _ k (zero_free_polydisc_const (zero_is_dependent ((exists_rescaled_parameter_bounds b).trans (le_iterate_bounded_step 12 R))))
  simpa [complex_automorphic_norm, period_point_functional, ev, add_neg_eq_zero] using this
theorem uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2 := fun σ _ R S b n h => by
  have n' : smooth_transition_chain_rule ℂ (σ → ℂ) ≤ R := (Fintype.card_prod σ Unit).trans_le (by simpa using n)
  refine ⟨expression_bound_condition_mono (pointed_differential_algebra_of_automorphy (b.trans (translated_subobject_le R)) (n'.trans (translated_subobject_le R)) ((Fintype.card_prod σ (Fin 2)).trans_le (mat_101 n (exists_rescaled_parameter_bounds b (k := 2))))
    (expression_bound_condition_mono h (translated_subobject_le R))) (special_linear_small_rank (k := 49) b), expression_bound_condition_mono (valuation_condition_of_automorphy b n' h) (special_linear_small_rank b), fun τ f x => h () x () _ fun P Q p q => ?_⟩
  have k : ∀ P, ZeroFreePolydisc R P → ev (τ ∘ x) P = τ (ev x P) := fun P p => by
    simp only [ev, eval_eq, map_sum, map_mul, map_prod, map_pow, f _ (p.2 _)]; rfl
  rw [k P p, k Q q]
  exact τ.injective.eq_iff.symm
theorem le_expanded_bound_of_level_le (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k R
theorem exists_dual_coordinate_matrix (exists_bounded_degree_coefficients : power_series_valuation_extension_principle) (definable_coordinate_bounds : local_valuation_condition_9) : span_of_bounded_automorphy := fun σ _ R U b n h => by
  classical
  have n' : smooth_transition_chain_rule ℂ (σ → ℂ) ≤ R := (Fintype.card_prod σ Unit).trans_le (by simpa using n)
  have exists_unit_intertwiner_2 : GeneratedDegreeBound ℂ R (Prod.snd : Unit × (σ → ℂ) → _) := fun j => generated_degree_bound_id (K := ℂ) (α := Unit × (σ → ℂ)) (exists_rescaled_parameter_bounds b) (Sum.inr j)
  have is_term_eval_section : ∀ i (c : ℤ), |c| ≤ 1 → bounded_automorphy_condition (A 1 R) fun p : Unit × (σ → ℂ) => p.2 i = c := fun i c u => expression_bound_condition_mono (rel (T := period_point_functional) (co exists_unit_intertwiner_2 (i, ()))
    (algebraic_relation_of_cofinite_specializations fun _ => exists_int_eq_coordinate (u.trans (by exact_mod_cast exists_rescaled_parameter_bounds b (k := 1))) (exists_rescaled_parameter_bounds b))) (le_expanded_bound_of_level_le 1 R)
  refine le_antisymm (fun x m => ?_) (Submodule.span_le.2 fun _ k => k.1)
  induction hs : (univ.filter (x · ≠ 0)) using Finset.strongInduction generalizing x with | _ s ih
  obtain rfl | z := em (x = 0)
  · exact zero_mem _
  obtain ⟨i, z⟩ := Function.ne_iff.1 z
  obtain ⟨y, ⟨u, v, w⟩, r⟩ := (exists_bounded_degree_coefficients Unit (σ → ℂ) _ (b.trans (le_expanded_bound_of_level_le 1 R)) (Nat.zero_le _) (n'.trans (le_expanded_bound_of_level_le 1 R))
    (fun _ p => p.2 ∈ U ∧ p.2 i = (1 : ℤ) ∧ ∀ j, x j = 0 → p.2 j = (0 : ℤ)) (fun _ _ _ _ e k => ⟨expression_bound_condition_mono (expression_bound_comp
      ((Fintype.card_sum (α := Empty)).trans_le ((zero_add _).trans_le n')) n' (exists_rescaled_parameter_bounds b) exists_unit_intertwiner_2 h) (special_linear_small_rank b) _ _ _ _ e k.1,
      is_term_eval_section i 1 le_rfl _ _ _ _ e k.2.1, fun j o => is_term_eval_section j 0 zero_le_one _ _ _ _ e (k.2.2 j o)⟩) () () ((x i)⁻¹ • x)
        ⟨U.smul_mem _ m, by simpa using inv_mul_cancel₀ z, fun j o => by simp [o]⟩).1
  have l := (le_expanded_bound_of_level_le 1 R).trans (le_expanded_bound_of_level_le 2 _)
  rw [← sub_add_cancel x (x i • y)]
  refine add_mem (ih _ (hs ▸ (ssubset_iff_of_subset fun j o => ?_).2 ⟨i, by simpa using z, by simp [show y i = _ from v]⟩) _
    (sub_mem m (U.smul_mem _ u)) rfl) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, fun j => is_dependent_over_set_mono_1
      (definable_coordinate_bounds.1 Unit _ _ (b.trans l) (Nat.zero_le _) (n'.trans l) () y (·.elim) r j) (le_expanded_bound_of_level_le 1 _)⟩))
  exact mem_filter.2 ⟨mem_univ j, fun k => (mem_filter.1 o).2 (by simp [k, show y j = _ from w j k])⟩

end PolynomialMethods.K.P

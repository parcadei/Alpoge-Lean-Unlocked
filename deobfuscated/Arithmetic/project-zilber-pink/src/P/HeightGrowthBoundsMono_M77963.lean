import P.ExistsBoundedAnnihilatorOfAeval_M35780
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.ExistsMonicDivisionDegreeBound_M25418
import P.DifferentialGeneratingSystem_M06210

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Filter K
variable {D : IsHypersurfacePresentation} {R a a' b i j k n : ℕ} {F : ℕ → ℕ}

theorem weight_condition_mono {K β : Type} [Field K] [WeightedAutomorphyFactor K β] {x : β} (h : dependent_automorphy_entries K a x) (l : a ≤ b) : dependent_automorphy_entries K b x := fun j => AckermannBounds_1.is_dependent_over_set_mono_1 (h j) l
theorem height_growth_bounds_mono_1 (h : HeightGrowthBounds D a) (l : a ≤ b) : HeightGrowthBounds D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, weight_condition_mono h.2.2 l⟩
theorem sq_le_sq_add_error {σ τ : Type} {α : Matrix σ τ ℚ} (h : IteratedIdealBounds a α) (l : a ≤ b) : IteratedIdealBounds b α := fun i j => AckermannBounds_1.is_dependent_over_set_mono_1 (h i j) l
theorem quadratic_form_le_of_wronskian_bound {γ : matrix_transformation_group n} (h : Adj_101 a γ) (l : a ≤ b) : Adj_101 b γ := fun i j => (h i j).imp (·.trans (Nat.cast_le.2 l)) (·.trans (Nat.cast_le.2 l))
theorem tangent_size_mono {α : transform_compatible D.n ℚ} (h : tangent_size D a α) (l : a ≤ b) : tangent_size D b α := ⟨h.1, sq_le_sq_add_error h.2 l⟩
theorem weierstrass_bound_mono (l : a ≤ b) : polar_bilinear_form D a ⊆ polar_bilinear_form D b := fun _ h => ⟨h.1, h.2.trans (Nat.cast_le.2 l)⟩
theorem bounded_projection_data_mono {c : D.CompactDomainData} (h : BoundedProjectionData a c) (l : a ≤ b) : BoundedProjectionData b c := ⟨fun j i => (h.N j i).trans (Nat.cast_le.2 l),
  h.K.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.transfer_invariant_valuation_predicate.imp fun _ k => ⟨fun i => sq_le_sq_add_error (k.1 i) l, k.2⟩⟩

theorem height_growth_bounds_iterate (g : GradedFractionGenerators F) (h : HeightGrowthBounds D R) (j : ℕ) : HeightGrowthBounds D (F^[j] R) := height_growth_bounds_mono_1 h (J.iterate_le_succ_level g j.zero_le R)
theorem iterate_mono_3 (g : GradedFractionGenerators F) (R : ℕ) (h : j + 9 * i ≤ 9 * k := by omega) : A j (F^[i] R) ≤ F^[k] R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : i ≤ k)
  rw [Function.iterate_add_apply]
  exact generated_subring_le g (by omega) _
theorem iterate_le_of_le_ninety_nine (g : GradedFractionGenerators F) (l : mem_succ_of_bounded_iteration F R ≤ b) (h : j ≤ 99 := by omega) : F^[j] R ≤ b := (J.iterate_le_succ_level g h R).trans l
theorem valuation_derivation_principle.at {P} (h : valuation_derivation_principle F P) (g : GradedFractionGenerators F) (s : HeightGrowthBounds D R) (i j : ℕ) (l : i < j := by omega) : P D (F^[i] R) (F^[j] R) :=
  h D _ _ (height_growth_bounds_iterate g s i) ((Function.iterate_succ_apply' F i R).ge.trans (J.iterate_le_succ_level g l R))

section
variable {E E' : Type} [SeminormedAddGroup E] [SeminormedAddGroup E'] {y : E} {y' : E'}
theorem one_le_mul_one_add_norm (h : 1 ≤ b) : 1 ≤ b * (1 + ‖y‖) := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 h) (le_add_of_nonneg_right (norm_nonneg _))
theorem one_le_aeval_annihilator_bound : 1 ≤ exi_101 b y := b.eq_zero_or_pos.elim (· ▸ (pow_zero _).ge) fun h => one_le_pow₀ (one_le_mul_one_add_norm h)
theorem annihilator_bound_pos : 0 < exi_101 b y := one_pos.trans_le one_le_aeval_annihilator_bound
theorem scaled_norm_pow_le (l : k ≤ b) : (b * (1 + ‖y‖)) ^ k ≤ exi_101 b y :=
  b.eq_zero_or_pos.elim (fun h => by subst h; rw [Nat.le_zero.1 l]; rfl) fun h => pow_le_pow_right₀ (one_le_mul_one_add_norm h) l
theorem annihilator_bound_le_pow (l : a ≤ b) : exi_101 a y ≤ (b * (1 + ‖y‖)) ^ a := by unfold exi_101; gcongr
theorem annihilator_bound_mono (l : a ≤ b) : exi_101 a y ≤ exi_101 b y := (annihilator_bound_le_pow l).trans (scaled_norm_pow_le l)
theorem mul_one_add_norm_le_annihilator_bound (h : 1 ≤ b) : b * (1 + ‖y‖) ≤ exi_101 b y := (pow_one _).ge.trans (scaled_norm_pow_le h)
theorem le_annihilator_bound (h : 1 ≤ b) : b ≤ exi_101 b y := (le_mul_of_one_le_right b.cast_nonneg (le_add_of_nonneg_right (norm_nonneg _))).trans (mul_one_add_norm_le_annihilator_bound h)
theorem sum_compl_map_mul (l : a + a' ≤ b) : exi_101 a y * exi_101 a' y ≤ exi_101 b y :=
  (mul_le_mul (annihilator_bound_le_pow (by omega)) (annihilator_bound_le_pow (by omega)) annihilator_bound_pos.le (by positivity)).trans ((pow_add _ _ _).ge.trans (scaled_norm_pow_le l))
theorem annihilator_pow_le (l : a * (k + 1) ≤ b) : exi_101 a y ^ k ≤ exi_101 b y :=
  (pow_le_pow_left₀ annihilator_bound_pos.le (annihilator_bound_le_pow (by nlinarith)) k).trans ((pow_mul _ _ _).ge.trans (scaled_norm_pow_le (by nlinarith)))
theorem annihilator_bound_antitone (h : ‖y'‖ ≤ ‖y‖) : exi_101 b y' ≤ exi_101 b y := by unfold exi_101; gcongr
theorem annihilator_bound_mono_1 (h : ‖y'‖ ≤ exi_101 a y) (l : (a + 2 * a' + 1) * (a' + 1) ≤ b) : exi_101 a' y' ≤ exi_101 b y := by
  refine le_trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ (sum_compl_map_mul (a := 2 * a' + 1) (a' := a) (by omega))) a') (annihilator_pow_le l)
  have := le_annihilator_bound (y := y) (b := 2 * a' + 1) (by omega)
  have u := one_le_aeval_annihilator_bound (y := y) (b := a)
  push_cast at this
  nlinarith [mul_le_mul_of_nonneg_left h a'.cast_nonneg, mul_le_mul_of_nonneg_left u a'.cast_nonneg]
theorem valuation_entry_le_factor_mul_norm_sq (h : ‖y‖ ≤ a) (l : (a' * (1 + a)) ^ a' ≤ b) : exi_101 a' y ≤ b :=
  le_trans (by unfold exi_101; push_cast; gcongr) (Nat.cast_le.2 l)
end

variable (B : ContainsSpecialLinear_1 R)
include B
theorem prime_of_automorphism_compatibility {S : ℝ → Prop} (h : PointedDifferentialAlgebra R S) (e : ∀ᶠ u in atTop, S u) (l : A 1 R ≤ b) {u : ℝ} (k : b ≤ u := by rfl) : S u :=
  (box_parametrization_principle.difference_eq_sum_self_pairings R B).1 S h e.frequently u ((Nat.cast_le.2 l).trans k)
theorem polynomial_threshold_of_mono {S : ℝ × ℝ → Prop} (h : PointedDifferentialAlgebra R S) (e : ∀ t, ∀ᶠ u in atTop, S (t, u)) (m : ∀ t t' u, 0 ≤ t → t ≤ t' → S (t', u) → S (t, u))
    (l : A 1 R ≤ b) {t u : ℝ} (t0 : 0 ≤ t) (k : (b * (1 + t)) ^ b ≤ u) : S (t, u) := by
  have evr_100 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 ((NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by omega)).trans l)
  refine m t (b * (1 + t)) u t0 (by nlinarith) ((box_parametrization_principle.difference_eq_sum_self_pairings R B).2 S h _ ((Nat.cast_le.2 l).trans (by nlinarith)) (e _).frequently u ?_)
  exact (pow_le_pow_right₀ (by nlinarith) l).trans k
theorem valuation_parameter_of_projector {K β : Type} [Field K] [WeightedAutomorphyFactor K β] {T : EvenAutomorphicFunctionConditions K} (w : automorphic_norm_condition_1 T) (v : T.W) (c : smooth_transition_chain_rule K β ≤ R) {S : β → Prop} (h : expression_bound_condition T R fun _ => S)
    (r : ∀ x : β, ArithmeticProjectorData K (A 4 R) () x → dependent_automorphy_entries K (A 5 R) x) {x : β} (m : S x) :
    (∃ x', S x' ∧ dependent_automorphy_entries K (A 5 R) x') ∧ ({x | S x}.Countable → dependent_automorphy_entries K (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) := by
  have : ScaleDominates (coordinate_row_pairing B) (smooth_transition_chain_rule K β) 0 := ⟨c⟩
  obtain ⟨⟨x', p, q⟩, u⟩ := w Unit β _ (NumberFieldPolynomials_5.exi_138 B) (o097893 (coordinate_row_pairing B) _ 2) (o097893 (coordinate_row_pairing B) _ 2) (fun _ p => S p.2)
    ((HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing B) h).comp (Unit × β) Prod.snd _).up.h v () x m
  exact ⟨⟨x', p, r _ q⟩, fun k => ⟨r _ (u k).1, NumberFieldPolynomials_5.up (j := 4) (u k).2⟩⟩
theorem exists_bounded_witness_and_card_bound {β : Type} [WeightedAutomorphyFactor ℝ β] (c : smooth_transition_chain_rule ℝ β ≤ R) {S : β → Prop} (h : PointedDifferentialAlgebra R S) {x : β} (m : S x) :
    (∃ x', S x' ∧ dependent_automorphy_entries ℝ (A 5 R) x') ∧ ({x | S x}.Countable → dependent_automorphy_entries ℝ (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) :=
  valuation_parameter_of_projector B box_parametrization_principle.number_field_valuation_condition_holds_8 () c h (fun x => box_parametrization_principle.weighted_vanishing_transfer.2.1 Unit β _ (NumberFieldPolynomials_5.exi_138 B) (o097893 (coordinate_row_pairing B) _ 4) (NumberFieldPolynomials_5.polynomial_sum_range_bound c) () x (·.elim)) m
theorem exists_parameter_and_card_bound {β : Type} [WeightedAutomorphyFactor ℂ β] (c : smooth_transition_chain_rule ℂ β ≤ R) {S : β → Prop} (h : bounded_automorphy_condition R S) {x : β} (m : S x) :
    (∃ x', S x' ∧ dependent_automorphy_entries ℂ (A 5 R) x') ∧ ({x | S x}.Countable → dependent_automorphy_entries ℂ (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) :=
  valuation_parameter_of_projector B box_parametrization_principle.polynomial_methods_valuation_extension_principle () c h (fun x => box_parametrization_principle.weighted_vanishing_transfer.1 Unit β _ (NumberFieldPolynomials_5.exi_138 B) (o097893 (coordinate_row_pairing B) _ 4) (NumberFieldPolynomials_5.polynomial_sum_range_bound c) () x (·.elim)) m

end PolynomialMethods.multivariate_polynomial_condition_29

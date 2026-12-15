module

public import P.ExistsUniformTraceBound_M92157
public import P.EqOfAgreeOnFinset_M59895
import P.WeightedSumOnCountFibre_M13762
import P.MatrixGroupDataComparison_M81776
import P.ExpSumLeOfScaleLe_M48865

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations
open Flat (half_support_integral)

def flat_compatible (F F' : Flat) : Prop :=
  ∀ x : IsCompatibleSplitIndex double_block_equiv, F'.val x = F.val { x with y := fun v => dual_block (x.y v) }

def FiniteVariableFamily.variable_family_compatibility (a : FiniteVariableFamily) {M : Type} (S : Finset a.V) (c : ∀ v, a.X v → M) : Prop :=
  ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

namespace FiniteVariableFamily
variable (F : Flat) {G : ℝ} {a b c : FiniteVariableFamily}

private theorem prod_scaled_conjugates_eq_minpoly {V : Type} [Fintype V] [DecidableEq V] (y : V → double_block_equiv) : F.g y = half_support_integral y := by
  cases isEmpty_or_nonempty V
  · rw [MonotoneTensorFunctional.g, F.number_field_polynomial_of_local_data] <;> simp [Flat.half_support_integral]
  · exact F.eval_eq_half_support_integral y

theorem ex_nonneg (G : ℝ) (a : FiniteVariableFamily) : 0 ≤ a.ex F G := by
  unfold ex; split_ifs <;> positivity

theorem ex_eq_exp_of_ne_zero (G : ℝ) (h : a.T ≠ 0) : a.ex F G = Real.exp (a.is_analytic_over_of_involution_preserving F / G) := by
  simp [ex, h]
theorem ex_eq_zero_of_scale_eq_zero (G : ℝ) (h : a.T = 0) : a.ex F G = 0 := by
  simp [ex, h]

theorem ex_le_mul_exp_of_le (hG : 0 < G) {s : ℝ} (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.is_analytic_over_of_involution_preserving F ≤ b.is_analytic_over_of_involution_preserving F + s) :
    a.ex F G ≤ b.ex F G * Real.exp (s / G) := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_of_scale_eq_zero F G ha]; exact mul_nonneg (ex_nonneg F G b) (Real.exp_pos _).le
  obtain ⟨hb, hle⟩ := h ha
  rw [ex_eq_exp_of_ne_zero F G ha, ex_eq_exp_of_ne_zero F G hb, ← Real.exp_add, Real.exp_le_exp, ← add_div]
  gcongr

theorem exponent_mono (hG : 0 < G) (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.is_analytic_over_of_involution_preserving F ≤ b.is_analytic_over_of_involution_preserving F) :
    a.ex F G ≤ b.ex F G := by
  simpa using ex_le_mul_exp_of_le F hG (s := 0) (by simpa using h)

theorem one_le_ex (G : ℝ) (h : a.T ≠ 0) : 0 < a.ex F G := by
  rw [ex_eq_exp_of_ne_zero F G h]; exact Real.exp_pos _
theorem exponent_change_divisor (hG : 0 < G) {G' : ℝ} (hG' : 0 < G') (a : FiniteVariableFamily) :
    a.ex F G' = a.ex F G ^ (G / G') := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_of_scale_eq_zero F _ ha, ex_eq_zero_of_scale_eq_zero F _ ha, Real.zero_rpow (div_pos hG hG').ne']
  rw [ex_eq_exp_of_ne_zero F _ ha, ex_eq_exp_of_ne_zero F _ ha, ← Real.exp_mul]
  congr 1; field_simp

theorem linear_forms_up (a : FiniteVariableFamily) (c : ℝ) : (a.up c).is_analytic_over_of_involution_preserving F = a.is_analytic_over_of_involution_preserving F + c := by
  exact (add_assoc _ _ _).symm
theorem ex_up_eq_int_cast (a : FiniteVariableFamily) (c : ℝ) : (a.up c).ex F G = Real.exp (c / G) * a.ex F G := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_of_scale_eq_zero F G ha, ex_eq_zero_of_scale_eq_zero F G (a := a.up c) ha, mul_zero]
  rw [ex_eq_exp_of_ne_zero F G ha, ex_eq_exp_of_ne_zero F G (a := a.up c) ha, linear_forms_up, ← Real.exp_add, add_div,
    add_comm]

theorem labelled_configuration_relation.exists_root_reflection_matrix (a : FiniteVariableFamily) : a.labelled_configuration_relation a := Relation.ReflTransGen.refl
theorem labelled_configuration_relation.trans (h : a.labelled_configuration_relation b) (h' : b.labelled_configuration_relation c) : a.labelled_configuration_relation c := Relation.ReflTransGen.trans h h'
theorem SiegelGeneratorStep.prime_degree_bounds_map_cast_int_matrix (h : a.SiegelGeneratorStep b) : a.labelled_configuration_relation b := Relation.ReflTransGen.single h

theorem labelled_configuration_relation.transfer_of_product_factorization (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.norm_sum_le_homogeneous_card z ≤ b.norm_sum_le_homogeneous_card fun v => r v (z (h v))) : a.labelled_configuration_relation b :=
  (FiniteFamilies_4.SiegelGeneratorStep.transfer_of_product_factorization h hy f r hT hw).prime_degree_bounds_map_cast_int_matrix

private theorem labelled_configuration_relation.both (h : a.labelled_configuration_relation b) (h0 : a.T ≠ 0) : b.T ≠ 0 ∧ a.is_analytic_over_of_involution_preserving F ≤ b.is_analytic_over_of_involution_preserving F := by
  induction h with
  | refl => exact ⟨h0, le_rfl⟩
  | tail _ hs ih =>
    exact ⟨FiniteFamilies_4.SiegelGeneratorStep.local_factor_congruence hs ih.1, ih.2.trans (FiniteFamilies_4.SiegelGeneratorStep.linear_forms_le_twice_bound F hs ih.1)⟩

theorem labelled_configuration_relation.linear_forms_le_twice_bound (h : a.labelled_configuration_relation b) (h0 : a.T ≠ 0) : a.is_analytic_over_of_involution_preserving F ≤ b.is_analytic_over_of_involution_preserving F := (h.both F h0).2
theorem labelled_configuration_relation.ex_le_exp_mul (h : a.labelled_configuration_relation b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  exponent_mono F hG (h.both F)
theorem PolynomialGrowthFiltration.ex_le_exp_mul (h : a.PolynomialGrowthFiltration b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  exponent_mono F hG fun h0 =>
    ⟨FiniteFamilies_4.PolynomialGrowthFiltration.local_factor_congruence h h0, FiniteFamilies_4.PolynomialGrowthFiltration.linear_forms_le_twice_bound F h h0⟩

theorem degree_mul_of_ne_zero (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).is_analytic_over_of_involution_preserving F = a.is_analytic_over_of_involution_preserving F + b.is_analytic_over_of_involution_preserving F :=
  FiniteFamilies_4.degree_mul_of_ne_zero F ha hb
theorem exp_mul_of_sq_mul_eq_zero (a b : FiniteVariableFamily) : (a.mul b).ex F G = a.ex F G * b.ex F G := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_of_scale_eq_zero F G ha, zero_mul, ex_eq_zero_of_scale_eq_zero]
    funext z; show a.T _ * b.T _ = (0 : ℚ); rw [ha]; exact zero_mul _
  by_cases hb : b.T = 0
  · rw [ex_eq_zero_of_scale_eq_zero F G hb, mul_zero, ex_eq_zero_of_scale_eq_zero]
    funext z; show a.T _ * b.T _ = (0 : ℚ); rw [hb]; exact mul_zero _
  rw [ex_eq_exp_of_ne_zero F G ha, ex_eq_exp_of_ne_zero F G hb,
    ex_eq_exp_of_ne_zero F G (FiniteFamilies_4.mul_ne_zero_of_regular ha hb), degree_mul_of_ne_zero F ha hb, add_div, Real.exp_add]

theorem support_integral_log_card {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M]
    (y : V → double_block_equiv) : (exists_adjoin_coeffs_of_valuation_cover M y).is_analytic_over_of_involution_preserving F = half_support_integral y * Real.log (Fintype.card M) := by
  classical
  have hT : (exists_adjoin_coeffs_of_valuation_cover M y).T = finite_product_integrality univ := by
    funext (z : V → M); simp only [exists_adjoin_coeffs_of_valuation_cover, finite_product_integrality]
    congr 1; exact propext ⟨fun h u _ v _ => h u v, fun h u v => h u (mem_univ _) v (mem_univ _)⟩
  have h0 : (exists_adjoin_coeffs_of_valuation_cover M y).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => Classical.arbitrary M,
    (by simp [hT, finite_product_integrality] : (exists_adjoin_coeffs_of_valuation_cover M y).T (fun _ => Classical.arbitrary M) = 1).trans_ne one_ne_zero⟩
  rw [is_analytic_over_of_involution_preserving, show (exists_adjoin_coeffs_of_valuation_cover M y).wt = 0 from rfl, BoundedTensorFunctional.tensor_size_zero _ h0, hT]
  exact (add_zero _).trans ((F.exists_adjoin_coeffs_of_valuation_cover (A := M) y).trans (by rw [prod_scaled_conjugates_eq_minpoly]))

theorem ex_sum_le_sum {ι : Type} [Fintype ι] (a : FiniteVariableFamily) (T : ι → (∀ v, a.X v) → ℚ) (hG : 0 < G)
    (h : half_support_integral a.y ≤ G) : (a.restrict_ultrascale (∑ i, T i)).ex F G ≤ ∑ i, (a.restrict_ultrascale (T i)).ex F G := by
  by_cases hs : ∑ i, T i = 0
  · exact (ex_eq_zero_of_scale_eq_zero (a := a.restrict_ultrascale _) F G hs).trans_le (sum_nonneg fun i _ => ex_nonneg F G _)
  have e : ∀ U, U ≠ 0 → (a.restrict_ultrascale U).ex F G =
      Real.exp ((canonical_tensor_functional F.toMonotoneTensorFunctional a.y).weighted_tensor_size U a.wt / G) * Real.exp (a.wei_121 / G) := fun U hU => by
    rw [ex_eq_exp_of_ne_zero F G hU, ← Real.exp_add, ← add_div]; rfl
  rw [e _ hs]
  refine (mul_le_mul_of_nonneg_right (BoundedTensorFunctional.exp_weighted_tensor_size_sum_le _ T a.wt (by simpa [canonical_tensor_functional, prod_scaled_conjugates_eq_minpoly] using h)
    hG hs) (Real.exp_pos _).le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun m hm => (e _ (mem_filter.1 hm).2).ge).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => ex_nonneg F G _

open Classical in
theorem fiber_ex_bound {M : Type} [Fintype M] (a : FiniteVariableFamily) (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : a.variable_family_compatibility S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (hG : 0 < G) (h : G ≤ half_support_integral fun v : S => a.y v) :
    ∑ m, (a.restrict_ultrascale fun x => if c v₀ (x v₀) = m then a.T x else 0).ex F G ≤ a.ex F G := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_of_scale_eq_zero F G ha]
    exact (sum_eq_zero fun m _ => ex_eq_zero_of_scale_eq_zero F G (by
      funext x; show ite _ _ _ = (0 : ℚ); split_ifs <;> [exact congr_fun ha x; rfl])).le
  rw [ex_eq_exp_of_ne_zero F G ha, ← Fintype.sum_subtype_add_sum_subtype
    (fun m => (fun x => if c v₀ (x v₀) = m then a.T x else 0) = 0)]
  rw [Fintype.sum_eq_zero _ fun m => ex_eq_zero_of_scale_eq_zero F G m.2, zero_add]
  exact (sum_congr rfl fun m _ => ex_eq_exp_of_ne_zero F G m.2).trans_le
    (FiniteFamilies_4.constant_on_fiber_estimate F a S c hc h₀ hG h Subtype.val (fun i => i.2) Subtype.val_injective)

theorem extension_cost_le {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : FiniteVariableFamily) (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : a.variable_family_compatibility S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (q : Q → double_block_equiv) (hG : 0 < G) :
    (a.variable_condition_extend v₀ (c v₀) q).ex F G ≤ a.ex F G * Real.exp ((half_support_integral (Sum.elim (fun v : S => a.y v) q) -
      half_support_integral fun v : S => a.y v) * Real.log (Fintype.card M) / G) := by
  refine ex_le_mul_exp_of_le F hG fun h0 => ?_
  have ha : a.T ≠ 0 := fun ha => h0 (by
    funext z; unfold variable_condition_extend; dsimp only; rw [ha]; split <;> rfl)
  exact ⟨ha, FiniteFamilies_4.support_integral_difference_bound F a v₀ q c ha S hc h₀⟩

theorem labelled_relation_extend {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : FiniteVariableFamily) (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → double_block_equiv) : a.labelled_configuration_relation (a.variable_condition_extend v₀ c q) :=
  (FiniteFamilies_4.siegel_generator_step_extend a v₀ c q).prime_degree_bounds_map_cast_int_matrix

theorem invariant_form_transport {Γ M Q : Type} [Group Γ] [Fintype M] [MulAction Γ M]
    [MulAction.IsPretransitive Γ M] [Fintype Q] [DecidableEq Q] (a : FiniteVariableFamily)
    (ρ : ∀ v, Γ →* Equiv.Perm (a.X v)) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
    (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x) (v₀ : a.V) (c : a.X v₀ → M)
    (hc : ∀ g x, c (ρ v₀ g x) = g • c x) (q : Q → double_block_equiv) (hG : 0 < G) :
    a.ex F G * Real.exp ((half_support_integral (Sum.elim a.y q) - half_support_integral a.y) * Real.log (Fintype.card M) / G) ≤
      (a.variable_condition_extend v₀ c q).ex F G := by
  by_cases ha : a.T = 0
  · simpa [ex_eq_zero_of_scale_eq_zero F G ha] using ex_nonneg F G _
  obtain ⟨x, -⟩ := Function.ne_iff.1 ha
  have key := FiniteFamilies_4.extended_forms_membership_bound F a v₀ q (Function.update (fun _ _ => c (x v₀)) v₀ c) ρ ha
    hT hw (by simpa using hc)
  simp only [Function.update_self] at key
  rw [mul_comm, ← ex_up_eq_int_cast]
  exact exponent_mono F hG fun _ =>
    ⟨FiniteFamilies_4.SiegelGeneratorStep.local_factor_congruence (FiniteFamilies_4.siegel_generator_step_extend a v₀ c q) ha, by rw [linear_forms_up]; exact key⟩

theorem extension_le_substitution {M : Type} [Fintype M] (a : FiniteVariableFamily) (v₀ : a.V) (c : a.X v₀ → M) (Y : M → FiniteVariableFamily)
    (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.reweight_variable v₀ fun x => (Y (c x)).is_analytic_over_of_involution_preserving F).ex F G ≤ (a.substitute_variable_family v₀ c Y).ex F G := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_of_scale_eq_zero F G (a := a.reweight_variable _ _) ha]; exact ex_nonneg F G _
  exact exponent_mono F hG fun _ =>
    ⟨FiniteFamilies_4.substitute_variable_ne_zero v₀ c ha hY, FiniteFamilies_4.linear_forms_le_substitution F v₀ c ha hY⟩

open Classical in
theorem fiber_family_bound {M : Type} [Fintype M] (a : FiniteVariableFamily) (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : a.variable_family_compatibility S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (Y : M → FiniteVariableFamily) (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.substitute_variable_family v₀ (c v₀) Y).ex F G ≤ (a.reweight_variable v₀ fun x => (Y (c v₀ x)).is_analytic_over_of_involution_preserving F).ex F G *
      Real.exp ((half_support_integral (Sum.elim (fun v : S => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) -
        half_support_integral fun v : S => a.y v) * Real.log (Fintype.card M) / G) := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_of_scale_eq_zero F G (a := a.substitute_variable_family _ _ _) (by
    funext z; show a.T _ * _ = (0 : ℚ); rw [ha]; exact zero_mul _)]
    exact mul_nonneg (ex_nonneg F G _) (Real.exp_pos _).le
  have hs := FiniteFamilies_4.reweight_extend_generator_step v₀ (c v₀) (fun p : Σ m, (Y m).V => (Y p.1).y p.2)
    fun x => (Y (c v₀ x)).is_analytic_over_of_involution_preserving F
  have h1 := FiniteFamilies_4.SiegelGeneratorStep.local_factor_congruence (FiniteFamilies_4.siegel_generator_step_extend a v₀ (c v₀)
    fun p : Σ m, (Y m).V => (Y p.1).y p.2) ha
  refine (exponent_mono F hG fun _ => ⟨FiniteFamilies_4.SiegelGeneratorStep.local_factor_congruence hs h1,
    (FiniteFamilies_4.linear_forms_substitution_eq F v₀ (c v₀) ha hY).trans (FiniteFamilies_4.SiegelGeneratorStep.linear_forms_le_twice_bound F hs h1)⟩).trans
    (extension_cost_le F (a.reweight_variable v₀ _) S c hc h₀ (fun p : Σ m, (Y m).V => (Y p.1).y p.2) hG)

theorem reweighted_expectation_convex (a : FiniteVariableFamily) (y y' : a.V → double_block_equiv) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hG : 0 < G) :
    (a.reweight_variable_family ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).ex F G ≤
      (a.reweight_variable_family y w c).ex F G ^ (1 - θ) * (a.reweight_variable_family y' w' c').ex F G ^ θ := by
  by_cases ha : a.T = 0
  · rw [show ∀ y w c, (a.reweight_variable_family y w c).ex F G = 0 from fun _ _ _ => ex_eq_zero_of_scale_eq_zero F G ha]
    exact mul_nonneg (Real.rpow_nonneg (ex_nonneg F G _) _) (Real.rpow_nonneg (ex_nonneg F G _) _)
  have wed_100 := (convex_on_weighted_tensor_size F ha).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w'))
    (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at wed_100
  have E : ∀ y w c, (a.reweight_variable_family y w c).ex F G = Real.exp (((canonical_tensor_functional F.toMonotoneTensorFunctional y).weighted_tensor_size a.T w + c) / G) :=
    fun _ _ _ => ex_eq_exp_of_ne_zero F G ha
  rw [E, E, E, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
    Real.exp_le_exp, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  gcongr ?_ / _
  linarith

theorem weight_scaled_family (hF : F.finsupp_integer_weight_compatibility) (a : FiniteVariableFamily) {t : ℝ} (ht : 0 ≤ t) : (a.eval_weighted_homogeneous_scale t).is_analytic_over_of_involution_preserving F = t * a.is_analytic_over_of_involution_preserving F := by
  rw [is_analytic_over_of_involution_preserving, is_analytic_over_of_involution_preserving, mul_add, ← weighted_tensor_size_scale F hF a.y a.wt ht]; rfl
theorem ex_scale (hF : F.finsupp_integer_weight_compatibility) (a : FiniteVariableFamily) {t : ℝ} (ht : 0 < t) :
    (a.eval_weighted_homogeneous_scale t).ex F (t * G) = a.ex F G := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_of_scale_eq_zero F _ ha, ex_eq_zero_of_scale_eq_zero F _ (a := a.eval_weighted_homogeneous_scale t) ha]
  rw [ex_eq_exp_of_ne_zero F _ ha, ex_eq_exp_of_ne_zero F _ (a := a.eval_weighted_homogeneous_scale t) ha, weight_scaled_family F hF a ht.le,
    mul_div_mul_left _ _ ht.ne']

theorem shift_preserves_linear_forms (a : FiniteVariableFamily) (h : a.T ≠ 0) (c : double_block_equiv) : (a.shift c).is_analytic_over_of_involution_preserving F = a.is_analytic_over_of_involution_preserving F := by
  exact congrArg (· + a.wei_121) (weighted_tensor_size_eq F a.y a.wt c)

theorem linear_forms_transpose_eq {F F' : Flat} (h : flat_compatible F F') (a : FiniteVariableFamily) : a.is_analytic_over_of_involution_preserving F' = a.flat_condition_transpose.is_analytic_over_of_involution_preserving F := by
  simp only [is_analytic_over_of_involution_preserving, flat_condition_transpose, reweight_variable_family, BoundedTensorFunctional.weighted_tensor_size, canonical_tensor_functional, h _]
  rfl
end FiniteVariableFamily

theorem exists_compatible_integral_flat (F : Flat) (h : F.finsupp_integer_weight_compatibility) : ∃ F' : Flat, F'.finsupp_integer_weight_compatibility ∧ flat_compatible F F' :=
  exists_integral_flat_reindex F h
theorem flat_compatible.symm {F F' : Flat} (h : flat_compatible F F') : flat_compatible F' F := by
  intro x
  have r : ∀ p : double_block_equiv, dual_block (dual_block p) = p := fun p => by ext i; fin_cases i <;> simp [dual_block]
  rw [h]; cases x; simp [r]

end Ari_102.FiniteConfigurations

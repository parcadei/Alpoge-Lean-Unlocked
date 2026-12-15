import P.TaggedMatrixPreservation_M38515
import P.ScaledMulMemFiltration_M32929
import P.FgAdjoinAndIsTranscendenceBasis_M18852

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.Sc
section
open Set Filter Topology finite_scale_index finite_scale_index.holds_after_finite_extension
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E} (o : IsOpen Ω) (c : IsPreconnected Ω)
include o c
theorem exists_rescaled_parameter_bounds {f g : E → ℂ} (a : AnalyticOnNhd ℂ f Ω) (b : AnalyticOnNhd ℂ g Ω) (x : ∃ v ∈ Ω, f v ≠ 0) (y : ∃ v ∈ Ω, g v ≠ 0) :
    ∃ v ∈ Ω, f v * g v ≠ 0 := by
  obtain ⟨v, m, x⟩ := x
  obtain ⟨w, m', y⟩ := y
  by_contra n
  exact y (b.eqOn_zero_of_preconnected_of_eventuallyEq_zero c m (((o.eventually_mem m).and
    ((a v m).continuousAt.eventually_ne x)).mono fun u t => by_contra fun z => n ⟨u, t.1, mul_ne_zero t.2 z⟩) m')
theorem homogeneous_mem_span_of_degree_gt {ι : Type} (s : Finset ι) {f : ι → E → ℂ} (ne : Ω.Nonempty) (a : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) Ω)
    (x : ∀ i ∈ s, ∃ v ∈ Ω, f i v ≠ 0) : ∃ v ∈ Ω, ∏ i ∈ s, f i v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ne.imp fun v m => ⟨m, by simp⟩
  | insert i s n ih =>
    rw [Finset.forall_mem_insert] at a x
    simpa only [Finset.prod_insert n] using
      exists_rescaled_parameter_bounds o c a.1 (fun v m => Finset.analyticAt_fun_prod s fun j t => a.2 j t v m) x.1 (ih a.2 x.2)
end
variable {A : Type} {R : Subalgebra ℂ (A → ℂ)} {O : Set A} {φ : A → ℂ}
theorem eval_mem_weight_filtration {d : Type} {a : A → d → ℂ} (h : ∀ i, (fun u => a u i) ∈ R) (P : MvPolynomial d ℂ) :
    (fun u => MvPolynomial.eval (a u) P) ∈ R := by
  induction P using MvPolynomial.induction_on with
  | C t => simp only [MvPolynomial.eval_C]; exact R.algebraMap_mem t
  | add P Q a b => simp only [map_add]; exact R.add_mem a b
  | mul_X P i a => simp only [map_mul, MvPolynomial.eval_X]; exact R.mul_mem a (h i)
def Q (R : Subalgebra ℂ (A → ℂ)) (O : Set A) : Subalgebra ℂ (A → ℂ) where
  carrier := {φ | ∃ d ∈ R, ∃ F ∈ R, ∀ x ∈ O, d x ≠ 0 ∧ φ x * d x = F x}
  mul_mem' := fun ⟨_, a, _, b, h⟩ ⟨_, a', _, b', h'⟩ => ⟨_, mul_mem a a', _, mul_mem b b', fun x m =>
    ⟨mul_ne_zero (h x m).1 (h' x m).1, by simp only [Pi.mul_apply, ← (h x m).2, ← (h' x m).2]; ring⟩⟩
  add_mem' := fun ⟨_, a, _, b, h⟩ ⟨_, a', _, b', h'⟩ => ⟨_, mul_mem a a', _, add_mem (mul_mem b a') (mul_mem b' a), fun x m =>
    ⟨mul_ne_zero (h x m).1 (h' x m).1, by simp only [Pi.mul_apply, Pi.add_apply, ← (h x m).2, ← (h' x m).2]; ring⟩⟩
  algebraMap_mem' := fun c => ⟨1, one_mem _, _, R.algebraMap_mem c, fun _ _ => ⟨one_ne_zero, mul_one _⟩⟩
theorem mem_local_family_of_mem (h : φ ∈ R) : φ ∈ Q R O := ⟨1, one_mem _, _, h, fun _ _ => ⟨one_ne_zero, mul_one _⟩⟩
theorem inv_mem_quotient_of_nonvanishing (h : φ ∈ R) (n : ∀ x ∈ O, φ x ≠ 0) : (fun x => (φ x)⁻¹) ∈ Q R O :=
  ⟨_, h, 1, one_mem _, fun x m => ⟨n x m, inv_mul_cancel₀ (n x m)⟩⟩
theorem local_family_congr_on {φ' : A → ℂ} (h : φ ∈ Q R O) (e : ∀ x ∈ O, φ' x = φ x) : φ' ∈ Q R O :=
  let ⟨d, a, F, b, h⟩ := h; ⟨d, a, F, b, fun x m => e x m ▸ h x m⟩
theorem mem_closure_of_comp_maps_to {t : A → A} (h : φ ∈ Q R O) (r : ∀ F ∈ R, (fun x => F (t x)) ∈ R) (m : MapsTo t O O) : (fun x => φ (t x)) ∈ Q R O :=
  let ⟨d, a, F, b, h⟩ := h; ⟨_, r d a, _, r F b, fun _ u => h _ (m u)⟩

variable (invariant_eq_prod_one_sub_sq : graded_vanishing_filtration_bound_1) {G : TranslatedThresholdFamily} {m : Type} [Fintype m] (U : siegel_uniformization_1 G m) {P : Ideal (MvPolynomial m ℂ)} (z : uniformization_ideal_condition U P)
  (c : IsPreconnected U.Ω) (ne : U.Ω.Nonempty)
include invariant_eq_prod_one_sub_sq z c ne
theorem analytic_orbit_of_finite_branches {φ : invariant_forms_submodule G → ℂ} (a : AnalyticOnNhd ℂ φ U.Ω) (t : SublatticeShiftAndTailConditions U φ) {ι : Type} (s : Finset ι) {f : ι → invariant_forms_submodule G → ℂ}
    (b : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) U.Ω) (h : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ i ∈ s, φ (act_on_analytic_coordinates γ v) = f i v) :
    ∃ P' : Ideal (MvPolynomial (Option m) ℂ), MvPolynomial.zeroLocus ℂ P' = (fun v o => Option.elim o (φ v) (U.x v)) '' U.Ω := by
  have mu : ∀ γ', ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, act_on_analytic_coordinates (γ' * γ) v = act_on_analytic_coordinates γ' (act_on_analytic_coordinates γ v) := fun γ' γ u v m =>
    (((analytic_criterion G v).2 γ (U.valuation_compatibility_holds_2 γ u v m)).2.2.2 γ').2
  let Λ : Subgroup (GermExpressionBound G) :=
    { carrier := {γ | γ ∈ U.Γ ∧ ∀ v ∈ U.Ω, φ (act_on_analytic_coordinates γ v) = φ v}
      one_mem' := ⟨one_mem _, fun v _ => congrArg φ (analytic_criterion G v).1⟩
      mul_mem' := fun x y => ⟨mul_mem x.1 y.1, fun v m => by rw [mu _ _ y.1 v m, x.2 _ (U.der_100 _ y.1 v m).1, y.2 v m]⟩
      inv_mem' := fun x => ⟨inv_mem x.1, fun v m => by
        rw [← x.2 _ (U.der_100 _ (inv_mem x.1) v m).1, ← mu _ _ (inv_mem x.1) v m, mul_inv_cancel, (analytic_criterion G v).1]⟩ }
  have k : ∀ γ : U.Γ, ∃ i : s, ∀ v ∈ U.Ω, φ (act_on_analytic_coordinates γ.1⁻¹ v) = f i v := fun γ => by_contra fun n => by
    obtain ⟨v, m, e⟩ := homogeneous_mem_span_of_degree_gt U.isOpen c s (f := fun i v => φ (act_on_analytic_coordinates γ.1⁻¹ v) - f i v) ne (fun i u v m =>
      ((a _ (U.der_100 _ (inv_mem γ.2) v m).1).comp ((analytic_criterion G v).2 _ (U.valuation_compatibility_holds_2 _ (inv_mem γ.2) v m)).1).sub (b i u v m))
      fun i u => by_contra fun y => n ⟨⟨i, u⟩, fun v m => by_contra fun w => y ⟨v, m, sub_ne_zero.2 w⟩⟩
    obtain ⟨i, u, w⟩ := h _ (inv_mem γ.2) v m
    exact Finset.prod_ne_zero_iff.1 e i u (sub_eq_zero.2 w)
  choose k hk using k
  have : Finite (U.Γ ⧸ Λ.subgroupOf U.Γ) := .of_injective (fun q => k q.out) fun q q' (e : k _ = k _) =>
    (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 <| show (q.out⁻¹ * q'.out).1 ∈ Λ from ⟨(q.out⁻¹ * q'.out).2, fun v m => by
      have s := (U.der_100 _ q'.out.2 v m).1
      refine (congrArg φ (mu q.out.1⁻¹ _ q'.out.2 v m)).trans ?_
      rw [hk _ _ s, e, ← hk _ _ s, ← mu _ _ q'.out.2 v m, inv_mul_cancel, (analytic_criterion G v).1]⟩)).trans (QuotientGroup.out_eq' q'))
  obtain ⟨U', -, e1, e2, P', -, spe_100⟩ := invariant_eq_prod_one_sub_sq G m U P Λ φ z c (fun _ u => u.1) Subgroup.finiteIndex_of_finite_quotient a (fun _ u => u.2) t
  exact ⟨P', by rw [spe_100, e1, e2]⟩
theorem mat_100 {ν : invariant_forms_submodule G → A} {x : A → m → ℂ} (ana_103 : ∀ F ∈ R, AnalyticOnNhd ℂ (fun v => F (ν v)) U.Ω) (no : MapsTo ν U.Ω O)
    (mem_of_differential_valuation : ∀ v ∈ U.Ω, U.x v = x (ν v)) (definable_of_reindexed_polynomials : ∀ i, (fun p => x p i) ∈ Q R O) (projective_realization_bound : φ ∈ Q R O) (t : SublatticeShiftAndTailConditions U fun v => φ (ν v))
    {ι : Type} (s : Finset ι) {f : ι → A → ℂ} (b : ∀ i ∈ s, f i ∈ Q R O)
    (h : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ i ∈ s, φ (ν (act_on_analytic_coordinates γ v)) = f i (ν v)) {q} (hq : q ∈ O)
    (n : ∀ v ∈ U.Ω, x (ν v) = x q → φ (ν v) ≠ φ q) :
    ∃ F ∈ R, F q ≠ 0 ∧ ∀ p ∈ O, ∀ v ∈ U.Ω, x p = x (ν v) → φ p = φ (ν v) → F p = 0 := by
  have matrix_relation_of_mem : ∀ φ ∈ Q R O, AnalyticOnNhd ℂ (fun v => φ (ν v)) U.Ω := fun φ ⟨d, a, F, b, h⟩ v m =>
    ((ana_103 F b v m).div (ana_103 d a v m) (h _ (no m)).1).congr ((U.isOpen.eventually_mem m).mono fun w u =>
      (div_eq_iff (h _ (no u)).1).2 (h _ (no u)).2.symm)
  obtain ⟨P', e⟩ := analytic_orbit_of_finite_branches invariant_eq_prod_one_sub_sq U z c ne (matrix_relation_of_mem φ projective_realization_bound) t s (fun i u => matrix_relation_of_mem _ (b i u)) h
  obtain ⟨T, t1, t2⟩ : ∃ T ∈ P', MvPolynomial.eval (fun o => Option.elim o (φ q) (x q)) T ≠ 0 := by_contra fun y =>
    let ⟨v, m, w⟩ := e.subset (show (fun o => Option.elim o (φ q) (x q)) ∈ _ from fun T u => by_contra fun w => y ⟨T, u, w⟩)
    n v m ((mem_of_differential_valuation v m).symm.trans (funext fun i => congrFun w (some i))) (congrFun w none)
  obtain ⟨d, -, F, b, k⟩ := eval_mem_weight_filtration (R := Q R O) (a := fun p o => Option.elim o (φ p) (x p)) (Option.rec projective_realization_bound definable_of_reindexed_polynomials) T
  refine ⟨F, b, (k q hq).2 ▸ mul_ne_zero t2 (k q hq).1, fun p u v m e1 e2 => (k p u).2 ▸ mul_eq_zero_of_left ?_ _⟩
  simp only [e1, e2, ← mem_of_differential_valuation v m]
  exact e.ge ⟨v, m, rfl⟩ T t1
end

open Matrix Complex finite_scale_index finite_scale_index.L Set
variable {n : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ μ' : complex_coordinate_condition n ℂ} {Γ Λ : Subgroup (matrix_transformation_group n)} {A W : Set (complex_coordinate_condition n ℂ)} {R : Subalgebra ℂ (complex_coordinate_condition n ℂ → ℂ)}
def permuted_coordinate_valuation_gap (Γ : Subgroup (matrix_transformation_group n)) (A : Set (complex_coordinate_condition n ℂ)) : Set (complex_coordinate_condition n ℂ) := {q | ∃ γ ∈ Γ, ∃ p ∈ A, q = exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ p}
def translation_domain_condition (D : ApproximateRootTranslations n) (W : Set (complex_coordinate_condition n ℂ)) : Prop := ∀ s ∈ is_admissible_matrix.rational_span ℂ (D.u : Set (complex_coordinate_condition n ℚ)), ∀ μ ∈ W, (1 + ad D.L ℂ s) *ᵥ μ ∈ W
theorem matrix_action_mul (γ δ : matrix_transformation_group n) (μ : complex_coordinate_condition n ℂ) : exists_congruent_lift_of_small_coordinates ℂ (γ * δ) *ᵥ μ = exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ exists_congruent_lift_of_small_coordinates ℂ δ *ᵥ μ := by rw [lift_mul_eq_lift_add, mulVec_mulVec]
theorem split_frame_matrix_comparison (μ : complex_coordinate_condition n ℂ) : exists_congruent_lift_of_small_coordinates ℂ (1 : matrix_transformation_group n) *ᵥ μ = μ := by rw [matrix_lift_one, one_mulVec]
theorem subset_valuation_closure : W ⊆ permuted_coordinate_valuation_gap Γ W := fun p u => ⟨1, one_mem _, p, u, (split_frame_matrix_comparison p).symm⟩
theorem permuted_valuation_gap_invariant : permuted_coordinate_valuation_gap Γ (permuted_coordinate_valuation_gap Γ W) = permuted_coordinate_valuation_gap Γ W := Subset.antisymm
  (fun _ ⟨γ, u, _, ⟨δ, v, p, w, e⟩, e'⟩ => ⟨γ * δ, mul_mem u v, p, w, by rw [matrix_action_mul, ← e, e']⟩) subset_valuation_closure
theorem quotient_eq_permuted_gap (h : translation_domain_condition D W) : is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) W = permuted_coordinate_valuation_gap Γ W := Subset.antisymm
  (fun _ ⟨p, u, γ, v, s, w, e⟩ => ⟨γ, v, _, h s w p u, e.trans (mulVec_mulVec _ _ _).symm⟩)
  fun _ ⟨γ, v, p, u, e⟩ => ⟨p, u, γ, v, 0, zero_mem _, by rw [ad_zero_2, add_zero, mul_one, e]⟩
theorem bottom_box_translation_domain : translation_domain_condition D.box_parametrization_bot W := fun s u μ m => by
  rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (forall_mem_image.2 fun x v => by
    rw [show x = 0 from v]; exact funext fun _ => Rat.cast_zero) u, ad_zero_2, add_zero, one_mulVec]
theorem equiv_iff_exists_matrix : Eqv D.box_parametrization_bot Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ μ := by
  simpa [is_admissible_matrix.exists_bounded_galois_extension, permuted_coordinate_valuation_gap] using Set.ext_iff.1 (quotient_eq_permuted_gap (Γ := Γ) (bottom_box_translation_domain (D := D) (W := {μ}))) μ'
theorem arithmetic_subgroup_preserves_orbit (a : is_arithmetic_subgroup D μ₀ Γ) {γ} (u : γ ∈ Γ) (m : μ ∈ prime_quotient_substitution_relations D μ₀) : exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ μ ∈ prime_quotient_substitution_relations D μ₀ :=
  (a.1 γ u).2.2.2.le ⟨μ, m, congrArg (· *ᵥ μ) (Matrix.ext fun _ _ => ofReal_intCast _)⟩
theorem exists_theta_addition_numerator (a : is_arithmetic_subgroup D μ₀ Γ) (a' : is_arithmetic_subgroup D μ₀ Λ) (le : Λ ≤ Γ) :
    ∃ s : Finset (matrix_transformation_group n), (∀ t ∈ s, t ∈ Γ) ∧ ∀ γ ∈ Γ, ∃ t ∈ s, t * γ ∈ Λ := by
  obtain ⟨T, f, h⟩ := a'.2
  refine ⟨((f.preimage inv_injective.injOn).inter_of_left Γ).toFinset, fun t u => ((Finite.mem_toFinset _).1 u).2, fun γ u => ?_⟩
  obtain ⟨t, v, w⟩ := h γ (a.1 γ u)
  exact ⟨t⁻¹, (Finite.mem_toFinset _).2 ⟨by simpa using v, (Γ.mul_mem_cancel_right u).1 (le w)⟩, w⟩
def CutOutInWeight_1 (D : ApproximateRootTranslations n) (μ₀ : complex_coordinate_condition n ℂ) (R : Subalgebra ℂ (complex_coordinate_condition n ℂ → ℂ)) (W : Set (complex_coordinate_condition n ℂ)) : Prop := ∀ q ∈ prime_quotient_substitution_relations D μ₀, q ∉ W → ∃ F ∈ R, F q ≠ 0 ∧ ∀ p ∈ W, F p = 0
variable (D μ₀ Γ R) in
structure ScaledLaurentMonomialData {G : holds_after_finite_extension.TranslatedThresholdFamily} (ν : holds_after_finite_extension.invariant_forms_submodule G → complex_coordinate_condition n ℂ) {m : Type} [Fintype m] (U : holds_after_finite_extension.siegel_uniformization_1 G m) (O : Set (complex_coordinate_condition n ℂ)) (x : complex_coordinate_condition n ℂ → m → ℂ) : Prop where
  op : ∃ h ∈ R, O = {μ ∈ prime_quotient_substitution_relations D μ₀ | h μ ≠ 0}
  zc : (U.Ω.Nonempty → ∃ P, holds_after_finite_extension.uniformization_ideal_condition U P) ∧ IsPreconnected U.Ω ∧ U.Ω = G.X ∩ ν ⁻¹' O
  mem_of_differential_valuation : (∀ v ∈ U.Ω, U.x v = x (ν v)) ∧ ∀ i, (fun p => x p i) ∈ Q R O
  st : ∀ γ ∈ Γ, ∀ μ ∈ O, exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ μ ∈ O ∧ x (exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ μ) = x μ
  sep : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ Γ, ν v' = exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ ν v
  normalized_coordinate_ratio : ∀ Λ ≤ Γ, ∀ F ∈ filtered_piece_le_homogeneous_image D.box_parametrization_bot μ₀ Λ, ∃ φ ∈ Q R O, (∀ μ ∈ O, φ μ = 0 ↔ F μ = 0) ∧
    (∀ γ ∈ Λ, ∀ μ ∈ prime_quotient_substitution_relations D μ₀, φ (exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ μ) = φ μ) ∧ holds_after_finite_extension.SublatticeShiftAndTailConditions U fun v => φ (ν v)
variable (D μ₀ Γ A R) in
structure ArithmeticAnalyticParametrization {G : holds_after_finite_extension.TranslatedThresholdFamily} (ν : holds_after_finite_extension.invariant_forms_submodule G → complex_coordinate_condition n ℂ) : Prop where
  ar : is_arithmetic_subgroup D μ₀ Γ
  im : Convex ℝ G.X ∧ ν '' G.X = A ∧ A ⊆ prime_quotient_substitution_relations D μ₀
  ana_103 : ∀ F ∈ R, AnalyticOnNhd ℂ (fun v => F (ν v)) G.X
  cl : CutOutInWeight_1 D μ₀ R (permuted_coordinate_valuation_gap Γ A)
  ch : ∀ p ∈ A, ∃ (m : Type) (_ : Fintype m) (U : holds_after_finite_extension.siegel_uniformization_1 G m), ∃ O x, p ∈ O ∧ ScaledLaurentMonomialData D μ₀ Γ R ν U O x
variable (c : ∀ γ ∈ Γ, ∀ F ∈ R, (fun μ => F (exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ μ)) ∈ R)
include c
theorem up (a : is_arithmetic_subgroup D μ₀ Γ) (a' : is_arithmetic_subgroup D μ₀ Λ) (le : Λ ≤ Γ) (h : CutOutInWeight_1 D μ₀ R (permuted_coordinate_valuation_gap Λ A)) : CutOutInWeight_1 D μ₀ R (permuted_coordinate_valuation_gap Γ A) := fun q m y => by
  obtain ⟨s, s1, s2⟩ := exists_theta_addition_numerator a a' le
  choose! F f1 f2 map_ring_bifiltration_exp_mul_exp using fun t (u : t ∈ s) => h _ (arithmetic_subgroup_preserves_orbit a (s1 t u) m) fun ⟨l, v, p, w, e⟩ =>
    y ⟨t⁻¹ * l, mul_mem (inv_mem (s1 t u)) (le v), p, w, by rw [matrix_action_mul, ← e, ← matrix_action_mul, inv_mul_cancel, split_frame_matrix_comparison]⟩
  refine ⟨_, prod_mem fun t u => c t (s1 t u) _ (f1 t u), ?_, fun _ ⟨γ, u, p, w, e⟩ => ?_⟩ <;> rw [Finset.prod_apply]
  · exact Finset.prod_ne_zero_iff.2 f2
  · obtain ⟨t, v, z⟩ := s2 γ u
    exact Finset.prod_eq_zero v (map_ring_bifiltration_exp_mul_exp t v _ ⟨_, z, p, w, by rw [matrix_action_mul, e]⟩)
variable (invariant_eq_prod_one_sub_sq : graded_vanishing_filtration_bound_1) (zero_free_polydisc_iff_ring_bifiltration : analytic_matrix_condition_4) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) {G : holds_after_finite_extension.TranslatedThresholdFamily} {ν : holds_after_finite_extension.invariant_forms_submodule G → complex_coordinate_condition n ℂ} (k : ArithmeticAnalyticParametrization D μ₀ Γ A R ν)
include invariant_eq_prod_one_sub_sq zero_free_polydisc_iff_ring_bifiltration h₀ k
theorem exists_prime_le_of_derivative_det_not_mem (a' : is_arithmetic_subgroup D μ₀ Λ) (le : Λ ≤ Γ) : CutOutInWeight_1 D μ₀ R (permuted_coordinate_valuation_gap Λ A) := fun q m y => by
  by_cases z : q ∈ permuted_coordinate_valuation_gap Γ A
  swap
  · exact (k.cl q m z).imp fun F u => ⟨u.1, u.2.1, fun _ ⟨γ, v, w⟩ => u.2.2 _ ⟨γ, le v, w⟩⟩
  obtain ⟨γ₀, u₀, p, w₀, e₀⟩ := z
  obtain ⟨ι, _, U, O, x, chart_linear_comp_eq_transition, ⟨h, h1, eva_101⟩, ⟨z, cn, om⟩, mem_of_differential_valuation, st, sep, normalized_coordinate_ratio⟩ := k.ch p w₀
  obtain ⟨s, s1, s2⟩ := exists_theta_addition_numerator k.ar a' le
  replace s2 : ∀ γ ∈ Γ, ∃ t ∈ s, ∃ l ∈ Λ, ∀ μ, exists_congruent_lift_of_small_coordinates ℂ t *ᵥ μ = exists_congruent_lift_of_small_coordinates ℂ l *ᵥ exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ μ := fun γ u =>
    let ⟨t, v, w⟩ := s2 _ (inv_mem u); ⟨t, v, _, w, fun μ => by rw [← matrix_action_mul, inv_mul_cancel_right]⟩
  obtain ⟨F, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := (zero_free_polydisc_iff_ring_bifiltration n D.box_parametrization_bot μ₀ h₀ Λ a').2 q m ((fun t => exists_congruent_lift_of_small_coordinates ℂ t *ᵥ q) '' s ∩ {p | ¬ Eqv D.box_parametrization_bot Λ p q})
    (fun _ ⟨⟨t, u, e⟩, _⟩ => e ▸ arithmetic_subgroup_preserves_orbit k.ar (s1 t u) m) ((s.finite_toSet.image _).inter_of_left _) fun ⟨_, u, v⟩ => u.2 v
  obtain ⟨φ, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := normalized_coordinate_ratio Λ le F f1
  have n746359 : ∀ v ∈ U.Ω, ν v ∈ A := fun v u => k.im.2.1.le ⟨v, (om.le u).1, rfl⟩
  have power_bounds_of_rank_le : ∀ p ∈ A, p ∈ O → ∃ v ∈ U.Ω, ν v = p := fun p u o =>
    let ⟨v, a, b⟩ := k.im.2.1.ge u; ⟨v, om.ge ⟨a, b.symm.subst (motive := (· ∈ O)) o⟩, b⟩
  obtain ⟨v₀, m₀, rfl⟩ := power_bounds_of_rank_le p w₀ chart_linear_comp_eq_transition
  obtain ⟨P, z⟩ := z ⟨v₀, m₀⟩
  have measure_index_size := st _ u₀ _ chart_linear_comp_eq_transition
  rw [← e₀] at measure_index_size
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined⟩ := mat_100 invariant_eq_prod_one_sub_sq U z cn ⟨v₀, m₀⟩ (fun F u => (k.ana_103 F u).mono fun _ v => (om.le v).1) (fun _ v => (om.le v).2) mem_of_differential_valuation.1 mem_of_differential_valuation.2 g1 level_subgroup_of_matrix_and_polynomial
    s (f := fun t μ => φ (exists_congruent_lift_of_small_coordinates ℂ t *ᵥ μ)) (fun t u => mem_closure_of_comp_maps_to g1 (c t (s1 t u)) fun μ o => (st t (s1 t u) μ o).1)
    (fun g u v o => by
      obtain ⟨γ, a, b⟩ := sep v o _ (U.der_100 g u v o).1 (U.der_100 g u v o).2.symm
      obtain ⟨t, i, l, j, e⟩ := s2 γ a
      exact ⟨t, i, by rw [b, e, lift_compatibility_of_intertwining l j _ (arithmetic_subgroup_preserves_orbit k.ar a (k.im.2.2 (n746359 v o)))]⟩) measure_index_size.1 fun v o e1 e2 => by
      obtain ⟨γ, a, b⟩ := sep v₀ m₀ v o (by rw [mem_of_differential_valuation.1 v o, mem_of_differential_valuation.1 v₀ m₀, e1, measure_index_size.2])
      obtain ⟨t, i, l, j, e⟩ := s2 _ (mul_mem a (inv_mem u₀))
      replace e : exists_congruent_lift_of_small_coordinates ℂ t *ᵥ q = exists_congruent_lift_of_small_coordinates ℂ l *ᵥ ν v := by rw [e, e₀, ← matrix_action_mul _ γ₀, inv_mul_cancel_right, b]
      refine f2 ((g2 q measure_index_size.1).1 ?_)
      rw [← e2, ← lift_compatibility_of_intertwining l j _ (k.im.2.2 (n746359 v o)), ← e]
      refine (g2 _ (st t (s1 t i) q measure_index_size.1).1).2 (map_ring_bifiltration_exp_mul_exp _ ⟨⟨t, i, rfl⟩, fun r => ?_⟩)
      obtain ⟨l', j', e'⟩ := equiv_iff_exists_matrix.1 r
      exact y ⟨l' * l, mul_mem j' j, _, n746359 v o, by rw [matrix_action_mul, ← e, ← e']⟩
  refine ⟨_, mul_mem t1 h1, mul_ne_zero t2 (eva_101.le measure_index_size.1).2, fun p' ⟨l, j, p, w, e⟩ => mul_eq_zero.2 (or_iff_not_imp_right.2 fun r => ?_)⟩
  have o' : p' ∈ O := eva_101.ge ⟨e ▸ arithmetic_subgroup_preserves_orbit a' j (k.im.2.2 w), r⟩
  have o := (st _ (le (inv_mem j)) _ o').1
  rw [e, ← matrix_action_mul, inv_mul_cancel, split_frame_matrix_comparison] at o
  obtain ⟨v, m', rfl⟩ := power_bounds_of_rank_le p w o
  exact matrix_submodule_bound_combined _ o' v m' (e ▸ (st l (le j) _ o).2) (e ▸ lift_compatibility_of_intertwining l j _ (k.im.2.2 w))
end ArithmeticMatrix.Sc

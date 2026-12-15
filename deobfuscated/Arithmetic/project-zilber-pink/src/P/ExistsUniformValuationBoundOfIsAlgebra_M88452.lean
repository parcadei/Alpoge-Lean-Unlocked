import P.FgAdjoinAndIsTranscendenceBasis_M15935
import P.EvalWeightedHomogeneousScale_M64325

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.integral_matrix_relation_1
open SiegelGeometry MvPolynomial
open Function hiding eval
open PolynomialMatrix_4 (ThetaLevelHypotheses)
open is_admissible_matrix (homogeneous_ideal_vanishes_smul)
open is_admissible_matrix.subfield_descent (combine_coordinate_families)
open SiegelGeometry.F (exists_valuation_comparison_family exists_column_choice_for_det_product)
variable {P κ : Type} {j k : ℕ} {Y : Set P} {𝒯 : Finset (Finset κ)} (θ : P → κ → ℂ)

abbrev exists_uniform_valuation_bound_of_is_algebraic (τ : Fin j → P) (c : Fin j → κ) : ℂ := ∏ i, θ (τ i) (c i)
abbrev elimination_ideal (j : ℕ) (Y : Set P) : Set (Fin j → P) := Set.univ.pi fun _ => Y
theorem valuation_of_transcendence_basis {W : Fin j → Set P} {τ : Fin j → P} (h : τ ∈ Set.univ.pi W) {i : Fin j} {x : P} (hx : x ∈ W i) :
    update τ i x ∈ Set.univ.pi W := fun l _ => by
  by_cases e : l = i
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact h l trivial
theorem exists_homogeneous_block_restriction {Q : MvPolynomial (Fin j → κ) ℂ} (h : Q.IsHomogeneous k) (τ : Fin j → P) (i : Fin j) :
    ∃ Q' : MvPolynomial κ ℂ, Q'.IsHomogeneous k ∧ ∀ x, eval (θ x) Q' = eval (exists_uniform_valuation_bound_of_is_algebraic θ (update τ i x)) Q := by
  refine ⟨aeval (fun c => C (∏ l ∈ Finset.univ.erase i, θ (τ l) (c l)) * X (c i)) Q, by
    simpa only [one_mul] using h.aeval _ fun c => isHomogeneous_C_mul_X _ _, fun x => ?_⟩
  refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · Q) (funext fun c => ?_))
  change eval (θ x) _ = _
  rw [exists_uniform_valuation_bound_of_is_algebraic, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self, map_mul, eval_C, eval_X]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)])
theorem slice_intersection_dimension_bound {Q : MvPolynomial κ ℂ} (h : Q.IsHomogeneous k) (c : Fin j → κ) (i : Fin j) (τ : Fin j → P) :
    eval (exists_uniform_valuation_bound_of_is_algebraic θ τ) (rename (update c i) Q) = (∏ l ∈ Finset.univ.erase i, θ (τ l) (c l)) ^ k * eval (θ (τ i)) Q := by
  rw [eval_rename, ← homogeneous_ideal_vanishes_smul h]
  refine congrArg (eval · Q) (funext fun t => ?_)
  change ∏ l, θ (τ l) (update c i t l) = _ * _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)])
theorem analytic_coordinates_of_injective_deriv {Q : MvPolynomial κ ℂ} (h : Q.IsHomogeneous k) (a : Prop) : F.Closed_1 Y (exists_valuation_comparison_family θ) {x ∈ Y | a → eval (θ x) Q = 0} :=
  ⟨{f | a ∧ f = fun τ => eval (θ τ) Q}, fun _ e => ⟨k, Q, h, fun _ => trivial, e.2⟩, Set.ext fun x => and_congr_right fun _ =>
    ⟨fun u f e => by rw [e.2]; exact u e.1, fun u e => u _ ⟨e, rfl⟩⟩⟩
variable {θ}
theorem lift_vanishing_reduction {Θ : MvPolynomial (Fin j → κ) ℂ} (hΘ : Θ.IsHomogeneous k) {V S : Set P} {p : Fin j → P} (m : p ∈ elimination_ideal j V)
    (nz : eval (exists_uniform_valuation_bound_of_is_algebraic θ p) Θ ≠ 0) (s : S ⊆ V) (z : ∀ τ ∈ elimination_ideal j S, eval (exists_uniform_valuation_bound_of_is_algebraic θ τ) Θ = 0) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ (∃ y ∈ V, eval (θ y) Q ≠ 0) ∧ ∀ y ∈ S, eval (θ y) Q = 0 := by
  by_contra hn
  have key : ∀ t : Finset (Fin j), ∃ a ∈ elimination_ideal j V, eval (exists_uniform_valuation_bound_of_is_algebraic θ a) Θ ≠ 0 ∧ ∀ i ∈ t, a i ∈ S := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨p, m, nz, by simp⟩
    | insert i t _ ih =>
      obtain ⟨a, a1, a2, e⟩ := ih
      obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_homogeneous_block_restriction θ hΘ a i
      by_contra hc
      refine hn ⟨Q, bracket_quadratic_form_le, ⟨a i, a1 i trivial, by rwa [definable_formula_exists_arrays, update_eq_self]⟩, fun x hx => by_contra fun x0 =>
        hc ⟨_, valuation_of_transcendence_basis a1 (i := i) (s hx), definable_formula_exists_arrays x ▸ x0, fun l hl => ?_⟩⟩
      rw [update_apply]
      split_ifs with h
      exacts [hx, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, -, a2, e⟩ := key Finset.univ
  exact a2 (z a fun i _ => e i (Finset.mem_univ i))
theorem exists_orbit_with_local_defect (n1 : F.exists_symplectic_action_with_shift) {𝓕 : Set (P → ℂ)} (no : F.NoetherianHeightHypotheses Y 𝓕) (is_subalgebra_orbit_image : Set P → Prop) {V W₀ : Set P} (h : F.matrix_domain_condition Y 𝓕 W₀)
    (s : W₀ ⊆ V) : ∃ W, W₀ ⊆ W ∧ F.domain_pair_condition Y 𝓕 is_subalgebra_orbit_image V W ∧ F.local_derivation_defect Y 𝓕 is_subalgebra_orbit_image W ≤ F.local_derivation_defect Y 𝓕 is_subalgebra_orbit_image W₀ := by
  have norm_sq_mul_pow_le_sum_of_squares : BddAbove (F.dim Y 𝓕 '' {W | F.matrix_domain_condition Y 𝓕 W ∧ W₀ ⊆ W ∧ W ⊆ V ∧ F.local_derivation_defect Y 𝓕 is_subalgebra_orbit_image W ≤ F.local_derivation_defect Y 𝓕 is_subalgebra_orbit_image W₀}) :=
    ⟨F.dim Y 𝓕 V, by rintro _ ⟨W, u, rfl⟩; exact (n1 P Y 𝓕 no).2.2.2.1 _ _ u.2.2.1⟩
  obtain ⟨W, ⟨tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩, e⟩ := Nat.sSup_mem (by exact ⟨_, W₀, ⟨h, subset_rfl, s, le_rfl⟩, rfl⟩) norm_sq_mul_pow_le_sum_of_squares
  refine ⟨W, twm_100, ⟨tez_100, analytic_tensor_entry, fun W' u v w => lt_of_le_of_lt invariant_period_coefficient (not_le.1 fun z => ?_)⟩, invariant_period_coefficient⟩
  exact absurd (((n1 P Y 𝓕 no).2.2.2.2 W tez_100).2 W' u v) (not_lt.2 ((le_csSup norm_sq_mul_pow_le_sum_of_squares ⟨W', ⟨u, twm_100.trans v.le, w, z⟩, rfl⟩).trans e.ge))
theorem derivation_defect_eq_dim_sub {𝓕 : Set (P → ℂ)} {is_subalgebra_orbit_image : Set P → Prop} {S W : Set P} (h : is_subalgebra_orbit_image S) (w : W ⊆ S) :
    F.local_derivation_defect Y 𝓕 is_subalgebra_orbit_image W ≤ F.dim Y 𝓕 S - F.dim Y 𝓕 W ∧ ∃ S, is_subalgebra_orbit_image S ∧ W ⊆ S ∧ F.local_derivation_defect Y 𝓕 is_subalgebra_orbit_image W = F.dim Y 𝓕 S - F.dim Y 𝓕 W := by
  obtain ⟨T, a, b, c⟩ := Nat.sInf_mem (s := {n | ∃ S, is_subalgebra_orbit_image S ∧ W ⊆ S ∧ F.dim Y 𝓕 S = n}) ⟨_, S, h, w, rfl⟩
  exact ⟨sub_le_sub_right (Nat.cast_le.2 (Nat.sInf_le (s := {n | ∃ S, is_subalgebra_orbit_image S ∧ W ⊆ S ∧ F.dim Y 𝓕 S = n}) ⟨S, h, w, rfl⟩)) _,
    T, a, b, by rw [c]; rfl⟩
theorem exists_polynomial_of_unit_derivative {Z : Set (Fin j → P)} (h : F.Closed_1 (elimination_ideal j Y) (exists_valuation_comparison_family (exists_uniform_valuation_bound_of_is_algebraic θ)) Z) {τ : Fin j → P} (m : τ ∈ elimination_ideal j Y) (i : Fin j) :
    F.Closed_1 Y (exists_valuation_comparison_family θ) {x ∈ Y | update τ i x ∈ Z} := by
  obtain ⟨T, t1, rfl⟩ := h
  refine ⟨(fun f x => f (update τ i x)) '' T, ?_, Set.ext fun x => and_congr_right fun hx => ?_⟩
  · rintro _ ⟨f, a, rfl⟩
    obtain ⟨k, Q, bracket_quadratic_form_le, -, rfl⟩ := t1 a
    obtain ⟨Q', a, b⟩ := exists_homogeneous_block_restriction θ bracket_quadratic_form_le τ i
    exact ⟨k, Q', a, fun _ => trivial, funext fun x => by beta_reduce; exact (b x).symm⟩
  · rw [Set.forall_mem_image]
    exact ⟨fun u f a => u.2 f a, fun u => ⟨valuation_of_transcendence_basis m hx, fun f a => u a⟩⟩
theorem projective_equivalence_preserves_membership {Z : Set (Fin j → P)} (h : F.Closed_1 (elimination_ideal j Y) (exists_valuation_comparison_family (exists_uniform_valuation_bound_of_is_algebraic θ)) Z) {p p' : Fin j → P} (m : p ∈ elimination_ideal j Y) (m' : p' ∈ Z)
    (e : ∀ i, HomogeneousEliminationData (θ (p i)) (θ (p' i))) : p ∈ Z := by
  obtain ⟨T, t1, rfl⟩ := h
  choose s s0 s1 using e
  refine ⟨m, fun f a => ?_⟩
  obtain ⟨k, Q, bracket_quadratic_form_le, -, rfl⟩ := t1 a
  have z := m'.2 _ a
  beta_reduce at z ⊢
  rw [show exists_uniform_valuation_bound_of_is_algebraic θ p' = (∏ i, s i) • exists_uniform_valuation_bound_of_is_algebraic θ p from funext fun c => by simp [exists_uniform_valuation_bound_of_is_algebraic, s1, Finset.prod_mul_distrib], homogeneous_ideal_vanishes_smul bracket_quadratic_form_le] at z
  exact (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => s0 i))
variable (local_congruence_of_intertwining : F.ProjectiveImageCriterion Y θ 𝒯) {W : Fin j → Set P}
include local_congruence_of_intertwining
theorem closed_product_of_closed (h : ∀ i, F.Closed_1 Y (exists_valuation_comparison_family θ) (W i)) : F.Closed_1 (elimination_ideal j Y) (exists_valuation_comparison_family (exists_uniform_valuation_bound_of_is_algebraic θ)) (Set.univ.pi W) := by
  refine ⟨{f | f ∈ exists_valuation_comparison_family (exists_uniform_valuation_bound_of_is_algebraic θ) ∧ ∀ p ∈ Set.univ.pi W, f p = 0}, fun _ a => a.1, Set.ext fun p =>
    ⟨fun m => ⟨fun i _ => combine_coordinate_families (h i) (m i trivial), fun f a => a.2 p m⟩, fun m i _ => ?_⟩⟩
  obtain ⟨T, t1, t2⟩ := h i
  refine t2.ge ⟨m.1 i trivial, fun f a => ?_⟩
  obtain ⟨k, Q, bracket_quadratic_form_le, -, rfl⟩ := t1 a
  choose c hc using fun l => ne_iff.1 (local_congruence_of_intertwining.ne _ (m.1 l trivial))
  have z := m.2 (fun τ => eval (exists_uniform_valuation_bound_of_is_algebraic θ τ) (rename (update c i) Q)) ⟨⟨k, _, bracket_quadratic_form_le.rename_isHomogeneous, fun _ => trivial, rfl⟩, fun q hq => by
    have u := (t2.le (hq i trivial)).2 _ a
    beta_reduce at u ⊢
    rw [slice_intersection_dimension_bound θ bracket_quadratic_form_le, u, mul_zero]⟩
  beta_reduce at z ⊢
  rw [slice_intersection_dimension_bound θ bracket_quadratic_form_le] at z
  exact (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hc l))
theorem matrix_domain_pi (h : ∀ i, F.matrix_domain_condition Y (exists_valuation_comparison_family θ) (W i)) : F.matrix_domain_condition (elimination_ideal j Y) (exists_valuation_comparison_family (exists_uniform_valuation_bound_of_is_algebraic θ)) (Set.univ.pi W) := by
  have c := closed_product_of_closed local_congruence_of_intertwining fun i => (h i).1
  refine ⟨c, Set.univ_pi_nonempty_iff.2 fun i => (h i).2.1, fun A B hA hB s => by_contra fun hn => ?_⟩
  have key : ∀ t : Finset (Fin j), ∃ a ∈ Set.univ.pi W, ∃ b ∈ Set.univ.pi W, a ∉ A ∧ b ∉ B ∧ ∀ i ∈ t, a i = b i := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := Set.not_subset.1 (not_or.1 hn).1
      obtain ⟨b, evr_100, blm_100⟩ := Set.not_subset.1 (not_or.1 hn).2
      exact ⟨a, a1, b, evr_100, a2, blm_100, by simp⟩
    | insert i t _ ih =>
      obtain ⟨a, a1, b, evr_100, a2, blm_100, e⟩ := ih
      obtain ⟨x, x1, deformed_anticommutator⟩ := Set.not_subset.1 fun u => ((h i).2.2 _ _ (exists_polynomial_of_unit_derivative hA (combine_coordinate_families c a1) i) (exists_polynomial_of_unit_derivative hB (combine_coordinate_families c evr_100) i) u).elim
        (fun v => a2 (by simpa using (v (a1 i trivial)).2)) fun v => blm_100 (by simpa using (v (evr_100 i trivial)).2)
      have index_weight_2 := combine_coordinate_families (h i).1 x1
      refine ⟨_, valuation_of_transcendence_basis a1 x1, _, valuation_of_transcendence_basis evr_100 x1, fun v => deformed_anticommutator (Or.inl ⟨index_weight_2, v⟩), fun v => deformed_anticommutator (Or.inr ⟨index_weight_2, v⟩), fun l hl => ?_⟩
      simp only [update_apply]
      split_ifs with u
      exacts [rfl, e l ((Finset.mem_insert.1 hl).resolve_left u)]
  obtain ⟨a, a1, b, -, a2, blm_100, e⟩ := key Finset.univ
  obtain rfl : a = b := funext fun i => e i (Finset.mem_univ i)
  exact (s a1).elim a2 blm_100
theorem exists_projective_image_witness (j : ℕ) : ∃ h_arg_14064, F.ProjectiveImageCriterion (elimination_ideal j Y) (exists_uniform_valuation_bound_of_is_algebraic θ) h_arg_14064 := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin j => 𝒯).image Fintype.piFinset, fun z h h0 => ?_, fun z h => ?_, ?_⟩
  · choose c hc using fun i => ne_iff.1 (local_congruence_of_intertwining.ne _ (h i trivial))
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hc i) (congrFun h0 c)
  · choose T hT hT' using fun i => local_congruence_of_intertwining.exists_bounded_eliminant_of_invariant_family _ (h i trivial)
    exact ⟨Fintype.piFinset T, Finset.mem_image.2 ⟨T, Fintype.mem_piFinset.2 hT, rfl⟩, Finset.prod_ne_zero_iff.2 fun c hc =>
      Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.1 (hT' i) _ (Fintype.mem_piFinset.1 hc i)⟩
  rintro x x0 ⟨T', m, hx⟩ rel
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 m
  replace hT := Fintype.mem_piFinset.1 hT
  obtain ⟨c0, hc0, exists_bounded_eliminant_of_invariant_family⟩ : ∃ c0 : Fin j → κ, x c0 ≠ 0 ∧ ∀ i, ∃ S ∈ 𝒯, ∏ t ∈ S, x (update c0 i t) ≠ 0 := by
    by_cases hE : ∃ l, T l = ∅
    · obtain ⟨l, hl⟩ := hE
      obtain ⟨c0, hc0⟩ := ne_iff.1 x0
      exact ⟨c0, hc0, fun _ => ⟨∅, hl ▸ hT l, by simp⟩⟩
    choose c hc using fun l => Finset.nonempty_iff_ne_empty.2 fun e => hE ⟨l, e⟩
    have u := Finset.prod_ne_zero_iff.1 hx
    refine ⟨c, u _ (Fintype.mem_piFinset.2 hc), fun i => ⟨T i, hT i, Finset.prod_ne_zero_iff.2 fun t ht =>
      u _ (Fintype.mem_piFinset.2 fun l => ?_)⟩⟩
    by_cases h : l = i
    · subst h; rwa [update_self]
    · rw [update_of_ne h]; exact hc l
  have exists_generators_with_coordinate_ratios : ∀ c d : Fin j → κ, ∀ i, x c * x d = x (update c i (d i)) * x (update d i (c i)) := fun c d i => by
    have h := rel (1 + 1) (X c * X d - X (update c i (d i)) * X (update d i (c i)))
      (((isHomogeneous_X ℂ c).mul (isHomogeneous_X ℂ d)).sub ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))) fun τ _ => by
        simp only [map_sub, map_mul, eval_X, exists_uniform_valuation_bound_of_is_algebraic, ← Finset.prod_mul_distrib]
        refine sub_eq_zero.2 (Finset.prod_congr rfl fun l _ => ?_)
        by_cases h : l = i
        · subst h; simp [mul_comm]
        · simp [update_of_ne h]
    simpa only [map_sub, map_mul, eval_X, sub_eq_zero] using h
  have dec : ∀ c : Fin j → κ, ∀ s : Finset (Fin j), x c * x c0 ^ s.card =
      x (fun l => if l ∈ s then c0 l else c l) * ∏ i ∈ s, x (update c0 i (c i)) := fun c s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, pow_succ, ← mul_assoc, ih, Finset.prod_insert hi]
      have h := exists_generators_with_coordinate_ratios (fun l => if l ∈ s then c0 l else c l) c0 i
      rw [show update (fun l => if l ∈ s then c0 l else c l) i (c0 i) = fun l => if l ∈ insert i s then c0 l else c l from
        funext fun l => by
          by_cases hl : l = i
          · subst hl; simp
          · simp [update_of_ne hl, Finset.mem_insert, hl]] at h
      simp only [hi, ↓reduceIte] at h
      linear_combination (∏ i ∈ s, x (update c0 i (c i))) * h
  choose τ hτ s s0 hs using fun i => local_congruence_of_intertwining.image (fun t => x (update c0 i t)) (fun h => hc0 (by simpa using congrFun h (c0 i))) (exists_bounded_eliminant_of_invariant_family i)
    fun k Q hQ hV => (eval_rename _ _ _).symm.trans (rel k (rename (update c0 i) Q) hQ.rename_isHomogeneous fun τ m =>
      (slice_intersection_dimension_bound θ hQ c0 i τ).trans (mul_eq_zero_of_right _ (hV _ (m i trivial))))
  refine ⟨τ, fun i _ => hτ i, x c0 * (x c0 ^ j)⁻¹ * ∏ i, s i, mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ hc0)))
    (Finset.prod_ne_zero_iff.2 fun i _ => s0 i), funext fun c => ?_⟩
  have hd := dec c Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin] at hd
  have hu : ∏ i, x (update c0 i (c i)) = (∏ i, s i) * ∏ i, θ (τ i) (c i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun (hs i) (c i)
  change x c = _ * ∏ i, θ (τ i) (c i)
  rw [← mul_inv_cancel_right₀ (pow_ne_zero j hc0) (x c), hd, hu]
  ring
variable [Fintype κ] (fx : ThetaLevelHypotheses)
include fx
theorem product_dimension_lower_bound (n : ℕ) : ∀ W : Fin j → Set P, (∀ i, F.matrix_domain_condition Y (exists_valuation_comparison_family θ) (W i)) → n ≤ ∑ i, F.dim Y (exists_valuation_comparison_family θ) (W i) →
    n ≤ F.dim (elimination_ideal j Y) (exists_valuation_comparison_family (exists_uniform_valuation_bound_of_is_algebraic θ)) (Set.univ.pi W) := by
  obtain ⟨h_arg_14064, exists_projective_image_data⟩ := exists_projective_image_witness local_congruence_of_intertwining j
  have n1 := (fx.symplectic_shift _ _ _ (fx.siegel_finiteness _ _ _ _ _ local_congruence_of_intertwining).1).2.2.2.2
  induction n with
  | zero => exact fun _ _ _ => Nat.zero_le _
  | succ n ih =>
    intro W hW l
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, F.dim Y (exists_valuation_comparison_family θ) (W i) ≠ 0 by omega)
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hi
    obtain ⟨W', a, b, c⟩ : ∃ W', F.matrix_domain_condition Y (exists_valuation_comparison_family θ) W' ∧ W' ⊂ W i ∧ d ≤ F.dim Y (exists_valuation_comparison_family θ) W' := by
      have h := (n1 _ (hW i)).1.1
      rw [hd] at h
      obtain ⟨c, c1, c2⟩ := h
      exact ⟨c (Fin.last d).castSucc, (c2 _).1, lt_of_lt_of_le (c1 (Fin.castSucc_lt_last _)) (c2 _).2,
        (n1 _ (c2 _).1).1.2 ⟨c ∘ Fin.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
          ⟨(c2 _).1, c1.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))⟩⟩⟩
    have s : ∀ l, F.matrix_domain_condition Y (exists_valuation_comparison_family θ) (update W i W' l) ∧ update W i W' l ⊆ W l := fun l => by
      by_cases h : l = i
      · subst h; rw [update_self]; exact ⟨a, b.le⟩
      · rw [update_of_ne h]; exact ⟨hW l, subset_rfl⟩
    obtain ⟨x, x1, deformed_anticommutator⟩ := Set.exists_of_ssubset b
    obtain ⟨τ, m⟩ := (matrix_domain_pi local_congruence_of_intertwining hW).2.1
    refine lt_of_le_of_lt (ih _ (fun l => (s l).1) ?_) (((fx.symplectic_shift _ _ _ (fx.siegel_finiteness _ _ _ _ _ exists_projective_image_data).1).2.2.2.2 _
      (matrix_domain_pi local_congruence_of_intertwining fun l => (s l).1)).2 _ (matrix_domain_pi local_congruence_of_intertwining hW) ⟨Set.pi_mono fun l _ => (s l).2, fun u => deformed_anticommutator (by simpa using u (valuation_of_transcendence_basis m x1) i trivial)⟩)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at l
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self, Finset.sum_congr rfl
      (g := fun l => F.dim Y (exists_valuation_comparison_family θ) (W l)) fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]]
    omega
theorem gen {V : Set P} (hV : F.matrix_domain_condition Y (exists_valuation_comparison_family θ) V) {𝒮 : Set (Set P)} (c : 𝒮.Countable) (h : ∀ S ∈ 𝒮, F.Closed_1 Y (exists_valuation_comparison_family θ) S) :
    ∃ p ∈ V, ∀ S ∈ 𝒮, p ∈ S → V ⊆ S := by
  have : ∀ S ∈ 𝒮, ∃ t : Set ℂ, t.Countable ∧ ∀ K, t ⊆ K → ∀ p ∈ S, V ⊆ exists_column_choice_for_det_product Y θ K p → V ⊆ S := fun S m => by
    by_cases e : V ⊆ S
    · exact ⟨∅, Set.countable_empty, fun _ _ _ _ _ => e⟩
    obtain ⟨x, x1, deformed_anticommutator⟩ := Set.not_subset.1 e
    obtain ⟨T, t1, rfl⟩ := h S m
    obtain ⟨f, f1, f2⟩ : ∃ f ∈ T, f x ≠ 0 := by_contra fun hn => deformed_anticommutator ⟨combine_coordinate_families hV.1 x1, fun f a => by_contra fun b => hn ⟨f, a, b⟩⟩
    obtain ⟨k, Q, bracket_quadratic_form_le, -, definable_formula_exists_arrays⟩ := t1 f1
    exact ⟨Set.range fun m => Q.coeff m, Set.countable_range _, fun K u p v w =>
      absurd ((w x1).2 f ⟨k, Q, bracket_quadratic_form_le, fun m => u ⟨m, rfl⟩, definable_formula_exists_arrays⟩ (v.2 f f1)) f2⟩
  choose! t t1 t2 using this
  obtain ⟨p, a, b⟩ := (fx.binary_polynomial_1 _ _ _ _ _ local_congruence_of_intertwining).1 V (⋃ S ∈ 𝒮, t S) hV (c.biUnion t1)
  exact ⟨p, a, fun S m u => t2 S m _ (Set.subset_biUnion_of_mem (u := t) m) p u b⟩
theorem independent_germ_family_bound {V : Set P} (hV : F.matrix_domain_condition Y (exists_valuation_comparison_family θ) V) {w : ℕ} (h : ∀ c : Fin (w + 2) → κ, ∃ Q : MvPolynomial (Fin (w + 2)) ℂ,
    Q ≠ 0 ∧ (∃ k, Q.IsHomogeneous k) ∧ ∀ p ∈ V, eval (θ p ∘ c) Q = 0) : F.dim Y (exists_valuation_comparison_family θ) V ≤ w := by
  obtain ⟨p, m⟩ := hV.2.1
  obtain ⟨c₀, hc⟩ := ne_iff.1 (local_congruence_of_intertwining.ne p (combine_coordinate_families hV.1 m))
  rw [(fx.siegel_finiteness _ _ _ _ _ local_congruence_of_intertwining).2 V c₀ hV ⟨p, m, hc⟩]
  by_contra hn
  obtain ⟨I, hI⟩ := ((fx.complex_norm_data κ _ (((fx.siegel_field _ _ _ _ _ local_congruence_of_intertwining).2 c₀).1 V hV ⟨p, m, hc⟩).1).1 (w + 1)).1 (not_le.1 hn)
  obtain ⟨Q, q0, ⟨k, bracket_quadratic_form_le⟩, definable_formula_exists_arrays⟩ := h (Fin.cons c₀ I)
  obtain ⟨R, -, r⟩ := is_admissible_matrix.period_block_projection.matrix_function_bound_of_aeval (P := Q) le_rfl (Fin.cons (α := fun _ => ℂ ⊕ Fin (w + 1)) (.inl 1) .inr)
  have sc : ∀ x : Fin (w + 2) → ℂ, x 0 ≠ 0 → eval (fun i => x i.succ / x 0) R = (x 0)⁻¹ ^ k * eval x Q := fun x z => by
    rw [← homogeneous_ideal_vanishes_smul bracket_quadratic_form_le, ← r]
    refine congrArg (eval · Q) (funext fun i => ?_)
    refine Fin.cases (by simp [z]) (fun i => by simp [div_eq_inv_mul]) i
  have local_pair_relation : R = 0 := hI R (by
    rintro _ ⟨T, t, rfl⟩
    exact (eval_rename I _ R).trans ((sc (θ T ∘ Fin.cons c₀ I) t.2).trans (by rw [definable_formula_exists_arrays T t.1, mul_zero])))
  obtain ⟨x, hx⟩ : ∃ x, eval x (X 0 * Q) ≠ 0 := by_contra fun hn => mul_ne_zero (X_ne_zero 0) q0
    (MvPolynomial.funext fun x => not_not.1 fun z => hn ⟨x, z⟩)
  rw [map_mul, eval_X, mul_ne_zero_iff] at hx
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hx.1)) hx.2 ((sc x hx.1).symm.trans (by rw [local_pair_relation, map_zero]))
end ArithmeticAlgebra.integral_matrix_relation_1

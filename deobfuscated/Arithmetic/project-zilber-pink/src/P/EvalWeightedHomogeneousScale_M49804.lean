import P.ArithmeticFunctionFamily_M02216
import P.MatrixActionMemOfMapsLe_M10249
import P.IsAlgebraicOfSubset_M72093

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.U.arithmetic_family_specialization_condition
open SiegelGeometry Matrix MvPolynomial ConePolynomialRelations
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j M : ℕ}

theorem eval_weighted_homogeneous_scale {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hm]
  ring

theorem valuation_aeval_le_one_and_ev {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    eval x (aeval f P) = eval (fun i => eval x (f i)) P := eval₂Hom_bind₁ _ _ _ _

theorem combine_coordinate_families {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (h : F.Closed_1 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1

theorem independent_germ_family_bound (f : ThetaLevelHypotheses) (lv : Ari_100 g M) {W : Set (WittCoordinateLift g)} (hW : Sub M W) {K : Set ℂ} {w : ℕ} {ω : ℝ}
    (h : complex_set_ideal_degree_condition K M w ω W) : mollify_support_and_fderiv M W ≤ w := by
  have dyadic_quadratic_valuation_bound := f.siegel_finite_family g M _ lv.1
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (dyadic_quadratic_valuation_bound.ne τ (combine_coordinate_families hW.1 hτ))
  have e : mollify_support_and_fderiv M W = _ := (f.siegel_finiteness _ _ _ _ _ dyadic_quadratic_valuation_bound).2 W c₀ hW ⟨τ, hτ, h0⟩
  by_contra k
  obtain ⟨i, hi⟩ := ((f.complex_norm_data _ _ (((f.siegel_field _ _ _ _ _ dyadic_quadratic_valuation_bound).2 c₀).1 W hW ⟨τ, hτ, h0⟩).1).1 (w + 1)).1 (by omega)
  obtain ⟨-, P, -, P0, ⟨⟨n, -, hn⟩, -⟩, z⟩ := h (Fin.cons c₀ i)
  have ev : ∀ x : Fin (w + 2) → ℂ, x 0 ≠ 0 → eval (fun a => x a.succ / x 0)
      (aeval (Fin.cons 1 X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) = (x 0)⁻¹ ^ n * eval x P := fun x x0 => by
    rw [valuation_aeval_le_one_and_ev, ← eval_weighted_homogeneous_scale hn]
    congr 2
    funext a
    refine Fin.cases ?_ (fun a => ?_) a
    · simp [x0]
    · simp [div_eq_inv_mul]
  have entry_condition := hi (aeval (Fin.cons 1 X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) (by
    rw [F.vanishing_of_homogeneous_saturation, mem_vanishingIdeal_iff]
    rintro _ ⟨σ, ⟨a, b⟩, rfl⟩
    rw [aeval_eq_eval, eval_rename]
    exact (ev (number_field_evaluation_estimate M σ ∘ Fin.cons c₀ i) b).trans (by rw [z σ a, mul_zero]))
  refine mul_ne_zero (X_ne_zero (0 : Fin (w + 2))) P0 (MvPolynomial.funext fun x => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
  intro x0
  have := ev x x0
  rw [entry_condition, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (inv_ne_zero x0))

theorem coeff_rename_mem_ideal_neighborhood {σ τ : Type} (c : σ → τ) {P : MvPolynomial σ ℂ} (h : ∀ m, P.coeff m ∈ bounded_ideal_neighborhood) (m) :
    (rename c P).coeff m ∈ bounded_ideal_neighborhood := by
  choose q hq using h
  have : P = MvPolynomial.map (Rat.castHom ℂ) (∑ m ∈ P.support, monomial m (q m)) := by simp [map_monomial, hq]
  rw [this, ← map_rename, coeff_map]
  exact ⟨_, rfl⟩

theorem valuation_of_transcendence_basis {α : Type} {V : Set α} {τ : Fin j → α} (h : ∀ i, τ i ∈ V) (i : Fin j) {x : α} (hx : x ∈ V) (l : Fin j) :
    Function.update τ i x l ∈ V := by
  rw [Function.update_apply]
  split_ifs
  exacts [hx, h l]

theorem exists_homogeneous_block_restriction (eval_sum_elim_eq_algebra_map_mul : mv_polynomial_degree_bound_1) {P : MvPolynomial (FiniteRelationWitnesses (j * g) M) ℂ} {k : ℕ} (hP : P.IsHomogeneous k) {τ : Fin j → WittCoordinateLift g}
    (h : ∀ i, τ i ∈ exi_130 g) (i : Fin j) : ∃ Q : MvPolynomial (FiniteRelationWitnesses g M) ℂ, Q.IsHomogeneous k ∧
      ∀ x ∈ exi_130 g, eval (number_field_evaluation_estimate M x) Q = eval (number_field_evaluation_estimate M (block_diagonal_adjoint (Function.update τ i x))) P := by
  refine ⟨aeval (fun c => C (∏ l ∈ Finset.univ.erase i, number_field_evaluation_estimate M (τ l) (c ∘ Sum.map (height_estimate_of_quartic_duplication l) (height_estimate_of_quartic_duplication l))) *
    X (c ∘ Sum.map (height_estimate_of_quartic_duplication i) (height_estimate_of_quartic_duplication i))) P, by
      simpa only [one_mul] using hP.aeval _ fun c => isHomogeneous_C_mul_X _ _, fun x hx => ?_⟩
  rw [valuation_aeval_le_one_and_ev]
  congr 2
  funext c
  rw [((eval_sum_elim_eq_algebra_map_mul g j).1 _ (valuation_of_transcendence_basis h i hx)).2, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, map_mul,
    eval_C, eval_X]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])

theorem both {V : Set (WittCoordinateLift g)} (hV : Sub M V) {P Q : MvPolynomial (FiniteRelationWitnesses g M) ℂ} {k l : ℕ} (hP : P.IsHomogeneous k)
    (hQ : Q.IsHomogeneous l) {a b : WittCoordinateLift g} (ha : a ∈ V) (hb : b ∈ V) (pa : eval (number_field_evaluation_estimate M a) P ≠ 0)
    (rational_matrix_bound_of_similitude : eval (number_field_evaluation_estimate M b) Q ≠ 0) : ∃ x ∈ V, eval (number_field_evaluation_estimate M x) P ≠ 0 ∧ eval (number_field_evaluation_estimate M x) Q ≠ 0 := by
  have cl : ∀ {P : MvPolynomial (FiniteRelationWitnesses g M) ℂ} {k : ℕ}, P.IsHomogeneous k →
      Closed_1 (level_function_space M) {τ ∈ exi_130 g | eval (number_field_evaluation_estimate M τ) P = 0} := fun {P k} h =>
    ⟨{fun τ => eval (number_field_evaluation_estimate M τ) P}, Set.singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  by_contra hn
  rcases hV.2.2 _ _ (cl hP) (cl hQ) (fun x hx => by
    by_cases e : eval (number_field_evaluation_estimate M x) P = 0
    · exact Or.inl ⟨combine_coordinate_families hV.1 hx, e⟩
    · exact Or.inr ⟨combine_coordinate_families hV.1 hx, by_contra fun e' => hn ⟨x, hx, e, e'⟩⟩) with h | h
  exacts [pa (h ha).2, rational_matrix_bound_of_similitude (h hb).2]

def vanishes_on_lifts (V : Set (WittCoordinateLift g)) (P : MvPolynomial (FiniteRelationWitnesses (j * g) M) ℂ) : Prop :=
  ∃ τ : Fin j → WittCoordinateLift g, (∀ i, τ i ∈ V) ∧ eval (number_field_evaluation_estimate M (block_diagonal_adjoint τ)) P ≠ 0

theorem vanishes_on_lifts.mul (eval_sum_elim_eq_algebra_map_mul : mv_polynomial_degree_bound_1) {V : Set (WittCoordinateLift g)} (hV : Sub M V) {P Q : MvPolynomial (FiniteRelationWitnesses (j * g) M) ℂ} {k l : ℕ}
    (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) (p : vanishes_on_lifts V P) (q : vanishes_on_lifts V Q) : vanishes_on_lifts V (P * Q) := by
  have key : ∀ s : Finset (Fin j), ∃ a b : Fin j → WittCoordinateLift g, (∀ i, a i ∈ V) ∧ (∀ i, b i ∈ V) ∧
      eval (number_field_evaluation_estimate M (block_diagonal_adjoint a)) P ≠ 0 ∧ eval (number_field_evaluation_estimate M (block_diagonal_adjoint b)) Q ≠ 0 ∧ ∀ i ∈ s, a i = b i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, evr_100, blm_100⟩ := q
      exact ⟨a, b, a1, evr_100, a2, blm_100, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, b, a1, evr_100, a2, blm_100, e⟩ := ih
      obtain ⟨P', p1, p2⟩ := exists_homogeneous_block_restriction eval_sum_elim_eq_algebra_map_mul hP (fun i => combine_coordinate_families hV.1 (a1 i)) i
      obtain ⟨Q', bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_homogeneous_block_restriction eval_sum_elim_eq_algebra_map_mul hQ (fun i => combine_coordinate_families hV.1 (evr_100 i)) i
      obtain ⟨x, hx, x1, deformed_anticommutator⟩ := both hV p1 bracket_quadratic_form_le (a1 i) (evr_100 i)
        (by rwa [p2 _ (combine_coordinate_families hV.1 (a1 i)), Function.update_eq_self])
        (by rwa [definable_formula_exists_arrays _ (combine_coordinate_families hV.1 (evr_100 i)), Function.update_eq_self])
      refine ⟨_, _, valuation_of_transcendence_basis a1 i hx, valuation_of_transcendence_basis evr_100 i hx, p2 x (combine_coordinate_families hV.1 hx) ▸ x1, definable_formula_exists_arrays x (combine_coordinate_families hV.1 hx) ▸ deformed_anticommutator, fun l hl => ?_⟩
      simp only [Function.update_apply]
      split_ifs with h
      exacts [rfl, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, b, a1, -, a2, blm_100, e⟩ := key Finset.univ
  obtain rfl : a = b := funext fun i => e i (Finset.mem_univ i)
  exact ⟨a, a1, by rw [map_mul]; exact mul_ne_zero a2 blm_100⟩

theorem exists_auxiliary_polynomial_1 (eval_sum_elim_eq_algebra_map_mul : mv_polynomial_degree_bound_1) {V : Set (WittCoordinateLift g)} (hV : Sub M V) (D : ℕ) (t : Finset (Set (WittCoordinateLift (j * g))))
    (h : ∀ W ∈ t, ∃ P, CommonFormallyEtaleHypersurfaceChart Set.univ D P ∧ vanishes_on_lifts V P ∧ ∀ T ∈ W, eval (number_field_evaluation_estimate M T) P = 0) :
    ∃ (Θ : MvPolynomial (FiniteRelationWitnesses (j * g) M) ℂ) (k : ℕ), k ≤ t.card * D ∧ Θ.IsHomogeneous k ∧ vanishes_on_lifts V Θ ∧
      ∀ W ∈ t, ∀ T ∈ W, eval (number_field_evaluation_estimate M T) Θ = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hV.2.1
    exact ⟨1, 0, Nat.zero_le _, isHomogeneous_one _ _, ⟨fun _ => x, fun _ => hx, by simp⟩, by simp⟩
  | insert W t hW ih =>
    obtain ⟨Θ, k, a1, a2, a3, le_one_sub_inv_mul⟩ := ih fun W' m => h W' (Finset.mem_insert_of_mem m)
    obtain ⟨P, ⟨⟨l, evr_100, blm_100⟩, -⟩, def_100, par_102⟩ := h W (Finset.mem_insert_self _ _)
    refine ⟨Θ * P, k + l, by rw [Finset.card_insert_of_notMem hW, add_mul, one_mul]; omega, a2.mul blm_100,
      a3.mul eval_sum_elim_eq_algebra_map_mul hV a2 blm_100 def_100, fun W' m T hT => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.1 m with rfl | m
    · rw [par_102 T hT, mul_zero]
    · rw [le_one_sub_inv_mul W' m T hT, zero_mul]

theorem lift_vanishing_reduction (eval_sum_elim_eq_algebra_map_mul : mv_polynomial_degree_bound_1) {V : Set (WittCoordinateLift g)} (hV : Sub M V) {Θ : MvPolynomial (FiniteRelationWitnesses (j * g) M) ℂ} {k D : ℕ} (hk : k ≤ D)
    (hΘ : Θ.IsHomogeneous k) (nz : vanishes_on_lifts V Θ) (z : ∀ W : Fin j → Set (WittCoordinateLift g), (∀ i, Sub M (W i) ∧ W i ⊆ V ∧
      transfer_definable_iff_from_distinguished_model M (W i) < transfer_definable_iff_from_distinguished_model M V) → ∀ τ : Fin j → WittCoordinateLift g, (∀ i, τ i ∈ W i) → eval (number_field_evaluation_estimate M (block_diagonal_adjoint τ)) Θ = 0) : locus_degree_bound M D V := by
  by_contra hn
  have key : ∀ s : Finset (Fin j), ∃ a : Fin j → WittCoordinateLift g, (∀ i, a i ∈ V) ∧ eval (number_field_evaluation_estimate M (block_diagonal_adjoint a)) Θ ≠ 0 ∧
      ∀ i ∈ s, ∃ W, (Sub M W ∧ W ⊆ V ∧ transfer_definable_iff_from_distinguished_model M W < transfer_definable_iff_from_distinguished_model M V) ∧ a i ∈ W := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := nz
      exact ⟨a, a1, a2, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, a1, a2, e⟩ := ih
      obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_homogeneous_block_restriction eval_sum_elim_eq_algebra_map_mul hΘ (fun i => combine_coordinate_families hV.1 (a1 i)) i
      by_contra hc
      refine hn ⟨Q, ⟨⟨k, hk, bracket_quadratic_form_le⟩, fun _ => trivial⟩, ⟨a i, a1 i, by
        rwa [definable_formula_exists_arrays _ (combine_coordinate_families hV.1 (a1 i)), Function.update_eq_self]⟩, fun W tez_100 twm_100 analytic_tensor_entry x hx => by_contra fun x0 =>
          hc ⟨_, valuation_of_transcendence_basis a1 i (twm_100 hx), definable_formula_exists_arrays x (combine_coordinate_families hV.1 (twm_100 hx)) ▸ x0, fun l hl => ?_⟩⟩
      rw [Function.update_apply]
      split_ifs with h
      exacts [⟨W, ⟨tez_100, twm_100, analytic_tensor_entry⟩, hx⟩, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, -, a2, e⟩ := key Finset.univ
  choose W tez_100 twm_100 using fun i => e i (Finset.mem_univ i)
  exact a2 (z W tez_100 a twm_100)

theorem exists_orbit_with_local_defect (f : ThetaLevelHypotheses) (lv : Ari_100 g M) {Z P : Set (WittCoordinateLift g)} {b : ℕ} (hb : ∀ W, Sub M W → W ⊆ Z → mollify_support_and_fderiv M W ≤ b)
    (hP : Sub M P) (s : P ⊆ Z) : ∃ W, ideal_rank_relation M Z W ∧ P ⊆ W ∧ transfer_definable_iff_from_distinguished_model M W ≤ transfer_definable_iff_from_distinguished_model M P := by
  have n1 := (f.symplectic_shift _ _ _ (f.siegel_finiteness _ _ _ _ _ (f.siegel_finite_family g M _ lv.1)).1).2.2.2.2
  have norm_sq_mul_pow_le_sum_of_squares : BddAbove {n | ∃ W, (Sub M W ∧ W ⊆ Z ∧ P ⊆ W ∧ transfer_definable_iff_from_distinguished_model M W ≤ transfer_definable_iff_from_distinguished_model M P) ∧ mollify_support_and_fderiv M W = n} :=
    ⟨b, by rintro _ ⟨W, w, rfl⟩; exact hb W w.1 w.2.1⟩
  obtain ⟨W, w, e⟩ := Nat.sSup_mem (by exact ⟨_, P, ⟨hP, s, subset_rfl, le_rfl⟩, rfl⟩) norm_sq_mul_pow_le_sum_of_squares
  refine ⟨W, ⟨w.1, w.2.1, fun W' a b c => lt_of_not_ge fun d => ?_⟩, w.2.2⟩
  have h1 : mollify_support_and_fderiv M W < mollify_support_and_fderiv M W' := (n1 W w.1).2 W' a b
  have h2 := le_csSup norm_sq_mul_pow_le_sum_of_squares ⟨W', ⟨a, c, w.2.2.1.trans b.1, d.trans w.2.2.2⟩, rfl⟩
  omega

theorem witt_lift_neighborhood_basis (f : ThetaLevelHypotheses) (lv : Ari_100 g M) {K : Subfield ℂ} (hK : IsAlgClosed K) {p : WittCoordinateLift g} (hp : p ∈ exi_130 g) :
    Sub M (F.exists_column_choice_for_det_product (exi_130 g) (number_field_evaluation_estimate M) K p) ∧ F.exists_column_choice_for_det_product (exi_130 g) (number_field_evaluation_estimate M) K p ⊆ witt_lift_neighborhood M p ∧
      ∀ W, p ∈ W → W ⊆ F.exists_column_choice_for_det_product (exi_130 g) (number_field_evaluation_estimate M) K p → transfer_definable_iff_from_distinguished_model M W = sd p - mollify_support_and_fderiv M W := by
  have dyadic_quadratic_valuation_bound := f.siegel_finite_family g M _ lv.1
  have sp := f.siegel_polynomial_condition g M _ lv.1 lv.2
  obtain ⟨a, b⟩ := (f.finite_place_chordal_laws _ _ _ _ _ _ _ _ _ dyadic_quadratic_valuation_bound sp).2.1 K hK p hp
  refine ⟨((f.binary_polynomial_1 _ _ _ _ _ dyadic_quadratic_valuation_bound).2 (sp.sub _ sp.top).2 K hK p hp).1, a, fun W x y => ?_⟩
  rw [← ((f.siegel_polynomial_condition_8 g M _ lv.1).2.2 p hp).2.1]
  exact b W x y

theorem support_difference_bound (f : ThetaLevelHypotheses) (lv : Ari_100 g M) {W : Set (WittCoordinateLift g)} (hW : Sub M W) {p : WittCoordinateLift g} (hp : p ∈ W) :
    (sd p : ℤ) - mollify_support_and_fderiv M W ≤ transfer_definable_iff_from_distinguished_model M W := by
  have dyadic_quadratic_valuation_bound := f.siegel_finite_family g M _ lv.1
  obtain ⟨a, b, -⟩ := (f.siegel_polynomial_condition_8 g M _ lv.1).2.2 p (combine_coordinate_families hW.1 hp)
  obtain ⟨S, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := Nat.sInf_mem (s := {n | ∃ S, dyadic_derivation_condition (trace_span_of_paired_scalars g M) S ∧ W ⊆ S ∧ dim (level_function_space M) S = n})
    ⟨_, _, (f.siegel_polynomial_condition g M _ lv.1 lv.2).top, combine_coordinate_families hW.1, rfl⟩
  have : mollify_support_and_fderiv M (witt_lift_neighborhood M p) ≤ mollify_support_and_fderiv M S := (f.symplectic_shift _ _ _ (f.siegel_finiteness _ _ _ _ _ dyadic_quadratic_valuation_bound).1).2.2.2.1 _ _ (a.2 ⟨s1, s2 hp⟩)
  rw [transfer_definable_iff_from_distinguished_model, local_derivation_defect, ← mul_vec_eq_zero_of_det_ne_zero, ← b]
  exact sub_le_sub_right (Nat.cast_le.2 this) _

theorem slice_intersection_dimension_bound (f : ThetaLevelHypotheses) (alg : multivariate_polynomial_system_condition) (lv : Ari_100 g M) {V : Set (WittCoordinateLift g)} {𝔩 : Lie g} {τ₀ q : WittCoordinateLift g} (n : lie_subspace_compatible 𝔩 τ₀)
    (hV : V ⊆ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)) (hq : q ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) :
    transfer_definable_iff_from_distinguished_model M V + mollify_support_and_fderiv M V + Module.finrank ℂ ↥(slice 𝔩 q ⊓ slice (subobject_of_weighted_submodule q) q) ≤ sd q + dyadic_quadratic_valuation_bound 𝔩 τ₀ := by
  obtain ⟨a1, a2, a3⟩ := (f.siegel_polynomial_continuity g 𝔩 τ₀ n).2.1 q hq
  obtain ⟨𝔥, evr_100, blm_100, -, def_100⟩ := (f.siegel_matrix_data g q).2.2.1 𝔩 a1
  obtain ⟨c1, c2, -⟩ := (f.siegel_matrix_data g q).2.1 𝔥 evr_100
  rw [a2, c2] at blm_100
  have := Nat.sInf_le (s := {n | ∃ S, dyadic_derivation_condition (trace_span_of_paired_scalars g M) S ∧ V ⊆ S ∧ dim (level_function_space M) S = n})
    ⟨_, ((f.siegel_polynomial_condition_8 g M _ lv.1).1 _).2 ⟨𝔥, q, evr_100, rfl⟩, fun x hx =>
      let ⟨γ, u, y, v, w⟩ := hV hx; ⟨γ, u, y, blm_100 v, w⟩, ((alg g M _ lv.1).1 𝔥 q c1).2⟩
  rw [transfer_definable_iff_from_distinguished_model, local_derivation_defect, sub_add_cancel]
  omega

theorem theta_level_polynomial_estimate (f : ThetaLevelHypotheses) (alg : multivariate_polynomial_system_condition) : polynomial_specialization_of_degree_and_identity := by
  intro eval_sum_elim_eq_algebra_map_mul up low gen cut g j M μ δ ω R V lv polynomial_model_element hR hM hω hj hV integral_coordinate_specialization deg
  classical
  obtain ⟨K, K1, K2⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K := by
    haveI := differential_coordinate_value.countable_subfield_closure_finset ∅
    exact ⟨_, differential_coordinate_value.countable_algebraic_closure_1 (Subfield.closure ((∅ : Finset ℂ) : Set ℂ)),
      differential_coordinate_value.is_alg_closed_relative_closure_1 _⟩
  have sV := combine_coordinate_families hV.1
  obtain ⟨Z, int_109⟩ : ∃ Z, Z = {T ∈ exi_130 (j * g) | ∀ P ∈ {P : MvPolynomial (FiniteRelationWitnesses (j * g) M) ℂ | CommonFormallyEtaleHypersurfaceChart bounded_ideal_neighborhood δ P ∧
    ∀ T ∈ block_diagonal_adjoint '' {τ : Fin j → WittCoordinateLift g | ∀ i, τ i ∈ V}, eval (number_field_evaluation_estimate M T) P = 0}, eval (number_field_evaluation_estimate M T) P = 0} := ⟨_, rfl⟩
  obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := integral_coordinate_specialization Z ⟨_, fun P h => h.1, int_109⟩
  have hermitian_coordinate_derivation : ∀ W, Sub M W → W ⊆ Z → mollify_support_and_fderiv M W ≤ μ + j * mollify_support_and_fderiv M V := fun W a b => independent_germ_family_bound f polynomial_model_element a (K := bounded_ideal_neighborhood) (ω := δ) fun c => by
    obtain ⟨e, P, e1, P0, ⟨⟨n, n1, power_growth_estimate_of_le_pow⟩, cf⟩, z⟩ := deg c
    refine ⟨e, P, e1, P0, ⟨⟨n, n1, power_growth_estimate_of_le_pow⟩, cf⟩, fun T hT => ?_⟩
    rw [← eval_rename]
    exact (int_109.subset (b hT)).2 _ ⟨⟨⟨n, n1.trans (Nat.cast_le.1 e1), power_growth_estimate_of_le_pow.rename_isHomogeneous⟩, coeff_rename_mem_ideal_neighborhood c cf⟩,
      fun T' h => by rw [eval_rename]; exact z T' h⟩
  obtain ⟨x, hx⟩ := hV.2.1
  have ex : ∃ k, ∃ 𝔩 τ, lie_subspace_compatible 𝔩 τ ∧ V ⊆ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ) ∧ dyadic_quadratic_valuation_bound 𝔩 τ = k := by
    obtain ⟨-, -, 𝔰, a, b, -⟩ := (f.siegel_matrix_data g x).2.2.2 (sV hx)
    obtain ⟨c1, c2, -⟩ := (f.siegel_matrix_data g x).2.1 𝔰 a
    exact ⟨_, 𝔰, x, c1, fun y hy => ⟨1, one_mem _, y, c2 ▸ b ▸ sV hy, (arithmetic_action_one_eq_id f.matrix_nondegenerate y).symm⟩, rfl⟩
  obtain ⟨𝔩, τ₀, n, hl, prime_bound_of_valuation_reduction⟩ := Nat.find_spec ex
  obtain ⟨p₀, g1, g2, -⟩ := gen g j M (fun _ => V) K lv polynomial_model_element K1 K2 fun _ => hV
  have lo := low g j M V p₀ _ lv hV (fun i => (g1 i).1) (fun h_arg_6425 τ a b => Nat.find_min' ex ⟨h_arg_6425, τ, a, b, rfl⟩)
    fun τ h => (witt_lift_neighborhood_basis f polynomial_model_element K2 ((eval_sum_elim_eq_algebra_map_mul g j).1 p₀ fun i => sV (g1 i).1).1).2.1 (g2 τ h)
  rw [← prime_bound_of_valuation_reduction] at lo
  obtain ⟨Θ, k, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := exists_auxiliary_polynomial_1 eval_sum_elim_eq_algebra_map_mul hV (E 1 R) (def_101.toFinset.filter fun W => block_diagonal_adjoint p₀ ∉ W) fun W m => by
    obtain ⟨m1, dot_product_singleton_words⟩ := Finset.mem_filter.1 m
    have ad_cube_apply_eq_ad_apply := def_101.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := cut _ M ω R W polynomial_model_element hR hM hω ad_cube_apply_eq_ad_apply.1 (matrix_criterion_of_valuation_reduction W ad_cube_apply_eq_ad_apply)
    by_contra hc
    refine dot_product_singleton_words (c2.superset ⟨((eval_sum_elim_eq_algebra_map_mul g j).1 p₀ fun i => sV (g1 i).1).1, fun P hP => by_contra fun P0 =>
      hc ⟨P, c1 P hP, ⟨p₀, fun i => (g1 i).1, P0⟩, fun T hT => (c2.subset hT).2 P hP⟩⟩)
  refine lift_vanishing_reduction eval_sum_elim_eq_algebra_map_mul hV (t1.trans ?_) t2 matrix_submodule_bound_combined fun W hW τ hτ => ?_
  · have : (def_101.toFinset.filter fun W => block_diagonal_adjoint p₀ ∉ W).card ≤ R :=
      (Finset.card_filter_le _ _).trans ((Set.ncard_eq_toFinset_card _ def_101 ▸ ist_100).trans hω)
    exact con_101 (k := 1) hR ((Le.mul (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 1 this)) (Le.measure_singleton_eq_zero le_rfl) : Le 1 _ _).mono)
  obtain ⟨p, h1, h2, h3⟩ := gen g j M W K lv polynomial_model_element K1 K2 fun i => (hW i).1
  have coordinate_condition_comp := fun i => (hW i).2.1 (h1 i).1
  have bp := ((eval_sum_elim_eq_algebra_map_mul g j).1 p fun i => sV (coordinate_condition_comp i)).1
  obtain ⟨d1, -, d2⟩ := witt_lift_neighborhood_basis f polynomial_model_element K2 bp
  obtain ⟨W', tez_100, twm_100, analytic_tensor_entry⟩ := exists_orbit_with_local_defect f polynomial_model_element hermitian_coordinate_derivation d1 fun T hT => int_109.superset ⟨hT.1, fun P ⟨⟨⟨n, _, power_growth_estimate_of_le_pow⟩, cf⟩, z⟩ =>
    hT.2 _ ⟨n, P, power_growth_estimate_of_le_pow, fun m => let ⟨q, e⟩ := cf m; e ▸ SubfieldClass.ratCast_mem K q, rfl⟩ (z _ ⟨p, coordinate_condition_comp, rfl⟩)⟩
  refine integral_base_of_positive_level W' (Finset.mem_filter.2 ⟨def_101.mem_toFinset.2 tez_100, fun m => ?_⟩) _ (twm_100 (h2 τ hτ))
  choose γ _ q bracket_quadratic_form_le definable_formula_exists_arrays using fun i => hl (coordinate_condition_comp i)
  obtain ⟨γ', hγ⟩ := (eval_sum_elim_eq_algebra_map_mul g j).2.2 γ
  have e1 : sd (block_diagonal_adjoint p) = sd (block_diagonal_adjoint q) := by
    rw [funext definable_formula_exists_arrays, ← hγ q fun i => (bracket_quadratic_form_le i).1]
    exact degree_arithmetic_action f.matrix_nondegenerate f.siegel_group_condition γ' ((eval_sum_elim_eq_algebra_map_mul g j).1 q fun i => (bracket_quadratic_form_le i).1).1
  have u := up g j 𝔩 τ₀ q n bracket_quadratic_form_le
  have s1 : ∑ i, (Module.finrank ℂ ↥(slice 𝔩 (q i) ⊓ slice (subobject_of_weighted_submodule (q i)) (q i)) + (mollify_support_and_fderiv M V + 1)) ≤
      ∑ i, (mollify_support_and_fderiv M (W i) + dyadic_quadratic_valuation_bound 𝔩 τ₀) := Finset.sum_le_sum fun i _ => by
    have a := slice_intersection_dimension_bound f alg lv n hl (bracket_quadratic_form_le i)
    have b := (witt_lift_neighborhood_basis f lv K2 (sV (coordinate_condition_comp i))).2.2 _ (h1 i).1 (h1 i).2
    have c := (hW i).2.2
    have d : sd (p i) = sd (q i) := by rw [definable_formula_exists_arrays i]; exact degree_arithmetic_action f.matrix_nondegenerate f.siegel_group_condition _ (bracket_quadratic_form_le i).1
    omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at s1
  have a := support_difference_bound f polynomial_model_element tez_100.1 m
  have b := hermitian_coordinate_derivation W' tez_100.1 tez_100.2.1
  have c := d2 _ (by exact ⟨bp, fun _ _ h => h⟩) subset_rfl
  omega

end PolynomialMatrix_4.U.arithmetic_family_specialization_condition

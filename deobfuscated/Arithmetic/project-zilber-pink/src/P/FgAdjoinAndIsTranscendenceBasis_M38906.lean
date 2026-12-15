import P.DifferentialExactness_M26410
import P.ValuationComparisonOfLinearForms_M85573
import P.ValuationBoundOfFourTermRelation_M18263

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.Y
open SiegelGeometry Matrix MvPolynomial ConePolynomialRelations
variable {g : ℕ} {𝓕 : Set (WittCoordinateLift g → ℂ)} {Γ : Subgroup (GermExpressionBound g)} {S V W W' : Set (WittCoordinateLift g)}

theorem fg_adjoin_and_is_transcendence_basis (h : Closed_1 𝓕 W) : W ⊆ exi_130 g := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ h => h.1

theorem derivation_coordinate_valuation (h : search_procedure_spec 𝓕 Γ) (W) : BddAbove (exists_convex_interpolation_data 𝓕 W) :=
  h.2.2.1.bddAbove.mono (by rintro _ ⟨c, h1, h2⟩; exact ⟨c, h1, fun i => ⟨(h2 i).1, fg_adjoin_and_is_transcendence_basis (h2 i).1.1⟩⟩)

theorem independent_germ_family_bound (h : search_procedure_spec 𝓕 Γ) (s : W ⊆ W') : dim 𝓕 W ≤ dim 𝓕 W' :=
  csSup_le_csSup' (derivation_coordinate_valuation h _) fun _ ⟨c, h1, h2⟩ => ⟨c, h1, fun i => ⟨(h2 i).1, (h2 i).2.trans s⟩⟩

theorem invariant_closed_set_comparison (h : search_procedure_spec 𝓕 Γ) (a : matrix_domain_condition 𝓕 W) (b : matrix_domain_condition 𝓕 W') (s : W ⊂ W') :
    dim 𝓕 W < dim 𝓕 W' := by
  obtain ⟨c, h1, h2⟩ := Nat.sSup_mem (s := exists_convex_interpolation_data 𝓕 W)
    ⟨0, fun _ => W, Subsingleton.strictMono (α := Fin 1) _, fun _ => ⟨a, subset_rfl⟩⟩ (derivation_coordinate_valuation h W)
  unfold dim
  generalize sSup (exists_convex_interpolation_data 𝓕 W) = n at c h1 h2
  refine le_csSup (derivation_coordinate_valuation h W') ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · refine i.lastCases ?_ fun j => ?_
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact (h2 _).2.trans_ssubset s
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact h1 Fin.castSucc_lt_succ
  · refine i.lastCases ?_ fun j => ?_
    · rw [Fin.snoc_last]; exact ⟨b, subset_rfl⟩
    · rw [Fin.snoc_castSucc]; exact ⟨(h2 j).1, (h2 j).2.trans s.subset⟩

theorem exists_maximal_superset (h : search_procedure_spec 𝓕 Γ) {P : Set (WittCoordinateLift g) → Prop} (hP : ∀ Y, P Y → matrix_domain_condition 𝓕 Y) (a : P W) :
    ∃ W', W ⊆ W' ∧ Maximal P W' := by
  have b : BddAbove (dim 𝓕 '' {Y | P Y ∧ W ⊆ Y}) :=
    ⟨_, Set.forall_mem_image.2 fun Y hY => independent_germ_family_bound h (fg_adjoin_and_is_transcendence_basis (hP Y hY.1).1)⟩
  obtain ⟨Y, h1, h2⟩ := Nat.sSup_mem (Set.Nonempty.image _ (by exact ⟨W, a, subset_rfl⟩)) b
  exact ⟨Y, h1.2, h1.1, fun Y' p s => by_contra fun n => (invariant_closed_set_comparison h (hP _ h1.1) (hP _ p) ⟨s, n⟩).not_ge
    (h2 ▸ le_csSup b ⟨Y', ⟨p, h1.2.trans s⟩, rfl⟩)⟩

theorem one_matrix_action (τ : WittCoordinateLift g) : arithmeticAction_1 (1 : upper_half_plane_relation g ℤ) τ = τ := by
  rw [arithmeticAction_1, den, Matrix.map_one _ Int.cast_zero Int.cast_one, ← fromBlocks_one, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp

theorem orbit_subset_of_invariant_1 (h : search_procedure_spec (filtered_piece_le_homogeneous_image Γ) Γ) (c : Closed_1 (filtered_piece_le_homogeneous_image Γ) W) {τ} (hτ : τ ∈ W) :
    {τ' | ∃ γ ∈ Γ, τ' = arithmeticAction_1 γ.1 τ} ⊆ W := fun τ' h' => by
  obtain ⟨T, t, rfl⟩ := c
  refine ⟨fg_adjoin_and_is_transcendence_basis (h.1 τ hτ.1).1 h', fun f hf => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := h'
  obtain ⟨k, hk⟩ := t hf
  rw [hk.inv γ hγ τ hτ.1, hτ.2 f hf, mul_zero]

theorem exists_domain_pair (h : search_procedure_spec (filtered_piece_le_homogeneous_image Γ) Γ) (hV : matrix_domain_condition (filtered_piece_le_homogeneous_image Γ) V) (l : IsLeast {S | dyadic_derivation_condition Γ S ∧ V ⊆ S} S) {T τ}
    (t : dyadic_derivation_condition Γ T) (d : dim (filtered_piece_le_homogeneous_image Γ) V + dim (filtered_piece_le_homogeneous_image Γ) T < dim (filtered_piece_le_homogeneous_image Γ) S) (hτ : τ ∈ V ∩ T) :
    ∃ W, domain_pair_condition (filtered_piece_le_homogeneous_image Γ) Γ V W ∧ τ ∈ W ∧ dim (filtered_piece_le_homogeneous_image Γ) W < dim (filtered_piece_le_homogeneous_image Γ) V := by
  obtain ⟨W, tez_100, ⟨a, b, c⟩, twm_100⟩ := exists_maximal_superset h (P := fun Y => matrix_domain_condition (filtered_piece_le_homogeneous_image Γ) Y ∧ Y ⊆ V ∧
    local_derivation_defect (filtered_piece_le_homogeneous_image Γ) Γ Y ≤ dim (filtered_piece_le_homogeneous_image Γ) T) (fun _ p => p.1) ⟨h.1 τ (fg_adjoin_and_is_transcendence_basis hV.1 hτ.1), orbit_subset_of_invariant_1 h hV.1 hτ.1, by
      have := Nat.sInf_le (s := {n | ∃ S, dyadic_derivation_condition Γ S ∧ {τ' | ∃ γ ∈ Γ, τ' = arithmeticAction_1 γ.1 τ} ⊆ S ∧ dim (filtered_piece_le_homogeneous_image Γ) S = n})
        ⟨T, t, orbit_subset_of_invariant_1 h (h.2.1 T t).1 hτ.2, rfl⟩
      simp only [local_derivation_defect]
      omega⟩
  refine ⟨W, ⟨a, b, fun Y y s1 s2 => not_le.1 fun n => s1.2 (twm_100 ⟨y, s2, n.trans c⟩ s1.1)⟩, tez_100 ⟨1, Γ.one_mem, (one_matrix_action τ).symm⟩,
    invariant_closed_set_comparison h a hV ⟨b, fun e => ?_⟩⟩
  obtain rfl := b.antisymm e
  obtain ⟨S', a', b', k⟩ := Nat.sInf_mem (s := {n | ∃ S, dyadic_derivation_condition Γ S ∧ W ⊆ S ∧ dim (filtered_piece_le_homogeneous_image Γ) S = n}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := independent_germ_family_bound h (l.2 ⟨a', b'⟩)
  simp only [local_derivation_defect] at c
  omega

theorem eval_scale_of_homogeneous {ι : Type} {P : MvPolynomial ι ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (c : ℂ) (x : ι → ℂ) :
    eval (fun i => c * x i) P = c ^ k * eval x P := by
  simp only [eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∑ i ∈ d.support, d i = k := by
    show d.degree = k
    rw [Finsupp.degree_eq_weight_one]; exact hP (mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]
  ring
theorem homogeneous_eval_normalize_2 {r k : ℕ} {P : MvPolynomial (Fin (r + 1)) ℂ} (hP : P.IsHomogeneous k) {x : Fin (r + 1) → ℂ} (h : x 0 ≠ 0) :
    eval x P = x 0 ^ k * eval (Fin.cons 1 fun i => x i.succ / x 0) P := by
  rw [← eval_scale_of_homogeneous hP]
  congr 2
  funext i
  refine i.cases (by simp) fun i => ?_
  rw [Fin.cons_succ, mul_div_cancel₀ _ h]
theorem exists_nonzero_integer_specialization {r k : ℕ} {P : MvPolynomial (Fin (r + 1)) ℂ} (hP : P.IsHomogeneous k)
    (h : ∀ x : Fin r → ℂ, eval (Fin.cons 1 x) P = 0) : P = 0 := by
  refine (mul_eq_zero.1 (MvPolynomial.funext (p := X 0 * P) (q := 0) fun x => ?_)).resolve_left (X_ne_zero _)
  by_cases h0 : x 0 = 0
  · simp [h0]
  · rw [map_mul, homogeneous_eval_normalize_2 hP h0, h, mul_zero, mul_zero, map_zero]
theorem general_position_ratio_of_eval_zero (K : Subfield ℂ) {e : ℕ} {P : MvPolynomial (Fin 2) ℂ} (h0 : P ≠ 0) (hP : CommonFormallyEtaleHypersurfaceChart K e P) {x : Fin 2 → ℂ}
    (hx : x 0 ≠ 0) (h : eval x P = 0) : complex_intermediate_field_bound.GeneralPosition_1 K e {x 1 / x 0} := by
  obtain ⟨⟨k, ke, hk⟩, hc⟩ := hP
  let p : Polynomial K := ∑ m ∈ P.support, Polynomial.monomial (m 1) ⟨P.coeff m, hc m⟩
  have ev : ∀ y : Fin 1 → ℂ, Polynomial.aeval (y 0) p = eval (Fin.cons 1 y) P := fun y => by
    simp only [p, map_sum, Polynomial.aeval_monomial, eval_eq']
    refine Finset.sum_congr rfl fun m _ => congrArg _ (Eq.trans ?_ (Fin.prod_univ_two _).symm)
    exact ((congrArg (· * _) (one_pow _)).trans (one_mul _)).symm
  have p0 : p ≠ 0 := fun e => h0 (exists_nonzero_integer_specialization hk fun y => by rw [← ev, e, map_zero])
  have p1 : Polynomial.aeval (x 1 / x 0) p = 0 := (ev fun i => x i.succ / x 0).trans
    ((mul_eq_zero.1 ((homogeneous_eval_normalize_2 hk hx).symm.trans h)).resolve_left (pow_ne_zero _ hx))
  have hi : IsIntegral K (x 1 / x 0) := IsAlgebraic.isIntegral ⟨p, p0, p1⟩
  refine ⟨_, IntermediateField.adjoin.finiteDimensional hi, ?_, IntermediateField.subset_adjoin _ _⟩
  rw [IntermediateField.adjoin.finrank hi]
  refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ p1) p0).trans (Polynomial.natDegree_sum_le_of_forall_le _ _
    fun m hm => (Polynomial.natDegree_monomial_le _).trans ?_)
  exact ((Finsupp.le_degree 1 m).trans (le_totalDegree hm)).trans (hk.totalDegree_le.trans ke)
theorem general_position_finset_image (K : Subfield ℂ) {ι : Type} (s : Finset ι) (x : ι → ℂ) {n : ℕ} (h : ∀ i, complex_intermediate_field_bound.GeneralPosition_1 K n {x i}) :
    complex_intermediate_field_bound.GeneralPosition_1 K (n ^ s.card) (x '' s) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨L, _, l1, exists_square_decomposition_of_quartic⟩ := ih
    obtain ⟨L', _, exi_119, exists_affine_fourth_power_repr⟩ := h a
    refine ⟨L ⊔ L', inferInstance, (IntermediateField.finrank_sup_le L L').trans ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha, pow_succ]; exact Nat.mul_le_mul l1 exi_119
    · rw [Finset.coe_insert, Set.image_insert_eq]
      exact Set.insert_subset ((le_sup_right : L' ≤ _) (exists_affine_fourth_power_repr rfl)) fun y hy => (le_sup_left : L ≤ _) (exists_square_decomposition_of_quartic hy)
theorem rename_coeff_mem (K : Subfield ℂ) {ι ι' : Type} (f : ι → ι') {P : MvPolynomial ι ℂ} (h : ∀ m, P.coeff m ∈ K) (m) :
    (rename f P).coeff m ∈ K := by
  classical
  rw [P.as_sum, map_sum, coeff_sum]
  refine sum_mem fun d _ => ?_
  rw [rename_monomial, coeff_monomial]
  split_ifs
  exacts [h d, zero_mem K]

variable {K : IntermediateField ℚ ℂ} {M : ℕ} {ω ω' : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}

theorem intermediate_polynomial_of_search_and_growth (h : search_procedure_spec (filtered_piece_le_homogeneous_image Γ) Γ) (f : subgroup_growth_condition Γ K M ω ω' V) : intermediate_polynomial_condition_3 Γ K M ω ω' V := by
  have o : {Q | Maximal (fun Y => dyadic_derivation_condition Γ Y ∧ Y ⊆ V) Q} ⊆ {W | domain_pair_condition (filtered_piece_le_homogeneous_image Γ) Γ V W} := fun Q hQ => by
    refine ⟨h.2.1 Q hQ.1.1, hQ.1.2, fun W w s1 s2 => ?_⟩
    have shifted_commutator_sandwich_eq_zero := Nat.sInf_le (s := {n | ∃ S, dyadic_derivation_condition Γ S ∧ Q ⊆ S ∧ dim (filtered_piece_le_homogeneous_image Γ) S = n})
      ⟨Q, hQ.1.1, subset_rfl, rfl⟩
    obtain ⟨S₀, l, -⟩ := h.2.2.2 W w
    obtain ⟨S, a, b, mul_106⟩ := Nat.sInf_mem (s := {n | ∃ S, dyadic_derivation_condition Γ S ∧ W ⊆ S ∧ dim (filtered_piece_le_homogeneous_image Γ) S = n})
      ⟨_, S₀, l.1, l.2, rfl⟩
    have := invariant_closed_set_comparison h w (h.2.1 S a) ⟨b, fun c => s1.2 (b.trans (hQ.2 ⟨a, c.trans s2⟩ (s1.1.trans b)))⟩
    simp only [local_derivation_defect]
    omega
  refine ⟨(f.1.subset o).toFinset, le_trans (Nat.cast_le.2 ?_) f.2.1, fun Q hQ => ?_, fun S a b => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ (f.1.subset o)]; exact Set.ncard_le_ncard o f.1
  · have hQ := (Set.Finite.mem_toFinset _).1 hQ
    obtain ⟨d, S, l, c⟩ := f.2.2 Q (o hQ)
    exact ⟨hQ.1.1, hQ.1.2, d, (l.2 ⟨hQ.1.1, subset_rfl⟩).antisymm l.1.2 ▸ c⟩
  · obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_maximal_superset h (P := fun Y => dyadic_derivation_condition Γ Y ∧ Y ⊆ V) (fun Y p => h.2.1 Y p.1) ⟨a, b⟩
    exact ⟨Q, (Set.Finite.mem_toFinset _).2 definable_formula_exists_arrays, bracket_quadratic_form_le⟩

theorem finite_subgroup_growth_bound (h : search_procedure_spec (filtered_piece_le_homogeneous_image Γ) Γ) (hn : ∀ τ ∈ exi_130 g, number_field_evaluation_estimate M τ ≠ 0) (f : subgroup_growth_condition Γ K M ω ω' V) :
    dim_one_orbit_and_subgroup_growth Γ K M ω ω' V := fun hV d S l => by
  classical
  choose! p hp using fun (W : Set (WittCoordinateLift g)) (hW : domain_pair_condition (filtered_piece_le_homogeneous_image Γ) Γ V W) => hW.1.2.1
  refine ⟨f.1.toFinset.image p, le_trans (Nat.cast_le.2 (Finset.card_image_le.trans
    (Set.ncard_eq_toFinset_card _ f.1).ge)) f.2.1, Finset.forall_mem_image.2 fun W hW =>
      (f.1.mem_toFinset.1 hW).2.1 (hp W (f.1.mem_toFinset.1 hW)), fun T t s d' τ hτ => ?_⟩
  obtain ⟨W, o, m, w⟩ := exists_domain_pair h hV l t (by omega) hτ
  have e : ∀ x ∈ W, W ⊆ {τ' | ∃ γ ∈ Γ, τ' = arithmeticAction_1 γ.1 x} := fun x hx => by_contra fun n => by
    have := invariant_closed_set_comparison h (h.1 _ (fg_adjoin_and_is_transcendence_basis o.1.1 hx)) o.1 ⟨orbit_subset_of_invariant_1 h o.1.1 hx, n⟩
    omega
  obtain ⟨derivative_transformed_section, T₀, l₀, c⟩ := f.2.2 W o
  rw [show dim (filtered_piece_le_homogeneous_image Γ) W = 0 by omega] at derivative_transformed_section
  refine ⟨⟨p W, Finset.mem_image_of_mem p ((Set.Finite.mem_toFinset _).2 o), e _ (hp W o) m⟩, ?_, T₀,
    ⟨⟨l₀.1.1, l₀.1.2 m⟩, fun T' t' => l₀.2 ⟨t'.1, (e τ m).trans (orbit_subset_of_invariant_1 h (h.2.1 T' t'.1).1 t'.2)⟩⟩, c⟩
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hn τ (fg_adjoin_and_is_transcendence_basis hV.1 hτ.1))
  obtain ⟨L, l1, exists_square_decomposition_of_quartic, exi_119⟩ := general_position_finset_image K.toSubfield Finset.univ (tangent_minor_cross_identity M c₀ τ) (n := ⌊ω⌋₊) fun i => by
    obtain ⟨k, P, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := derivative_transformed_section ![c₀, i]
    obtain ⟨L, a, b, c⟩ := general_position_ratio_of_eval_zero K.toSubfield mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection (x := number_field_evaluation_estimate M τ ∘ ![c₀, i]) h0 (scaled_product_le_scaled_sq τ m)
    exact ⟨L, a, b.trans (Nat.le_floor shifted_commutator_sandwich_eq_zero), c⟩
  refine ⟨L, l1, by simpa [two_mul] using exists_square_decomposition_of_quartic, fun c₁ c => ?_⟩
  have := div_mem (exi_119 ⟨c, Finset.mem_univ c, rfl⟩) (exi_119 ⟨c₁, Finset.mem_univ c₁, rfl⟩)
  rwa [tangent_minor_cross_identity, tangent_minor_cross_identity, div_div_div_cancel_right₀ h0] at this

theorem alg_100 (f : ThetaLevelHypotheses) (hl : Sig_100 g M 𝒯) (hG : level_action_with_cyclotomic_multiplier g M) (hΓ : Over Γ M) (hV : matrix_domain_condition (filtered_piece_le_homogeneous_image Γ) V) :
    ∃ c : Fin (dim (filtered_piece_le_homogeneous_image Γ) V + 1) → FiniteRelationWitnesses g M, ∀ (k : ℕ) (P : MvPolynomial (Fin (dim (filtered_piece_le_homogeneous_image Γ) V + 1)) ℂ), P.IsHomogeneous k →
      (∀ τ ∈ V, eval (number_field_evaluation_estimate M τ ∘ c) P = 0) → P = 0 := by
  have orbit_height := f.siegel_finite_family g M 𝒯 hl
  obtain ⟨hno, exists_bounded_integer_kernel_generators⟩ := f.siegel_finiteness _ _ _ _ _ orbit_height
  obtain ⟨-, -, hidx, -, nonvanishing_on_closed_ball_of_frequently, hinv, -, -⟩ := f.binary_map_property_1 g M 𝒯 hl
  obtain ⟨τ₀, h₀⟩ := hV.2.1
  obtain ⟨W, o, m, d⟩ := (GroupActions.subalgebra_orbit_invariance (a := fun (γ : GermExpressionBound g) τ => arithmeticAction_1 γ.1 τ) (W' := V) (f.siegel_polynomial_condition_7 g M 𝒯 hl Γ hΓ) f.symplectic_shift hno
    (fun τ hτ => ⟨arithmetic_action_one_eq_id f.matrix_nondegenerate τ, fun γ _ => ⟨matrix_action_mem_of_maps_le f.matrix_nondegenerate γ hτ, fun δ _ => arithmetic_action_mul_1 f.matrix_nondegenerate δ γ hτ⟩⟩)
    (fun W hW => ⟨orbit_of_closed_set f.matrix_nondegenerate hidx hinv Γ hW, fun γ _ => nonvanishing_on_closed_ball_of_frequently γ W hW⟩)
    (fun S hS γ _ => (f.siegel_polynomial_condition_8 g M 𝒯 hl).2.1 S hS γ) (exists_trace_span_transform f.matrix_nondegenerate hl hΓ)
    (f.finite_place_chordal_laws _ _ _ _ _ _ _ _ _ orbit_height (f.siegel_polynomial_condition g M 𝒯 hl hG)).1 hV.1 ⟨hV, subset_rfl, fun _ _ a b => (a.2 b).elim⟩).2 τ₀ h₀
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (orbit_height.ne τ₀ (fg_adjoin_and_is_transcendence_basis hV.1 h₀))
  obtain ⟨j, hj⟩ := ((f.complex_norm_data _ _ (((f.siegel_field _ _ _ _ _ orbit_height).2 c₀).1 W o.1 ⟨τ₀, m, h0⟩).1).1 (dim (filtered_piece_le_homogeneous_image Γ) V)).1
    (d.symm.trans (exists_bounded_integer_kernel_generators W c₀ o.1 ⟨τ₀, m, h0⟩)).le
  refine ⟨Fin.cons c₀ j, fun k P hP h => exists_nonzero_integer_specialization hP fun x => ?_⟩
  have ev : ∀ y : Fin (dim (filtered_piece_le_homogeneous_image Γ) V) → ℂ, aeval y (bind₁ (Fin.cons 1 X) P) = eval (Fin.cons 1 y) P := fun y => by
    rw [aeval_bind₁]
    refine congrArg (fun z => eval z P) (funext fun i => ?_)
    exact i.cases (by simp) fun i => by simp
  rw [← ev, hj (bind₁ (Fin.cons 1 X) P) ?_, map_zero]
  rintro _ ⟨τ, ⟨t1, t2⟩, rfl⟩
  rw [aeval_rename, ev]
  exact (mul_eq_zero.1 ((homogeneous_eval_normalize_2 hP (x := number_field_evaluation_estimate M τ ∘ Fin.cons c₀ j) t2).symm.trans (h τ (o.2.1 t1)))).resolve_left
    (pow_ne_zero _ t2)

theorem theta_polynomial_growth_bound (x : ThetaLevelHypotheses) (hl : Sig_100 g M 𝒯) (hG : level_action_with_cyclotomic_multiplier g M) (hΓ : Over Γ M) (h : search_procedure_spec (filtered_piece_le_homogeneous_image Γ) Γ)
    (f : subgroup_growth_condition Γ K M ω ω' V) : exists_polynomial_nonzero_on_subset Γ K M ω V := fun hV S l => by
  classical
  obtain ⟨c, hc⟩ := alg_100 x hl hG hΓ hV
  let s := f.1.toFinset.filter fun W => dim (filtered_piece_le_homogeneous_image Γ) W < dim (filtered_piece_le_homogeneous_image Γ) V
  have key : ∀ W ∈ s, ∃ (k : ℕ) (P : MvPolynomial (Fin (dim (filtered_piece_le_homogeneous_image Γ) V + 1)) ℂ), (k : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous k ∧
      (∀ m, P.coeff m ∈ K.toSubfield) ∧ ∀ τ ∈ W, eval (number_field_evaluation_estimate M τ ∘ c) P = 0 := fun W hW => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hW
    have le : dim (filtered_piece_le_homogeneous_image Γ) W + 2 ≤ dim (filtered_piece_le_homogeneous_image Γ) V + 1 := by omega
    obtain ⟨e, P, shifted_commutator_sandwich_eq_zero, mul_106, ⟨⟨k, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩, connected_invariant_open_comparison⟩, card_orthogonal_set_le⟩ := (f.2.2 W (f.1.mem_toFinset.1 a)).1 (c ∘ Fin.castLE le)
    exact ⟨k, rename (Fin.castLE le) P, (Nat.cast_le.2 ad_mul_vec_eq_inclusion_mul_ad_mul_projection).trans shifted_commutator_sandwich_eq_zero, fun e => mul_106 (rename_injective _ (Fin.castLE_injective le)
      (e.trans (map_zero _).symm)), scaled_product_le_scaled_sq.rename_isHomogeneous, rename_coeff_mem K.toSubfield _ connected_invariant_open_comparison, fun τ hτ => by
        rw [eval_rename]; exact card_orthogonal_set_le τ hτ⟩
  choose! k P p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul closed_pair_orbit_bound using key
  have hom := IsHomogeneous.prod s P k projection_eq_of_bracket_eq_zero
  refine ⟨∑ W ∈ s, k W, rename c (∏ W ∈ s, P W), ?_, ⟨⟨_, le_rfl, hom.rename_isHomogeneous⟩,
    rename_coeff_mem K.toSubfield _ (local_approximation_bound.coeff_prod_mem_subfield (K := K.toSubfield) s P transpose_mul_form_eq_form_mul)⟩, ?_, fun T t _ d τ hτ => ?_⟩
  · have a : (s.card : ℝ) ≤ ω := le_trans (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans
      (Set.ncard_eq_toFinset_card _ f.1).ge)) f.2.1
    rw [Nat.cast_sum, sq]
    refine (Finset.sum_le_card_nsmul _ _ _ p1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right a ((Nat.cast_nonneg _).trans a)
  · by_contra! n
    exact Finset.prod_ne_zero_iff.2 p2 (hc _ _ hom fun τ hτ => by rw [← eval_rename]; exact n τ hτ)
  · obtain ⟨W, o, m, w⟩ := exists_domain_pair h hV l t d hτ
    have hW : W ∈ s := Finset.mem_filter.2 ⟨f.1.mem_toFinset.2 o, w⟩
    rw [eval_rename, map_prod]
    exact Finset.prod_eq_zero hW (closed_pair_orbit_bound W hW τ m)

theorem exactness_of_scalar_integrality (x : ThetaLevelHypotheses) (zp : matrix_differential_hypothesis_1) (hl : Sig_100 g M 𝒯) (hG : level_action_with_cyclotomic_multiplier g M) {C κ} (b : derivation_scalar_integrality g M C κ) : DifferentialExactness g M C κ := by
  rintro Γ hΓ V hV δ D e K he hK hc _ _ rfl rfl
  have h := (zp g Γ ⟨M, hl.1, hΓ⟩).1
  have f := (b Γ hΓ V hV).2 δ D e K he hK hc
  exact ⟨intermediate_polynomial_of_search_and_growth h f, theta_polynomial_growth_bound x hl hG hΓ h f, finite_subgroup_growth_bound h (x.siegel_finite_family g M 𝒯 hl).ne f⟩

theorem valuation_descent_of_reduction (x : ThetaLevelHypotheses) (zp : matrix_differential_hypothesis_1) (hG : unlikely_intersection_height_bound_2) (u : PolynomialMatrix_4.Uniform_1) : Uniform_1 := fun g => by
  obtain ⟨M₀, h₀, h⟩ := ((x.siegel_differentiability g).eve_100 (hG g)).eve_100 (u g)
  refine ⟨M₀, h₀, fun M hM hd => ?_⟩
  obtain ⟨⟨⟨𝒯, l⟩, ga⟩, C, κ, b⟩ := h M hM hd
  exact ⟨C, κ, exactness_of_scalar_integrality x zp l ga b⟩
theorem polynomial_system_of_valuation_bounds (x : ThetaLevelHypotheses) (zp : matrix_differential_hypothesis_1) (good : analytic_number_field_condition_1) (e : PolynomialMatrix_4.residue_model_polynomial_vector_condition) : residue_model_polynomial_vector_condition := fun g M hM hd =>
  exactness_of_scalar_integrality x zp (good g M hM hd).field_tower_polynomial_criterion (good g M hM hd).exists_independent_descent (e g M hM hd)

theorem torsion_conjecture_of_theta_and_analytic_bounds (x : ThetaLevelHypotheses) (hq : ∀ g M, 0 < M → ∀ T, T ∈ relation_witness_subsets g M ↔ weighted_degree_sequence_condition.finite_witness_condition T) (good : analytic_number_field_condition_1) (exists_quadratic_lattice_bound : arithmetic_analytic_condition_1) (pairing_bound_of_geometric_decay : analytic_bounds_of_prime_power_window)
    (eqn : analytic_number_field_bound) (ht : exponential_parameter_transfer) (complex_of_rooted_direction_system : arithmetic_analytic_bound_of_theta_frame) : torsion_conjecture := by
  intro g M hM hd Γ hΓ d τ hτ exists_weighted_homogeneous_monic_relation
  have g_of_lefschetz_and_symmetric_operators := good g M hM hd
  generalize hb : E 20 M = b at g_of_lefschetz_and_symmetric_operators
  have definable_vector_combination := g_of_lefschetz_and_symmetric_operators.exi_138
  obtain ⟨e1, e2⟩ := pairing_bound_of_geometric_decay g M b g_of_lefschetz_and_symmetric_operators
  have lv : weighted_degree_sequence_condition.Ari_100 g M := ⟨dvd_trans ⟨4, rfl⟩ g_of_lefschetz_and_symmetric_operators.dvd, ⟨_, g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion, hq g M hM⟩, g_of_lefschetz_and_symmetric_operators.exists_independent_descent, _, e1⟩
  have h := ht g M _ lv ⟨g_of_lefschetz_and_symmetric_operators.mono (le_expansion 30 b), e1, (eqn g M b g_of_lefschetz_and_symmetric_operators lv).mono (up le_rfl)⟩
  rw [exp_iterate_add] at h
  have c := complex_of_rooted_direction_system g M _ (definable_vector_combination.E _) (exists_alg_hom_of_relations _ g_of_lefschetz_and_symmetric_operators.standard_growth_le) hM (exists_alg_hom_of_relations _ g_of_lefschetz_and_symmetric_operators.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [exp_iterate_add] at c
  have exists_finite_level_representatives : (0 : ℝ) < N.dist_le_of_rare_residue_error g := by exact_mod_cast N.residue_error_bound_pos g
  have separating_coordinates_smul : matrix_transform_bounds g (1 / N.dist_le_of_rare_residue_error g) (E (3 + (40 + 30)) b) := (exists_quadratic_lattice_bound g _ b definable_vector_combination g_of_lefschetz_and_symmetric_operators.standard_growth_le (one_div_pos.2 exists_finite_level_representatives)
    (by rw [one_div, inv_inv]; exact_mod_cast g_of_lefschetz_and_symmetric_operators.red.2.2)).mono (le_exp_bound_of_le le_rfl)
  have k : 2 * E (3 + (40 + 30)) b + 3 ≤ exists_integral_lift_of_integer M := by
    refine le_trans (con_101 definable_vector_combination (Le.add (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero le_rfl)) Le.exists_exponential_counting_parameters)) ?_
    rw [← hb, exp_iterate_add]
    exact (iterate_le_ackermann_2 (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  clear h e1 e2 hb
  generalize E (3 + (40 + 30)) b = B at c separating_coordinates_smul k
  generalize exists_integral_lift_of_integer M = κ at k
  obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := c d τ hτ exists_weighted_homogeneous_monic_relation
  obtain ⟨-, t1, t2⟩ := x.siegel_polynomial_condition_8 g M _ g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion
  obtain ⟨l, -, matrix_submodule_bound_combined⟩ := t2 τ hτ
  have d1 : 1 ≤ d := by
    obtain ⟨L, _, blm_100, -⟩ := exists_weighted_homogeneous_monic_relation
    exact Module.finrank_pos.trans_le blm_100
  refine ⟨mem_of_iterate_smul_relation Γ (witt_lift_neighborhood M τ), ⟨⟨(exists_trace_span_transform x.matrix_nondegenerate g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion hΓ _).2 ⟨_, l.1.1, rfl⟩, 1, Γ.one_mem, τ, l.1.2, (one_matrix_action τ).symm⟩,
    fun S' hS' => ?_⟩, theta_level_transform_bound x g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion hΓ (fun τ hτ => (g_of_lefschetz_and_symmetric_operators.red.1 τ hτ).imp fun _ => g_of_lefschetz_and_symmetric_operators.red.2.1 _) separating_coordinates_smul
      ((matrix_submodule_bound_combined n).2 ⟨𝔥, h1, h2, h3⟩) ?_⟩
  · obtain ⟨S₀, s0, rfl⟩ := (exists_trace_span_transform x.matrix_nondegenerate g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion hΓ _).1 hS'.1
    obtain ⟨γ, hγ, τ₀, m, e⟩ := hS'.2
    rintro _ ⟨δ, hδ, y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := l.2 ⟨t1 S₀ s0 γ, τ₀, m, e.symm⟩ hy
    refine ⟨δ * γ, mul_mem hδ hγ, z, hz, (arithmetic_action_mul_1 x.matrix_nondegenerate δ γ ?_).symm⟩
    obtain ⟨_, -, rfl⟩ := s0
    obtain ⟨ε, -, z', hz', rfl⟩ := hz
    exact matrix_action_mem_of_maps_le x.matrix_nondegenerate ε hz'.1
  · have : B * n ^ 2 ≤ (κ * d) ^ κ :=
      calc B * n ^ 2 ≤ B * (B * d ^ B) ^ 2 := by gcongr
        _ = B ^ 3 * d ^ (2 * B) := by ring
        _ ≤ κ ^ κ * d ^ κ := Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) 3).trans
          (Nat.pow_le_pow_right (by omega) (by omega))) (Nat.pow_le_pow_right d1 (by omega))
        _ = _ := (mul_pow _ _ _).symm
    exact_mod_cast this

end PolynomialMatrix_4.Y

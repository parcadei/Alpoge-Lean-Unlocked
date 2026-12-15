module
public import P.GeneratingPointChartEstimate_M28797
public import P.SmoothPresentationComparison_M67201
public import P.ExistsHomogeneousSubstitution_M14860
public import P.FgAdjoinAndIsTranscendenceBasis_M56140

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

namespace absolute_value_bound_1

theorem homogeneous_scale_invariant {F n ι' : Type} [Field F] [NumberField F] (e : ℕ) (x : n → F) (t : ι' → F) {c : F}
    (hc : c ≠ 0) (V : Finset (FinitePlace F)) :
    finite_place_height e (c • x) (fun i => c ^ e * t i) V = finite_place_height e x t V := by
  have key : ∀ a : AbsoluteValue F ℝ, a c ≠ 0 → Real.log ((⨆ l, a ((c • x) l)) ^ e / ⨆ i, a (c ^ e * t i)) =
      Real.log ((⨆ l, a (x l)) ^ e / ⨆ i, a (t i)) := by
    intro a ha
    have h1 : (⨆ l, a ((c • x) l)) = a c * ⨆ l, a (x l) := by
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp [map_mul]
    have h2 : (⨆ i, a (c ^ e * t i)) = a c ^ e * ⨆ i, a (t i) := by
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp [map_mul, map_pow]
    rw [h1, h2, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ ha)]
  unfold finite_place_height
  congr 1
  · exact Finset.sum_congr rfl fun v _ => congrArg (fun s => (v.mult : ℝ) * s) (key v.1 (v.1.pos hc).ne')
  · exact Finset.sum_congr rfl fun w _ => key w.1 (w.1.pos hc).ne'

theorem coordinate_height_eq_zero {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : HomogeneousCoefficientSystem ρ) (hΛ : ∀ b, ω.Λ b = ∅) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    ω.filtered_finite_place_log_norm_sum z = 0 := by
  unfold HomogeneousCoefficientSystem.filtered_finite_place_log_norm_sum
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  rw [finsum_eq_if, if_neg]
  intro wed_100
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun l => v.valuation F (z l)) Finset.univ_nonempty
  obtain ⟨j, hj⟩ := wed_100 o (hΛ o)
  exact absurd (ho j (Finset.mem_univ j)) (not_le.2 hj)

theorem map_aeval_int {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : τ → A)
    (q : MvPolynomial τ ℤ) : φ (aeval v q) = aeval (fun i => φ (v i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem place_aeval {K F τ : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) (t : τ → K) (ht : ∀ i, t i ∈ z.A)
    (q : MvPolynomial τ ℤ) : z.val (aeval t q) = aeval (fun i => z.val (t i)) q := by
  set t' : τ → z.A := fun i => ⟨t i, ht i⟩
  have e : ((aeval t' q : z.A) : K) = aeval t q := by
    rw [show ((aeval t' q : z.A) : K) = z.A.subtype (aeval t' q) from rfl, map_aeval_int]
    rfl
  have hmem : aeval t q ∈ z.A := e ▸ (aeval t' q).2
  rw [w_arith.V.FieldValuedPoint.val, dif_pos hmem]
  have h1 : (⟨aeval t q, hmem⟩ : z.A) = aeval t' q := Subtype.ext e.symm
  rw [h1, map_aeval_int]
  exact congrArg (fun v => aeval v q) (funext fun i => by rw [w_arith.V.FieldValuedPoint.val, dif_pos (ht i)])

theorem iterate_product_sum_le {G G' G'' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (hJ' : theta_locus_at 1 G' G'') {g m d : ℕ} (hgm : g ≤ m)
    (hm : G^[50] m ≤ G' g) : g ≤ G^[4] m ∧ G (G^[4] m) ≤ G'' g ∧
      G (G^[4] m) * G^[4] m * G^[30] (m + d) + G (G^[4] m + d) ≤ G'' (g + d) := by
  have hG := blo_104.1
  have hG' := hJ'.1
  obtain ⟨hlt, -, -, h_loc_11490, hsum, -⟩ := polynomial_presentation_property G hG
  obtain ⟨hlt', -, -, h_arg_6136, hsum', -, -, -, h_arg_12565, -⟩ := polynomial_presentation_property G' hG'
  have hGG' : ∀ x, G x ≤ G' x := fun x => (hG.le_jump_of_two_iterate_bounds x).trans (blo_104.2 x)
  have h_le_4540 : ∀ x, G' x ≤ G'' x := fun x => (hG'.le_jump_of_two_iterate_bounds x).trans (hJ'.2 x)
  have exists_strip_exp_power : ∀ n y, G^[n] y ≤ G'^[n] y := by
    intro n
    induction n with
    | zero => intro y; exact le_rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hGG' _).trans (hG'.1 (ih y))
  have h5 : G (G^[4] m) = G^[5] m := (Function.iterate_succ_apply' G 4 m).symm
  set M := m + d with hM
  have hmM : m ≤ M := Nat.le_add_right m d
  have h_loc_23842 : d ≤ G^[30] M := (Nat.le_add_left d m).trans (h_loc_11490 0 30 M M (by norm_num) le_rfl)
  have u1 : G (G^[4] m) ≤ G^[30] M := h5 ▸ h_loc_11490 5 30 m M (by norm_num) hmM
  have mem_subfield_of_algebraic_sequence : G^[4] m ≤ G^[30] M := h_loc_11490 4 30 m M (by norm_num) hmM
  have triple_sub_one_mul_eq_zero : G^[30] M ≤ G^[31] M := h_loc_11490 30 31 M M (by norm_num) le_rfl
  have p1 := (hsum 30 M _ _ u1 mem_subfield_of_algebraic_sequence).2.1
  have p2 := (hsum 31 M _ _ p1 triple_sub_one_mul_eq_zero).2.1
  have s1 := (hsum 30 M _ _ mem_subfield_of_algebraic_sequence h_loc_23842).1
  have s2 := (hsum 31 M _ _ s1 s1).2.2.2.2.2
  have p2' : G (G^[4] m) * G^[4] m * G^[30] M ≤ G^[32] M := p2
  have tot : G (G^[4] m) * G^[4] m * G^[30] M + G (G^[4] m + d) ≤ G^[33] M := (hsum 32 M _ _ p2' s2).1
  have h_le_7029 : m ≤ G' g := (h_loc_11490 0 50 m m (by norm_num) le_rfl).trans hm
  have h_loc_24416 : M ≤ G'^[2] (g + d) :=
    (hsum' 1 (g + d) m d (h_le_7029.trans (hG'.1 (Nat.le_add_right g d)))
      ((Nat.le_add_left d g).trans (hlt' _).le)).1
  have hy : ∀ y, G'^[35] y ≤ G'' y := fun y =>
    ((h_arg_6136 35 99 y y (by norm_num) le_rfl).trans (by simpa using h_arg_12565 1 (by norm_num) y)).trans (hJ'.2 y)
  have h_measurable_43 : G^[4] m ≤ G^[50] m := h_loc_11490 4 50 m m (by norm_num) le_rfl
  refine ⟨hgm.trans (h_loc_11490 0 4 m m (by norm_num) le_rfl), ?_, ?_⟩
  · rw [h5]
    exact ((h_loc_11490 5 50 m m (by norm_num) le_rfl).trans hm).trans (h_le_4540 g)
  · refine tot.trans ((exists_strip_exp_power 33 M).trans (((h_arg_6136 33 33 M _ le_rfl h_loc_24416).trans ?_).trans (hy (g + d))))
    rw [← Function.iterate_add_apply]

theorem marked_coordinate_relation {S : SmoothHomogeneousPresentation} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.homogeneous_chart_data g θ) : S.homogeneous_chart_data g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, h_loc_15469, h_arg_11062⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, h_loc_15469.mono h, h_arg_11062⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

theorem degree_coeff_bound_variable {g : ℕ} {σ : Type} (i : σ) (hg : 1 ≤ g) : Bounded_1 g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [support_X]; simp [Nat.one_le_two_pow]⟩

theorem bounded_of_variable_or_constant {g : ℕ} {σ : Type} : Bounded_1 g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

theorem aeval_specialise {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (y : Fin (r + 1) → L) :
    aeval y (GeneratedCotangent_1.specialise_1 θ q) = aeval (fun o => o.elim (algebraMap k L θ) y) q := by
  rw [GeneratedCotangent_1.specialise_1]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem map_specialise {k k' : Type} [Field k] [Field k'] (f : k →+* k') {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    map f (GeneratedCotangent_1.specialise_1 θ q) = GeneratedCotangent_1.specialise_1 (f θ) q := by
  rw [GeneratedCotangent_1.specialise_1, GeneratedCotangent_1.specialise_1]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem theta_growth_composition {G G' G'' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (hJ' : theta_locus_at 1 G' G'') (hT : GrowthDualityHypotheses G)
    (h_loc_4848 : projective_chart_derivation_formula) (h_loc_23519 : growth_duality_valuation_comparison G G') (h_le_6322 : full_locus_witness G) (h_loc_9608 : local_arithmetic_condition_2 G)
    (h_loc_15266 : integral_coordinate_derivation_witnesses G) (h_loc_14443 : global_valuation_bound_1 G) (hDE : specialization_point_lifting G) (h_loc_19122 : finite_place_system_height_bound G) (S : SmoothHomogeneousPresentation)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {g : ℕ} {θ : S.k} (hS : S.homogeneous_chart_data g θ) (K : Type) [Field K] [Algebra S.k K]
    (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.normalized_at o₁ ζ) {ι' : Type} [Fintype ι']
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} {e : ℕ} (hσ : ∀ i, (σ i).IsHomogeneous e)
    (hcard : Fintype.card ι' ≤ g) (h_ne_zero_788 : ∀ i, Sized_1 g θ (σ i)) (F : Type) [Field F] [NumberField F]
    [Algebra S.k F] [Algebra F S.E] [IsScalarTower S.k F S.E] {o : Fin (S.r + 1)} (x : Fin (S.r + 1) → F)
    (hx : S.ω.projective_chart_condition_1 o x) (h_loc_17434 : ∃ i, aeval x (σ i) ≠ 0) (V : Finset (FinitePlace F)) :
    finite_place_height e x (fun i => aeval x (σ i)) V ≤ (1 / (g + 1) : ℝ) * logHeight x +
      G'' g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
        faltings_coset_bound G'' g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : Num_100 G := blo_104.1
  obtain ⟨hlt, -, -, h_loc_11490, hsum, -⟩ := polynomial_presentation_property G hG
  set h_loc_6950 : Fin (S.r + 1) → S.E := fun l => algebraMap F S.E (x l) with h_arg_12453
  have h_loc_5667 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, aeval h_loc_6950 p = algebraMap F S.E (aeval x p) := fun p => by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  have h_loc_7980 : S.ω.projective_chart_condition_1 o h_loc_6950 := ⟨hx.1, by simp [h_loc_6950, hx.2.1], fun i => by rw [h_loc_5667, hx.2.2 i, map_zero]⟩
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, h_le_7029, hξ, -, hbasis, h_arg_5009, hspec, h_loc_3318⟩ :=
    growth_duality_local_valuation_bound.sized_polynomial_coordinate_bound hG h_loc_23519 S hS
      (σ := (Empty.elim : Empty → MvPolynomial (Fin (S.r + 1)) S.k)) (fun i => Empty.elim i) h_loc_7980
      (fun i => Empty.elim i) le_rfl
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨auxiliary_coefficient_polynomial, h_arg_12890⟩ : ∃ auxiliary_coefficient_polynomial : S.G.FieldValuedPoint Ω, auxiliary_coefficient_polynomial.BaseChangeCompatibility ξ :=
    HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have h_loc_22687 : S.homogeneous_chart_data m θ := marked_coordinate_relation hgm hS
  obtain ⟨C, ⟨Γ⟩⟩ := h_loc_9608 S m θ h_loc_22687 Ω auxiliary_coefficient_polynomial o ξ T ⟨hξ, h_arg_12890, hbasis.1, h_arg_5009⟩ hbasis
  obtain ⟨γ, _, k', K', _, _, _, _, _, f, c, j₀, coordinate_values, φ, Φ, U, T', residue_coordinate_projection, degree_budget, h_loc_14338, h_ne_zero_347, h_loc_14696, h_loc_2355, hcases⟩ :=
    smooth_presentation_comparison hG hT h_loc_4848 S hΛ (marked_coordinate_relation (hlt m).le h_loc_22687) K o₁ ζ hgen Γ
  set g₁ := G^[3] (G m) with hg₁
  have h_loc_5289 : g₁ = G^[4] m := (Function.iterate_succ_apply G 3 m).symm
  obtain ⟨h_le_5533, h_le_5576, hchain⟩ := iterate_product_sum_le blo_104 hJ' hgm (d := finrank ℚ F) h_le_7029
  rw [← h_loc_5289] at h_le_5533 h_le_5576 hchain
  have hm1 : 1 ≤ G m := (Nat.zero_le m).trans_lt (hlt m)
  have h_le_2413 : G m ≤ g₁ := by rw [h_loc_5289]; exact h_loc_11490 1 4 m m (by norm_num) le_rfl
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ with h_loc_14994
  set modular_invariant_identity : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) x with h_arg_3703
  set h_loc_5532 : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) h_loc_6950 with h_arg_1894
  have h_loc_5216 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval h_loc_5532 h = algebraMap F S.E (aeval modular_invariant_identity h) := by
    intro h
    rw [map_aeval_int]
    refine congrArg (fun v => aeval v h) (funext fun i => ?_)
    cases i with
    | none => exact IsScalarTower.algebraMap_apply S.k F S.E θ
    | some l => rfl
  have hWx : is_specialization_over S.E W h_loc_5532 := by
    have h := growth_duality_local_valuation_bound.specialization_option_cons (algebraMap S.k S.E θ) hspec
    have e : W = fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.E Ω (algebraMap S.k S.E θ)) ξ := by
      funext i
      cases i with
      | none => exact IsScalarTower.algebraMap_apply S.k S.E Ω θ
      | some l => rfl
    rw [e]
    exact h
  have h_loc_19854 : Specialises_1 W modular_invariant_identity := by
    intro h h0
    have h1 := hWx (map (algebraMap ℤ S.E) h) (by rw [aeval_map_algebraMap]; exact h0)
    rw [aeval_map_algebraMap, h_loc_5216] at h1
    exact (map_eq_zero_iff _ (algebraMap F S.E).injective).1 h1
  have h_loc_20733 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded_1 (G^[50] m) h → aeval W h ≠ 0 →
      aeval modular_invariant_identity h ≠ 0 := fun h hb hW h0 => h_loc_3318 h hb hW (by rw [h_loc_5216, h0, map_zero])
  set w : γ ⊕ Fin (S.r + 1) → K' := Sum.elim (fun j => algebraMap k' K' (c j)) coordinate_values with h_arg_5646
  have hquot : ∀ q, ∃ a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded_1 (G m) a ∧ Bounded_1 (G m) b ∧
      aeval W b ≠ 0 ∧ aeval W b * φ (w q) = aeval W a := by
    rintro (j | l)
    · rcases hcases j with h | ⟨i, h⟩ | ⟨i, b, h⟩
      · exact ⟨X none, 1, degree_coeff_bound_variable _ hm1, bounded_of_variable_or_constant, by simp, by simp [w, h, W]⟩
      · rw [show φ (w (Sum.inl j)) = _ from h]
        exact Γ.quot i
      · rw [show φ (w (Sum.inl j)) = _ from h]
        exact (Γ.exceptional_parameter i b).2
    · exact ⟨X (some l), 1, degree_coeff_bound_variable _ hm1, bounded_of_variable_or_constant, by simp, by simp [w, h_loc_14338, W]⟩
  choose skew_adjoint_of_hermitian_contraction rational_matrix_bound_of_similitude hqa hqb h_ne_zero_80 h_loc_13256 using hquot
  set combine_invariant_families : γ ⊕ Fin (S.r + 1) → F := fun q => aeval modular_invariant_identity (skew_adjoint_of_hermitian_contraction q) / aeval modular_invariant_identity (rational_matrix_bound_of_similitude q) with h_arg_13743
  have h_ne_zero_945 : ∀ q, aeval modular_invariant_identity (rational_matrix_bound_of_similitude q) ≠ 0 := fun q =>
    h_loc_20733 _ ((hqb q).mono (h_loc_11490 1 50 m m (by norm_num) le_rfl)) (h_ne_zero_80 q)
  have hcons : ∀ q (t : MvPolynomial (Option (Fin (S.r + 1))) ℤ), φ (w q) = aeval W t → combine_invariant_families q = aeval modular_invariant_identity t := by
    intro q t ht
    have h0 := h_loc_19854 (rational_matrix_bound_of_similitude q * t - skew_adjoint_of_hermitian_contraction q) (by rw [map_sub, map_mul, ← ht, h_loc_13256, sub_self])
    rw [map_sub, map_mul, sub_eq_zero] at h0
    show aeval modular_invariant_identity (skew_adjoint_of_hermitian_contraction q) / aeval modular_invariant_identity (rational_matrix_bound_of_similitude q) = aeval modular_invariant_identity t
    rw [← h0, mul_div_cancel_left₀ _ (h_ne_zero_945 q)]
  have h_loc_17569 : Homogeneous_1 fun i => map f (S.ρ i) := fun i => by
    obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := S.homogeneous i
    exact ⟨e', lie_bracket_eq_zero_of_ne.map f⟩
  have h_loc_20888 : ∀ b, (S.ω.stable_under_base_changed_endomorphism f).Λ b = ∅ := hΛ
  have h_le_1562 : Fintype.card γ + S.r + 1 ≤ g₁ := by
    have := residue_coordinate_projection.2.1
    omega
  let E' : FinitelyIndexedField := { K := K', τ := U ⊕ T', y := combine_selected_coordinates c U coordinate_values T', indep := residue_coordinate_projection.2.2.2.2.1 }
  have map_product_le_add_degree_1 : E'.Inv_100 (G g₁) w := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (U ⊕ T') ≤ G g₁
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      have h1 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
      have h2 : T'.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T'
      have := hlt g₁
      omega
    · rw [Fintype.card_sum, Fintype.card_fin]
      have := hlt g₁
      omega
    · rintro (j | l)
      · exact (h_loc_14696 j).mono (hlt g₁).le
      · exact (residue_coordinate_projection.2.2.2.2.2.2 l).1.mono (hlt g₁).le
  obtain ⟨h, h_loc_13043, h_loc_9557, hz⟩ := hDE E' (G g₁) (γ ⊕ Fin (S.r + 1)) w map_product_le_add_degree_1 h_loc_2355
  have hφw : aeval (fun q => φ (w q)) h ≠ 0 := by
    rw [← map_aeval_int φ w h]
    exact (map_ne_zero φ).2 h_loc_9557
  have hM : G (G m + G (G g₁) + Fintype.card (γ ⊕ Fin (S.r + 1))) ≤ G^[50] m := by
    have eval_zero_combination_eq_sq : G (G g₁) = G^[6] m := by rw [h_loc_5289]; simp only [Function.iterate_succ_apply']
    have a1 : G m ≤ G^[6] m := h_loc_11490 1 6 m m (by norm_num) le_rfl
    have a3 : Fintype.card (γ ⊕ Fin (S.r + 1)) ≤ G^[7] m := by
      rw [Fintype.card_sum, Fintype.card_fin]
      exact (show Fintype.card γ + (S.r + 1) ≤ G^[4] m by rw [← h_loc_5289]; omega).trans
        (h_loc_11490 4 7 m m (by norm_num) le_rfl)
    have evr_100 := (hsum 6 m _ _ a1 (eval_zero_combination_eq_sq ▸ le_rfl : G (G g₁) ≤ G^[6] m)).1
    have blm_100 := (hsum 7 m _ _ evr_100 a3).1
    exact (hsum 8 m _ _ blm_100 blm_100).2.2.2.2.2.trans (h_loc_11490 9 50 m m (by norm_num) le_rfl)
  have h_ne_zero_717 : aeval combine_invariant_families h ≠ 0 := by
    have h1 := growth_duality_local_valuation_bound.aeval_ne_zero_of_bounded_ratio_specialization hG hM W h_loc_5532 h_loc_3318 skew_adjoint_of_hermitian_contraction rational_matrix_bound_of_similitude (fun j => ⟨hqa j, hqb j⟩)
      (fun q => φ (w q)) h_ne_zero_80 h_loc_13256 h h_loc_13043 hφw
    have e : (fun j => aeval h_loc_5532 (skew_adjoint_of_hermitian_contraction j) / aeval h_loc_5532 (rational_matrix_bound_of_similitude j)) = fun j => algebraMap F S.E (combine_invariant_families j) := by
      funext j
      simp only [combine_invariant_families, h_loc_5216, map_div₀]
    rw [e, ← map_aeval_int (algebraMap F S.E) combine_invariant_families h] at h1
    exact fun h0 => h1 (by rw [h0, map_zero])
  obtain ⟨A, ψ, -, h_lt_62, -, -, h_loc_17515, -⟩ := growth_duality_local_valuation_bound.exists_padic_polynomial_transform W h_loc_5532 hWx skew_adjoint_of_hermitian_contraction rational_matrix_bound_of_similitude
    (fun q => φ (w q)) (fun q => by rw [h_loc_5216]; exact (map_ne_zero _).2 (h_ne_zero_945 q)) h_loc_13256 (Empty.elim : Empty → Ω)
    (Empty.elim : Empty → Polynomial (MvPolynomial (γ ⊕ Fin (S.r + 1)) ℤ)) (fun l => l.elim) (fun l => l.elim)
  have h_loc_15191 : Specialises_1 w combine_invariant_families := by
    have h1 := growth_duality_local_valuation_bound.point_specialization_of_base_change A ψ (fun q => φ (w q)) h_lt_62 combine_invariant_families fun q => by
      rw [h_loc_17515 q, h_loc_5216, h_loc_5216, ← map_div₀]
    intro p hp
    exact h1 p (by rw [← map_aeval_int φ w p, hp, map_zero])
  obtain ⟨z', h_loc_20176, com_102⟩ := hz F combine_invariant_families h_loc_15191 h_ne_zero_717
  have h_loc_14649 : ∀ l, z'.val (coordinate_values l) = x l := fun l => by
    rw [show coordinate_values l = w (Sum.inr l) from rfl, com_102, hcons (Sum.inr l) (X (some l)) (by simp [w, h_loc_14338, W])]
    simp [modular_invariant_identity]
  have h_loc_10231 : z'.val (algebraMap k' K' (f θ)) = algebraMap S.k F θ := by
    rw [← degree_budget, show algebraMap k' K' (c j₀) = w (Sum.inl j₀) from rfl, com_102,
      hcons (Sum.inl j₀) (X none) (by simp [w, degree_budget, h_ne_zero_347, W])]
    simp [modular_invariant_identity]
  have h_mem_1707 : ∀ q, w q ∈ z'.A := fun q => (h_loc_20176 _ (map_product_le_add_degree_1.2.2 q)).1
  have h_loc_8438 : ∀ i, z'.val (aeval coordinate_values (map f (σ i))) = aeval x (σ i) := by
    intro i
    obtain ⟨q, -, hq⟩ := h_ne_zero_788 i
    rw [← hq, map_specialise, aeval_specialise, aeval_specialise]
    have e : (fun o : Option (Fin (S.r + 1)) => o.elim (algebraMap k' K' (f θ)) coordinate_values) =
        fun o => o.elim (w (Sum.inl j₀)) fun l => w (Sum.inr l) := by
      funext o
      cases o <;> simp [w, degree_budget]
    rw [e, place_aeval z' _ (fun o => by
      cases o with
      | none => exact h_mem_1707 (Sum.inl j₀)
      | some l => exact h_mem_1707 (Sum.inr l))]
    refine congrArg (fun v => aeval v q) (funext fun o => ?_)
    cases o with
    | none => exact (congrArg z'.val (by simp [w, degree_budget])).trans h_loc_10231
    | some l => exact h_loc_14649 l
  have h_loc_3449 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, φ (aeval coordinate_values (map f p)) = aeval ξ p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [h_ne_zero_347]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp [hp, h_loc_14338]
  have h_exists_183 : ∃ i, aeval coordinate_values (map f (σ i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := h_loc_17434
    refine ⟨i, fun h0 => hi ?_⟩
    have h1 : aeval ξ (σ i) = 0 := by rw [← h_loc_3449, h0, map_zero]
    have h2 := hspec (map (algebraMap S.k S.E) (σ i)) (by rw [aeval_map_algebraMap]; exact h1)
    rw [aeval_map_algebraMap, h_loc_5667] at h2
    exact (map_eq_zero_iff _ (algebraMap F S.E).injective).1 h2
  have h_loc_17504 : ∀ i, mv_polynomial_parameter_condition g₁ c (map f (σ i)) := by
    intro i
    obtain ⟨q, h_loc_7045, hq⟩ := h_ne_zero_788 i
    refine ⟨rename (fun o : Option (Fin (S.r + 1)) => o.elim (Sum.inl j₀) Sum.inr) q, (h_loc_7045.rename _).mono h_le_5533, ?_⟩
    rw [← hq, map_specialise, aeval_rename, GeneratedCotangent_1.specialise_1]
    exact congrArg (fun v => aeval v q) (funext fun o => by cases o <;> simp [degree_budget])
  have h_loc_5482 := HomogeneousCoefficientSystem.projective_addition_of_nonvanishing h_loc_4848 S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen hΛ f o coordinate_values
    Φ.reindex_auxiliary_polynomial
  have h_loc_4955 := HomogeneousCoefficientSystem.generating_point_chart_estimate h_loc_17569 Φ h_loc_20888 (fun i => ⟨e, (hσ i).map f⟩) h_exists_183
  have key := h_loc_19122 g₁ γ k' c S.r S.ι (fun i => map f (S.ρ i)) h_loc_17569 (S.ω.stable_under_base_changed_endomorphism f) K' o coordinate_values Φ U T' residue_coordinate_projection h_loc_5482 ι'
    (fun i => map f (σ i)) e (fun i => (hσ i).map f) (hcard.trans h_le_5533) h_loc_17504 h_loc_4955 F z' h_loc_20176 V
  have hxv : (fun l => z'.val (coordinate_values l)) = x := funext h_loc_14649
  have h_loc_8803 : (fun i => z'.val (aeval coordinate_values (map f (σ i)))) = fun i => aeval x (σ i) := funext h_loc_8438
  rw [hxv, h_loc_8803] at key
  unfold HomogeneousCoefficientSystem.system_height at key
  rw [coordinate_height_eq_zero _ h_loc_20888, zero_add] at key
  have real_log_identity : G m ≤ G^[5] m := h_loc_11490 1 5 m m (by norm_num) le_rfl
  have hB : ∀ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤
      (G^[30] (m + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    intro j
    rw [show algebraMap k' K' (c j) = w (Sum.inl j) from rfl, com_102]
    exact homogeneous_chart_of_empty_boundary hG hT h_le_6322 h_loc_15266 h_loc_14443 S hΛ h_loc_22687 K o₁ ζ hgen Γ F x h_loc_19854 h_loc_20733 (φ (w (Sum.inl j))) (hcases j)
      (skew_adjoint_of_hermitian_contraction _) (rational_matrix_bound_of_similitude _) ((hqa _).mono real_log_identity) ((hqb _).mono real_log_identity) (h_ne_zero_80 _) (h_loc_13256 _)
  set d := finrank ℚ F with hd
  set RationalMatrixFamilyBounds := 1 + Real.log |(discr F : ℝ)| with h_loc_21703
  set B := (G^[30] (m + d) : ℝ) with h_arg_4920
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have coefficient_norm_4 : 0 ≤ RationalMatrixFamilyBounds := by linarith
  have h_loc_15685 : 0 ≤ ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have log_height_linear_family : 0 ≤ logHeight x := logHeight_nonneg x
  have h_loc_14222 : (Fintype.card γ : ℝ) ≤ g₁ := by exact_mod_cast (by omega : Fintype.card γ ≤ g₁)
  have h_loc_12207 : 0 ≤ B * RationalMatrixFamilyBounds := mul_nonneg (Nat.cast_nonneg _) coefficient_norm_4
  have h_loc_16756 : ∑ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤ (g₁ : ℝ) * (B * RationalMatrixFamilyBounds) := by
    calc _ ≤ ∑ _j : γ, B * RationalMatrixFamilyBounds := Finset.sum_le_sum fun j _ => hB j
      _ = (Fintype.card γ : ℝ) * (B * RationalMatrixFamilyBounds) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h_loc_14222 h_loc_12207
  have h_loc_23712 : 1 / ((g₁ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h_le_5533 1)
  have t1 := mul_le_mul_of_nonneg_right h_loc_23712 log_height_linear_family
  have t2 := mul_le_mul_of_nonneg_right (show (G g₁ : ℝ) ≤ G'' g by exact_mod_cast h_le_5576) h_loc_15685
  have matrix_submodule_bound_combined : (G g₁ : ℝ) * ∑ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤ G g₁ * ((g₁ : ℝ) * (B * RationalMatrixFamilyBounds)) :=
    mul_le_mul_of_nonneg_left h_loc_16756 (Nat.cast_nonneg _)
  have h_loc_8223 : (G g₁ : ℝ) * g₁ * B + G (g₁ + d) ≤ G'' (g + d) := by
    simp only [h_arg_4920]
    exact_mod_cast hchain
  have integral_base_of_positive_level := mul_le_mul_of_nonneg_right h_loc_8223 coefficient_norm_4
  have finite_prime_condition_of_max_valuation_diff : ((G g₁ : ℝ) * g₁ * B + G (g₁ + d)) * RationalMatrixFamilyBounds = (G g₁ : ℝ) * ((g₁ : ℝ) * (B * RationalMatrixFamilyBounds)) + G (g₁ + d) * RationalMatrixFamilyBounds := by ring
  unfold faltings_coset_bound
  linarith [key, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, finite_prime_condition_of_max_valuation_diff]

end absolute_value_bound_1

open absolute_value_bound_1 in
theorem number_field_absolute_value_bound_30 : absolute_value_bound_1 := by
  intro h_loc_4848 G G' G'' blo_104 hJ' hT h_loc_23519 h_le_6322 h_loc_9608 h_loc_15266 h_loc_14443 hDE h_loc_19122 g k _ _ θ r ι _ ρ hρ ω G₀ commuting_matrix_polynomial_relation nonvanishing_on_closed_ball_of_frequently hΛ hsize h_loc_11455 K _ _ o
    ζ hgen ι' _ σ e hσ hcard h_ne_zero_788 F _ _ _ z h_loc_8439 hzρ h_lt_376 V
  haveI : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  haveI : IsAlgClosure k (AlgebraicClosure F) := IsAlgClosure.ofAlgebraic k F (AlgebraicClosure F)
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra h
    push_neg at h
    exact h_loc_8439 (funext h)
  set x : Fin (r + 1) → F := (z b)⁻¹ • z with h_arg_1444
  have hxs : ∀ {e' : ℕ} {p : MvPolynomial (Fin (r + 1)) k}, p.IsHomogeneous e' → aeval x p = (z b)⁻¹ ^ e' * aeval z p :=
    fun hp => intermediate_field_condition_108.aeval_smul_of_is_homogeneous hp _ _
  have h_exists_126 : finite_place_height e z (fun i => aeval z (σ i)) V = finite_place_height e x (fun i => aeval x (σ i)) V := by
    have h := homogeneous_scale_invariant e x (fun i => aeval x (σ i)) hb V
    simp only [h_arg_1444, smul_smul, mul_inv_cancel₀ hb, one_smul] at h
    rw [← h]
    congr 1
    funext i
    rw [hxs (hσ i), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]
  have hh : logHeight x = logHeight z := logHeight_smul_eq_logHeight z (inv_ne_zero hb)
  rw [h_exists_126, ← hh]
  have hx : ω.projective_chart_condition_1 b x := ⟨hΛ b, by simp [x, hb], fun i => by
    obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := hρ i
    rw [hxs lie_bracket_eq_zero_of_ne, hzρ i, mul_zero]⟩
  have h_loc_17434 : ∃ i, aeval x (σ i) ≠ 0 := by
    obtain ⟨i, hi⟩ := h_lt_376
    exact ⟨i, by rw [hxs (hσ i)]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb)) hi⟩
  exact theta_growth_composition blo_104 hJ' hT h_loc_4848 h_loc_23519 h_le_6322 h_loc_9608 h_loc_15266 h_loc_14443 hDE h_loc_19122
    ⟨k, r, ι, ρ, hρ, ω, G₀, commuting_matrix_polynomial_relation, nonvanishing_on_closed_ball_of_frequently, AlgebraicClosure F⟩ hΛ ⟨inferInstance, hsize, h_loc_11455⟩ K o ζ hgen hσ hcard h_ne_zero_788 F
    x hx h_loc_17434 V

end Corollaries_1.LogCotangent_1

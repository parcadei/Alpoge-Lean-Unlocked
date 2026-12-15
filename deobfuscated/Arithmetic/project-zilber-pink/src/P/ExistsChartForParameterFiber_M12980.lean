import P.PolynomialLogHeightBound_M33156
import P.EffectiveFormBoundMono_M89099

noncomputable section
namespace w_arith.FieldPointFunctor
open NumberField Height MvPolynomial Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open w_arith.V.ValuationIntegralityCriterion NumberFieldPolynomials_2
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open System
open w_arith.V.CoprimeSumHypotheses.MvPolynomialSpecialization_2
open Fintype (card)

private def exists_chart_for_parameter_fiber {n : ℕ} : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (Sum.inr ()) Sum.inl

private theorem injective_of_not_mem_range {n : ℕ} : Function.Injective (exists_chart_for_parameter_fiber (n := n)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [exists_chart_for_parameter_fiber]

private def chart_quotient_relations {n : ℕ} {F : Type} (y : Option (Fin n) → F) : Fin n ⊕ Unit → F :=
  Sum.elim (y ∘ some) fun _ => y none

private theorem chart_quotient_section {n : ℕ} {F : Type} (y : Option (Fin n) → F) :
    chart_quotient_relations y ∘ exists_chart_for_parameter_fiber = y := by
  funext o
  cases o <;> rfl

private theorem log_height_chart_quotient {n : ℕ} {F : Type} [Field F] [NumberField F]
    (y : Option (Fin n) → F) :
    logHeight (chart_quotient_relations y) = logHeight y := by
  refine le_antisymm ?_ ?_
  · have : chart_quotient_relations y = y ∘ Sum.elim some fun _ => none := by
      funext l
      cases l <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  · conv_lhs => rw [← chart_quotient_section y]
    exact logHeight_comp_le _ _

private theorem weighted_homogeneous_unit_iff {ι : Type} (P : MvPolynomial ι ℤ) (k : Unit → ℕ) :
    P.IsWeightedHomogeneous (fun _ => Pi.single () 1) k ↔ P.IsHomogeneous (k ()) := by
  have hw : ∀ d : ι →₀ ℕ,
      Finsupp.weight (fun _ => (Pi.single () 1 : Unit → ℕ)) d = fun _ => Finsupp.weight 1 d := by
    intro d; ext u; simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · have := congrFun ((hw d).symm.trans (h hd)) ()
    simpa using this
  · rw [hw d, h hd]

private def system_of_homogeneous_polynomial {n N : ℕ} (Φ : MvPolynomial (Option (Fin n)) ℤ)
    (hΦ : Φ.IsHomogeneous N) : System where
  σ := Fin n
  ν := Unit
  B := Unit
  β := fun _ => ()
  ρ := fun _ => rename exists_chart_for_parameter_fiber Φ
  homogeneous := fun _ =>
    ⟨fun _ => N, (weighted_homogeneous_unit_iff _ _).mpr hΦ.rename_isHomogeneous⟩

private def extend_coordinates_at {n : ℕ} {F : Type} [Field F] (w : Fin n → F) (s : Fin n) :
    Fin n ⊕ Unit → F :=
  Sum.elim (fun t => if s = t then 1 else 0) fun _ => w s

private def optional_variable_index {n : ℕ} : Option (Fin n) → Fin n → Fin n ⊕ Unit :=
  fun o => o.elim Sum.inl fun s => Function.update Sum.inl s (Sum.inr ())

private theorem det_extend_coordinates_at {n : ℕ} {F : Type} [Field F] (w : Fin n → F)
    (o : Option (Fin n)) :
    (Matrix.of fun s t => extend_coordinates_at w s (optional_variable_index o t)).det = o.elim 1 w := by
  classical
  cases o with
  | none =>
    have : (Matrix.of fun s t => extend_coordinates_at w s (optional_variable_index none t)) = 1 := by
      ext s t; simp [extend_coordinates_at, optional_variable_index, Matrix.one_apply]
    simp [this]
  | some s =>
    have : (Matrix.of fun s' t => extend_coordinates_at w s' (optional_variable_index (some s) t)) =
        1 + Matrix.replicateCol Unit (w - Pi.single s (1 : F)) *
          Matrix.replicateRow Unit (Pi.single s (1 : F)) := by
      ext s' t
      by_cases ht : t = s
      · subst ht
        simp [extend_coordinates_at, optional_variable_index, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply]
      · simp [extend_coordinates_at, optional_variable_index, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply,
          Function.update_apply, ht]
    rw [this, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp

private theorem cubic_splitting_height_chart {n N : ℕ} {F : Type} [Field F]
    {Φ : MvPolynomial (Option (Fin n)) ℤ}
    (hΦ : Φ.IsHomogeneous N) (y : Option (Fin n) → F) (hy : aeval y Φ = 0)
    (h0 : aeval y (pderiv none Φ) ≠ 0) :
    (system_of_homogeneous_polynomial Φ hΦ).CubicSplittingHeightData (chart_quotient_relations y)
      (extend_coordinates_at fun s => -aeval y (pderiv (some s) Φ) / aeval y (pderiv none Φ)) := by
  have has_deriv_at_radial_eval : ∀ o, aeval (chart_quotient_relations y) (pderiv (exists_chart_for_parameter_fiber o) (rename exists_chart_for_parameter_fiber Φ)) =
      aeval y (pderiv o Φ) := by
    intro o
    rw [pderiv_rename injective_of_not_mem_range, aeval_rename, chart_quotient_section]
  refine ⟨fun _ => ?_, ?_, fun _ _ => rfl, fun (s : Fin n) _ => ?_⟩
  · change aeval (chart_quotient_relations y) (rename exists_chart_for_parameter_fiber Φ) = 0
    rw [aeval_rename, chart_quotient_section, hy]
  · change (Matrix.of fun (_ _ : Unit) =>
      aeval (chart_quotient_relations y) (pderiv (Sum.inr ()) (rename exists_chart_for_parameter_fiber Φ))).det ≠ 0
    rw [Matrix.det_unique, Matrix.of_apply]
    exact (has_deriv_at_radial_eval none).trans_ne h0
  · change ∑ l : Fin n ⊕ Unit, extend_coordinates_at _ s l *
      aeval (chart_quotient_relations y) (pderiv l (rename exists_chart_for_parameter_fiber Φ)) = 0
    rw [Fintype.sum_sum_type]
    simp only [extend_coordinates_at, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    rw [show (Sum.inl s : Fin n ⊕ Unit) = exists_chart_for_parameter_fiber (some s) from rfl, has_deriv_at_radial_eval,
      show (Sum.inr default : Fin n ⊕ Unit) = exists_chart_for_parameter_fiber none from rfl, has_deriv_at_radial_eval]
    field_simp
    ring

private theorem log_height_sign_vector_1 {n : ℕ} {F : Type} [Field F] [NumberField F] :
    logHeight (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) = 0 := by
  have h := logHeight_pow (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) 2
  have hsq : (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) ^ 2 = 1 := by
    funext o
    cases o <;> simp
  rw [hsq, logHeight_one] at h
  push_cast at h
  linarith

private theorem aeval_smul_of_is_homogeneous_1 {ι F : Type} [Field F] {φ : MvPolynomial ι ℤ}
    {D : ℕ} (hφ : φ.IsHomogeneous D) (t : F) (z : ι → F) : aeval (t • z) φ = t ^ D * aeval z φ := by
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hφ.degree_eq_sum_deg_support hα, ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

private theorem recursive_complexity_nonneg (exists_bihomogeneous_coordinates : number_field_extension_condition_5) (B : ℕ) (F : Type) [Field F]
    [NumberField F] : 0 ≤ recursive_complexity_bound B F := by
  obtain ⟨h1, h2, -⟩ := (exists_bihomogeneous_coordinates F).2 B
  rw [h2]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

private theorem recursive_complexity_add_le (exists_bihomogeneous_coordinates : number_field_extension_condition_5) (A B : ℕ) (F : Type) [Field F]
    [NumberField F] : recursive_complexity_bound A F + B ≤ recursive_complexity_bound (A + B + 1) F := by
  obtain ⟨hA1, hA, h_measurable_7⟩ := (exists_bihomogeneous_coordinates F).2 A
  obtain ⟨integral_finset, hC, -⟩ := (exists_bihomogeneous_coordinates F).2 (A + B + 1)
  have hmono := h_measurable_7 (A + B + 1) (by omega)
  rw [hA, hC]
  push_cast
  have h1 : (A : ℝ) * number_field_bound A F ≤ A * number_field_bound (A + B + 1) F :=
    mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
  have h2 : ((B : ℝ) + 1) * 1 ≤ (B + 1) * number_field_bound (A + B + 1) F :=
    mul_le_mul_of_nonneg_left integral_finset (by positivity)
  nlinarith

theorem number_field_height_bound_16 : polynomial_condition_of_monotone_bounds := by
  intro exists_bihomogeneous_coordinates E G hG exists_finsupp_finite_place_exponents quot g n N Φ hn hΦ hb F _ _ x hx h0
  classical
  change (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧
      Bounded_1 (E (4 * (g + 1) ^ 2) + G (g + 1) + 1) H ∧ aeval (x ∘ some) H = 0) ∨
    logHeight (fun i => aeval x (pderiv i Φ)) ≤
      (n + 1 / 2) * logHeight x + finrank ℚ F * recursive_complexity_bound (E (4 * (g + 1) ^ 2) + G (g + 1) + 1) F
  set g' := 4 * (g + 1) ^ 2 with hg'
  have log_height_linear_family := logHeight_nonneg x
  have analytic_geometry : (0 : ℝ) ≤ finrank ℚ F * recursive_complexity_bound (E g' + G (g + 1) + 1) F :=
    mul_nonneg (Nat.cast_nonneg _) (recursive_complexity_nonneg exists_bihomogeneous_coordinates _ F)
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · right
    have : Subsingleton (Option (Fin 0)) :=
      ⟨by rintro (_ | ⟨⟨_, h⟩⟩) (_ | ⟨⟨_, h'⟩⟩) <;> first | rfl | omega⟩
    rw [logHeight_eq_zero_of_subsingleton]
    push_cast at analytic_geometry ⊢
    nlinarith
  by_cases hz : ∃ s, x (some s) = 0
  · obtain ⟨s, hs⟩ := hz
    left
    exact ⟨X s, 1, X_ne_zero s, isHomogeneous_X ℤ s, degree_coeff_bound_variable (by omega) s, by simp [hs]⟩
  push Not at hz
  set s₀ : Fin n := ⟨0, hnpos⟩ with hs₀
  set t : F := (x (some s₀))⁻¹ with ht
  have exc_101 : t ≠ 0 := inv_ne_zero (hz s₀)
  set y : Option (Fin n) → F := t • x with hy
  have hyΦ : aeval y Φ = 0 := by rw [hy, aeval_smul_of_is_homogeneous_1 hΦ, hx, mul_zero]
  have h_loc_21009 : ∀ i, aeval y (pderiv i Φ) = t ^ (N - 1) * aeval x (pderiv i Φ) := fun i =>
    aeval_smul_of_is_homogeneous_1 hΦ.pderiv t x
  have h_ne_zero_346 : aeval y (pderiv none Φ) ≠ 0 := by
    rw [h_loc_21009]
    exact mul_ne_zero (pow_ne_zero _ exc_101) h0
  have hy1 : y (some s₀) = 1 := by
    simp only [hy, Pi.smul_apply, smul_eq_mul, ht]
    exact inv_mul_cancel₀ (hz s₀)
  have hyz : ∀ s, y (some s) ≠ 0 := fun s => by
    simp only [hy, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero exc_101 (hz s)
  have h_loc_14348 : logHeight (fun i => aeval x (pderiv i Φ)) =
      logHeight (fun i => aeval y (pderiv i Φ)) := by
    have : (fun i => aeval y (pderiv i Φ)) = t ^ (N - 1) • fun i => aeval x (pderiv i Φ) := by
      funext i
      rw [h_loc_21009, Pi.smul_apply, smul_eq_mul]
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ exc_101)]
  have h_loc_7344 : logHeight y = logHeight x := logHeight_smul_eq_logHeight x exc_101
  set c := aeval y (pderiv none Φ) with hc
  set w : Fin n → F := fun s => -aeval y (pderiv (some s) Φ) / c with hw
  set S := system_of_homogeneous_polynomial Φ hΦ with hS
  set x' := chart_quotient_relations y with hx'
  let lead : S.B → S.σ := fun _ => s₀
  have hl : S.valid_leading_assignment lead := fun _ => rfl
  have hyp : S.CubicSplittingHeightData x' (extend_coordinates_at w) := cubic_splitting_height_chart hΦ y hyΦ h_ne_zero_346
  have hN : S.leading_coordinate_condition_1 lead x' := ⟨fun s => hyz s, fun _ => hy1⟩
  have h_loc_14249 : card (S.σ ⊕ S.ν) = n + 1 := by
    change card (Fin n ⊕ Unit) = n + 1
    simp
  obtain ⟨a, b, ha, hb', mat_106⟩ := exists_finsupp_finite_place_exponents S lead hl F x' (extend_coordinates_at w) hyp hN
  have height_linear_forms_le : logHeight (fun i => aeval y (pderiv i Φ)) ≤
      logHeight (S.min_115 (extend_coordinates_at w)) := by
    have hgy : (fun i => aeval y (pderiv i Φ)) = c • ((fun o : Option (Fin n) =>
        o.elim (1 : F) fun _ => -1) * fun o =>
          (Matrix.of fun s t => extend_coordinates_at w s (optional_variable_index o t)).det) := by
      funext o
      cases o with
      | none => simp [det_extend_coordinates_at, hc]
      | some s =>
        simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, det_extend_coordinates_at, Option.elim_some,
          hw]
        field_simp
    rw [hgy, logHeight_smul_eq_logHeight _ h_ne_zero_346]
    refine (logHeight_mul_le _ _).trans ?_
    rw [log_height_sign_vector_1, zero_add]
    exact logHeight_comp_le (fun o => (⟨optional_variable_index o, rfl⟩ :
      {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl})) (S.min_115 (extend_coordinates_at w))
  have h_loc_3813 : ∀ β', fib_104 S.β x' β' = logHeight x' := fun β' =>
    logHeight_comp_equiv (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim (α := Unit) _ _) x'
  have bounded_field_representation_one : ∀ l, logHeight₁ (x' l) ≤ logHeight x' := fun l => by
    rw [logHeight₁_eq_logHeight]
    have : (![x' l, 1] : Fin 2 → F) = x' ∘ ![l, Sum.inl s₀] := by
      funext i
      fin_cases i
      · rfl
      · exact hy1.symm
    rw [this]
    exact logHeight_comp_le _ _
  have h_loc_20660 : logHeight x' = logHeight x := (log_height_chart_quotient y).trans h_loc_7344
  set e := independent_triple_equiv S lead with he
  have hg2 : 2 ≤ g' := by nlinarith
  have hcard : card (S.IndependentTriple lead ⊕ (leading_variable_type S lead ⊕ S.ν)) +
      card ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3) ≤ g' := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, h_loc_14249]
    nlinarith
  have hgg : g ≤ 2 ^ 2 ^ g' :=
    (show g ≤ g' by nlinarith).trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le))
  have hρ : ∀ i, Bounded_1 (2 ^ 2 ^ g') (auxiliary_variable_map S lead i) := by
    rintro (s | i)
    · exact bounded_var_sub_one Nat.one_le_two_pow _
    · exact bounded_rename_of_le e.injective (bounded_rename_of_le injective_of_not_mem_range (effective_form_bound_mono hb hgg))
  rcases quot g' (S.IndependentTriple lead) (leading_variable_type S lead ⊕ S.ν) ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3)
    (auxiliary_variable_map S lead) (pair_indexed_relation_polynomial e x') (coordinate_relation_polynomial_1 e x') hcard hρ (bounded_coordinate_relations hg2 e x') F
    (x' ∘ e.symm) (fun s => extend_coordinates_at w s.1 ∘ e.symm) (pair_coordinate_value x')
    (coordinate_pair_value x' fun s => extend_coordinates_at w s.1)
    (variable_reindex_compatibility S lead x' (extend_coordinates_at w) hyp hN) (coordinate_relation_eval_spec e x')
    (fun s => coordinate_relation_deriv_identity e x' _ s) with hex | hfr
  ·
    left
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := hex
    have hE : E g' ≤ E g' + G (g + 1) + 1 := by omega
    let H' : MvPolynomial {s : Fin n // s₀ ≠ s} ℤ := H
    set P : MvPolynomial (Fin n) ℤ := rename Subtype.val H' with hP
    have h_loc_15897 := is_homogeneous_transform_at_variable s₀ P
    refine ⟨transform_at_variable s₀ P, P.totalDegree,
      transform_rename_ne_zero s₀ (fun s hs h => hs h.symm) h_ne_zero_173, h_loc_15897, ?_, ?_⟩
    · refine ⟨h_loc_15897.totalDegree_le.trans ((totalDegree_rename_le _ _).trans (h_loc_24104.1.trans hE)), ?_⟩
      exact (coeff_transform_nat_abs_le s₀ P).trans
        ((coeff_norm_sum_rename Subtype.val_injective H').le.trans
          (h_loc_24104.2.trans (Nat.pow_le_pow_right (by norm_num) hE)))
    · have hyv : aeval (y ∘ some) (transform_at_variable s₀ P) = 0 := by
        rw [aeval_transform_of_eq_one s₀ P _ hy1, hP, aeval_rename]
        have hme_109 : (y ∘ some) ∘ (Subtype.val : {s : Fin n // s₀ ≠ s} → Fin n) =
            (x' ∘ e.symm) ∘ Sum.inl := by
          funext s
          exact (congrArg x' (symm_inl_independent_triple S lead s)).symm
        rw [hme_109]
        exact h_loc_17913
      have aev_102 := aeval_smul_of_is_homogeneous_1 h_loc_15897 t (x ∘ some)
      rw [show t • (x ∘ some) = y ∘ some from rfl, hyv] at aev_102
      exact (mul_eq_zero.mp aev_102.symm).resolve_left (pow_ne_zero _ exc_101)
  · right
    let idx : S.Frame → S.IndependentTriple lead → (S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3 :=
      fun k t => (k.2.1 t, k.1 (S.β (.inl t.1)), k.2.2 t)
    have pairing_sub_left : adelic_height (S.evaluate_indexed_coordinates lead x' (extend_coordinates_at w)) (S.triple_frame_value lead x') a b ≤
        (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l) + finrank ℚ F * recursive_complexity_bound (E g') F :=
      hfr (fun v => idx (a v)) (fun v => idx (b v)) ha hb'
    have hsum : ∑ l, logHeight₁ ((x' ∘ e.symm) l) ≤ (n + 1 : ℝ) * logHeight x' := by
      calc ∑ l, logHeight₁ ((x' ∘ e.symm) l) = ∑ l, logHeight₁ (x' l) :=
            Equiv.sum_comp e.symm fun l => logHeight₁ (x' l)
        _ ≤ ∑ _l : S.σ ⊕ S.ν, logHeight x' := Finset.sum_le_sum fun l _ => bounded_field_representation_one l
        _ = (n + 1 : ℝ) * logHeight x' := by
            rw [Finset.sum_const, Finset.card_univ, h_loc_14249, nsmul_eq_mul]
            push_cast
            ring
    have h_le_2045 : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε : (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l) ≤ 1 / 2 * logHeight x' := by
      have hgn : (2 * (n + 1) : ℝ) ≤ g' + 1 := by
        exact_mod_cast (by nlinarith : 2 * (n + 1) ≤ g' + 1)
      calc (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l)
          ≤ 1 / (g' + 1) * ((n + 1 : ℝ) * logHeight x') :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (n + 1) / (g' + 1) * logHeight x' := by ring
        _ ≤ 1 / 2 * logHeight x' := by
            refine mul_le_mul_of_nonneg_right ?_ h_le_2045
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have h_loc_781 : ∑ s, fib_104 S.β x' (S.β (.inl s)) = n * logHeight x' := by
      simp only [h_loc_3813, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      exact_mod_cast Fintype.card_fin n
    have continuous_matrix_eq : (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤ G (g + 1) * finrank ℚ F := by
      rw [h_loc_14249]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG (by omega)) (Nat.cast_nonneg _)
    have h_le_2507 : (finrank ℚ F : ℝ) * recursive_complexity_bound (E g') F + G (g + 1) * finrank ℚ F ≤
        finrank ℚ F * recursive_complexity_bound (E g' + G (g + 1) + 1) F := by
      have := mul_le_mul_of_nonneg_left (recursive_complexity_add_le exists_bihomogeneous_coordinates (E g') (G (g + 1)) F)
        (Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ finrank ℚ F)
      nlinarith
    rw [h_loc_14348]
    rw [h_loc_781, h_loc_20660] at mat_106
    rw [h_loc_20660] at hε
    linarith

end w_arith.FieldPointFunctor

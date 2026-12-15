import P.IterateUpperBound_M49271
import P.ValuationComparisonOfLinearForms_M68225

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V
open w_arith.V.EffectiveForm_1 (Num_100 Lift Bounded_1 Tangent_1)

namespace lift_absolute_value_bounds
open w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.bombieri_lang_height_bounds_1

theorem exists_discriminant_log_bound {G G' : ℕ → ℕ} (hT : dedekind_factorial_bound_context_condition) (hL : Lift G G') (g : ℕ) (F : Type) [Field F]
    [NumberField F] : 2 * recursive_complexity_bound (G (2 ^ g)) F + 2 * (G (3 * g) : ℝ) ≤ recursive_complexity_bound (G' g) F := by
  obtain ⟨-, hmono, homogeneous_component_eq_self_1, -, hmul⟩ := hT F
  have hG := hL.1
  set y := G (G g) with hy
  have h1 : G (2 ^ g) ≤ y := hG.1 (two_pow_le_prime_window hG g)
  have h3 : 3 * g ≤ G g := le_trans (by nlinarith) (add_two_sq_le_window hG g)
  have h2 : G (3 * g) ≤ y := hG.1 h3
  have h_le_1393 : 4 ≤ y := le_trans (by nlinarith) (add_two_sq_le_window hG (G g))
  have h4 : 4 * y ≤ G' g :=
    calc 4 * y ≤ y * y := Nat.mul_le_mul_right _ h_le_1393
      _ ≤ G y := le_trans (by nlinarith) (add_two_sq_le_window hG y)
      _ = G^[3] g := rfl
      _ ≤ G^[99] g := growth_iterate_monotone hG (by norm_num) g
      _ ≤ G' g := hL.2 g
  have hA : recursive_complexity_bound (G (2 ^ g)) F ≤ recursive_complexity_bound y F := hmono _ _ h1
  have hB : (G (3 * g) : ℝ) ≤ recursive_complexity_bound y F := (Nat.cast_le.2 h2).trans (homogeneous_component_eq_self_1 y)
  have hC : ((4 : ℕ) : ℝ) * recursive_complexity_bound y F ≤ recursive_complexity_bound (4 * y) F := hmul y 4
  have hD : recursive_complexity_bound (4 * y) F ≤ recursive_complexity_bound (G' g) F := hmono _ _ h4
  push_cast at hC
  linarith

end lift_absolute_value_bounds

open w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.bombieri_lang_height_bounds_1 lift_absolute_value_bounds in
theorem lift_absolute_value_bounds_holds : lift_absolute_value_bounds := by
  intro hT G G' hL h_loc_2306 h_loc_5469 g n N Φ hN hhom noe_100 h_loc_13305 F _ _ x hx hx0
  have hG := hL.1
  have hΦ : Φ ≠ 0 := by
    rintro rfl
    exact one_ne_zero (congrFun (h_loc_13305 (fun _ => 1) (by simp)) none)
  have h_loc_19305 : N ≤ g := (hhom.totalDegree hΦ).symm.le.trans noe_100.1
  have hg2 : g < 2 ^ g := Nat.lt_two_pow_self
  let e : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (.inr ()) .inl
  have he : Function.Injective e := by
    rintro (_ | a) (_ | b) h <;> simp_all [e]
  let x' : Fin n ⊕ Unit → F := Sum.elim (x ∘ some) fun _ => x none
  have hxe : x' ∘ e = x := by funext o; cases o <;> rfl
  have has_deriv_at_radial_eval : ∀ i, aeval x' (pderiv (e i) (rename e Φ)) = aeval x (pderiv i Φ) := by
    intro i; rw [pderiv_rename he, aeval_rename, hxe]
  set c := aeval x (pderiv none Φ) with hc
  let w : Fin n → F := fun s => -aeval x (pderiv (some s) Φ) / c
  let β : Fin n ⊕ Unit → Unit := fun _ => ()
  have h_loc_18716 : NumberFieldPolynomials_2.projective_point_field_condition β (2 ^ g) (rename e Φ) :=
    ⟨⟨fun _ => N, (weighted_homogeneous_unit_iff β _ _).2 (hhom.rename_isHomogeneous)⟩,
      (totalDegree_rename_le e Φ).trans (noe_100.1.trans hg2.le),
      fun α => (nat_abs_coeff_le_of_unit_torus_bound _ α).trans ((absolute_size_rename_le e Φ).trans noe_100.2)⟩
  have hcard : Fintype.card (Fin n ⊕ Unit) ≤ 2 ^ g := by simp; omega
  have house_zero_2 : ∀ i : Unit, aeval x' ((fun _ => rename e Φ) i : MvPolynomial (Fin n ⊕ Unit) ℤ) = 0 := by
    intro _; rw [aeval_rename, hxe, hx]
  have dif_105 : (Matrix.of fun i j : Unit => aeval x' (pderiv (.inr j) ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ))).det ≠ 0 := by
    rw [Matrix.det_unique]; exact (has_deriv_at_radial_eval none).trans_ne hx0
  have hv1 : ∀ s t, valuation_comparison_of_linear_forms w s (.inl t) = if s = t then 1 else 0 := fun _ _ => rfl
  have polynomial_span_condition_holds : ∀ s (i : Unit), ∑ l, valuation_comparison_of_linear_forms w s l * aeval x' (pderiv l ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ)) = 0 := by
    intro s _
    rw [Fintype.sum_sum_type]
    simp only [valuation_comparison_of_linear_forms, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    change aeval x' (pderiv (e (some s)) (rename e Φ)) + w s * aeval x' (pderiv (e none) (rename e Φ)) = 0
    rw [has_deriv_at_radial_eval, has_deriv_at_radial_eval, ← hc]
    simp only [w]
    field_simp
    ring
  rcases h_loc_5469 (2 ^ g) (Fin n) Unit Unit β (fun _ => rename e Φ) hcard (fun _ => h_loc_18716) F x' (valuation_comparison_of_linear_forms w)
    ⟨house_zero_2, dif_105, hv1, polynomial_span_condition_holds⟩ with ⟨H, h_ne_zero_173, ⟨⟨k, hk⟩, exists_weighted_homogeneous_monic_relation, hcoeff⟩, h_loc_17913⟩ | hP
  · left
    obtain ⟨h1, h2⟩ := growth_iterate_bounds hG (g := g) (n := n) (by omega)
    refine ⟨H, k (), h_ne_zero_173, (weighted_homogeneous_unit_iff _ H k).1 hk,
      ⟨exists_weighted_homogeneous_monic_relation.trans (h1.trans (hL.2 g)), ?_⟩, h_loc_17913⟩
    calc mvp_100 H ≤ (G (2 ^ g) + 1) ^ (n + 1) := bounded_of_card_and_pow_le H exists_weighted_homogeneous_monic_relation hcoeff
      _ ≤ 2 ^ G^[99] g := h2
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) (hL.2 g)
  · right
    let φ : Fin n ⊕ Unit → {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} :=
      Sum.elim (fun j => ⟨indexed_block_matrix j, rfl⟩) fun _ => ⟨Sum.inl, rfl⟩
    let f : Fin n ⊕ Unit → MvPolynomial (Fin n ⊕ Unit) ℤ :=
      Sum.elim (fun j => pderiv (.inl j) (rename e Φ)) fun u => -pderiv (.inr u) (rename e Φ)
    have hfP : (fun k => aeval x' (f k)) = (-c) • ((fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
        (Matrix.of fun s t => valuation_comparison_of_linear_forms w s (I.1 t)).det) ∘ φ) := by
      funext k
      rcases k with j | u
      · change aeval x' (pderiv (e (some j)) (rename e Φ)) = -c * (Matrix.of fun s t => valuation_comparison_of_linear_forms w s (indexed_block_matrix j t)).det
        rw [has_deriv_at_radial_eval, det_indexed_block_eq]
        simp only [w]
        field_simp
      · change aeval x' (-pderiv (e none) (rename e Φ)) = -c * (Matrix.of fun s t => valuation_comparison_of_linear_forms w s (.inl t)).det
        rw [map_neg, has_deriv_at_radial_eval, det_left_block_eq_one, ← hc, mul_one]
    have h_loc_8037 : Fintype.card (Fin n ⊕ Unit) + Fintype.card (Fin n ⊕ Unit) + (N - 1) ≤ 3 * g := by simp; omega
    have hf : ∀ k, (f k).IsHomogeneous (N - 1) ∧ Bounded_1 (3 * g) (f k) := by
      rintro (j | u)
      · exact ⟨(hhom.rename_isHomogeneous).pderiv, bounded_pderiv_3 _ (bounded_rename_of_le e noe_100)⟩
      · exact ⟨(hhom.rename_isHomogeneous).pderiv.neg, bounded_neg (bounded_pderiv_3 _ (bounded_rename_of_le e noe_100))⟩
    have hnz : ∀ y : Fin n ⊕ Unit → AlgebraicClosure ℚ, (∀ k, aeval y (f k) = 0) → y = 0 := by
      intro y hy
      have hz : ∀ i, aeval (y ∘ e) (pderiv i Φ) = 0 := by
        intro i
        rw [← aeval_rename, ← pderiv_rename he]
        rcases i with _ | j
        · simpa [f, e] using hy (.inr ())
        · exact hy (.inl j)
      have h0 := h_loc_13305 _ hz
      funext k
      rcases k with j | u
      · exact congrFun h0 (some j)
      · exact congrFun h0 none
    have h_loc_17562 := h_loc_2306 (3 * g) (N - 1) (Fin n ⊕ Unit) (Fin n ⊕ Unit) f h_loc_8037 hf hnz F x'
    rw [hfP, logHeight_smul_eq_logHeight _ (neg_ne_zero.2 hx0)] at h_loc_17562
    have h_loc_15447 := logHeight_comp_le φ fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
      (Matrix.of fun s t => valuation_comparison_of_linear_forms w s (I.1 t)).det
    have h_loc_3813 : ∀ b, NumberFieldPolynomials_2.fib_104 β x' b ≤ logHeight x' := fun b => logHeight_comp_le Subtype.val x'
    have h_loc_17797 : ∑ s : Fin n, NumberFieldPolynomials_2.fib_104 β x' (β (.inl s)) ≤ n * logHeight x' :=
      calc _ ≤ ∑ _s : Fin n, logHeight x' := Finset.sum_le_sum fun s _ => h_loc_3813 _
        _ = n * logHeight x' := by simp
    have h_loc_4651 : ∑ b : Unit, NumberFieldPolynomials_2.fib_104 β x' b ≤ logHeight x' := by simpa using h_loc_3813 ()
    have hh : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε0 : (0 : ℝ) ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) := by positivity
    have hε : 1 / (((2 ^ g : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ ((2 ^ g : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h_loc_20505 : 1 / (((2 ^ g : ℕ) : ℝ) + 1) * ∑ b : Unit, NumberFieldPolynomials_2.fib_104 β x' b ≤ logHeight x' / 2 :=
      calc _ ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) * logHeight x' := mul_le_mul_of_nonneg_left h_loc_4651 hε0
        _ ≤ 1 / 2 * logHeight x' := mul_le_mul_of_nonneg_right hε hh
        _ = logHeight x' / 2 := by ring
    have h_le_7275 : (n : ℝ) * logHeight x' + logHeight x' ≤ ((N - 1 : ℕ) : ℝ) * logHeight x' := by
      have : (n : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N - 1)
      nlinarith
    have hx' : logHeight x ≤ logHeight x' := hxe ▸ logHeight_comp_le e x'
    have h_loc_3471 : logHeight x' ≤ (finrank ℚ F : ℝ) * (2 * recursive_complexity_bound (G (2 ^ g)) F + 2 * (G (3 * g) : ℝ)) := by
      linarith
    have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    calc logHeight x ≤ logHeight x' := hx'
      _ ≤ _ := h_loc_3471
      _ ≤ finrank ℚ F * recursive_complexity_bound (G' g) F := mul_le_mul_of_nonneg_left (exists_discriminant_log_bound hT hL g F) hd

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1

import P.TranslatedThresholdFamily_M97857
import P.PowMulMemOfSpanMulLe_M04593

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem det_ne_zero_of_kronecker_delta {k : Type} [Field k] {r : ℕ} {M : Fin r → Fin r → k} (h : ∀ i j, M i j = if i = j then 1 else 0) :
    (Matrix.of M).det ≠ 0 := by
  have : Matrix.of M = 1 := by
    ext i j
    rw [Matrix.of_apply, h, Matrix.one_apply]
  rw [this, Matrix.det_one]
  exact one_ne_zero

theorem valuation_height_condition_holds : valuation_height_condition := by
  intro cl sp local_congruence_of_intertwining I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl g n₀ n₁ N L z s b X e hf
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.mp (hf.mono fun _ h => h.x)
  obtain ⟨⟨l, l'⟩, hle, hx⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic (N, N))).mp
    (hj.mono fun i h => by
      obtain ⟨l, l', h1, h2, h3⟩ := h
      exact (⟨(l, l'), ⟨h1, h2⟩, h3⟩ : ∃ x ∈ Set.Iic (N, N), (X i).x = x.2 + (Φ i (z j) - x.1)⁻¹))
  have hX' : ∀ᶠ i in U, (X i).x = Φ i (l' + (z j - l)⁻¹) := by
    filter_upwards [hx, mixed_monomial_mul_vec hl (z j) l l'] with i h1 h2
    rw [h1, h2]
  obtain ⟨D, hD⟩ := cl.continuous_polynomial_eq k₀ F₀ (l' + (z j - l)⁻¹) fun c hc => by
    obtain ⟨i, h1, h2⟩ := (hX'.and (hl.comm c)).exists
    exact frame_ne_constant (X i) _ (by rw [h1, hc, h2])
  let X₀ : Frame k₀ F₀ := ⟨_, D, hD⟩
  have hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x := hX'
  obtain ⟨σ, hσ⟩ := sp.exists_finsupp_finite_place_exponents I U k₀ F₀ k F φ Φ hl
  obtain ⟨i₀, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := (hf.and <| (sp.canon I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.2.and <|
    (sp.intermediate_field_differential_condition I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ s b).1.and <| (eventually_constant_adjoin_rank sp hl hX).and hl.const.exists_bounded_local_ideal_expansion).exists
  have hg : prime_matrix_condition_of_siegel_geometry k₀ F₀ = g := a2.symm.trans a1.prime_matrix_condition_of_siegel_geometry
  have hb : PolynomialIdentityWitness X₀ b := a3.mp a1.branch
  have mm := (sp.fiber_card_prod_le_card_fin I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.1 z
  have key (w : ℕ) : ∃ e₀ : Fin (dim g w) → F₀, w ∈ homogeneous_elimination_estimate n₀ n₁ → (Dua_100 X₀ w e₀ ∧
      ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k₀) ∉ Set.range b) ∧
        ∀ i j, exists_eq_of_mixed_moments X₀ z (J j) (e₀ i) = if i = j then 1 else 0) ∧ ∀ᶠ i in U, ∀ j, e i w j = Φ i (e₀ j) := by
    by_cases hw : w ∈ homogeneous_elimination_estimate n₀ n₁
    swap
    · exact ⟨0, fun h => absurd h hw⟩
    have h2 := (elimination_weight_bounds a1.low.2.1 a1.low.2.2 hw).1
    have definable_of_prime_presentations := sp.filtered_piece_le_homogeneous_image I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ w
    obtain ⟨J, blo_104, hJ'⟩ := (Ultrafilter.eventually_exists_mem_iff
      (Set.finite_Iic fun _ : Fin (dim g w) => (N, N, N))).mp (hf.mono fun i h => by
        obtain ⟨J, h1, h2⟩ := (h.basis w hw).2
        exact (⟨J, fun j => (h1 j).1, fun j => (h1 j).2, h2⟩ : ∃ J ∈ Set.Iic fun _ : Fin (dim g w) => (N, N, N),
          (∀ j, ((J j).1 : k) ∉ Set.range fun j => φ i (b j)) ∧
            ∀ a j, exists_eq_of_mixed_moments (X i) (fun j => Φ i (z j)) (J j) (e i w a) = if a = j then 1 else 0))
    have hm := (hf.and hJ').mono fun i h => (local_congruence_of_intertwining k (F i) (X i) s _ h.1.branch (fun j => Φ i (z j)) w _ (e i w)
      (h.1.basis w hw).1).2 J h.2.1 (det_ne_zero_of_kronecker_delta h.2.2)
    obtain ⟨f, hf₀⟩ := (exists_filtered_section_pair sp X₀ hg a1.low.1).2 w h2
    obtain ⟨i₁, evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data⟩ := (hJ'.and <| hm.and <|
      (eventually_all.mpr fun j => eventually_field_hom_compatibility hl.const b (J j).1).and <|
      (definable_of_prime_presentations.2 (hg ▸ a1.low.1) (by omega) _ _ hf₀).and <| hl.const.exists_bounded_local_ideal_expansion.and <|
      (hl.const.det (Matrix.of fun i j => exists_eq_of_mixed_moments X₀ z (J j) (f i))).and
      (eventually_all.mpr fun a => eventually_all.mpr fun j => mm (J j) (f a))).exists
    have hoff (j) := (def_100 j).mp (evr_100.1 j)
    obtain ⟨⟨e₀, c1, c2⟩, -⟩ := (local_congruence_of_intertwining k₀ F₀ X₀ s b hb z w _ f hf₀).2 J hoff fun h0 => blm_100.2.1 _ par_102 (by
      rw [h0, auxiliary_height_bound] at polynomial_matrix_data_1
      simp only [ideal_polynomial_data]
      exact polynomial_matrix_data_1.symm)
    refine ⟨e₀, fun _ => ⟨⟨c1, J, fun j => ⟨blo_104 j, hoff j⟩, c2⟩, ?_⟩⟩
    filter_upwards [hf, hJ', hm, eventually_field_hom_restriction hl.const, eventually_all.mpr fun a => definable_of_prime_presentations.1 _ (Dua_100.pow_mul_mem_of_span_mul_le c1 a),
      eventually_all.mpr fun a => eventually_all.mpr fun j => mm (J j) (e₀ a)] with i d1 d2 d3 analytic_complexity_bound valuation_bound_of_zero_free_polydisc derivation_six_eq_zero a
    exact d3.2.2 _ (Dua_100.pow_mul_mem_of_span_mul_le (d1.basis w hw).1 a) _ (valuation_bound_of_zero_free_polydisc a) fun j => by rw [d2.2, derivation_six_eq_zero, c2, analytic_complexity_bound]
  choose e₀ he using key
  refine ⟨X₀, e₀, ⟨a1.low, hg, ⟨j, l, l', hle.1, hle.2, rfl⟩, hb, fun i h => a1.ne i (by rw [h, iterate_two_pow_le_ack]), ⟨?_, a1.exists_integral_tuple_of_valuation_bound.2⟩,
    fun w hw => (he w hw).1⟩, hX.and ((eventually_all_finset _).mpr fun w hw => (he w hw).2)⟩
  have := a1.exists_integral_tuple_of_valuation_bound.1
  rwa [InvariantPairApproximation, le_one_sub_inv_mul] at this

end w_arith.ValuedFieldExtensions_5.Data_1

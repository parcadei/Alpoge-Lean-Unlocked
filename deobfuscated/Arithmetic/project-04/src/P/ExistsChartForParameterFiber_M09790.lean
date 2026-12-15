import P.EffectiveFormBoundMono_M43362

noncomputable section

namespace w_arith.HeightTransfer_1

open MvPolynomial V.EffectiveForm_1 PolynomialLinearAlgebra_1 PolynomialLinearAlgebra_1.Cone PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

namespace integral_chart_condition_of_cone_lift

variable {M : ℕ} (X : EquivariantResidueModel M)

abbrev fif_100 : Mie_100 X.n where
  K := X.K
  τ := X.x ∘ X.T
  D := X.D
  basis := X.basis
  dual := X.dual
  fg := X.top ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range _)

abbrev exists_chart_for_parameter_fiber {r : ℕ} (t : Fin r → X.K) (a : X.K) : AnalyticLocalSection (fif_100 X) := ⟨fif_100 X, RingHom.id _, rfl, r, t, a⟩

theorem residue_value_eq (u : Fin X.n → X.K) : derivation_height X.D u = X.hilbert_growth_and_card_bound u := (Matrix.det_transpose _).symm

theorem valuation_base_change_of_order_one {K : Type} [Field K] (O : ValuationSubring K) {c v f : K} (m : ℕ) (wed_100 : v ^ m ≠ 0) :
    f / (c * v ^ m) ∈ O ↔ O.valuation (f / c) ≤ O.valuation v ^ m := by
  rw [← O.valuation_le_one_iff, ← div_div, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 wed_100)), map_pow]

theorem aeval_mem_of_integral_coeffs {K σ : Type} [Field K] (O : ValuationSubring K) {t : σ → K} (ht : ∀ i, t i ∈ O)
    (P : MvPolynomial σ ℤ) : aeval t P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (ht i)

theorem is_unit_at_iff_valuation_eq_one {K : Type} [Field K] (O : ValuationSubring K) {a : K} (h₀ : a ≠ 0) (h : a ∈ O) :
    a⁻¹ ∈ O ↔ O.valuation a = 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h₀))]
  exact ⟨le_antisymm ((O.valuation_le_one_iff a).2 h), Eq.ge⟩

end integral_chart_condition_of_cone_lift

open integral_chart_condition_of_cone_lift in
theorem local_valuation_bound_holds : integral_chart_condition_of_cone_lift := by
  intro G G' hL exists_bihomogeneous_coordinates small g M r N m k B e p X q hd hX hm ne hq sec
  have hG := hL.1
  have two : g + 2 ≤ G^[1] g := hG.add_two_le_majorant_1 g
  have hM := hd.1
  have hn := X.independent_germ_family_bound
  have zero : ∀ i m' k' L (q' : X.K), 0 < L → aeval X.x (p i) = 0 → X.Wei_100 B m' k' (aeval X.x (p i) ^ L * q') :=
    fun i m' k' L q' L₀ h O b a c d => (sec i O b a c d).imp fun u hu =>
      ⟨hu.1, by rw [h, zero_pow L₀.ne', zero_mul, zero_div]; exact zero_mem _, hu.2.2⟩
  by_cases all : ∀ i, aeval X.x (p i) = 0
  · exact ⟨1, 1, one_pos, hL.le (le_trans (by omega) two) (by norm_num), one_ne_zero,
      X.one ▸ alg_111 (hL.le (i := 0) le_rfl (by norm_num)) (hX 0), fun i => zero i _ _ 1 1 one_pos (all i)⟩
  obtain ⟨i₀, hi₀⟩ := not_forall.1 all
  have one : X.x 0 ≠ 0 := X.one ▸ one_ne_zero
  let t : Fin (M + 1) → Fin (M + 1) → X.K := fun b i => X.x i / X.x b
  let a : Fin (M + 1) → Fin N → X.K := fun b i => aeval X.x (p i) / X.x b ^ (k + 1)
  let t' : Fin (M + 1) → Fin r → Fin (M + 2) → X.K := fun b l => Fin.cons (aeval (t b) (B l))⁻¹ (t b)
  let reg : Set (AnalyticLocalSection (fif_100 X)) :=
    {C | ∃ b i l, X.x b ≠ 0 ∧ aeval X.x (p i) ≠ 0 ∧ aeval (t b) (B l) ≠ 0 ∧ C = exists_chart_for_parameter_fiber X (t' b l) (a b i)}
  let vanishing_of_homogeneous_saturation : Set (AnalyticLocalSection (fif_100 X)) := {C | ∃ b i, X.x b ≠ 0 ∧ aeval X.x (p i) ≠ 0 ∧ C = exists_chart_for_parameter_fiber X (t b) (a b i)}
  let P : LieWordEvaluationData X.n :=
    { B := fif_100 X, N := M + 1, y := X.x, m := m, log := reg ∪ vanishing_of_homogeneous_saturation, reg := reg, one := ⟨0, X.one⟩
      basis := fun l => ⟨X.T l, rfl⟩, sub := Set.subset_union_left
      nonempty := by
        obtain ⟨l, hl⟩ := ne
        exact ⟨_, 0, i₀, l, one, hi₀, by simpa [t, X.one] using hl, rfl⟩
      ne := by
        rintro _ (⟨b, i, l, hb, hi, -, rfl⟩ | ⟨b, i, hb, hi, rfl⟩) <;> exact div_ne_zero hi (pow_ne_zero _ hb)
      cover := fun O hO => by
        obtain ⟨b, hb⟩ := Finite.exists_max fun b => O.valuation (X.x b)
        have pos : 0 < O.valuation (X.x b) := (zero_lt_iff.2 ((map_ne_zero _).2 one)).trans_le (hb 0)
        refine ⟨_, .inr ⟨b, i₀, (map_ne_zero _).1 pos.ne', hi₀, rfl⟩, O, ⟨hO, fun i => ?_⟩, rfl⟩
        rw [← O.valuation_le_one_iff]
        exact (map_div₀ _ _ _).trans_le ((div_le_one₀ pos).2 (hb i)) }
  have x₁ : ∀ b, Alg_102 (G^[1] g) X.reconstruction_field.y (X.x b) := hX.mono (by omega)
  have step : ∀ i, G (G^[i] g) ≤ G^[i + 1] g := fun i => hG.apply_le_iterate_succ le_rfl
  have exi_138 : g + 2 ≤ G^[4] g := hG.up two (by norm_num)
  have st : ∀ b, X.x b ≠ 0 → ∀ i, Alg_102 (G^[2] g) X.reconstruction_field.y (t b i) := fun b hb i => alg_111 (step 1)
    ((exists_bihomogeneous_coordinates.2.1 X.reconstruction_field _ _).1 X.x _ x₁ ⟨MvPolynomial.X i, MvPolynomial.X b, effective_form_bound_mono (by omega) (degree_coeff_bound_variable _),
      effective_form_bound_mono (by omega) (degree_coeff_bound_variable _), by simpa using hb, by simp [t, mul_div_cancel₀, hb]⟩)
  have uniform_bound_self_adjoint_integral_matrix : ∀ b, X.x b ≠ 0 → ∀ i, Alg_102 (G^[4] g) X.reconstruction_field.y (a b i) := fun b hb i =>
    alg_111 (hG.up (step 1) (by norm_num)) ((exists_bihomogeneous_coordinates.2.1 X.reconstruction_field _ _).1 X.x _ x₁ ⟨p i, MvPolynomial.X b ^ (k + 1),
      effective_form_bound_mono (by omega) (hd.2.2 i), effective_form_bound_mono (by omega) (bounded_pow_1 (degree_coeff_bound_variable _) _), by simpa using hb,
      by simp [a, mul_div_cancel₀, hb]⟩)
  have st' : ∀ b, X.x b ≠ 0 → ∀ l i, Alg_102 (G^[4] g) X.reconstruction_field.y (t' b l i) := fun b hb l => by
    have h := alg_111 (step 2) ((exists_bihomogeneous_coordinates.2.1 X.reconstruction_field _ _).1 (t b) (aeval (t b) (B l)) (st b hb)
      ⟨B l, 1, effective_form_bound_mono (hG.le_iterate_of_growth 2 g) (hd.2.1 l).2, bounded_of_variable_or_constant, by simp, by simp⟩)
    exact Fin.cases (alg_111 (step 3) (exists_bihomogeneous_coordinates.1 X.reconstruction_field _ _ _ h h).2.2.2.1)
      fun i => alg_111 (hG.up le_rfl (by norm_num)) (st b hb i)
  have integral_solution_of_inverse_matrices : polynomial_direction_condition_1 (G^[4] g) (X.x ∘ X.T) := ⟨X.basis.1, by omega, M + 1, by omega, X.x, hX.mono (by omega), X.top⟩
  have size : P.Pol_100 (G^[4] g) := by
    refine ⟨integral_solution_of_inverse_matrices, ⟨show M + 1 ≤ _ by omega, hX.mono (by omega)⟩, show m ≤ _ by omega, ?_⟩
    rintro _ (⟨b, i, l, hb, -, -, rfl⟩ | ⟨b, i, hb, -, rfl⟩)
    · exact ⟨integral_solution_of_inverse_matrices, ⟨show M + 2 ≤ _ by omega, st' b hb l⟩, uniform_bound_self_adjoint_integral_matrix b hb i⟩
    · exact ⟨integral_solution_of_inverse_matrices, ⟨show M + 1 ≤ _ by omega, fun c => alg_111 (hG.up le_rfl (by norm_num)) (st b hb c)⟩,
        uniform_bound_self_adjoint_integral_matrix b hb i⟩
  have le : ∀ c b i (O : ValuationSubring X.K) u, X.x b ≠ 0 → t b c ∈ O → X.hilbert_growth_and_card_bound u ≠ 0 →
      aeval X.x (p i) * q / (X.x b ^ k * X.hilbert_growth_and_card_bound u ^ m) ∈ O → (fif_100 X).Le O (m * 1) (a b i ^ 1 * (X.x c * q)) u := by
    intro c b i O u hb hc hu h
    have e : a b i ^ 1 * (X.x c * q) = t b c * (aeval X.x (p i) * q / X.x b ^ k) := by
      simp only [a, t]
      field_simp
      ring
    rw [Mie_100.Le, e, map_mul, mul_one, residue_value_eq]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hc)).trans ((valuation_base_change_of_order_one O m (pow_ne_zero _ hu)).1 h)
  obtain ⟨L, q', L₀, L₁, hq', hs, log, regular⟩ := small _ _ P q size hq fun c => by
    constructor
    · rintro _ (⟨b, i, l, hb, -, -, rfl⟩ | ⟨b, i, hb, -, rfl⟩) O hO ht
      · exact (sec i O b hO hb fun j => ht.2 j.succ).imp fun u hu => le c b i O u hb (ht.2 c.succ) hu.1 hu.2.1
      · exact (sec i O b hO hb ht.2).imp fun u hu => le c b i O u hb (ht.2 c) hu.1 hu.2.1
    · rintro _ ⟨b, i, l, hb, -, hl, rfl⟩ O hO ht
      have mem : ∀ j, t b j ∈ O := fun j => ht.2 j.succ
      have inv : (aeval (t b) (B l))⁻¹ ∈ O := ht.2 0
      exact (sec i O b hO hb mem).imp fun u hu =>
        ⟨hu.2.2 ⟨l, (is_unit_at_iff_valuation_eq_one O hl (aeval_mem_of_integral_coeffs O mem (B l))).1 inv⟩, le c b i O u hb (mem c) hu.1 hu.2.1⟩
  have exists_auxiliary_scale : G (G^[4] g) ≤ G' g := hL.le (step 4) (by norm_num)
  refine ⟨L, q', L₀, L₁.trans exists_auxiliary_scale, hq', alg_111 exists_auxiliary_scale hs, fun i => ?_⟩
  by_cases hi : aeval X.x (p i) = 0
  · exact zero i _ _ L q' L₀ hi
  intro O b hO hb ht
  obtain ⟨u, units, hu⟩ : ∃ u : Fin X.n → X.K, ((∃ j, O.valuation (aeval (t b) (B j)) = 1) → ∀ l, O.valuation (u l) = 1) ∧
      O.valuation (a b i ^ L * q') ≤ O.valuation (derivation_height X.D u) ^ (m * L) := by
    by_cases h : ∃ j, O.valuation (aeval (t b) (B j)) = 1
    · obtain ⟨l, hl⟩ := h
      have l₀ : aeval (t b) (B l) ≠ 0 := fun h => by simp [h] at hl
      exact (regular _ ⟨b, i, l, hb, hi, l₀, rfl⟩ O hO
        ⟨hO.1, Fin.cases ((is_unit_at_iff_valuation_eq_one O l₀ (aeval_mem_of_integral_coeffs O (t := t b) ht (B l))).2 hl) ht⟩).imp fun u hu => ⟨fun _ => hu.1, hu.2⟩
    · exact (log _ (.inr ⟨b, i, hb, hi, rfl⟩) O hO ⟨hO.1, ht⟩).imp fun u hu => ⟨fun h' => absurd h' h, hu⟩
  have e : a b i ^ L * q' = aeval X.x (p i) ^ L * q' / X.x b ^ ((k + 1) * L) := by
    simp only [a]
    rw [div_pow, pow_mul, div_mul_eq_mul_div]
  rw [e, residue_value_eq] at hu
  rcases Nat.eq_zero_or_pos (m * L) with h₀ | h₀
  · refine (sec i O b hO hb ht).imp fun w hw => ⟨hw.1, (valuation_base_change_of_order_one O _ (pow_ne_zero _ hw.1)).2 ?_, hw.2.2⟩
    simpa only [h₀, pow_zero] using hu
  · have v₀ : X.hilbert_growth_and_card_bound u ≠ 0 := fun h => by
      rw [h, map_zero, zero_pow h₀.ne', le_zero_iff, map_eq_zero] at hu
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hi) hq') (pow_ne_zero _ hb) hu
    exact ⟨u, v₀, (valuation_base_change_of_order_one O _ (pow_ne_zero _ v₀)).2 hu, units⟩

end w_arith.HeightTransfer_1

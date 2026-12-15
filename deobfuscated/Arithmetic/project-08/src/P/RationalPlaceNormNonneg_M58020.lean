module
public import P.PrimeExtensionTransportCondition_M03149

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.chart_gluing_field_extension_condition
open NumberField Filter bombieri_lang_height_hypothesis directional_derivative_nonneg_criterion

namespace Local_1

def rational_absolute_value (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ where
  toFun := rational_place_norm w
  map_mul' x y := by
    cases w with
    | none => simp [rational_place_norm, abs_mul]
    | some q =>
      have := Fact.mk q.2
      simp [rational_place_norm, padicNorm.mul]
  nonneg' x := by
    cases w with
    | none => exact abs_nonneg _
    | some q =>
      have := Fact.mk q.2
      exact Rat.cast_nonneg.2 (padicNorm.nonneg x)
  eq_zero' x := by
    cases w with
    | none => simp [rational_place_norm]
    | some q =>
      have := Fact.mk q.2
      constructor
      · intro h
        have h' : ((padicNorm q x : ℚ) : ℝ) = 0 := h
        exact padicNorm.zero_of_padicNorm_eq_zero (p := q) (by exact_mod_cast h')
      · rintro rfl
        simp [rational_place_norm]
  add_le' x y := by
    cases w with
    | none => simpa [rational_place_norm] using abs_add_le (x : ℝ) y
    | some q =>
      have := Fact.mk q.2
      show ((padicNorm q (x + y) : ℚ) : ℝ) ≤ ((padicNorm q x : ℚ) : ℝ) + ((padicNorm q y : ℚ) : ℝ)
      exact_mod_cast padicNorm.triangle_ineq x y

@[simp] theorem rational_absolute_value_eq_place (w : Option Nat.Primes) (x : ℚ) : rational_absolute_value w x = rational_place_norm w x := rfl

theorem rational_place_norm_nonneg_1 (w : Option Nat.Primes) (x : ℚ) : 0 ≤ rational_place_norm w x := (rational_absolute_value w).nonneg x

theorem rational_abs_add_le_mul_max (w : Option Nat.Primes) (μ : ℝ) (hμ : 1 ≤ μ) (h2 : w = none → 2 ≤ μ) (a b : ℚ) :
    rational_absolute_value w (a + b) ≤ μ * max (rational_absolute_value w a) (rational_absolute_value w b) := by
  have hm : 0 ≤ max (rational_absolute_value w a) (rational_absolute_value w b) := le_trans ((rational_absolute_value w).nonneg a) (le_max_left _ _)
  cases w with
  | none =>
    have h := (rational_absolute_value none).add_le a b
    have ha := le_max_left (rational_absolute_value none a) (rational_absolute_value none b)
    have hb := le_max_right (rational_absolute_value none a) (rational_absolute_value none b)
    have h_le_8774 := h2 rfl
    nlinarith
  | some q =>
    have := Fact.mk q.2
    have h : rational_absolute_value (some q) (a + b) ≤ max (rational_absolute_value (some q) a) (rational_absolute_value (some q) b) := by
      show ((padicNorm q (a + b) : ℚ) : ℝ) ≤ max ((padicNorm q a : ℚ) : ℝ) ((padicNorm q b : ℚ) : ℝ)
      exact_mod_cast padicNorm.nonarchimedean
    nlinarith

theorem padic_norm_le_one_of_not_dvd_den_1 {q : Nat.Primes} {x : ℚ} (h : ¬ (q : ℕ) ∣ x.den) : rational_place_norm (some q) x ≤ 1 := by
  have := Fact.mk q.2
  have h1 : padicNorm q x ≤ 1 := by
    rw [← Rat.num_div_den x, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 h, div_one]
    exact padicNorm.of_int _
  show ((padicNorm q x : ℚ) : ℝ) ≤ 1
  exact_mod_cast h1

theorem prime_le_rational_place_norm {q : Nat.Primes} {x : ℚ} (h : 1 < rational_place_norm (some q) x) :
    ((q : ℕ) : ℝ) ≤ rational_place_norm (some q) x := by
  have := Fact.mk q.2
  have h' : (1 : ℚ) < padicNorm q x := by
    have : (1 : ℝ) < ((padicNorm q x : ℚ) : ℝ) := h
    exact_mod_cast this
  have hx : x ≠ 0 := by
    rintro rfl
    norm_num at h'
  have hq : (1 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  rw [padicNorm.eq_zpow_of_nonzero hx] at h'
  have wed_100 : 0 < -padicValRat q x := (one_lt_zpow_iff_right₀ hq).1 h'
  have h2 := zpow_le_zpow_right₀ hq.le (show (1 : ℤ) ≤ -padicValRat q x by omega)
  rw [zpow_one, ← padicNorm.eq_zpow_of_nonzero hx] at h2
  show ((q : ℕ) : ℝ) ≤ ((padicNorm q x : ℚ) : ℝ)
  exact_mod_cast h2

theorem point_val_zero_2 {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  unfold FieldValuedPoint.val
  rw [dif_pos z.A.zero_mem]
  exact z.φ.map_zero

theorem eventually_val_mul_sq {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (𝔸 : NumberFieldLimitModel U J F) (x y : 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i ((x * y) ^ 2) = (𝔸.val i x * 𝔸.val i y) ^ 2 := by
  filter_upwards [𝔸.val_mul (x * y) (x * y), 𝔸.val_mul x y] with i h1 h2
  rw [sq, h1, h2, sq]

theorem eventually_val_triple_mul_sq {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (𝔸 : NumberFieldLimitModel U J F) (x y u : 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i ((x * y * u) ^ 2) = (𝔸.val i x * 𝔸.val i y * 𝔸.val i u) ^ 2 := by
  filter_upwards [𝔸.val_mul (x * y * u) (x * y * u), 𝔸.val_mul (x * y) u, 𝔸.val_mul x y] with i h1 h2 h3
  rw [sq, h1, h2, h3, sq]

theorem separated_basis_data_of_size {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) : X.SeparatedBasisData X.D := by
  refine ⟨X.vertical, ?_⟩
  rw [linearIndependent_iff']
  intro s g hg j hj
  have key : ∀ u : Finset (Fin X.s), (∑ i ∈ u, g i • X.D i) (X.T j) = ∑ i ∈ u, g i * X.D i (X.T j) := by
    intro u
    refine Finset.induction_on u (by simp) ?_
    intro a u ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]
  have h := key s
  rw [hg, Finset.sum_eq_single j] at h
  · simpa [X.dual] using h.symm
  · intro i _ hij
    rw [X.dual, if_neg hij, mul_zero]
  · intro hjs
    exact absurd hj hjs

theorem local_log_estimate_1 {h_arg_7803 h_arg_10580 δ d c a e compatible_presentation_maps IntegralMatrixHypotheses analytic_ideal_condition_1 : ℝ} (hd : h_arg_7803 = d) (hδ : 0 < δ) (h_loc_9470 : 0 < d)
    (hc : 0 < c) (ha : 0 ≤ a) (he : 0 ≤ e) (hR : a * e = δ * d * c) (hle : e ≤ h_arg_10580)
    (hloc : -Real.log c + compatible_presentation_maps ≤ IntegralMatrixHypotheses + analytic_ideal_condition_1) :
    Real.log h_arg_7803 + Real.log δ ≤ Real.log h_arg_10580 + (Real.log a - compatible_presentation_maps) + IntegralMatrixHypotheses + analytic_ideal_condition_1 := by
  subst hd
  have hpos : 0 < a * e := by rw [hR]; positivity
  have ha' : 0 < a := lt_of_le_of_ne ha fun h => by rw [← h, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have lie_bracket_eq_zero_of_ne : 0 < e := lt_of_le_of_ne he fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have h1 := congrArg Real.log hR
  rw [Real.log_mul ha'.ne' lie_bracket_eq_zero_of_ne.ne', Real.log_mul (by positivity) hc.ne', Real.log_mul hδ.ne' h_loc_9470.ne'] at h1
  have h2 := Real.log_le_log lie_bracket_eq_zero_of_ne hle
  linarith

theorem rational_place_parameter_bound {w : Option Nat.Primes} {P : Finset (Option Nat.Primes)} {padic_field_derivation n N : ℕ} {M μ c compatible_presentation_maps IntegralMatrixHypotheses analytic_ideal_condition_1 : ℝ}
    (hD0 : 0 < padic_field_derivation) (hM : 2 ≤ M) (hn : n ≤ N) (hnone : none ∈ P)
    (hP : ∀ q : Nat.Primes, some q ∈ P → (q : ℕ) ∣ padic_field_derivation) (hc : 0 < c)
    (h_mem_67 : w ∈ P → μ = M) (hμ1 : w ∉ P → μ = 1) (hc1 : 1 ≤ μ ^ n * c)
    (h_arg_2494 : w ∈ P → analytic_ideal_condition_1 = N * Real.log M + Real.log padic_field_derivation) (h_arg_4927 : w ∉ P → analytic_ideal_condition_1 = 0)
    (hI0 : w = none → compatible_presentation_maps = 0) (hIq : ∀ q : Nat.Primes, w = some q → compatible_presentation_maps ≤ Real.log (q : ℕ)) (h_loc_1940 : 0 ≤ IntegralMatrixHypotheses)
    (h_loc_5482 : ∀ q : Nat.Primes, w = some q → w ∉ P → IntegralMatrixHypotheses = Real.log (q : ℕ) ∨ ((q : ℕ) : ℝ) ≤ c ∨ compatible_presentation_maps = 0) :
    -Real.log c + compatible_presentation_maps ≤ IntegralMatrixHypotheses + analytic_ideal_condition_1 := by
  have first_period_eq : 0 < M := by linarith
  have h_le_2254 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have h_le_8586 : 0 ≤ Real.log (padic_field_derivation : ℝ) := Real.log_nonneg (by exact_mod_cast hD0)
  by_cases hw : w ∈ P
  · rw [h_arg_2494 hw]
    rw [h_mem_67 hw] at hc1
    have h := Real.log_le_log one_pos hc1
    rw [Real.log_one, Real.log_mul (pow_pos first_period_eq _).ne' hc.ne', Real.log_pow] at h
    have hnN : (n : ℝ) * Real.log M ≤ N * Real.log M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_le_2254
    have hI : compatible_presentation_maps ≤ Real.log padic_field_derivation := by
      rcases w with _ | q
      · rw [hI0 rfl]
        exact h_le_8586
      · refine (hIq q rfl).trans (Real.log_le_log (by exact_mod_cast q.2.pos) ?_)
        exact_mod_cast Nat.le_of_dvd hD0 (hP q hw)
    linarith
  · rw [h_arg_4927 hw]
    rw [hμ1 hw, one_pow, one_mul] at hc1
    have hlc : 0 ≤ Real.log c := Real.log_nonneg hc1
    rcases w with _ | q
    · exact absurd hnone hw
    · have h_le_4875 := hIq q rfl
      rcases h_loc_5482 q rfl hw with h | h | h
      · linarith
      · have := Real.log_le_log (by exact_mod_cast q.2.pos) h
        linarith
      · linarith

end Local_1

open Local_1

theorem height_polynomial_estimate : polynomial_elimination_of_lift := by
  classical
  intro values points volume projection_mul_transport_absorb split exists_relation_nonzero_mod_residue 𝒮 X Φ b r t D v hΦ h_loc_19016 ht hD wed_100 hvt
  obtain ⟨Δ, hΔ, hsplit⟩ := split 𝒮 X b r t D v h_loc_19016 hD wed_100 hvt
  have hlo_122 : ∀ coordinate_values : Fin X.s → Φ, ∃ (E : Fin X.s → Derivation ℚ X.K X.K) (𝒯 : Finset (Fin b → X.K))
      (S G : Finset X.K) (n : ℕ), (∀ τ ∈ 𝒯, ∀ a, τ a ∈ adjoin_coordinates X.κ t) ∧
      (der_108 X.D (fun k => (coordinate_values k : X.K)) ≠ 0 → derivation_coordinates_over_intermediate_field X.κ E (fun k => (coordinate_values k : X.K)) ∧
        (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ X.K)) ∧ ∀ σ : AbsoluteValueExtensionPoint X.K, σ.AuxiliarySizeBounds G S → ∃ τ ∈ 𝒯,
          ∃ B : Fin b → Fin X.s, 1 ≤ σ.μ ^ n * σ.size (der_108 (E ∘ B) τ) ∧
            (σ.μ = 1 → (∀ j, σ.size (coordinate_values j : X.K) = 1) →
              1 < σ.size (der_108 (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)) := by
    intro coordinate_values
    by_cases h : der_108 X.D (fun k => (coordinate_values k : X.K)) ≠ 0
    · obtain ⟨hbasis, E, hE⟩ := (projection_mul_transport_absorb 𝒮 X).1 _ h
      obtain ⟨𝒯, S, G, n, h_arg_3353, hS, hσ⟩ := exists_relation_nonzero_mod_residue X.K X.κ X.s b _ E t hbasis hE ht
      exact ⟨E, 𝒯, S, G, n, h_arg_3353, fun _ => ⟨hE, hS, hσ⟩⟩
    · exact ⟨X.D, ∅, ∅, ∅, 0, by simp, fun h' => absurd h' h⟩
  choose E 𝒯 S G n h_arg_3353 h_mem_328 using hlo_122
  have log_height_rat_cast_le_1 : ∀ c : X.K, ∃ q : ℚ, c ∈ (⊥ : IntermediateField ℚ X.K) → algebraMap ℚ X.K q = c := by
    intro c
    by_cases hc : c ∈ (⊥ : IntermediateField ℚ X.K)
    · obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hc
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose ρ hρ using log_height_rat_cast_le_1
  obtain ⟨InvariantLieSubalgebra, h_mem_2445⟩ : ∃ InvariantLieSubalgebra : Finset X.K, ∀ coordinate_values, ∀ c ∈ S coordinate_values, c ∈ InvariantLieSubalgebra :=
    ⟨Finset.univ.biUnion S, fun coordinate_values c hc => Finset.mem_biUnion.2 ⟨coordinate_values, Finset.mem_univ _, hc⟩⟩
  obtain ⟨padic_field_derivation, hD0, h_arg_9431⟩ : ∃ padic_field_derivation : ℕ, 0 < padic_field_derivation ∧ ∀ c ∈ InvariantLieSubalgebra, (ρ c).den ∣ padic_field_derivation :=
    ⟨∏ c ∈ InvariantLieSubalgebra, (ρ c).den, Finset.prod_pos fun c _ => (ρ c).den_pos, fun c hc => Finset.dvd_prod_of_mem _ hc⟩
  obtain ⟨P, h_arg_5436, hP1, hP2⟩ : ∃ P : Finset (Option Nat.Primes), none ∈ P ∧
      (∀ q : Nat.Primes, some q ∈ P → (q : ℕ) ∣ padic_field_derivation) ∧ ∀ q : Nat.Primes, (q : ℕ) ∣ padic_field_derivation → some q ∈ P := by
    refine ⟨insert none (padic_field_derivation.primeFactors.attach.image fun p => some ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩),
      Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.1 hq with h | h
      · exact absurd h (Option.some_ne_none q)
      · obtain ⟨p, -, hp⟩ := Finset.mem_image.1 h
        have hpq := Option.some_injective _ hp
        subst hpq
        exact Nat.dvd_of_mem_primeFactors p.2
    · intro q hq
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.2 ⟨⟨q, Nat.mem_primeFactors.2 ⟨q.2, hq, hD0.ne'⟩⟩, Finset.mem_attach _ _, rfl⟩
  obtain ⟨M, hM, h_loc_10337⟩ : ∃ M : ℝ, 2 ≤ M ∧ ∀ w ∈ P, ∀ c ∈ InvariantLieSubalgebra, rational_place_norm w (ρ c) ≤ M := by
    refine ⟨2 + ∑ w ∈ P, ∑ c ∈ InvariantLieSubalgebra, rational_place_norm w (ρ c), ?_, ?_⟩
    · have := Finset.sum_nonneg fun w (_ : w ∈ P) => Finset.sum_nonneg fun c (_ : c ∈ InvariantLieSubalgebra) => rational_place_norm_nonneg_1 w (ρ c)
      linarith
    · intro w hw c hc
      have h1 : rational_place_norm w (ρ c) ≤ ∑ c' ∈ InvariantLieSubalgebra, rational_place_norm w (ρ c') :=
        Finset.single_le_sum (f := fun c' => rational_place_norm w (ρ c')) (fun c' _ => rational_place_norm_nonneg_1 w _) hc
      have h2 : ∑ c' ∈ InvariantLieSubalgebra, rational_place_norm w (ρ c') ≤ ∑ w' ∈ P, ∑ c' ∈ InvariantLieSubalgebra, rational_place_norm w' (ρ c') :=
        Finset.single_le_sum (f := fun w' => ∑ c' ∈ InvariantLieSubalgebra, rational_place_norm w' (ρ c'))
          (fun w' _ => Finset.sum_nonneg fun c' _ => rational_place_norm_nonneg_1 w' _) hw
      linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ coordinate_values, n coordinate_values ≤ N :=
    ⟨∑ coordinate_values, n coordinate_values, fun coordinate_values => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ coordinate_values)⟩
  obtain ⟨h_arg_4357, h_arg_6560, h_arg_4696⟩ : ∃ h_arg_4357 : Finset (Fin b → X.K), (∀ coordinate_values, ∀ τ ∈ 𝒯 coordinate_values, τ ∈ h_arg_4357) ∧
      ∀ τ ∈ h_arg_4357, ∀ a, τ a ∈ adjoin_coordinates X.κ t := by
    refine ⟨Finset.univ.biUnion 𝒯, fun coordinate_values τ h => Finset.mem_biUnion.2 ⟨coordinate_values, Finset.mem_univ _, h⟩, ?_⟩
    intro τ h a
    obtain ⟨coordinate_values, -, h'⟩ := Finset.mem_biUnion.1 h
    exact h_arg_3353 coordinate_values τ h' a
  obtain ⟨IndependentResidueFamily, h_diff_45, h_le_5658, h_le_6322, h_loc_4488, hco_100⟩ : ∃ IndependentResidueFamily : Finset X.K, (∀ f ∈ Φ, f ∈ IndependentResidueFamily) ∧ (∀ coordinate_values, ∀ g ∈ G coordinate_values, g ∈ IndependentResidueFamily) ∧
      (∀ coordinate_values, ∀ c ∈ S coordinate_values, c ∈ IndependentResidueFamily) ∧ (∀ coordinate_values, ∀ τ ∈ 𝒯 coordinate_values, ∀ a, τ a ∈ IndependentResidueFamily) ∧
      ∀ coordinate_values, ∀ τ ∈ 𝒯 coordinate_values, ∀ B : Fin b → Fin X.s, der_108 (E coordinate_values ∘ B) τ ∈ IndependentResidueFamily :=
    ⟨Φ ∪ Finset.univ.biUnion G ∪ Finset.univ.biUnion S ∪
        Finset.univ.biUnion (fun coordinate_values => (𝒯 coordinate_values).biUnion fun τ => Finset.univ.image τ) ∪
        Finset.univ.biUnion (fun coordinate_values => (𝒯 coordinate_values).biUnion fun τ =>
          Finset.univ.image fun B : Fin b → Fin X.s => der_108 (E coordinate_values ∘ B) τ),
      fun f hf => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hf))),
      fun coordinate_values g hg => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨coordinate_values, Finset.mem_univ _, hg⟩)))),
      fun coordinate_values c hc => Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨coordinate_values, Finset.mem_univ _, hc⟩))),
      fun coordinate_values τ hτ a => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨coordinate_values, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨τ, hτ, Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩⟩⟩)),
      fun coordinate_values τ hτ B => Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨coordinate_values, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨τ, hτ, Finset.mem_image.2 ⟨B, Finset.mem_univ _, rfl⟩⟩⟩)⟩
  have hV := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨_, h_loc_19744⟩ := volume 𝒮 X Φ X.s X.D hΦ (separated_basis_data_of_size X)
  obtain ⟨_, h_loc_11028⟩ := volume 𝒮 X Φ r v hΦ wed_100
  have h_mem_1423 := points 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 X.K X.ι IndependentResidueFamily
  have h_loc_1999 : ∀ᶠ i in 𝒮.U, ∀ coordinate_values : Fin X.s → Φ, der_108 X.D (fun k => (coordinate_values k : X.K)) ≠ 0 → ∀ c ∈ S coordinate_values,
      𝒮.𝔸.val i (X.ι c) = ρ c := by
    refine Filter.eventually_all.2 fun coordinate_values => ?_
    by_cases hg : der_108 X.D (fun k => (coordinate_values k : X.K)) ≠ 0
    · have hc : ∀ᶠ i in 𝒮.U, ∀ c ∈ S coordinate_values, 𝒮.𝔸.val i (X.ι c) = ρ c := by
        refine (Filter.eventually_all_finset _).2 fun c hc => ?_
        have h1 : X.ι (algebraMap ℚ X.K (ρ c)) = X.ι c := congrArg X.ι (hρ c ((h_mem_328 coordinate_values hg).2.1 c hc))
        have h2 : X.ι (algebraMap ℚ X.K (ρ c)) = ((ρ c : ℚ) : 𝒮.𝔸.L) :=
          eq_ratCast (X.ι.comp (algebraMap ℚ X.K)) (ρ c)
        filter_upwards [hV.1 (ρ c)] with i hi
        rw [← h1, h2]
        exact hi.trans (Rat.cast_id (ρ c))
      filter_upwards [hc] with i hi _ using hi
    · exact Filter.Eventually.of_forall fun i h => absurd h hg
  have h_loc_17584 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (X.ι Δ) ≠ 0 := hV.2.2.2.1 _ ((map_ne_zero X.ι).2 hΔ)
  have hmul : ∀ᶠ i in 𝒮.U, ∀ (coordinate_values : Fin X.s → Φ) (B : Fin b → Fin X.s) (B' : Fin r → Fin X.s), ∀ τ ∈ 𝒯 coordinate_values,
      𝒮.𝔸.val i ((X.ι (der_108 D τ) * X.ι (der_108 v ((fun k => (coordinate_values k : X.K)) ∘ B'))) ^ 2) =
        (𝒮.𝔸.val i (X.ι (der_108 D τ)) * 𝒮.𝔸.val i (X.ι (der_108 v ((fun k => (coordinate_values k : X.K)) ∘ B')))) ^ 2 ∧
      𝒮.𝔸.val i ((X.ι Δ * X.ι (der_108 X.D fun k => (coordinate_values k : X.K)) * X.ι (der_108 (E coordinate_values ∘ B) τ)) ^ 2) =
        (𝒮.𝔸.val i (X.ι Δ) * 𝒮.𝔸.val i (X.ι (der_108 X.D fun k => (coordinate_values k : X.K))) *
          𝒮.𝔸.val i (X.ι (der_108 (E coordinate_values ∘ B) τ))) ^ 2 :=
    Filter.eventually_all.2 fun coordinate_values => Filter.eventually_all.2 fun B => Filter.eventually_all.2 fun B' =>
      (Filter.eventually_all_finset _).2 fun τ _ =>
        (eventually_val_mul_sq _ _ _).and (eventually_val_triple_mul_sq _ _ _ _)
  refine ⟨Δ, h_arg_4357, P, N * Real.log M + Real.log padic_field_derivation, hΔ, h_arg_4696, ?_⟩
  filter_upwards [h_loc_19744, h_loc_11028, h_mem_1423, h_loc_1999, h_loc_17584, hmul] with i hi1 norm_inv_two_mul_i_le_one h_loc_21953 h_le_4506 h_le_2814 h_le_3753
  obtain ⟨z, hz⟩ := h_loc_21953
  intro w
  obtain ⟨h_arg_5995, ⟨f, hf, hfne, h_loc_4093⟩, -⟩ := hi1.1 w
  obtain ⟨-, -, h_loc_9611⟩ := norm_inv_two_mul_i_le_one.1 w
  obtain ⟨coordinate_values, rfl⟩ : ∃ coordinate_values : Fin X.s → Φ, (fun k => (coordinate_values k : X.K)) = f := ⟨fun k => ⟨f k, (hf k).1⟩, rfl⟩
  obtain ⟨hE, -, hσ⟩ := h_mem_328 coordinate_values hfne
  have hμ1 : (1 : ℝ) ≤ if w ∈ P then M else 1 := by
    split_ifs
    · linarith
    · exact le_rfl
  have h_le_8774 : w = none → (2 : ℝ) ≤ if w ∈ P then M else 1 := by
    rintro rfl
    rw [if_pos h_arg_5436]
    exact hM
  have h_loc_8030 : AbsoluteValueExtensionPoint.AuxiliarySizeBounds (AbsoluteValueExtensionPoint.mk ℚ z (rational_absolute_value w) (if w ∈ P then M else 1) hμ1 (rational_abs_add_le_mul_max w _ hμ1 h_le_8774))
      (G coordinate_values) (S coordinate_values) := by
    refine ⟨fun g hg => (hz g (h_le_5658 coordinate_values g hg)).1, fun c hc => ?_⟩
    show rational_place_norm w (z.val c) ≤ if w ∈ P then M else 1
    rw [(hz c (h_le_6322 coordinate_values c hc)).2, h_le_4506 coordinate_values hfne c hc]
    split_ifs with hw
    · exact h_loc_10337 w hw c (h_mem_2445 coordinate_values c hc)
    · rcases w with _ | q
      · exact absurd h_arg_5436 hw
      · exact padic_norm_le_one_of_not_dvd_den_1 fun hq => hw (hP2 q (Nat.dvd_trans hq (h_arg_9431 c (h_mem_2445 coordinate_values c hc))))
  obtain ⟨τ, hτ, B, hc1, nor_101⟩ := hσ _ h_loc_8030
  simp only [AbsoluteValueExtensionPoint.size] at hc1 nor_101
  have h_le_8713 : der_108 (E coordinate_values ∘ B) τ ≠ 0 := by
    intro h0
    rw [h0, point_val_zero_2, map_zero, mul_zero] at hc1
    exact absurd hc1 (by norm_num)
  rw [(hz _ (hco_100 coordinate_values τ hτ B)).2] at hc1 nor_101
  simp only [rational_absolute_value_eq_place] at hc1 nor_101
  have hc0 : 0 < rational_place_norm w (𝒮.𝔸.val i (X.ι (der_108 (E coordinate_values ∘ B) τ))) :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos hc1) (pow_nonneg (zero_le_one.trans hμ1) _)
  have h_inj_157 : Function.Injective B := by
    intro a a' idempotent_1
    by_contra eva_108
    apply h_le_8713
    unfold der_108
    exact Matrix.det_zero_of_row_eq eva_108 (funext fun k => by simp only [Matrix.of_apply, Function.comp_apply, idempotent_1])
  obtain ⟨B', hB'⟩ := hsplit _ (E coordinate_values) hE B h_inj_157
  have local_valuation_transfer_of_variable_family := hB' τ (h_arg_3353 coordinate_values τ hτ)
  have h_loc_13017 : der_108 D τ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_pow two_ne_zero] at local_valuation_transfer_of_variable_family
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hΔ hfne) h_le_8713) local_valuation_transfer_of_variable_family.symm
  have h_loc_23167 := congrArg X.ι local_valuation_transfer_of_variable_family
  simp only [map_pow, map_mul] at h_loc_23167
  have hR := congrArg (fun x => rational_absolute_value w (𝒮.𝔸.val i x)) h_loc_23167
  rw [(h_le_3753 coordinate_values B B' τ hτ).1, (h_le_3753 coordinate_values B B' τ hτ).2, AbsoluteValue.map_pow, AbsoluteValue.map_pow,
    AbsoluteValue.map_mul, AbsoluteValue.map_mul, AbsoluteValue.map_mul] at hR
  have hR' := (sq_eq_sq₀ (mul_nonneg ((rational_absolute_value w).nonneg _) ((rational_absolute_value w).nonneg _))
    (mul_nonneg (mul_nonneg ((rational_absolute_value w).nonneg _) ((rational_absolute_value w).nonneg _)) ((rational_absolute_value w).nonneg _))).1 hR
  simp only [rational_absolute_value_eq_place] at hR'
  refine ⟨τ, h_arg_6560 coordinate_values τ hτ, h_loc_13017, ?_⟩
  refine local_log_estimate_1 h_loc_4093 (by simpa using (rational_absolute_value w).pos h_le_2814) (h_loc_4093 ▸ h_arg_5995) hc0 (rational_place_norm_nonneg_1 _ _)
    (rational_place_norm_nonneg_1 _ _) hR' (h_loc_9611 _ fun k => hf (B' k)) ?_
  refine rational_place_parameter_bound (μ := if w ∈ P then M else 1) hD0 hM (hN coordinate_values) h_arg_5436 hP1 hc0 (fun hw => if_pos hw)
    (fun hw => if_neg hw) hc1 (fun hw => if_pos hw) (fun hw => if_neg hw) ?_ ?_ ?_ ?_
  · rintro rfl
    rfl
  · rintro q rfl
    simp only [Option.elim_some]
    split_ifs
    · exact le_rfl
    · exact Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  · rcases w with _ | q
    · exact le_rfl
    · simp only [Option.elim_some]
      split_ifs
      · exact Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
      · exact le_rfl
  · rintro q rfl hw
    by_cases h_loc_22238 : q ∈ 𝒮.E i
    · left
      simp only [Option.elim_some]
      rw [if_pos h_loc_22238]
    · right
      have hunit : ∀ j, rational_place_norm (some q) (z.val (coordinate_values j : X.K)) = 1 := fun j => by
        rw [(hz _ (h_diff_45 _ (hf j).1)).2]
        exact (hf j).2 q rfl h_loc_22238
      rcases nor_101 (if_neg hw) hunit with h | h
      · left
        exact prime_le_rational_place_norm h
      · right
        simp only [Option.elim_some]
        refine if_neg ?_
        push_neg
        intro k
        rw [← (hz _ (h_loc_4488 coordinate_values τ hτ k)).2]
        exact h k

end w_arith.V.weighted_order_bound.chart_gluing_field_extension_condition

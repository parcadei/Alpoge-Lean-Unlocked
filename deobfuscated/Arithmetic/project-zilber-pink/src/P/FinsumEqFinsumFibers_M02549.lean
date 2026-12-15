import P.ConjugateTorusForms_M84160

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition Fin_101 int_102

namespace eventual_elimination_bounds
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : Fin_101.{0} (preserves_product_and_polynomial p)} {κ : ℝ}

omit [Fintype B] [DecidableEq B] in
private theorem measurable_coordinate (β : B) : Measurable fun ω : Ari_100 B => (ω β).1 := (measurable_pi_apply β).fst

private theorem cell_valuation_mono (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData) {E F : Set (Ari_100 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.BoundedProductRing ⊆ F) : X.trdeg_of_independent_coordinate_polynomials P (X.C.cell E) ≤ X.trdeg_of_independent_coordinate_polynomials P (X.C.cell F) := by
  have hM : MeasurableSet (P.represents_uniformized_map : Set (Ari_100 B)) := P.measurable_set_arithmetic_family
  have hK := hM.diff P.measurable_set_bounded_product_ring
  rw [PrimeSubmodules.quotient_le_iff_le_sup, TranslatedThresholdFamily.M, TranslatedThresholdFamily.matrix_submodule, ← X.C.cell_inter _ _ hE hM, ← X.C.cell_inter _ _ hF hM,
    ← X.C.cell_union _ _ (hF.inter hM) hK]
  refine X.C.cell_mono_of_ae_le (hE.inter hM) ((hF.inter hM).union hK) (Filter.Eventually.of_forall fun ω hω => ?_)
  by_cases hR : ω ∈ P.BoundedProductRing
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

variable (p) in
private def finsum_eq_finsum_fibers (P : HomogeneousEliminationData) (D : ℕ) (H : Set (B → ℕ)) : Set (Ari_100 B) :=
  {ω | ∃ h ∈ H, ∀ β, TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_set_fiber_sum (P : HomogeneousEliminationData) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (finsum_eq_finsum_fibers p P D H) := by
  have m : Measurable (TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D : Ari_100 B → B → ℤ) :=
    Measurable.of_eval fun β => ((measurable_coordinate β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p B) in
private def degree_profiles (P : HomogeneousEliminationData) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem mem_profile_fiber (P : HomogeneousEliminationData) (D : ℕ) {ω : Ari_100 B} (hω : ω ∈ P.BoundedProductRing) :
    ω ∈ finsum_eq_finsum_fibers p P D (degree_profiles B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have absolute_value_extension_estimate : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have wed_100 := hω.1 β
    have hx := hω.2 β
    simp only [elliptic_quotient_parameter] at wed_100
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [wed_100.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [wed_100.2, hx.1]) hq)⟩
  refine ⟨fun β => (TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_),
    fun β => ?_⟩
  · have := absolute_value_extension_estimate β
    rw [Finset.mem_range, TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt]
    omega
  · have := absolute_value_extension_estimate β
    simp only [TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt]
    omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem translated_relation_at_index (P : HomogeneousEliminationData) (D : ℕ) {ω : Ari_100 B} {β : B} {h : ℕ} (e : TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', HomogeneousEliminationData.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem prime_power_complexity_bound (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ prime_power_bound_condition.bounded_complexity_of_uniform_implication p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (prime_power_bound_condition.bounded_complexity_of_uniform_implication p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [prime_power_bound_condition.bounded_complexity_of_uniform_implication, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem translated_relation_of_degree (P : HomogeneousEliminationData) {D s : ℕ} (hs : s ≤ p ^ D) {ω : Ari_100 B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - prime_power_bound_condition.bounded_complexity_of_uniform_implication p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ prime_power_bound_condition.bounded_complexity_of_uniform_implication p j D d β * (p : ℝ) ^ D := by
    simpa using prime_power_complexity_bound (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : prime_power_bound_condition.bounded_complexity_of_uniform_implication p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : prime_power_bound_condition.bounded_complexity_of_uniform_implication p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [prime_power_bound_condition.bounded_complexity_of_uniform_implication, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (translated_relation_at_index P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

section Lift
variable {M : Fin_101.{0} (preserves_product_and_polynomial p)} {c s : ℕ} {w : SubobjectIntervalQuotient M j c} {η : ℝ} (g : IntervalQuotientLift w s η)
omit [Fintype B] in
private theorem lift_mono_bounds : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem lift_bot_1 : g.lift ⊥ = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos_1 (L := g.N.Sub Unit) ((g.multiplier_le_cubic ⊥).trans_eq (by rw [bottom_weight_eq_zero, mul_zero]))
end Lift

private theorem ratio_multiplier_le_one (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData) (S : Ω.Sub Unit) : eta_100 (X.trdeg_of_independent_coordinate_polynomials P S) ≤ 1 := by
  have top : eta_100 (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.cell_univ, ← val_eq_ratio_multiplier, X.C.val_cell _ .univ, X.law, probReal_univ]
  have h₁ : eta_100 (S ⊓ X.M P) ≤ eta_100 (⊤ : Ω.Sub Unit) := subspace_measure_strict_mono.monotone le_top
  have h₂ : 0 ≤ eta_100 (S ⊓ X.matrix_submodule P) := ENNReal.toReal_nonneg
  rw [PrimeSubmodules.exists_restricted_matrix_bounds]
  linarith

private theorem linear_fraction_zero_eq_sum (T : Finset B) (ω : Ari_100 B) : polynomial_expression_bound_map_of_monomials (exists_bounded_eliminant_of_invariant_family T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [prime_power_bound_condition.polynomial_expression_bound_map_of_monomials, prime_power_bound_condition.exists_bounded_eliminant_of_invariant_family, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Window
variable {X : TranslatedThresholdFamily p Ω j κ} {P : HomogeneousEliminationData} {D c s : ℕ} {η : ℝ} {w : SubobjectIntervalQuotient (X.transform_compatible P) j (c + 1)} (g : IntervalQuotientLift w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.fg_adjoin_and_is_transcendence_basis H = X.trdeg_of_independent_coordinate_polynomials P (X.C.cell {ω | ∃ h ∈ H, ∀ β, TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measure_complexity_sublevel_bound (d : B → ℕ) :
    MeasurableSet (P.BoundedProductRing ∩ {ω : Ari_100 B | ∀ β, |P.y ω β - prime_power_bound_condition.bounded_complexity_of_uniform_implication p j D d β| ≤ 2}) := by
  refine P.measurable_set_bounded_product_ring.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_coordinates).sub_const _).abs measurable_const

include hw
private theorem transcendence_basis_le_valuation_bound {H : Set (B → ℕ)} {F : Set (Ari_100 B)} (hF : MeasurableSet F)
    (h : finsum_eq_finsum_fibers p P D H ∩ P.BoundedProductRing ⊆ F) : w.G.fg_adjoin_and_is_transcendence_basis H ≤ X.trdeg_of_independent_coordinate_polynomials P (X.C.cell F) :=
  (hw H).trans_le (cell_valuation_mono X P (measurable_set_fiber_sum P D H) hF h)

private theorem logarithmic_parameter_estimate_2 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.fg_adjoin_and_is_transcendence_basis {d} ≤ g.lift (X.trdeg_of_independent_coordinate_polynomials P (X.C.cell (P.BoundedProductRing ∩ {ω | ∀ β, |P.y ω β - prime_power_bound_condition.bounded_complexity_of_uniform_implication p j D d β| ≤ 2}))) := by
  refine (g.singleton_le_lift_box d).trans (lift_mono_bounds g (transcendence_basis_le_valuation_bound hw (measure_complexity_sublevel_bound d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => translated_relation_of_degree P hs (e β) (hh β)⟩

private theorem lift_mem_coordinate_box (hs : s ≤ p ^ D) (E : Set (Ari_100 B)) (hE : MeasurableSet E) : g.lift (X.trdeg_of_independent_coordinate_polynomials P (X.C.cell E)) ≤
    g.a.G.fg_adjoin_and_is_transcendence_basis {d | ∃ ω ∈ E ∩ P.BoundedProductRing, ∀ β, |P.y ω β - prime_power_bound_condition.bounded_complexity_of_uniform_implication p j D d β| ≤ 2} := by
  have cover : X.trdeg_of_independent_coordinate_polynomials P (X.C.cell E) ≤ w.G.fg_adjoin_and_is_transcendence_basis {h | ∃ ω ∈ E ∩ P.BoundedProductRing, ∀ β, TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h β} := by
    rw [hw]
    refine cell_valuation_mono X P hE (measurable_set_fiber_sum (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := mem_profile_fiber (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (lift_mono_bounds g cover).trans ((g.lift_le_scaled_window _).trans (g.a.G.span_mono_of_nonzero_mem ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => translated_relation_of_degree P hs (e β) (hd β)⟩

private theorem profile_coordinate_le (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    prime_power_bound_condition.bounded_complexity_of_uniform_implication p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.BoundedProductRing ∩ {ω : Ari_100 B | ∀ β, |P.y ω β - prime_power_bound_condition.bounded_complexity_of_uniform_implication p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, mab_100⟩ => ?_
    have h₁ := (abs_le.1 (mab_100 β)).1
    have h₂ := (hω.1 β).1
    simp only [HomogeneousEliminationData.y, elliptic_quotient_parameter] at h₁ h₂
    linarith [(hω.2 β).2]
  have := logarithmic_parameter_estimate_2 g hw hs d
  rw [empty, X.C.cell_empty, TranslatedThresholdFamily.trdeg_of_independent_coordinate_polynomials, interval_map_bot, lift_bot_1 g, le_bot_iff, prime_power_bound_condition.MonodromySubspaceConditions.fg_adjoin_and_is_transcendence_basis, prime_power_bound_condition.MonodromySubspaceConditions.frame_matrix_singleton,
    MatrixMeasure_10.transform_top_eq_bot_iff] at this
  exact hd this

private theorem witt_unit_family_estimate (u : WittUnitFamily X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.trdeg_of_independent_coordinate_polynomials P S).transform_submodule (w.U ξ).1 = X.trdeg_of_independent_coordinate_polynomials P (S.transform_submodule (u.U ξ).1))
    (x : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) {T : Finset B} (hT : T.Nonempty) {Y : ℝ → Ω.Sub Unit}
    (hY : ∀ a, (X.Y 0 (exists_bounded_eliminant_of_invariant_family T) 0 a).transform_submodule (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D))
    (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - prime_power_bound_condition.bounded_complexity_of_uniform_implication p j D d β)) :
    (g.a.G.fg_adjoin_and_is_transcendence_basis {d}).transform_submodule (complex_coordinate_components g.a.T x) ≤ g.lift (X.trdeg_of_independent_coordinate_polynomials P (Y a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  have hM : MeasurableSet (P.represents_uniformized_map : Set (Ari_100 B)) := P.measurable_set_arithmetic_family
  have hL : MeasurableSet {ω : Ari_100 B | a + c / (p : ℝ) ^ D ≤ polynomial_expression_bound_map_of_monomials (exists_bounded_eliminant_of_invariant_family T) 0 ω} :=
    measurableSet_le measurable_const (measurable_fraction_generators _ _)
  have cover : w.G.fg_adjoin_and_is_transcendence_basis {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.trdeg_of_independent_coordinate_polynomials P (X.M P ⊓ X.Y 0 (exists_bounded_eliminant_of_invariant_family T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (exists_bounded_eliminant_of_invariant_family T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.represents_uniformized_map ∩ {ω | a + c / (p : ℝ) ^ D ≤ polynomial_expression_bound_map_of_monomials (exists_bounded_eliminant_of_invariant_family T) 0 ω}) := by
      rw [X.value_zero_eq_one]
      exact (X.C.cell_inter _ _ hM hL).symm
    rw [cut]
    refine transcendence_basis_le_valuation_bound hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - prime_power_bound_condition.bounded_complexity_of_uniform_implication p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (translated_relation_at_index P D (e β))).2
      have h₂ := prime_power_complexity_bound (j := j) D (hh β)
      have h₃ : P.y ω β ≤ prime_power_bound_condition.bounded_complexity_of_uniform_implication p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [HomogeneousEliminationData.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, linear_fraction_zero_eq_sum]
    linarith
  refine (g.move _ d).trans (lift_mono_bounds g ((MatrixMeasure_10.transform_submodule_mono _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (interval_subspace_map _ Unit).mono ((MatrixMeasure_10.transform_submodule_mono _ inf_le_right).trans ((hY _).trans_eq ?_))
  rw [add_sub_cancel_right]

private theorem profile_sum_estimate (u : WittUnitFamily X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.trdeg_of_independent_coordinate_polynomials P S).transform_submodule (w.U ξ).1 = X.trdeg_of_independent_coordinate_polynomials P (S.transform_submodule (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - prime_power_bound_condition.bounded_complexity_of_uniform_implication p j D d β)) :
    (g.a.G.fg_adjoin_and_is_transcendence_basis {d}).transform_submodule (complex_coordinate_components g.a.T (PolynomialElimination_2.integer_witt_lift p (preserves_product_and_polynomial p) z)) ≤ g.lift (X.trdeg_of_independent_coordinate_polynomials P (X.Y z (exists_bounded_eliminant_of_invariant_family T) 0 a)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (exists_bounded_eliminant_of_invariant_family ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [exists_bounded_eliminant_of_invariant_family], X.value_zero_eq_one, ← X.C.cell_univ]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [linear_fraction_zero_eq_sum] using ha)
    rw [this, TranslatedThresholdFamily.trdeg_of_independent_coordinate_polynomials, interval_subspace_map_top, g.lift_top]
    exact le_top
  exact witt_unit_family_estimate g hw u hc hU _ hT (u.pt z T) d a ha
end Window

end eventual_elimination_bounds

open eventual_elimination_bounds in
theorem eventual_elimination_estimate : eventual_elimination_bounds := by
  intro p _ B _ _ j Ω κ X P hP c
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.exi_138])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := interval_quotient_lift_exists (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D h_loc_15195 h_ne_zero_817 u
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := exists_prime_rich_interval u P
  obtain ⟨g⟩ := hs _ w
  refine ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.trdeg_of_independent_coordinate_polynomials P S)
    mono := (lift_mono_bounds g).comp (interval_subspace_map (X.matrix_submodule_le P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, TranslatedThresholdFamily.trdeg_of_independent_coordinate_polynomials, interval_subspace_map_inf_1 _ ((Sub.pow_unit_1 _).trans_le h)]
    lift_inf_sup S := congrArg g.lift (PrimeSubmodules.interval_map_inf_sup _ S)
    lift_top := by rw [TranslatedThresholdFamily.trdeg_of_independent_coordinate_polynomials, interval_subspace_map_top, g.lift_top]
    value_le_lift S := (PrimeSubmodules.exists_restricted_matrix_bounds _ S).ge.trans (g.value_le_lift _)
    multiplier_le_cubic S := by
      rw [← PrimeSubmodules.exists_restricted_matrix_bounds (X.matrix_submodule_le P)]
      refine (g.multiplier_le_cubic _).trans ?_
      nlinarith [ratio_multiplier_le_one X P S]
    top := profile_coordinate_le g hw (h_loc_15195.trans pow)
    singleton_le_lift_cell := logarithmic_parameter_estimate_2 g hw (h_loc_15195.trans pow)
    lift_cell_le := lift_mem_coordinate_box g hw (h_loc_15195.trans pow)
    move := profile_sum_estimate g hw u (h_ne_zero_817.trans pow) hU }, ?_⟩
  intro x T Y hT hY d a ha
  exact witt_unit_family_estimate g hw u (h_ne_zero_817.trans pow) hU x hT hY d a ha

end w_arith.AllDegreesForm_1

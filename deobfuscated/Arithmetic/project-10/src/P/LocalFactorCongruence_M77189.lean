module
public import P.FgAdjoinAndIsTranscendenceBasis_M72403
public import P.ValuationNatEqPowPadicVal_M20082

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc.LocalIntegralPolynomial
open Polynomial NumberField IsDedekindDomain w_arith.exists_symplectic_action_with_shift.Core

variable {L : Type} [Field L] [NumberField L] {w : IntegralFieldRealization L} {q : ℕ}

def integral_lift_condition (w : IntegralFieldRealization L) (q : ℕ) (N : ℤ) (y : L) : Prop := w.valuation L (q : L) ^ N ≤ w.valuation L y

theorem valuation_prime_zpow_antitone (hq : Over w q) {M N : ℤ} (h : M ≤ N) : w.valuation L (q : L) ^ N ≤ w.valuation L (q : L) ^ M :=
  zpow_antitone_of_le_one (valuation_over_ne_zero hq) (valuation_norm_prime_lt_one hq).le h

theorem integral_lift_condition.mono (hq : Over w q) {M N : ℤ} (h : M ≤ N) {y : L} (hy : integral_lift_condition w q M y) : integral_lift_condition w q N y :=
  (valuation_prime_zpow_antitone hq h).trans hy

theorem integral_lift_condition.local_factor_congruence (hq : Over w q) {N : ℤ} {y : L} (hy : integral_lift_condition w q N y) : y ≠ 0 := by
  rintro rfl
  rw [integral_lift_condition, map_zero, le_zero_iff] at hy
  exact zpow_ne_zero _ (valuation_over_ne_zero hq) hy

theorem integral_lift_condition.mul (hq : Over w q) {M N : ℤ} {x y : L} (hx : integral_lift_condition w q M x) (hy : integral_lift_condition w q N y) :
    integral_lift_condition w q (M + N) (x * y) := by
  rw [integral_lift_condition, zpow_add₀ (valuation_over_ne_zero hq), map_mul]
  exact mul_le_mul' hx hy

theorem valuation_mul_le_one_of_bound (hq : Over w q) {K M N : ℤ} {e x c d : L} (h : x * c = d) (hc : integral_lift_condition w q K c)
    (hd : domain_vector_condition w q M d) (he : domain_vector_condition w q N e) (hK : K ≤ N + M) : w.valuation L (e * x) ≤ 1 := by
  refine valuation_mul_le_one_of_relation w (hc.local_factor_congruence hq) h ?_
  rw [← map_mul]
  exact (domain_condition_iff_valuation_le.1 ((he.mul hq hd).mono hq hK)).trans hc

theorem valuation_mul_le_one_of_nonneg (hq : Over w q) {M N : ℤ} {e x : L} (he : domain_vector_condition w q N e) (hx : domain_vector_condition w q M x) (h : 0 ≤ N + M) :
    w.valuation L (e * x) ≤ 1 :=
  domain_zero_iff_valuation_le_one.1 ((he.mul hq hx).mono hq h)

theorem integral_weight_estimate {η ζ A : Type} {E : ζ → Type} [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (T : RootEnumerationCertificate L η ζ A E) (hq : Over w q) {k₁ k₂ a B G N : ℕ} {m : ℤ} (hT : T.AffineRelationSystem k₁ k₂)
    (mab_100 : A → Prop) (valuation_aeval_lt_one_iff_specialize : ∀ i, E i → Prop) (h_loc_19040 : ∀ i x, mab_100 x → valuation_aeval_lt_one_iff_specialize i (T.s i x))
    (hN : G + 2 * B + 1 ≤ N) (hm : m ≤ B) (h_loc_3150 : ∀ i σ, domain_vector_condition w q 0 (T.exists_rational_intertwiner_of_weight_vanishing i σ))
    (h_le_3187 : ∀ i σ, (valuation_aeval_lt_one_iff_specialize i σ → w.valuation L (T.ep' i σ) = 1) ∧
      (¬ valuation_aeval_lt_one_iff_specialize i σ → w.valuation L (T.ep' i σ) = w.valuation L (q : L) ^ (B + 1)))
    (hz : ∀ i σ, (valuation_aeval_lt_one_iff_specialize i σ → domain_vector_condition w q 0 (T.z i σ)) ∧ domain_vector_condition w q (-B) (T.z i σ))
    (hg : ∀ i σ, (valuation_aeval_lt_one_iff_specialize i σ → integral_lift_condition w q a (T.g' i σ)) ∧ integral_lift_condition w q G (T.g' i σ))
    (hep : ∀ x, domain_vector_condition w q 0 (T.f670928 x) ∧ (¬ mab_100 x → domain_vector_condition w q N (T.f670928 x)))
    (hy : ∀ j x, (mab_100 x → domain_vector_condition w q 0 (T.y j x)) ∧ domain_vector_condition w q (-B) (T.y j x))
    (hbe : ∀ x, (mab_100 x → domain_vector_condition w q m (T.be x)) ∧ domain_vector_condition w q (-B) (T.be x))
    (hvp : domain_vector_condition w q a T.vp) (hβ : integral_lift_condition w q m (T.β * T.vp ^ (k₁ + 1))) (hsum : integral_lift_condition w q a (∑ x, T.f670928 x ^ k₂)) :
    ∀ t ∈ T.filtered_piece_le_homogeneous_image, domain_vector_condition w q 0 t := by
  have one : domain_vector_condition w q 0 1 := domain_zero_iff_valuation_le_one.2 (map_one _).le
  have nonproportional_of_distinct_unit_residues : ∀ i σ, ¬ valuation_aeval_lt_one_iff_specialize i σ → domain_vector_condition w q (B + 1 : ℕ) (T.ep' i σ) := fun i σ h =>
    domain_condition_iff_valuation_le.2 (by rw [(h_le_3187 i σ).2 h, zpow_natCast])
  have unit : ∀ i σ, valuation_aeval_lt_one_iff_specialize i σ → integral_lift_condition w q 0 (T.ep' i σ) := fun i σ h => by rw [integral_lift_condition, (h_le_3187 i σ).1 h, zpow_zero]
  have upper : ∀ i σ, integral_lift_condition w q (B + 1 : ℕ) (T.ep' i σ) := fun i σ => by
    by_cases h : valuation_aeval_lt_one_iff_specialize i σ
    · exact (unit i σ h).mono hq (by positivity)
    · rw [integral_lift_condition, (h_le_3187 i σ).2 h, zpow_natCast]
  refine fun t ht => domain_zero_iff_valuation_le_one.2 (T.integral_weight_estimate w (fun i σ => domain_zero_iff_valuation_le_one.1 (h_loc_3150 i σ)) (fun i σ => ?_)
    (fun i σ => ?_) (fun j x => ?_) ?_ t ht)
  · by_cases h : valuation_aeval_lt_one_iff_specialize i σ
    · exact ((h_le_3187 i σ).1 h).le
    · exact domain_zero_iff_valuation_le_one.1 ((nonproportional_of_distinct_unit_residues i σ h).mono hq (by positivity))
  · by_cases h : valuation_aeval_lt_one_iff_specialize i σ
    · exact valuation_mul_le_one_of_nonneg hq (domain_zero_iff_valuation_le_one.2 ((h_le_3187 i σ).1 h).le) ((hz i σ).1 h) le_rfl
    · exact valuation_mul_le_one_of_nonneg hq (nonproportional_of_distinct_unit_residues i σ h) (hz i σ).2 (by omega)
  · have h_loc_10071 : T.le_pow_of_exponent_le x * (T.β * T.vp ^ (k₁ + 1)) = T.be x := by rw [← mul_assoc, hT.2.1]
    rcases j with j | j | ⟨j, i⟩
    · fin_cases j
      · exact valuation_mul_le_one_of_nonneg hq (hep x).1 one le_rfl
      · exact valuation_mul_le_one_of_nonneg hq (hep x).1 hvp (by omega)
      · by_cases h : mab_100 x
        · exact valuation_mul_le_one_of_bound hq h_loc_10071 hβ ((hbe x).1 h) (hep x).1            (by omega)
        · exact valuation_mul_le_one_of_bound hq h_loc_10071 hβ (hbe x).2 ((hep x).2               h) (by omega)
    · by_cases h : mab_100 x
      · exact valuation_mul_le_one_of_nonneg hq (hep x).1 ((hy j x).1 h) le_rfl
      · exact valuation_mul_le_one_of_nonneg hq ((hep x).2 h) (hy j x).2 (by omega)
    · fin_cases j
      · exact valuation_mul_le_one_of_nonneg hq (hep x).1 (h_loc_3150 _ _) le_rfl
      · by_cases h : mab_100 x
        · exact valuation_mul_le_one_of_bound hq (hT.1 i x).1 ((hg _ _).1 (h_loc_19040             i x h)) hvp (hep x).1 (by omega)
        · exact valuation_mul_le_one_of_bound hq (hT.1 i x).1 (hg _ _).2 hvp                   ((hep x).2 h) (by omega)
      · by_cases h : mab_100 x
        · exact valuation_mul_le_one_of_bound hq (hT.1 i x).2 ((unit _ _ (h_loc_19040              i x h)).mul hq ((hg _ _).1 (h_loc_19040 i x h))) hvp
            (hep x).1 (by omega)
        · exact valuation_mul_le_one_of_bound hq (hT.1 i x).2 ((upper _ _).mul                 hq (hg _ _).2) hvp ((hep x).2 h) (by omega)
  · simpa using valuation_mul_le_one_of_bound hq hT.2.2 hsum hvp one (by omega)

theorem local_vector_approximation (hq : Over w q) {A : Type} [Fintype A] (e : A → L) (mab_100 : A → Prop) {a₀ : A} (h₀ : mab_100 a₀)
    {δ a N k : ℕ} (hA : Fintype.card A ≤ δ) (hN : δ < N) (ha : δ ≤ a ∨ δ < q) (hk : 0 < k)
    (he : ∀ x, domain_vector_condition w q 0 (e x) ∧ (mab_100 x → domain_vector_condition w q N (e x - 1)) ∧ (¬ mab_100 x → domain_vector_condition w q N (e x))) :
    integral_lift_condition w q a (∑ x, e x ^ k) := by
  classical
  set c := (Finset.univ.filter mab_100).card with hc
  have hc0 : 0 < c := Finset.card_pos.2 ⟨a₀, by simpa using h₀⟩
  have h_le_1425 : c ≤ δ := (Finset.card_filter_le _ _).trans hA
  have hdvd : q ^ padicValNat q c ≤ c := Nat.le_of_dvd hc0 pow_padicValNat_dvd
  have wed_100 : padicValNat q c < c := (Nat.lt_pow_self hq.1.one_lt).trans_le hdvd
  have hva : padicValNat q c ≤ a := by
    rcases ha with ha | ha
    · omega
    · by_contra h
      have := Nat.le_self_pow (n := padicValNat q c) (by omega) q
      omega
  have com_102 : integral_lift_condition w q (padicValNat q c) (c : L) := by
    rw [integral_lift_condition, valuation_nat_eq_pow_padic_val hq hc0.ne', zpow_natCast]
  have h_mem_588 : domain_vector_condition w q N (∑ x, (e x ^ k - if mab_100 x then 1 else 0)) := domain_vector_condition.pol_100 _ _ fun x _ => by
    split_ifs with h
    · exact domain_vector_condition.series_bound_pow_sub_one hq (he x).1 ((he x).2.1 h) k
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hp : domain_vector_condition w q 0 (e x ^ k) := domain_zero_iff_valuation_le_one.2 (by
        rw [map_pow]
        exact pow_le_one' (domain_zero_iff_valuation_le_one.1 (he x).1) k)
      simpa [pow_succ] using hp.mul hq ((he x).2.2 h)
  have hsum : ∑ x, e x ^ k = (c : L) + ∑ x, (e x ^ k - if mab_100 x then 1 else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_boole, hc]
    ring
  rw [integral_lift_condition, hsum, valuation_add_eq_of_domain_vector hq (by omega) com_102 h_mem_588]
  exact com_102.mono hq (by omega)

theorem domain_vector_of_integral {ι : Type} (Φ : EquivariantFiltrationFamily L ι) {i : ι} (h : Φ.SquareCornerBounds w i) {N : ℤ} (P : ℚ[X]) (D : ℚ)
    (h₀ : domain_vector_condition w q N (aeval (Φ.ρ Φ.i₀) P / (D : L))) : domain_vector_condition w q N (aeval (Φ.ρ i) P / (D : L)) := by
  obtain ⟨γ, hγ, hi⟩ := h
  rw [← hi, aeval_rat_alg_equiv, ← automorphism_div_rat]
  exact (domain_vector_condition.map hγ).2 h₀

theorem integral_lift_sub {ι : Type} (Φ : EquivariantFiltrationFamily L ι) {i j : ι} (h : Φ.SquareCornerBounds w i) (hj : j ≠ i) {N : ℤ} (P : ℚ[X])
    (h₀ : ∀ i, i ≠ Φ.i₀ → integral_lift_condition w q N (aeval (Φ.ρ Φ.i₀) P - aeval (Φ.ρ i) P)) :
    integral_lift_condition w q N (aeval (Φ.ρ i) P - aeval (Φ.ρ j) P) := by
  obtain ⟨γ, hγ, hi⟩ := h
  obtain ⟨l, hl⟩ := Φ.trace_span_of_paired_scalars γ.symm j
  have hl' : γ (Φ.ρ l) = Φ.ρ j := by rw [← hl, AlgEquiv.apply_symm_apply]
  have eva_108 : l ≠ Φ.i₀ := fun e => hj (Φ.inj (by rw [← hl', e, hi]))
  rw [integral_lift_condition, ← hi, ← hl', aeval_rat_alg_equiv, aeval_rat_alg_equiv, ← map_sub, hγ]
  exact h₀ l eva_108

theorem integral_lift_prod_erase (hq : Over w q) {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → L) (i : ι) {K δ G : ℕ}
    (hδ : Fintype.card ι ≤ δ) (hG : δ * K ≤ G) (h : ∀ j, j ≠ i → integral_lift_condition w q K (f j)) :
    integral_lift_condition w q G (∏ j ∈ Finset.univ.erase i, f j) := by
  refine integral_lift_condition.mono hq ?_ (valuation_sum_le_of_le w _ f _ K fun j hj => h j (Finset.ne_of_mem_erase hj))
  have : K * (Finset.univ.erase i).card ≤ G :=
    (Nat.mul_le_mul_left K (Finset.card_erase_le.trans hδ)).trans (mul_comm δ K ▸ hG)
  exact_mod_cast this

theorem valuation_prime_power_product {Ps : Finset ℕ} (hs : ∀ q ∈ Ps, q.Prime) (n : ℕ → ℤ) (hq : Over w q) (hP : q ∈ Ps) :
    w.valuation L (algebraMap ℚ L (ideal_component_at_place Ps n)) = w.valuation L (q : L) ^ n q := by
  rw [eq_ratCast, valuation_rat_eq_prime_zpow_1 hq (prime_power_product_ne_zero (fun q hq => (hs q hq).ne_zero) n),
    padic_val_prime_product hs n hP]

theorem sum_mul_log_le {Ps : Finset ℕ} {B : ℕ → ℕ} {f : ℕ → ℝ} {K : ℝ} (h : ∀ q ∈ Ps, f q ≤ K * (B q + 1)) :
    ∑ q ∈ Ps, f q * Real.log q ≤ K * ∑ q ∈ Ps, (B q + 1) * Real.log q := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun q hq => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h q hq) (Real.log_natCast_nonneg q)

theorem log_height_coeff_bound {Ps : Finset ℕ} {B N : ℕ → ℕ} {δ c : ℕ} (k₁ : ℕ) (hc : c ≤ δ)
    (hN : ∀ q, N q ≤ residue_degree_bound_2 δ (B q)) {b : ℚ[X]}
    (hb : HeightAxioms b (∑ q ∈ Ps, ((N q : ℝ) + 4 * c * B q) * Real.log q + 2 * c + 2)) (k : ℕ) :
    Height.logHeight₁ (b.coeff k) ≤ degree_iteration_bound δ k₁ * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q) := by
  have h1 := sum_mul_log_le (Ps := Ps) (B := B) (f := fun q => (N q : ℝ) + 4 * c * B q)
    (K := (8 * (δ + 1) ^ 5 : ℕ)) fun q _ => by
      have : N q + 4 * c * B q ≤ 8 * (δ + 1) ^ 5 * (B q + 1) :=
        (Nat.add_le_add (hN q) (by gcongr)).trans (dedekind_parameter_bound_1 δ (B q))
      exact_mod_cast this
  have h2 : 2 * c + 2 ≤ 8 * (δ + 1) ^ 5 := by
    have := Nat.le_self_pow (n := 5) (by norm_num) (δ + 1)
    omega
  have h3 : 2 * (8 * (δ + 1) ^ 5) ≤ degree_iteration_bound δ k₁ := by
    rw [degree_iteration_bound]
    nlinarith [Nat.zero_le ((δ + 1) ^ 5 * k₁), Nat.zero_le ((δ + 1) ^ 5)]
  have h2' : (2 * c + 2 : ℝ) ≤ (8 * (δ + 1) ^ 5 : ℕ) := by exact_mod_cast h2
  have h_loc_24669 : (2 * (8 * (δ + 1) ^ 5 : ℕ) : ℝ) ≤ degree_iteration_bound δ k₁ := by exact_mod_cast h3
  have h4 : 0 ≤ 1 + ∑ q ∈ Ps, ((B q : ℝ) + 1) * Real.log q := by positivity
  have h5 := mul_le_mul_of_nonneg_right h_loc_24669 h4
  linarith [log_height_coeff_le hb k]

theorem prime_power_product_height_le {Ps : Finset ℕ} (hs : ∀ q ∈ Ps, q.Prime) {B : ℕ → ℕ} {n : ℕ → ℤ} {K : ℕ}
    (h : ∀ q ∈ Ps, |n q| ≤ K * (B q + 1)) :
    Height.logHeight₁ (ideal_component_at_place Ps n) ≤ K * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q) := by
  have h1 := sum_mul_log_le (Ps := Ps) (B := B) (f := fun q => |(n q : ℝ)|) (K := K) fun q hq => by
    exact_mod_cast h q hq
  linarith [log_height_prime_sum_le (fun q hq => (hs q hq).ne_zero) n, Nat.cast_nonneg (α := ℝ) K]

theorem corner_size_le_auxiliary_bound (δ k₁ : ℕ) (ideal_multiplicity_le : Bool) : complex_structure_intertwine δ ideal_multiplicity_le * (k₁ + 1) + 1 ≤ degree_iteration_bound δ k₁ := by
  have h1 : complex_structure_intertwine δ ideal_multiplicity_le ≤ (δ + 1) ^ 5 := by
    rw [complex_structure_intertwine, pow_succ' _ 4]
    split_ifs
    exacts [Nat.mul_le_mul_right _ (Nat.le_succ δ), Nat.zero_le _]
  have h2 : 0 < (δ + 1) ^ 5 := by positivity
  rw [degree_iteration_bound]
  nlinarith [Nat.mul_le_mul_right (k₁ + 1) h1, Nat.zero_le ((δ + 1) ^ 5 * k₁)]

end w_arith.exists_symplectic_action_with_shift.Loc.LocalIntegralPolynomial

open Polynomial NumberField w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.Loc.LocalIntegralPolynomial in
theorem w_arith.exists_symplectic_action_with_shift.Loc.local_symplectic_condition : w_arith.exists_symplectic_action_with_shift.Loc.analytic_hypothesis_1 := by
  intro _ _ _ _ h_lt_879 h_loc_3615 h_arg_12106 h_arg_9487 δ k₁ k₂ hk₂
  refine ⟨degree_iteration_bound δ k₁, ?_⟩
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ ideal_multiplicity_le Ps w B hn hA hE hD v h
  have hδ : 0 < δ := (Fintype.card_pos_iff.2 ⟨a₀⟩).trans_le hA
  have hs : ∀ q ∈ Ps, q.Prime := fun q hq => (h q hq).1.1
  have hDL : algebraMap ℚ L 𝒞.D ≠ 0 := (_root_.map_ne_zero _).2 hD
  obtain ⟨C₀, hC, hC₁, hC₂⟩ : ∃ C₀ : ℕ, (C₀ = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨ C₀ = 0 ∧ ideal_multiplicity_le = false) ∧
      C₀ ≤ (δ + 1) ^ 4 ∧ δ * C₀ ≤ complex_structure_intertwine δ ideal_multiplicity_le := by
    cases ideal_multiplicity_le
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩, Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨_, Or.inl rfl, by gcongr, by rw [complex_structure_intertwine, if_pos rfl]; gcongr⟩
  have ha : ∀ q ∈ Ps, δ ≤ complex_structure_intertwine δ ideal_multiplicity_le ∨ δ < q := fun q hq => by
    rcases Bool.eq_false_or_eq_true ideal_multiplicity_le with hc | hc
    · exact Or.inl (by rw [complex_structure_intertwine, if_pos hc]; exact Nat.le_mul_of_pos_right _ (by positivity))
    · exact Or.inr ((h q hq).2.2.2.2.2.2.2.2 hc).1
  have hsep : ∀ i q, C₀ + 1 + Fintype.card (E i) ^ 2 * (2 * B q + 1) ≤ quartic_degree_height_bound δ (B q) := fun i q => by
    have := hE i
    rw [quartic_degree_height_bound]
    gcongr
  choose θ h_loc_20070 h_loc_5006 _ h_loc_9351 hθ using fun i => normalized_inverse_family_bounds h_loc_3615 h_lt_879 h_arg_9487 (S.equivariant_filtration_at i (S.s i a₀)) Ps w B
    (fun _ => C₀) fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i, hC.imp_right fun hc =>
      ⟨hc.1, hn.trans_lt ((h q hq).2.2.2.2.2.2.2.2 hc.2).1, ((h q hq).2.2.2.2.2.2.2.2 hc.2).2 i⟩⟩
  choose e' hed h_le_7546 he0 lie_bracket_eq_zero_of_ne using fun i => exists_rat_poly_of_normalized_inverse h_arg_12106 h_arg_9487 (S.equivariant_filtration_at i (S.s i a₀)) Ps w B
    fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i⟩
  have psum := fun (e : ℚ[X]) q hq => local_vector_approximation (h q hq).1 (fun a => aeval (S.Θ a) e)
    ((S.filtration_of_element a₀).SquareCornerBounds (w q)) (a₀ := a₀) ⟨AlgEquiv.refl, fun _ => rfl, rfl⟩ (N := residue_degree_bound_2 δ (B q)) hA
    (by rw [residue_degree_bound_2]; omega) (ha q hq) hk₂
  obtain ⟨e, hd, hh, eva_108, he⟩ : ∃ e : ℚ[X], e.degree < δ ∧
      (∀ k, Height.logHeight₁ (e.coeff k) ≤ degree_iteration_bound δ k₁ * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q)) ∧
      ∑ a, aeval (S.Θ a) e ^ k₂ ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, domain_vector_condition (w q) q 0 (aeval (S.Θ a) e) ∧
        ((S.filtration_of_element a₀).SquareCornerBounds (w q) a → domain_vector_condition (w q) q (residue_degree_bound_2 δ (B q)) (aeval (S.Θ a) e - 1)) ∧
        (¬ (S.filtration_of_element a₀).SquareCornerBounds (w q) a → domain_vector_condition (w q) q (residue_degree_bound_2 δ (B q)) (aeval (S.Θ a) e)) := by
    rcases Ps.eq_empty_or_nonempty with hP | ⟨q, hq⟩
    · refine ⟨1, by rw [degree_one]; exact_mod_cast hδ, fun k => ?_, ?_, by simp [hP]⟩
      · rw [coeff_one, hP]
        split_ifs <;> simp
      · simpa using (Fintype.card_pos_iff.2 ⟨a₀⟩).ne'
    · obtain ⟨e, hd, hh, he⟩ := exists_rat_poly_with_precision h_arg_12106 h_arg_9487 (S.filtration_of_element a₀) Ps w B (fun q => residue_degree_bound_2 δ (B q))
        fun q hq => ⟨(h q hq).1, (h q hq).2.1⟩
      exact ⟨e, hd.trans_le (by exact_mod_cast hA), log_height_coeff_bound k₁ hA (fun _ => le_rfl) hh,
        (psum e q hq (he q hq)).local_factor_congruence (h q hq).1, he⟩
  let m : ℕ → ℤ := fun q => ⌊exists_invariant_of_bounded_degree (w q) q (v 𝒞.be (S.Θ a₀))⌋
  have hm : ∀ q ∈ Ps, domain_vector_condition (w q) q (m q) (v 𝒞.be (S.Θ a₀)) ∧ -(B q : ℤ) ≤ m q ∧ m q ≤ B q := fun q hq => by
    have h1 : integral_lift_condition (w q) q (B q) (v 𝒞.be (S.Θ a₀)) := by
      rw [integral_lift_condition, zpow_natCast, ← map_pow]
      exact (h q hq).2.2.2.2.2.2.2.1
    have h2 := valuation_le_pow_floor_order (h q hq).1 (h1.local_factor_congruence (h q hq).1)
    refine ⟨domain_condition_iff_valuation_le.2 h2, le_floor_order_of_domain_vector (h q hq).1 (h1.local_factor_congruence (h q hq).1) ((h q hq).2.2.2.1 a₀).1, ?_⟩
    by_contra hlt
    exact (zpow_lt_of_lt_one (valuation_over_ne_zero (h q hq).1) (valuation_norm_prime_lt_one (h q hq).1)
      (not_le.1 hlt)).not_ge (le_trans h1 h2)
  have hK : (complex_structure_intertwine δ ideal_multiplicity_le : ℤ) * (k₁ + 1) + 1 ≤ degree_iteration_bound δ k₁ := by exact_mod_cast corner_size_le_auxiliary_bound δ k₁ ideal_multiplicity_le
  have ha0 : (0 : ℤ) ≤ complex_structure_intertwine δ ideal_multiplicity_le := Int.natCast_nonneg _
  have hak : (0 : ℤ) ≤ complex_structure_intertwine δ ideal_multiplicity_le * k₁ := by positivity
  have h_le_6544 : ∀ q, (B q : ℤ) ≤ degree_iteration_bound δ k₁ * B q := fun q =>
    le_mul_of_one_le_left (Int.natCast_nonneg _) (by linarith)
  have hP0 := fun n => (_root_.map_ne_zero (algebraMap ℚ L)).2 (prime_power_product_ne_zero (fun q hq => (hs q hq).ne_zero) n)
  refine ⟨θ, e', e, ideal_component_at_place Ps fun _ => complex_structure_intertwine δ ideal_multiplicity_le, ideal_component_at_place Ps fun q => m q - complex_structure_intertwine δ ideal_multiplicity_le * (k₁ + 1),
    ⟨?_, prime_power_product_height_le hs fun q _ => ?_, prime_power_product_height_le hs fun q hq => ?_⟩,
    ⟨hDL, hP0 _, hP0 _, h_loc_9351, he0, eva_108⟩, fun q hq => ⟨fun T hF hT => ?_, ?_⟩⟩
  · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
    · exact ⟨(h_loc_20070 i).trans_le (by exact_mod_cast hE i), log_height_coeff_bound k₁ (hE i) (fun q => (hsep i q).trans (by
        have := Nat.le_mul_of_pos_left (quartic_degree_height_bound δ (B q)) hδ
        rw [residue_degree_bound_2]
        omega)) (h_loc_5006 i)⟩
    · exact ⟨(hed i).trans_le (by exact_mod_cast hE i), log_height_coeff_bound k₁ (hE i) (fun q => by
        rw [residue_degree_bound_2]
        omega) (h_le_7546 i)⟩
    · exact ⟨hd, hh⟩
  · rw [abs_of_nonneg ha0]
    linarith [h_le_6544 q, Int.natCast_nonneg (B q)]
  · obtain ⟨-, h1, h2⟩ := hm q hq
    rw [abs_le]
    constructor <;> linarith [h_le_6544 q]
  · obtain ⟨hq', -, -, hb, h_loc_20426, hy₀, hz₀, -⟩ := h q hq
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := hF
    have div : ∀ {x y : L}, algebraMap ℚ L 𝒞.D * x = y → x = y / (𝒞.D : L) := fun hxy => by
      rw [← hxy, ← eq_ratCast (algebraMap ℚ L), mul_div_cancel_left₀ _ hDL]
    have h_loc_8103 : ∀ i σ, T.exists_rational_intertwiner_of_weight_vanishing i σ = aeval (S.ρ i σ) (θ i) := fun i σ => (f₄ i σ).1
    have h_loc_22782 : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => (f₄ i σ).2.1
    have specialize_integer_variables : ∀ i σ, T.z i σ = v (𝒞.adjoint_conjugate_bracket_coordinates i) (S.ρ i σ) := fun i σ => div (f₄ i σ).2.2
    have h_loc_10273 : ∀ a, T.f670928 a = aeval (S.Θ a) e := fun a => (f₅ a).1
    have h_loc_17589 : ∀ a, T.be a = v 𝒞.be (S.Θ a) := fun a => div (f₅ a).2.1
    have specialize_coefficients : ∀ j a, T.y j a = v (𝒞.y j) (S.Θ a) := fun j a => div ((f₅ a).2.2 j)
    have map_eval_rename_1 : (w q).valuation L T.vp = (w q).valuation L (q : L) ^ (complex_structure_intertwine δ ideal_multiplicity_le : ℤ) :=
      f₂ ▸ valuation_prime_power_product hs _ hq' hq
    have eβ : (w q).valuation L T.β = (w q).valuation L (q : L) ^ (m q - complex_structure_intertwine δ ideal_multiplicity_le * (k₁ + 1)) :=
      f₃ ▸ valuation_prime_power_product hs _ hq' hq
    refine integral_weight_estimate T hq' hT (a := complex_structure_intertwine δ ideal_multiplicity_le) (B := B q) (G := δ * quartic_degree_height_bound δ (B q))
      (N := residue_degree_bound_2 δ (B q)) (m := m q) ((S.filtration_of_element a₀).SquareCornerBounds (w q)) (fun i => (S.equivariant_filtration_at i (S.s i a₀)).SquareCornerBounds (w q))
      (fun i a ha => by rw [f₁]; exact S.square_corner_bounds_restrict ha i) (by rw [residue_degree_bound_2]; omega) (hm q hq).2.2
      (fun i σ => h_loc_8103 i σ ▸ (hθ i q hq).1 σ) (fun i σ => h_loc_22782 i σ ▸ lie_bracket_eq_zero_of_ne i q hq σ)
      (fun i σ => specialize_integer_variables i σ ▸ ⟨fun hn => domain_vector_of_integral _ hn _ _ (hz₀ i), h_loc_20426 i σ⟩) (fun i σ => ⟨fun hn => ?_, ?_⟩)
      (fun a => h_loc_10273 a ▸ ⟨(he q hq a).1, (he q hq a).2.2⟩)
      (fun j a => specialize_coefficients j a ▸ ⟨fun hn => domain_vector_of_integral _ hn _ _ (hy₀ j), (hb a).2 j⟩)
      (fun a => h_loc_17589 a ▸ ⟨fun hn => domain_vector_of_integral _ hn _ _ (hm q hq).1, (hb a).1⟩) (domain_condition_iff_valuation_le.2 map_eval_rename_1.le) ?_ ?_
    · refine integral_lift_prod_erase hq' _ σ (hE i) hC₂ fun j hj => ?_
      rw [h_loc_8103, h_loc_8103]
      exact integral_lift_sub _ hn hj _ (hθ i q hq).2.2
    · refine integral_lift_prod_erase hq' _ σ (hE i) (Nat.mul_le_mul_left δ (hsep i q)) fun j hj => ?_
      rw [h_loc_8103, h_loc_8103]
      exact (not_le.1 (mt domain_condition_iff_valuation_le.2 ((hθ i q hq).2.1 σ j hj.symm))).le
    · rw [integral_lift_condition, map_mul, map_pow, map_eval_rename_1, eβ, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ (valuation_over_ne_zero hq')]
      exact valuation_prime_zpow_antitone hq' (by push_cast; omega)
    · simp only [h_loc_10273]
      exact psum e q hq (he q hq)
  · rw [padic_val_prime_product hs _ hq]
    push_cast
    linarith [Int.sub_one_lt_floor (exists_invariant_of_bounded_degree (w q) q (v 𝒞.be (S.Θ a₀)))]

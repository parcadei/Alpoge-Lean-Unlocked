module

public import P.EquivariantCoordinateAlgebra_M48890

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace indexed_series_transform

@[reducible] def tendsto_of_flat_valuation_transfer {a : ℕ} (i : ℕ) (φ : (Fin a → F) → SignType × ℤ) : Val :=
  { a := a, WeightedColumnData := Unit, var := fun _ => i, φ := fun _ => φ }

lemma branched_fiber_height_bound {x w D s : ℕ} {A : Fin (x + 1) → Fin 4 → (Fin w ⊕ BranchedFiberData x w ⊕ Bool × BranchedFiberData (x + 1) w → F) → DifferentialHeightData}
    (G : Bool → (Fin 4 × BranchedFiberData x w → F) → DifferentialHeightData) (h : ∀ c v y, isi_100 D (A c v y) ≤ 2 ^ (2 * s)) (X) :
    isi_100 D (branched_differential_height A G X none) ≤ 2 ^ (x + w + 4 * ((x + 1) * w) + 8 * s) := by
  have k : ∀ {ι : Type} [Fintype ι] (f : ι → DifferentialHeightData) (a b : ℕ), card ι ≤ 2 ^ a → (∀ j, isi_100 D (f j) ≤ 2 ^ b) →
      isi_100 D (∑ j, f j) ≤ 2 ^ (a + b) := fun f a b h1 h2 => by
    refine (differential_height_data_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans ?_)
    rw [nsmul_eq_mul, pow_add, card_univ]
    gcongr
    exact_mod_cast h1
  rw [add_assoc, add_assoc, branched_differential_height, Option.elim]
  refine k _ x _ (by simpa using Nat.succ_le_of_lt x.lt_two_pow_self) fun c => ?_
  refine k _ w _ (by simp) fun θ => ?_
  refine k _ _ _ (by simp [← pow_mul, mul_comm]) fun u => (size_prod_le _ _).trans ?_
  refine (prod_le_prod₀ (fun v _ => matrix_norm_nonneg _ _) fun v _ => h c v _).trans_eq ?_
  simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  congr 1; ring

theorem finite_valuation_family_estimate [V : Val] {E PrimitiveIdempotentData Y polar_bilinear_form ConvexCoordinateChart : Type} [Fintype E] [Fintype polar_bilinear_form] [Fintype PrimitiveIdempotentData] [Fintype ConvexCoordinateChart]
    {S : DerivationEmbeddingInvariance (ConvexCoordinateChart → F) E PrimitiveIdempotentData Y} {x w N i D a σ Z s s' : ℕ} {p : MonomialParameters} {φ : (Fin a → F) → SignType × ℤ}
    (hφ : V.BaseChangeCompatibility i φ) (hD : ∀ y, |(φ y).2| ≤ D) (hS : ∀ V i, V.BaseChangeCompatibility i φ → S.ArithmeticScaleConditions V i)
    (Q : finite_support_data → PrimitiveIdempotentData → ℕ → Prop) (e : polar_bilinear_form × Y → BranchedFiberData x w) (hw : 0 < w) (hq : card polar_bilinear_form * card ConvexCoordinateChart + N ≤ w)
    (hm : ∀ cd : polar_bilinear_form → ConvexCoordinateChart → F, wt (S.polar_state_value cd (some false)) + wt (S.polar_state_value cd (some true)) ≤ x * w)
    (hN : ∀ cd : polar_bilinear_form → ConvexCoordinateChart → F, S.is_dependent_over_set (Q none) cd → wt (S.polar_state_value cd none) ≤ N)
    (h1 : card polar_bilinear_form + 1 ≤ Z) (h2 : w ≤ Z) (h3 : card (polar_bilinear_form × E) + (x + 1) * w ≤ Z) (h4 : card (polar_bilinear_form × E) + N ≤ Z)
    (hσ : Z ≤ 2 ^ σ) (hs : 10 ^ 6 * (card PrimitiveIdempotentData + 1) * Z * (σ + 2) ^ 3 ≤ s) (hs' : s ≤ s')
    (hp : x + w + 4 * ((x + 1) * w) + 8 * s ≤ p.m)
    (exi_200 : ∀ X : Fin 4 × BranchedFiberData x w → F, (∀ t, isi_100 D (S.exists_eventual_affine_exponent i (Q t) fun b v r => X (v, e (b, r))) ≤ 2 ^ p.m) →
      IndicatorDecomposition D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j))
        fun t => S.exists_eventual_affine_exponent i (Q t) fun b v r => X (v, e (b, r))) : admissible_support_index D i p x w s' := by
  obtain ⟨q⟩ : Nonempty (polar_bilinear_form × ConvexCoordinateChart ⊕ Fin N ↪ Fin w) := Function.Embedding.nonempty_of_card_le (by simpa using hq)
  have ok : (tendsto_of_flat_valuation_transfer i φ).AffineRelationSystem D i (i + 1) := fun _ => ⟨le_rfl, Nat.lt_succ_self _, hD⟩
  have le : (tendsto_of_flat_valuation_transfer i φ).Le V := fun _ => hφ
  have pow_100 : S.ArithmeticScaleConditions (tendsto_of_flat_valuation_transfer i φ) i := hS _ _ ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩
  have is_term_of_coordinate_selection : ∀ c v, @joint_weight_filtration (tendsto_of_flat_valuation_transfer i φ) _ s (S.ring i (Q none) q e c v) := fun c v =>
    @growth_le_of_power_bound (tendsto_of_flat_valuation_transfer i φ) _ _ _ _ (DerivationEmbeddingInvariance.ring_joint_weight_filtration (V := tendsto_of_flat_valuation_transfer i φ) pow_100 hw h1 h2 h3 h4 hσ c v) hs
  have coordinate_field_condition_reindex : ∀ b, @joint_weight_filtration (tendsto_of_flat_valuation_transfer i φ) _ s fun X : Fin 4 × BranchedFiberData x w → F =>
      S.exists_eventual_affine_exponent i (Q (some b)) fun b v r => X (v, e (b, r)) := fun b => by
    let _ := tendsto_of_flat_valuation_transfer i φ
    refine growth_le_of_power_bound (joint_weight_filtration_fix_left (DerivationEmbeddingInvariance.polar_chart_card_bound (ι := Unit ⊕ Fin 4 × BranchedFiberData x w) pow_100 (Q (some b))
      (y := fun X b v r => X (.inr (v, e (b, r)))) fun _ _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _) 0) (le_trans ?_ hs)
    have a1 : (card PrimitiveIdempotentData + 1) * Z * 1 ≤ (card PrimitiveIdempotentData + 1) * Z * (σ + 2) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    have a2 := Nat.mul_le_mul_left (card PrimitiveIdempotentData + 2) h1
    rw [Fintype.card_prod polar_bilinear_form ConvexCoordinateChart]
    nlinarith [Nat.zero_le (card PrimitiveIdempotentData * Z)]
  have up : (2 : ℝ) ^ (2 * s) ≤ 2 ^ (2 * s') := pow_le_pow_right₀ one_le_two (by omega)
  have n746359 := fun c v y => @joint_weight_filtration.exists_uniform_weight_power_bound (tendsto_of_flat_valuation_transfer i φ) _ _ _ _ _ _ (is_term_of_coordinate_selection c v) ok y
  have h_le_391 := fun b y => @joint_weight_filtration.exists_uniform_weight_power_bound (tendsto_of_flat_valuation_transfer i φ) _ _ _ _ _ _ (coordinate_field_condition_reindex b) ok y
  refine ⟨S.ring i (Q none) q e, fun b X => S.exists_eventual_affine_exponent i (Q (some b)) fun b v r => X (v, e (b, r)),
    fun c v => growth_le_of_power_bound ((is_term_of_coordinate_selection c v).lift' le) hs', fun b => growth_le_of_power_bound ((coordinate_field_condition_reindex b).lift' le) hs',
    fun c v y => ⟨@joint_weight_filtration.f670928 (tendsto_of_flat_valuation_transfer i φ) _ _ _ _ _ _ (is_term_of_coordinate_selection c v) ok y, (n746359 c v y).trans up⟩, fun b y => (h_le_391 b y).trans up,
    fun _ _ _ _ _ _ => DerivationEmbeddingInvariance.cut_eq_of_left_coordinates_eq, fun _ _ _ => DerivationEmbeddingInvariance.inactive_fiber_coordinate_eq_zero hm, fun X => ?_⟩
  have key : branched_differential_height (S.ring i (Q none) q e) (fun b X => S.exists_eventual_affine_exponent i (Q (some b)) fun b v r => X (v, e (b, r))) X =
      fun t => S.exists_eventual_affine_exponent i (Q t) fun b v r => X (v, e (b, r)) := by
    funext t
    rcases t with _ | b
    exacts [DerivationEmbeddingInvariance.ring_bound_of_polar_weight_bounds hw hm hN X, rfl]
  rw [key]
  refine exi_200 X fun t => ?_
  rcases t with _ | b
  · rw [← congrFun key none]
    exact (branched_fiber_height_bound _ n746359 X).trans (pow_le_pow_right₀ one_le_two hp)
  · exact (h_le_391 b X).trans (pow_le_pow_right₀ one_le_two (by omega))

lemma large_degree_power_bounds (x w : ℕ) : ∃ σ, 8 * (x + 1) * w ≤ 2 ^ σ ∧ (σ + 2) ^ 3 ≤ (x + 6) ^ 3 * eta_100 w := by
  refine ⟨3 + x + (Nat.log 2 w + 1), ?_, ?_⟩
  · rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 x.lt_two_pow_self) (Nat.lt_pow_succ_log_self one_lt_two w).le
  · rw [eta_100, ← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (x * Nat.log 2 w)]) 3

lemma log_terms_le_fractional_powers {x x' b n m w : ℕ} (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n) (hm : w = n * m) (hw : 48 * n ≤ w)
    (hx : x' ≤ x) : 0 < w ∧ 64 * (x' * m) ≤ w ∧ ∃ κ, x' * m * (b + 2) + 8 * (n * κ) ≤ w ∧ w ≤ 16 * (n * κ) := by
  have power_growth_estimate_of_le_pow : 66 * (x + 1) ≤ n := le_trans (by nlinarith) hn
  have polynomial_bound_by_sixth_power : 3 * x' * (b + 2) ≤ n := (Nat.mul_le_mul (show _ ≤ 3 * (x + 1) by omega) (show _ ≤ 2 * b by omega)).trans
    (by linarith)
  have analytic_tensor_entry := Nat.mul_le_mul_right m (show 64 * x' ≤ n by omega)
  have invariant_period_coefficient := Nat.mul_le_mul_right m polynomial_bound_by_sixth_power
  have shifted_commutator_sandwich_eq_zero := Nat.div_mul_le_self w (12 * n)
  have mul_106 := Nat.lt_div_mul_add (a := w) (show 0 < 12 * n by omega)
  exact ⟨by omega, by linarith, w / (12 * n), by linarith, by linarith⟩

lemma scaled_width_bound {x C C' β N L V w : ℕ} (hC : 1 ≤ C) (hC' : 32 * (x + 1) * (C + β) ≤ C') (h1 : 64 * N ≤ w)
    (h2 : w ≤ 16 * L) (h3 : V ≤ (C + β) * x * w) : C * w / 32 + 2 * N ≤ C * L ∧ C' * w / 32 + V ≤ C' * L := by
  have c1 := Nat.div_mul_le_self (C * w) 32
  have c2 := Nat.div_mul_le_self (C' * w) 32
  have curve_point_vanishing_of_fiber_hypotheses := Nat.mul_le_mul_left C h2
  have integer_ring_criterion_of_saturation := Nat.mul_le_mul_left C' h2
  have curve_point_bound_of_auxiliary_bounds := Nat.mul_le_mul_right w hC
  have valuation_extension_of_approximation := Nat.mul_le_mul_right w ((Nat.mul_le_mul_right _ (show 32 * x ≤ _ by omega)).trans hC')
  exact ⟨by linarith, by linarith⟩

lemma dimension_count_le {x x' w l K : ℕ} (hx : x' ≤ x) (hw : 0 < w) (hl : 0 < l) :
    x' + w + 4 * ((x' + 1) * w) + 8 * (K * w * l) ≤ (8 * K + 6 * (x + 1)) * w * l := by
  have a1 := Nat.mul_le_mul_left (6 * (x + 1) * w) hl
  have a2 := Nat.mul_le_mul_right w hx
  have a3 := Nat.mul_le_mul_left x' hw
  nlinarith [Nat.zero_le (x * w)]

theorem marked_generator_bound {x C C' β n b J K : ℕ} {B : FilteredNilpotentGenerators (Fin 4 → Fin (2 ^ n)) J (β * n)}
    (hG : ∀ j, ∃ p ≤ n, marked_label_condition_1 (MarkedLabel := fun _ => Fin (2 ^ n)) max_101 ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec ((C + β) * n) (C' * n) (C * n) fun y => y 0 = y 2 ∧ y 1 = y 3) (hC : 1 ≤ C)
    (hC' : 32 * (x + 1) * (C + β) ≤ C') (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n)
    (blo_104 : card (AnalyticParametrization J (β * n)) ≤ 2 ^ (b + 2)) (hK : K = 48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) :
    ∃ φ, sign_labeling_condition x (8 * K + 6 * (x + 1)) C C' β n φ := by
  obtain ⟨S, sf, st, cont_diff_at_smul_fderiv_apply, exists_unit_intertwiner_2, projective_family_weight_2⟩ := bound_of_linear_weight (R := (C + C' + β) * n) hG hB (Nat.mul_le_mul_right _ (by omega))
    ((add_mul ..).ge.trans (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨enc⟩ : Nonempty (AnalyticParametrization J (β * n) ↪ (Fin (b + 2) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin] using blo_104)
  obtain ⟨dec, hd⟩ : ∃ dec : (Fin (b + 2) → F) → AnalyticParametrization J (β * n), ∀ s, dec (enc s) = s :=
    ⟨_, Function.leftInverse_invFun enc.injective⟩
  have n1 : 6 * b ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega)) hn
  obtain ⟨φ, f1, f2⟩ := (S.exists_bounded_projection_code enc dec).exists_bounded_chart (a := 8 * n) (R := (C + C' + β) * n) (by simp; omega)
    (by simp; omega) fun v c y d => by
      simp only [DerivationEmbeddingInvariance.exists_bounded_projection_code]
      split_ifs
      exacts [projective_family_weight_2 .., Int.natCast_nonneg _]
  refine ⟨φ, f1, fun V D i w x' hφ hD ⟨m, hm⟩ hw hx => ?_⟩
  obtain ⟨σ, s1, s2⟩ := large_degree_power_bounds x w
  obtain ⟨e⟩ : Nonempty (Fin (x' * m) × Fin n ≃ BranchedFiberData x' w) := Fintype.card_eq.1 (by simp [hm]; ring)
  obtain ⟨wei_121, analytic_tensor_entry, κ, shifted_commutator_sandwich_eq_zero, mul_106⟩ := log_terms_le_fractional_powers hb hn hm hw hx
  have tez_100 : x' * m * n = x' * w := by rw [hm]; ring
  have twm_100 : x' * w ≤ x * w := Nat.mul_le_mul_right _ hx
  have h_le_6298 : card (Fin (x' * m) × Equ_100 n) = 6 * (x' * w) := by simp [← tez_100]; ring
  have exponent_table : 8 * (x + 1) * w = 8 * (x * w) + 8 * w := by ring
  refine finite_valuation_family_estimate (N := 8 * (n * κ)) (Z := 8 * (x + 1) * w) (s := K * w * eta_100 w)
    hφ (fun y => (f1 y).trans (by exact_mod_cast hD)) f2 (finite_support_index_condition κ) e wei_121 (by simpa using shifted_commutator_sandwich_eq_zero) (fun cd => ?_)
    (fun cd h => ?_) (by rw [Fintype.card_fin]; omega) (by omega) (by rw [h_le_6298, add_mul x']; omega)
    (by rw [h_le_6298]; omega) s1 ((Nat.mul_le_mul_left _ s2).trans_eq (by simp [hK]; ring)) (by gcongr; omega)
    (dimension_count_le hx wei_121 (Nat.pow_pos (by omega))) fun X h => ?_
  · rw [DerivationEmbeddingInvariance.weight_polar_state_eq_sum, DerivationEmbeddingInvariance.weight_polar_state_eq_sum, ← sum_add_distrib]
    exact (sum_le_card_nsmul _ _ n fun c _ => cont_diff_at_smul_fderiv_apply _).trans_eq (by simp [tez_100])
  · have h' : parametrization_support_condition κ none fun c => dec (cd c) := (coordinate_condition_iff_support ..).1 (by simpa only [DerivationEmbeddingInvariance.is_dependent_over_set, DerivationEmbeddingInvariance.exists_bounded_projection_code, sf] using h)
    rw [DerivationEmbeddingInvariance.weight_polar_state_eq_sum]
    refine (sum_le_sum fun c _ => exists_unit_intertwiner_2 (dec (cd c))).trans ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (card_right_support_le h')).trans_eq (by ring)
  have key : ∀ t, (S.exists_bounded_projection_code enc dec).exists_eventual_affine_exponent i (finite_support_index_condition κ t) (fun c v r => X (v, e (c, r))) = B.exists_eventual_affine_exponent ((C + β) * n) (C' * n)
      i κ (fun y => y 0 = y 2 ∧ y 1 = y 3) (fun c v => exists_extension_matrix_data n fun r => X (v, e (c, r))) t := fun t => by
    rw [DerivationEmbeddingInvariance.linear_exponent_projection_code _ hd]
    simp only [DerivationEmbeddingInvariance.exists_eventual_affine_exponent, FilteredNilpotentGenerators.exists_eventual_affine_exponent, st, DerivationEmbeddingInvariance.is_dependent_over_set, sf, coordinate_condition_iff_support]
  simp only [key] at h ⊢
  have polynomial_reduction_of_finite_count : (C + β) * n * (x' * m) ≤ (C + β) * x * w := by
    rw [mul_assoc, mul_assoc, mul_comm n, tez_100]
    exact Nat.mul_le_mul_left _ twm_100
  obtain ⟨c1, c2⟩ := scaled_width_bound hC hC' analytic_tensor_entry mul_106 polynomial_reduction_of_finite_count
  convert nilpotent_generator_interval_bound hB (by rwa [Fintype.card_fin, mul_assoc C]) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin, mul_assoc C']) _ h using 1
  simp only [(exists_extension_matrix_data n).injective.eq_iff, funext_iff, e.surjective.forall, Prod.forall, forall_and]

end indexed_series_transform
end
end Ari_102.PolynomialEliminationData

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

private lemma integral_test_sum_le_pow {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → DifferentialHeightData} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, isi_100 D (f i) ≤ 2 ^ b) : isi_100 D (∑ i, f i) ≤ 2 ^ (a + b) :=
  calc isi_100 D (∑ i, f i) ≤ ∑ i, isi_100 D (f i) := differential_height_data_sum_le _ _
    _ ≤ ∑ _i : ι, (2 : ℝ) ^ b := Finset.sum_le_sum fun i _ => hb i
    _ = card ι * (2 : ℝ) ^ b := by simp
    _ ≤ 2 ^ a * 2 ^ b := by gcongr; exact_mod_cast ha
    _ = 2 ^ (a + b) := (pow_add _ _ _).symm

private lemma local_test_prod_le {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → DifferentialHeightData} (hb : ∀ i, isi_100 D (f i) ≤ 2 ^ b) :
    isi_100 D (∏ i, f i) ≤ 2 ^ (card ι * b) :=
  calc isi_100 D (∏ i, f i) ≤ ∏ i, isi_100 D (f i) := size_prod_le _ _
    _ ≤ ∏ _i : ι, (2 : ℝ) ^ b := by gcongr with i; exacts [fun i _ => matrix_norm_nonneg _ _, hb i]
    _ = 2 ^ (card ι * b) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]

lemma branched_fiber_height_bound {x w D s : ℕ} {A : Fin (x + 1) → Fin 4 → (Fin w ⊕ BranchedFiberData x w ⊕ Bool × BranchedFiberData (x + 1) w → F) → DifferentialHeightData}
    (G : Bool → (Fin 4 × BranchedFiberData x w → F) → DifferentialHeightData) (h : ∀ c v y, isi_100 D (A c v y) ≤ 2 ^ (2 * s)) (X) :
    isi_100 D (branched_differential_height A G X none) ≤ 2 ^ (x + w + 4 * ((x + 1) * w) + 8 * s) := by
  have key : isi_100 D (branched_differential_height A G X none) ≤ 2 ^ (x + (w + (4 * ((x + 1) * w) + 4 * (2 * s)))) := by
    show isi_100 D (∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → BranchedFiberData (x + 1) w → F, ∏ v, A c v _) ≤ _
    refine integral_test_sum_le_pow (by simpa using Nat.lt_two_pow_self (n := x)) fun c => ?_
    refine integral_test_sum_le_pow ?_ fun θ => ?_
    · simp
    refine integral_test_sum_le_pow ?_ fun u => ?_
    · simp [← pow_mul, mul_comm]
    exact local_test_prod_le (ι := Fin 4) fun v => h c v _
  refine key.trans_eq ?_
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
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le (α := polar_bilinear_form × ConvexCoordinateChart ⊕ Fin N) (β := Fin w)
    (by simpa [Fintype.card_sum, Fintype.card_prod] using hq)
  have hle : (tendsto_of_flat_valuation_transfer i φ).Le V := fun _ => hφ
  have h_loc_2816 : (tendsto_of_flat_valuation_transfer i φ).AffineRelationSystem D i (i + 1) := fun _ => ⟨le_rfl, Nat.lt_succ_self i, hD⟩
  have hR : S.ArithmeticScaleConditions (tendsto_of_flat_valuation_transfer i φ) i := hS _ _ ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩
  have is_term_of_coordinate_selection : ∀ c v, joint_weight_filtration (V := tendsto_of_flat_valuation_transfer i φ) s (S.ring i (Q none) q e c v) := fun c v =>
    growth_le_of_power_bound (V₀ := tendsto_of_flat_valuation_transfer i φ) (DerivationEmbeddingInvariance.ring_joint_weight_filtration (V := tendsto_of_flat_valuation_transfer i φ) hR hw h1 h2 h3 h4 hσ c v) hs
  have coordinate_field_condition_reindex : ∀ b, joint_weight_filtration (V := tendsto_of_flat_valuation_transfer i φ) s fun X : Fin 4 × BranchedFiberData x w → F =>
      S.exists_eventual_affine_exponent i (Q (some b)) fun block_diagonal_adjoint v r => X (v, e (block_diagonal_adjoint, r)) := by
    intro b
    have h := DerivationEmbeddingInvariance.polar_chart_card_bound (V := tendsto_of_flat_valuation_transfer i φ) (ι := Unit ⊕ (Fin 4 × BranchedFiberData x w)) hR (Q (some b))
      (y := fun X block_diagonal_adjoint v r => X (.inr (v, e (block_diagonal_adjoint, r)))) fun block_diagonal_adjoint v r => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _
    refine growth_le_of_power_bound (V₀ := tendsto_of_flat_valuation_transfer i φ) (@joint_weight_filtration_fix_left (tendsto_of_flat_valuation_transfer i φ) _ _ _ _ h fun _ => 0) ?_
    simp only [Fintype.card_prod] at h3 ⊢
    have hP : 1 ≤ (σ + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have a1 : 10 ^ 6 * (card PrimitiveIdempotentData + 1) * Z * 1 ≤ 10 ^ 6 * (card PrimitiveIdempotentData + 1) * Z * (σ + 2) ^ 3 := Nat.mul_le_mul_left _ hP
    have a2 : (card PrimitiveIdempotentData + 2) * (card polar_bilinear_form + 1) ≤ (card PrimitiveIdempotentData + 2) * Z := Nat.mul_le_mul_left _ h1
    have a3 : card polar_bilinear_form * card ConvexCoordinateChart ≤ Z := le_trans (le_trans (Nat.le_add_right _ _) hq) h2
    nlinarith
  refine ⟨fun c v => S.ring i (Q none) q e c v, fun b X => S.exists_eventual_affine_exponent i (Q (some b)) fun block_diagonal_adjoint v r => X (v, e (block_diagonal_adjoint, r)),
    fun c v => growth_le_of_power_bound (joint_weight_filtration.lift' hle (is_term_of_coordinate_selection c v)) hs', fun b => growth_le_of_power_bound (joint_weight_filtration.lift' hle (coordinate_field_condition_reindex b)) hs',
    fun c v y => ⟨joint_weight_filtration.f670928 (V := tendsto_of_flat_valuation_transfer i φ) (is_term_of_coordinate_selection c v) h_loc_2816 y,
      (joint_weight_filtration.exists_uniform_weight_power_bound (V := tendsto_of_flat_valuation_transfer i φ) (is_term_of_coordinate_selection c v) h_loc_2816 y).trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩,
    fun b y => (joint_weight_filtration.exists_uniform_weight_power_bound (V := tendsto_of_flat_valuation_transfer i φ) (coordinate_field_condition_reindex b) h_loc_2816 y).trans (pow_le_pow_right₀ (by norm_num) (by omega)),
    fun c c' v v' y y' h h' hy => DerivationEmbeddingInvariance.cut_eq_of_left_coordinates_eq h h' hy, fun c v y h b j hj => DerivationEmbeddingInvariance.inactive_fiber_coordinate_eq_zero hm h b j hj, fun X => ?_⟩
  have hX : branched_differential_height (fun c v => S.ring i (Q none) q e c v)
      (fun b X => S.exists_eventual_affine_exponent i (Q (some b)) fun block_diagonal_adjoint v r => X (v, e (block_diagonal_adjoint, r))) X =
      fun t => S.exists_eventual_affine_exponent i (Q t) fun b v r => X (v, e (b, r)) := by
    funext t
    cases t with
    | none => exact DerivationEmbeddingInvariance.ring_bound_of_polar_weight_bounds hw hm hN X
    | some b => rfl
  rw [hX]
  refine exi_200 X fun t => ?_
  cases t with
  | none =>
    have h := branched_fiber_height_bound (D := D) (fun b X => S.exists_eventual_affine_exponent i (Q (some b)) fun block_diagonal_adjoint v r => X (v, e (block_diagonal_adjoint, r)))
      (fun c v y => joint_weight_filtration.exists_uniform_weight_power_bound (V := tendsto_of_flat_valuation_transfer i φ) (is_term_of_coordinate_selection c v) h_loc_2816 y) X
    rw [congrFun hX none] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) hp)
  | some b => exact (joint_weight_filtration.exists_uniform_weight_power_bound (V := tendsto_of_flat_valuation_transfer i φ) (coordinate_field_condition_reindex b) h_loc_2816 X).trans (pow_le_pow_right₀ (by norm_num) (by omega))

lemma large_degree_power_bounds (x w : ℕ) : ∃ σ, 8 * (x + 1) * w ≤ 2 ^ σ ∧ (σ + 2) ^ 3 ≤ (x + 6) ^ 3 * eta_100 w := by
  refine ⟨3 + x + (Nat.log 2 w + 1), ?_, ?_⟩
  · have h1 : x + 1 ≤ 2 ^ x := Nat.lt_two_pow_self
    have h2 : w ≤ 2 ^ (Nat.log 2 w + 1) := (Nat.lt_pow_succ_log_self (by norm_num) w).le
    rw [pow_add, pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
  · have : 3 + x + (Nat.log 2 w + 1) + 2 ≤ (x + 6) * (Nat.log 2 w + 1) := by nlinarith
    calc (3 + x + (Nat.log 2 w + 1) + 2) ^ 3 ≤ ((x + 6) * (Nat.log 2 w + 1)) ^ 3 := by gcongr
      _ = (x + 6) ^ 3 * eta_100 w := by rw [mul_pow]; rfl

lemma log_terms_le_fractional_powers {x x' b n m w : ℕ} (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n) (hm : w = n * m) (hw : 48 * n ≤ w)
    (hx : x' ≤ x) : 0 < w ∧ 64 * (x' * m) ≤ w ∧ ∃ κ, x' * m * (b + 2) + 8 * (n * κ) ≤ w ∧ w ≤ 16 * (n * κ) := by
  have hn' : 66 * (x + 1) ≤ n := by nlinarith
  have hnp : 0 < n := by omega
  have hxb : 3 * (x' * (b + 2)) ≤ n := by nlinarith
  have p1 : 3 * (x' * m * (b + 2)) ≤ w := by
    rw [hm]; nlinarith [Nat.mul_le_mul_right m hxb]
  have p2 : 64 * (x' * m) ≤ w := by
    rw [hm]; nlinarith [Nat.mul_le_mul_right m (show 64 * x' ≤ n by omega)]
  have shifted_commutator_sandwich_eq_zero := Nat.div_mul_le_self w (12 * n)
  have mul_106 := Nat.lt_div_mul_add (a := w) (show 0 < 12 * n by omega)
  refine ⟨by omega, p2, w / (12 * n), by nlinarith, by nlinarith⟩

lemma scaled_width_bound {x C C' β N L V w : ℕ} (hC : 1 ≤ C) (hC' : 32 * (x + 1) * (C + β) ≤ C') (h1 : 64 * N ≤ w)
    (h2 : w ≤ 16 * L) (h3 : V ≤ (C + β) * x * w) : C * w / 32 + 2 * N ≤ C * L ∧ C' * w / 32 + V ≤ C' * L := by
  have d1 := Nat.div_mul_le_self (C * w) 32
  have d2 := Nat.div_mul_le_self (C' * w) 32
  have e1 : w ≤ C * w := Nat.le_mul_of_pos_left w hC
  have e2 : (C + β) * x * 32 ≤ C' := by nlinarith
  constructor <;> nlinarith

lemma dimension_count_le {x x' w l K : ℕ} (hx : x' ≤ x) (hw : 0 < w) (hl : 0 < l) :
    x' + w + 4 * ((x' + 1) * w) + 8 * (K * w * l) ≤ (8 * K + 6 * (x + 1)) * w * l := by
  have h1 : w ≤ w * l := Nat.le_mul_of_pos_right w hl
  have h2 : x' * w ≤ x * (w * l) := Nat.mul_le_mul hx h1
  nlinarith

theorem marked_generator_bound {x C C' β n b J K : ℕ} {B : FilteredNilpotentGenerators (Fin 4 → Fin (2 ^ n)) J (β * n)}
    (hG : ∀ j, ∃ p ≤ n, marked_label_condition_1 (MarkedLabel := fun _ => Fin (2 ^ n)) max_101 ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec ((C + β) * n) (C' * n) (C * n) fun y => y 0 = y 2 ∧ y 1 = y 3) (hC : 1 ≤ C)
    (hC' : 32 * (x + 1) * (C + β) ≤ C') (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n)
    (blo_104 : card (AnalyticParametrization J (β * n)) ≤ 2 ^ (b + 2)) (hK : K = 48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) :
    ∃ φ, sign_labeling_condition x (8 * K + 6 * (x + 1)) C C' β n φ := by
  have h_loc_18354 : 6 * b ≤ n := le_trans (Nat.mul_le_mul_right b (by omega)) hn
  obtain ⟨S, hfl, h_loc_5629, h_arg_2542, hnone, hτ⟩ := bound_of_linear_weight (R := (C + C' + β) * n) hG hB
    (Nat.mul_le_mul_right n (by omega)) (by rw [← add_mul]; exact Nat.mul_le_mul_right n (by omega))
  have : Nonempty (AnalyticParametrization J (β * n)) := ⟨.inr none⟩
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le (α := AnalyticParametrization J (β * n)) (β := Fin (b + 2) → F)
    (by simpa using blo_104)
  have hde : ∀ st, Function.invFun enc (enc st) = st := Function.leftInverse_invFun enc.injective
  obtain ⟨φ, h_mem_219, h_loc_13001⟩ := (S.exists_bounded_projection_code enc (Function.invFun enc)).exists_bounded_chart (a := 8 * n) (R := (C + C' + β) * n)
    (by simp; omega) (by simp; omega) fun v c y d => by
      simp only [DerivationEmbeddingInvariance.exists_bounded_projection_code]; split_ifs
      · exact hτ _ _ _ _
      · simp; positivity
  refine ⟨φ, h_mem_219, fun V D i w x' hφ hD h_loc_16518 h_loc_7837 hx' => ?_⟩
  obtain ⟨m, rfl⟩ := h_loc_16518
  obtain ⟨hw0, h_le_83, κ, h_le_1469, h_loc_17468⟩ := log_terms_le_fractional_powers hb hn rfl h_loc_7837 hx'
  obtain ⟨σ, hσ1, hσ2⟩ := large_degree_power_bounds x (n * m)
  have e : Fin (x' * m) × Fin n ≃ BranchedFiberData x' (n * m) := Fintype.equivOfCardEq (by simp; ring)
  have form_nonneg_of_mem : 0 < n := by omega
  have hxm : (C + β) * n * (x' * m) ≤ (C + β) * x * (n * m) := by
    rw [show (C + β) * n * (x' * m) = (C + β) * x' * (n * m) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx')
  have h_exists_75 : x' * m * n ≤ x * (n * m) := by
    rw [show x' * m * n = x' * (n * m) by ring]; exact Nat.mul_le_mul_right _ hx'
  have hxz := Nat.zero_le (x * (n * m))
  have h_loc_13192 : 8 * (n * κ) ≤ n * m := le_trans (Nat.le_add_left _ _) h_le_1469
  refine finite_valuation_family_estimate (polar_bilinear_form := Fin (x' * m)) (ConvexCoordinateChart := Fin (b + 2)) (N := 8 * (n * κ)) (σ := σ)
    (Z := 8 * (x + 1) * (n * m)) (s := K * (n * m) * eta_100 (n * m)) hφ ?hD h_loc_13001 (finite_support_index_condition κ) e hw0 ?hq ?hm ?hN ?h1 ?h2 ?h3 ?h4
    ?hσ ?hs ?hs' ?hp ?exi_200
  case hD => exact fun y => (h_mem_219 y).trans (by exact_mod_cast hD)
  case hq => simpa using h_le_1469
  case h1 => simp; linarith [Nat.le_mul_of_pos_right (x' * m) form_nonneg_of_mem]
  case h2 => exact Nat.le_mul_of_pos_left (n * m) (by positivity)
  case h3 => simp; linarith
  case h4 => simp; linarith
  case hσ => exact hσ1
  case hs =>
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    rw [hK]
    calc _ ≤ 10 ^ 6 * (3 + 2 + 1) * (8 * (x + 1) * (n * m)) * ((x + 6) ^ 3 * eta_100 (n * m)) := Nat.mul_le_mul_left _ hσ2
      _ = _ := by ring
  case hs' => exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  case hp => exact dimension_count_le hx' hw0 (by unfold eta_100; positivity)
  case hm =>
    intro cd
    rw [DerivationEmbeddingInvariance.weight_polar_state_eq_sum, DerivationEmbeddingInvariance.weight_polar_state_eq_sum, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ _b : Fin (x' * m), n := Finset.sum_le_sum fun b _ => h_arg_2542 _
      _ = x' * (n * m) := by simp; ring
  case hN =>
    intro cd dependent_of_height_axioms
    have hA : parametrization_support_condition κ none fun b => Function.invFun enc (cd b) :=
      (coordinate_condition_iff_support κ none _).1 fun k => by simpa [DerivationEmbeddingInvariance.is_dependent_over_set, DerivationEmbeddingInvariance.exists_bounded_projection_code, hfl] using dependent_of_height_axioms k
    rw [DerivationEmbeddingInvariance.weight_polar_state_eq_sum]
    calc _ ≤ ∑ b, if (Function.invFun enc (cd b)).isRight then 4 * n else 0 := Finset.sum_le_sum fun b _ => hnone _
      _ = 4 * n * #{b | (Function.invFun enc (cd b)).isRight} := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 * n * (2 * κ) := Nat.mul_le_mul_left _ (card_right_support_le hA)
      _ = 8 * (n * κ) := by ring
  case exi_200 =>
    intro X hX
    have hW : ∀ t, (S.exists_bounded_projection_code enc (Function.invFun enc)).exists_eventual_affine_exponent i (finite_support_index_condition κ t) (fun b v r => X (v, e (b, r))) =
        B.exists_eventual_affine_exponent ((C + β) * n) (C' * n) i κ (fun y => y 0 = y 2 ∧ y 1 = y 3)
          (fun b v => exists_extension_matrix_data n fun r => X (v, e (b, r))) t := by
      intro t
      rw [S.linear_exponent_projection_code hde]
      unfold DerivationEmbeddingInvariance.exists_eventual_affine_exponent FilteredNilpotentGenerators.exists_eventual_affine_exponent
      refine Finset.sum_congr rfl fun st _ => ?_
      have dependent_of_height_axioms : S.is_dependent_over_set (finite_support_index_condition κ t) st ↔ parametrization_support_condition κ t st := by
        rw [← coordinate_condition_iff_support]; simp only [DerivationEmbeddingInvariance.is_dependent_over_set, hfl]
      simp only [dependent_of_height_axioms]
      congr 1
      exact Finset.prod_congr rfl fun b _ => h_loc_5629 _ _ _
    simp only [hW] at hX ⊢
    have h_loc_12195 := scaled_width_bound (N := x' * m) (L := n * κ) hC hC' h_le_83 h_loc_17468 hxm
    have h := nilpotent_generator_interval_bound (D := D) (i := i) (κ := κ) (p := monomial_parameters (8 * K + 6 * (x + 1)) x C C' β (n * m)) hB
      (by simp only [monomial_parameters, Fintype.card_fin]; rw [show C * n * κ = C * (n * κ) by ring]; exact h_loc_12195.1)
      (by simpa [monomial_parameters] using hxm)
      (by simp only [monomial_parameters, Fintype.card_fin]; rw [show C' * n * κ = C' * (n * κ) by ring]; exact h_loc_12195.2)
      (fun b v => exists_extension_matrix_data n fun r => X (v, e (b, r))) hX
    convert h using 1
    simp only [(exists_extension_matrix_data n).apply_eq_iff_eq, funext_iff]
    constructor
    · rintro ⟨h_ne_143, h13⟩ b
      exact ⟨fun r => h_ne_143 _, fun r => h13 _⟩
    · intro h
      exact ⟨e.surjective.forall.2 fun exists_integral_commutator_expansion => (h exists_integral_commutator_expansion.1).1 exists_integral_commutator_expansion.2, e.surjective.forall.2 fun exists_integral_commutator_expansion => (h exists_integral_commutator_expansion.1).2 exists_integral_commutator_expansion.2⟩

end indexed_series_transform
end
end Ari_102.PolynomialEliminationData

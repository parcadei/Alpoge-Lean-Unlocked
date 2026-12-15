module

public import P.LatticeProductComparison_M17649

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

def ProjectiveBoxChart (ch : Option Bool) (v v' : Fin 4) : Prop := ch.elim True fun b => boolean_index_action v b = boolean_index_action v' b
def weighted_complex_coordinate_condition {E : Type} (m : Option Bool → E → F) (d : Fin 4 → E → F) : Prop :=
  ∀ ch e, m ch e = 1 → ∀ v v', ProjectiveBoxChart ch v v' → d v e = d v' e

structure DerivationEmbeddingInvariance (St E PrimitiveIdempotentData Y : Type) where
  mask : St → Option Bool → E → F
  flag : St → PrimitiveIdempotentData → F
  τ : Fin 4 → St → (Y → F) → (E → F) → SignType × ℤ

namespace DerivationEmbeddingInvariance
variable {St lie_subspace_stabilizer E PrimitiveIdempotentData Y polar_bilinear_form ConvexCoordinateChart ι : Type} [Fintype E] [Fintype polar_bilinear_form] [Fintype PrimitiveIdempotentData] (S : DerivationEmbeddingInvariance St E PrimitiveIdempotentData Y)

def term (i : ℕ) (st : St) (x : Fin 4 → Y → F) : DifferentialHeightData :=
  ∑ d : Fin 4 → E → F, algebraic_independent_of_adjoin_eq_top (weighted_complex_coordinate_condition (S.mask st) d) * ∏ v, mono i (S.τ v st (x v) (d v))
def is_dependent_over_set (Q : PrimitiveIdempotentData → ℕ → Prop) (st : polar_bilinear_form → St) : Prop := ∀ k, Q k (wt fun b => S.flag (st b) k)
def exists_eventual_affine_exponent [Fintype St] (i : ℕ) (Q : PrimitiveIdempotentData → ℕ → Prop) (x : polar_bilinear_form → Fin 4 → Y → F) : DifferentialHeightData :=
  ∑ st : polar_bilinear_form → St, algebraic_independent_of_adjoin_eq_top (S.is_dependent_over_set Q st) * ∏ b, S.term i (st b) (x b)
def polar_state_value (st : polar_bilinear_form → St) (ch : Option Bool) (p : polar_bilinear_form × E) : F := S.mask (st p.1) ch p.2
def transcendence_under_algebraic_extension (i : ℕ) (v : Fin 4) (st : polar_bilinear_form → St) (x : polar_bilinear_form → Y → F) (d : polar_bilinear_form × E → F) : DifferentialHeightData :=
  ∏ b, mono i (S.τ v (st b) (x b) fun e => d (b, e))

lemma weight_polar_state_eq_sum (st : polar_bilinear_form → St) (ch) : wt (S.polar_state_value st ch) = ∑ b, wt (S.mask (st b) ch) := by
  rw [wt, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun b _ => (card_filter ..).symm

lemma polar_state_product_formula (i : ℕ) (st : polar_bilinear_form → St) (x : polar_bilinear_form → Fin 4 → Y → F) : ∏ b, S.term i (st b) (x b) =
    ∑ d : Fin 4 → polar_bilinear_form × E → F, algebraic_independent_of_adjoin_eq_top (weighted_complex_coordinate_condition (S.polar_state_value st) d) * ∏ v, S.transcendence_under_algebraic_extension i v st (x · v) (d v) := by
  simp only [term, ← sum_pi_prod_eq_prod_sum]
  refine Fintype.sum_equiv ⟨fun a v p => a p.1 v p.2, fun d b v e => d v (b, e), fun _ => rfl, fun _ => rfl⟩ _ _
    fun a => ?_
  rw [prod_mul_distrib, prod_indicator_eq_indicator_forall, prod_comm]
  refine congrArg₂ _ (indicator_congr ?_) rfl
  exact ⟨fun h ch p => h p.1 ch p.2, fun h b ch e => h ch (b, e)⟩

def exists_bounded_projection_code (enc : St → lie_subspace_stabilizer) (dec : lie_subspace_stabilizer → St) : DerivationEmbeddingInvariance lie_subspace_stabilizer E PrimitiveIdempotentData Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)

lemma linear_exponent_projection_code [Fintype St] [Fintype lie_subspace_stabilizer] {enc : St → lie_subspace_stabilizer} {dec : lie_subspace_stabilizer → St} (h : ∀ st, dec (enc st) = st) (i Q)
    (x : polar_bilinear_form → Fin 4 → Y → F) : (S.exists_bounded_projection_code enc dec).exists_eventual_affine_exponent i Q x = S.exists_eventual_affine_exponent i Q x := by
  refine (Fintype.sum_of_injective (fun st b => enc (st b)) (fun a a' e => funext fun b => ?_) _ _
    (fun c hc => ?_) fun st => ?_).symm
  · rw [← h (a b), ← h (a' b)]; exact congrArg dec (congrFun e b)
  · obtain ⟨b, hb⟩ : ∃ b, enc (dec (c b)) ≠ c b := by
      by_contra hh
      exact hc ⟨fun b => dec (c b), funext fun b => by_contra fun k => hh ⟨b, k⟩⟩
    rw [prod_eq_zero (mem_univ b), mul_zero]
    simp [term, exists_bounded_projection_code, hb, mono_zero_left]
  · simp only [is_dependent_over_set, term, exists_bounded_projection_code, h, if_true]

def theta_sign_exponent (S : DerivationEmbeddingInvariance (ConvexCoordinateChart → F) E PrimitiveIdempotentData Y) (v : Fin 4) (y : ConvexCoordinateChart ⊕ Y ⊕ E → F) : SignType × ℤ :=
  S.τ v (fun k => y (.inl k)) (fun k => y (.inr (.inl k))) fun k => y (.inr (.inr k))
structure ArithmeticScaleConditions (S : DerivationEmbeddingInvariance (ConvexCoordinateChart → F) E PrimitiveIdempotentData Y) (V : Val) (i : ℕ) : Prop where
  mask : ∀ ch, SignedNeighborSystem V i (lattice_product_comparison fun c => S.mask c ch)
  flag : SignedNeighborSystem V i (lattice_product_comparison S.flag)
  τ : ∀ v, SignedNeighborSystem V i (S.theta_sign_exponent v)

lemma exists_bounded_chart [Fintype ConvexCoordinateChart] [Fintype Y] (S : DerivationEmbeddingInvariance (ConvexCoordinateChart → F) E PrimitiveIdempotentData Y) {a R : ℕ} (h1 : card ConvexCoordinateChart + card PrimitiveIdempotentData ≤ a)
    (h2 : card ConvexCoordinateChart + (card Y + card E) ≤ a) (hR : ∀ v c x d, |(S.τ v c x d).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧ ∀ V i, V.BaseChangeCompatibility i φ → S.ArithmeticScaleConditions V i := by
  obtain ⟨φ, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_bounded_sign_labeling (M := Option Bool ⊕ Unit ⊕ Fin 4) (by simp)
    (Sum.elim (fun ch => ⟨_, lattice_product_comparison fun c => S.mask c ch⟩) (Sum.elim (fun _ => ⟨_, lattice_product_comparison S.flag⟩) fun v => ⟨_, S.theta_sign_exponent v⟩))
    (a := a) (R := R) (by
      rintro (m | m | m)
      · exact (Fintype.card_sum.trans_le (by omega) : card (ConvexCoordinateChart ⊕ E) ≤ a)
      · exact (Fintype.card_sum.trans_le h1 : card (ConvexCoordinateChart ⊕ PrimitiveIdempotentData) ≤ a)
      · exact (by simpa using h2 : card (ConvexCoordinateChart ⊕ Y ⊕ E) ≤ a)) (by
      rintro (m | m | m) y
      · exact (congrArg abs (lattice_comparison_snd_eq_zero _ y)).trans_le (by simp)
      · exact (congrArg abs (lattice_comparison_snd_eq_zero _ y)).trans_le (by simp)
      · exact hR ..)
  exact ⟨φ, shifted_commutator_sandwich_eq_zero, fun V i h => ⟨fun ch => mul_106 V i h (.inl ch), mul_106 V i h (.inr (.inl ())),
    fun v => mul_106 V i h (.inr (.inr v))⟩⟩

section h_arg_4302
variable [V : Val] {S : DerivationEmbeddingInvariance (ConvexCoordinateChart → F) E PrimitiveIdempotentData Y} {i : ℕ} [Nonempty ι] {cd : (ι → F) → polar_bilinear_form → ConvexCoordinateChart → F}

lemma residual_independence_filtration (hS : S.ArithmeticScaleConditions V i) (hc : ∀ b k, depends_on_one_coordinate (cd · b k)) (Q : PrimitiveIdempotentData → ℕ → Prop) :
    joint_weight_filtration (5000 * (card PrimitiveIdempotentData + 1) * (card polar_bilinear_form + 1)) fun x => algebraic_independent_of_adjoin_eq_top (S.is_dependent_over_set Q (cd x)) := by
  refine growth_le_of_power_bound (coordinate_functional_bound hS.flag hc (joint_weight_filtration_forall fun k : PrimitiveIdempotentData => residual_weight_bound (a := fun x b => x (.inr (b, k)))
    (fun b => depends_on_one_coordinate.exists_complex_lattice_realization _) (Q k))) ?_
  rw [Fintype.card_prod]
  nlinarith [Nat.zero_le (card polar_bilinear_form * card PrimitiveIdempotentData)]

lemma joint_filtration_of_coordinate_dependence_2 (hS : S.ArithmeticScaleConditions V i) (hc : ∀ b k, depends_on_one_coordinate (cd · b k)) (v : Fin 4) {y : (ι → F) → polar_bilinear_form → Y → F}
    (hy : ∀ b k, depends_on_one_coordinate (y · b k)) {d : (ι → F) → polar_bilinear_form × E → F} (hd : ∀ p, depends_on_one_coordinate (d · p)) :
    joint_weight_filtration (card polar_bilinear_form) fun x => S.transcendence_under_algebraic_extension i v (cd x) (y x) (d x) :=
  growth_le_of_power_bound (joint_weight_filtration_prod fun b => hS.τ v ι (fun x => Sum.elim (cd x b) (Sum.elim (y x b) fun e => d x (b, e)))
    (by rintro (k | k | k); exacts [hc _ _, hy _ _, hd _])) (by simp)

lemma polar_state_coordinate_independence (hS : S.ArithmeticScaleConditions V i) (hc : ∀ b k, depends_on_one_coordinate (cd · b k)) {d : (ι → F) → Fin 4 → polar_bilinear_form × E → F}
    (hd : ∀ v p, depends_on_one_coordinate (d · v p)) : joint_weight_filtration (3 * card polar_bilinear_form + 51 * card (polar_bilinear_form × E)) fun x => algebraic_independent_of_adjoin_eq_top (weighted_complex_coordinate_condition (S.polar_state_value (cd x)) (d x)) := by
  have := joint_weight_filtration_forall fun ch : Option Bool => coordinate_functional_bound (hS.mask ch) hc (joint_weight_filtration_forall fun p : polar_bilinear_form × E =>
    joint_weight_filtration_forall fun v : Fin 4 => joint_weight_filtration_forall fun v' : Fin 4 => joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (.inr p)) ((hd v p).exists_polynomial_lift_with_support Sum.inl)
      ((hd v' p).exists_polynomial_lift_with_support Sum.inl) fun m a b => m = 1 → ProjectiveBoxChart ch v v' → a = b)
  refine joint_weight_filtration_congr (growth_le_of_power_bound this (by simp only [Fintype.card_option, Fintype.card_bool, Fintype.card_fin]; omega))
    fun x => indicator_congr ⟨fun h ch p v v' hm => h ch p hm v v', fun h ch p hm v v' => h ch p v v' hm⟩

lemma polar_chart_card_bound [Fintype ConvexCoordinateChart] (hS : S.ArithmeticScaleConditions V i) (Q : PrimitiveIdempotentData → ℕ → Prop) {y : (ι → F) → polar_bilinear_form → Fin 4 → Y → F}
    (hy : ∀ b v k, depends_on_one_coordinate (y · b v k)) : joint_weight_filtration (card (polar_bilinear_form × ConvexCoordinateChart) + 5000 * (card PrimitiveIdempotentData + 2) * (card polar_bilinear_form + 1) + 55 * card (polar_bilinear_form × E))
      fun x => S.exists_eventual_affine_exponent i Q (y x) := by
  let A := (ι ⊕ polar_bilinear_form × ConvexCoordinateChart) ⊕ Fin 4 × polar_bilinear_form × E
  have h1 : joint_weight_filtration _ fun x : A → F => algebraic_independent_of_adjoin_eq_top (weighted_complex_coordinate_condition (S.polar_state_value fun b k => x (.inl (.inr (b, k)))) fun v p => x (.inr (v, p))) *
      ∏ v, S.transcendence_under_algebraic_extension i v (fun b k => x (.inl (.inr (b, k)))) (fun b => y (fun j => x (.inl (.inl j))) b v)
        fun p => x (.inr (v, p)) :=
    (polar_state_coordinate_independence hS (fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _).mul (joint_weight_filtration_prod fun v => joint_filtration_of_coordinate_dependence_2 hS (fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _) v
      (fun b k => (hy b v k).exists_polynomial_lift_with_support fun j => (.inl (.inl j) : A)) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
  have h2 := joint_weight_sum ((residual_independence_filtration (ι := ι ⊕ polar_bilinear_form × ConvexCoordinateChart) (cd := fun x b k => x (.inr (b, k))) hS (fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _) Q).mul
    (joint_weight_sum h1))
  refine joint_weight_filtration_congr (growth_le_of_power_bound h2 ?_) fun x => ?_
  · rw [Fintype.card_prod (Fin 4)]
    simp only [Fintype.card_fin]
    nlinarith
  · simp only [exists_eventual_affine_exponent, polar_state_product_formula, Sum.elim_inl, Sum.elim_inr]
    rw [← sum_curry_eq_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_curry_eq_sum (A := Fin 4)]
end h_arg_4302
end DerivationEmbeddingInvariance
end indexed_series_transform
end
end Ari_102.PolynomialEliminationData

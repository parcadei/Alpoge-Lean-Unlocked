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
  simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rfl

lemma polar_state_product_formula (i : ℕ) (st : polar_bilinear_form → St) (x : polar_bilinear_form → Fin 4 → Y → F) : ∏ b, S.term i (st b) (x b) =
    ∑ d : Fin 4 → polar_bilinear_form × E → F, algebraic_independent_of_adjoin_eq_top (weighted_complex_coordinate_condition (S.polar_state_value st) d) * ∏ v, S.transcendence_under_algebraic_extension i v st (x · v) (d v) := by
  let eqv : (polar_bilinear_form → Fin 4 → E → F) ≃ (Fin 4 → polar_bilinear_form × E → F) :=
    { toFun := fun D v p => D p.1 v p.2, invFun := fun d b v e => d v (b, e),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  simp only [term]
  rw [← sum_pi_prod_eq_prod_sum (X := fun _ : polar_bilinear_form => Fin 4 → E → F)
    (fun b d => algebraic_independent_of_adjoin_eq_top (weighted_complex_coordinate_condition (S.mask (st b)) d) * ∏ v, mono i (S.τ v (st b) (x b v) (d v)))]
  refine Fintype.sum_equiv eqv _ _ fun D => ?_
  rw [prod_mul_distrib, prod_indicator_eq_indicator_forall, Finset.prod_comm]
  congr 1
  exact indicator_congr ⟨fun h ch p hm v v' hl => h p.1 ch p.2 hm v v' hl, fun h b ch e hm v v' hl => h ch (b, e) hm v v' hl⟩

def exists_bounded_projection_code (enc : St → lie_subspace_stabilizer) (dec : lie_subspace_stabilizer → St) : DerivationEmbeddingInvariance lie_subspace_stabilizer E PrimitiveIdempotentData Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)

private lemma encoded_term_eq_ite {enc : St → lie_subspace_stabilizer} {dec : lie_subspace_stabilizer → St} (i : ℕ) (c : lie_subspace_stabilizer) (x : Fin 4 → Y → F) :
    (S.exists_bounded_projection_code enc dec).term i c x = if enc (dec c) = c then S.term i (dec c) x else 0 := by
  unfold term exists_bounded_projection_code
  split_ifs with h
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, mono_zero_left, Fin.prod_univ_four, mul_zero, Finset.sum_const_zero]

lemma linear_exponent_projection_code [Fintype St] [Fintype lie_subspace_stabilizer] {enc : St → lie_subspace_stabilizer} {dec : lie_subspace_stabilizer → St} (h : ∀ st, dec (enc st) = st) (i Q)
    (x : polar_bilinear_form → Fin 4 → Y → F) : (S.exists_bounded_projection_code enc dec).exists_eventual_affine_exponent i Q x = S.exists_eventual_affine_exponent i Q x := by
  have hinj : Function.Injective fun st : polar_bilinear_form → St => enc ∘ st := fun a b e =>
    funext fun b' => by simpa [h] using congrArg (fun f => dec (f b')) e
  refine (Fintype.sum_of_injective _ hinj _ _ (fun st' hst => ?_) fun st => ?_).symm
  · obtain ⟨b, hb⟩ : ∃ b, enc (dec (st' b)) ≠ st' b := by
      by_contra hc
      exact hst ⟨dec ∘ st', funext fun b => not_not.1 fun hb => hc ⟨b, hb⟩⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ b) (by simp only [encoded_term_eq_ite, hb, ↓reduceIte]), mul_zero]
  · simp only [encoded_term_eq_ite]
    simp only [is_dependent_over_set, exists_bounded_projection_code, Function.comp_apply, h, ↓reduceIte]

def theta_sign_exponent (S : DerivationEmbeddingInvariance (ConvexCoordinateChart → F) E PrimitiveIdempotentData Y) (v : Fin 4) (y : ConvexCoordinateChart ⊕ Y ⊕ E → F) : SignType × ℤ :=
  S.τ v (fun k => y (.inl k)) (fun k => y (.inr (.inl k))) fun k => y (.inr (.inr k))
structure ArithmeticScaleConditions (S : DerivationEmbeddingInvariance (ConvexCoordinateChart → F) E PrimitiveIdempotentData Y) (V : Val) (i : ℕ) : Prop where
  mask : ∀ ch, SignedNeighborSystem V i (lattice_product_comparison fun c => S.mask c ch)
  flag : SignedNeighborSystem V i (lattice_product_comparison S.flag)
  τ : ∀ v, SignedNeighborSystem V i (S.theta_sign_exponent v)

lemma exists_bounded_chart [Fintype ConvexCoordinateChart] [Fintype Y] (S : DerivationEmbeddingInvariance (ConvexCoordinateChart → F) E PrimitiveIdempotentData Y) {a R : ℕ} (h1 : card ConvexCoordinateChart + card PrimitiveIdempotentData ≤ a)
    (h2 : card ConvexCoordinateChart + (card Y + card E) ≤ a) (hR : ∀ v c x d, |(S.τ v c x d).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧ ∀ V i, V.BaseChangeCompatibility i φ → S.ArithmeticScaleConditions V i := by
  let T : Option Bool ⊕ Unit ⊕ Fin 4 → SignOrderData :=
    Sum.elim (fun ch => { κ := ConvexCoordinateChart ⊕ E, ψ := lattice_product_comparison fun c => S.mask c ch })
      (Sum.elim (fun _ => { κ := ConvexCoordinateChart ⊕ PrimitiveIdempotentData, ψ := lattice_product_comparison S.flag }) fun v => { κ := ConvexCoordinateChart ⊕ Y ⊕ E, ψ := S.theta_sign_exponent v })
  have ha : ∀ m, card (T m).κ ≤ a := by
    rintro (ch | _ | v)
    · show card (ConvexCoordinateChart ⊕ E) ≤ a
      rw [Fintype.card_sum]
      omega
    · show card (ConvexCoordinateChart ⊕ PrimitiveIdempotentData) ≤ a
      rw [Fintype.card_sum]
      omega
    · show card (ConvexCoordinateChart ⊕ Y ⊕ E) ≤ a
      simp only [Fintype.card_sum]
      omega
  have hR' : ∀ m y, |((T m).ψ y).2| ≤ R := by
    rintro (ch | _ | v) y
    · have h0 : ((T (.inl ch)).ψ y).2 = 0 := lattice_comparison_snd_eq_zero _ y
      rw [h0, abs_zero]
      exact Nat.cast_nonneg R
    · have h0 : ((T (.inr (.inl ()))).ψ y).2 = 0 := lattice_comparison_snd_eq_zero _ y
      rw [h0, abs_zero]
      exact Nat.cast_nonneg R
    · exact hR _ _ _ _
  obtain ⟨φ, hφ, hc⟩ := exists_bounded_sign_labeling (by simp) T ha hR'
  exact ⟨φ, hφ, fun V i hV => ⟨fun ch => hc V i hV (.inl ch), hc V i hV (.inr (.inl ())), fun v => hc V i hV (.inr (.inr v))⟩⟩

section h_arg_4302
variable [V : Val] {S : DerivationEmbeddingInvariance (ConvexCoordinateChart → F) E PrimitiveIdempotentData Y} {i : ℕ} [Nonempty ι] {cd : (ι → F) → polar_bilinear_form → ConvexCoordinateChart → F}

lemma residual_independence_filtration (hS : S.ArithmeticScaleConditions V i) (hc : ∀ b k, depends_on_one_coordinate (cd · b k)) (Q : PrimitiveIdempotentData → ℕ → Prop) :
    joint_weight_filtration (5000 * (card PrimitiveIdempotentData + 1) * (card polar_bilinear_form + 1)) fun x => algebraic_independent_of_adjoin_eq_top (S.is_dependent_over_set Q (cd x)) := by
  refine growth_le_of_power_bound (joint_weight_filtration_congr (coordinate_functional_bound (s := card PrimitiveIdempotentData * (4000 * (card polar_bilinear_form + 1))) hS.flag hc
    (joint_weight_filtration_forall fun k => residual_weight_bound (a := fun z b => z (.inr (b, k))) (fun b => depends_on_one_coordinate.exists_complex_lattice_realization _) (Q k))) fun x => rfl) ?_
  simp only [Fintype.card_prod]
  nlinarith

lemma joint_filtration_of_coordinate_dependence_2 (hS : S.ArithmeticScaleConditions V i) (hc : ∀ b k, depends_on_one_coordinate (cd · b k)) (v : Fin 4) {y : (ι → F) → polar_bilinear_form → Y → F}
    (hy : ∀ b k, depends_on_one_coordinate (y · b k)) {d : (ι → F) → polar_bilinear_form × E → F} (hd : ∀ p, depends_on_one_coordinate (d · p)) :
    joint_weight_filtration (card polar_bilinear_form) fun x => S.transcendence_under_algebraic_extension i v (cd x) (y x) (d x) := by
  refine growth_le_of_power_bound (joint_weight_filtration_congr (joint_weight_filtration_prod fun b => hS.τ v _
    (g := fun x => Sum.elim (cd x b) (Sum.elim (y x b) fun e => d x (b, e)))
    (by rintro (k | k | k) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> first | exact hc b k | exact hy b k | exact hd (b, k)))
    fun x => rfl) (by simp)

lemma polar_state_coordinate_independence (hS : S.ArithmeticScaleConditions V i) (hc : ∀ b k, depends_on_one_coordinate (cd · b k)) {d : (ι → F) → Fin 4 → polar_bilinear_form × E → F}
    (hd : ∀ v p, depends_on_one_coordinate (d · v p)) : joint_weight_filtration (3 * card polar_bilinear_form + 51 * card (polar_bilinear_form × E)) fun x => algebraic_independent_of_adjoin_eq_top (weighted_complex_coordinate_condition (S.polar_state_value (cd x)) (d x)) := by
  have H : ∀ ch : Option Bool, joint_weight_filtration (card (polar_bilinear_form × E) + (card polar_bilinear_form + card (polar_bilinear_form × E) * (4 * (4 * 1)))) fun x =>
      algebraic_independent_of_adjoin_eq_top (∀ (p : polar_bilinear_form × E) (v v' : Fin 4), S.mask (cd x p.1) ch p.2 = 1 → ProjectiveBoxChart ch v v' → d x v p = d x v' p) :=
    fun ch => coordinate_functional_bound (hS.mask ch) hc (joint_weight_filtration_forall fun p => joint_weight_filtration_forall fun v => joint_weight_filtration_forall fun v' =>
      joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr p)) ((hd v p).exists_polynomial_lift_with_support Sum.inl) ((hd v' p).exists_polynomial_lift_with_support Sum.inl)
        fun a b c => a = 1 → ProjectiveBoxChart ch v v' → b = c)
  refine growth_le_of_power_bound (joint_weight_filtration_congr (joint_weight_filtration_forall H) fun x => indicator_congr ?_) ?_
  · exact ⟨fun h ch p v v' hm hl => h ch p hm v v' hl, fun h ch p hm v v' hl => h ch p v v' hm hl⟩
  · simp only [Fintype.card_option, Fintype.card_bool]
    omega

lemma polar_chart_card_bound [Fintype ConvexCoordinateChart] (hS : S.ArithmeticScaleConditions V i) (Q : PrimitiveIdempotentData → ℕ → Prop) {y : (ι → F) → polar_bilinear_form → Fin 4 → Y → F}
    (hy : ∀ b v k, depends_on_one_coordinate (y · b v k)) : joint_weight_filtration (card (polar_bilinear_form × ConvexCoordinateChart) + 5000 * (card PrimitiveIdempotentData + 2) * (card polar_bilinear_form + 1) + 55 * card (polar_bilinear_form × E))
      fun x => S.exists_eventual_affine_exponent i Q (y x) := by
  have inner := (polar_state_coordinate_independence hS (cd := fun (z : (ι ⊕ polar_bilinear_form × ConvexCoordinateChart) ⊕ Fin 4 × polar_bilinear_form × E → F) b k => z (.inl (.inr (b, k))))
    (fun b k => depends_on_one_coordinate.exists_complex_lattice_realization _) (d := fun z v p => z (.inr (v, p))) fun v p => depends_on_one_coordinate.exists_complex_lattice_realization _).mul
    (joint_weight_filtration_prod fun v => joint_filtration_of_coordinate_dependence_2 hS (fun b k => depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inl (Sum.inr (b, k)))) v
      (y := fun z b k => y (fun j => z (.inl (.inl j))) b v k) (fun b k => (hy b v k).exists_polynomial_lift_with_support _)
      (d := fun z p => z (.inr (v, p))) fun p => depends_on_one_coordinate.exists_complex_lattice_realization _)
  have top := joint_weight_sum ((residual_independence_filtration hS (cd := fun (z : ι ⊕ polar_bilinear_form × ConvexCoordinateChart → F) b k => z (.inr (b, k))) (fun b k => depends_on_one_coordinate.exists_complex_lattice_realization _) Q).mul
    (joint_weight_sum inner))
  refine growth_le_of_power_bound (joint_weight_filtration_congr top fun x => ?_) ?_
  · simp only [exists_eventual_affine_exponent, polar_state_product_formula]
    refine (Fintype.sum_equiv (Equiv.curry polar_bilinear_form ConvexCoordinateChart F) _ _ fun u => ?_).symm
    congr 1
    exact Fintype.sum_equiv (Equiv.curry (Fin 4) (polar_bilinear_form × E) F) _ _ fun u => rfl
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
end h_arg_4302
end DerivationEmbeddingInvariance
end indexed_series_transform
end
end Ari_102.PolynomialEliminationData

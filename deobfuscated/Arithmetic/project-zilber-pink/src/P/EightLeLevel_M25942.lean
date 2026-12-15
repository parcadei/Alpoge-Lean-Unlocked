module

public import P.OneLeValuationOfIntegralRatios_M06566
import P.TransformSubmoduleBot_M50951
import P.ValLeVal_M50206

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

private theorem val_inf_le_add_of_compl {L : Type*} [CompleteValuedLattice L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (int_109 : Z ≤ Y ⊔ V' ⊔ T) :
    val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have h_le_924 : V ⊓ (Y ⊔ V') ≤ Y :=
    (inf_le_inf_left V (sup_le (hY.le.trans (sup_le_sup_left inf_le_right _))
      le_sup_right)).trans (by
      rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, inf_comm V', hV.inf_eq_bot, sup_bot_eq]
      exact inf_le_left)
  have e₁ := Con_101.sym_101 (E ⊓ (Y ⊔ V' ⊔ T)) (Y ⊔ V')
  rw [inf_assoc, inf_eq_right.2 (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)] at e₁
  linarith [Con_101.sym_101 (Y ⊔ V') T, CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one ((Y ⊔ V') ⊓ T),
    Con_101.val_mono (inf_le_inf_left E int_109),
    Con_101.val_mono (le_inf inf_le_left ((inf_le_inf_right _ hE).trans h_le_924) : E ⊓ (Y ⊔ V') ≤ E ⊓ Y),
    Con_101.val_mono (sup_le inf_le_right le_sup_left : E ⊓ (Y ⊔ V' ⊔ T) ⊔ (Y ⊔ V') ≤ Y ⊔ V' ⊔ T)]
section h_arg_3501
variable {K : Type} [Field K] {M : Fin_101.{0} K}

private theorem eval_subspace_eq {g : M.toint_102.admissible_endomorphisms} {f : Polynomial K} (hf : f.coeff 0 = 1)
    {n : ℕ} {A : M.Sub Unit} (hA : A ≤ Sub.transform_submodule_2 (g ^ n) ⊥) :
    eta_100 (A.transform_submodule (Polynomial.aeval g f) : M.Sub Unit) = eta_100 A := by
  obtain ⟨Q, H, hp⟩ := ((Polynomial.irreducible_X (R := K)).coprime_iff_not_dvd.2
    (by rw [Polynomial.X_dvd_iff, hf]; exact one_ne_zero)).pow_left (m := n)
  have e := congrArg (Polynomial.aeval g) hp
  simp only [map_add, map_mul, map_one, Polynomial.aeval_X_pow] at e
  refine le_antisymm (Fin_101.bounded_ratio_of_endomorphism _ _)
    ((ratio_multiplier_mono ?_).trans (Fin_101.bounded_ratio_of_endomorphism (Polynomial.aeval g H) _))
  rw [← Sub.transform_submodule_mul]
  nth_rw 1 [← Sub.transform_submodule_one A, ← e]
  refine (Sub.transform_add_le_sup _ _ A).trans (sup_le ?_ le_rfl)
  rw [Sub.transform_submodule_mul]
  exact ((Sub.transform_submodule_mono _ ((Sub.transform_submodule_galois_connection _).l_le hA)).trans (Sub.transform_submodule_bot _).le).trans bot_le
private theorem transform_aeval_le {g : M.toint_102.admissible_endomorphisms} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.transform_submodule_2 (g ^ n) ⊥) (h : ∀ i ≤ n, A.transform_submodule (g ^ i) ≤ B) :
    A.transform_submodule (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.transform_sum_le fun i _ => (Sub.transform_smul_le _ _ _).trans ?_
  rcases le_or_gt i n with hi | hi
  · exact h i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  rw [add_comm, pow_add, Sub.transform_submodule_mul]
  exact (Sub.transform_submodule_mono _ ((Sub.transform_submodule_galois_connection _).l_le hA)).trans ((Sub.transform_submodule_bot _).trans_le bot_le)
end h_arg_3501

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace LocalMatrixApproximation
variable (S : LocalMatrixApproximation dep)

private theorem bounded_range_lt_succ : (S.bounded_range_condition : ℝ) < S.P.N + 1 := by
  exact Nat.ceil_lt_add_one S.period_index_pos.le
private theorem eight_le_level : 8 ≤ S.P.N := by
  have := S.eight_le_delta
  rw [S.ok.discriminant_eq] at this
  nlinarith [S.ok.epsilon_le_one_div_hundred, S.period_index_pos,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep))]
private theorem measurable_set_bounded_coordinates (c : ℝ) :
    MeasurableSet (S.P.BoundedProductRing ∩ {ω | ∀ β' : PolynomialElimination_2.RelationTerm dep, S.P.y ω β' ≤ c}) := by
  refine S.P.measurable_set_bounded_product_ring.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le ((measurable_pi_apply β).comp S.P.measurable_coordinates) measurable_const
private theorem second_coordinate_bounds {ω : Ari_100 (PolynomialElimination_2.RelationTerm dep)} (h : ω ∈ S.P.BoundedProductRing)
    (β : PolynomialElimination_2.RelationTerm dep) : 0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have := (h.1 β).2
  unfold elliptic_quotient_parameter at this
  exact ⟨(h.2 β).1, by unfold HomogeneousEliminationData.y; linarith⟩
private theorem single_coordinate_error_bound (β : PolynomialElimination_2.RelationTerm dep) :
    eta_100 (S.X.C.cell (S.P.BoundedProductRing ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.bounded_range_condition + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.bounded_range_condition)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep))) := by
  have hN := S.eight_le_level
  have hn := S.bounded_range_lt_succ
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.bounded_range_condition - 2) _ S.P.s (S.measurable_set_bounded_coordinates _) S.ok.scalar_nonneg
    fun ω h => ?_).trans ?_
  · obtain ⟨hR, hy⟩ := h
    have hx := S.second_coordinate_bounds hR β
    have hk : (1 : ℝ) ≤ transform_germ_unique dep β + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have e : (transform_germ_unique dep β * (ω β).1 + (ω β).2 : ℝ) / (transform_germ_unique dep β + 1) +
        (S.P.A + S.P.Δ) / (transform_germ_unique dep β + 1) = (ω β).1 + ((ω β).2 + S.P.y ω β) / (transform_germ_unique dep β + 1) := by
      unfold HomogeneousEliminationData.y
      field_simp
      ring
    have := div_le_self (a := (ω β).2 + S.P.y ω β) (by linarith) hk
    have h_loc_14963 : S.P.y ω β = S.P.A + S.P.Δ - (ω β).1 := rfl
    exact ⟨by linarith [hy β], by linarith [hy β, S.ok.field_tower_derivation_property_of_uniformity β]⟩
  have hf := (abs_le.1 (S.ok.measurable_box_condition (Set.Icc 0 fun _ => 3 * S.P.N) measurableSet_Icc fun x hx β =>
    ⟨hx.1 β, (hx.2 β).trans (by linarith : 3 * S.P.N ≤ 4 * S.P.N)⟩)).2
  rw [measureReal_def (μ := volume), Real.volume_Icc_pi_toReal fun _ => by simp; linarith] at hf
  simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ] at hf
  rw [S.X.law]
  refine (mul_le_mul_of_nonneg_left
    (measureReal_mono (s₂ := S.P.arithmetic_families_of_functions (Set.Icc 0 fun _ => 3 * S.P.N)) fun ω h =>
      ⟨h.1.1, fun β => (S.second_coordinate_bounds h.1 β).1, fun β => show (ω β).2 ≤ 3 * S.P.N by
        linarith [(S.second_coordinate_bounds h.1 β).2, h.2 β]⟩) (Real.exp_pos _).le).trans ?_
  have hε : 10 * (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * S.P.ε ≤ 1 := by
    nlinarith [S.ok.epsilon_le_one_div_hundred, S.ok.ε_pos]
  nlinarith [mul_le_mul_of_nonneg_right hε (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _ :
    0 ≤ (3 * S.P.N) ^ Fintype.card (PolynomialElimination_2.RelationTerm dep))), S.ok.r_pos, S.ok.small,
    Real.exp_pos (-S.P.s ^ 2 / (4 * S.κ))]
theorem relation_coordinate_estimate (β : PolynomialElimination_2.RelationTerm dep) :
    eta_100 (S.m.lift (S.X.C.cell (S.P.BoundedProductRing ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.bounded_range_condition + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.bounded_range_condition))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep)) := by
  have hE := S.measurable_set_bounded_coordinates (2 * S.bounded_range_condition + 2)
  have hT : MeasurableSet {ω : Ari_100 (PolynomialElimination_2.RelationTerm dep) | ∃ β', S.P.R ≤ (ω β').2} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β' => measurableSet_le measurable_const (by fun_prop)
  have hG : MeasurableSet
      (Set.univ.pi fun _ : PolynomialElimination_2.RelationTerm dep => Set.Ico S.P.A (S.P.A + S.P.Δ)) :=
    .univ_pi fun _ => measurableSet_Ico
  have hV := measurable_quotient_parameter hG
  have hD := (S.P.measurable_set_arithmetic_family (B := PolynomialElimination_2.RelationTerm dep)).diff S.P.measurable_set_bounded_product_ring
  have h_le_7173 : S.X.C.cell _ ≤ S.X.M S.P := S.X.C.cell_mono_of_ae_le hE S.P.measurable_set_arithmetic_family
    (HasSubset.Subset.eventuallyLE fun ω h β' => ⟨(h.1.1 β').1, (h.1.2 β').1⟩)
  have hK : S.X.matrix_submodule S.P ≤ S.X.M S.P :=
    S.X.C.cell_mono_of_ae_le hD S.P.measurable_set_arithmetic_family Set.sdiff_subset.eventuallyLE
  rw [← S.m.lift_inf_sup (S.X.C.cell _), inf_eq_left.2 h_le_7173, ← S.m.lift_inf_sup (S.X.Y _ _ _ _),
    ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.multiplier_le_cubic _).trans ?_
  rw [inf_eq_left.2 (inf_le_left.trans (sup_le h_le_7173 hK)),
    inf_eq_right.2 (le_inf le_sup_right le_sup_right), sup_comm (S.X.C.cell _),
    sup_inf_assoc_of_le _ le_sup_right, sub_add_eq_add_sub, sub_le_iff_le_add]
  refine (add_le_add ((sup_bound_le_add _ _).trans (add_le_add le_rfl ((val_inf_le_add_of_compl
    (S.X.C.cell_compl hV) (S.X.step_split_measurable_cell β _ _ hG)
    (S.X.C.cell_mono_of_ae_le hE hV (HasSubset.Subset.eventuallyLE fun ω h β' _ => h.1.1 β'))
    (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
      ((S.X.C.cell_mono_of_ae_le hD (hV.compl.union hT) (HasSubset.Subset.eventuallyLE fun ω ⟨hM, hg⟩ =>
        (em _).elim Or.inr fun hR => Or.inl fun wed_100 => hg ⟨fun β' => wed_100 β' (Set.mem_univ _),
          fun β' => ⟨(hM β').2, not_le.1 fun h => hR ⟨β', h⟩⟩⟩)).trans
      ((S.X.C.cell_union _ _ hV.compl hT).trans_le
        (sup_le (le_sup_right.trans le_sup_left) le_sup_right))))).trans
    (add_le_add (S.single_coordinate_error_bound β)
      ((S.X.C.val_cell _ hT).trans_le (S.X.law ▸ S.ok.tail)))))) le_rfl).trans ?_
  linarith [mul_nonneg (sq_nonneg S.P.ε) (mul_pos S.ok.r_pos
    (pow_pos (by linarith [S.eight_le_delta] : (0 : ℝ) < S.P.Δ) (Fintype.card (PolynomialElimination_2.RelationTerm dep)))).le]

private theorem transform_generated_submodule_le (β : PolynomialElimination_2.RelationTerm dep) (i : ℕ)
    {H H' : Set (PolynomialElimination_2.RelationTerm dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.bounded_complexity_of_uniform_implication d' β = S.bounded_complexity_of_uniform_implication d β + i → (∀ β' ≠ β, S.bounded_complexity_of_uniform_implication d' β' = S.bounded_complexity_of_uniform_implication d β') → d' ∈ H') :
    (S.m.a.G.fg_adjoin_and_is_transcendence_basis H).transform_submodule (S.ScaleDominates β ^ i) ≤ S.m.a.G.fg_adjoin_and_is_transcendence_basis H' := by
  have hm := S.monomial_translated_frame (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [LocalMatrixApproximation.ScaleDominates, ← pow_mul, ← map_pow, MvPolynomial.X_pow_eq_monomial]
  refine (S.m.a.G.map_adjoin_le_adjoin_image
    (φ := fun d => d + S.p ^ S.exists_continuous_polynomial_divided_difference • ⇑(Finsupp.single β (S.p ^ β.1.2 * i)))
    (fun d => by rw [mul_assoc, hm d, ← mul_assoc, S.m.a.G.idem]) H).trans (S.m.a.G.span_mono_of_nonzero_mem ?_)
  rintro _ ⟨d, hd, rfl⟩ -
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.exists_continuous_polynomial_divided_difference + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  refine h d hd _ ?_ fun β' hb => ?_
  · simp only [LocalMatrixApproximation.bounded_complexity_of_uniform_implication, prime_power_bound_condition.bounded_complexity_of_uniform_implication, transform_germ_unique, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same]
    rw [Nat.cast_add, add_div, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ← mul_assoc, ← pow_add, mul_div_cancel_left₀ _ hp.ne']
  · simp [LocalMatrixApproximation.bounded_complexity_of_uniform_implication, prime_power_bound_condition.bounded_complexity_of_uniform_implication, Finsupp.single_apply, Ne.symm hb]
private theorem cell_measure_le_enlarged_box : S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | ∀ β', S.bounded_complexity_of_uniform_implication d β' ≤ 2 * S.bounded_range_condition} ≤
    S.m.lift (S.X.C.cell (S.P.BoundedProductRing ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.bounded_range_condition + 2})) := by
  refine S.m.a.G.functional_sub_le_of_replacement fun d hd => (S.m.singleton_le_lift_cell d).trans (S.m.mono (S.X.C.cell_mono_of_ae_le ?_
    (S.measurable_set_bounded_coordinates _) (HasSubset.Subset.eventuallyLE fun ω ⟨h, hy⟩ =>
      ⟨h, fun β' => by linarith [(abs_le.1 (hy β')).2, hd β']⟩)))
  refine S.P.measurable_set_bounded_product_ring.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β => measurableSet_le
    ((((measurable_pi_apply β).comp S.P.measurable_coordinates).sub_const _).abs) measurable_const
private theorem local_square_error_estimate (β : PolynomialElimination_2.RelationTerm dep) {J : S.m.N.toint_102.admissible_endomorphisms}
    (blo_104 : J ∈ PolynomialElimination_2.local_sq_error_cutoff_estimate S.p (preserves_product_and_polynomial S.p) (dep := PolynomialElimination_2.relation_term_degree dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.exists_continuous_polynomial_divided_difference + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | S.bounded_complexity_of_uniform_implication d β ≤ S.bounded_range_condition}).transform_submodule
      (complex_coordinate_components S.m.a.T (PolynomialElimination_2.integer_witt_lift S.p (preserves_product_and_polynomial S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0
        (S.P.A + S.P.Δ - 5 - S.bounded_range_condition)) := by
  have hc : exists_bounded_eliminant_of_invariant_family {β} = (Pi.single β 1 : PolynomialElimination_2.RelationTerm dep → ℝ≥0) := by
    ext β'
    by_cases h : β' = β <;> simp [exists_bounded_eliminant_of_invariant_family, Pi.single_apply, h]
  rw [Sub.transform_submodule_mul, ← hc]
  refine (Sub.transform_submodule_mono _ (S.mem_local_error_cutoff blo_104 _)).trans (S.m.a.G.transform_le_of_singletons fun d hd => ?_)
  obtain ⟨d', hd', w, ⟨hw, -⟩, rfl⟩ := hd
  refine S.m.move _ {β} _ _ ?_
  simp only [Finset.sum_singleton, Set.mem_ofPred_eq, LocalMatrixApproximation.bounded_complexity_of_uniform_implication, prime_power_bound_condition.bounded_complexity_of_uniform_implication, transform_germ_unique, Pi.add_apply,
    Nat.cast_add, add_div] at hd' ⊢
  linarith [(div_le_iff₀ (pow_pos (Nat.cast_pos.2 S.hp.out.pos) (S.exists_continuous_polynomial_divided_difference + β.1.2))).2
    (by exact_mod_cast hw : (w β : ℝ) ≤ 2 * _)]
theorem bounded_coordinate_exceptional_measure (β : PolynomialElimination_2.RelationTerm dep) :
    eta_100 (Sub.transform_submodule_2 (S.ScaleDominates β ^ S.bounded_range_condition) ⊥ ⊓
      S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | S.bounded_complexity_of_uniform_implication d β ≤ S.bounded_range_condition ∧ ∀ β', S.bounded_complexity_of_uniform_implication d β' ≤ 2 * S.bounded_range_condition}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep)) := by
  obtain ⟨J, blo_104, f, hf, e⟩ := S.h.lift.top β
  rw [← eval_subspace_eq hf inf_le_left]
  refine le_trans (ratio_multiplier_mono (le_inf (transform_aeval_le f inf_le_left fun i hi =>
    ((Sub.transform_submodule_mono _ inf_le_right).trans (S.transform_generated_submodule_le β i
      (H' := {d | ∀ β', S.bounded_complexity_of_uniform_implication d β' ≤ 2 * S.bounded_range_condition}) fun d hd d' e₁ e₂ β' => ?_)).trans S.cell_measure_le_enlarged_box)
    ?_)) (S.relation_coordinate_estimate β)
  · by_cases hb : β' = β
    · subst hb
      linarith [hd.1, (Nat.cast_le.2 hi : (i : ℝ) ≤ S.bounded_range_condition)]
    · exact (e₂ β' hb).trans_le (hd.2 β')
  · erw [← e]
    exact (Sub.transform_submodule_mono _ (inf_le_right.trans (S.m.a.G.span_mono_of_nonzero_mem fun d hd _ => hd.1))).trans
      (S.local_square_error_estimate β blo_104)
private theorem exists_uniformly_bounded_coordinates (T : Finset (PolynomialElimination_2.RelationTerm dep)) :
    eta_100 (Sub.transform_submodule_2 (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.bounded_range_condition))) ⊥ ⊓
      S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | (∀ β ∈ T, S.bounded_complexity_of_uniform_implication d β ≤ S.bounded_range_condition) ∧ ∀ β, S.bounded_complexity_of_uniform_implication d β ≤ 2 * S.bounded_range_condition}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep))) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, map_one, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact (ratio_multiplier_mono ((Sub.transform_submodule_one _).symm.trans_le ((Sub.transform_submodule_galois_connection 1).l_le inf_le_left))).trans
      bottom_weight_eq_zero.le
  | insert β T hβ ih =>
    rw [Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul, submodule_measure_eq_image_add_kernel (S.ScaleDominates β ^ S.bounded_range_condition)]
    refine add_le_add (ih.trans' (ratio_multiplier_mono (le_inf ((Sub.transform_submodule_galois_connection _).le_u ?_)
      ((Sub.transform_submodule_mono _ inf_le_right).trans
        (S.transform_generated_submodule_le β S.bounded_range_condition fun d hd d' e₁ e₂ => ⟨fun β' hb' => ?_, fun β' => ?_⟩)))))
      ((S.bounded_coordinate_exceptional_measure β).trans' (ratio_multiplier_mono (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.span_mono_of_nonzero_mem fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))))))
    · rw [← Sub.transform_submodule_mul, LocalMatrixApproximation.ScaleDominates, ← pow_mul, ← map_pow, ← map_mul,
        ← mul_comm (MvPolynomial.X β ^ _),
        ← Finset.prod_insert (f := fun β' => MvPolynomial.X β' ^ (S.p ^ β'.1.2 * S.bounded_range_condition)) hβ]
      exact (Sub.transform_submodule_galois_connection _).l_le inf_le_left
    · rw [e₂ β' (ne_of_mem_of_not_mem hb' hβ)]
      exact hd.1 β' (Finset.mem_insert_of_mem hb')
    · by_cases hb : β' = β
      · subst hb
        linarith [hd.1 β' (Finset.mem_insert_self _ _)]
      · exact (e₂ β' hb).trans_le (hd.2 β')
theorem kernel : eta_100 (S.local_bound_matrix_image ⊓ S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | ∀ β, S.bounded_complexity_of_uniform_implication d β ≤ S.bounded_range_condition}) ≤
    5 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε ^ 2 *
      (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep)) := by
  refine le_trans ?_ ((S.exists_uniformly_bounded_coordinates Finset.univ).trans_eq (by rw [Finset.card_univ]; ring))
  exact ratio_multiplier_mono (inf_le_inf_left _ (S.m.a.G.span_mono_of_nonzero_mem fun d hd _ =>
    ⟨fun β _ => hd β, fun β => by linarith [hd β, (Nat.cast_nonneg S.bounded_range_condition : (0 : ℝ) ≤ S.bounded_range_condition)]⟩))
end LocalMatrixApproximation

end Ari_102.Pri_101.prime_power_bound_condition

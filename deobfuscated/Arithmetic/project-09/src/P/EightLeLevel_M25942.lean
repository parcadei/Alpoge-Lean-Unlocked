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
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (int_109 : Z ≤ Y ⊔ V' ⊔ T) : val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' := sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := Con_101.val_mono (inf_le_inf_left E int_109)
  have h₂ := Con_101.inf_val_sub_le E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := Con_101.sym_101 (Y ⊔ V') T
  have h₄ := CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    Con_101.val_mono (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith

section h_arg_3501
variable {K : Type} [Field K] {M : Fin_101.{0} K}

private theorem eval_subspace_eq {g : M.toint_102.admissible_endomorphisms} {f : Polynomial K} (hf : f.coeff 0 = 1) {n : ℕ} {A : M.Sub Unit}
    (hA : A ≤ Sub.transform_submodule_2 (g ^ n) ⊥) : eta_100 (A.transform_submodule (Polynomial.aeval g f) : M.Sub Unit) = eta_100 A := by
  have eventually_distance_bound_of_rationality : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have h := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at h
    linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := eventually_distance_bound_of_rationality.pow_right (n := n)
  have one : Polynomial.aeval g a * Polynomial.aeval g f + Polynomial.aeval g b * g ^ n = 1 := by
    simpa using congrArg (Polynomial.aeval g) hab
  have bot : A ⊓ Sub.transform_submodule_2 (Polynomial.aeval g f) ⊥ = ⊥ := by
    refine le_bot_iff.1 ((Sub.transform_submodule_one _).ge.trans ?_)
    rw [← one]
    refine (Sub.transform_add_le_sup _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.transform_submodule_mul] <;>
      refine (Sub.transform_submodule_mono _ ((Sub.transform_submodule_galois_connection _).l_le ?_)).trans (Sub.transform_submodule_bot _).le
    exacts [inf_le_right, inf_le_left.trans hA]
  rw [submodule_measure_eq_image_add_kernel (Polynomial.aeval g f) A, bot, bottom_weight_eq_zero, add_zero]

private theorem transform_aeval_le {g : M.toint_102.admissible_endomorphisms} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.transform_submodule_2 (g ^ n) ⊥) (h : ∀ i ≤ n, A.transform_submodule (g ^ i) ≤ B) : A.transform_submodule (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.transform_sum_le fun i _ => (Sub.transform_smul_le _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.transform_submodule_mul]
    exact ((Sub.transform_submodule_mono _ ((Sub.transform_submodule_galois_connection _).l_le hA)).trans (Sub.transform_submodule_bot _).le).trans bot_le
end h_arg_3501

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace LocalMatrixApproximation
variable (S : LocalMatrixApproximation dep)

private theorem bounded_range_lt_succ : (S.bounded_range_condition : ℝ) < S.P.N + 1 := Nat.ceil_lt_add_one S.period_index_pos.le

private theorem eight_le_level : 8 ≤ S.P.N := by
  have h₁ := S.eight_le_delta
  have h₂ := S.ok.epsilon_le_one_div_hundred
  have h₃ := S.ok.ε_pos
  have h₄ : (0 : ℝ) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε := by positivity
  rw [S.ok.discriminant_eq] at h₁
  nlinarith [S.period_index_pos]

private theorem measurable_set_bounded_coordinates (c : ℝ) :
    MeasurableSet (S.P.BoundedProductRing ∩ {ω | ∀ β' : PolynomialElimination_2.RelationTerm dep, S.P.y ω β' ≤ c}) := by
  have := S.P.measurable_coordinates (B := PolynomialElimination_2.RelationTerm dep)
  refine S.P.measurable_set_bounded_product_ring.inter ?_
  measurability

private theorem second_coordinate_bounds {ω : Ari_100 (PolynomialElimination_2.RelationTerm dep)} (h : ω ∈ S.P.BoundedProductRing) (β : PolynomialElimination_2.RelationTerm dep) :
    0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have h₁ := (h.1 β).2
  simp only [elliptic_quotient_parameter] at h₁
  exact ⟨(h.2 β).1, by simp only [HomogeneousEliminationData.y]; linarith⟩

private theorem measure_bounded_product_inter_le : (admissible_polynomial_family_estimate (transform_germ_unique dep) S.κ).real (S.P.BoundedProductRing ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.bounded_range_condition + 2}) ≤
    2 * (S.P.r * (3 * S.P.N) ^ Fintype.card (PolynomialElimination_2.RelationTerm dep)) := by
  have hN := S.eight_le_level
  have h_le_7275 := S.bounded_range_lt_succ
  let G : Set (PolynomialElimination_2.RelationTerm dep → ℝ) := Set.Icc 0 fun _ => 3 * S.P.N
  have sub : S.P.BoundedProductRing ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.bounded_range_condition + 2} ⊆ S.P.arithmetic_families_of_functions G := fun ω h =>
    ⟨h.1.1, fun β => (S.second_coordinate_bounds h.1 β).1, fun β => by linarith [(S.second_coordinate_bounds h.1 β).2, h.2 β]⟩
  have compact_chart_density_gluing : volume.real G = (3 * S.P.N) ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal fun _ => by simp only [Pi.zero_apply]; linarith]
    simp
  have flat := S.ok.measurable_box_condition G measurableSet_Icc fun x hx β => ⟨hx.1 β, by linarith [hx.2 β]⟩
  rw [compact_chart_density_gluing] at flat
  have pos : 0 ≤ S.P.r * (3 * S.P.N) ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) := by have := S.ok.r_pos; positivity
  have small : 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε ≤ 1 := by nlinarith [S.ok.epsilon_le_one_div_hundred, S.ok.ε_pos]
  refine (measureReal_mono sub).trans ?_
  nlinarith [(abs_le.1 flat).2, mul_le_mul_of_nonneg_right small pos]

private theorem single_coordinate_error_bound (β : PolynomialElimination_2.RelationTerm dep) :
    eta_100 (S.X.C.cell (S.P.BoundedProductRing ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.bounded_range_condition + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.bounded_range_condition)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep))) := by
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.bounded_range_condition - 2) _ S.P.s (S.measurable_set_bounded_coordinates _) S.ok.scalar_nonneg
    fun ω h => ⟨?_, ?_⟩).trans ?_
  · have := h.2 β
    simp only [HomogeneousEliminationData.y] at this
    linarith
  · obtain ⟨h₀, h₁⟩ := S.second_coordinate_bounds h.1 β
    have field_tower_derivation_property_of_uniformity := S.ok.field_tower_derivation_property_of_uniformity β
    simp only [HomogeneousEliminationData.y] at h₁
    have hj : (0 : ℝ) < (transform_germ_unique dep β : ℝ) + 1 := by positivity
    have key : (ω β).1 + (transform_germ_unique dep β * (ω β).1 + (ω β).2) / (transform_germ_unique dep β + 1) + (S.P.A + S.P.Δ) / (transform_germ_unique dep β + 1) ≤
        2 * (S.P.A + S.P.Δ) := by
      rw [add_assoc, ← add_div, ← le_sub_iff_add_le', div_le_iff₀ hj]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (transform_germ_unique dep β)) (h₀.trans h₁.le)]
    linarith [S.bounded_range_lt_succ, S.period_index_pos]
  · rw [S.X.law]
    refine (mul_le_mul_of_nonneg_left S.measure_bounded_product_inter_le (Real.exp_pos _).le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left S.ok.small S.ok.r_pos.le]

theorem relation_coordinate_estimate (β : PolynomialElimination_2.RelationTerm dep) :
    eta_100 (S.m.lift (S.X.C.cell (S.P.BoundedProductRing ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.bounded_range_condition + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.bounded_range_condition))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep)) := by
  have meet := S.single_coordinate_error_bound β
  set E := S.X.C.cell (S.P.BoundedProductRing ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.bounded_range_condition + 2}) with hE
  set Y := S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.bounded_range_condition) with hY
  let T : Set (Ari_100 (PolynomialElimination_2.RelationTerm dep)) := {ω | ∃ β, S.P.R ≤ (ω β).2}
  have hT : MeasurableSet T := by measurability
  have hV := S.P.measurable_set_prime_arithmetic_families (B := PolynomialElimination_2.RelationTerm dep)
  have hK : S.X.matrix_submodule S.P ≤ S.X.C.cell S.P.prime_arithmetic_familiesᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.cell_union _ _ hV.compl hT]
    refine S.X.C.cell_mono_of_ae_le (S.P.measurable_set_arithmetic_family.diff S.P.measurable_set_bounded_product_ring) (hV.compl.union hT)
      (LE.le.eventuallySubset fun ω h => ?_)
    by_contra hω
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, T, Set.mem_ofPred_eq, not_exists, not_le] at hω
    exact h.2 ⟨hω.1, fun β' => ⟨(h.1 β').2, hω.2 β'⟩⟩
  have keep : Y = Y ⊓ S.X.C.cell S.P.prime_arithmetic_families ⊔ Y ⊓ S.X.C.cell S.P.prime_arithmetic_familiesᶜ :=
    S.X.step_split_measurable_cell β _ {v | ∀ β', S.P.A ≤ v β' ∧ v β' < S.P.A + S.P.Δ} (by measurability)
  have local_log_height : eta_100 (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.matrix_submodule S.P)) ≤ eta_100 (E ⊓ Y) + val (S.X.C.cell T) :=
    val_inf_le_add_of_compl (S.X.C.cell_compl hV) keep
      (S.X.C.cell_mono_of_ae_le (S.measurable_set_bounded_coordinates _) hV (LE.le.eventuallySubset fun ω h => h.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left hK)
  rw [S.X.C.val_cell T hT, S.X.law] at local_log_height
  rw [← S.m.lift_inf_sup Y, ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.multiplier_le_cubic _).trans ?_
  have pos : 0 ≤ S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep)) := measureReal_nonneg.trans S.ok.tail
  linarith [ratio_multiplier_mono (inf_le_left : E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.matrix_submodule S.P) ⊓ S.X.M S.P ≤ _), S.ok.tail,
    subspace_measure_nonneg_1 (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.matrix_submodule S.P) ⊓ S.X.matrix_submodule S.P)]

private theorem scale_power_eq_monomial_measure (β : PolynomialElimination_2.RelationTerm dep) (i : ℕ) :
    S.ScaleDominates β ^ i = S.h.μ (MvPolynomial.X β ^ (S.p ^ β.1.2 * i)) := by
  rw [ScaleDominates, ← pow_mul, map_pow]

private theorem transform_generated_submodule_le (β : PolynomialElimination_2.RelationTerm dep) (i : ℕ) {H H' : Set (PolynomialElimination_2.RelationTerm dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.bounded_complexity_of_uniform_implication d' β = S.bounded_complexity_of_uniform_implication d β + i → (∀ β' ≠ β, S.bounded_complexity_of_uniform_implication d' β' = S.bounded_complexity_of_uniform_implication d β') → d' ∈ H') :
    (S.m.a.G.fg_adjoin_and_is_transcendence_basis H).transform_submodule (S.ScaleDominates β ^ i) ≤ S.m.a.G.fg_adjoin_and_is_transcendence_basis H' := by
  have mv := S.monomial_translated_frame (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [← MvPolynomial.X_pow_eq_monomial, ← scale_power_eq_monomial_measure] at mv
  refine (S.m.a.G.map_adjoin_le_adjoin_image (fun d => (?_ : _ = _ * S.m.a.G.π d).trans (congrArg (· * _) (mv d))) H).trans
    (S.m.a.G.span_mono_of_nonzero_mem ?_)
  · rw [mul_assoc, S.m.a.G.idem]
  · rintro _ ⟨d, hd, rfl⟩ -
    refine h d hd _ ?_ fun β' hβ => ?_
    · have hp : (S.p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.hp.out.ne_zero
      simp only [prime_power_bound_condition.bounded_complexity_of_uniform_implication, Pi.add_apply, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp [prime_power_bound_condition.bounded_complexity_of_uniform_implication, Finsupp.single_eq_of_ne hβ]

private theorem cell_measure_le_enlarged_box : S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | ∀ β', S.bounded_complexity_of_uniform_implication d β' ≤ 2 * S.bounded_range_condition} ≤
    S.m.lift (S.X.C.cell (S.P.BoundedProductRing ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.bounded_range_condition + 2})) := by
  refine S.m.a.G.functional_sub_le_of_replacement fun d hd => (S.m.singleton_le_lift_cell d).trans (S.m.mono (S.X.C.cell_mono_of_ae_le ?_ (S.measurable_set_bounded_coordinates _)
    (LE.le.eventuallySubset fun ω h => ⟨h.1, fun β' => ?_⟩)))
  · have := S.P.measurable_coordinates (B := PolynomialElimination_2.RelationTerm dep)
    refine S.P.measurable_set_bounded_product_ring.inter ?_
    measurability
  · linarith [(abs_le.1 (h.2 β')).2, hd β']

private theorem local_square_error_estimate (β : PolynomialElimination_2.RelationTerm dep) {J : S.m.N.toint_102.admissible_endomorphisms}
    (blo_104 : J ∈ PolynomialElimination_2.local_sq_error_cutoff_estimate S.p (preserves_product_and_polynomial S.p) (dep := PolynomialElimination_2.relation_term_degree dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.exists_continuous_polynomial_divided_difference + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | S.bounded_complexity_of_uniform_implication d β ≤ S.bounded_range_condition}).transform_submodule
      (complex_coordinate_components S.m.a.T (PolynomialElimination_2.integer_witt_lift S.p (preserves_product_and_polynomial S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.bounded_range_condition)) := by
  have eliminant_eq_of_fundamental_bounds : exists_bounded_eliminant_of_invariant_family {β} = Pi.single β 1 := by
    funext β'
    simp [exists_bounded_eliminant_of_invariant_family, Pi.single_apply]
  rw [Sub.transform_submodule_mul, ← eliminant_eq_of_fundamental_bounds]
  refine (Sub.transform_submodule_mono _ (S.mem_local_error_cutoff blo_104 _)).trans (S.m.a.G.transform_le_of_singletons ?_)
  rintro _ ⟨d, hd, w, hw, rfl⟩
  refine S.m.move _ _ _ _ ?_
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.exists_continuous_polynomial_divided_difference + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  have hw' : (w β : ℝ) / (S.p : ℝ) ^ (S.exists_continuous_polynomial_divided_difference + β.1.2) ≤ 2 := (div_le_iff₀ hp).2 (by exact_mod_cast hw.1)
  have add : S.bounded_complexity_of_uniform_implication (d + w) β = S.bounded_complexity_of_uniform_implication d β + (w β : ℝ) / (S.p : ℝ) ^ (S.exists_continuous_polynomial_divided_difference + β.1.2) := by
    simp only [prime_power_bound_condition.bounded_complexity_of_uniform_implication, Pi.add_apply, Nat.cast_add, add_div]
  rw [Finset.sum_singleton]
  linarith [show S.bounded_complexity_of_uniform_implication d β ≤ S.bounded_range_condition from hd]

theorem bounded_coordinate_exceptional_measure (β : PolynomialElimination_2.RelationTerm dep) :
    eta_100 (Sub.transform_submodule_2 (S.ScaleDominates β ^ S.bounded_range_condition) ⊥ ⊓ S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | S.bounded_complexity_of_uniform_implication d β ≤ S.bounded_range_condition ∧ ∀ β', S.bounded_complexity_of_uniform_implication d β' ≤ 2 * S.bounded_range_condition}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep)) := by
  obtain ⟨J, blo_104, f, hf, e⟩ := S.h.lift.top β
  replace e : _ = Polynomial.aeval (S.ScaleDominates β) f := e
  rw [← eval_subspace_eq hf inf_le_left]
  refine (ratio_multiplier_mono (le_inf ?_ ?_)).trans (S.relation_coordinate_estimate β)
  · refine (transform_aeval_le f inf_le_left fun i hi => ?_).trans S.cell_measure_le_enlarged_box
    refine (Sub.transform_submodule_mono _ inf_le_right).trans (S.transform_generated_submodule_le β i fun d hd d' h₁ h₂ β' => ?_)
    rcases eq_or_ne β' β with rfl | hβ
    · linarith [hd.1, (Nat.cast_le (α := ℝ)).2 hi]
    · exact (h₂ β' hβ).trans_le (hd.2 β')
  · rw [← e]
    exact (Sub.transform_submodule_mono _ (inf_le_right.trans (S.m.a.G.span_mono_of_nonzero_mem fun d hd _ => hd.1))).trans (S.local_square_error_estimate β blo_104)

private theorem exists_uniformly_bounded_coordinates (T : Finset (PolynomialElimination_2.RelationTerm dep)) :
    eta_100 (Sub.transform_submodule_2 (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.bounded_range_condition))) ⊥ ⊓
      S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | (∀ β ∈ T, S.bounded_complexity_of_uniform_implication d β ≤ S.bounded_range_condition) ∧ ∀ β, S.bounded_complexity_of_uniform_implication d β ≤ 2 * S.bounded_range_condition}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep))) := by
  induction T using Finset.induction_on with
  | empty =>
    have bot : Sub.transform_submodule_2 (1 : S.m.N.toint_102.admissible_endomorphisms) (⊥ : S.m.N.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.transform_submodule_one _).ge.trans ((Sub.transform_submodule_galois_connection _).l_u_le _))
    simp [bot, bottom_weight_eq_zero]
  | insert β T hβ ih =>
    rw [submodule_measure_eq_image_add_kernel (S.ScaleDominates β ^ S.bounded_range_condition), Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul,
      Finset.prod_insert hβ, mul_comm (MvPolynomial.X β ^ _), map_mul, ← scale_power_eq_monomial_measure]
    refine add_le_add ((ratio_multiplier_mono (le_inf ?_ ?_)).trans ih) ((ratio_multiplier_mono (le_inf inf_le_right ?_)).trans (S.bounded_coordinate_exceptional_measure β))
    · refine (Sub.transform_submodule_galois_connection _).le_u ?_
      rw [← Sub.transform_submodule_mul]
      exact (Sub.transform_submodule_galois_connection _).l_le inf_le_left
    · refine (Sub.transform_submodule_mono _ inf_le_right).trans
        (S.transform_generated_submodule_le β _ fun d hd d' h₁ h₂ => ⟨fun β' h => ?_, fun β' => ?_⟩)
      · exact (h₂ β' (ne_of_mem_of_not_mem h hβ)).trans_le (hd.1 β' (Finset.mem_insert_of_mem h))
      · rcases eq_or_ne β' β with rfl | h
        · linarith [hd.1 β' (Finset.mem_insert_self _ _)]
        · exact (h₂ β' h).trans_le (hd.2 β')
    · exact inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.span_mono_of_nonzero_mem fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))

theorem kernel : eta_100 (S.local_bound_matrix_image ⊓ S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | ∀ β, S.bounded_complexity_of_uniform_implication d β ≤ S.bounded_range_condition}) ≤
    5 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep)) := by
  refine le_trans (ratio_multiplier_mono (inf_le_inf_left _ (S.m.a.G.span_mono_of_nonzero_mem fun d hd _ => ?_)))
    ((S.exists_uniformly_bounded_coordinates Finset.univ).trans_eq ?_)
  · exact ⟨fun β _ => hd β, fun β => by linarith [hd β, Nat.cast_nonneg (α := ℝ) S.bounded_range_condition]⟩
  · rw [Finset.card_univ]
    ring
end LocalMatrixApproximation

end Ari_102.Pri_101.prime_power_bound_condition

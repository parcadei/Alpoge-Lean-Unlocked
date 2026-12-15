import P.MeasureBoundOfPrimeDecomposition_M57609
import P.TransformSubmoduleBot_M50951
import P.ValLeVal_M50206

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.Fin_101 Ari_102.int_102
open Ari_102.Pri_101.prime_power_bound_condition (preserves_product_and_polynomial Ari_100 admissible_polynomial_family_estimate MonodromySubspaceConditions TranslatedThresholdFamily HomogeneousEliminationData transform_germ_unique elliptic_quotient_parameter)
open Ari_102.Pri_101.PolynomialElimination_2 (RelationTerm)

private theorem val_inf_le_val_inf_add {L : Type*} [CompleteValuedLattice L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (int_109 : Z ≤ Y ⊔ V' ⊔ T) :
    val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' :=
      sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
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

private theorem measurable_set_forall {B Ω : Type} [Finite B] [MeasurableSpace Ω] {q : B → Ω → Prop}
    (h : ∀ β, MeasurableSet {ω | q β ω}) : MeasurableSet {ω | ∀ β, q β ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

section h_arg_3501
variable {K : Type} [Field K] {M : Fin_101.{0} K}

private theorem eval_subspace_eq {g : M.toint_102.admissible_endomorphisms} {f : Polynomial K} (hf : f.coeff 0 = 1) {n : ℕ}
    {A : M.Sub Unit} (hA : A ≤ Sub.transform_submodule_2 (g ^ n) ⊥) :
    eta_100 (A.transform_submodule (Polynomial.aeval g f) : M.Sub Unit) = eta_100 A := by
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
    (hA : A ≤ Sub.transform_submodule_2 (g ^ n) ⊥) (h : ∀ i ≤ n, A.transform_submodule (g ^ i) ≤ B) :
    A.transform_submodule (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.transform_sum_le fun i _ => (Sub.transform_smul_le _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.transform_submodule_mul]
    exact ((Sub.transform_submodule_mono _ ((Sub.transform_submodule_galois_connection _).l_le hA)).trans (Sub.transform_submodule_bot _).le).trans bot_le

private theorem stable_under_polynomial_aeval {g : M.toint_102.admissible_endomorphisms} (f : Polynomial K) {A : M.Sub Unit}
    (hA : A.transform_submodule g ≤ A) : A.transform_submodule (Polynomial.aeval g f) ≤ A := by
  have pow : ∀ i : ℕ, A.transform_submodule (g ^ i) ≤ A := by
    intro i
    induction i with
    | zero => rw [pow_zero, Sub.transform_submodule_one]
    | succ i ih =>
      rw [pow_succ, Sub.transform_submodule_mul]
      exact (Sub.transform_submodule_mono _ hA).trans ih
  rw [Polynomial.aeval_eq_sum_range]
  exact Sub.transform_sum_le fun i _ => (Sub.transform_smul_le _ _ _).trans (pow i)

private theorem transform_frame_le_self {ι : Type} {G : MonodromySubspaceConditions M ι} {S : M.Sub Unit} (hS : G.GradedWittAction S)
    (s : Set ι) : S.transform_submodule (G.thi_100 s) ≤ S := by
  classical
  unfold MonodromySubspaceConditions.thi_100 Finsupp.sum
  refine Sub.transform_sum_le fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.transform_zero S).trans_le bot_le
private theorem transform_submodule_polynomial_bound {ι : Type} {G : MonodromySubspaceConditions M ι} {H U : Set ι} (hdisj : Disjoint H U)
    {g : M.toint_102.admissible_endomorphisms} (hU : (G.fg_adjoin_and_is_transcendence_basis U).transform_submodule g ≤ G.fg_adjoin_and_is_transcendence_basis U)
    (h_le_936 : (G.fg_adjoin_and_is_transcendence_basis (H ∪ U)).transform_submodule g ≤ G.fg_adjoin_and_is_transcendence_basis (H ∪ U))
    {f : Polynomial K} (hf : f.coeff 0 = 1) {h : ℕ} {A : M.Sub Unit} (h_le_1613 : A ≤ G.fg_adjoin_and_is_transcendence_basis H)
    (hA : A ≤ Sub.transform_submodule_2 (g ^ h) ⊥) :
    eta_100 A = eta_100 ((A.transform_submodule (Polynomial.aeval g f)).transform_submodule (G.thi_100 H)) := by
  set F := Polynomial.aeval g f with hF
  have frame_matrix_idempotent : ∀ s, G.thi_100 s * G.thi_100 s = G.thi_100 s := fun s => by rw [G.frame_matrix_mul, Set.inter_self]
  set B := A ⊓ Sub.transform_submodule_2 (G.thi_100 H * F) ⊥ with hB
  have h_subset_127 : B.transform_submodule F ≤ G.fg_adjoin_and_is_transcendence_basis U := by
    rw [Sub.transform_submodule_le_iff]
    intro x hx
    have h₁ := stable_under_polynomial_aeval f h_le_936
      ⟨x, (inf_le_left.trans (h_le_1613.trans (G.span_mono_of_nonzero_mem fun t ht _ => Or.inl ht))) hx, rfl⟩
    have h₂ : (G.thi_100 H).1 (F.1 (x ())) = 0 := congrFun (Sub.mem_bot_of_empty_variables.1 (Sub.mem_transform_iff.1 hx.2)) ()
    change _ ∈ (Sub.transform_submodule (G.thi_100 (H ∪ U)) ⊤).1 at h₁
    change _ ∈ (Sub.transform_submodule (G.thi_100 U) ⊤).1
    rw [Sub.mem_idempotent_image_iff_fixed (frame_matrix_idempotent _)] at h₁ ⊢
    rintro ⟨⟩
    have h₃ := h₁ ()
    rw [G.frame_matrix_disjoint_union hdisj] at h₃
    change (G.thi_100 H).1 (F.1 (x ())) + (G.thi_100 U).1 (F.1 (x ())) = F.1 (x ()) at h₃
    rw [h₂, zero_add] at h₃
    exact h₃
  have eventually_distance_bound_of_rationality : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have e₀ := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at e₀
    linear_combination -e₀⟩
  obtain ⟨u, w, huw⟩ := eventually_distance_bound_of_rationality.pow_right (n := h)
  have one : Polynomial.aeval g u * F + Polynomial.aeval g w * g ^ h = 1 := by
    simpa [hF] using congrArg (Polynomial.aeval g) huw
  have h_loc_22652 : B ≤ G.fg_adjoin_and_is_transcendence_basis U := by
    refine (Sub.transform_submodule_one B).ge.trans ?_
    rw [← one]
    refine (Sub.transform_add_le_sup _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.transform_submodule_mul]
    · exact (Sub.transform_submodule_mono _ h_subset_127).trans (stable_under_polynomial_aeval u hU)
    · exact (Sub.transform_submodule_mono _ ((Sub.transform_submodule_galois_connection _).l_le (inf_le_left.trans hA))).trans
        ((Sub.transform_submodule_bot _).trans_le bot_le)
  have hB0 : B = ⊥ := by
    have h₁ := le_inf (inf_le_left.trans h_le_1613) h_loc_22652
    rwa [← G.subspace_intersection_formula, hdisj.inter_eq, G.generated_empty_eq_bot, le_bot_iff] at h₁
  have h₁ := submodule_measure_eq_image_add_kernel (G.thi_100 H * F) A
  rwa [← hB, hB0, bottom_weight_eq_zero, add_zero, Sub.transform_submodule_mul] at h₁
end h_arg_3501

section MatrixNormScaling
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem relation_weight_add_single (t : RelationTerm dep → ℕ) (β β' : RelationTerm dep) (i : ℕ) :
    relation_multiplicity_div_pow p (t + Pi.single β (p ^ β.1.2 * i)) β' =
      relation_multiplicity_div_pow p t β' + if β' = β then (i : ℝ) else 0 := by
  unfold relation_multiplicity_div_pow
  rcases eq_or_ne β' β with rfl | h
  · have hp : (p : ℝ) ^ β'.1.2 ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
    push_cast
    field_simp
  · simp [h]

private theorem power_mul_shift (Z : PolynomialMonodromyData p dep) (β : RelationTerm dep) (k : ℕ) (t : RelationTerm dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + Pi.single β k) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.mat_109, ← mul_assoc, ih, mul_assoc, ← pow_succ, add_assoc,
      ← Pi.single_add, add_comm 1 k]

private theorem monodromy_weight_shift (Z : PolynomialMonodromyData p dep) (β : RelationTerm dep) (i : ℕ)
    {H H' : Set (RelationTerm dep → ℕ)} (h : ∀ t ∈ H, ∀ t' : RelationTerm dep → ℕ,
      (∀ β', relation_multiplicity_div_pow p t' β' = relation_multiplicity_div_pow p t β' + if β' = β then (i : ℝ) else 0) → t' ∈ H') :
    (Z.G.fg_adjoin_and_is_transcendence_basis H).transform_submodule ((Z.ν β ^ p ^ β.1.2) ^ i) ≤ Z.G.fg_adjoin_and_is_transcendence_basis H' := by
  rw [← pow_mul]
  refine (Z.G.map_adjoin_le_adjoin_image (φ := (· + Pi.single β (p ^ β.1.2 * i))) (fun t => ?_) H).trans
    (Z.G.span_mono_of_nonzero_mem ?_)
  · conv_lhs => rw [← Z.G.idem t, ← mul_assoc, power_mul_shift]
  · rintro _ ⟨t, ht, rfl⟩ -
    exact h t ht _ (relation_weight_add_single t β · i)
end MatrixNormScaling


theorem homogeneous_counting_condition_holds : homogeneous_counting_condition := by
  intro scale len p _ ι _ _ dep n a e σ S I β hβ
  set b := Fintype.card (RelationTerm dep)
  set P := idempotent_glue_mul b n a e σ
  obtain ⟨h_loc_12244, h_loc_6648, -, h_mem_331, -, -, -, -⟩ := scale b n a e σ P S.sizes rfl
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast S.sizes.blocks
  have ha : 3 ≤ a := S.sizes.tail.1
  have hA : P.A = n * a * σ := rfl
  set h := ⌈P.N⌉₊
  have hhN : (h : ℝ) < P.N + 1 := Nat.ceil_lt_add_one (by linarith)
  have log_height_linear_family : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hσ : 0 < σ := by linarith
  have hn : (β.1.2 : ℝ) + 1 ≤ n := by
    have h₁ := β.2
    have h₂ := (S.depth β.1.1).2
    exact_mod_cast (by omega : β.1.2 + 1 ≤ n)
  have hn1 : (1 : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) β.1.2]
  set q := p ^ β.1.2
  obtain ⟨f, eq_zero_of_rat_mul_integral, hf⟩ := S.Z.last β
  set g := S.Z.ν β ^ q with hg
  set F := Polynomial.aeval g f
  set H : Set (RelationTerm dep → ℕ) := {t | ∀ β', relation_multiplicity_div_pow p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  set U : Set (RelationTerm dep → ℕ) := {t | (∀ β' ≠ β, relation_multiplicity_div_pow p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)) ∧ 2 * P.Δ + 3 ≤ relation_multiplicity_div_pow p t β}
  have h_mem_2020 : ∀ t ∈ H, relation_multiplicity_div_pow p t β ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3) := fun t ht => by
    simpa [hβ] using ht β
  have hdisj : Disjoint H U :=
    Set.disjoint_left.2 fun t ht hu => by linarith [(h_mem_2020 t ht).2, hu.2]
  set V := S.Z.G.fg_adjoin_and_is_transcendence_basis H ⊓ Sub.transform_submodule_2 (S.Z.ν β ^ (q * h)) ⊥
  have exists_det_difference_representation : V ≤ Sub.transform_submodule_2 (g ^ h) ⊥ := by rw [hg, ← pow_mul]; exact inf_le_right
  have h_le_6023 : V ≤ S.Z.G.fg_adjoin_and_is_transcendence_basis H := inf_le_left
  have h_loc_12483 : (S.Z.G.fg_adjoin_and_is_transcendence_basis U).transform_submodule g ≤ S.Z.G.fg_adjoin_and_is_transcendence_basis U := by
    have := monodromy_weight_shift S.Z.toPolynomialMonodromyData β 1 (H := U) (H' := U) fun t ht t' ht' => by
      refine ⟨fun β' eva_108 => ?_, ?_⟩
      · simp only [ht' β', eva_108, ↓reduceIte, add_zero]
        exact ht.1 β' eva_108
      · simp only [ht' β, ↓reduceIte, Nat.cast_one]
        linarith [ht.2]
    rwa [pow_one] at this
  have h_le_936 : (S.Z.G.fg_adjoin_and_is_transcendence_basis (H ∪ U)).transform_submodule g ≤ S.Z.G.fg_adjoin_and_is_transcendence_basis (H ∪ U) := by
    have := monodromy_weight_shift S.Z.toPolynomialMonodromyData β 1 (H := H ∪ U) (H' := H ∪ U) fun t ht t' ht' => by
      have other : ∀ β' ≠ β, relation_multiplicity_div_pow p t' β' = relation_multiplicity_div_pow p t β' := fun β' eva_108 => by
        simp only [ht' β', eva_108, ↓reduceIte, add_zero]
      have top : relation_multiplicity_div_pow p t' β = relation_multiplicity_div_pow p t β + 1 := by
        simp only [ht' β, ↓reduceIte, Nat.cast_one]
      rcases ht with ht | ht
      · by_cases hlt : relation_multiplicity_div_pow p t' β < 2 * P.Δ + 3
        · refine Or.inl fun β' => ?_
          rcases eq_or_ne β' β with rfl | eva_108
          · simp only [hβ, ↓reduceIte, sub_zero]
            exact ⟨by linarith [(h_mem_2020 t ht).1], hlt⟩
          · rw [other β' eva_108]
            exact ht β'
        · exact Or.inr ⟨fun β' eva_108 => (other β' eva_108).symm ▸ ht β', not_lt.1 hlt⟩
      · exact Or.inr ⟨fun β' eva_108 => (other β' eva_108).symm ▸ ht.1 β' eva_108, by linarith [ht.2]⟩
    rwa [pow_one] at this
  have step₁ : eta_100 V = eta_100 ((V.transform_submodule F).transform_submodule (S.Z.G.thi_100 H)) :=
    transform_submodule_polynomial_bound hdisj h_loc_12483 h_le_936 eq_zero_of_rat_mul_integral h_le_6023 exists_det_difference_representation
  set a' := P.A - P.Δ - 9 with ha'
  set a₀ := P.A - P.Δ - h - 6 with ha₀
  set rank_bound := S.X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 a'
  set Ξ := S.X.Ξ β (a₀ + a')
  set E := P.BoundedProductRing ∩ {ω : Ari_100 (RelationTerm dep) | a₀ ≤ (ω β).1}
  set h_loc_7040 := P.BoundedProductRing ∩ {ω : Ari_100 (RelationTerm dep) | ∀ β', P.y ω β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Icc P.Δ (2 * P.Δ + 6)}
  set T := {ω : Ari_100 (RelationTerm dep) | ∃ β', P.R ≤ (ω β').2} with hT
  have measurable_set_bounded_product : MeasurableSet (P.BoundedProductRing : Set (Ari_100 (RelationTerm dep))) := P.measurable_set_bounded_product_ring
  have measurable_set_elimination_family : MeasurableSet (P.represents_uniformized_map : Set (Ari_100 (RelationTerm dep))) := P.measurable_set_arithmetic_family
  have mem_range_iff_mul_vec_eq : MeasurableSet (P.prime_arithmetic_families : Set (Ari_100 (RelationTerm dep))) := P.measurable_set_prime_arithmetic_families
  have prime_ideal_matrix_lift : MeasurableSet {ω : Ari_100 (RelationTerm dep) | a₀ ≤ (ω β).1} :=
    measurableSet_le measurable_const (by fun_prop)
  have analytic_condition_on_extension : MeasurableSet E := measurable_set_bounded_product.inter prime_ideal_matrix_lift
  have my := P.measurable_coordinates (B := RelationTerm dep)
  have h_measurable : ∀ β', Measurable fun ω : Ari_100 (RelationTerm dep) => P.y ω β' :=
    fun β' => (measurable_pi_apply β').comp my
  have h_measurable_28 : MeasurableSet h_loc_7040 :=
    measurable_set_bounded_product.inter (measurable_set_forall fun β' => (h_measurable β').sub_const _ measurableSet_Icc)
  have h_loc_15733 : ∀ τ : RelationTerm dep → ℝ,
      MeasurableSet (P.BoundedProductRing ∩ {ω : Ari_100 (RelationTerm dep) | ∀ β', |P.y ω β' - τ β'| ≤ 3}) :=
    fun τ => measurable_set_bounded_product.inter (measurable_set_forall fun β' =>
      measurableSet_le (continuous_abs.measurable.comp ((h_measurable β').sub_const _)) measurable_const)
  have affine_combination_mem_target : MeasurableSet T := by
    rw [hT, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun β' => measurableSet_le measurable_const (by fun_prop)
  have h_subset_41 : P.BoundedProductRing ⊆ (P.represents_uniformized_map : Set (Ari_100 (RelationTerm dep))) := fun ω hω β' => ⟨(hω.1 β').1, (hω.2 β').1⟩
  have h_le_7173 : S.X.C.cell E ≤ S.X.M P :=
    S.X.C.cell_mono_of_ae_le analytic_condition_on_extension measurable_set_elimination_family (LE.le.eventuallySubset (Set.inter_subset_left.trans h_subset_41))
  set W := V.transform_submodule F
  set normalization_eq := S.Z.L.lift Ξ
  have hWY : W ≤ S.Z.L.lift rank_bound := by
    refine (Sub.transform_submodule_mono _ h_le_6023).trans (S.Z.G.transform_le_of_singletons fun t ht => hf t a' ?_)
    linarith [(h_mem_2020 t ht).2]
  have h_le_3977 : W ≤ S.Z.L.lift (S.X.C.cell E) := by
    refine transform_aeval_le f exists_det_difference_representation fun i hi => ?_
    refine (Sub.transform_submodule_mono _ h_le_6023).trans ((monodromy_weight_shift S.Z.toPolynomialMonodromyData β i
      (H' := {t' | ∃ t ∈ H, ∀ β',
        relation_multiplicity_div_pow p t' β' = relation_multiplicity_div_pow p t β' + if β' = β then (i : ℝ) else 0})
      fun t ht t' ht' => ⟨t, ht, ht'⟩).trans (S.Z.G.functional_sub_le_of_replacement fun t' ht' => ?_))
    obtain ⟨t, ht, ht'⟩ := ht'
    refine (S.Z.L.le_lift t').trans (S.Z.L.mono (S.X.C.cell_mono_of_ae_le (h_loc_15733 _) analytic_condition_on_extension
      (LE.le.eventuallySubset fun ω hω => ⟨hω.1, ?_⟩)))
    have h₁ := (abs_le.1 (hω.2 β)).2
    simp only [ht' β, ↓reduceIte, HomogeneousEliminationData.y] at h₁
    have h₂ := (h_mem_2020 t ht).2
    have h₃ : (i : ℝ) ≤ h := by exact_mod_cast hi
    change a₀ ≤ (ω β).1
    linarith
  have h_le_8017 : S.X.matrix_submodule P ≤ S.X.C.cell P.prime_arithmetic_familiesᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.cell_union _ _ mem_range_iff_mul_vec_eq.compl affine_combination_mem_target]
    refine S.X.C.cell_mono_of_ae_le (measurable_set_elimination_family.diff measurable_set_bounded_product) (mem_range_iff_mul_vec_eq.compl.union affine_combination_mem_target)
      (LE.le.eventuallySubset fun ω hω => ?_)
    by_contra h_loc_10146
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, hT, Set.mem_ofPred_eq, not_exists,
      not_le] at h_loc_10146
    exact hω.2 ⟨h_loc_10146.1, fun β' => ⟨(hω.1 β').2, h_loc_10146.2 β'⟩⟩
  have keep : rank_bound = rank_bound ⊓ S.X.C.cell P.prime_arithmetic_families ⊔ rank_bound ⊓ S.X.C.cell P.prime_arithmetic_familiesᶜ :=
    S.X.step_split_measurable_cell β a' {v | ∀ β', P.A ≤ v β' ∧ v β' < P.A + P.Δ} (measurable_set_forall fun β' =>
      (measurableSet_le measurable_const (measurable_pi_apply β')).inter
        (measurableSet_lt (measurable_pi_apply β') measurable_const))
  set Q := S.X.C.cell E ⊓ (rank_bound ⊓ S.X.M P ⊔ S.X.matrix_submodule P)
  have h_le_1633 : Q ≤ S.X.M P := inf_le_left.trans h_le_7173
  have h_le_5450 : eta_100 Q ≤ eta_100 (S.X.C.cell E ⊓ rank_bound) + eta_100 (S.X.C.cell T) :=
    val_inf_le_val_inf_add (S.X.C.cell_compl mem_range_iff_mul_vec_eq) keep
      (S.X.C.cell_mono_of_ae_le analytic_condition_on_extension mem_range_iff_mul_vec_eq (LE.le.eventuallySubset fun ω hω => hω.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left h_le_8017)
  have sign_weight : eta_100 (S.X.C.cell T) = (admissible_polynomial_family_estimate (transform_germ_unique dep) (σ ^ 2)).real T := by
    rw [← Fin_101.val_eq_ratio_multiplier, S.X.C.val_cell T affine_combination_mem_target, S.X.law]
  have h_le_4061 : S.X.C.cell E ⊓ rank_bound ≤ Q ⊓ Ξ :=
    le_inf (le_inf inf_le_left (le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans h_le_7173))))
      ((inf_le_inf_right _
        (S.X.C.cell_mono_of_ae_le analytic_condition_on_extension prime_ideal_matrix_lift (LE.le.eventuallySubset Set.inter_subset_right))).trans
          (S.X.inf_le β a₀ a'))
  have exists_nonzero_coordinate_determinant : eta_100 W - eta_100 (W ⊓ normalization_eq) ≤ (admissible_polynomial_family_estimate (transform_germ_unique dep) (σ ^ 2)).real T + 1 / (4 * σ) := by
    have h_le_3994 : W ≤ S.Z.L.lift Q := by
      have h₁ := le_inf h_le_3977 hWY
      rwa [← S.Z.L.lift_inf_sup rank_bound, ← S.Z.L.lift_inf _ _ le_sup_right] at h₁
    have m₁ := weight_sup_add_weight_inf W normalization_eq
    have m₂ := weight_sup_add_weight_inf (S.Z.L.lift Q) normalization_eq
    have m₃ := ratio_multiplier_mono (sup_le_sup_right h_le_3994 normalization_eq)
    have m₄ := ratio_multiplier_mono (le_inf (S.Z.L.mono inf_le_left) (S.Z.L.mono inf_le_right) :
      S.Z.L.lift (Q ⊓ Ξ) ≤ S.Z.L.lift Q ⊓ normalization_eq)
    have h_loc_20820 := (len p (RelationTerm dep) (transform_germ_unique dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toTranslatedThresholdFamily P S.Z.G
      (relation_multiplicity_div_pow p) S.Z.L Q (Q ⊓ Ξ) h_le_1633).2 inf_le_left
    have h_loc_8124 := ratio_multiplier_mono h_le_4061
    linarith
  have h_le_2398 : eta_100 (normalization_eq ⊓ S.Z.G.fg_adjoin_and_is_transcendence_basis H) ≤
      Real.exp (-(a - 1) ^ 2 / 4) * (admissible_polynomial_family_estimate (transform_germ_unique dep) (σ ^ 2)).real h_loc_7040 + 1 / (4 * σ) := by
    have h_loc_20581 : S.Z.G.fg_adjoin_and_is_transcendence_basis H ≤ S.Z.L.lift (S.X.C.cell h_loc_7040) := by
      refine S.Z.G.functional_sub_le_of_replacement fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono (S.X.C.cell_mono_of_ae_le
        (h_loc_15733 _) h_measurable_28 (LE.le.eventuallySubset fun ω hω => ⟨hω.1, fun β' => ?_⟩)))
      have h₁ := abs_le.1 (hω.2 β')
      have h₂ := ht β'
      exact ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    have h_le_5381 : S.X.matrix_submodule P ≤ S.X.C.cell h_loc_7040ᶜ :=
      S.X.C.cell_mono_of_ae_le (measurable_set_elimination_family.diff measurable_set_bounded_product) h_measurable_28.compl (LE.le.eventuallySubset fun ω hω h_loc_10146 => hω.2 h_loc_10146.1)
    set S₂ := S.X.C.cell h_loc_7040 ⊓ (Ξ ⊓ S.X.M P ⊔ S.X.matrix_submodule P) with hS₂
    have h₁ : normalization_eq ⊓ S.Z.G.fg_adjoin_and_is_transcendence_basis H ≤ S.Z.L.lift S₂ := by
      rw [hS₂, S.Z.L.lift_inf _ _ le_sup_right, S.Z.L.lift_inf_sup]
      exact le_inf (inf_le_right.trans h_loc_20581) inf_le_left
    have h₂ := (Set.mem_Icc.1 (S.Z.L.length S₂)).2
    have h₃ : eta_100 S₂ ≤ eta_100 (S.X.C.cell h_loc_7040 ⊓ Ξ) + eta_100 (⊥ : S.Ω.Sub Unit) :=
      val_inf_le_val_inf_add (S.X.C.cell_compl h_measurable_28) (S.X.the_104 β _ h_loc_7040 h_measurable_28) le_rfl
        (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
          (h_le_5381.trans (le_sup_right.trans le_sup_left)))
    rw [bottom_weight_eq_zero, add_zero] at h₃
    have h₄ := S.X.tail β h_loc_7040 (a₀ + a') ((a - 1) * σ) h_measurable_28 (mul_nonneg (by linarith) hσ.le)
      fun ω hω => by
      obtain ⟨h_le_663, hy⟩ := hω
      have h_loc_23431 := hy β
      simp only [hβ, ↓reduceIte, sub_zero, HomogeneousEliminationData.y, Set.mem_Icc] at h_loc_23431
      have wed_100 := (h_le_663.1 β).2
      simp only [elliptic_quotient_parameter] at wed_100
      have blo_104 : (transform_germ_unique dep β : ℝ) = β.1.2 := rfl
      rw [blo_104]
      have h_loc_16021 : (0 : ℝ) ≤ β.1.2 := Nat.cast_nonneg _
      have hJ1 : (0 : ℝ) < β.1.2 + 1 := by linarith
      suffices (β.1.2 * (ω β).1 + (ω β).2) / (β.1.2 + 1) ≤ a₀ + a' - (a - 1) * σ - (ω β).1 by
        linarith
      rw [div_le_iff₀ hJ1]
      have hQ : 0 ≤ 2 * P.Δ + h + 15 + (a - 1) * σ := by
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - 1) hσ.le]
      have p₁ : 0 ≤ (n - (β.1.2 + 1)) * (2 * P.Δ + h + 15 + (a - 1) * σ) :=
        mul_nonneg (by linarith) hQ
      have p₂ : 0 ≤ (n - 1) * (σ - 2 * P.Δ - h - 15) := mul_nonneg (by linarith) (by linarith)
      have p₃ : 0 ≤ (2 * β.1.2 + 1) * (n * a * σ - (ω β).1) :=
        mul_nonneg (by linarith) (by linarith)
      have lin : (ω β).2 ≤ σ - 2 * P.Δ - h - 15 := by linarith
      rw [ha₀, ha', hA]
      linear_combination p₁ + p₂ + p₃ + lin
    rw [S.X.law] at h₄
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : -((a - 1) * σ) ^ 2 / (4 * σ ^ 2) = -(a - 1) ^ 2 / 4 := by
      have := hσ.ne'
      field_simp
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad] at h₄
    have h₅ := ratio_multiplier_mono h₁
    have h₆ := subspace_measure_nonneg_1 (S₂ ⊓ S.X.matrix_submodule P)
    have h₇ := ratio_multiplier_mono (inf_le_left : S₂ ⊓ S.X.M P ≤ S₂)
    have h₈ := ratio_multiplier_mono (inf_comm (S.X.C.cell h_loc_7040) Ξ ▸ le_rfl : S.X.C.cell h_loc_7040 ⊓ Ξ ≤ S.X.C.cell h_loc_7040 ⊓ Ξ)
    linarith
  have hη : 1 / (4 * σ) + 1 / (4 * σ) = 1 / (2 * σ) := by
    have := hσ.ne'
    field_simp
    ring
  have e₁ := submodule_measure_eq_image_add_kernel (S.Z.G.thi_100 H) W
  have e₂ := submodule_measure_eq_image_add_kernel (S.Z.G.thi_100 H) (W ⊓ normalization_eq)
  have e₃ := ratio_multiplier_mono (inf_le_inf_right (Sub.transform_submodule_2 (S.Z.G.thi_100 H) ⊥) (inf_le_left : W ⊓ normalization_eq ≤ W))
  have e₄ : (W ⊓ normalization_eq).transform_submodule (S.Z.G.thi_100 H) ≤ normalization_eq ⊓ S.Z.G.fg_adjoin_and_is_transcendence_basis H :=
    le_inf ((Sub.transform_submodule_mono _ inf_le_right).trans
      (transform_frame_le_self (S.Z.L.eventually_filtration_succ_eq _ (S.X.the_104 β _)) H)) (Sub.transform_submodule_mono _ le_top)
  have e₅ := ratio_multiplier_mono e₄
  have e₆ := subspace_measure_nonneg_1 (W ⊓ normalization_eq ⊓ Sub.transform_submodule_2 (S.Z.G.thi_100 H) ⊥)
  rw [step₁]
  linarith

end w_arith.PrimeSumEstimates

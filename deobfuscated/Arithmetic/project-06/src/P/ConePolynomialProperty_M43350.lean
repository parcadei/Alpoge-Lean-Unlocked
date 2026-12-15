import P.MeasureBoundOfPrimeDecomposition_M57609

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.Fin_101 Ari_102.int_102
open Ari_102.Pri_101.prime_power_bound_condition (preserves_product_and_polynomial HomogeneousEliminationData TranslatedThresholdFamily transform_germ_unique admissible_polynomial_family_estimate)
open Ari_102.Pri_101.PolynomialElimination_2 (RelationTerm)

section Chain
variable {K : Type} [Field K] {M : Fin_101.{0} K} {κ : Type} [DecidableEq κ]

private theorem list_transform_le_of_nodup (V : Finset κ → M.Sub Unit) (f : κ → M.toint_102.admissible_endomorphisms) (c : ℝ)
    (short : ∀ I β, β ∉ I → eta_100 (V I ⊓ Sub.transform_submodule_2 (f β) ⊥) ≤ c)
    (mat_109 : ∀ I β, β ∉ I → (V I).transform_submodule (f β) ≤ V (insert β I)) :
    ∀ l : List κ, l.Nodup → ∀ I, (∀ β ∈ l, β ∉ I) →
      eta_100 (V I ⊓ Sub.transform_submodule_2 (l.map f).prod ⊥) ≤ l.length * c ∧
        (V I).transform_submodule (l.map f).prod ≤ V (I ∪ l.toFinset)
  | [], _, I, _ => by
    have bot : Sub.transform_submodule_2 (1 : M.toint_102.admissible_endomorphisms) (⊥ : M.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.transform_submodule_one _).ge.trans ((Sub.transform_submodule_galois_connection _).l_u_le _))
    simp [bot, bottom_weight_eq_zero, Sub.transform_submodule_one]
  | β :: l, hl, I, hI => by
    obtain ⟨h_integrable_5, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨ih₁, ih₂⟩ :=
      list_transform_le_of_nodup V f c short mat_109 l hl I fun β' h => hI β' (List.mem_cons_of_mem _ h)
    have hβ : β ∉ I ∪ l.toFinset := by
      simp only [Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hI β List.mem_cons_self, h_integrable_5⟩
    rw [List.map_cons, List.prod_cons]
    refine ⟨?_, ?_⟩
    · rw [submodule_measure_eq_image_add_kernel (l.map f).prod, List.length_cons, Nat.cast_succ, add_one_mul, add_comm _ c]
      refine add_le_add ((ratio_multiplier_mono (le_inf ?_ ?_)).trans (short _ β hβ))
        ((ratio_multiplier_mono (inf_le_inf_right _ inf_le_left)).trans ih₁)
      · exact (Sub.transform_submodule_mono _ inf_le_left).trans ih₂
      · refine (Sub.transform_submodule_galois_connection _).le_u ?_
        rw [← Sub.transform_submodule_mul]
        exact (Sub.transform_submodule_galois_connection _).l_le inf_le_right
    · rw [Sub.transform_submodule_mul, List.toFinset_cons, Finset.union_insert]
      exact (Sub.transform_submodule_mono _ ih₂).trans (mat_109 _ β hβ)
end Chain

section Shift
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem power_commute_shift_relation (Z : PolynomialMonodromyData p dep) (β : RelationTerm dep) (k : ℕ) (t : RelationTerm dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + k • Pi.single β 1) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.mat_109, ← mul_assoc, ih, mul_assoc, succ_nsmul, add_assoc,
      add_comm (Pi.single β 1)]

private theorem weighted_interval_submodule_transform (Z : PolynomialMonodromyData p dep) (h : ℕ) (lo hi : ℝ)
    (I : Finset (RelationTerm dep)) (β : RelationTerm dep) (hβ : β ∉ I) :
    (Z.G.fg_adjoin_and_is_transcendence_basis {t | ∀ β', relation_multiplicity_div_pow p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi}).transform_submodule
        (Z.ν β ^ (p ^ β.1.2 * h)) ≤
      Z.G.fg_adjoin_and_is_transcendence_basis {t | ∀ β',
        relation_multiplicity_div_pow p t β' - (if β' ∈ insert β I then (h : ℝ) else 0) ∈ Set.Ico lo hi} := by
  refine (Z.G.map_adjoin_le_adjoin_image (φ := fun t => t + (p ^ β.1.2 * h) • Pi.single β 1)
    (fun t => ?_) _).trans (Z.G.span_mono_of_nonzero_mem ?_)
  · rw [power_commute_shift_relation, mul_assoc, power_commute_shift_relation, ← mul_assoc, Z.G.idem]
  · rintro _ ⟨t, ht, rfl⟩ - β'
    have hp : ((p : ℝ) ^ β.1.2) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    rcases eq_or_ne β' β with rfl | eva_108
    · have e : relation_multiplicity_div_pow p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' = relation_multiplicity_div_pow p t β' + h := by
        simp only [relation_multiplicity_div_pow, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        push_cast
        field_simp
      have h₀ : relation_multiplicity_div_pow p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi := ht β'
      simp only [hβ, ↓reduceIte, sub_zero] at h₀
      change relation_multiplicity_div_pow p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' - _ ∈ _
      simpa only [e, Finset.mem_insert_self, ↓reduceIte, add_sub_cancel_right] using h₀
    · have e : relation_multiplicity_div_pow p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' = relation_multiplicity_div_pow p t β' := by
        simp [relation_multiplicity_div_pow, Pi.single_eq_of_ne eva_108]
      change relation_multiplicity_div_pow p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' - _ ∈ _
      simp only [e, Finset.mem_insert, eva_108, false_or]
      exact ht β'
end Shift

theorem cone_polynomial_property : cone_polynomial_condition_2 := by
  intro _ box block p _ ι _ _ dep n a e σ S
  set P := idempotent_glue_mul (Fintype.card (RelationTerm dep)) n a e σ
  obtain ⟨v, wed_100, h_le_3177, h_mem_1099, htail⟩ := box ι dep n a e σ P (fun l => (S.depth l).2) S.sizes rfl
  have hv₀ : 0 ≤ v := by
    refine le_trans ?_ wed_100
    have : 0 ≤ weighted_depth_bound dep n a e := by
      unfold weighted_depth_bound
      exact div_nonneg (Finset.prod_nonneg fun _ _ => by positivity) zero_le_two
    linarith
  set E := P.BoundedProductRing ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}
  have hE : MeasurableSet E := by
    have := P.measurable_coordinates (B := RelationTerm dep)
    refine P.measurable_set_bounded_product_ring.inter ?_
    measurability
  have h_le_6689 : (admissible_polynomial_family_estimate (transform_germ_unique dep) (σ ^ 2)).real E ≤ eta_100 (S.Z.L.lift (S.X.C.cell E)) := by
    have base_field_image : E ∩ P.represents_uniformized_map = E :=
      Set.inter_eq_left.2 fun ω hω β => ⟨(hω.1.1 β).1, (hω.1.2 β).1⟩
    have h_loc_11699 : E ∩ (P.represents_uniformized_map \ P.BoundedProductRing) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 hω.1.1
    have cell : eta_100 (S.X.C.cell E) = (admissible_polynomial_family_estimate (transform_germ_unique dep) (σ ^ 2)).real E := by
      rw [← S.X.law]
      exact S.X.C.val_cell E hE
    have len := (S.Z.L.length (S.X.C.cell E)).1
    rw [TranslatedThresholdFamily.M, TranslatedThresholdFamily.matrix_submodule, ← S.X.C.cell_inter _ _ hE P.measurable_set_arithmetic_family,
      ← S.X.C.cell_inter _ _ hE (P.measurable_set_arithmetic_family.diff P.measurable_set_bounded_product_ring), base_field_image, h_loc_11699,
      S.X.C.cell_empty, bottom_weight_eq_zero, sub_zero, cell] at len
    linarith
  have scaled_product_le_1 : v ≤ eta_100 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) := by
    refine h_le_3177.trans (h_le_6689.trans (ratio_multiplier_mono ((S.Z.L.lift_le _ hE).trans (S.Z.G.span_mono_of_nonzero_mem ?_))))
    rintro t ⟨ω, ⟨⟨-, hω⟩, -⟩, hd⟩ - β
    have mab_100 := abs_le.1 (hd β)
    have h_loc_17371 := hω β
    constructor <;> linarith
  let V : Finset (RelationTerm dep) → S.Z.N.Sub Unit := fun I => S.Z.G.fg_adjoin_and_is_transcendence_basis {t | ∀ β',
    relation_multiplicity_div_pow p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  let c := Real.exp (-(a - 1) ^ 2 / 4) * (3 * v) +
    (admissible_polynomial_family_estimate (transform_germ_unique dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
  have short : ∀ I β, β ∉ I →
      eta_100 (V I ⊓ Sub.transform_submodule_2 (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤ c :=
    fun I β hβ => (block p ι dep n a e σ S I β hβ).trans
      (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (h_mem_1099 I) (Real.exp_pos _).le) le_rfl) le_rfl)
  have chain := (list_transform_le_of_nodup V (fun β => S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) c short
    (fun I β hβ => weighted_interval_submodule_transform S.Z.toPolynomialMonodromyData _ _ _ I β hβ) _
    (Finset.nodup_toList Finset.univ) ∅ (by simp)).1
  have cauchy_kernel_comparison : eta_100 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊) ≤
      Fintype.card (RelationTerm dep) * c := by
    have box_mono : S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ≤ V ∅ := by
      refine S.Z.G.span_mono_of_nonzero_mem fun t ht _ β' => ?_
      simpa using ht β'
    refine (ratio_multiplier_mono (inf_le_inf_right _ box_mono)).trans (chain.trans_eq ?_)
    rw [Finset.length_toList, Finset.card_univ]
  have hx : Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (RelationTerm dep)) ≤ 1 := by
    calc Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (RelationTerm dep))
        ≤ Real.exp (-(a - 1) ^ 2 / 4) * Real.exp ((a - 1) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left S.sizes.tail.2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hb : (0 : ℝ) ≤ Fintype.card (RelationTerm dep) := Nat.cast_nonneg _
  have h₁ : (Fintype.card (RelationTerm dep) : ℝ) * (Real.exp (-(a - 1) ^ 2 / 4) * (3 * v)) ≤ v / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hx hv₀]
  have h₂ : (Fintype.card (RelationTerm dep) : ℝ) *
      (admissible_polynomial_family_estimate (transform_germ_unique dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} ≤ Fintype.card (RelationTerm dep) * (1 / σ) :=
    mul_le_mul_of_nonneg_left htail hb
  have h₃ : (Fintype.card (RelationTerm dep) : ℝ) * c ≤
      v / 2 + 3 / 2 * (Fintype.card (RelationTerm dep) : ℝ) / σ := by
    have e₁ : (Fintype.card (RelationTerm dep) : ℝ) * (1 / σ) = Fintype.card (RelationTerm dep) / σ := by ring
    have e₂ : (Fintype.card (RelationTerm dep) : ℝ) * (1 / (2 * σ)) = Fintype.card (RelationTerm dep) / σ / 2 := by
      ring
    have e₃ : 3 / 2 * (Fintype.card (RelationTerm dep) : ℝ) / σ =
        3 / 2 * (Fintype.card (RelationTerm dep) / σ) := by ring
    simp only [c, mul_add]
    linarith
  linarith

end w_arith.PrimeSumEstimates

module

public import P.SpecializationDistEstimate_M40097
public import P.ChainOfFilteredSubmodule_M03198
public import P.ExistsUniformAffineRelationBound_M37909
public import P.ChainOfFilteredSubmodule_M77573
public import P.ExistsExtremaOfBoundedZpow_M44628
public import P.NumField_Measure_M33908
public import P.HomogeneousGradientEstimate_M68773

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_10
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem relative_differential_data_split (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r₁ r₂ : ℕ) (F F' : ℕ → PolynomialListBounds L) (n Q : ℕ) [NeZero Q], SmoothHomogeneousPresentation E m r₁ r₂ F F' → (∃ e, Q = E.P ^ e) →
      E.RelativeDifferentialPointData m (r₁ + r₂) Q → E.RelativeDifferentialPointData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.RelativeDifferentialPointData m (r₁ + r₂) (Q * E.Υ ^ 4) →
      SmallRangeSequence E.w E.sc m Q → SmallRangeSequence E.w E.sc m (Q * E.Υ ^ 2) → ((n + r₂ + 1 : ℕ) : ℝ) ≤ E.Z ^ κ →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : ∀ _ : ι, characteristic_locus → mem_of_coordinate_extension E.w.D Q), Fintype.card ι = n →
        E.coordinate_extension_condition X → E.polynomial_family_statistic F F' (fun _ => (r₁, r₂)) (fun _ => Q) X ≤
          4 * n * (r₁ + 1) * (r₂ + 1) ^ 2 * (3 * (E.Z ^ k)⁻¹) := by
  intro κ k
  obtain ⟨isa_101, hA⟩ := option_polynomial_family_estimate hH κ k
  obtain ⟨nat_matrix_to_real, hR⟩ := polynomial_list_coordinate_bound hH κ k
  obtain ⟨continuous_dbar_norm_sq_sum, hD⟩ := exists_uniform_affine_relation_bound_1 hH κ k
  obtain ⟨cS, hS⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.swap hH κ k
  obtain ⟨coordinate_transform, hB⟩ := bound hH κ
  refine ⟨max (max isa_101 nat_matrix_to_real) (max (max continuous_dbar_norm_sq_sum cS) coordinate_transform), fun E hE => ?_⟩
  have h_loc_3274 : E.AffineRelationSystem isa_101 := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AffineRelationSystem.mono (le_trans (le_max_left isa_101 nat_matrix_to_real) (le_max_left _ _)) hE
  have h_loc_3017 : E.AffineRelationSystem nat_matrix_to_real := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AffineRelationSystem.mono (le_trans (le_max_right isa_101 nat_matrix_to_real) (le_max_left _ _)) hE
  have h_le_1681 : E.AffineRelationSystem continuous_dbar_norm_sq_sum :=
    ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AffineRelationSystem.mono (le_trans (le_trans (le_max_left continuous_dbar_norm_sq_sum cS) (le_max_left _ coordinate_transform)) (le_max_right _ _)) hE
  have h_mem_1776 : E.AffineRelationSystem cS :=
    ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AffineRelationSystem.mono (le_trans (le_trans (le_max_right continuous_dbar_norm_sq_sum cS) (le_max_left _ coordinate_transform)) (le_max_right _ _)) hE
  have h_loc_9518 : E.AffineRelationSystem coordinate_transform := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AffineRelationSystem.mono (le_trans (le_max_right _ coordinate_transform) (le_max_right _ _)) hE
  intro m r₁ r₂ F F' n Q _ h_loc_24702 hQ analytic_differentiability_3 h_arg_3304 h_arg_3352 h_loc_19459 h_arg_3975 hN ι _ _ X hcard hX
  obtain ⟨hm1, h_loc_17113, hmn, hlo_128, integral_finset, finite_group_eq, h_mem_380⟩ := id h_loc_24702
  have prime_bound_le : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith [E.number_field_measure_eq]) k)
  have h_loc_2223 : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ),
      Multiset.card (∑ z, ({t z} : Multiset (ℕ × ℕ))) = Fintype.card ν := by
    intro ν _ t
    classical
    have key : ∀ s : Finset ν, Multiset.card (∑ z ∈ s, ({t z} : Multiset (ℕ × ℕ))) = s.card := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a s ha ih
        rw [Finset.sum_insert ha, Multiset.card_add, ih, Finset.card_insert_of_notMem ha, Multiset.card_singleton]
        ring
    rw [key, Finset.card_univ]
  have h_loc_4136 : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (z : ν), t z ∈ ∑ z', ({t z'} : Multiset (ℕ × ℕ)) :=
    fun ν _ t z => Multiset.mem_sum.mpr ⟨z, Finset.mem_univ _, Multiset.mem_singleton_self _⟩
  have hPl : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (M : Multiset (ℕ × ℕ)),
      (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M → ExtendedRiemannHypothesis_1.WeightedMultiset.AuxiliarySizeBounds r₁ r₂ (n + r₂ + 1) M →
        MarkedSubalgebraFamily E m r₁ r₂ t (fun _ => Q) := by
    intro ν _ t M hs hF
    refine ⟨fun z => hF.1 _ ?_, fun _ => analytic_differentiability_3, fun _ => h_loc_19459⟩
    rw [← hs]
    exact h_loc_4136 ν t z
  have h_loc_24121 : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (M : Multiset (ℕ × ℕ)),
      (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M → ExtendedRiemannHypothesis_1.WeightedMultiset.AuxiliarySizeBounds r₁ r₂ (n + r₂ + 1) M →
        (Fintype.card ν : ℝ) ≤ E.Z ^ κ := by
    intro ν _ t M hs hF
    have h1 : Fintype.card ν ≤ n + r₂ + 1 := by rw [← h_loc_2223 ν t, hs]; exact hF.2
    calc (Fintype.card ν : ℝ) ≤ ((n + r₂ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ E.Z ^ κ := hN
  have h_loc_5580 : ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (f : ν → ℕ × ℕ) (a : ν) (b : ℕ × ℕ),
      (∑ z, ({Function.update f a b z} : Multiset (ℕ × ℕ))) + {f a} = (∑ z, ({f z} : Multiset (ℕ × ℕ))) + {b} := by
    intro ν _ _ f a b
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun z => ({Function.update f a b z} : Multiset (ℕ × ℕ))) a,
      Fintype.sum_eq_add_sum_subtype_ne (fun z => ({f z} : Multiset (ℕ × ℕ))) a]
    have hr : (∑ z : {z // z ≠ a}, ({Function.update f a b z.1} : Multiset (ℕ × ℕ))) =
        ∑ z : {z // z ≠ a}, ({f z.1} : Multiset (ℕ × ℕ)) :=
      Finset.sum_congr rfl fun z _ => by rw [Function.update_of_ne z.2]
    simp only [Function.update_self]
    rw [hr]
    abel
  let Val : Multiset (ℕ × ℕ) → Set ℝ := fun M => {v | ∃ (ν : Type) (_ : Fintype ν) (_ : DecidableEq ν)
    (t : ν → ℕ × ℕ) (Y : ∀ _ : ν, characteristic_locus → mem_of_coordinate_extension E.w.D Q), (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M ∧ E.coordinate_extension_condition Y ∧
      v = E.polynomial_family_statistic F F' t (fun _ => Q) Y}
  have hNe : ∀ M, (Val M).Nonempty := by
    intro M
    refine Multiset.induction_on M ?_ ?_
    · exact ⟨_, Empty, inferInstance, inferInstance, fun z => z.elim, fun z => z.elim, by simp,
        coordinate_extension_2 E _ _, rfl⟩
    · intro a M ih
      obtain ⟨v, ν, _, _, t, Y, hs, hY, -⟩ := ih
      obtain ⟨Y', hY', -⟩ := exists_extrema_of_bounded_zpow E (fun _ => Q) Y hY
      refine ⟨_, Option ν, inferInstance, inferInstance, fun z => Option.elim z a t, Y', ?_, hY', rfl⟩
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, hs, Multiset.singleton_add]
  obtain ⟨C, hC⟩ := hB E h_loc_9518 m r₁ r₂ F F' h_loc_24702
  have h_le_2249 : ∀ M, ExtendedRiemannHypothesis_1.WeightedMultiset.AuxiliarySizeBounds r₁ r₂ (n + r₂ + 1) M → BddAbove (Val M) := by
    intro M hF
    refine ⟨C, ?_⟩
    rintro v ⟨ν, _, _, t, Y, hs, hY, rfl⟩
    exact hC t (fun _ => Q) Y (h_loc_24121 ν t M hs hF) (hPl ν t M hs hF) hY
  let φ : Multiset (ℕ × ℕ) → ℝ := fun M => sSup (Val M) - sSup (Val 0)
  have hcmp : ∀ A B : Multiset (ℕ × ℕ), ExtendedRiemannHypothesis_1.WeightedMultiset.AuxiliarySizeBounds r₁ r₂ (n + r₂ + 1) B → ∀ ε : ℝ,
      (∀ v ∈ Val A, ∃ w ∈ Val B, v ≤ w + ε) → φ A ≤ φ B + ε := by
    intro A B h_le_6850 ε h
    have h' : sSup (Val A) ≤ sSup (Val B) + ε := csSup_le (hNe A) fun v wed_100 => by
      obtain ⟨w, hw, hvw⟩ := h v wed_100
      linarith [le_csSup (h_le_2249 B h_le_6850) hw]
    show sSup (Val A) - sSup (Val 0) ≤ sSup (Val B) - sSup (Val 0) + ε
    linarith
  have h_loc_10374 : ∀ (t : ℕ × ℕ) (M : Multiset (ℕ × ℕ)), ExtendedRiemannHypothesis_1.WeightedMultiset.AuxiliarySizeBounds r₁ r₂ (n + r₂ + 1) (t ::ₘ M) →
      ExtendedRiemannHypothesis_1.WeightedMultiset.AuxiliarySizeBounds r₁ r₂ (n + r₂ + 1) M := fun t M hF =>
    ⟨fun s hs => hF.1 s (Multiset.mem_cons_of_mem hs), by have := hF.2; rw [Multiset.card_cons] at this; omega⟩
  have log_height_add_le_of_finrank_le : ∀ M t, ExtendedRiemannHypothesis_1.WeightedMultiset.AuxiliarySizeBounds r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + 3 * (E.Z ^ k)⁻¹ := by
    intro M t hF
    apply hcmp M (t ::ₘ M) hF
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨Y', hY', ring_hom_ext_of_surjective_mod⟩ := exists_extrema_of_bounded_zpow E (fun _ => Q) Y hY
    have hs' : (∑ z, ({Option.elim z t tt} : Multiset (ℕ × ℕ))) = t ::ₘ M := by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, hs, Multiset.singleton_add]
    refine ⟨_, ⟨Option ν, inferInstance, inferInstance, fun z => Option.elim z t tt, Y', hs', hY', rfl⟩, ?_⟩
    have h_loc_7458 : (fun z => Y' (some z)) = Y := funext ring_hom_ext_of_surjective_mod
    subst h_loc_7458
    have h : E.polynomial_family_statistic F F' tt (fun _ => Q) (fun z => Y' (some z)) ≤
        E.polynomial_family_statistic F F' (fun z => Option.elim z t tt) (fun _ => Q) Y' + (E.Z ^ k)⁻¹ :=
      hA E h_loc_3274 m r₁ r₂ F F' (fun z => Option.elim z t tt) (fun _ => Q) Y'
        (h_loc_24121 (Option ν) _ _ hs' hF) h_loc_24702 (hPl (Option ν) _ _ hs' hF) hY'
    linarith
  have h_loc_874 : ∀ M t, ExtendedRiemannHypothesis_1.WeightedMultiset.AuxiliarySizeBounds r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) →
      φ (t ::ₘ M) ≤ φ M + 3 * (E.Z ^ k)⁻¹ := by
    intro M t hF h0
    apply hcmp (t ::ₘ M) M (h_loc_10374 t M hF)
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨x, -, hx⟩ := Multiset.mem_sum.mp
      (show t ∈ ∑ z, ({tt z} : Multiset (ℕ × ℕ)) by rw [hs]; exact Multiset.mem_cons_self t M)
    rw [Multiset.mem_singleton] at hx
    have hs' : (∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ))) = M := by
      have h2 := Fintype.sum_eq_add_sum_subtype_ne (fun z => ({tt z} : Multiset (ℕ × ℕ))) x
      rw [hs, ← hx, ← Multiset.singleton_add] at h2
      exact (add_left_cancel h2).symm
    refine ⟨_, ⟨{z // z ≠ x}, inferInstance, inferInstance, fun z => tt z.1, fun z => Y z.1, hs',
      coordinate_extension_erase E (fun _ => Q) Y hY x, rfl⟩, ?_⟩
    have h : E.polynomial_family_statistic F F' tt (fun _ => Q) Y ≤
        E.polynomial_family_statistic F F' (fun z : {z // z ≠ x} => tt z.1) (fun _ => Q) (fun z => Y z.1) + (E.Z ^ k)⁻¹ :=
      hR E h_loc_3017 m r₁ r₂ F F' tt (fun _ => Q) Y x (h_loc_24121 ν tt _ hs hF) h_loc_24702 (hPl ν tt _ hs hF) hY
        (by rw [← hx]; exact h0)
    linarith
  have h_le_468 : E.Υ ≠ 0 := by
    unfold ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.Υ
    exact pow_ne_zero _ (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) E.five_le_of_matrix_bound))
  have h_le_3344 : Q * E.Υ ^ 2 ≠ 0 := mul_ne_zero (NeZero.ne Q) (pow_ne_zero _ h_le_468)
  have hswap : ∀ M i j, ExtendedRiemannHypothesis_1.WeightedMultiset.AuxiliarySizeBounds r₁ r₂ (n + r₂ + 1) ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + 3 * (E.Z ^ k)⁻¹ := by
    intro M i j hF
    have ha := hF.1 _ (Multiset.mem_cons_self _ _)
    have h_le_6850 : ExtendedRiemannHypothesis_1.WeightedMultiset.AuxiliarySizeBounds r₁ r₂ (n + r₂ + 1) ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) := by
      have harnack_imaginary_part : i + 1 ≤ r₁ := ha.1
      have polynomial_differentiation : j + 1 ≤ r₂ := ha.2
      refine ⟨fun s hs => ?_, by have := hF.2; simp only [Multiset.card_cons] at this ⊢; omega⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact ⟨harnack_imaginary_part, by show j ≤ r₂; omega⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact ⟨by show i ≤ r₁; omega, polynomial_differentiation⟩
      · exact hF.1 s (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs))
    apply hcmp _ _ h_le_6850
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨x, -, hx⟩ := Multiset.mem_sum.mp
      (show (i + 1, j + 1) ∈ ∑ z, ({tt z} : Multiset (ℕ × ℕ)) by rw [hs]; exact Multiset.mem_cons_self _ _)
    rw [Multiset.mem_singleton] at hx
    have h_mem_588 : (∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ))) = (i, j) ::ₘ M := by
      have h2 := Fintype.sum_eq_add_sum_subtype_ne (fun z => ({tt z} : Multiset (ℕ × ℕ))) x
      rw [hs, ← hx, ← Multiset.singleton_add] at h2
      exact (add_left_cancel h2).symm
    obtain ⟨⟨y, hyx⟩, -, hy⟩ := Multiset.mem_sum.mp
      (show (i, j) ∈ ∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ)) by rw [h_mem_588]; exact Multiset.mem_cons_self _ _)
    rw [Multiset.mem_singleton] at hy
    have hy' : tt y = (i, j) := hy.symm
    have hxy : x ≠ y := fun h => hyx h.symm
    obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ν → ℕ, q₁ = Function.update (fun _ => Q) x (Q * E.Υ ^ 2) := ⟨_, rfl⟩
    have h_loc_9753 : q₁ x = Q * E.Υ ^ 2 := by rw [hq₁, Function.update_self]
    have h_ne_1 : ∀ z, z ≠ x → q₁ z = Q := fun z hz => by rw [hq₁, Function.update_of_ne hz]
    haveI : ∀ z, NeZero (q₁ z) := fun z => ⟨by
      by_cases h : z = x
      · rw [h, h_loc_9753]; exact h_le_3344
      · rw [h_ne_1 z h]; exact NeZero.ne Q⟩
    have h_loc_24984 := hPl ν tt _ hs hF
    have h_loc_401 : ∀ z, E.RelativeDifferentialPointData m (r₁ + r₂) (q₁ z) := fun z => by
      by_cases h : z = x
      · rw [h, h_loc_9753]; exact h_arg_3304
      · rw [h_ne_1 z h]; exact analytic_differentiability_3
    have h_loc_5614 : ∀ z, SmallRangeSequence E.w E.sc m (q₁ z) := fun z => by
      by_cases h : z = x
      · rw [h, h_loc_9753]; exact h_arg_3975
      · rw [h_ne_1 z h]; exact h_loc_19459
    have h_loc_18897 : MarkedSubalgebraFamily E m r₁ r₂ tt q₁ := ⟨h_loc_24984.1, h_loc_401, h_loc_5614⟩
    have h_le_7643 := h_loc_24121 ν tt _ hs hF
    obtain ⟨Y₁, h_loc_480, h1⟩ := hD E h_le_1681 m r₁ r₂ F F' tt (fun _ => Q) q₁ Y h_le_7643 h_loc_24702 h_loc_24984 h_loc_18897 hY
    obtain ⟨t₂, ht₂⟩ : ∃ t₂ : ν → ℕ × ℕ, t₂ = Function.update (Function.update tt x (i + 1, j)) y (i, j + 1) :=
      ⟨_, rfl⟩
    have h2 := hS E h_mem_1776 m r₁ r₂ F F' tt x y i j Q q₁ Y₁ h_le_7643 hm1 h_loc_17113 hmn hlo_128 integral_finset finite_group_eq h_mem_380 hxy hx.symm hy'
      h_loc_24984.1 hQ analytic_differentiability_3 h_arg_3304 h_arg_3352 h_loc_9753 h_ne_1 h_loc_5614 h_loc_480
    rw [← ht₂] at h2
    have h_loc_16756 : (∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) = (i + 1, j) ::ₘ (i, j + 1) ::ₘ M := by
      have e1 := h_loc_5580 ν tt x (i + 1, j)
      have e2 := h_loc_5580 ν (Function.update tt x (i + 1, j)) y (i, j + 1)
      rw [Function.update_of_ne hxy.symm, hy', ← ht₂] at e2
      rw [← hx, hs] at e1
      apply add_right_cancel (b := ({(i, j)} : Multiset (ℕ × ℕ)) + {(i + 1, j + 1)})
      calc (∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) + ({(i, j)} + {(i + 1, j + 1)})
          = ((∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) + {(i, j)}) + {(i + 1, j + 1)} := (add_assoc _ _ _).symm
        _ = (∑ z, ({Function.update tt x (i + 1, j) z} : Multiset (ℕ × ℕ))) + {(i, j + 1)} + {(i + 1, j + 1)} := by
          rw [e2]
        _ = ((∑ z, ({Function.update tt x (i + 1, j) z} : Multiset (ℕ × ℕ))) + {(i + 1, j + 1)}) + {(i, j + 1)} :=
          add_right_comm _ _ _
        _ = ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) + {(i + 1, j)} + {(i, j + 1)} := by rw [e1]
        _ = (i + 1, j) ::ₘ (i, j + 1) ::ₘ M + ({(i, j)} + {(i + 1, j + 1)}) := by
          simp only [← Multiset.singleton_add]
          abel
    have h_loc_16340 : MarkedSubalgebraFamily E m r₁ r₂ t₂ (fun _ => Q) := hPl ν t₂ _ h_loc_16756 h_le_6850
    have h_loc_2081 : MarkedSubalgebraFamily E m r₁ r₂ t₂ q₁ := ⟨h_loc_16340.1, h_loc_401, h_loc_5614⟩
    obtain ⟨Y₂, h_loc_1239, h3⟩ := hD E h_le_1681 m r₁ r₂ F F' t₂ q₁ (fun _ => Q) Y₁ h_le_7643 h_loc_24702 h_loc_2081 h_loc_16340 h_loc_480
    refine ⟨_, ⟨ν, inferInstance, inferInstance, t₂, Y₂, h_loc_16756, h_loc_1239, rfl⟩, ?_⟩
    linarith
  have h_le_170 : φ 0 = 0 := sub_self _
  have aev_102 := ExtendedRiemannHypothesis_1.WeightedMultiset.multiset_height_step_bound r₁ r₂ n (3 * (E.Z ^ k)⁻¹) (by positivity) φ h_le_170 log_height_add_le_of_finrank_le h_loc_874 hswap
  have h_loc_544 : (∑ _z : ι, ({(r₁, r₂)} : Multiset (ℕ × ℕ))) = n • {(r₁, r₂)} := by
    rw [Finset.sum_const, Finset.card_univ, hcard]
  have hFn : ExtendedRiemannHypothesis_1.WeightedMultiset.AuxiliarySizeBounds r₁ r₂ (n + r₂ + 1) (n • {(r₁, r₂)}) := by
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [← h_loc_544] at hs
      obtain ⟨_, -, hs⟩ := Multiset.mem_sum.mp hs
      rw [Multiset.mem_singleton] at hs
      subst hs
      exact ⟨le_rfl, le_rfl⟩
    · rw [Multiset.card_nsmul, Multiset.card_singleton]
      omega
  have hmem : E.polynomial_family_statistic F F' (fun _ => (r₁, r₂)) (fun _ => Q) X ∈ Val (n • {(r₁, r₂)}) :=
    ⟨ι, inferInstance, inferInstance, _, X, h_loc_544, hX, rfl⟩
  have hle := le_csSup (h_le_2249 _ hFn) hmem
  have h_le_5494 : sSup (Val 0) ≤ 0 := by
    refine csSup_le (hNe 0) ?_
    rintro v ⟨ν, _, _, t, Y, hs, -, rfl⟩
    have h0 : Fintype.card ν = 0 := by rw [← h_loc_2223 ν t, hs, Multiset.card_zero]
    haveI : IsEmpty ν := Fintype.card_eq_zero_iff.mp h0
    rw [polynomial_family_statistic_empty]
  have h_loc_12324 : φ (n • {(r₁, r₂)}) = sSup (Val (n • {(r₁, r₂)})) - sSup (Val 0) := rfl
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_10

end

import P.IsSubadditiveDegree_M76460
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.independent_family_height_approximation

open Module IntermediateFieldIndependence_2
open scoped NNReal

theorem sum_positive_parts_le (s : ℕ → ℝ) (n : ℕ) (k c : ℝ) (hc : 0 ≤ c)
    (hmono : ∀ i, i + 1 < n → s (i + 1) ≤ s i + c)
    (hpre : ∀ j ≤ n, ∑ i ∈ Finset.range j, s i ≤ k) :
    ∑ i ∈ Finset.range n, max 0 (s i) ≤ k + n * n * c := by
  classical
  by_cases h : ∃ j, j < n ∧ s j < 0
  · have hj : Nat.find h < n ∧ s (Nat.find h) < 0 := Nat.find_spec h
    set j := Nat.find h
    have hlt : ∀ i < j, 0 ≤ s i := fun i hi => by
      have := Nat.find_min h hi
      push Not at this
      exact this (hi.trans hj.1)
    have h_le_7551 : ∀ i, j ≤ i → i < n → s i ≤ s j + ((i - j : ℕ) : ℝ) * c := by
      intro i hji
      induction i, hji using Nat.le_induction with
      | base => intro _; simp
      | succ i hji ih =>
        intro combine_arithmetic_bounds
        have h1 := hmono i combine_arithmetic_bounds
        have h2 := ih (by omega)
        have h3 : ((i + 1 - j : ℕ) : ℝ) = ((i - j : ℕ) : ℝ) + 1 := by
          rw [show i + 1 - j = (i - j) + 1 by omega]; push_cast; ring
        rw [h3]; linarith
    rw [← Finset.sum_range_add_sum_Ico _ hj.1.le]
    have h1 : ∑ i ∈ Finset.range j, max 0 (s i) = ∑ i ∈ Finset.range j, s i :=
      Finset.sum_congr rfl fun i hi => max_eq_right (hlt i (Finset.mem_range.1 hi))
    have h2 : ∑ i ∈ Finset.Ico j n, max 0 (s i) ≤ ∑ _i ∈ Finset.Ico j n, (n * c : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hji, combine_arithmetic_bounds⟩ := Finset.mem_Ico.1 hi
      have hg := h_le_7551 i hji combine_arithmetic_bounds
      have hb : ((i - j : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : i - j ≤ n)
      have hb' := mul_le_mul_of_nonneg_right hb hc
      exact max_le (by positivity) (by linarith [hj.2])
    have h3 : ∑ _i ∈ Finset.Ico j n, (n * c : ℝ) ≤ n * (n * c) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h4 := hpre j hj.1.le
    rw [h1]
    nlinarith
  · push Not at h
    have h1 : ∑ i ∈ Finset.range n, max 0 (s i) = ∑ i ∈ Finset.range n, s i :=
      Finset.sum_congr rfl fun i hi => max_eq_right (h i (Finset.mem_range.1 hi))
    rw [h1]
    have h2 := hpre n le_rfl
    have h3 : 0 ≤ (n : ℝ) * n * c := by positivity
    linarith

theorem range_fin_eq_image_lt {V : Type} (e : ℕ → V) (i : ℕ) : Set.range (fun j : Fin i => e j) = e '' {j | j < i} := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, j.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

variable (Ω) in
def sequence_span (e : ℕ → V) (i : ℕ) : Submodule Ω V := Submodule.span Ω (e '' {j | j < i})

theorem sequence_span_zero (e : ℕ → V) : sequence_span Ω e 0 = ⊥ := by simp [sequence_span]

theorem sequence_span_succ (e : ℕ → V) (i : ℕ) : sequence_span Ω e (i + 1) = sequence_span Ω e i ⊔ Ω ∙ e i := by
  have : e '' {j | j < i + 1} = insert (e i) (e '' {j | j < i}) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact Or.inr ⟨j, h, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨i, Nat.lt_succ_self i, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
  rw [sequence_span, sequence_span, this, Submodule.span_insert, sup_comm]

theorem sequence_span_mono (e : ℕ → V) {i j : ℕ} (h : i ≤ j) : sequence_span Ω e i ≤ sequence_span Ω e j :=
  Submodule.span_mono (Set.image_mono fun _ hx => lt_of_lt_of_le hx h)

theorem sequence_span_congr {e e' : ℕ → V} {i : ℕ} (h : ∀ j < i, e j = e' j) : sequence_span Ω e i = sequence_span Ω e' i := by
  simp only [sequence_span]
  congr 1
  exact Set.image_congr fun j hj => h j hj

theorem sequence_span_le {e : ℕ → V} {i : ℕ} {W : Submodule Ω V} (h : ∀ j < i, e j ∈ W) : sequence_span Ω e i ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact h j hj)

theorem finrank_sequence_span {e : ℕ → V} {i : ℕ} (h : LinearIndependent Ω (fun j : Fin i => e j)) :
    finrank Ω (sequence_span Ω e i) = i := by
  rw [sequence_span, ← range_fin_eq_image_lt, finrank_span_eq_card h, Fintype.card_fin]

theorem linear_independent_initial_segment {e : ℕ → V} {i m : ℕ} (h : LinearIndependent Ω (fun j : Fin m => e j)) (hi : i ≤ m) :
    LinearIndependent Ω (fun j : Fin i => e j) :=
  h.comp (Fin.castLE hi) (Fin.castLE_injective hi)

theorem exists_independent_sequence_in_submodule (W : Submodule Ω V) [FiniteDimensional Ω W] (d : Submodule Ω V → ℝ) (k δ : ℝ)
    (hk : ∀ U ≤ W, d U ≤ k) (hδ : 0 < δ) : ∀ m ≤ finrank Ω W, ∃ e : ℕ → V, (∀ i < m, e i ∈ W) ∧
      LinearIndependent Ω (fun i : Fin m => e i) ∧
      ∀ i < m, ∀ v ∈ W, v ∉ sequence_span Ω e i → d (sequence_span Ω e i ⊔ Ω ∙ v) ≤ d (sequence_span Ω e (i + 1)) + δ := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨0, by simp, linearIndependent_empty_type, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨e, hW, hli, hmax⟩ := ih (by omega)
    have h_le_4083 : sequence_span Ω e m ≤ W := sequence_span_le hW
    have hlt : sequence_span Ω e m < W := by
      refine lt_of_le_of_ne h_le_4083 fun h => ?_
      have := finrank_sequence_span hli
      rw [h] at this
      omega
    obtain ⟨v₀, h_arg_10454, h_arg_14613⟩ := SetLike.exists_of_lt hlt
    let S : Set ℝ := {x | ∃ v ∈ W, v ∉ sequence_span Ω e m ∧ x = d (sequence_span Ω e m ⊔ Ω ∙ v)}
    have hS : S.Nonempty := ⟨_, v₀, h_arg_10454, h_arg_14613, rfl⟩
    have h_le_6888 : BddAbove S := ⟨k, by
      rintro _ ⟨v, wed_100, -, rfl⟩
      exact hk _ (sup_le h_le_4083 ((Submodule.span_singleton_le_iff_mem _ _).2 wed_100))⟩
    obtain ⟨_, ⟨v, h_le_18, h_lt_65, rfl⟩, wed_100⟩ := exists_lt_of_lt_csSup hS (sub_lt_self (sSup S) hδ)
    have valuation_transfer_of_weights : ∀ i < m, Function.update e m v i = e i := fun i hi =>
      Function.update_of_ne (Nat.ne_of_lt hi) _ _
    have hnew : Function.update e m v m = v := Function.update_self _ _ _
    have hpre : ∀ i ≤ m, sequence_span Ω (Function.update e m v) i = sequence_span Ω e i := fun i hi =>
      sequence_span_congr fun j hj => valuation_transfer_of_weights j (by omega)
    refine ⟨Function.update e m v, fun i hi => ?_, ?_, fun i hi u hu hnot => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [valuation_transfer_of_weights i hi]; exact hW i hi
      · rw [hnew]; exact h_le_18
    · have h_loc_24996 : (fun i : Fin (m + 1) => Function.update e m v i) =
          Fin.snoc (fun i : Fin m => e i) v := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          exact valuation_transfer_of_weights i i.2
      rw [h_loc_24996]
      refine linearIndependent_finSnoc.2 ⟨hli, ?_⟩
      rw [range_fin_eq_image_lt]
      exact h_lt_65
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hpre i hi.le] at hnot ⊢
        rw [hpre (i + 1) hi]
        exact hmax i hi u hu hnot
      · rw [hpre i le_rfl] at hnot ⊢
        rw [sequence_span_succ, hpre i le_rfl, hnew]
        have := le_csSup h_le_6888 ⟨u, hu, hnot, rfl⟩
        linarith

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.independent_family_height_approximation

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.independent_family_height_approximation

open Module IntermediateFieldIndependence_2
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem adapted_coordinate_mem (U : Submodule Ω V) (j : Fin (finrank Ω U)) : exists_valuation_adapted_coordinates U j ∈ U := by
  unfold exists_valuation_adapted_coordinates
  split_ifs <;> simp

theorem weighted_subspace_height_congr {ν ν' : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {U : Submodule Ω V}
    (h : ∀ b, ∀ x ∈ U, ν b x = ν' b x) : weighted_subspace_height ν U = weighted_subspace_height ν' U := by
  unfold weighted_subspace_height compact_chart_density_gluing
  congr 1
  funext b
  congr 2
  funext g
  exact Finset.prod_congr rfl fun i _ =>
    h b _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (adapted_coordinate_mem U j))

theorem weighted_subspace_height_bot (exi_136 : ValuationActionHypotheses L t) (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) : weighted_subspace_height ν (⊥ : Submodule Ω V) = 0 := by
  have h : ∀ (r : ℕ) (e : Fin r → V) (b : AbsoluteValueExtensionPoint L t), r = 0 → compact_chart_density_gluing Ω (ν b) e = 1 := by
    rintro r e b rfl
    simp [compact_chart_density_gluing]
  calc weighted_subspace_height ν (⊥ : Submodule Ω V) = mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L t => eta_100 (b.1 1)) := by
        unfold weighted_subspace_height
        congr 1
        funext b
        rw [h _ _ b (finrank_bot Ω V), map_one]
    _ = 0 := (exi_136.product 1 one_ne_zero).2

theorem nonempty_kernel_quotient_equiv {V' : Type} [AddCommGroup V'] [Module Ω V'] (ν : V → ℝ≥0) (f : V →ₗ[Ω] V')
    {W₁ W₂ : Submodule Ω V} (h12 : W₁ ≤ W₂) (hk : W₂ ⊓ LinearMap.ker f ≤ W₁) {y : V'}
    (hy : y ∈ W₁.map f) : exists_factor_cyclic_quotient ν f W₁ y = exists_factor_cyclic_quotient ν f W₂ y := by
  obtain ⟨w, hw, rfl⟩ := hy
  unfold exists_factor_cyclic_quotient
  congr 1
  ext s
  constructor
  · rintro ⟨v, wed_100, hfv, rfl⟩
    exact ⟨v, h12 wed_100, hfv, rfl⟩
  · rintro ⟨v, wed_100, hfv, rfl⟩
    refine ⟨v, ?_, hfv, rfl⟩
    have : v - w ∈ W₂ ⊓ LinearMap.ker f :=
      Submodule.mem_inf.2 ⟨W₂.sub_mem wed_100 (h12 hw), LinearMap.mem_ker.2 (by rw [map_sub, hfv, sub_self])⟩
    simpa using W₁.add_mem (hk this) hw

theorem witt_level_representation_bound (la : ValuationNormMeanHypotheses) (hb : TrivialPolynomialReduction L t) {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {W : Submodule Ω V}
    (hA : is_bounded_subspace ν W) {δ : ℝ} (hδ : 0 < δ) {e : ℕ → V} {i : ℕ} (hW : sequence_span Ω e (i + 1 + 1) ≤ W)
    (hli : LinearIndependent Ω (fun j : Fin (i + 1 + 1) => e j))
    (hmax : ∀ v ∈ W, v ∉ sequence_span Ω e i → weighted_subspace_height ν (sequence_span Ω e i ⊔ Ω ∙ v) ≤ weighted_subspace_height ν (sequence_span Ω e (i + 1)) + δ) :
    weighted_subspace_height ν (sequence_span Ω e (i + 1 + 1)) - weighted_subspace_height ν (sequence_span Ω e (i + 1)) ≤
      weighted_subspace_height ν (sequence_span Ω e (i + 1)) - weighted_subspace_height ν (sequence_span Ω e i) + 4 * δ := by
  set A := sequence_span Ω e i
  set A₂ := sequence_span Ω e (i + 1 + 1)
  have h_le_3227 : A ≤ A₂ := sequence_span_mono e (by omega)
  have D := la.degree L Ω t hb V (V ⧸ A) V
  have D' := la.degree L Ω t hb (V ⧸ A) V V
  have hA₂ : is_bounded_subspace ν A₂ := D.sub ν W A₂ hA hW
  have exists_det_difference_representation : A₂ ⊓ LinearMap.ker A.mkQ = A := by rw [Submodule.ker_mkQ]; exact inf_eq_right.2 h_le_3227
  obtain ⟨hq, exists_weighted_homogeneous_monic_relation⟩ := D.derivation_ratio_eq_shift ν A.mkQ A₂ hA₂
  rw [exists_det_difference_representation] at exists_weighted_homogeneous_monic_relation
  have : FiniteDimensional Ω A₂ := FiniteDimensional.span_of_finite Ω ((Set.finite_lt_nat _).image e)
  have hfin : finrank Ω (A₂.map A.mkQ) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker (A.mkQ.domRestrict A₂)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
      (Submodule.comapSubtypeEquivOfLe h_le_3227).finrank_eq, finrank_sequence_span hli,
      finrank_sequence_span (linear_independent_initial_segment hli (by omega))] at h
    omega
  have eva_108 : A₂.map A.mkQ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hfin
    omega
  obtain ⟨y, hy, hy0, h_loc_18716⟩ := D'.small _ _ δ hq eva_108 hδ
  obtain ⟨v, h_arg_6454, rfl⟩ := hy
  have h_lt_65 : v ∉ A := fun h => hy0 (by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact h)
  have h_le_18 : v ∈ W := hW h_arg_6454
  have h_mem_1894 : A ⊔ Ω ∙ v ≤ W := sup_le (h_le_3227.trans hW) ((Submodule.span_singleton_le_iff_mem _ _).2 h_le_18)
  have h_le_153 : A ⊔ Ω ∙ v ≤ A₂ := sup_le h_le_3227 ((Submodule.span_singleton_le_iff_mem _ _).2 h_arg_6454)
  have hB : is_bounded_subspace ν (A ⊔ Ω ∙ v) := D.sub ν W _ hA h_mem_1894
  obtain ⟨-, h_loc_9944⟩ := D.derivation_ratio_eq_shift ν A.mkQ _ hB
  have h_loc_25014 : (A ⊔ Ω ∙ v) ⊓ LinearMap.ker A.mkQ = A := by
    rw [Submodule.ker_mkQ]; exact inf_eq_right.2 le_sup_left
  rw [h_loc_25014] at h_loc_9944
  have h_loc_24374 : (A ⊔ Ω ∙ v).map A.mkQ = Ω ∙ A.mkQ v := by
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_span, Set.image_singleton]
  have hcong : weighted_subspace_height (fun b => exists_factor_cyclic_quotient (ν b) A.mkQ (A ⊔ Ω ∙ v)) ((A ⊔ Ω ∙ v).map A.mkQ) =
      weighted_subspace_height (fun b => exists_factor_cyclic_quotient (ν b) A.mkQ A₂) ((A ⊔ Ω ∙ v).map A.mkQ) :=
    weighted_subspace_height_congr fun b y hy => nonempty_kernel_quotient_equiv (ν b) A.mkQ h_le_153 (by rw [exists_det_difference_representation]; exact le_sup_left) hy
  rw [h_loc_24374] at hcong
  obtain ⟨-, h_loc_17868⟩ := D'.line _ _ (A.mkQ v) hq (Submodule.mem_map_of_mem h_arg_6454) hy0
  rw [h_loc_24374] at h_loc_9944
  have h2 : ((finrank Ω (A₂.map A.mkQ) : ℕ) : ℝ) = 2 := by rw [hfin]; norm_num
  rw [h2, exists_weighted_homogeneous_monic_relation] at h_loc_18716
  have hm := hmax v h_le_18 h_lt_65
  linarith

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.independent_family_height_approximation

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 independent_family_height_approximation
open scoped NNReal

theorem valued_submodule_independence : valuation_extension_condition_179 := by
  intro exists_map_of_projective_relations L Ω _ _ _ t hb V _ _ ν W k ε hA hk hε
  have la := exists_map_of_projective_relations.valuation_group_data
  have : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, he, -⟩ := hA
    rw [← he]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  set n := finrank Ω W
  set δ := ε / (4 * ((n : ℝ) * n + 1)) with h_arg_13908
  have hδ : 0 < δ := by positivity
  obtain ⟨e, h_le_6316, hli, hmax⟩ := exists_independent_sequence_in_submodule W (weighted_subspace_height ν) k δ hk hδ n le_rfl
  have h_le_6660 : ∀ j ≤ n, sequence_span Ω e j ≤ W := fun j hj => sequence_span_le fun i hi => h_le_6316 i (by omega)
  refine ⟨n, fun i => e i, hli, ?_, ?_⟩
  · rw [range_fin_eq_image_lt]
    exact Submodule.eq_of_le_of_finrank_eq (h_le_6660 n le_rfl) (finrank_sequence_span hli)
  · have h_loc_2541 : ∀ i : Fin n, (fun j : Fin n => e j) '' {j | j ≤ i} = e '' {j | j < (i : ℕ) + 1} := by
      intro i
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.1 hj), rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hj' : j < (i : ℕ) + 1 := hj
        have hi := i.2
        exact ⟨⟨j, by omega⟩, Fin.le_iff_val_le_val.2 (show j ≤ (i : ℕ) by omega), rfl⟩
    have h_loc_14494 : ∀ i : Fin n, (fun j : Fin n => e j) '' {j | j < i} = e '' {j | j < (i : ℕ)} := by
      intro i
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, Fin.lt_def.1 hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hj' : j < (i : ℕ) := hj
        have hi := i.2
        exact ⟨⟨j, by omega⟩, Fin.lt_def.2 (show j < (i : ℕ) by omega), rfl⟩
    have exists_square_parameter_configuration : ∀ i : Fin n, con_101 (Ω := Ω) ν (fun j : Fin n => e j) i =
        weighted_subspace_height ν (sequence_span Ω e ((i : ℕ) + 1)) - weighted_subspace_height ν (sequence_span Ω e i) := by
      intro i
      simp only [con_101]
      rw [h_loc_2541, h_loc_14494]
      rfl
    let s : ℕ → ℝ := fun i => weighted_subspace_height ν (sequence_span Ω e (i + 1)) - weighted_subspace_height ν (sequence_span Ω e i)
    have hsum : ∑ i, max 0 (con_101 (Ω := Ω) ν (fun j : Fin n => e j) i) =
        ∑ i ∈ Finset.range n, max 0 (s i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => max 0 (s i)) n]
      exact Finset.sum_congr rfl fun i _ => by rw [exists_square_parameter_configuration i]
    have hmono : ∀ i, i + 1 < n → s (i + 1) ≤ s i + 4 * δ := fun i hi =>
      witt_level_representation_bound la hb hA hδ (h_le_6660 _ (by omega)) (linear_independent_initial_segment hli (by omega)) (hmax i (by omega))
    have hpre : ∀ j ≤ n, ∑ i ∈ Finset.range j, s i ≤ k := by
      intro j hj
      rw [Finset.sum_range_sub (fun i => weighted_subspace_height ν (sequence_span Ω e i)) j, sequence_span_zero,
        weighted_subspace_height_bot (la.mean L Ω t hb) ν, sub_zero]
      exact hk _ (h_le_6660 j hj)
    have hbound := sum_positive_parts_le s n k (4 * δ) (by positivity) hmono hpre
    have h4 : 4 * δ * ((n : ℝ) * n + 1) = ε := by
      rw [h_arg_13908]
      field_simp
    have h5 : (n : ℝ) * n * (4 * δ) = ε - 4 * δ := by rw [← h4]; ring
    rw [hsum]
    linarith

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces

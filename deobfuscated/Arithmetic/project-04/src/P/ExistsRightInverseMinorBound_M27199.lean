import P.ModelLiftingPrinciples_M90662

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Curves_1

open NumberField Height Module Polynomial
open DenseRationalPlaceSystem
open w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

namespace place_bounds_of_degree

variable {E : Type} [Field E] [NumberField E] {d : ℕ} {α : Fin d → E}

def reduction_of_canonical_height_hypotheses (α : Fin d → E) : Set (FinitePlace E) :=
  ⋃ p : Fin d × Fin d, {w | p.1 ≠ p.2 ∧ w (α p.1 - α p.2) ≠ 1}

lemma finite_exceptional_places_div_frame_pow (hα : Function.Injective α) : (reduction_of_canonical_height_hypotheses α).Finite := by
  refine Set.finite_iUnion fun p => ?_
  by_cases h : p.1 = p.2
  · simp [h]
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (hα.ne h))) ?_
    intro w hw
    exact Function.mem_mulSupport.mpr hw.2

lemma place_sub_eq_one_outside_bad_set {w : FinitePlace E} (hw : w ∉ reduction_of_canonical_height_hypotheses α) {a b : Fin d} (hab : a ≠ b) :
    w (α a - α b) = 1 := by
  by_contra h
  exact hw (Set.mem_iUnion.mpr ⟨(a, b), hab, h⟩)

lemma finite_place_sub_le_one {w : FinitePlace E} (hw : w ∉ reduction_of_canonical_height_hypotheses α) (a b : Fin d) :
    w (α a - α b) ≤ 1 := by
  by_cases h : a = b
  · simp [h]
  · exact (place_sub_eq_one_outside_bad_set hw h).le

def exi_138 (α : Fin d → E) (w : FinitePlace E) : ℝ := ⨆ p : Fin d × Fin d, w (α p.1 - α p.2)

def com_108 (α : Fin d → E) (w : FinitePlace E) (i : Fin d) : ℝ :=
  ⨆ p : {j // j ≠ i} × {j // j ≠ i}, w (α p.1.1 - α p.2.1)

lemma geodesic_functional_estimate (hd : 3 ≤ d) (i : Fin d) :
    ∃ j k : Fin d, j ≠ k ∧ j ≠ i ∧ k ≠ i := by
  have : 1 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp this
  exact ⟨j, k, hjk, Finset.ne_of_mem_erase hj, Finset.ne_of_mem_erase hk⟩

lemma finite_place_sub_le_bound (α : Fin d → E) (w : FinitePlace E) (a b : Fin d) : w (α a - α b) ≤ exi_138 α w :=
  le_ciSup (f := fun p : Fin d × Fin d => w (α p.1 - α p.2)) (Finite.bddAbove_range _) (a, b)

lemma pair_distance_le_local_bound (α : Fin d → E) (w : FinitePlace E) {i j k : Fin d} (hj : j ≠ i) (hk : k ≠ i) :
    w (α j - α k) ≤ com_108 α w i :=
  le_ciSup (f := fun p : {j // j ≠ i} × {j // j ≠ i} => w (α p.1.1 - α p.2.1))
    (Finite.bddAbove_range _) (⟨j, hj⟩, ⟨k, hk⟩)

lemma local_factor_le_minor_bound (hd : 3 ≤ d) (w : FinitePlace E) (i : Fin d) : com_108 α w i ≤ exi_138 α w := by
  obtain ⟨j, k, -, hj, hk⟩ := geodesic_functional_estimate hd i
  have : Nonempty ({j // j ≠ i} × {j // j ≠ i}) := ⟨(⟨j, hj⟩, ⟨k, hk⟩)⟩
  exact ciSup_le fun p => finite_place_sub_le_bound α w _ _

lemma local_distance_bound_pos (hd : 3 ≤ d) (hα : Function.Injective α) (w : FinitePlace E) (i : Fin d) :
    0 < com_108 α w i := by
  obtain ⟨j, k, hjk, hj, hk⟩ := geodesic_functional_estimate hd i
  exact (FinitePlace.pos_iff.mpr (sub_ne_zero.mpr (hα.ne hjk))).trans_le (pair_distance_le_local_bound α w hj hk)

lemma minor_bound_pos (hd : 3 ≤ d) (hα : Function.Injective α) (w : FinitePlace E) : 0 < exi_138 α w :=
  (local_distance_bound_pos hd hα w ⟨0, by omega⟩).trans_le (local_factor_le_minor_bound hd w _)

lemma exists_iinf_comap_eq (hd : 3 ≤ d) (α : Fin d → E) (w : FinitePlace E) :
    ∃ i, ⨅ j, com_108 α w j = com_108 α w i := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (com_108 α w) Finset.univ_nonempty
  exact ⟨i, le_antisymm (ciInf_le (Finite.bddBelow_range _) i)
    (le_ciInf fun j => hi j (Finset.mem_univ _))⟩

lemma finite_place_weight_eq_ratio (hd : 3 ≤ d) (α : Fin d → E) (w : FinitePlace E) :
    ∃ i, finite_place_tuple_weight α w = exi_138 α w / com_108 α w i := by
  obtain ⟨i, hi⟩ := exists_iinf_comap_eq hd α w
  exact ⟨i, by rw [finite_place_tuple_weight, ← hi]; rfl⟩

lemma one_le_finite_place_weight (hd : 3 ≤ d) (hα : Function.Injective α) (w : FinitePlace E) :
    1 ≤ finite_place_tuple_weight α w := by
  obtain ⟨i, hi⟩ := finite_place_weight_eq_ratio hd α w
  rw [hi]
  exact (one_le_div (local_distance_bound_pos hd hα w i)).mpr (local_factor_le_minor_bound hd w i)

lemma minor_bound_eq_one_of_good_place (hd : 3 ≤ d) {w : FinitePlace E} (hw : w ∉ reduction_of_canonical_height_hypotheses α) : exi_138 α w = 1 := by
  have hei_103 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have : Nonempty (Fin d × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  refine le_antisymm (ciSup_le fun p => finite_place_sub_le_one hw _ _) ?_
  exact (place_sub_eq_one_outside_bad_set hw hei_103).symm.le.trans (finite_place_sub_le_bound α w _ _)

lemma comap_eq_one_off_reduction (hd : 3 ≤ d) {w : FinitePlace E} (hw : w ∉ reduction_of_canonical_height_hypotheses α) (i : Fin d) :
    com_108 α w i = 1 := by
  obtain ⟨j, k, hjk, hj, hk⟩ := geodesic_functional_estimate hd i
  have : Nonempty ({j // j ≠ i} × {j // j ≠ i}) := ⟨(⟨j, hj⟩, ⟨k, hk⟩)⟩
  refine le_antisymm (ciSup_le fun p => finite_place_sub_le_one hw _ _) ?_
  exact (place_sub_eq_one_outside_bad_set hw hjk).symm.le.trans (pair_distance_le_local_bound α w hj hk)

lemma finite_place_weight_eq_one (hd : 3 ≤ d) {w : FinitePlace E} (hw : w ∉ reduction_of_canonical_height_hypotheses α) :
    finite_place_tuple_weight α w = 1 := by
  obtain ⟨i, hi⟩ := finite_place_weight_eq_ratio hd α w
  rw [hi, minor_bound_eq_one_of_good_place hd hw, comap_eq_one_off_reduction hd hw, div_one]

lemma sum_residue_norms_le_exp (hd : 3 ≤ d) (hα : Function.Injective α) {a b : Fin d} (hab : a ≠ b) :
    ∑ᶠ w : FinitePlace E, Real.log (exi_138 α w / w (α a - α b)) ≤ vector_height α := by
  have hy0 : α a - α b ≠ 0 := sub_ne_zero.mpr (hα.ne hab)
  have hx : (fun p : Fin d × Fin d => α p.1 - α p.2) ≠ 0 := fun h => hy0 (congrFun h (a, b))
  have hwy : ∀ w : FinitePlace E, 0 < w (α a - α b) := fun w => FinitePlace.pos_iff.mpr hy0
  have hq : ∀ w : FinitePlace E, 0 < exi_138 α w / w (α a - α b) :=
    fun w => div_pos (minor_bound_pos hd hα w) (hwy w)
  have hpos : 0 < ∏ᶠ w : FinitePlace E, exi_138 α w / w (α a - α b) :=
    finprod_induction (fun x : ℝ => 0 < x) one_pos (fun _ _ => mul_pos) hq
  have hM : (fun w : FinitePlace E => exi_138 α w).HasFiniteMulSupport := by
    refine Set.Finite.subset (finite_exceptional_places_div_frame_pow hα) fun w hw => ?_
    by_contra h
    exact (Function.mem_mulSupport.mp hw) (minor_bound_eq_one_of_good_place hd h)
  have hY : (fun w : FinitePlace E => w (α a - α b)).HasFiniteMulSupport :=
    FinitePlace.hasFiniteMulSupport hy0
  rw [← Real.log_finprod hq, vector_height, Height.logHeight_eq_log_mulHeight]
  refine Real.log_le_log hpos ?_
  rw [finprod_div_distrib hM hY, NumberField.mulHeight_eq hx]
  have hpf := NumberField.prod_abs_eq_one hy0
  have hB' : 0 ≤ ∏ᶠ w : FinitePlace E, w (α a - α b) := finprod_nonneg fun w => (hwy w).le
  have h_le_288 : (∏ᶠ w : FinitePlace E, w (α a - α b)) ≠ 0 := by
    intro h; rw [h, mul_zero] at hpf; exact zero_ne_one hpf
  have hB : 0 ≤ ∏ᶠ w : FinitePlace E, exi_138 α w :=
    finprod_nonneg fun w => (minor_bound_pos hd hα w).le
  have hA : (∏ v : InfinitePlace E, v (α a - α b) ^ v.mult) ≤
      ∏ v : InfinitePlace E, (⨆ p : Fin d × Fin d, v (α p.1 - α p.2)) ^ v.mult :=
    Finset.prod_le_prod₀ (fun v _ => pow_nonneg (apply_nonneg _ _) _) fun v _ =>
      pow_le_pow_left₀ (apply_nonneg _ _)
        (le_ciSup (f := fun p : Fin d × Fin d => v (α p.1 - α p.2)) (Finite.bddAbove_range _)
          (a, b)) _
  calc (∏ᶠ w : FinitePlace E, exi_138 α w) / ∏ᶠ w : FinitePlace E, w (α a - α b)
      = (∏ v : InfinitePlace E, v (α a - α b) ^ v.mult) *
          ∏ᶠ w : FinitePlace E, exi_138 α w := by
        rw [div_eq_iff h_le_288]
        linear_combination (-(∏ᶠ w : FinitePlace E, exi_138 α w)) * hpf
    _ ≤ _ := mul_le_mul_of_nonneg_right hA hB

lemma prime_specialization_of_uniformizer (hd : 3 ≤ d) (hα : Function.Injective α) :
    (d - 2 : ℝ) * submodule_le_of_prime_scale α ≤ d * vector_height α := by
  classical
  set S : Finset (Fin d × Fin d) := (Finset.univ : Finset (Fin d)).offDiag with hS
  set g : FinitePlace E → Fin d × Fin d → ℝ :=
    fun w p => Real.log (exi_138 α w / w (α p.1 - α p.2)) with hg
  have hg0 : ∀ w, w ∉ reduction_of_canonical_height_hypotheses α → ∀ p, g w p = 0 := by
    intro w hw p
    simp only [hg, minor_bound_eq_one_of_good_place hd hw]
    by_cases h : p.1 = p.2
    · simp [h]
    · simp [place_sub_eq_one_outside_bad_set hw h]
  have hgs : ∀ p ∈ S, (fun w => g w p).HasFiniteSupport := by
    intro p _
    refine Set.Finite.subset (finite_exceptional_places_div_frame_pow hα) fun w hw => ?_
    by_contra h
    exact (Function.mem_support.mp hw) (hg0 w h p)
  have h1 : ∑ p ∈ S, ∑ᶠ w, g w p ≤ ∑ p ∈ S, vector_height α :=
    Finset.sum_le_sum fun p hp => sum_residue_norms_le_exp hd hα (Finset.mem_offDiag.mp hp).2.2
  rw [← finsum_sum_comm S (fun w p => g w p) hgs, Finset.sum_const, nsmul_eq_mul] at h1
  have h_le_2444 : (S.card : ℝ) = d * ((d : ℝ) - 1) := by
    rw [hS, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring
  have h2 : ∀ w, ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.log (finite_place_tuple_weight α w) ≤
      ∑ p ∈ S, g w p := by
    intro w
    obtain ⟨i, hi⟩ := finite_place_weight_eq_ratio hd α w
    set T : Finset (Fin d × Fin d) := (Finset.univ.erase i).offDiag with hT
    have hTS : T ⊆ S := Finset.offDiag_mono (Finset.erase_subset _ _)
    have hc : (Finset.univ.erase i).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hTcard : (T.card : ℝ) = ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
      rw [hT, Finset.offDiag_card, hc, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ d)]
      push_cast
      ring
    have hle : ∀ p ∈ T, Real.log (finite_place_tuple_weight α w) ≤ g w p := by
      intro p hp
      obtain ⟨hp1, hp2, h_loc_21295⟩ := Finset.mem_offDiag.mp hp
      have hy := FinitePlace.pos_iff (w := w).mpr (sub_ne_zero.mpr (hα.ne h_loc_21295))
      rw [hi]
      refine Real.log_le_log (div_pos (minor_bound_pos hd hα w) (local_distance_bound_pos hd hα w i)) ?_
      exact div_le_div_of_nonneg_left (minor_bound_pos hd hα w).le hy
        (pair_distance_le_local_bound α w (Finset.ne_of_mem_erase hp1) (Finset.ne_of_mem_erase hp2))
    have hnn : ∀ p ∈ S, p ∉ T → 0 ≤ g w p := by
      intro p hp _
      have hy := FinitePlace.pos_iff (w := w).mpr
        (sub_ne_zero.mpr (hα.ne (Finset.mem_offDiag.mp hp).2.2))
      exact Real.log_nonneg ((one_le_div hy).mpr (finite_place_sub_le_bound α w _ _))
    calc ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.log (finite_place_tuple_weight α w)
        = T.card • Real.log (finite_place_tuple_weight α w) := by rw [nsmul_eq_mul, hTcard]
      _ ≤ ∑ p ∈ T, g w p := Finset.card_nsmul_le_sum T _ _ hle
      _ ≤ ∑ p ∈ S, g w p := Finset.sum_le_sum_of_subset_of_nonneg hTS hnn
  have hL : (fun w => ((d : ℝ) - 1) * ((d : ℝ) - 2) *
      Real.log (finite_place_tuple_weight α w)).HasFiniteSupport := by
    refine Set.Finite.subset (finite_exceptional_places_div_frame_pow hα) fun w hw => ?_
    by_contra h
    exact (Function.mem_support.mp hw) (by rw [finite_place_weight_eq_one hd h, Real.log_one, mul_zero])
  have hR : (fun w => ∑ p ∈ S, g w p).HasFiniteSupport := by
    refine Set.Finite.subset (finite_exceptional_places_div_frame_pow hα) fun w hw => ?_
    by_contra h
    exact (Function.mem_support.mp hw) (Finset.sum_eq_zero fun p _ => hg0 w h p)
  have h3 := finsum_le_finsum hL hR h2
  rw [← mul_finsum] at h3
  have exists_normalized_moment_derivative : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h4 : ((d : ℝ) - 1) * ((d - 2 : ℝ) * submodule_le_of_prime_scale α) ≤
      ((d : ℝ) - 1) * (d * vector_height α) := by
    have := h3.trans h1
    rw [h_le_2444] at this
    unfold submodule_le_of_prime_scale
    linarith
  exact le_of_mul_le_mul_left h4 exists_normalized_moment_derivative

end place_bounds_of_degree

theorem place_bounds_of_degree : finite_place_weight_support_and_height := by
  intro E _ _ d α hd hα
  refine ⟨fun v => place_bounds_of_degree.one_le_finite_place_weight hd hα v,
    Set.Finite.subset (place_bounds_of_degree.finite_exceptional_places_div_frame_pow hα) fun w hw => ?_,
    place_bounds_of_degree.prime_specialization_of_uniformizer hd hα⟩
  by_contra h
  exact hw (place_bounds_of_degree.finite_place_weight_eq_one hd h)

end w_arith.PolynomialLinearAlgebra_1.Curves_1

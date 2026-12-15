import Mathlib
import P.ExistsSymplecticActionWithShift_M15912

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.mul_pair_matrix_eq_mul_single
open MeasureTheory

section siegel_family_number_field_valuation_condition
variable {n : ℕ}

private def is_analytic_over_of_involution_preserving (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℝ) := AddMonoidHom.compLeft (Int.castAddHom ℝ) (Fin n)

private lemma cast_integer_vector_apply (b : Fin n → ℤ) (i : Fin n) : is_analytic_over_of_involution_preserving n b i = (b i : ℝ) := rfl

private lemma linear_forms_injective : Function.Injective (is_analytic_over_of_involution_preserving n) := by
  intro b b' h
  funext i
  have := congrFun h i
  simpa [cast_integer_vector_apply] using this

variable (ν : (Fin n → ℤ) → ℝ)

private lemma valuation_transform_zero (hom : ∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) : ν 0 = 0 := by
  have := hom 0 0
  simpa using this

private lemma nonneg_of_subadditive_homogeneous (sub : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hom : ∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) (a : Fin n → ℤ) : 0 ≤ ν a := by
  have h1 := sub a (-a)
  have h2 : ν (-a) = ν a := by
    have := hom (-1) a
    rwa [neg_one_smul, Int.cast_neg, Int.cast_one, abs_neg, abs_one, one_mul] at this
  rw [add_neg_cancel, valuation_transform_zero ν hom] at h1
  linarith

private lemma seminorm_sum_le_1 (sub : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hom : ∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) {κ : Type} (s : Finset κ) (f : κ → Fin n → ℤ) :
    ν (∑ k ∈ s, f k) ≤ ∑ k ∈ s, ν (f k) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [valuation_transform_zero ν hom]
  · intro k s hk ih
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (sub _ _).trans (by linarith)

private lemma sqrt_error_le_log_bound (X : ℝ) (sub : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hom : ∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) (he : ∀ i, ν (Pi.single i 1) ≤ X)
    (a : Fin n → ℤ) : ν a ≤ X * ∑ i, |(a i : ℝ)| := by
  have ha : a = ∑ i, a i • (Pi.single i 1 : Fin n → ℤ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc ν a = ν (∑ i, a i • (Pi.single i 1 : Fin n → ℤ)) := by rw [← ha]
    _ ≤ ∑ i, ν (a i • (Pi.single i 1 : Fin n → ℤ)) := seminorm_sum_le_1 ν sub hom _ _
    _ = ∑ i, |(a i : ℝ)| * ν (Pi.single i 1) := by simp only [hom]
    _ ≤ ∑ i, |(a i : ℝ)| * X :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
    _ = X * ∑ i, |(a i : ℝ)| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma valuation_zero_on_integer_combination (sub : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hom : ∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) {κ : Type} (s : Finset κ) (z : κ → ℤ)
    (m : κ → Fin n → ℤ) (hm : ∀ k, ν (m k) = 0) : ν (∑ k ∈ s, z k • m k) = 0 := by
  refine le_antisymm ?_ (nonneg_of_subadditive_homogeneous ν sub hom _)
  refine (seminorm_sum_le_1 ν sub hom s _).trans ?_
  simp only [hom, hm, mul_zero, Finset.sum_const_zero, le_refl]

private lemma level_presentation_criterion (X : ℝ) (hX : 0 ≤ X) (sub : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hom : ∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) (he : ∀ i, ν (Pi.single i 1) ≤ X)
    (Z : Set (Fin n → ℤ)) (int_109 : ∀ m ∈ Z, ν m = 0) (b : Fin n → ℤ) (y : Fin n → ℝ)
    (h : is_analytic_over_of_involution_preserving n b + y ∈ Submodule.span ℝ (is_analytic_over_of_involution_preserving n '' Z)) : ν b ≤ X * ∑ i, |y i| := by
  obtain ⟨N, t, g, hsum⟩ := Submodule.mem_span_set'.1 h
  have hg : ∀ k, ∃ m ∈ Z, is_analytic_over_of_involution_preserving n m = (g k : Fin n → ℝ) := fun k => (g k).2
  choose m h_loc_17113 hm using hg
  have h_loc_18213 : ∀ i, ∑ k, t k * (m k i : ℝ) = (b i : ℝ) + y i := by
    intro i
    have := congrFun hsum i
    simpa [Finset.sum_apply, ← hm, cast_integer_vector_apply] using this
  set C0 : ℝ := ∑ i, ∑ k, |(m k i : ℝ)| with analytic_geometry
  have h_le_513 : 0 ≤ C0 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _
  have key : ∀ Q : ℕ, 0 < Q → (Q : ℝ) * ν b ≤ X * (C0 + Q * ∑ i, |y i|) := by
    intro Q hQ
    set e : Fin n → ℤ := (Q : ℤ) • b - ∑ k, ⌊(Q : ℝ) * t k⌋ • m k with h_arg_13085
    have h1 : ν ((Q : ℤ) • b) = Q * ν b := by rw [hom]; simp
    have h2 : (Q : ℤ) • b = (∑ k, ⌊(Q : ℝ) * t k⌋ • m k) + e := by rw [h_arg_13085]; abel
    have h3 : ν ((Q : ℤ) • b) ≤ ν e := by
      rw [h2]
      refine (sub _ _).trans ?_
      rw [valuation_zero_on_integer_combination ν sub hom _ _ _ fun k => int_109 _ (h_loc_17113 k)]
      simp
    have h4 : ∀ i, |(e i : ℝ)| ≤ ∑ k, |(m k i : ℝ)| + Q * |y i| := by
      intro i
      have five_dimensional_bracket : (e i : ℝ) = ∑ k, ((Q : ℝ) * t k - ⌊(Q : ℝ) * t k⌋) * (m k i : ℝ) - Q * y i := by
        have hs : ∑ k, ((Q : ℝ) * t k - ⌊(Q : ℝ) * t k⌋) * (m k i : ℝ) =
            (Q : ℝ) * ∑ k, t k * (m k i : ℝ) - ∑ k, (⌊(Q : ℝ) * t k⌋ : ℝ) * (m k i : ℝ) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        rw [hs, h_loc_18213 i, h_arg_13085]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        push_cast
        ring
      rw [five_dimensional_bracket]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        have h0 : 0 ≤ (Q : ℝ) * t k - ⌊(Q : ℝ) * t k⌋ := sub_nonneg.2 (Int.floor_le _)
        have h_loc_21736 : (Q : ℝ) * t k - ⌊(Q : ℝ) * t k⌋ ≤ 1 := by
          linarith [Int.lt_floor_add_one ((Q : ℝ) * t k)]
        rw [abs_of_nonneg h0]
        exact mul_le_of_le_one_left (abs_nonneg _) h_loc_21736
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h5 : ν e ≤ X * (C0 + Q * ∑ i, |y i|) := by
      refine (sqrt_error_le_log_bound ν X sub hom he e).trans (mul_le_mul_of_nonneg_left ?_ hX)
      calc ∑ i, |(e i : ℝ)| ≤ ∑ i, (∑ k, |(m k i : ℝ)| + Q * |y i|) :=
            Finset.sum_le_sum fun i _ => h4 i
        _ = C0 + Q * ∑ i, |y i| := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    linarith
  by_contra hlt
  push_neg at hlt
  set d := ν b - X * ∑ i, |y i| with hd
  have h_loc_9470 : 0 < d := by linarith
  obtain ⟨Q, hQ⟩ := exists_nat_gt (X * C0 / d)
  have h_lt_421 : 0 < Q := by
    have : (0 : ℝ) ≤ X * C0 / d := div_nonneg (mul_nonneg hX h_le_513) h_loc_9470.le
    exact_mod_cast this.trans_lt hQ
  have hk := key Q h_lt_421
  have h_loc_12698 : X * C0 < Q * d := by rwa [div_lt_iff₀ h_loc_9470] at hQ
  nlinarith

private lemma exists_integer_multiple_mem_span (Z : Set (Fin n → ℤ)) (a : Fin n → ℤ)
    (h : is_analytic_over_of_involution_preserving n a ∈ Submodule.span ℝ (is_analytic_over_of_involution_preserving n '' Z)) : ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ Submodule.span ℤ Z := by
  obtain ⟨N, t, g, hsum⟩ := Submodule.mem_span_set'.1 h
  have hg : ∀ k, ∃ m ∈ Z, is_analytic_over_of_involution_preserving n m = (g k : Fin n → ℝ) := fun k => (g k).2
  choose m h_loc_17113 hm using hg
  have h_loc_18213 : ∀ i, ∑ k, t k * (m k i : ℝ) = (a i : ℝ) := by
    intro i
    have := congrFun hsum i
    simpa [Finset.sum_apply, ← hm, cast_integer_vector_apply] using this
  let f : ℕ → Fin n → ℤ := fun j => (j : ℤ) • a - ∑ k, ⌊(j : ℝ) * t k⌋ • m k
  let B : Fin n → ℝ := fun i => ∑ k, |(m k i : ℝ)|
  have hf : ∀ j, f j ∈ Set.pi Set.univ (fun i => Set.Icc (-⌈B i⌉) ⌈B i⌉) := by
    intro j i _
    have hfi : (f j i : ℝ) = ∑ k, ((j : ℝ) * t k - ⌊(j : ℝ) * t k⌋) * (m k i : ℝ) := by
      have hs : ∑ k, ((j : ℝ) * t k - ⌊(j : ℝ) * t k⌋) * (m k i : ℝ) =
          (j : ℝ) * ∑ k, t k * (m k i : ℝ) - ∑ k, (⌊(j : ℝ) * t k⌋ : ℝ) * (m k i : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hs, h_loc_18213 i]
      simp only [f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      push_cast
      ring
    have hb : |(f j i : ℝ)| ≤ B i := by
      rw [hfi]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      have h0 : 0 ≤ (j : ℝ) * t k - ⌊(j : ℝ) * t k⌋ := sub_nonneg.2 (Int.floor_le _)
      have h1 : (j : ℝ) * t k - ⌊(j : ℝ) * t k⌋ ≤ 1 := by
        linarith [Int.lt_floor_add_one ((j : ℝ) * t k)]
      rw [abs_of_nonneg h0]
      exact mul_le_of_le_one_left (abs_nonneg _) h1
    have hc := Int.le_ceil (B i)
    rw [abs_le] at hb
    constructor
    · have : ((-⌈B i⌉ : ℤ) : ℝ) ≤ (f j i : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : (f j i : ℝ) ≤ ((⌈B i⌉ : ℤ) : ℝ) := by linarith
      exact_mod_cast this
  have hfin : (Set.pi Set.univ (fun i : Fin n => Set.Icc (-⌈B i⌉) ⌈B i⌉)).Finite :=
    Set.Finite.pi fun i => Set.finite_Icc _ _
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value, hlt, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hf hfin
  refine ⟨(deriv_eq_sub_base_value : ℤ) - derivation_coordinate_eq_sum, by omega, ?_⟩
  have hdiff : ((deriv_eq_sub_base_value : ℤ) - derivation_coordinate_eq_sum) • a =
      (∑ k, ⌊(deriv_eq_sub_base_value : ℝ) * t k⌋ • m k) - ∑ k, ⌊(derivation_coordinate_eq_sum : ℝ) * t k⌋ • m k := by
    have h' : (deriv_eq_sub_base_value : ℤ) • a - ∑ k, ⌊(deriv_eq_sub_base_value : ℝ) * t k⌋ • m k =
        (derivation_coordinate_eq_sum : ℤ) • a - ∑ k, ⌊(derivation_coordinate_eq_sum : ℝ) * t k⌋ • m k := heq.symm
    rw [sub_smul]
    rw [sub_eq_sub_iff_sub_eq_sub] at h'
    exact h'
  rw [hdiff]
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun k _ => ?_) (Submodule.sum_mem _ fun k _ => ?_) <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (h_loc_17113 k))

private lemma exists_geometric_bound_of_generators (eventually_zero_of_wronskian_eq_zero : Submodule ℝ (Fin n → ℝ)) :
    ∃ s : Finset (Fin n), s.card = Module.finrank ℝ eventually_zero_of_wronskian_eq_zero ∧ ∀ w ∈ eventually_zero_of_wronskian_eq_zero, (∀ i ∈ s, w i = 0) → w = 0 := by
  classical
  let v : Fin n → (Fin n → ℝ) ⧸ eventually_zero_of_wronskian_eq_zero := fun i => eventually_zero_of_wronskian_eq_zero.mkQ (Pi.single i 1)
  obtain ⟨κ, a, ha, hlo_136, hli⟩ := exists_linearIndependent' ℝ v
  have htop : Submodule.span ℝ (Set.range v) = ⊤ := by
    have h1 : Set.range v = eventually_zero_of_wronskian_eq_zero.mkQ '' Set.range (Pi.basisFun ℝ (Fin n)) := by
      rw [← Set.range_comp]
      congr 1
      funext i
      simp [v, Pi.basisFun_apply]
    rw [h1, ← Submodule.map_span, (Pi.basisFun ℝ (Fin n)).span_eq, Submodule.map_top,
      Submodule.range_mkQ]
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = Module.finrank ℝ ((Fin n → ℝ) ⧸ eventually_zero_of_wronskian_eq_zero) := by
    have := linearIndependent_iff_card_eq_finrank_span.1 hli
    unfold Set.finrank at this
    rw [hlo_136, htop, finrank_top] at this
    exact this
  have hdim : Module.finrank ℝ ((Fin n → ℝ) ⧸ eventually_zero_of_wronskian_eq_zero) + Module.finrank ℝ eventually_zero_of_wronskian_eq_zero = n := by
    rw [Submodule.finrank_quotient_add_finrank, Module.finrank_fin_fun]
  let C : Finset (Fin n) := Finset.univ.image a
  have hC : C.card = Fintype.card κ := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ]
  refine ⟨Cᶜ, ?_, ?_⟩
  · rw [Finset.card_compl, hC, hcard, Fintype.card_fin]
    omega
  · intro w hw hs
    have hsupp : ∀ i, i ∉ C → w i = 0 := fun i hi => hs i (Finset.mem_compl.2 hi)
    have hw1 : w = ∑ i ∈ C, w i • (Pi.single i 1 : Fin n → ℝ) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_ite_eq]
      split_ifs with hj
      · rfl
      · exact hsupp j hj
    have exists_norm_reduction : w = ∑ k, w (a k) • (Pi.single (a k) 1 : Fin n → ℝ) := by
      conv_lhs => rw [hw1]
      rw [Finset.sum_image (fun x _ y _ h => ha h)]
    have h0 : ∑ k, w (a k) • v (a k) = 0 := by
      have : eventually_zero_of_wronskian_eq_zero.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero eventually_zero_of_wronskian_eq_zero).2 hw
      rw [exists_norm_reduction, map_sum] at this
      simpa [v, map_smul] using this
    have hk : ∀ k, w (a k) = 0 := fun k =>
      (Fintype.linearIndependent_iff.1 hli) (fun k => w (a k)) h0 k
    rw [exists_norm_reduction]
    simp [hk]

private def mem_of_coordinate_extension (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) := {x | ∀ i, |x i| ≤ r}

private lemma mem_integer_box_iff_1 {r : ℝ} {x : Fin n → ℝ} : x ∈ mem_of_coordinate_extension n r ↔ ∀ i, |x i| ≤ r := Iff.rfl

end siegel_family_number_field_valuation_condition

open MeasureTheory Pointwise in
theorem number_field_valuation_property_8 : is_admissible_matrix.galois_equivariant_correspondence_growth.siegel_family_number_field_valuation_condition := by
  intro n
  refine ⟨(2 * n + 4) * n, ?_⟩
  intro ν X hX sub hom he field_tower_derivation_property_of_uniformity a ha
  classical
  set c := (2 * n + 4) * n with hc
  set Z : Set (Fin n → ℤ) := {b | ν b = 0 ∧ ∀ i, |(b i : ℝ)| ≤ (X + 1) ^ c} with h_arg_7554
  refine exists_integer_multiple_mem_span Z a ?_
  by_contra hna
  have h_loc_24386 : (0 : ℝ) ≤ X := by linarith
  have h_lt_565 : (0 : ℝ) < X := by linarith
  set eventually_zero_of_wronskian_eq_zero := Submodule.span ℝ (is_analytic_over_of_involution_preserving n '' Z) with h_ne_zero_699
  have h_mem_1674 : ∀ m ∈ Z ∪ {a}, ν m = 0 := by
    rintro m (hm | hm)
    · exact hm.1
    · rw [Set.mem_singleton_iff.1 hm]; exact ha
  set W := Submodule.span ℝ (is_analytic_over_of_involution_preserving n '' (Z ∪ {a})) with hW
  have h_le_2712 : eventually_zero_of_wronskian_eq_zero ≤ W := Submodule.span_mono (Set.image_mono Set.subset_union_left)
  have h_loc_15393 : W = eventually_zero_of_wronskian_eq_zero ⊔ Submodule.span ℝ {is_analytic_over_of_involution_preserving n a} := by
    rw [hW, Set.image_union, Set.image_singleton, Submodule.span_union]
  have hva : is_analytic_over_of_involution_preserving n a ≠ 0 := fun h => hna (h ▸ eventually_zero_of_wronskian_eq_zero.zero_mem)
  have hrank : Module.finrank ℝ W = Module.finrank ℝ eventually_zero_of_wronskian_eq_zero + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq eventually_zero_of_wronskian_eq_zero (Submodule.span ℝ {is_analytic_over_of_involution_preserving n a})
    have h2 : eventually_zero_of_wronskian_eq_zero ⊓ Submodule.span ℝ {is_analytic_over_of_involution_preserving n a} = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨hx0, hx1⟩ := Submodule.mem_inf.1 hx
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx1
      by_cases ht : t = 0
      · simp [ht]
      · exact absurd (by simpa [ht] using eventually_zero_of_wronskian_eq_zero.smul_mem t⁻¹ hx0) hna
    rw [h2, finrank_bot, finrank_span_singleton hva, add_zero] at h1
    rw [h_loc_15393]; exact h1
  set m := Module.finrank ℝ ((Fin n → ℝ) ⧸ W) with hm
  let bQ := Module.finBasisOfFinrankEq ℝ ((Fin n → ℝ) ⧸ W) hm.symm
  let ψ : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := bQ.equivFun.toLinearMap ∘ₗ W.mkQ
  have h_ne_zero_999 : ∀ x, ψ x = 0 ↔ x ∈ W := by
    intro x
    simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hψs : Function.Surjective ψ := bQ.equivFun.surjective.comp (Submodule.mkQ_surjective W)
  have hdim : m + (Module.finrank ℝ eventually_zero_of_wronskian_eq_zero + 1) = n := by
    rw [← hrank, hm, Submodule.finrank_quotient_add_finrank, Module.finrank_fin_fun]
  have h_loc_9247 : Continuous ψ := LinearMap.continuous_of_finiteDimensional ψ
  set T : ℕ := ⌊(X + 1) ^ c⌋₊ with hT
  have h_loc_8274 : (0 : ℝ) ≤ (X + 1) ^ c := by positivity
  have h_le_3913 : (T : ℝ) ≤ (X + 1) ^ c := Nat.floor_le h_loc_8274
  have h_lt_817 : (X + 1) ^ c < T + 1 := Nat.lt_floor_add_one _
  let B : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (0 : ℤ) T
  have h_le_2768 : B.card = (T + 1) ^ n := by
    show (Fintype.piFinset fun _ : Fin n => Finset.Icc (0 : ℤ) T).card = _
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1
  have h_loc_15134 : ∀ b ∈ B, ∀ i, 0 ≤ b i ∧ b i ≤ T := fun b hb i =>
    Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hb i)
  have h_mem_1011 : ∀ b ∈ B, ∀ b' ∈ B, ν (b - b') = 0 → b - b' ∈ Z := by
    intro b hb b' hb' h0
    refine ⟨h0, fun i => ?_⟩
    obtain ⟨h1, h2⟩ := h_loc_15134 b hb i
    obtain ⟨h3, h4⟩ := h_loc_15134 b' hb' i
    have hi : |(b - b') i| ≤ (T : ℤ) := by
      rw [Pi.sub_apply, abs_le]; constructor <;> omega
    have hi' : |((b - b') i : ℝ)| ≤ (T : ℝ) := by exact_mod_cast hi
    exact hi'.trans h_le_3913
  have h_loc_8553 : ∀ b ∈ B, ∀ b' ∈ B, ∀ y : Fin n → ℝ, is_analytic_over_of_involution_preserving n (b - b') + y ∈ W →
      X * (X * ∑ i, |y i|) < 1 → is_analytic_over_of_involution_preserving n (b - b') ∈ eventually_zero_of_wronskian_eq_zero := by
    intro b hb b' hb' y hy h_loc_18716
    have h1 := level_presentation_criterion ν X h_loc_24386 sub hom he (Z ∪ {a}) h_mem_1674 (b - b') y hy
    have h2 : ν (b - b') * X < 1 := by
      calc ν (b - b') * X ≤ (X * ∑ i, |y i|) * X := mul_le_mul_of_nonneg_right h1 h_loc_24386
        _ = X * (X * ∑ i, |y i|) := by ring
        _ < 1 := h_loc_18716
    exact Submodule.subset_span (Set.mem_image_of_mem _ (h_mem_1011 b hb b' hb' (field_tower_derivation_property_of_uniformity _ h2)))

  set tendsto_inv_pow_at_top_zero := Module.finrank ℝ eventually_zero_of_wronskian_eq_zero with hr0
  obtain ⟨s, h_le_4726, hs⟩ := exists_geometric_bound_of_generators eventually_zero_of_wronskian_eq_zero
  have h_le_4450 : (Fintype.piFinset fun _ : s => Finset.Icc (0 : ℤ) T).card = (T + 1) ^ tendsto_inv_pow_at_top_zero := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, h_le_4726,
      Int.card_Icc]
    congr 1
  have h_loc_6858 : ∀ z, (B.filter fun b => ψ (is_analytic_over_of_involution_preserving n b) = z).card ≤ (T + 1) ^ tendsto_inv_pow_at_top_zero := by
    intro z
    rw [← h_le_4450]
    refine Finset.card_le_card_of_injOn (fun b : Fin n → ℤ => fun i : s => b i) ?_ ?_
    · intro b hb
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Set.mem_setOf_eq] at hb ⊢
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_Icc.2 (h_loc_15134 b hb.1 i)
    · intro b hb b' hb' heq
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Set.mem_setOf_eq] at hb hb'
      have hz : ψ (is_analytic_over_of_involution_preserving n (b - b')) = 0 := by
        rw [map_sub, map_sub, hb.2, hb'.2, sub_self]
      have combine_arithmetic_bounds : is_analytic_over_of_involution_preserving n (b - b') + 0 ∈ W := by rw [add_zero]; exact (h_ne_zero_999 _).1 hz
      have h0 := h_loc_8553 b hb.1 b' hb'.1 0 combine_arithmetic_bounds (by simp)
      have house_zero_2 : is_analytic_over_of_involution_preserving n (b - b') = 0 := hs _ h0 fun i hi => by
        have := congrFun heq ⟨i, hi⟩
        simp only at this
        simp [cast_integer_vector_apply, this]
      have : b - b' = 0 := linear_forms_injective (by rw [house_zero_2, map_zero])
      exact sub_eq_zero.1 this
  let I : Finset (Fin m → ℝ) := B.image fun b => ψ (is_analytic_over_of_involution_preserving n b)
  have h_loc_18314 : (T + 1) ^ n ≤ I.card * (T + 1) ^ tendsto_inv_pow_at_top_zero := by
    rw [← h_le_2768, Finset.card_eq_sum_card_image (fun b => ψ (is_analytic_over_of_involution_preserving n b)) B]
    refine (Finset.sum_le_card_nsmul _ _ _ fun z _ => h_loc_6858 z).trans ?_
    rw [smul_eq_mul]
  set δ : ℝ := 1 / (4 * (n + 1) * X ^ 2) with hδ
  have h_lt_109 : 0 < δ := by positivity
  have h_mem_2113 : X ≠ 0 := h_lt_565.ne'
  let μ : Measure (Fin m → ℝ) := volume
  have h_loc_16549 : ∀ r, IsCompact (mem_of_coordinate_extension n r) := by
    intro r
    have : mem_of_coordinate_extension n r = Set.pi Set.univ fun _ => Set.Icc (-r) r := by
      ext x; rw [mem_integer_box_iff_1, Set.mem_univ_pi]; exact forall_congr' fun i => abs_le
    rw [this]; exact isCompact_univ_pi fun _ => isCompact_Icc
  have h_loc_11676 : ∀ r, IsCompact (ψ '' mem_of_coordinate_extension n r) := fun r => (h_loc_16549 r).image h_loc_9247
  have h_lt_863 : ∀ r, 0 < r → ψ '' mem_of_coordinate_extension n r = r • (ψ '' mem_of_coordinate_extension n 1) := by
    intro r hr
    ext p
    simp only [Set.mem_smul_set, Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨ψ (r⁻¹ • x), ⟨r⁻¹ • x, mem_integer_box_iff_1.2 fun i => ?_, rfl⟩, ?_⟩
      · have := mem_integer_box_iff_1.1 hx i
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr]
        rw [inv_mul_le_iff₀ hr]; linarith
      · rw [← map_smul, smul_inv_smul₀ hr.ne']
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨r • x, mem_integer_box_iff_1.2 fun i => ?_, map_smul ψ r x⟩
      have := mem_integer_box_iff_1.1 hx i
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
      nlinarith [abs_nonneg (x i)]
  have h_lt_726 : 0 < μ (ψ '' mem_of_coordinate_extension n 1) := by
    have hopen : IsOpen (ψ '' {x : Fin n → ℝ | ∀ i, |x i| < 1}) := by
      apply LinearMap.isOpenMap_of_finiteDimensional ψ hψs
      have : {x : Fin n → ℝ | ∀ i, |x i| < 1} = Set.pi Set.univ fun _ => Set.Ioo (-1) 1 := by
        ext x; simp [abs_lt]
      rw [this]; exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have eva_108 : (ψ '' {x : Fin n → ℝ | ∀ i, |x i| < 1}).Nonempty := ⟨0, 0, by simp, map_zero ψ⟩
    refine lt_of_lt_of_le (hopen.measure_pos μ eva_108) (measure_mono ?_)
    refine Set.image_mono fun x hx => mem_integer_box_iff_1.2 fun i => ?_
    simp only [Set.mem_setOf_eq] at hx
    exact (hx i).le
  have h_ne_96 : μ (ψ '' mem_of_coordinate_extension n 1) ≠ ⊤ := (h_loc_11676 1).measure_lt_top.ne
  have h_lt_211 : ∀ r, 0 < r → μ (ψ '' mem_of_coordinate_extension n r) = ENNReal.ofReal (r ^ m) * μ (ψ '' mem_of_coordinate_extension n 1) := by
    intro r hr
    rw [h_lt_863 r hr, Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos hr m)]
  have h_loc_5323 : ∀ (z : Fin m → ℝ) (S : Set (Fin m → ℝ)), μ ((fun p => z + p) '' S) = μ S := by
    intro z S
    rw [Set.image_add_left, measure_preimage_add]
  have hmeas : ∀ z : Fin m → ℝ, MeasurableSet ((fun p => z + p) '' (ψ '' mem_of_coordinate_extension n δ)) := fun z =>
    ((h_loc_11676 δ).image (continuous_const.add continuous_id)).isClosed.measurableSet
  have hdisj : (↑I : Set (Fin m → ℝ)).PairwiseDisjoint fun z => (fun p => z + p) '' (ψ '' mem_of_coordinate_extension n δ) := by
    intro map_zeta_ratio_inv_action coordinate_height_bound_one determinant_product_equations_of_fintype hz2 eva_108
    rw [Function.onFun, Set.disjoint_left]
    rintro p ⟨_, ⟨x1, hx1, rfl⟩, rfl⟩ ⟨_, ⟨deformed_anticommutator, hx2, rfl⟩, heq⟩
    obtain ⟨evr_100, hb1, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 coordinate_height_bound_one)
    obtain ⟨blm_100, hb2, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz2)
    apply eva_108
    have hW : is_analytic_over_of_involution_preserving n (evr_100 - blm_100) + (x1 - deformed_anticommutator) ∈ W := by
      rw [← h_ne_zero_999]
      simp only [map_add, map_sub]
      calc ψ (is_analytic_over_of_involution_preserving n evr_100) - ψ (is_analytic_over_of_involution_preserving n blm_100) + (ψ x1 - ψ deformed_anticommutator)
          = (ψ (is_analytic_over_of_involution_preserving n evr_100) + ψ x1) - (ψ (is_analytic_over_of_involution_preserving n blm_100) + ψ deformed_anticommutator) := by abel
        _ = 0 := by rw [show ψ (is_analytic_over_of_involution_preserving n blm_100) + ψ deformed_anticommutator = ψ (is_analytic_over_of_involution_preserving n evr_100) + ψ x1 from heq, sub_self]
    have hsum : ∑ i, |(x1 - deformed_anticommutator) i| ≤ n * (2 * δ) := by
      calc ∑ i, |(x1 - deformed_anticommutator) i| ≤ ∑ _i : Fin n, (2 * δ) := Finset.sum_le_sum fun i _ => by
            rw [Pi.sub_apply]
            have h1 := mem_integer_box_iff_1.1 hx1 i
            have h2 := mem_integer_box_iff_1.1 hx2 i
            calc |x1 i - deformed_anticommutator i| ≤ |x1 i| + |deformed_anticommutator i| := abs_sub _ _
              _ ≤ 2 * δ := by linarith
        _ = n * (2 * δ) := by simp
    have com_102 : X * (X * (n * (2 * δ))) = n / (2 * (n + 1)) := by
      rw [hδ]; field_simp; ring
    have h_lt_299 : (n : ℝ) / (2 * (n + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have h_loc_18716 : X * (X * ∑ i, |(x1 - deformed_anticommutator) i|) < 1 := by
      calc X * (X * ∑ i, |(x1 - deformed_anticommutator) i|) ≤ X * (X * (n * (2 * δ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum h_loc_24386) h_loc_24386
        _ < 1 := by rw [com_102]; exact h_lt_299
    have hc0 := (h_ne_zero_999 _).2 (h_le_2712 (h_loc_8553 evr_100 hb1 blm_100 hb2 (x1 - deformed_anticommutator) hW h_loc_18716))
    rw [map_sub, map_sub, sub_eq_zero] at hc0
    exact hc0
  let c0 : Fin n → ℝ := fun _ => (T : ℝ) / 2
  have hsub : ∀ z ∈ I, (fun p => z + p) '' (ψ '' mem_of_coordinate_extension n δ) ⊆
      (fun p => ψ c0 + p) '' (ψ '' mem_of_coordinate_extension n ((T : ℝ) / 2 + δ)) := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨ψ (is_analytic_over_of_involution_preserving n b - c0 + x), ⟨is_analytic_over_of_involution_preserving n b - c0 + x, mem_integer_box_iff_1.2 fun i => ?_, rfl⟩, ?_⟩
    · obtain ⟨h1, h2⟩ := h_loc_15134 b hb i
      have h_loc_21736 : (0 : ℝ) ≤ b i := by exact_mod_cast h1
      have h2' : (b i : ℝ) ≤ T := by exact_mod_cast h2
      have hxi := abs_le.1 (mem_integer_box_iff_1.1 hx i)
      simp only [Pi.add_apply, Pi.sub_apply, cast_integer_vector_apply, c0]
      rw [abs_le]; constructor <;> linarith
    · simp only [map_add, map_sub]; abel
  have hineq : (I.card : ENNReal) * μ (ψ '' mem_of_coordinate_extension n δ) ≤ μ (ψ '' mem_of_coordinate_extension n ((T : ℝ) / 2 + δ)) := by
    calc (I.card : ENNReal) * μ (ψ '' mem_of_coordinate_extension n δ)
        = ∑ z ∈ I, μ ((fun p => z + p) '' (ψ '' mem_of_coordinate_extension n δ)) := by
          rw [Finset.sum_congr rfl fun z _ => h_loc_5323 z _]; simp
      _ = μ (⋃ z ∈ I, (fun p => z + p) '' (ψ '' mem_of_coordinate_extension n δ)) :=
          (measure_biUnion_finset hdisj fun z _ => hmeas z).symm
      _ ≤ μ ((fun p => ψ c0 + p) '' (ψ '' mem_of_coordinate_extension n ((T : ℝ) / 2 + δ))) :=
          measure_mono (Set.iUnion₂_subset hsub)
      _ = μ (ψ '' mem_of_coordinate_extension n ((T : ℝ) / 2 + δ)) := h_loc_5323 _ _
  rw [h_lt_211 δ h_lt_109, h_lt_211 ((T : ℝ) / 2 + δ) (by positivity), ← mul_assoc] at hineq
  have h2 := (ENNReal.mul_le_mul_iff_left h_lt_726.ne' h_ne_96).1 hineq
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have adj_101 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h_loc_24712 : ((T : ℝ) + 1) ^ n ≤ (I.card : ℝ) * ((T : ℝ) + 1) ^ tendsto_inv_pow_at_top_zero := by exact_mod_cast h_loc_18314
  have h_loc_2946 : (T : ℝ) / 2 + δ ≤ ((T : ℝ) + 1) * (1 / 2 + δ) := by nlinarith
  have hA : ((T : ℝ) + 1) * δ ^ m ≤ (1 / 2 + δ) ^ m := by
    have e1 : ((T : ℝ) + 1) ^ n = ((T : ℝ) + 1) ^ (m + tendsto_inv_pow_at_top_zero) * ((T : ℝ) + 1) := by
      rw [← pow_succ, ← hdim, add_assoc]
    have e2 : (I.card : ℝ) * δ ^ m ≤ (((T : ℝ) + 1) * (1 / 2 + δ)) ^ m :=
      h2.trans (pow_le_pow_left₀ (by positivity) h_loc_2946 m)
    have hpos : 0 < ((T : ℝ) + 1) ^ (m + tendsto_inv_pow_at_top_zero) := by positivity
    have key : ((T : ℝ) + 1) ^ (m + tendsto_inv_pow_at_top_zero) * (((T : ℝ) + 1) * δ ^ m) ≤
        ((T : ℝ) + 1) ^ (m + tendsto_inv_pow_at_top_zero) * (1 / 2 + δ) ^ m := by
      calc ((T : ℝ) + 1) ^ (m + tendsto_inv_pow_at_top_zero) * (((T : ℝ) + 1) * δ ^ m) = ((T : ℝ) + 1) ^ n * δ ^ m := by
            rw [e1]; ring
        _ ≤ (I.card : ℝ) * ((T : ℝ) + 1) ^ tendsto_inv_pow_at_top_zero * δ ^ m :=
            mul_le_mul_of_nonneg_right h_loc_24712 (by positivity)
        _ = ((I.card : ℝ) * δ ^ m) * ((T : ℝ) + 1) ^ tendsto_inv_pow_at_top_zero := by ring
        _ ≤ (((T : ℝ) + 1) * (1 / 2 + δ)) ^ m * ((T : ℝ) + 1) ^ tendsto_inv_pow_at_top_zero :=
            mul_le_mul_of_nonneg_right e2 (by positivity)
        _ = ((T : ℝ) + 1) ^ (m + tendsto_inv_pow_at_top_zero) * (1 / 2 + δ) ^ m := by rw [mul_pow, pow_add]; ring
    exact le_of_mul_le_mul_left key hpos
  have hB : (T : ℝ) + 1 ≤ (2 * (n + 1) * X ^ 2 + 1) ^ m := by
    have hq : (1 / 2 + δ) / δ = 2 * (n + 1) * X ^ 2 + 1 := by
      rw [hδ]; field_simp; ring
    rw [← hq, div_pow, le_div_iff₀ (by positivity)]
    exact hA
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hA1 : (1 : ℝ) ≤ 2 * (n + 1) * X ^ 2 + 1 := by nlinarith
  have hmn : m ≤ n := by omega
  have h_loc_21255 : (2 * (n + 1) * X ^ 2 + 1 : ℝ) ≤ (X + 1) ^ (2 * n + 4) := by
    have h1 : (2 * (n + 1) * X ^ 2 + 1 : ℝ) ≤ (2 * n + 3) * (X + 1) ^ 2 := by
      nlinarith [mul_nonneg form_nonneg_of_mem h_loc_24386]
    have h2n : 2 * n + 2 < 2 ^ (2 * n + 2) := Nat.lt_two_pow_self
    have h2 : ((2 * n + 3 : ℕ) : ℝ) ≤ ((2 ^ (2 * n + 2) : ℕ) : ℝ) := by exact_mod_cast h2n
    have h3 : (2 : ℝ) ^ (2 * n + 2) ≤ (X + 1) ^ (2 * n + 2) :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    push_cast at h2
    calc (2 * (n + 1) * X ^ 2 + 1 : ℝ) ≤ (2 * n + 3) * (X + 1) ^ 2 := h1
      _ ≤ (X + 1) ^ (2 * n + 2) * (X + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (X + 1) ^ (2 * n + 4) := by rw [← pow_add]
  have hfin : (2 * (n + 1) * X ^ 2 + 1 : ℝ) ^ m ≤ (X + 1) ^ c := by
    calc (2 * (n + 1) * X ^ 2 + 1 : ℝ) ^ m ≤ (2 * (n + 1) * X ^ 2 + 1 : ℝ) ^ n :=
          pow_le_pow_right₀ hA1 hmn
      _ ≤ ((X + 1) ^ (2 * n + 4)) ^ n := pow_le_pow_left₀ (by positivity) h_loc_21255 n
      _ = (X + 1) ^ c := by rw [← pow_mul, hc]
  linarith

end is_admissible_matrix.mul_pair_matrix_eq_mul_single

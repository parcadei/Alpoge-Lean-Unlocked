module
public import P.GeneratingPointSpecialization_M91613
public import P.MapAevalInt_M73066
public import P.AlgOfSizeMono_M87562
public import P.AlgOfSizeMono_M06773
public import P.AlmostAllPlacesEqOne_M80869
public import P.FinitePlaceEvalBound_M00097
public import P.ResidueCongrMul_M79188
public import P.AlmostAllPlacesEqOne_M00253

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial IsDedekindDomain w_arith.V w_arith.V.EffectiveForm_1 number_field_extension_of_intermediate growth_duality_lift

namespace growth_duality_lift

variable {G : ℕ → ℕ} {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.GeneratingPointData o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private theorem selected_coordinate_size_bound (hL : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) (hΦ : Φ.homogeneous_chart_data g c U T) {b : Fin (r + 1)}
    (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) {u₀ : K} (h_mem_1062 : Alg_102 (G^[2] g) (combine_selected_coordinates c U ξ T) u₀)
    (t : Fin (r + 2)) : Alg_102 (G^[2] g) (combine_selected_coordinates c U ξ T) (derivation_minor_term ξ b β u₀ t) := by
  refine Fin.cases ?_ (fun l => ?_) t
  · simpa [derivation_minor_term] using h_mem_1062
  · simpa [derivation_minor_term] using (selected_ratio_size hL hG hΦ hb β l).2

private theorem log_le_add_log_of_le_mul {x y C : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : x ≤ C * y) (hC : 0 < C) :
    Real.log x ≤ Real.log C + Real.log y := by
  have hy' : 0 < y := by
    rcases hy.lt_or_eq with hy' | hy'
    · exact hy'
    · rw [← hy', mul_zero] at h; linarith
  rw [← Real.log_mul hC.ne' hy'.ne']
  exact Real.log_le_log hx h

end growth_duality_lift

set_option maxHeartbeats 1000000 in
theorem growth_duality_lift_holds : growth_duality_lift := by
  intro G G' blo_104 hT g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ F _ _ z hz a b
  classical
  have hG : Num_100 G := blo_104.1
  have hL : Pol_100.EquivariantRadialContraction G := hT.1
  obtain ⟨s, hs⟩ := hΦ.2.2.2.1
  have homogeneous_pred := dual_family_sum_eq_delta s Φ.e hs
  have hn : Φ.n ≤ g := by
    have h1 := Φ.independent.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at h1
    have := hΦ.2.1
    omega
  have hr : r + 1 ≤ g := by have := hΦ.2.1; omega
  have h_loc_5644 : ∀ {i : ℕ} {x : K}, i ≤ 99 → Alg_102 (G^[i] g) (combine_selected_coordinates c U ξ T) x →
      x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) := fun hi hx => hz _ (alg_111 hx (iterate_le_majorant blo_104 hi g))
  have hg2 : g ≤ G^[2] g := maj_100 hG (i := 0) (by norm_num) le_rfl
  have h_loc_23709 : ξ o = 1 := Φ.reindex_auxiliary_polynomial.2.1
  have h_loc_3064 : ω.Λ o = ∅ := Φ.reindex_auxiliary_polynomial.1
  have h_ne_208 : z.val (ξ o) = 1 := by rw [h_loc_23709, number_field_extension_of_intermediate.val_100]
  have h_loc_24499 : ∀ j, algebraMap k K (c j) ∈ z.A := fun j => (h_loc_5644 (i := 0) (by norm_num) (alg_of_size_of_bounded_root hΦ j)).1
  have h_mem_2277 : ∀ l, ξ l ∈ z.A := fun l => (h_loc_5644 (i := 0) (by norm_num) (alg_of_size_coordinate_3 hΦ l)).1
  have h_le_1793 : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A := fun b l hb =>
    (h_loc_5644 (i := 2) (by norm_num) (selected_ratio_size hL hG hΦ hb (fun _ => false) l).1).1
  have hme_112 : ∀ u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K,
      (∀ b β, ξ b ≠ 0 → Alg_102 (G^[2] g) (combine_selected_coordinates c U ξ T) (u₀ b β)) →
      ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 → eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m)) ∈ z.A := by
    intro u₀ h_mem_1062 b β τ hb
    have h := generating_point_size_bound hL hG hΦ hg2 _ fun m => selected_coordinate_size_bound hL hG hΦ hb β (h_mem_1062 b β hb) (τ m)
    rw [← Function.iterate_add_apply] at h
    exact (h_loc_5644 (by norm_num) h).1
  obtain ⟨h_finite_41, h_le_2768⟩ := weighted_sequence_cardinality_bound (G := G) hG hΦ
  haveI : Fintype (WeightedSequenceRelations g Φ c U T) := Fintype.ofFinite _
  have hlo_100 : ∀ β : WeightedSequenceRelations g Φ c U T, Φ.D β.1.2 β.1.1 / β.1.1 ∈ z.A := fun β =>
    (h_loc_5644 (i := 3) (by norm_num) (inverse_and_product_size_bound hL hG hΦ le_rfl β.2.1 β.1.2).2).1
  have h_le_5357 : ∀ β : WeightedSequenceRelations g Φ c U T, z.val β.1.1 ≠ 0 := fun β =>
    (h_loc_5644 (i := 0) (by norm_num) β.2.1).2 fun h => β.2.2 (by rw [h, map_zero])
  set src : Fin (r + 1) → (Fin (r + 1) → Bool) → Option (WeightedSequenceRelations g Φ c U T) → K :=
    fun b β p => p.elim (thr_101 ξ b β o) fun p => p.1.1 with hsrc
  have h_ne_zero_541 : ∀ b β p, ξ b ≠ 0 → Alg_102 (G^[2] g) (combine_selected_coordinates c U ξ T) (src b β p) := by
    intro b β p hb
    rcases p with _ | p
    · exact (selected_ratio_size hL hG hΦ hb β o).2
    · exact alg_111 p.2.1 hg2
  set flatten_coordinates : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) × Option (WeightedSequenceRelations g Φ c U T) →
      Fin Φ.n → K := fun f m => derivation_minor_term ξ f.1 f.2.1 (src f.1 f.2.1 f.2.2.2) (f.2.2.1 m) with h_arg_13825
  have h_ne_zero_1012 : ∀ f, ξ f.1 ≠ 0 → ∀ m, Alg_102 (G^[2] g) (combine_selected_coordinates c U ξ T) (flatten_coordinates f m) := fun f hb m =>
    selected_coordinate_size_bound hL hG hΦ hb f.2.1 (h_ne_zero_541 _ _ _ hb) _
  let Y := {f : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) × Option (WeightedSequenceRelations g Φ c U T) //
    ξ f.1 ≠ 0 ∧ eva_106 Φ (flatten_coordinates f) ≠ 0}
  have h_le_4342 : Fintype.card Y ≤ G^[20] g := by
    refine (Fintype.card_subtype_le _).trans ?_
    have hP : Fintype.card (WeightedSequenceRelations g Φ c U T) ≤ G^[3] g := by rw [← Nat.card_eq_fintype_card]; exact h_le_2768
    have h := card_add_le_growth hG hr hn hP
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_option]
    calc _ = (r + 1) * 2 ^ (r + 1) * (r + 2) ^ Φ.n * (Fintype.card (WeightedSequenceRelations g Φ c U T) + 1) := by ring
      _ ≤ _ := h
  have hyA : ∀ f : Y, ∀ m, z.val (flatten_coordinates f.1 m) ≠ 0 := fun f m =>
    (h_loc_5644 (i := 2) (by norm_num) (h_ne_zero_1012 f.1 f.2.1 m)).2 fun h0 => f.2.2 (by
      unfold eva_106
      exact Matrix.det_eq_zero_of_row_eq_zero m fun t => by simp [h0])
  have h_le_5518 := homogeneous_system_growth_bound blo_104 hT hΦ (Y := Y) (fun f => flatten_coordinates f.1) h_le_4342
    (fun f m => alg_111 (h_ne_zero_1012 f.1 f.2.1 m) (maj_100 hG (by norm_num) le_rfl))
    (fun f => f.2.2) z hz
  set ν : AbsoluteValue F ℝ → ℝ := fun w => prod_max_one_abs_coeff w fun j => z.val (algebraMap k K (c j)) with hν
  have h_loc_14326 : ∀ w, 1 ≤ ν w := fun w => one_le_family_abs_bound w _
  have h_loc_23996 : ∀ v : InfinitePlace F, ∃ f : Y,
      Real.log (v ((fun β : Option (WeightedSequenceRelations g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (a v))) ≤
        Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) + Real.log (v (z.val (eva_106 Φ (flatten_coordinates f.1)))) := by
    intro v
    have hK : 0 < (((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n :=
      pow_pos (mul_pos (mul_pos (by positivity) (by positivity)) (pow_pos (by linarith [h_loc_14326 v.1]) _)) _
    have key : ∀ (q : K) (p : Option (WeightedSequenceRelations g Φ c U T)) (J : Fin Φ.n → Fin (Φ.n + 1)),
        gen_100 Φ (exists_independent_subfamily_span_eq s) q (fun b β => src b β p) J → q ∈ z.A → z.val q ≠ 0 →
        ∃ f : Y, v (z.val q) ≤ (((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n * v (z.val (eva_106 Φ (flatten_coordinates f.1))) := by
      intro q p J hq h_mem_1195 tan_101
      obtain ⟨b', β', τ, hb', hle⟩ := exists_frame_at_infinite_place hρ Φ s c g hΦ.2.2.1 z h_loc_24499 h_mem_2277 h_le_1793 q _ J hq h_mem_1195
        (hme_112 _ fun b β hb => h_ne_zero_541 b β p hb) v
      have h_loc_16021 : eva_106 Φ (fun m => derivation_minor_term ξ b' β' (src b' β' p) (τ m)) ≠ 0 := by
        intro h
        rw [h, number_field_extension_of_intermediate.place_val_zero, map_zero, mul_zero] at hle
        exact (not_le.2 (InfinitePlace.pos_iff.2 tan_101)) hle
      exact ⟨⟨(b', β', τ, p), hb', h_loc_16021⟩, hle⟩
    by_cases hc : ∃ β, a v = some β ∧ z.val (Φ.D β.1.2 β.1.1 / β.1.1) ≠ 0
    · obtain ⟨β, hβ, eva_108⟩ := hc
      obtain ⟨f, hf⟩ := key _ (some β) _ (generating_point_log_derivative hρ Φ (exists_independent_subfamily_span_eq s) homogeneous_pred β.1.1 β.1.2) (hlo_100 β) eva_108
      refine ⟨f, ?_⟩
      simp only [hβ, Option.elim]
      exact log_le_add_log_of_le_mul (InfinitePlace.pos_iff.2 eva_108) (apply_nonneg v _) hf hK
    · have hle_124 : Real.log (v ((fun β : Option (WeightedSequenceRelations g Φ c U T) =>
          β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (a v))) = 0 := by
        rcases hav : a v with _ | β
        · simp
        · have h0 : z.val (Φ.D β.1.2 β.1.1 / β.1.1) = 0 := by
            by_contra h
            exact hc ⟨β, hav, h⟩
          simp [h0]
      obtain ⟨f, hf⟩ := key 1 none Fin.succ (generating_point_successor hρ Φ (exists_independent_subfamily_span_eq s) homogeneous_pred _) (one_mem _)
        (by rw [number_field_extension_of_intermediate.val_100]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [hle_124]
      rw [number_field_extension_of_intermediate.val_100, map_one] at hf
      have := log_le_add_log_of_le_mul one_pos (apply_nonneg v _) hf hK
      rwa [Real.log_one] at this
  have lie_103 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  have hlo_131 : ∀ (w : FinitePlace F) (p p' q' : Prop) [Decidable p] [Decidable p'] [Decidable q'],
      (p → p' ∨ q') → (if p then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        (if p' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          (if q' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w p p' q' _ _ _ h
    have := lie_103 w
    by_cases hp : p
    · rw [if_pos hp]
      rcases h hp with h' | h'
      · rw [if_pos h']; split_ifs <;> linarith
      · rw [if_pos h' (c := q')]; split_ifs <;> linarith
    · rw [if_neg hp]; split_ifs <;> linarith
  set Int_100 : FinitePlace F → Prop := fun w => ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) with hPb
  have h_finite_78 : ∀ w : FinitePlace F, ∃ f : Y,
      Real.log (w ((fun β : Option (WeightedSequenceRelations g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (b w))) -
          (if ∃ t, w ((fun (β : Option (WeightedSequenceRelations g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) (b w) t) ≠ 1
            then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        Real.log (ν w.1 ^ (g * Φ.n)) + (Real.log (w (z.val (eva_106 Φ (flatten_coordinates f.1)))) -
          (if ∃ t, w (z.val (flatten_coordinates f.1 t)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
          (if Int_100 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w
    have hK : 0 < ν w.1 ^ (g * Φ.n) := pow_pos (by linarith [h_loc_14326 w.1]) _
    have key : ∀ (q : K) (p : Option (WeightedSequenceRelations g Φ c U T)) (J : Fin Φ.n → Fin (Φ.n + 1)),
        gen_100 Φ (exists_independent_subfamily_span_eq s) q (fun b β => src b β p) J → q ∈ z.A → z.val q ≠ 0 →
        ∃ (f : Y) (b' : Fin (r + 1)) (β' : Fin (r + 1) → Bool),
          (∀ m, w (z.val (flatten_coordinates f.1 m)) ≠ 1 → w (z.val (src b' β' p)) ≠ 1 ∨ Int_100 w) ∧
          (∀ l, w (z.val (thr_101 ξ b' β' l)) ≠ 1 → Int_100 w) ∧
          Real.log (w (z.val q)) ≤ Real.log (ν w.1 ^ (g * Φ.n)) + Real.log (w (z.val (eva_106 Φ (flatten_coordinates f.1)))) := by
      intro q p J hq h_mem_1195 tan_101
      obtain ⟨b', β', τ, hb', hle, hunit⟩ := exists_frame_at_finite_place hρ Φ s c g hΦ.2.2.1 z h_loc_24499 h_mem_2277 h_le_1793 q _ J hq
        h_mem_1195 (hme_112 _ fun b β hb => h_ne_zero_541 b β p hb) w
      have h_ne_zero_449 : 0 < w (z.val q) := FinitePlace.pos_iff.2 tan_101
      have h_loc_16021 : eva_106 Φ (fun m => derivation_minor_term ξ b' β' (src b' β' p) (τ m)) ≠ 0 := by
        intro h
        rw [h, number_field_extension_of_intermediate.place_val_zero, map_zero, mul_zero] at hle
        linarith
      refine ⟨⟨(b', β', τ, p), hb', h_loc_16021⟩, b', β', fun m hm => ?_, hunit,
        log_le_add_log_of_le_mul h_ne_zero_449 (apply_nonneg w _) hle hK⟩
      rcases Fin.eq_zero_or_eq_succ (τ m) with h | ⟨l, h⟩
      · refine Or.inl ?_
        have hm' : w (z.val (derivation_minor_term ξ b' β' (src b' β' p) (τ m))) ≠ 1 := hm
        rw [h] at hm'
        simpa [derivation_minor_term] using hm'
      · refine Or.inr (hunit l ?_)
        have hm' : w (z.val (derivation_minor_term ξ b' β' (src b' β' p) (τ m))) ≠ 1 := hm
        rw [h] at hm'
        simpa [derivation_minor_term] using hm'
    by_cases hc : ∃ β, b w = some β ∧ z.val (Φ.D β.1.2 β.1.1 / β.1.1) ≠ 0
    · obtain ⟨β, hβ, eva_108⟩ := hc
      obtain ⟨f, b', β', hex_100, -, exh_100⟩ :=
        key _ (some β) _ (generating_point_log_derivative hρ Φ (exists_independent_subfamily_span_eq s) homogeneous_pred β.1.1 β.1.2) (hlo_100 β) eva_108
      refine ⟨f, ?_⟩
      have hp := hlo_131 w (∃ t, w (z.val (flatten_coordinates f.1 t)) ≠ 1) (∃ t : Unit, w (z.val β.1.1) ≠ 1) (Int_100 w)
        (fun ⟨m, hm⟩ => (hex_100 m hm).imp (fun h => ⟨(), h⟩) id)
      simp only [hβ, Option.elim]
      linarith
    · have hle_124 : Real.log (w ((fun β : Option (WeightedSequenceRelations g Φ c U T) =>
          β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (b w))) = 0 := by
        rcases hbw : b w with _ | β
        · simp
        · have h0 : z.val (Φ.D β.1.2 β.1.1 / β.1.1) = 0 := by
            by_contra h
            exact hc ⟨β, hbw, h⟩
          simp [h0]
      obtain ⟨f, b', β', hex_100, har_102, exh_100⟩ := key 1 none Fin.succ (generating_point_successor hρ Φ (exists_independent_subfamily_span_eq s) homogeneous_pred _)
        (one_mem _) (by rw [number_field_extension_of_intermediate.val_100]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [number_field_extension_of_intermediate.val_100, map_one, Real.log_one] at exh_100
      have hp := hlo_131 w (∃ t, w (z.val (flatten_coordinates f.1 t)) ≠ 1) False (Int_100 w) (fun ⟨m, hm⟩ => by
        rcases hex_100 m hm with h | h
        · exact Or.inr (har_102 o h)
        · exact Or.inr h)
      have hours : 0 ≤ (if ∃ t, w ((fun (β : Option (WeightedSequenceRelations g Φ c U T)) (_ : Unit) =>
          β.elim 1 fun β => z.val β.1.1) (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact lie_103 w
        · exact le_rfl
      rw [if_neg not_false] at hp
      rw [hle_124]
      linarith
  choose a' ha' using h_loc_23996
  choose b' hb' using h_finite_78
  have h_loc_14640 : ∀ (β : Option (WeightedSequenceRelations g Φ c U T)) (t : Unit),
      (fun (β : Option (WeightedSequenceRelations g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) β t ≠ 0 := by
    rintro (_ | β) t
    · simp
    · simpa using h_le_5357 β
  have h_loc_19258 : (Function.support fun w : FinitePlace F => Real.log (ν w.1)).Finite := by
    have hfin : (⋃ j, {w : FinitePlace F | 1 < w (z.val (algebraMap k K (c j)))}).Finite := by
      refine Set.finite_iUnion fun j => ?_
      by_cases hj : z.val (algebraMap k K (c j)) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (algebraMap k K (c j))) := hw
        rw [hj, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hj).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    by_contra hnot
    apply hw
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hnot
    have h1 : ν w.1 = 1 := Finset.prod_eq_one fun j _ => max_eq_left (hnot j)
    simp [h1]
  have hlo_134 : (Function.support fun w : FinitePlace F => Real.log (ν w.1 ^ (g * Φ.n))).Finite :=
    h_loc_19258.subset fun w hw h0 => hw (by
      show Real.log (ν w.1 ^ (g * Φ.n)) = 0
      rw [Real.log_pow, show Real.log (ν w.1) = 0 from h0, mul_zero])
  have hfi_100 : {w | Int_100 w}.Finite := by
    have hfin : (⋃ l, {w : FinitePlace F | 1 < w (z.val (ξ l))}).Finite := by
      refine Set.finite_iUnion fun l => ?_
      by_cases hl : z.val (ξ l) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (ξ l)) := hw
        rw [hl, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    obtain ⟨l, hl⟩ := hw o h_loc_3064
    rw [h_ne_208, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hcmp := com_105
    (fun β : Option (WeightedSequenceRelations g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1))
    (fun (β : Option (WeightedSequenceRelations g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) a b
    (fun f : Y => z.val (eva_106 Φ (flatten_coordinates f.1))) (fun f m => z.val (flatten_coordinates f.1 m)) a' b' h_loc_14640 hyA
    (fun v => Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n)) (fun w => Real.log (ν w.1 ^ (g * Φ.n)))
    hlo_134 Int_100 hfi_100 ha' (fun w => by convert hb' w)
  have h_le_6571 := h_le_5518 a' b'
  have noe_100 := ArithmeticExtensions_2.finite_place_comparison_of_empty_support ω (fun l => z.val (ξ l)) o h_ne_208 h_loc_3064 Int_100 fun w h => h
  have h_le_213 : 0 ≤ ω.filtered_finite_place_log_norm_sum (fun l => z.val (ξ l)) := by
    have h := ArithmeticExtensions_2.finite_place_comparison_of_empty_support ω (fun l => z.val (ξ l)) o h_ne_208 h_loc_3064 (fun _ => False)
      fun w h => h.elim
    simpa using h
  set C₀ : ℝ := Real.log ((r : ℝ) + 2) + g * Real.log 2 with hC₀
  have h_loc_5629 : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) =
      (v.mult : ℝ) * (Φ.n * C₀) + (Φ.n * g) * ((v.mult : ℝ) * Real.log (ν v.1)) := by
    intro v
    have h_loc_5653 : ν v.1 ≠ 0 := by linarith [h_loc_14326 v.1]
    rw [Real.log_pow, Real.log_mul (by positivity) (pow_ne_zero _ h_loc_5653), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_pow, hC₀]
    ring
  have h_le_8262 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) =
      finrank ℚ F * (Φ.n * C₀) + (Φ.n * g) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) := by
    rw [Finset.sum_congr rfl fun v _ => h_loc_5629 v, Finset.sum_add_distrib, sum_infinite_places_eq_sum_embeddings_1, ← Finset.mul_sum]
  have h_le_5319 : ∑ᶠ w : FinitePlace F, Real.log (ν w.1 ^ (g * Φ.n)) =
      (g * Φ.n) * ∑ᶠ w : FinitePlace F, Real.log (ν w.1) := by
    simp_rw [Real.log_pow]
    rw [mul_finsum]
    push_cast
    rfl
  set Hc : ℝ := ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) with h_loc_1738
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) + ∑ᶠ w : FinitePlace F, Real.log (ν w.1) =
      Hc := sum_local_logs_eq_sum_heights (F := F) fun j => z.val (algebraMap k K (c j))
  have h_le_4751 : 0 ≤ Hc := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have h4 : (4 * (Φ.n * g) : ℝ) ≤ G' g := by
    exact_mod_cast (mul_four_le_mul_of_zero_or_le hG hn).trans (iterate_le_majorant blo_104 (i := 5) (by norm_num) g)
  have h_le_7478 : (1 : ℝ) ≤ G' g := by
    have h : g ≤ G' g := iterate_le_majorant blo_104 (i := 0) (by norm_num) g
    have : 1 ≤ G' g := by omega
    exact_mod_cast this
  have exists_weighted_homogeneous_monic_relation : (2 * (finrank ℚ F * (Φ.n * (g + 1 + g))) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast (degree_product_le_iterate hG hn (d := finrank ℚ F)).trans
      (iterate_le_majorant blo_104 (i := 8) (by norm_num) _)
  have h_le_4572 : C₀ ≤ g + 1 + g := by
    have h1 : Real.log ((r : ℝ) + 2) ≤ r + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < r + 2 by positivity); linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hr' : (r : ℝ) + 1 ≤ g := by exact_mod_cast hr
    have h3 : (g : ℝ) * Real.log 2 ≤ g := by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
    rw [hC₀]; linarith
  have coefficient_norm_4 := one_le_one_add_log_discr F
  have h_loc_9808 : (finrank ℚ F : ℝ) * (Φ.n * C₀) ≤ G' (g + finrank ℚ F) / 2 * (1 + Real.log |(discr F : ℝ)|) := by
    have analytic_geometry : 0 ≤ C₀ := by
      rw [hC₀]
      have := Real.log_nonneg (show (1 : ℝ) ≤ r + 2 by linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      positivity
    have e1 : (finrank ℚ F : ℝ) * (Φ.n * C₀) ≤ finrank ℚ F * (Φ.n * (g + 1 + g)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left h_le_4572 (Nat.cast_nonneg _)
    have e2 : (0 : ℝ) ≤ G' (g + finrank ℚ F) := Nat.cast_nonneg _
    nlinarith
  have h_loc_20211 : (Φ.n * g : ℝ) * Hc ≤ G' g / 4 * Hc := by
    apply mul_le_mul_of_nonneg_right _ h_le_4751
    linarith
  have h_loc_16941 : ω.filtered_finite_place_log_norm_sum (fun l => z.val (ξ l)) ≤ G' g * ω.filtered_finite_place_log_norm_sum (fun l => z.val (ξ l)) := by
    nlinarith
  have h_loc_19712 : (0 : ℝ) ≤ G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
  unfold HomogeneousCoefficientSystem.system_height
  rw [h_le_8262, h_le_5319] at hcmp
  have h_loc_6512 : (Φ.n * g : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) +
      (g * Φ.n) * ∑ᶠ w : FinitePlace F, Real.log (ν w.1) = (Φ.n * g) * Hc := by
    rw [← hsum]; ring
  nlinarith


end Corollaries_1.LogCotangent_1

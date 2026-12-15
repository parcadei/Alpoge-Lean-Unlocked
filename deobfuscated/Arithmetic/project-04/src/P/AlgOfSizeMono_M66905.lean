module
public import P.DifferentialPointConfiguration_M63776
public import P.ValEqHomOfMem_M13141
public import P.Jump_M35996
public import P.ExistsIntegralPolynomialRelation_M42970

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open AbcStatement_1 NumberField MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.bombieri_lang_height_hypothesis w_arith.V.weighted_order_bound
open Fintype (card)

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (h : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

section Val
variable {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

private theorem residue_congr_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  unfold FieldValuedPoint.val
  rw [dite_eq_left (z.A.mul_mem hx hy), dite_eq_left hx, dite_eq_left hy, ← map_mul]
  rfl

private theorem val_int_cast (m : ℤ) : z.val (m : K) = m := by
  unfold FieldValuedPoint.val
  rw [dite_eq_left (intCast_mem z.A m)]
  have : (⟨(m : K), intCast_mem z.A m⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
  rw [this, map_intCast]

private theorem val_100 : z.val (1 : K) = 1 := by simpa using val_int_cast z 1

private theorem map_inv_of_mem {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  refine (eq_inv_of_mul_eq_one_right ?_)
  rw [← residue_congr_mul z hx hx', mul_inv_cancel₀ h0]
  exact val_100 z

end Val

private theorem abs_int_cast_le {F : Type} [Field F] (w : AbsoluteValue F ℝ) (m : ℤ) : w (m : F) ≤ m.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa using w.apply_nat_le_self n
  · simpa [AbsoluteValue.map_neg] using w.apply_nat_le_self n

theorem field_absolute_bound_of_lift : field_absolute_bound := by
  intro G G' hL hS hR E g α β _ _ a b ha hb H F _ _ z w hz hw
  classical
  have hG := hL.1
  have h_mem_1466 := hS.1
  have h_loc_9611 : ∀ {i : ℕ}, i ≤ 99 → G^[i] g ≤ G' g := fun hi => Lift.le hL le_rfl hi
  have h_iff_13 : ∀ {i : ℕ} {f : E.K}, i ≤ 99 → Alg_102 (G^[i] g) E.y f → f ∈ z.A :=
    fun hi hf => hz _ (alg_111 (h_loc_9611 hi) hf)
  obtain ⟨k₁, hk₁⟩ : ∃ k, b k ≠ 0 := by
    obtain ⟨k, hk⟩ := H ⊤ (fun _ => trivial) (fun _ => trivial)
    refine ⟨k, fun h0 => ?_⟩
    rw [h0, map_zero, Valuation.map_zero] at hk
    exact absurd hk (not_le.2 zero_lt_one)
  have hinv : ∀ k, Alg_102 (G^[1] g) E.y (b k)⁻¹ := fun k =>
    (h_mem_1466 E g (b k) (b k) (hb.2.2 k) (hb.2.2 k)).2.2.2.1
  have h_loc_5200 : ∀ k, b k ∈ z.A := fun k => h_iff_13 (i := 0) (by norm_num) (hb.2.2 k)
  have h_mem_834 : ∀ k, (b k)⁻¹ ∈ z.A := fun k => h_iff_13 (by norm_num) (hinv k)
  have h_loc_3417 : ∀ k, b k ≠ 0 → z.val (b k) ≠ 0 := fun k hk h0 => by
    have := residue_congr_mul z (h_loc_5200 k) (h_mem_834 k)
    rw [mul_inv_cancel₀ hk, h0, zero_mul] at this
    exact one_ne_zero ((val_100 z).symm.trans this)
  have : Nonempty β := ⟨k₁⟩
  obtain ⟨k₀, hk₀⟩ := Finite.exists_max fun k => w (z.val (b k))
  have hb₀ : b k₀ ≠ 0 := by
    intro h0
    have h1 := hk₀ k₁
    have h2 : z.val (b k₀) = 0 := by
      rw [h0]; simpa using val_int_cast z (K := E.K) 0
    rw [h2, map_zero] at h1
    exact absurd h1 (not_le.2 (w.pos (h_loc_3417 k₁ hk₁)))
  have hv₀ := h_loc_3417 k₀ hb₀
  have hw₀ : 0 < w (z.val (b k₀)) := w.pos hv₀
  let c : Empty → E.K := fun e => e.elim
  let y : α ⊕ β → E.K := Sum.elim a fun k => b k * (b k₀)⁻¹
  have hq : ∀ k, Alg_102 (G^[2] g) E.y (b k * (b k₀)⁻¹) := fun k => by
    rw [show G^[2] g = G (G^[1] g) from Function.iterate_succ_apply' G 1 g]
    exact (h_mem_1466 E (G^[1] g) (b k) (b k₀)⁻¹ (alg_111 (hG.le_iterate_of_growth 1 g) (hb.2.2 k)) (hinv k₀)).2.1
  have hcard : card E.τ ≤ G^[2] g := hb.1.trans (hG.le_iterate_of_growth 2 g)
  have hFc : E.Inv_100 (G^[2] g) c := ⟨hcard, by simp, fun l => l.elim⟩
  have h_lt_369 : E.Inv_100 (G^[2] g) y := by
    refine ⟨hcard, ?_, ?_⟩
    · rw [Fintype.card_sum]
      exact hG.up (hG.lev_100 (i := 0) ha.2.1 hb.2.1) (by norm_num)
    · rintro (i | k)
      · exact alg_111 (hG.le_iterate_of_growth 2 g) (ha.2.2 i)
      · exact hq k
  have hρ : Alg_102 (G^[2] g) E.y (b k₀)⁻¹ := alg_111 (hG.iterate_le_size_add_mul (by norm_num) le_rfl) (hinv k₀)
  have hgen : ∀ q : ℚ, (q : E.K) ∈ Algebra.adjoin (gen c) (Set.range y) := fun q => by
    have h1 : (q : E.K) ∈ gen c := by simp
    exact (Algebra.adjoin (gen c) (Set.range y)).algebraMap_mem (⟨(q : E.K), h1⟩ : gen c)
  have hsub : ∀ V : ValuationSubring E.K, (Algebra.adjoin (gen c) (Set.range y) : Set E.K) ⊆ V →
      (b k₀)⁻¹ ∈ V := by
    intro V hV
    by_contra hnot
    obtain ⟨O, hO⟩ := exists_valuation_subring_algebraic_closure V
    obtain ⟨k, hk⟩ := H O (fun q => by
        rw [← map_ratCast (algebraMap E.K (AlgebraicClosure E.K)) q, hO]
        exact hV (hgen q))
      (fun i => (hO _).2 (hV (Algebra.subset_adjoin ⟨Sum.inl i, rfl⟩)))
    have h_loc_1268 : b k ≠ 0 := by
      rintro h0
      rw [h0, map_zero, Valuation.map_zero] at hk
      exact absurd hk (not_le.2 zero_lt_one)
    have hx : algebraMap E.K (AlgebraicClosure E.K) (b k) ≠ 0 := (map_ne_zero _).2 h_loc_1268
    rw [Valuation.one_le_val_iff _ hx, ValuationSubring.valuation_le_one_iff, ← map_inv₀, hO] at hk
    have hqV : b k * (b k₀)⁻¹ ∈ V := hV (Algebra.subset_adjoin ⟨Sum.inr k, rfl⟩)
    apply hnot
    have := V.mul_mem _ _ hk hqV
    rwa [← mul_assoc, inv_mul_cancel₀ h_loc_1268, one_mul] at this
  have hint : IsIntegral (Algebra.adjoin (gen c) (Set.range y)) (b k₀)⁻¹ := by
    set A := Algebra.adjoin (gen c) (Set.range y)
    have hmem : (b k₀)⁻¹ ∈ ⨅ V : {V : ValuationSubring E.K // (A : Set E.K) ⊆ V.toSubring}, V.1.toSubring :=
      Subring.mem_iInf.2 fun V => hsub V.1 V.2
    rw [iInf_valuationSubring_superset] at hmem
    obtain ⟨p, hp, hpx⟩ := hmem
    have hle : Subring.closure (A : Set E.K) ≤ A.toSubring := Subring.closure_le.2 fun x hx => hx
    refine ⟨p.map (Subring.inclusion hle), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx
  obtain ⟨S, h_finite_53, h_mem_2392, h_le_6888⟩ := hR E (G^[2] g) Empty (α ⊕ β) c y (b k₀)⁻¹ hFc h_lt_369 hρ hint
  have h_loc_16074 : ∀ s ∈ S, Alg_102 (G^[3] g) E.y s := fun s hs => by
    rw [Function.iterate_succ_apply' G 2 g]
    exact h_finite_53.2 s hs
  have hc0 : gen c = ⊥ := by
    show IntermediateField.adjoin ℚ (Set.range c) = ⊥
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  have log_height_rat_cast_le_1 : ∀ s ∈ S, ∃ r : ℚ, algebraMap ℚ E.K r = s := fun s hs =>
    IntermediateField.mem_bot.1 (hc0 ▸ h_mem_2392 s hs)
  choose r hr using log_height_rat_cast_le_1
  have hden : ∀ s (hs : s ∈ S), (r s hs).den ≤ 2 ^ G^[3] g ∧ (r s hs).num.natAbs ≤ 2 ^ (2 * G^[3] g) :=
    fun s hs => w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.HomogeneousSpecialization.norm_bound_of_injective_on_generators E.indep _ (by rw [hr]; exact h_loc_16074 s hs)
  set N := ∏ s ∈ S.attach, (r s.1 s.2).den
  have h_le_1119 : 0 < N := Finset.prod_pos fun s _ => (r s.1 s.2).den_pos
  have hdvd : ∀ s (hs : s ∈ S), (r s hs).den ∣ N := fun s hs =>
    Finset.dvd_prod_of_mem (fun s : S => (r s.1 s.2).den) (Finset.mem_attach _ ⟨s, hs⟩)
  have h2 : 2 ≤ G^[3] g := by have := hG.add_le_iterate_succ_of_le_iterate_2 3 g; omega
  have h4 : 2 ^ G^[3] g ≤ G^[4] g := hG.two_pow_succ_le_of_scale_separation (i := 3) le_rfl
  have hN : N ≤ G^[5] g := by
    have hc : S.attach.card ≤ G^[4] g := by
      rw [Finset.card_attach]
      exact hG.up (i := 3) (by rw [Function.iterate_succ_apply' G 2 g]; exact h_finite_53.1) (by norm_num)
    calc N ≤ (2 ^ G^[3] g) ^ S.attach.card := Finset.prod_le_pow_card _ _ _ fun s _ => (hden s.1 s.2).1
      _ ≤ (G^[4] g) ^ (G^[4] g) :=
          (Nat.pow_le_pow_right (Nat.one_le_two_pow) hc).trans (Nat.pow_le_pow_left h4 _)
      _ ≤ G^[5] g := hG.pow_le_span_bounded_monomials le_rfl le_rfl
  set M := N * 2 ^ (2 * G^[3] g) with h_arg_5284
  have hM : G (G^[2] g) * M ≤ G' g := by
    have h5 : 2 ^ (2 * G^[3] g) ≤ G^[5] g := hG.two_pow_succ_le_of_scale_separation (hG.mat_101 (i := 3) h2 le_rfl)
    have abv_100 : M ≤ G^[6] g := hG.mat_101 hN h5
    rw [← Function.iterate_succ_apply' G 2 g]
    exact h_loc_9611 (i := 7) (by norm_num) |>.trans' (hG.mat_101 (hG.up (i := 3) le_rfl (by norm_num)) abv_100)
  have hSA : ∀ s ∈ S, s ∈ z.A := fun s hs => h_iff_13 (i := 3) (by norm_num) (h_loc_16074 s hs)
  have h_ne_126 : ∀ s (hs : s ∈ S), z.val s * (N : F) = (((r s hs).num * (N / (r s hs).den : ℕ) : ℤ) : F) := by
    intro s hs
    have h1 : s * (((r s hs).den : ℤ) : E.K) = ((r s hs).num : E.K) := by
      obtain ⟨q, hq⟩ : ∃ q : ℚ, q = r s hs := ⟨_, rfl⟩
      have hrs := hr s hs
      rw [← hq] at hrs ⊢
      rw [← hrs]
      calc algebraMap ℚ E.K q * ((q.den : ℤ) : E.K) = algebraMap ℚ E.K (q * ((q.den : ℤ) : ℚ)) := by
            rw [map_mul, map_intCast]
        _ = (q.num : E.K) := by rw [Int.cast_natCast, Rat.mul_den_eq_num, map_intCast]
    have h2 := congrArg z.val h1
    rw [residue_congr_mul z (hSA s hs) (intCast_mem _ _), val_int_cast, val_int_cast] at h2
    have h3 : (N : F) = (((r s hs).den : ℤ) : F) * ((N / (r s hs).den : ℕ) : F) := by
      rw [Int.cast_natCast, ← Nat.cast_mul, Nat.mul_div_cancel' (hdvd s hs)]
    rw [h3, ← mul_assoc, h2, Int.cast_mul, Int.cast_natCast]
  have h_le_5601 : 0 < w (N : F) := w.pos (Nat.cast_ne_zero.2 h_le_1119.ne')
  have hyA : ∀ i, y i ∈ z.A := by
    rintro (i | k)
    · exact h_iff_13 (i := 0) (by norm_num) (ha.2.2 i)
    · exact h_iff_13 (i := 2) (by norm_num) (hq k)
  have hy1 : ∀ i, w (z.val (y i)) ≤ 1 := by
    rintro (i | k)
    · exact hw i
    · show w (z.val (b k * (b k₀)⁻¹)) ≤ 1
      rw [residue_congr_mul z (h_loc_5200 k) (h_mem_834 k₀), map_inv_of_mem z (h_loc_5200 k₀) (h_mem_834 k₀) hb₀, map_mul, map_inv₀, ← div_eq_mul_inv]
      exact (div_le_one hw₀).2 (hk₀ k)
  have h_loc_1999 : w (z.val (b k₀)⁻¹) = (w (z.val (b k₀)))⁻¹ := by
    rw [map_inv_of_mem z (h_loc_5200 k₀) (h_mem_834 k₀) hb₀, map_inv₀]
  have h_loc_15685 : ∀ s (hs : s ∈ S), w (z.val s) * w (N : F) = w ((((r s hs).num * (N / (r s hs).den : ℕ) : ℤ)) : F) :=
    fun s hs => by rw [← map_mul, h_ne_126 s hs]
  refine ⟨N, hN.trans (h_loc_9611 (by norm_num)), h_le_1119, k₀, ?_⟩
  unfold etale_solution_of_coarsening
  split_ifs with hna
  ·
    have h_integrable_48 : ∀ m : ℤ, w (m : F) ≤ 1 := fun m =>
      hna.apply_intCast_le_one (by simp) w.map_one (fun x => w.map_neg x)
    have h_le_4626 : 1 ≤ 1 / w (N : F) :=
      (one_le_div h_le_5601).2 (by simpa using h_integrable_48 N)
    have h_le_4570 : ∀ s ∈ S, w (z.val s) ≤ 1 / w (N : F) := fun s hs =>
      (le_div_iff₀ h_le_5601).2 ((h_loc_15685 s hs).trans_le (h_integrable_48 _))
    have h := (h_le_6888 F z hSA hyA (h_mem_834 k₀) w _ h_le_4626 h_le_4570 hy1).2 hna
    rw [h_loc_1999, inv_eq_one_div, div_le_div_iff₀ hw₀ h_le_5601, one_mul, one_mul] at h
    rw [one_mul]
    exact h
  ·
    have hMN : (N : ℝ) ≤ M := by
      rw [h_arg_5284]; exact_mod_cast Nat.le_mul_of_pos_right N (Nat.two_pow_pos _)
    have h_le_4626 : 1 ≤ (M : ℝ) / w (N : F) :=
      (one_le_div h_le_5601).2 ((w.apply_nat_le_self N).trans hMN)
    have h_le_4570 : ∀ s ∈ S, w (z.val s) ≤ (M : ℝ) / w (N : F) := by
      intro s hs
      refine (le_div_iff₀ h_le_5601).2 ((h_loc_15685 s hs).trans_le ((abs_int_cast_le w _).trans ?_))
      rw [Int.natAbs_mul, Int.natAbs_natCast, h_arg_5284, mul_comm N]
      exact_mod_cast Nat.mul_le_mul (hden s hs).2 (Nat.div_le_self _ _)
    have h := (h_le_6888 F z hSA hyA (h_mem_834 k₀) w _ h_le_4626 h_le_4570 hy1).1
    rw [h_loc_1999] at h
    have h_loc_3028 : (G (G^[2] g) : ℝ) * M ≤ G' g := by exact_mod_cast hM
    calc w (N : F) = (w (z.val (b k₀)))⁻¹ * (w (N : F) * w (z.val (b k₀))) := by field_simp
      _ ≤ (G (G^[2] g) : ℝ) * (M / w (N : F)) * (w (N : F) * w (z.val (b k₀))) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = (G (G^[2] g) : ℝ) * M * w (z.val (b k₀)) := by field_simp
      _ ≤ G' g * w (z.val (b k₀)) := mul_le_mul_of_nonneg_right h_loc_3028 hw₀.le

end w_arith.V.EffectiveHeightBounds.HeightTransfer_1

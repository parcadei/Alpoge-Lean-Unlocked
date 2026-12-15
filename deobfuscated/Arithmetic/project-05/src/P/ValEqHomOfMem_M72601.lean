module
public import P.AlgOfSizeMono_M11521
public import P.ExistsAnalyticInverseAdd_M62924
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AbcStatement_1 NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.V.SchemeSetting_1
open log_height_of_extension_laws

private theorem alg_of_size_mono {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, wed_100⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, wed_100⟩

private theorem val_eq_hom_of_mem {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {a : K} (ha : a ∈ z.A) :
    z.val a = z.φ ⟨a, ha⟩ := by
  simp [FieldValuedPoint.val, ha]

private theorem point_val_mul {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {a c : K} (ha : a ∈ z.A)
    (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hc, val_eq_hom_of_mem z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem place_val_zero {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z z.A.zero_mem]
  exact map_zero z.φ

private theorem factorial_growth_bound_mono (hPL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F) {a c : ℕ}
    (h : a ≤ c) : w.bound (counting_profile_condition_factorial a) ≤ w.bound (counting_profile_condition_factorial c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : counting_profile_condition_factorial c = counting_profile_condition_factorial a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (counting_profile_condition_factorial a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (counting_profile_condition_factorial a) 1).1) (hl ⟨m, hm0⟩ 1).1

theorem log_height_extension_laws : log_height_of_extension_laws := by
  intro hPL G G' h_le_8207 hL hC h_le_7061 g P T s t b hP hT hs ht hb hF F _ _ z w hz hw
  have hG := h_le_8207.1
  let E : FinitelyIndexedField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hn := arity_le_of_height_index hP
  obtain ⟨h_finite_53, hSc⟩ := hC E g (show Fintype.card (Fin P.n) ≤ g by simpa using hn)
  let S : Set P.K := {f | Alg_102 g (P.x ∘ T) f}
  have : Fintype S := h_finite_53.fintype
  have h_loc_14249 : Fintype.card S ≤ G g := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  let g₁ := G^[4] g
  have h_le_5533 : g ≤ g₁ := hG.le_iterate_of_growth 4 g
  have h_le_5576 : G g₁ ≤ G' g := h_le_8207.le (i := 5) (Function.iterate_succ_apply' G 4 g).ge (by norm_num)
  have hsize : ∀ u : Fin P.n → S, Alg_102 (G^[3] g) (P.x ∘ T) (P.der_117 fun i => (u i : P.K)) ∧
      Alg_102 (G^[4] g) (P.x ∘ T) (b * P.der_117 fun i => (u i : P.K)) :=
    fun u => prime_power_window_algebraic_bound hG hL hP hT hb fun i => (u i).2
  have hcard : Fintype.card (Fin P.n → S) ≤ g₁ := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.up (hG.pow_le_span_bounded_monomials (i := 1) (by simpa using h_loc_14249) (hn.trans (hG.le_iterate_of_growth 1 g))) (by norm_num)
  have h_loc_6618 : E.Inv_100 g₁ t :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using hn.trans h_le_5533, by simpa using hs.trans h_le_5533,
      fun l => alg_of_size_mono h_le_5533 (ht l)⟩
  have hFc : E.Inv_100 g₁ fun u : Fin P.n → S => b * P.der_117 fun i => (u i : P.K) :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using hn.trans h_le_5533, hcard, fun u => (hsize u).2⟩
  have com_102 : ∀ O : ValuationSubring E.K, rationals_and_tuple_mem_valuation_subring O t →
      ∃ u : Fin P.n → S, 1 ≤ O.valuation (b * P.der_117 fun i => (u i : P.K)) := by
    intro O hO
    obtain ⟨u, hu, h1⟩ := hF O hO
    exact ⟨fun i => ⟨u i, hu i⟩, h1⟩
  have hgen : point_complexity_bound (G g₁) E.y z := fun f hf => hz f (alg_of_size_mono h_le_5576 hf)
  obtain ⟨j, hj⟩ := h_le_7061 E g₁ (Fin s) (Fin P.n → S) t _ h_loc_6618 hFc com_102 F z w hgen
    fun l => (hw l).trans (factorial_growth_bound_mono hPL w h_le_5533)
  set u : Fin P.n → P.K := fun i => (j i : P.K)
  have h_loc_5200 : b ∈ z.A := hz b (alg_of_size_mono (h_le_8207.le (i := 0) le_rfl (by norm_num)) hb)
  have hme_112 : P.der_117 u ∈ z.A := hz _ (alg_of_size_mono (h_le_8207.le (i := 3) le_rfl (by norm_num)) (hsize j).1)
  have level_ne_one := (hPL F).1 w
  have exc_100 := (hPL F).2.1 w
  have hj' : 1 ≤ w.bound (counting_profile_condition_factorial (G g₁)) * (w.norm (z.val b) * w.norm (z.val (P.der_117 u))) := by
    rw [← (level_ne_one _ _).1, ← point_val_mul z h_loc_5200 hme_112]
    exact hj
  have hB1 : 1 ≤ w.bound (counting_profile_condition_factorial (G g₁)) := (exc_100 _ 1).1
  have hnb := (level_ne_one (z.val b) 1).2.2.1
  have h_mem_733 := (level_ne_one (z.val (P.der_117 u)) 1).2.2.1
  have hpos : 0 < w.norm (z.val b) * w.norm (z.val (P.der_117 u)) := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have analytic_polynomial_condition_of_special_linear : 0 < w.norm (z.val b) := lt_of_le_of_ne hnb fun h => by rw [← h, zero_mul] at hpos; exact lt_irrefl _ hpos
  have h_loc_16021 : 0 < w.norm (z.val (P.der_117 u)) :=
    lt_of_le_of_ne h_mem_733 fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl _ hpos
  refine ⟨u, fun i => (j i).2, fun h0 => ?_, ?_⟩
  · rw [h0, place_val_zero, ((level_ne_one 0 1).2.2.2.1).2 rfl] at h_loc_16021
    exact lt_irrefl _ h_loc_16021
  · have exh_100 : 0 ≤ Real.log (w.bound (counting_profile_condition_factorial (G g₁))) + Real.log (w.norm (z.val b)) +
        Real.log (w.norm (z.val (P.der_117 u))) := by
      rw [← Real.log_mul (by positivity) analytic_polynomial_condition_of_special_linear.ne', ← Real.log_mul (by positivity) h_loc_16021.ne']
      exact Real.log_nonneg (by rw [mul_assoc]; exact hj')
    have h_loc_20404 := Real.log_le_log (by positivity) (factorial_growth_bound_mono hPL w h_le_5576)
    linarith

end w_arith.MonotoneChainCompleteness

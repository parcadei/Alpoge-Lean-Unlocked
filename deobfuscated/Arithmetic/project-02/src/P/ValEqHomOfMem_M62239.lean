module
public import P.LocalValuationCondition_M30898
public import P.AlgOfSizeMono_M11521
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations.local_valuation_hypothesis_of_lift
open AbcStatement_1 NumberField Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.V.SchemeSetting_1
open w_arith.MonotoneChainCompleteness w_arith.MonotoneChainCompleteness.log_height_of_extension_laws

private theorem alg_of_size_mono {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, wed_100⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, wed_100⟩

private theorem height_index_condition_mono {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : height_index_condition g P T) : height_index_condition g' P T := by
  obtain ⟨hM, hind, hx, hB⟩ := hP
  exact ⟨hM.trans h, hind, fun c => alg_of_size_mono h (hx c),
    fun j => ⟨(hB j).1.trans h, (hB j).2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩⟩

private theorem val_eq_hom_of_mem {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {a : K} (ha : a ∈ z.A) :
    z.val a = z.φ ⟨a, ha⟩ := by
  simp [FieldValuedPoint.val, ha]

private theorem point_val_mul {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {a c : K} (ha : a ∈ z.A)
    (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hc, val_eq_hom_of_mem z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem point_val_pow_1 {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {a : K} (ha : a ∈ z.A) (e : ℕ) :
    z.val (a ^ e) = z.val a ^ e := by
  rw [val_eq_hom_of_mem z ha, val_eq_hom_of_mem z (z.A.pow_mem ha e)]
  exact map_pow z.φ ⟨a, ha⟩ e

private theorem place_norm_pow_1 (hPL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 := (hl 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [mul_one] at h1
    rw [pow_zero, pow_zero]
    exact (mul_right_eq_self₀.mp h1.symm).resolve_right h0
  | succ k ih => rw [pow_succ, (hl _ _).1, ih, pow_succ]

private theorem factorial_growth_bound_mono (hPL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F) {a c : ℕ}
    (h : a ≤ c) : w.bound (counting_profile_condition_factorial a) ≤ w.bound (counting_profile_condition_factorial c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : counting_profile_condition_factorial c = counting_profile_condition_factorial a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (counting_profile_condition_factorial a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (counting_profile_condition_factorial a) 1).1) (hl ⟨m, hm0⟩ 1).1

theorem algebraic_size_bound_of_multi_index {G : ℕ → ℕ} (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : height_index_condition g P T) (hT : GeometricAuxiliaryHypotheses.admissible_multi_index P T) {c : P.K} {e : ℕ} (he : e ≤ g)
    (hc : Alg_102 g (P.x ∘ T) c) {u : Fin P.n → P.K} (hu : ∀ l, Alg_102 (G g) (P.x ∘ T) (u l)) :
    Alg_102 (G^[4] g) (P.x ∘ T) (P.der_117 u) ∧
      Alg_102 (G^[6] g) (P.x ∘ T) (c * P.der_117 u ^ e) := by
  classical
  let E : FinitelyIndexedField := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hg1 : g ≤ G g := hG.le_iterate_of_growth 1 g
  have hx0 : Alg_102 g (P.x ∘ T) (P.x 0) := hP.2.2.1 0
  have blo_104 : Alg_102 (G^[4] g) (P.x ∘ T) (P.der_117 u) :=
    (prime_power_window_algebraic_bound hG hL (height_index_condition_mono hg1 hP) hT (alg_of_size_mono hg1 hx0) hu).1
  refine ⟨blo_104, ?_⟩
  have h0 : Alg_102 (G^[4] g) (P.x ∘ T) (0 : P.K) := by
    rw [Function.iterate_succ_apply']
    have h := (hL.1 E (G^[3] g) _ _ (alg_of_size_mono (hG.le_iterate_of_growth 3 g) hx0)
      (alg_of_size_mono (hG.le_iterate_of_growth 3 g) hx0)).2.2.2.2.2 0 (by simp)
    rw [Int.cast_zero] at h
    exact h
  have ten_101 : Alg_102 (G^[5] g) (P.x ∘ T) (P.der_117 u ^ e) := by
    have dif_105 := (hL.2.1 E (G^[4] g) (Fin e)).2 (Matrix.diagonal fun _ : Fin e => P.der_117 u)
      (by rw [Fintype.card_fin]; exact he.trans (hG.le_iterate_of_growth 4 g)) fun i j => by
        rw [Matrix.diagonal_apply]
        split_ifs
        · exact blo_104
        · exact h0
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at dif_105
    rw [Function.iterate_succ_apply']
    exact dif_105
  rw [Function.iterate_succ_apply']
  exact (hL.1 E (G^[5] g) _ _ (alg_of_size_mono (hG.le_iterate_of_growth 5 g) hc) ten_101).2.1

end w_arith.MonotoneChainCompleteness.ArithmeticValuations.local_valuation_hypothesis_of_lift

namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations
open AbcStatement_1 NumberField Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.V.SchemeSetting_1
open w_arith.MonotoneChainCompleteness w_arith.MonotoneChainCompleteness.log_height_of_extension_laws local_valuation_hypothesis_of_lift

theorem place_extension : local_valuation_hypothesis_of_lift := by
  classical
  intro hPL G G' h_le_8207 hL hC h_le_7061 hDF g P T s n e t b hP hT hs hn he ht hb analytic_polynomial_condition_of_special_linear height_ratio_le F _ _ z w hz hw
  have hG := h_le_8207.1
  let E : FinitelyIndexedField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have h_le_6114 := arity_le_of_height_index hP
  have hg1 : g ≤ G g := hG.le_iterate_of_growth 1 g
  obtain ⟨h_finite_53, hSc⟩ := hC E (G g) (show Fintype.card (Fin P.n) ≤ G g by simpa using h_le_6114.trans hg1)
  let S : Set P.K := {f | Alg_102 (G g) (P.x ∘ T) f}
  have : Fintype S := h_finite_53.fintype
  have h_loc_14249 : Fintype.card S ≤ G^[2] g := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  let ι := {u : Fin P.n → S // P.der_117 (fun l => (u l : P.K)) ≠ 0} × Fin n
  let pro_100 : ι → P.K := fun j => b j.2 * P.der_117 (fun l => (j.1.1 l : P.K)) ^ e
  let g₁ := G^[6] g
  have h_le_5533 : g ≤ g₁ := hG.le_iterate_of_growth 6 g
  have h_le_5576 : G g₁ ≤ G' g := h_le_8207.le (i := 7) (Function.iterate_succ_apply' G 6 g).ge (by norm_num)
  have hsize : ∀ (u : Fin P.n → S) (i : Fin n), Alg_102 (G^[4] g) (P.x ∘ T) (P.der_117 fun l => (u l : P.K)) ∧
      Alg_102 g₁ (P.x ∘ T) (b i * P.der_117 (fun l => (u l : P.K)) ^ e) :=
    fun u i => algebraic_size_bound_of_multi_index hG hL hP hT he (hb i) fun l => (u l).2
  have hcard : Fintype.card ι ≤ g₁ := by
    rw [Fintype.card_prod, Fintype.card_fin]
    refine hG.up (i := 4) ?_ (by norm_num)
    refine hG.mat_101 (i := 3) ((Fintype.card_subtype_le _).trans ?_) (hn.trans (hG.le_iterate_of_growth 3 g))
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.pow_le_span_bounded_monomials (i := 2) h_loc_14249 (h_le_6114.trans (hG.le_iterate_of_growth 2 g))
  have h_loc_6618 : E.Inv_100 g₁ t :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using h_le_6114.trans h_le_5533, by simpa using hs.trans h_le_5533,
      fun l => alg_of_size_mono h_le_5533 (ht l)⟩
  have hFc : E.Inv_100 g₁ pro_100 :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using h_le_6114.trans h_le_5533, hcard, fun j => (hsize j.1.1 j.2).2⟩
  have com_102 : ∀ O : ValuationSubring E.K, rationals_and_tuple_mem_valuation_subring O t → ∃ j, 1 ≤ O.valuation (pro_100 j) := by
    intro O hO
    obtain ⟨u, i, hu, h_loc_16021, h1⟩ := hDF g P T s n e t b hP hT he ht hb analytic_polynomial_condition_of_special_linear height_ratio_le O hO
    exact ⟨(⟨fun l => ⟨u l, hu l⟩, h_loc_16021⟩, i), h1⟩
  have hgen : point_complexity_bound (G g₁) E.y z := fun f hf => hz f (alg_of_size_mono h_le_5576 hf)
  obtain ⟨⟨⟨u, h_loc_16021⟩, i⟩, hj⟩ := h_le_7061 E g₁ (Fin s) ι t pro_100 h_loc_6618 hFc com_102 F z w hgen
    fun l => (hw l).trans (factorial_growth_bound_mono hPL w h_le_5533)
  have hGG' : G g ≤ G' g := h_le_8207.le (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  refine ⟨fun l => (u l : P.K), i, fun l => alg_of_size_mono hGG' (u l).2, h_loc_16021, ?_⟩
  have h_loc_5200 : b i ∈ z.A := hz _ (alg_of_size_mono (hg1.trans hGG') (hb i))
  have hme_112 : P.der_117 (fun l => (u l : P.K)) ∈ z.A :=
    hz _ (alg_of_size_mono (h_le_8207.le (i := 4) le_rfl (by norm_num)) (hsize u i).1)
  have hl := (hPL F).1 w
  change 1 ≤ w.bound (counting_profile_condition_factorial (G g₁)) * w.norm (z.val (b i * P.der_117 (fun l => (u l : P.K)) ^ e)) at hj
  rw [point_val_mul z h_loc_5200 (z.A.pow_mem hme_112 e), (hl _ _).1, point_val_pow_1 z hme_112, place_norm_pow_1 hPL] at hj
  have hX : 0 ≤ w.norm (z.val (b i)) * w.norm (z.val (P.der_117 fun l => (u l : P.K))) ^ e :=
    mul_nonneg (hl _ 1).2.2.1 (pow_nonneg (hl _ 1).2.2.1 e)
  exact hj.trans (mul_le_mul_of_nonneg_right (factorial_growth_bound_mono hPL w h_le_5576) hX)

end w_arith.MonotoneChainCompleteness.ArithmeticValuations

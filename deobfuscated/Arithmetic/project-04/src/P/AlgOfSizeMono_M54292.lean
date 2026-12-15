module
public import P.ResidueCongrMul_M50906

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.adapted_basis_valuation_height_bound
open AbcStatement_1 MvPolynomial NumberField w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : Alg_102 g y x) (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

private theorem scale_error_le_fourth_pow {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : height_index_condition g P T) : P.n ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b h => hP.2.1.injective (congrArg P.x h)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := hP.1
  have h3 := j.pos
  omega

private theorem one_le_valuation_of_inv_mem {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _

private theorem bounded_monomial_one {ι : Type} {g : ℕ} (s : ι →₀ ℕ) (hs : (s.sum fun _ e => e) ≤ g) :
    Bounded_1 g (monomial s (1 : ℤ)) := by
  classical
  refine ⟨by rw [totalDegree_monomial s one_ne_zero]; exact hs, ?_⟩
  simp only [support_monomial, one_ne_zero, ite_false, Finset.sum_singleton, coeff_monomial, ite_true,
    Int.natAbs_one]
  exact Nat.one_le_two_pow

private theorem place_val_zero {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  unfold FieldValuedPoint.val
  split_ifs
  · exact map_zero z.φ
  · rfl

private theorem place_bound_mono_of_dvd_1 {F : Type} [Field F] [NumberField F] (hl : AbsoluteValueExtensionLaws) (w : Place_1 F) {N N' : ℕ+}
    (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨-, h2, -⟩ := hl F
  rw [(h2 w N k).2.1]
  have h1 := (h2 w N k).1
  have hk := (h2 w k N).1
  nlinarith

theorem absolute_value_extension_scale_bound {G : ℕ → ℕ} (hl : AbsoluteValueExtensionLaws) (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G) (hT : number_field_valuation_condition_174 G)
    {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {q s m : ℕ} {t : Fin q → Fin s → P.K} {a : Fin q → P.K}
    {σ : Fin (P.n + 1) → P.K} (hP : height_index_condition g P T) (hs : s ≤ g) (hm : m ≤ g)
    (ht : ∀ i j, Alg_102 g (P.x ∘ T) (t i j)) (ha : ∀ i, Alg_102 g (P.x ∘ T) (a i))
    (hσ : ∀ l, Alg_102 g (P.x ∘ T) (σ l))
    (h_loc_2874 : ∀ i (O : ValuationSubring P.K), rationals_and_tuple_mem_valuation_subring O (t i) → ∀ l, σ l * a i ^ m ∈ O)
    {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint P.K F) (hz : point_complexity_bound (G (G (g + 1))) (P.x ∘ T) z)
    (w : Place_1 F) (i : Fin q) (hw : ∀ j, w.norm (z.val (t i j)) ≤ w.bound (counting_profile_condition_factorial g)) (l : Fin (P.n + 1)) :
    w.norm (z.val (σ l * a i ^ m)) ≤ w.bound (counting_profile_condition_factorial (G (G (g + 1)))) := by
  classical
  obtain ⟨hN, hB, -⟩ := hl F
  set e := G (g + 1) with he
  have has_independent_restrictions : g + 1 < e := hG.weight_lt_of_boundary_bound (g + 1)
  have heG : e < G e := hG.weight_lt_of_boundary_bound e
  by_cases hb : σ l * a i ^ m = 0
  · rw [hb, place_val_zero, ((hN w 0 0).2.2.2.1).2 rfl]
    exact zero_le_one.trans (hB w _ 1).1
  let E : FinitelyIndexedField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hτ : Fintype.card E.τ ≤ e := by
    change Fintype.card (Fin P.n) ≤ e
    rw [Fintype.card_fin]
    have := scale_error_le_fourth_pow hP
    omega
  let v : Fin 2 → P.K := ![σ l, a i]
  have wed_100 : ∀ k, Alg_102 (g + 1) E.y (v k) := by
    intro k
    fin_cases k
    · exact alg_111 (hσ l) (Nat.le_succ g)
    · exact alg_111 (ha i) (Nat.le_succ g)
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 m
  have hd : (d.sum fun _ e => e) ≤ g + 1 := by
    simp only [d]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    omega
  have hden : aeval v (monomial d (1 : ℤ)) = σ l * a i ^ m := by
    simp [d, v, aeval_monomial, Finsupp.prod_add_index', pow_add, Finsupp.prod_single_index]
  have bounded_field_representation_one : Bounded_1 (g + 1) (1 : MvPolynomial (Fin 2) ℤ) := by
    rw [← C_1, C_apply]
    exact bounded_monomial_one 0 (by simp)
  have log_height_rat_cast_le_1 := (hS.2.1 E (g + 1) (Fin 2)).1 v
  have h_loc_7402 : Alg_102 e E.y (σ l * a i ^ m) :=
    log_height_rat_cast_le_1 _ wed_100 ⟨monomial d 1, 1, bounded_monomial_one d hd, bounded_field_representation_one, by rw [map_one]; exact one_ne_zero,
      by rw [map_one, one_mul, hden]⟩
  have h_le_7192 : Alg_102 e E.y (σ l * a i ^ m)⁻¹ :=
    log_height_rat_cast_le_1 _ wed_100 ⟨1, monomial d 1, bounded_field_representation_one, bounded_monomial_one d hd, by rw [hden]; exact hb,
      by rw [hden, mul_inv_cancel₀ hb, map_one]⟩
  have hFa : E.Inv_100 e (t i) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun j => alg_111 (ht i j) (by omega)⟩
  have h_ne_zero_193 : E.Inv_100 e (fun _ : Fin 1 => (σ l * a i ^ m)⁻¹) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun _ => h_le_7192⟩
  have com_102 : ∀ O : ValuationSubring E.K, rationals_and_tuple_mem_valuation_subring O (t i) →
      ∃ j : Fin 1, 1 ≤ O.valuation ((fun _ : Fin 1 => (σ l * a i ^ m)⁻¹) j) := fun O hO =>
    ⟨0, one_le_valuation_of_inv_mem O (inv_ne_zero hb) (by rw [inv_inv]; exact h_loc_2874 i O hO l)⟩
  have h_cont_24 : ∀ j, w.norm (z.val (t i j)) ≤ w.bound (counting_profile_condition_factorial e) := fun j =>
    (hw j).trans (place_bound_mono_of_dvd_1 hl w (PNat.dvd_iff.2 (Nat.factorial_dvd_factorial (by omega))))
  obtain ⟨-, hT'⟩ := hT E e (Fin s) (Fin 1) (t i) _ hFa h_ne_zero_193 com_102 F z w hz h_cont_24
  have hmem : σ l * a i ^ m ∈ z.A := mem_of_algebraic_size z hz heG.le h_loc_7402
  have h_loc_11548 : (σ l * a i ^ m)⁻¹ ∈ z.A := mem_of_algebraic_size z hz heG.le h_le_7192
  obtain ⟨hinv, eva_108⟩ := map_inv_of_mem z hmem h_loc_11548 hb
  rw [hinv, (hN w _ 0).2.1] at hT'
  have hpos : 0 < w.norm (z.val (σ l * a i ^ m)) :=
    lt_of_le_of_ne (hN w _ 0).2.2.1 fun h => eva_108 (((hN w _ 0).2.2.2.1).1 h.symm)
  rwa [← div_eq_mul_inv, one_le_div hpos] at hT'

end w_arith.MonotoneChainCompleteness.adapted_basis_valuation_height_bound

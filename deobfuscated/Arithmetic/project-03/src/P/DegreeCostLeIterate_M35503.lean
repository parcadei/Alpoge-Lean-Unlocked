module
public import P.ProjectiveImageCriterion_M90199
public import P.Jump_M35996
public import P.TangentFinrankEqTrdegOfAdjoinEqTop_M72534

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
namespace PolynomialHom

open w_arith.V.EffectiveForm_1 w_arith.PolynomialHomogenization
open scoped Nat

section Main

theorem bounded_polynomial_system_estimate {G G' : ℕ → ℕ} (hL : Lift G G') (hN : affine_ratio_polynomial_system_condition G) {g : ℕ} {τ κ : Type} [Fintype
    τ]
    [Fintype κ] (f : κ → MvPolynomial τ ℤ) (hc : Fintype.card τ + Fintype.card κ ≤ G^[6] g)
    (hb : ∀ j, Bounded_1 (G^[6] g) (f j)) (hz : ∀ x : τ → ℂ, ∃ j,
        MvPolynomial.aeval x (f j) ≠ 0) {k : Type}
    [Field k] (hk : ((G' g)! : k) ≠ 0) (y : τ → k) : ∃ j, MvPolynomial.aeval y (f j) ≠ 0 := by
  by_contra hy
  push Not at hy
  have hmem := hN (G^[6] g) τ κ f hc hb hz
  have exists_det_difference_representation : Ideal.span (Set.range f) ≤ RingHom.ker (MvPolynomial.aeval y).toRingHom :=
    Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hy j)
  have h0 : ((G (G^[6] g))! : k) = 0 := by
    have := exists_det_difference_representation hmem
    rw [RingHom.mem_ker] at this
    simpa using this
  have hle : G (G^[6] g) ≤ G' g := Lift.le hL (i := 7) (Function.iterate_succ_apply' G 6 g).symm.le
      (by norm_num)
  obtain ⟨c, hc'⟩ := Nat.factorial_dvd_factorial hle
  exact hk (by rw [hc', Nat.cast_mul, h0, zero_mul])

theorem degree_cost_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {g c a b : ℕ} (hc : c ≤ g) (ha : a ≤ g) (hb : b ≤ g) :
    a * ((g + 1) * g + 1) ^ c + b * ((g + 1) * g + 1) ^ c + 1 + ((g + 1) * 2 ^ g +
      (1 + a * ((g + 1) * g + 1) ^ c) * (1 + b * ((g + 1) * g + 1) ^ c) + 1) ≤ G^[6] g ∧ g + 2 ≤
          G^[6] g := by
  generalize hM : ((g + 1) * g + 1) ^ c = M
  have h0 : (g + 1) * g + 1 ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine le_trans ?_ ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ g + 2)).trans (hG.2 g))
    nlinarith
  have hM2 : M ≤ G^[2] g := hM ▸ Num_100.pow_le_span_bounded_monomials hG h0 (hc.trans (Num_100.le_iterate_of_growth hG 1 g))
  have hg2 : g ≤ G^[2] g := Num_100.le_iterate_of_growth hG 2 g
  have h_le_8841 : g * M ≤ G^[3] g := Num_100.mat_101 hG hg2 hM2
  have h1 : 1 ≤ G^[3] g := le_trans (by norm_num) (Num_100.up hG (Num_100.thousand_le_majorant hG g) (by norm_num
      : 2 ≤ 3))
  have h_le_1919 : 1 + g * M ≤ G^[4] g := Num_100.lev_100 hG h1 h_le_8841
  have hsq : (1 + g * M) * (1 + g * M) ≤ G^[5] g := Num_100.mat_101 hG h_le_1919 h_le_1919
  have h2g : 2 ^ g ≤ G^[1] g := Num_100.two_pow_succ_le_of_scale_separation hG (i := 0) le_rfl
  have hg1 : g + 1 ≤ G^[1] g := by rw [Function.iterate_one]; have := Num_100.add_two_le_majorant_1 hG g; omega
  have hP : (g + 1) * 2 ^ g ≤ G^[2] g := Num_100.mat_101 hG hg1 h2g
  have hab : (1 + a * M) * (1 + b * M) ≤ (1 + g * M) * (1 + g * M) :=
    Nat.mul_le_mul (by nlinarith) (by nlinarith)
  have haM : a * M ≤ g * M := Nat.mul_le_mul_right _ ha
  have h_le_6898 : b * M ≤ g * M := Nat.mul_le_mul_right _ hb
  have hlo_156 : 10 ≤ G^[5] g := le_trans (by norm_num) (Num_100.up hG (Num_100.thousand_le_majorant hG g) (by
      norm_num : 2 ≤ 5))
  have h_le_6370 : 10 * G^[5] g ≤ G^[6] g := Num_100.mat_101 hG hlo_156 le_rfl
  have e1 : g * M ≤ G^[5] g := Num_100.up hG h_le_8841 (by norm_num)
  have e2 : (g + 1) * 2 ^ g ≤ G^[5] g := Num_100.up hG hP (by norm_num)
  have spe_100 : g ≤ G^[5] g := Num_100.up hG hg2 (by norm_num)
  constructor <;> linarith

theorem specialization_total_degree_le_2 {σ : Type*} {k : Type*} [Field k] (ω : k) (P : MvPolynomial (Option σ)
    ℤ) :
    (spec σ ω P).totalDegree ≤ P.totalDegree := by
  refine total_degree_is_subadditive.aeval_mem_complexity_filtration _ (fun o => ?_) (fun c => ?_) P
  · cases o with
    | none => exact (MvPolynomial.totalDegree_C ω).le.trans (Nat.zero_le _)
    | some s => exact (MvPolynomial.totalDegree_X s).le
  · rw [eq_intCast, show ((c : MvPolynomial σ k)) = MvPolynomial.C (c : k) by simp,
      MvPolynomial.totalDegree_C]

theorem cyclotomic_specialization_bound {G G' : ℕ → ℕ} (hL : Lift G G') (hN : affine_ratio_polynomial_system_condition G) {g : ℕ} {σ : Type}
    [Fintype σ]
    {Φ : Polynomial ℤ} {W : Polynomial (MvPolynomial (Option σ) ℤ)} (hσ : Fintype.card σ ≤ g)
    (h_cont_57 : Φ.natDegree ≤ g) (h_cont_19 : ∀ i,
        (Φ.coeff i).natAbs ≤ 2 ^ g) (h_loc_23711 : W.Monic) (h_le_6269 : height_polynomial_bound g W)
    (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → Irreducible (W.map (spec σ ω)))
    {k : Type} [Field k] {ω : k} (hk : ((G' g)! : k) ≠ 0) (h_arg_14549 : Polynomial.aeval ω Φ = 0)
    {A B : Polynomial (MvPolynomial σ k)} (hA : A.Monic) (hB : B.Monic) (hAB : A * B = W.map (spec
        σ ω))
    (h_loc_8965 : (0 < A.natDegree ∧ 0 < B.natDegree) ∨ A.natDegree + B.natDegree = 0)
    (hAD : ∀ j, (A.coeff j).totalDegree ≤ (g + 1) * g) (hBD : ∀ j,
        (B.coeff j).totalDegree ≤ (g + 1) * g) :
    False := by
  classical
  have hab : A.natDegree + B.natDegree = W.natDegree := by
    rw [← h_loc_23711.natDegree_map (spec σ ω), ← hAB, hA.natDegree_mul hB]
  have h_le_8422 := h_le_6269.1
  have h_le_4758 : A.natDegree ≤ g := by omega
  have hbg : B.natDegree ≤ g := by omega
  let y : polynomial_coordinate_space_1 σ ((g + 1) * g) A.natDegree B.natDegree → k := fun u => match u with
    | none => ω
    | some (Sum.inl (j, e)) => (A.coeff j).coeff (mono e)
    | some (Sum.inr (j, e)) => (B.coeff j).coeff (mono e)
  have h_loc_646 : ∀ x, MvPolynomial.aeval y (eqns Φ W x) = 0 := by
    refine (aeval_eqns_zero_iff Φ W y).2 ⟨h_arg_14549, ?_⟩
    rw [← hAB]
    exact congrArg₂ (· * ·) (specialization_of_transcendental hA hAD) (specialization_of_transcendental hB hBD)
  have hz : ∀ x : polynomial_coordinate_space_1 σ ((g + 1) * g) A.natDegree B.natDegree → ℂ,
      ∃ j, MvPolynomial.aeval x (eqns Φ W j) ≠ 0 := by
    intro x
    by_contra hx
    push Not at hx
    obtain ⟨h_diff_47, hWx⟩ := (aeval_eqns_zero_iff Φ W x).1 hx
    obtain ⟨hgA, h_le_1245⟩ := monic_and_nat_degree_1 (D := (g + 1) * g) A.natDegree fun j e => x (some (Sum.inl
        (j, e)))
    obtain ⟨hgB, h_loc_15222⟩ := monic_and_nat_degree_1 (D := (g + 1) * g) B.natDegree fun j e => x (some (Sum.inr
        (j, e)))
    exact not_irreducible_of_degree_split hgA hgB hWx.symm (by rw [h_le_1245, h_loc_15222]; exact h_loc_8965) (hC _ h_diff_47)
  obtain ⟨hs1, det_eq_weight_two_minor⟩ := degree_cost_le_iterate hL.1 hσ h_le_4758 hbg
  have polynomial_compatibility_6 : (W.natDegree + 1) * 2 ^ g ≤ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (by omega)
  have hb : ∀ j, Bounded_1 (G^[6] g) (eqns Φ W j) := fun j => by
    obtain ⟨h1, h2⟩ := equation_complexity_bound (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) Φ W
        h_le_6269 h_cont_57 h_cont_19 j
    refine ⟨h1.trans det_eq_weight_two_minor, h2.trans (le_trans ?_ Nat.lt_two_pow_self.le)⟩
    linarith [Nat.zero_le (A.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ),
      Nat.zero_le (B.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ)]
  have hcard : Fintype.card (polynomial_coordinate_space_1 σ ((g + 1) * g) A.natDegree B.natDegree) +
      Fintype.card (Option (nested_polynomial_support (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree)
          W)) ≤ G^[6] g := by
    have h1 := polynomial_substitution_identity (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) W
    have h2 := derivation_defect_complexity_bound (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) W h_le_6269
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fun,
      Fintype.card_coe]
    linarith [Nat.zero_le (A.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ),
      Nat.zero_le (B.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ)]
  obtain ⟨j, hj⟩ := bounded_polynomial_system_estimate hL hN (eqns Φ W) hcard hb hz hk y
  exact hj (h_loc_646 j)

end Main

end PolynomialHom

open PolynomialHom in
theorem integral_extension_condition_holds_5 : lift_integrality_of_polynomial_system := by
  intro G G' hL hN g σ _ Φ W hσ h_cont_57 h_cont_19 h_loc_23711 h_le_6269 hC k _ ω hk h_arg_14549
  classical
  by_contra hirr
  have h_le_2487 : (W.map (spec σ ω)).Monic := h_loc_23711.map _
  obtain ⟨A, B, hA, hB, hAB, h_loc_8965⟩ := exists_monic_irreducible_relation h_le_2487 hirr
  have hn : (W.map (spec σ ω)).natDegree = W.natDegree := h_loc_23711.natDegree_map _
  have h_le_1 : ∀ i ≤ (W.map (spec σ ω)).natDegree,
      ((W.map (spec σ ω)).coeff i).totalDegree + (g + 1) * i ≤
      (g + 1) * (W.map (spec σ ω)).natDegree := by
    intro i hi
    rw [hn] at hi ⊢
    rw [Polynomial.coeff_map]
    rcases hi.lt_or_eq with hi | rfl
    · have h1 := (specialization_total_degree_le_2 ω (W.coeff i)).trans (h_le_6269.2 i).1
      have h2 := Nat.mul_le_mul_left (g + 1) (Nat.succ_le_of_lt hi)
      nlinarith
    · rw [h_loc_23711.coeff_natDegree, map_one, MvPolynomial.totalDegree_one]
      omega
  have hAD := factor_coeff_total_degree_le (Nat.succ_pos g) hA hB hAB h_le_1
  have hBD := factor_coeff_total_degree_le (Nat.succ_pos g) hB hA (by rw [mul_comm, hAB]) h_le_1
  have hab : A.natDegree + B.natDegree = W.natDegree := by rw [← hn, ← hAB, hA.natDegree_mul hB]
  have h_le_8422 := h_le_6269.1
  exact cyclotomic_specialization_bound hL hN hσ h_cont_57 h_cont_19 h_loc_23711 h_le_6269 hC hk h_arg_14549 hA hB hAB h_loc_8965
    (fun j => (hAD j).trans (Nat.mul_le_mul_left _ (by omega)))
    (fun j => (hBD j).trans (Nat.mul_le_mul_left _ (by omega)))

end w_arith.number_field_absolute_value_condition_33

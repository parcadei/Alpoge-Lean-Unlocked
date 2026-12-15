import P.MulLtMulRightOfNeZero_M26318

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

theorem eq_of_pow_eq_nonzero {x y : Γ} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = y ^ n) : x = y := by
  rcases lt_trichotomy x y with hl | he | hg
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hl zero_le' hn))
  · exact he
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hg zero_le' hn))

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem wronskian_scaled_perm (a u : Fin 4 → F) (σ : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0) (i j : Fin 4) :
    exi_101 D (fun k => u k * a (σ k)) i j = u i * u j * exi_101 D a (σ i) (σ j) := by
  simp only [exi_101, Derivation.leibniz, hu, smul_eq_mul]; ring

theorem height_scaled_perm (w : Valuation F Γ) (a u : Fin 4 → F) (σ τ : Fin 4 → Fin 4) (hστ : ∀ i, σ (τ i) = i)
    (hu : ∀ i, D (u i) = 0) (hw : ∀ i, w (u i) = 1) :
    n746359 w (fun k => u k * a (σ k)) = n746359 w a ∧ f670928 D w (fun k => u k * a (σ k)) = f670928 D w a := by
  have wed_100 : ∀ k, w (u k * a (σ k)) = w (a (σ k)) := fun k => by rw [map_mul, hw, one_mul]
  have hn : n746359 w (fun k => u k * a (σ k)) = n746359 w a := by
    apply le_antisymm
    · show (Finset.univ.sup fun i => w (u i * a (σ i))) ≤ _
      apply Finset.sup_le; intro i _; simp only [wed_100]; exact valuation_le_sup w a _
    · show (Finset.univ.sup fun i => w (a i)) ≤ _
      apply Finset.sup_le; intro i _
      have := valuation_le_sup w (fun k => u k * a (σ k)) (τ i)
      simp only [wed_100] at this
      rw [hστ] at this
      exact this
  refine ⟨hn, ?_⟩
  unfold f670928; rw [hn]; congr 1
  have hp : ∀ i j, w (exi_101 D (fun k => u k * a (σ k)) i j) = w (exi_101 D a (σ i) (σ j)) := fun i j => by
    rw [wronskian_scaled_perm a u σ hu, map_mul, map_mul, hw, hw, one_mul, one_mul]
  apply le_antisymm
  · apply Finset.sup_le; intro q _; simp only [hp]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)) (Finset.mem_univ (σ q.1, σ q.2))
  · apply Finset.sup_le; intro q _
    show w (exi_101 D a q.1 q.2) ≤ _
    calc w (exi_101 D a q.1 q.2) = w (exi_101 D (fun k => u k * a (σ k)) (τ q.1) (τ q.2)) := by rw [hp, hστ, hστ]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D (fun k => u k * a (σ    k)) q.1 q.2))
        (Finset.mem_univ (τ q.1, τ q.2))

theorem generic_relations_reindex_1 {a : Fin 4 → F} (s : ExtValProp.Com_101 D a) : ExtValProp.Com_101 D (exi_116 a) := by
  obtain ⟨e, n, ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩, m⟩ := s
  refine ⟨?_, fun k => ?_, ⟨?_, ?_, ?_⟩, fun k l exists_compatible_local_transform => ?_⟩
  · show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
    linear_combination -e
  · fin_cases k <;> simp [exi_116, n]
  · show a 2 ^ 8 ≠ a 3 ^ 8
    intro h; exact def_101 (by linear_combination e + h)
  · show a 2 ^ 8 ≠ a 0 ^ 8
    exact fun h => ist_100 h.symm
  · show a 2 ^ 8 + a 1 ^ 8 ≠ 0
    intro h; exact matrix_criterion_of_valuation_reduction (by linear_combination e + h)
  · have : exi_101 D (exi_116 a) k l = exi_101 D a (![2, 3, 0, 1] k) (![2, 3, 0, 1] l) := by
      fin_cases k <;> fin_cases l <;> first | rfl | simp [pl, exi_116]
    rw [this]; apply m
    fin_cases k <;> fin_cases l <;> simp_all

theorem derivation_root_of_neg_one [CharZero F] {ζ : F} (hz : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hz
  rw [deriv_pow_eight D, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  have h_loc_8439 : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have h_loc_9582 : (8 : F) * ζ ^ 7 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 7 h_loc_8439)
  exact (mul_eq_zero.1 h).resolve_left h_loc_9582

theorem valuation_root_of_neg_one (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow]
  exact eq_of_pow_eq_nonzero (by norm_num) h

theorem twist_eq_scaled_perm (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) : ∃ (u : Fin 4 → F) (σ τ : Fin 4 → Fin 4),
    (∀ i, σ (τ i) = i) ∧ (∀ i, u i = 1 ∨ u i = ζ) ∧ ExtValProp.exi_103 a ζ q = fun k => u k * a (σ k) := by
  rcases q with ⟨i, s⟩
  fin_cases i <;> cases s
  · exact ⟨![1, 1, 1, 1], ![0, 1, 2, 3], ![0, 1, 2, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [ExtValProp.exi_103, ExtValProp.max_101, ExtValProp.pro_100, exi_116]⟩
  · exact ⟨![1, 1, 1, 1], ![2, 3, 0, 1], ![2, 3, 0, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [ExtValProp.exi_103, ExtValProp.max_101, ExtValProp.pro_100, exi_116]⟩
  · exact ⟨![1, 1, 1, 1], ![0, 2, 1, 3], ![0, 2, 1, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [ExtValProp.exi_103, ExtValProp.max_101, ExtValProp.pro_100, exi_116]⟩
  · exact ⟨![1, 1, 1, 1], ![1, 3, 0, 2], ![2, 0, 3, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [ExtValProp.exi_103, ExtValProp.max_101, ExtValProp.pro_100, exi_116]⟩
  · exact ⟨![1, ζ, 1, ζ], ![0, 3, 2, 1], ![0, 3, 2, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [ExtValProp.exi_103, ExtValProp.max_101, ExtValProp.pro_100, exi_116]⟩
  · exact ⟨![1, ζ, 1, ζ], ![2, 1, 0, 3], ![2, 1, 0, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [ExtValProp.exi_103, ExtValProp.max_101, ExtValProp.pro_100, exi_116]⟩

theorem coordinate_sup_ne_zero (w : Valuation F Γ) {c : Fin 4 → F} (hc : ∀ i, c i ≠ 0) : n746359 w c ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hc 0))) (valuation_le_sup w c 0))

theorem wronskian_height_ne_zero (w : Valuation F Γ) {c : Fin 4 → F} (s : ExtValProp.Com_101 D c) : f670928 D w c ≠ 0 := by
  unfold f670928
  refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (s.mat_109 0 1 (by decide))))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) (Finset.mem_univ (0, 1))))) ?_
  exact pow_ne_zero 2 (coordinate_sup_ne_zero w s.ne)

theorem factorial_unit_bound_ne_zero (w : Valuation F Γ) {c : Fin 4 → F} (s : ExtValProp.Com_101 D c) : ExtValProp.exists_factorial_unit_bound D w c ≠ 0 :=
  div_ne_zero ((Valuation.ne_zero_iff w).2 (s.mat_109 0 1 (by decide))) (pow_ne_zero 2 (coordinate_sup_ne_zero w s.ne))

theorem root_of_unity_oscillation_bound [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (h2 : w 2 < 1) (hz : ζ ^ 8 = -1) (s : ExtValProp.Com_101 D a) (hO : ExtValProp.LatticeSpanningWitness D w δ a ζ X) :
    (∀ q, ¬ ExtValProp.e721402 w (ExtValProp.exi_103 a ζ q) < 1) ∧ f670928 D w a ^ 2 ≤ X := by
  have hDz : D ζ = 0 := derivation_root_of_neg_one hz
  have hwz := valuation_root_of_neg_one w hz
  have hme_100 : ∀ q, ExtValProp.Com_101 D (ExtValProp.exi_103 a ζ q) := fun q => by
    rcases q with ⟨i, s'⟩
    cases s'
    · exact fiber_relations_transform hz hDz s i
    · exact generic_relations_reindex_1 (fiber_relations_transform hz hDz s i)
  have hep : ∀ q, f670928 D w (ExtValProp.exi_103 a ζ q) = f670928 D w a := fun q => by
    obtain ⟨u, σ, τ, hστ, hu, e⟩ := twist_eq_scaled_perm a ζ q
    rw [e]
    refine (height_scaled_perm w a u σ τ hστ (fun i => ?_) (fun i => ?_)).2
    · rcases hu i with h | h <;> rw [h]
      exacts [Derivation.map_one_eq_zero D, hDz]
    · rcases hu i with h | h <;> rw [h]
      exacts [map_one w, hwz]
  obtain ⟨hnR, hxi, smo_100⟩ := hO
  have h_loc_2140 : ¬ ∃ q, ExtValProp.e721402 w (ExtValProp.exi_103 a ζ q) < 1 := by
    intro hq
    unfold ExtValProp.valuation_parameter_1 at hxi
    rw [dif_neg hnR, dif_pos hq] at hxi
    unfold ExtValProp.zpow_mul_mem_padic_int_iff at smo_100
    rw [dif_neg hnR, dif_pos hq] at smo_100
    have hem : ExtValProp.e721402 w (ExtValProp.exi_103 a ζ hq.choose) < 1 := hq.choose_spec
    have qua_113 := hme_100 hq.choose
    have h_loc_3246 := hep hq.choose
    have hmax := eq_of_pow_eq_nonzero two_ne_zero hxi
    have hX : X ≠ 0 := by
      intro h0
      rw [h0] at hmax
      exact (mul_ne_zero (factorial_unit_bound_ne_zero w qua_113) (wronskian_height_ne_zero w s)) (le_antisymm (hmax ▸ le_max_left _ _) zero_le')
    have hR : ¬ ExtValProp.measure_regular_on D w δ (ExtValProp.exi_103 a ζ hq.choose) := fun h => hnR ⟨hq.choose, h⟩
    unfold ExtValProp.measure_regular_on at hR
    rw [if_pos hem, h_loc_3246] at hR
    have hsq : (ExtValProp.e721402 w (ExtValProp.exi_103 a ζ hq.choose) * f670928 D w a) ^ 2 ≤ X := by
      by_cases hp : ExtValProp.exists_factorial_unit_bound D w (ExtValProp.exi_103 a ζ hq.choose) < ExtValProp.e721402 w (ExtValProp.exi_103 a ζ hq.choose) * f670928 D w a
      · have hm := not_lt.1 (fun h => hR ⟨hp, h⟩)
        exact (pow_le_pow_left₀ zero_le' hm 2).trans (hmax ▸ le_max_right _ _)
      · have hp' := not_lt.1 hp
        rw [pow_two]
        exact (mul_le_mul' hp' (mul_le_of_le_one_left' hem.le)).trans (hmax ▸ le_max_left _ _)
    have h3 : ExtValProp.dis_105 D w δ (ExtValProp.exi_103 a ζ hq.choose) < X :=
      lt_of_le_of_lt smo_100 (by simpa using mul_lt_mul_right_of_ne_zero_2 h2 hX)
    obtain ⟨r1, r2⟩ := generic_derivative_height_estimate w δ qua_113 hem (by rw [h_loc_3246]; exact hsq)
      (by rw [h_loc_3246]; exact hmax ▸ le_max_left _ _) h3
    rw [h_loc_3246] at r2
    exact absurd hmax (ne_of_lt (max_lt r2 r1))
  refine ⟨fun q h => h_loc_2140 ⟨q, h⟩, ?_⟩
  unfold ExtValProp.valuation_parameter_1 at hxi
  rw [dif_neg hnR, dif_neg h_loc_2140] at hxi
  have h4 : (max (f670928 D w a) (ExtValProp.wei_130 D w δ a) ^ 2) ^ 2 = X ^ 2 := by rw [← pow_mul]; exact hxi
  have h5 := eq_of_pow_eq_nonzero two_ne_zero h4
  rw [← h5]
  exact pow_le_pow_left₀ zero_le' (le_max_left _ _) 2

theorem scaled_corrections_integral_2 : h_arg_14255.scaled_corrections_mem_valuation_subring := by
  intro K F _ _ _ _ D w δ a ζ X h2 hz s hO
  exact root_of_unity_oscillation_bound w δ h2 hz s hO

end
end w_arith.ValueGroupArithmetic

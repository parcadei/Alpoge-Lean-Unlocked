import P.NormSqMulPowLeSumOfSquares_M43680
set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.arithmetic_lie_lift_expression_bound
open Matrix Complex is_admissible_matrix.galois_equivariant_correspondence_growth is_admissible_matrix.complex_span_of_rational_vectors

theorem weighted_row_norm_bound (finite_module_eq : MatrixSubmoduleGeometry.block_matrix_data) {K : Equ_100} {r : ℕ}
    (M : Matrix (Fin r) (Fin r) K) (σ : K ≃ₐ[ℚ] K) (β : Fin r → ℝ)
    (h : ∀ j (ξ : Fin r → ℂ), (∀ a, ‖ξ a‖ ≤ 1) → (∀ i < j, ∑ a, ξ a * ((σ (M i a) : K) : ℂ) = 0) →
      ‖∑ a, ξ a * ((σ (M j a) : K) : ℂ)‖ ≤ β j) :
    ‖((σ M.det : K) : ℂ)‖ ≤ ∏ j, β j := by
  have e : ((σ M.det : K) : ℂ) = (Matrix.of fun j a => ((σ (M j a) : K) : ℂ)).det := by
    have := RingHom.map_det ((K.val : K →ₐ[ℚ] ℂ).toRingHom.comp (σ : K →+* K)) M
    simpa [RingHom.mapMatrix_apply, Matrix.map] using this
  rw [e]
  exact finite_module_eq r _ β h

theorem span_le_of_scalar_multiples {m m' ρ : ℕ} {X : Type} [Nonempty X] (v : Fin m → Fin m' → ℂ)
    (wed_100 : LinearIndependent ℂ v) (J : Finset (Fin m)) (P : Finset X) (hP : P.card ≤ ρ)
    (u : X → Fin m' → ℂ) (h : ∀ j ∈ J, ∃ p ∈ P, ∃ c : ℂ, v j = c • u p) : J.card ≤ ρ := by
  classical
  choose! F h_loc_4848 c hc using h
  refine (Finset.card_le_card_of_injOn F (by intro j hj; exact h_loc_4848 j hj) ?_).trans hP
  intro j hj j' hj' h_loc_15441
  by_contra eva_108
  have hsum := linearIndependent_iff'.1 wed_100 {j, j'} (fun i => if i = j then c j' else -c j) (by
    rw [Finset.sum_pair eva_108]
    simp only [Ne.symm eva_108, ↓reduceIte]
    rw [hc j hj, hc j' hj', h_loc_15441]
    module)
  have h1 := hsum j (by simp)
  have h2 := hsum j' (by simp)
  simp only [↓reduceIte] at h1
  simp only [Ne.symm eva_108, ↓reduceIte, neg_eq_zero] at h2
  exact wed_100.ne_zero j (by rw [hc j hj, h2, zero_smul])

theorem false_of_degree_bounds {ρ ν d : ℕ} {G S L l : ℝ} (hG : 0 < G) (hl : 0 ≤ l)
    (h_loc_18314 : (ρ + 1) * G ≤ ν * S) (h4 : S * L ≤ d * G * ((2 * ρ + 1) * l))
    (exh_100 : 2 * ν * d * l < L) : False := by
  have hν : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hρ : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  have h_le_8190 : 0 ≤ 2 * ν * d * l := by positivity
  have hL : 0 < L := lt_of_le_of_lt h_le_8190 exh_100
  have h1 : (ρ + 1) * G * L ≤ ν * (S * L) := by
    have := mul_le_mul_of_nonneg_right h_loc_18314 hL.le
    linarith
  have h2 : ν * (S * L) ≤ ν * (d * G * ((2 * ρ + 1) * l)) := mul_le_mul_of_nonneg_left h4 hν
  have h3 : ν * (d * G * ((2 * ρ + 1) * l)) ≤ (ρ + 1) * G * (2 * ν * d * l) := by
    have := mul_nonneg (mul_nonneg (mul_nonneg hν hd) hG.le) hl
    nlinarith
  have hpos : 0 < (ρ + 1) * G := by positivity
  have := le_of_mul_le_mul_left (h1.trans (h2.trans h3)) hpos
  linarith

theorem maximal_displacement_of_binary_polynomial : MatrixSubmoduleGeometry.vector_submodule_of_matrix → MatrixSubmoduleGeometry.differential_field_condition_11 → MatrixSubmoduleGeometry.block_matrix_data → BinaryPolynomial_1 → has_maximal_galois_displacement := by
  intro hB1 submodule_independence finite_module_eq hP2 K _ _ T G R C _ _ _ _ _ _ s S₀ w n ν d ρ π Φ η ε y h_loc_5334 hw hν hd hη hε h_loc_19600 hγ int_109 hP exh_100
  classical
  haveI : Nonempty R := ⟨y 0⟩
  obtain ⟨S, hS0, -, h_loc_22808, h_loc_25145, h_le_2444, h_mem_2148⟩ := hB1 T G S₀ w n ν h_loc_5334 hw hν
  let S' : ℕ → Set C := fun t => π ⁻¹' S t
  let col : C → Fin (2 * ρ + 1) → K := fun b i => Φ (y i) b
  by_cases hlo_136 : Submodule.span K (col '' ⋃ t, S' t) = ⊤
  · exfalso
    obtain ⟨p, t, hli, hpS, h_arg_11727⟩ := submodule_independence K C (2 * ρ + 1) col S' hlo_136
    haveI : Nonempty C := ⟨p 0⟩
    letI : Fintype G := Fintype.ofFinite G
    let M : Matrix (Fin (2 * ρ + 1)) (Fin (2 * ρ + 1)) K := Matrix.of fun j a => col (p j) a
    have hM : M.det ≠ 0 := by
      have : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.1 hli
      exact (Matrix.isUnit_iff_isUnit_det M).1 this |>.ne_zero
    let real_coordinates : Fin (2 * ρ + 1) → R → K := fun j a => Φ a (p j)
    let GermExpressionBound : G → Fin (2 * ρ + 1) → ℝ := fun σ j => ⨆ a, ‖((s σ (real_coordinates j a) : K) : ℂ)‖
    have hSp : ∀ σ j a, ‖((s σ (real_coordinates j a) : K) : ℂ)‖ ≤ GermExpressionBound σ j := fun σ j a =>
      le_ciSup (f := fun a => ‖((s σ (real_coordinates j a) : K) : ℂ)‖) (Set.finite_range _).bddAbove a
    have hr0 : (0 : ℝ) ≤ ((2 * ρ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have height_bihomogeneous_le : ∀ (σ : G) j (ξ : Fin (2 * ρ + 1) → ℂ), (∀ a, ‖ξ a‖ ≤ 1) →
        ‖∑ a, ξ a * ((s σ (M j a) : K) : ℂ)‖ ≤ ((2 * ρ + 1 : ℕ) : ℝ) * GermExpressionBound σ j := by
      intro σ j ξ hξ
      calc ‖∑ a, ξ a * ((s σ (M j a) : K) : ℂ)‖ ≤ ∑ a, ‖ξ a * ((s σ (M j a) : K) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _a : Fin (2 * ρ + 1), GermExpressionBound σ j := Finset.sum_le_sum fun a _ => by
          rw [norm_mul]
          exact (mul_le_mul (hξ a) (hSp σ j (y a)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = ((2 * ρ + 1 : ℕ) : ℝ) * GermExpressionBound σ j := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    let good : G → Finset (Fin (2 * ρ + 1)) := fun γ => Finset.univ.filter fun j =>
      ∃ m, t j = m + 1 ∧ ∃ k : ℤ, γ • π (p j) - k • w ∈ S m
    have hlo_168 : ∀ γ : G, ‖((s γ M.det : K) : ℂ)‖ ≤
        ((2 * ρ + 1 : ℕ) : ℝ) ^ (2 * ρ + 1) * Real.exp (-(-((good γ).card * Real.log ε))) *
          ∏ j, GermExpressionBound γ j := by
      intro γ
      obtain ⟨P', f, c, hc⟩ := hγ γ
      refine (weighted_row_norm_bound finite_module_eq M (s γ)
        (fun j => if j ∈ good γ then ε * (((2 * ρ + 1 : ℕ) : ℝ) * GermExpressionBound γ j) else ((2 * ρ + 1 : ℕ) : ℝ) * GermExpressionBound γ j)
        ?_).trans (le_of_eq ?_)
      · intro j ξ hξ h_loc_2977
        split_ifs with hj
        · obtain ⟨m, htm, k, hk⟩ := (Finset.mem_filter.1 hj).2
          have key : ∀ v ∈ Submodule.span K ((fun i => col (p i)) '' {i | i < j}),
              ∑ a, ξ a * ((s γ (v a) : K) : ℂ) = 0 := by
            intro v wed_100
            induction wed_100 using Submodule.span_induction with
            | mem x hx =>
              obtain ⟨i, hi, rfl⟩ := hx
              exact h_loc_2977 i hi
            | zero => simp
            | add x x' _ _ hx hx' =>
              simp only [Pi.add_apply, map_add, IntermediateField.coe_add, mul_add,
                Finset.sum_add_distrib, hx, hx', add_zero]
            | smul e x _ hx =>
              simp only [Pi.smul_apply, smul_eq_mul, map_mul, IntermediateField.coe_mul]
              calc ∑ a, ξ a * (((s γ e : K) : ℂ) * ((s γ (x a) : K) : ℂ))
                  = ((s γ e : K) : ℂ) * ∑ a, ξ a * ((s γ (x a) : K) : ℂ) := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
                _ = 0 := by rw [hx, mul_zero]
          have hq : π (f (p j)) - k • w ∈ S m := by rw [(hc (p j)).2.1]; exact hk
          have h_mem_816 : ∀ b', π b' - (π (f (p j)) - k • w) ∈ S₀ →
              ∑ i, ξ i * ((Φ (P' (y i)) b' : K) : ℂ) = 0 := by
            intro b' hb'
            have hfb : f (f.symm b') = b' := f.apply_symm_apply b'
            obtain ⟨hc0, h_loc_24859, h_loc_15075⟩ := hc (f.symm b')
            have h1 : π b' ∈ S m := by
              have := h_loc_25145 m _ hq _ hb'
              have e : (π (f (p j)) - k • w) + (π b' - (π (f (p j)) - k • w)) = π b' := by abel
              rwa [e] at this
            have h2 : π (f.symm b') ∈ S m := by
              have := h_loc_22808 m γ⁻¹ _ h1
              have e : π b' = γ • π (f.symm b') := by rw [← h_loc_24859, hfb]
              rwa [e, inv_smul_smul] at this
            have h3 := key _ (h_arg_11727 j m htm (f.symm b') h2)
            have h4 : ∑ a, ξ a * ((s γ (col (f.symm b') a) : K) : ℂ) =
                c (f.symm b') * ∑ i, ξ i * ((Φ (P' (y i)) b' : K) : ℂ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [show col (f.symm b') a = Φ (y a) (f.symm b') from rfl, h_loc_15075, hfb]
              ring
            rw [h4] at h3
            exact (mul_eq_zero.1 h3).resolve_left hc0
          have hb := int_109 (fun i => P' (y i)) ξ (f (p j)) k h_mem_816
          have e1 : ∑ a, ξ a * ((s γ (M j a) : K) : ℂ) =
              c (p j) * ∑ i, ξ i * ((Φ (P' (y i)) (f (p j)) : K) : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [show M j a = Φ (y a) (p j) from rfl, (hc (p j)).2.2]
            ring
          have h_loc_24765 : ∑ i, ‖ξ i‖ ≤ ((2 * ρ + 1 : ℕ) : ℝ) := by
            calc ∑ i, ‖ξ i‖ ≤ ∑ _i : Fin (2 * ρ + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ => hξ i
              _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          obtain ⟨U, pairwise_disjoint_1⟩ : ∃ U, U = ⨆ a, ‖((Φ a (f (p j)) : K) : ℂ)‖ := ⟨_, rfl⟩
          rw [← pairwise_disjoint_1] at hb
          have h_loc_10578 : 0 ≤ U := pairwise_disjoint_1 ▸ (norm_nonneg _).trans
            (le_ciSup (f := fun a => ‖((Φ a (f (p j)) : K) : ℂ)‖) (Set.finite_range _).bddAbove (y 0))
          have hcU : ‖c (p j)‖ * U ≤ GermExpressionBound γ j := by
            rw [pairwise_disjoint_1, Real.mul_iSup_of_nonneg (norm_nonneg _)]
            refine ciSup_le fun a => ?_
            have := hSp γ j (P'.symm a)
            rw [show real_coordinates j (P'.symm a) = Φ (P'.symm a) (p j) from rfl, (hc (p j)).2.2, norm_mul,
              P'.apply_symm_apply] at this
            exact this
          rw [e1, norm_mul]
          calc ‖c (p j)‖ * ‖∑ i, ξ i * ((Φ (P' (y i)) (f (p j)) : K) : ℂ)‖
              ≤ ‖c (p j)‖ * (ε * ((∑ i, ‖ξ i‖) * U)) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
            _ ≤ ‖c (p j)‖ * (ε * (((2 * ρ + 1 : ℕ) : ℝ) * U)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h_loc_24765 h_loc_10578) hε.le) (norm_nonneg _)
            _ = ε * (((2 * ρ + 1 : ℕ) : ℝ) * (‖c (p j)‖ * U)) := by ring
            _ ≤ ε * (((2 * ρ + 1 : ℕ) : ℝ) * GermExpressionBound γ j) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcU hr0) hε.le
        · exact height_bihomogeneous_le γ j ξ hξ
      · rw [neg_neg, Real.exp_nat_mul, Real.exp_log hε]
        calc ∏ j, (if j ∈ good γ then ε * (((2 * ρ + 1 : ℕ) : ℝ) * GermExpressionBound γ j)
              else ((2 * ρ + 1 : ℕ) : ℝ) * GermExpressionBound γ j)
            = ∏ j, (((2 * ρ + 1 : ℕ) : ℝ) * ((if j ∈ good γ then ε else 1) * GermExpressionBound γ j)) :=
              Finset.prod_congr rfl fun j _ => by split_ifs <;> ring
          _ = ((2 * ρ + 1 : ℕ) : ℝ) ^ (2 * ρ + 1) * ε ^ (good γ).card * ∏ j, GermExpressionBound γ j := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
              ring
    have h_le_2622 := hP2 K G R s d (2 * ρ + 1) real_coordinates Mᵀ η (fun γ => -((good γ).card * Real.log ε)) hd
      (by rw [Matrix.det_transpose]; exact hM) hη
      (fun i j v => le_ciSup (f := fun a => v (real_coordinates j a)) (Set.finite_range _).bddAbove (y i))
      (fun j => h_loc_19600 (p j))
      (fun σ => by rw [Matrix.det_transpose]; exact hlo_168 σ)
    obtain ⟨P, hPc, hPx⟩ := hP
    have h_linIndep_67 : LinearIndependent ℂ fun j (i : Fin (2 * ρ + 1)) => ((M j i : K) : ℂ) := by
      have dif_105 : ((K.val : K →ₐ[ℚ] ℂ).toRingHom.mapMatrix M).det ≠ 0 := by
        rw [← RingHom.map_det]
        simpa using hM
      exact Matrix.linearIndependent_rows_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit dif_105))
    have h_loc_16021 : (Finset.univ.filter fun j => t j = 0).card ≤ ρ := by
      refine span_le_of_scalar_multiples _ h_linIndep_67 _ P hPc (fun p₀ i => ((Φ (y i) p₀ : K) : ℂ)) ?_
      intro j hj
      have hmem : π (p j) ∈ S₀ := by
        have := hpS j
        change π (p j) ∈ S (t j) at this
        rw [(Finset.mem_filter.1 hj).2, hS0] at this
        exact this
      obtain ⟨p₀, hp₀, c₀, hc₀⟩ := hPx _ hmem
      exact ⟨p₀, hp₀, c₀, funext fun i => by simpa [M, col] using hc₀ i⟩
    have hJ1 : ρ + 1 ≤ (Finset.univ.filter fun j => ¬ t j = 0).card := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun j : Fin (2 * ρ + 1) => t j = 0)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    have hswap : ∑ γ, (good γ).card = ∑ j, (Finset.univ.filter fun γ => j ∈ good γ).card := by
      calc ∑ γ, (good γ).card = ∑ γ, ∑ j, if j ∈ good γ then 1 else 0 := by
            simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
        _ = ∑ j, ∑ γ, if j ∈ good γ then 1 else 0 := Finset.sum_comm
        _ = ∑ j, (Finset.univ.filter fun γ => j ∈ good γ).card := by
            simp only [Finset.sum_boole, Nat.cast_id]
    have h_loc_18314 : (ρ + 1) * Nat.card G ≤ ν * ∑ γ, (good γ).card := by
      calc (ρ + 1) * Nat.card G
          ≤ (Finset.univ.filter fun j => ¬ t j = 0).card * Nat.card G := Nat.mul_le_mul_right _ hJ1
        _ = ∑ _j ∈ Finset.univ.filter fun j => ¬ t j = 0, Nat.card G := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ j ∈ Finset.univ.filter fun j => ¬ t j = 0,
              ν * (Finset.univ.filter fun γ => j ∈ good γ).card := by
            refine Finset.sum_le_sum fun j hj => ?_
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_filter.1 hj).2
            have hp : π (p j) ∈ S (m + 1) := by
              have := hpS j
              change π (p j) ∈ S (t j) at this
              rw [hm] at this
              exact this
            refine (h_le_2444 m (π (p j)) hp).trans_eq ?_
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            congr 2
            ext γ
            simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, hm, Nat.succ_eq_add_one,
              Nat.add_right_cancel_iff, exists_eq_left']
        _ ≤ ∑ j, ν * (Finset.univ.filter fun γ => j ∈ good γ).card :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = ν * ∑ γ, (good γ).card := by rw [hswap, Finset.mul_sum]
    refine false_of_degree_bounds (ρ := ρ) (ν := ν) (d := d) (G := (Nat.card G : ℝ))
      (S := ∑ γ, ((good γ).card : ℝ)) (L := -Real.log ε) (l := η + Real.log (2 * ρ + 1))
      (by exact_mod_cast Nat.card_pos)
      (add_nonneg hη (Real.log_nonneg (by have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _; linarith)))
      (by exact_mod_cast h_loc_18314) ?_ exh_100
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at h_le_2622
    push_cast at h_le_2622
    linarith
  · obtain ⟨f, eq_zero_of_rat_mul_integral, h_le_5874⟩ :=
      (Submodule.span K (col '' ⋃ t, S' t)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hlo_136)
    let ξ : Fin (2 * ρ + 1) → K := fun i => f fun j => if i = j then 1 else 0
    have hf : ∀ v, f v = ∑ i, v i * ξ i := fun v => by
      rw [LinearMap.pi_apply_eq_sum_univ]; rfl
    refine ⟨fun i => ((ξ i : K) : ℂ), ?_, ?_⟩
    · intro h0
      apply eq_zero_of_rat_mul_integral
      have hξ : ∀ i, ξ i = 0 := fun i => by
        have := congrFun h0 i
        simpa using this
      refine LinearMap.ext fun v => ?_
      rw [hf v, LinearMap.zero_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [hξ i, mul_zero]
    · intro b j hx
      obtain ⟨t, ht⟩ := h_mem_2148 _ hx j
      have hb : b ∈ ⋃ t, S' t := Set.mem_iUnion.2 ⟨t, by
        change π b ∈ S t
        rwa [sub_add_cancel] at ht⟩
      have hmem : col b ∈ Submodule.span K (col '' ⋃ t, S' t) := Submodule.subset_span ⟨_, hb, rfl⟩
      have h0 := h_le_5874 hmem
      rw [LinearMap.mem_ker, hf] at h0
      have h_loc_23187 := congrArg (fun z : K => (z : ℂ)) h0
      push_cast at h_loc_23187
      rw [← h_loc_23187]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end is_admissible_matrix.arithmetic_lie_lift_expression_bound

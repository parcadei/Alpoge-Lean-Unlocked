module
public import P.LocalReconstructionWeight_M55670
import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.scalar_extension_condition_1.EffectiveForm_1

private theorem aeval_integer_cast {σ : Type} (z : σ → ℤ) (p : MvPolynomial σ ℤ) :
    aeval (fun i => (z i : ℚ)) p = (eval z p : ℚ) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem mv_polynomial_total_degree_map_le {σ S : Type} [CommRing S] (f : ℤ →+* S)
    (p : MvPolynomial σ ℤ) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

private theorem card_support_le_of_homogeneous {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.totalDegree ≤ d) : P.support.card ≤ (d + 1) ^ Fintype.card σ := by
  classical
  have hmaps : ∀ m ∈ P.support,
      (fun i => m i) ∈ Fintype.piFinset fun _ : σ => Finset.range (d + 1) := by
    intro m hm
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine le_trans ?_ ((le_totalDegree hm).trans hP)
    by_cases hi : m i = 0
    · rw [hi]; exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hi)
  calc P.support.card ≤ (Fintype.piFinset fun _ : σ => Finset.range (d + 1)).card :=
        Finset.card_le_card_of_injOn (fun m => fun i => m i) (fun m hm => hmaps m hm)
          (fun m _ m' _ h => Finsupp.ext fun i => congrFun h i)
    _ = (d + 1) ^ Fintype.card σ := by simp [Fintype.card_piFinset]

private theorem bounded_polynomial_estimate {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {d c n g : ℕ}
    (hcard : Fintype.card σ ≤ n) (exists_weighted_homogeneous_monic_relation : P.totalDegree ≤ d) (hc : ∀ a, |P.coeff a| ≤ c)
    (con_105 : d ≤ g) (hnorm : c * (d + 1) ^ n ≤ 2 ^ g) : Bounded_1 g P := by
  refine ⟨exists_weighted_homogeneous_monic_relation.trans con_105, ?_⟩
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ _a ∈ P.support, c :=
        Finset.sum_le_sum fun a _ => by
          have h := hc a
          rw [← Int.natCast_natAbs] at h
          exact_mod_cast h
    _ = P.support.card * c := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (d + 1) ^ n * c := Nat.mul_le_mul_right _
        ((card_support_le_of_homogeneous exists_weighted_homogeneous_monic_relation).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hcard))
    _ ≤ 2 ^ g := by rw [Nat.mul_comm]; exact hnorm

private theorem degree_product_le_two_pow_1 (m d n : ℕ) : m * (d + 1) ^ n ≤ 2 ^ (m + d * n) := by
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self _)

private theorem bounded_pow_mul {σ : Type} {g g' k : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) : Bounded_1 (k * g + g') (P ^ k * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ (k * g) g' (P ^ k) Q).2.2.2.2.2.2.1
    ((bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.1 hP k) hQ

private theorem effective_form_bounded_mono_1 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

theorem polynomial_arithmetic_estimate : polynomial_specialization_condition_86 := by
  intro G₁ G₂ T ChainMatrixConditions h_arg_2738 h_loc_22160 h_mem_862 h_loc_1647 ι κ _ _ _ ρ D N hρ h_le_7129 h_loc_1476 z hz hDz
  obtain ⟨h_le_1564, h_le_7361, h_le_6177⟩ := hρ
  obtain ⟨g₀, hg₀⟩ : ∃ g, g = local_reconstruction_polynomial_degree_bound N := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s, s = local_reconstruction_weight (G₁ g₀) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = T s₁ * (N + 1) := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g, g = (a + 1) * (s₁ + 1) * (g₀ + 1) + 2 := ⟨_, rfl⟩
  have hsize : combined_growth_bound_3 G₁ G₂ T N = s₁ + G₂ g₂ ^ N * 2 ^ s₁ := by
    subst hg₀ hs₁ ha hg₂; rfl
  rw [hsize]
  have h_le_7394 : N ≤ g₀ := by rw [hg₀, local_reconstruction_polynomial_degree_bound]; nlinarith
  have h_le_1037 : 2 * N + 1 ≤ g₀ := by rw [hg₀, local_reconstruction_polynomial_degree_bound]; nlinarith
  have h_le_1137 : g₀ ≤ g₂ := by
    rw [hg₂]; nlinarith [Nat.zero_le (a * s₁ * g₀), Nat.zero_le (a * g₀), Nat.zero_le (s₁ * g₀)]
  have h_le_8431 : N * (N + 1) ^ N ≤ 2 ^ g₀ :=
    (degree_product_le_two_pow_1 N N N).trans
      (Nat.pow_le_pow_right two_pos (by rw [hg₀, local_reconstruction_polynomial_degree_bound]; nlinarith))
  have h_le_3485 : G₁ g₀ ≤ s₁ := by
    rw [hs₁, local_reconstruction_weight]; exact Nat.le_add_left_of_le (Nat.le_mul_of_pos_left _ two_pos)
  have h_le_1212 : s₁ + s₁ * N ≤ g₂ := by
    have h1 : s₁ * (N + 1) ≤ (s₁ + 1) * (g₀ + 1) :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.succ_le_succ h_le_7394)
    have h2 : (s₁ + 1) * (g₀ + 1) ≤ (a + 1) * (s₁ + 1) * (g₀ + 1) := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    rw [hg₂]; nlinarith
  have h_le_2892 : a * G₁ g₀ + g₀ ≤ g₂ := by
    have := Nat.mul_le_mul_left a h_le_3485
    rw [hg₂]
    nlinarith [Nat.zero_le (a * s₁ * g₀), Nat.zero_le (a * g₀), Nat.zero_le (s₁ * g₀)]
  have h_loc_19218 : ∀ j, Bounded_1 g₀ (ρ j) := fun j =>
    bounded_polynomial_estimate h_le_1564 (h_le_6177 j).1 (h_le_6177 j).2 h_le_7394 h_le_8431
  have h_loc_16078 : Bounded_1 g₀ D := bounded_polynomial_estimate h_le_1564 h_le_7129 h_loc_1476 h_le_7394 h_le_8431
  obtain ⟨𝒟, h_arg_5546, h_arg_11434⟩ := h_arg_2738 ι ℚ g₀ (Set.range ρ) D (fun i => (z i : ℚ))
    (h_le_1564.trans h_le_7394) (by rintro _ ⟨j, rfl⟩; exact h_loc_19218 j) h_loc_16078
    (by rintro _ ⟨j, rfl⟩; rw [aeval_integer_cast, hz j, Int.cast_zero])
    (by rw [aeval_integer_cast]; exact_mod_cast hDz)
  obtain ⟨V₀, h_arg_14260, h_arg_7097, h_arg_13778⟩ := h_loc_22160 ι 𝒟 (G₁ g₀) h_arg_5546
  rw [← hs₁] at h_arg_14260
  have h_mem_816 : ∀ (S : Type) [Field S] (x : ι → S), (∀ i, aeval x (V₀.eqn i) = 0) →
      aeval x V₀.Δ ≠ 0 → ∀ j, aeval x (ρ j) = 0 := by
    intro S _ x hx hΔ j
    have hrel : ideal_point_condition (Set.range 𝒟.rel) x := by
      rintro _ ⟨l, rfl⟩
      have hle : Ideal.span (Set.range V₀.eqn) ≤
          RingHom.ker (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] S) := by
        rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (hx i)
      exact RingHom.mem_ker.mp (hle (by rw [h_arg_13778]; exact Ideal.subset_span ⟨l, rfl⟩))
    exact h_arg_11434.inside S x hrel (by rwa [← h_arg_7097]) _ ⟨j, rfl⟩
  have h_loc_11972 : ∀ j, ∃ y : V₀.dependent → MvPolynomial ι ℚ,
      map (Int.castRingHom ℚ) (V₀.Δ ^ a * ρ j) =
        ∑ i, map (Int.castRingHom ℚ) (V₀.eqn i) * y i := by
    intro j
    obtain ⟨c, -, hc⟩ := h_mem_862 ι V₀ s₁ h_arg_14260 ℚ (map (Int.castRingHom ℚ) (ρ j)) (by
      intro S _ _ x hx hΔ
      rw [← algebraMap_int_eq, aeval_map_algebraMap]
      exact h_mem_816 S x hx hΔ j)
    set e := T s₁ * ((map (Int.castRingHom ℚ) (ρ j)).totalDegree + 1) with h_arg_13085
    have he : e ≤ a := by
      rw [h_arg_13085, ha]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ ((mv_polynomial_total_degree_map_le _ _).trans (h_le_6177 j).1))
    have ten_101 : map (Int.castRingHom ℚ) V₀.Δ ^ a =
        map (Int.castRingHom ℚ) V₀.Δ ^ (a - e) * map (Int.castRingHom ℚ) V₀.Δ ^ e := by
      rw [← pow_add, Nat.sub_add_cancel he]
    refine ⟨fun i => map (Int.castRingHom ℚ) V₀.Δ ^ (a - e) * c i, ?_⟩
    rw [map_mul, map_pow, ten_101, mul_assoc, hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h_le_7082 : Fintype.card ι + Fintype.card Unit + Fintype.card V₀.dependent ≤ g₂ := by
    rw [Fintype.card_unit, Fintype.card_coe]
    have := V₀.dependent.card_le_univ
    omega
  have h_loc_23706 : ∀ i, Bounded_1 g₂ (V₀.eqn i) := fun i =>
    bounded_polynomial_estimate h_le_1564 (h_arg_14260.2.1 i).1 (h_arg_14260.2.1 i).2 (by omega)
      ((degree_product_le_two_pow_1 s₁ s₁ N).trans (Nat.pow_le_pow_right two_pos h_le_1212))
  have h_le_1937 : ∀ j, Bounded_1 g₂ (V₀.Δ ^ a * ρ j) := fun j => by
    rw [h_arg_7097]; exact effective_form_bounded_mono_1 h_le_2892 (bounded_pow_mul h_arg_5546.bounded_family (h_loc_19218 j))
  have hme_100 : ∀ j, ∃ (M : ℕ) (y : V₀.dependent → MvPolynomial ι ℤ), 0 < M ∧ M ≤ G₂ g₂ ∧
      ∑ i, V₀.eqn i * y i = M • (V₀.Δ ^ a * ρ j) := by
    intro j
    obtain ⟨y, hy⟩ := h_loc_11972 j
    obtain ⟨M, x, first_period_eq, hM, -, hx⟩ := h_loc_1647 g₂ ι Unit V₀.dependent
      (Matrix.of fun _ i => V₀.eqn i) (fun _ => V₀.Δ ^ a * ρ j)
      ⟨h_le_7082, fun _ i => h_loc_23706 i⟩ (fun _ => h_le_1937 j) ⟨y, funext fun _ => by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          Function.comp_apply]
        exact hy.symm⟩
    refine ⟨M, x, first_period_eq, hM, ?_⟩
    have := congrFun hx ()
    simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply] using this
  choose M y first_period_eq hM hy using hme_100
  have hle_118 : (∏ j, M j) * s₁ ≤ s₁ + G₂ g₂ ^ N * 2 ^ s₁ := by
    by_cases hG : G₂ g₂ = 0
    · have h1 : ∏ j, M j = 1 := Finset.prod_eq_one fun j _ => by
        have := first_period_eq j; have := hM j; omega
      rw [h1]; omega
    · have h1 : ∏ j, M j ≤ G₂ g₂ ^ N :=
        calc ∏ j, M j ≤ ∏ _j : κ, G₂ g₂ :=
              Finset.prod_le_prod fun j _ => hM j
          _ = G₂ g₂ ^ Fintype.card κ := by rw [Finset.prod_const, Finset.card_univ]
          _ ≤ G₂ g₂ ^ N := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hG) h_le_7361
      calc (∏ j, M j) * s₁ ≤ G₂ g₂ ^ N * 2 ^ s₁ :=
            Nat.mul_le_mul h1 Nat.lt_two_pow_self.le
        _ ≤ s₁ + G₂ g₂ ^ N * 2 ^ s₁ := Nat.le_add_left _ _
  have h_loc_9151 : ∀ i, eval z (V₀.eqn i) = 0 := by
    intro i
    have hle : Ideal.span (Set.range 𝒟.rel) ≤
        RingHom.ker (aeval (fun l => (z l : ℚ)) : MvPolynomial ι ℤ →ₐ[ℤ] ℚ) := by
      rw [Ideal.span_le]; rintro _ ⟨l, rfl⟩; exact RingHom.mem_ker.mpr (h_arg_11434.zero _ ⟨l, rfl⟩)
    have h := RingHom.mem_ker.mp (hle (by rw [← h_arg_13778]; exact Ideal.subset_span ⟨i, rfl⟩))
    rw [aeval_integer_cast] at h
    exact_mod_cast h
  have h_loc_8389 : eval z V₀.Δ ≠ 0 := by
    have h := h_arg_11434.ne_zero
    rw [← h_arg_7097, aeval_integer_cast] at h
    exact_mod_cast h
  refine ⟨⟨V₀.dependent, V₀.eqn, C ((∏ j, M j : ℕ) : ℤ) * V₀.Δ,
    V₀.mul_right_compatibility.trans (dvd_mul_left _ _)⟩, ?_, h_loc_9151, ?_, ?_⟩
  · refine ⟨h_arg_14260.1.trans (Nat.le_add_right _ _), fun i => ⟨(h_arg_14260.2.1 i).1.trans
      (Nat.le_add_right _ _), fun m => le_trans ((h_arg_14260.2.1 i).2 m)
        (by exact_mod_cast Nat.le_add_right s₁ _)⟩, ?_, ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact h_arg_14260.2.2.1.trans (Nat.le_add_right _ _)
    · intro m
      dsimp only
      rw [coeff_C_mul, abs_mul, Nat.abs_cast]
      calc ((∏ j, M j : ℕ) : ℤ) * |V₀.Δ.coeff m| ≤ ((∏ j, M j : ℕ) : ℤ) * (s₁ : ℤ) :=
            mul_le_mul_of_nonneg_left (h_arg_14260.2.2.2 m) (Nat.cast_nonneg _)
        _ ≤ _ := by exact_mod_cast hle_118
  · dsimp only
    rw [eval_mul, eval_C]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => (first_period_eq j).ne'))
      h_loc_8389
  · intro R _ x hx hΔ
    dsimp only at hx hΔ
    rw [map_mul, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_natCast] at hΔ
    obtain ⟨h_loc_14659, h_loc_22855⟩ := IsUnit.mul_iff.mp hΔ
    have h_loc_8730 : ∀ j, IsUnit (M j : R) := fun j =>
      isUnit_of_dvd_unit (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem M (Finset.mem_univ j))) h_loc_14659
    refine ⟨fun j => ?_, isUnit_of_dvd_unit (map_dvd (aeval x) (by rw [h_arg_7097]; exact h_arg_11434.dvd)) h_loc_22855⟩
    have h := congrArg (aeval x) (hy j)
    simp only [map_sum, map_mul, map_pow, hx, zero_mul, Finset.sum_const_zero,
      nsmul_eq_mul, map_natCast] at h
    rw [← mul_assoc] at h
    exact ((h_loc_8730 j).mul (h_loc_22855.pow a)).mul_right_eq_zero.mp h.symm

end w_arith.AbelianHeights_1

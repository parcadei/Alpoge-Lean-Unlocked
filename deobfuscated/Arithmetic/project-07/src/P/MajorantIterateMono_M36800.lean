module
public import P.SpecializedSeriesCoefficients_M63656

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

private theorem pow_dvd_derivative_of_pow_dvd {R : Type} [CommRing R] {f : PowerSeries R} {L : ℕ}
    (h : PowerSeries.X ^ L ∣ f) : PowerSeries.X ^ (L - 1) ∣ PowerSeries.derivative (R := R) f := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro k hk
  rw [PowerSeries.coeff_derivative, h (k + 1) (by omega), zero_mul]

private theorem degree_le_mono {k : Type} [Field k] {W : k[X][X]} {a b : ℕ} (h : DegreeLe_1 W a)
    (hab : a ≤ b) : DegreeLe_1 W b :=
  ⟨h.1.trans hab, fun i => (h.2 i).trans hab⟩

private theorem limit_model_mul_pow {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {t y f : K} {g i : ℕ} {H : ℝ} (hf : SubmoduleLimitModel F t y g H f) (hi : i ≤ g) :
    SubmoduleLimitModel F t y (g + g) H (t ^ i * f) := by
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, heq⟩ := hf
  have h0 : ht (0 : F) ≤ H := by
    have := h_ne_zero_85 (B.natDegree + 1)
    rwa [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)] at this
  refine ⟨Polynomial.C (Polynomial.X ^ i) * A, B, hB, ⟨?_, fun k => ?_⟩, by omega, fun k j => ?_,
    h_ne_zero_85, ?_⟩
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (hA.1.trans (by omega))
  · rw [Polynomial.coeff_C_mul]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X_pow]
    have := hA.2 k
    omega
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact h_loc_8034 _ _
    · exact h0
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← mul_assoc, mul_comm (aeval t B), mul_assoc, heq]
    simp

private theorem add_two_le_window_1 {G : ℕ → ℕ} (hG : Num_100 G) (x : ℕ) : x + 2 ≤ G x :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 x)

private theorem le_iterate_of_growth {G : ℕ → ℕ} (hG : Num_100 G) : ∀ k x, x ≤ G^[k] x
  | 0, _ => le_rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply']
    exact (le_iterate_of_growth hG k x).trans ((Nat.le_add_right _ 2).trans (add_two_le_window_1 hG _))

private theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {k l : ℕ} (h : k ≤ l) (x : ℕ) :
    G^[k] x ≤ G^[l] x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact hG.1.iterate k (le_iterate_of_growth hG d x)

private theorem iterate_add_two_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g D₀ m : ℕ)
    (hm : m ≤ (g + 1) * (D₀ + 1)) : G (G^[3] (g + g + m)) + 2 ≤ G' (g + D₀) := by
  have hG := hL.1
  have h1 : g + g + m ≤ G (g + D₀) := by
    refine le_trans ?_ (hG.2 (g + D₀))
    calc g + g + m ≤ (g + D₀ + 2) ^ 2 := by nlinarith
      _ ≤ (g + D₀ + 2) ^ (g + D₀ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : G^[4] (g + g + m) ≤ G^[5] (g + D₀) := by
    rw [Function.iterate_succ_apply G 4 (g + D₀)]
    exact hG.1.iterate 4 h1
  calc G (G^[3] (g + g + m)) + 2 = G^[4] (g + g + m) + 2 := by
        rw [Function.iterate_succ_apply' G 3]
    _ ≤ G (G^[4] (g + g + m)) := add_two_le_window_1 hG _
    _ ≤ G (G^[5] (g + D₀)) := hG.1 h2
    _ = G^[6] (g + D₀) := (Function.iterate_succ_apply' G 5 _).symm
    _ ≤ G^[99] (g + D₀) := maj_100 hG (by norm_num) _
    _ ≤ G' (g + D₀) := hL.2 _

public theorem extension_valuation_estimate_1 : number_field_valuation_bound_43 := by
  intro h_arg_7605 lattice_period_condition_holds h_arg_2286 h_arg_2418 h_arg_10931 finite_point_modification h_arg_12395 hAlg _ h_mem_1944 h_subset_62 G G' h_le_8207 _ h_arg_14732 F K
    _ _ _ _ 𝓑 P₀ y g D₀ H q P z h_loc_10313 h_loc_4938 h_arg_12729 h_loc_15349 v h_loc_15869
  classical
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have hG := h_le_8207.1
  set n := Fintype.card 𝓑.sta_100 with hn
  set D₁ := G' (g + D₀) with h_le_6526
  have h_loc_8654 : D₀ ≤ D₁ :=
    (by omega : D₀ ≤ g + D₀).trans ((le_iterate_of_growth hG 99 _).trans (h_le_8207.2 _))
  have ht : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((h_loc_4938 j).2.2 𝓑.t (Or.inl rfl)).1
  have hy : ∀ j, y ∈ (q j).1 := fun j => ((h_loc_4938 j).2.2 y (Or.inr (Or.inl rfl))).1
  have hs : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b =>
    mul_mem (pow_mem (ht j) _) ((h_loc_4938 j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  obtain ⟨S, hSc, hSd⟩ := h_arg_7605 h_mem_1944 F K 𝓑 y H q P z h_loc_4938 h_arg_12729 h_loc_15349 v
  obtain ⟨ψ, u, φ, h_loc_792, h_ne_zero_999, h_loc_20979, hψs, hφ, h_ne_zero_213⟩ :=
    lattice_period_condition_holds F K 𝓑 y H q P z v S h_loc_4938 h_arg_12729 h_loc_15349 hSc hSd
  have hu0 : ∀ j, PowerSeries.constantCoeff (u j) =
      algebraMap F (AlgebraicClosure F) (value_1 (q j) 𝓑.t) := by
    intro j
    have := h_ne_zero_999 j ⟨_, ht j⟩
    rw [h_loc_792 j (ht j)] at this
    exact this
  have hK : ∀ e, ∃ p r : (AlgebraicClosure F)[X], e ≤ n → r.coeff 0 = 1 ∧ p.natDegree ≤ D₀ ∧
      r.natDegree ≤ D₀ ∧ PowerSeries.X ^ D₁ ∣ (r : PowerSeries _) * φ e - (p : PowerSeries _) := by
    intro e
    by_cases he : e ≤ n
    · obtain ⟨p, r, h⟩ := h_arg_12395 _ (φ e) D₀ D₁ h_loc_8654 fun D h1 h2 => by
        have := h_ne_zero_213 e he D
        rw [h_loc_15869 e he D h1 h2] at this
        exact this.symm
      exact ⟨p, r, fun _ => h⟩
    · exact ⟨0, 1, fun h => absurd h he⟩
  choose p r hpr using hK
  obtain ⟨σ, hσ⟩ := h_arg_2286 (AlgebraicClosure F) 𝓑.sta_100 u D₀ D₁ p r
    (fun i j h => by
      simp only [hu0] at h
      exact h_arg_12729.1 ((algebraMap F (AlgebraicClosure F)).injective h))
    (fun j e he h => by
      rw [hu0] at h
      apply h_arg_12729.2.1 j e he
      apply (algebraMap F (AlgebraicClosure F)).injective
      rw [h, map_natCast])
    (fun e he => by
      obtain ⟨hr0, hp, hr, hd⟩ := hpr e he
      refine ⟨hr0, hp, hr, ?_⟩
      rw [show (r e : PowerSeries _) * ∏ j, ((e : PowerSeries _) - u j) - (p e : PowerSeries _) *
          ∏ j, -u j = ((r e : PowerSeries _) * φ e - (p e : PowerSeries _)) *
          ∏ j, -u j by rw [← hφ e he]; ring]
      exact dvd_mul_of_dvd_left hd _)
  choose W hW using fun j => (hσ j).2.2
  have hT := fun j => h_arg_2418 h_subset_62 F K 𝓑 (q j) (AlgebraicClosure F) (ht j) (σ j) (h_loc_4938 j).1
    (by rw [(hσ j).2.1, hu0])
  choose χ h_ne_zero_439 h_le_4882 h_loc_10935 h_loc_9691 h_arg_642 h_arg_7356 using hT
  have h_loc_19329 : ∀ j f, PowerSeries.X ^ D₁ ∣ ψ j f - χ j f := fun j =>
    h_arg_7356 j (ψ j) D₁ (h_ne_zero_999 j) (fun f h => by rw [h_loc_792 j (ht j)]; exact h_loc_20979 j f h)
      (by rw [h_loc_792 j (ht j)]; exact dvd_sub_comm.mp (hσ j).1)
  set m := (n + 1) * (D₀ + 1) with hm
  have exists_homogeneous_specialization : m ≤ (g + 1) * (D₀ + 1) := Nat.mul_le_mul_right _ (by have := h_loc_10313.card_le; omega)
  set N := G^[3] (g + g + m) with hN
  have h_loc_6434 : g + g + m ≤ N := le_iterate_of_growth hG 3 _
  have h_loc_7281 : 2 ≤ N := by
    have spe_100 : G^[3] (g + g + m) = G (G^[2] (g + g + m)) := Function.iterate_succ_apply' G 2 _
    have := add_two_le_window_1 hG (G^[2] (g + g + m))
    omega
  have h_le_7414 : G m ≤ N :=
    (hG.1 (by omega : m ≤ g + g + m)).trans (maj_100 hG (by norm_num : 1 ≤ 3) _)
  have hSA := h_arg_10931 G hG h_arg_14732
  have hβ : ∀ b, ∑ j, χ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (σ j) =
      PowerSeries.C (v b) := by
    intro b
    set β := ∑ j, χ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (σ j) -
      PowerSeries.C (v b) with h_arg_7427
    suffices β = 0 from sub_eq_zero.mp this
    have hdvd : PowerSeries.X ^ (D₁ - 1) ∣ β := by
      have : β = ∑ j, ((χ j ⟨_, hs j b⟩ - ψ j ⟨_, hs j b⟩) *
          PowerSeries.derivative (R := AlgebraicClosure F) (σ j) +
          ψ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (σ j - u j)) := by
        rw [h_arg_7427, ← hψs b (fun j => hs j b), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sub]
        ring
      rw [this]
      refine Finset.dvd_sum fun j _ => dvd_add (dvd_mul_of_dvd_left ?_ _)
        ((pow_dvd_derivative_of_pow_dvd (hσ j).1).mul_left _)
      exact (pow_dvd_pow _ (Nat.sub_le D₁ 1)).trans (dvd_sub_comm.mp (h_loc_19329 j _))
    obtain ⟨-, -, h3⟩ := h_arg_14732 (AlgebraicClosure F) N
    obtain ⟨-, h2, -⟩ := h_arg_14732 (AlgebraicClosure F) m
    obtain ⟨h1, -, -⟩ := h_arg_14732 (AlgebraicClosure F) (G N)
    let c : 𝓑.sta_100 → PowerSeries (AlgebraicClosure F) := fun j =>
      if PowerSeries.derivative (R := AlgebraicClosure F) (σ j) = 0 then 0 else χ j ⟨_, hs j b⟩
    let d : 𝓑.sta_100 → PowerSeries (AlgebraicClosure F) := fun j =>
      PowerSeries.derivative (R := AlgebraicClosure F) (σ j)
    have hcd : ∑ j, c j * d j = ∑ j, χ j ⟨_, hs j b⟩ *
        PowerSeries.derivative (R := AlgebraicClosure F) (σ j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hz : PowerSeries.derivative (R := AlgebraicClosure F) (σ j) = 0
      · simp [c, d, hz]
      · simp [c, d, hz]
    have hA : ∀ x : 𝓑.sta_100 ⊕ 𝓑.sta_100, ∃ V : (AlgebraicClosure F)[X][X], V ≠ 0 ∧ DegreeLe_1 V N ∧
        V.eval₂ Polynomial.coeToPowerSeries.ringHom (Sum.elim c d x) = 0 := by
      rintro (j | j)
      · by_cases hz : PowerSeries.derivative (R := AlgebraicClosure F) (σ j) = 0
        · refine ⟨Polynomial.X, Polynomial.X_ne_zero, ⟨by rw [Polynomial.natDegree_X]; omega,
            fun i => ?_⟩, by simp [c, hz]⟩
          rw [Polynomial.coeff_X]
          split_ifs <;> simp
        · have := hSA F K P₀ 𝓑.t y (q j) (AlgebraicClosure F) (χ j) (g + g) m H (𝓑.s b) (ht j)
            (hs j b) (hy j) h_loc_10313.model (degree_le_mono h_loc_10313.degree (by omega))
            (limit_model_mul_pow (h_loc_10313.basis b.1).2 (by have := b.2.isLt; have := h_loc_10313.degree_le_card_standard_monomials b.1; omega))
            (h_loc_10935 j) (h_arg_642 j hz) ⟨W j, (hW j).1, (hW j).2.1, by rw [h_ne_zero_439 j]; exact (hW j).2.2⟩
          simp only [Sum.elim_inl, c, hz, ↓reduceIte]
          exact this
      · obtain ⟨V, hV0, h_mem_425, h_diff_65⟩ := h2 (σ j) ⟨W j, (hW j).1, (hW j).2.1, (hW j).2.2⟩
        exact ⟨V, hV0, degree_le_mono h_mem_425 h_le_7414, h_diff_65⟩
    let eqv := Fintype.equivFin (𝓑.sta_100 ⊕ 𝓑.sta_100)
    let a : Fin (Fintype.card (𝓑.sta_100 ⊕ 𝓑.sta_100)) → PowerSeries (AlgebraicClosure F) :=
      fun i => Sum.elim c d (eqv.symm i)
    let p₀ : MvPolynomial (Fin (Fintype.card (𝓑.sta_100 ⊕ 𝓑.sta_100))) (AlgebraicClosure F) :=
      ∑ j, MvPolynomial.X (eqv (.inl j)) * MvPolynomial.X (eqv (.inr j)) - MvPolynomial.C (v b)
    have hp₀ : MvPolynomial.aeval a p₀ = ∑ j, c j * d j - PowerSeries.C (v b) := by
      simp [p₀, a]
    have h_le_5272 : p₀.totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_X]
    have h_le_3501 := h3 _ a (Polynomial.X - Polynomial.C p₀) β
      (by have := h_loc_10313.card_le; rw [Fintype.card_sum]; omega) (fun i => hA (eqv.symm i))
      (by rw [Polynomial.natDegree_X_sub_C]; omega)
      (fun k => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · split_ifs <;> simp
        · split_ifs
          · exact h_le_5272.trans h_loc_7281
          · simp)
      (by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        exact Polynomial.X_sub_C_ne_zero _)
      (by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        change β - MvPolynomial.aeval a p₀ = 0
        rw [hp₀, hcd, sub_self])
    refine h1 β h_le_3501 ((pow_dvd_pow _ ?_).trans hdvd)
    have := iterate_add_two_le_lift h_le_8207 g D₀ m exists_homogeneous_specialization
    rw [← hN, ← h_le_6526] at this
    omega
  exact finite_point_modification hAlg F K 𝓑 (AlgebraicClosure F) (fun j => (q j).1) χ v ht hs (fun j => (h_loc_4938 j).1)
    h_loc_10313.smooth h_loc_10935 (fun j f => by rw [h_ne_zero_439 j]; exact h_loc_9691 j f _)
    (fun j => by rw [h_ne_zero_439 j]; exact h_arg_642 j)
    (fun j => ⟨W j, (hW j).1, by rw [h_ne_zero_439 j]; exact (hW j).2.2⟩)
    (fun b => by simp only [h_ne_zero_439]; exact hβ b)

end Corollaries_1.Curves_1

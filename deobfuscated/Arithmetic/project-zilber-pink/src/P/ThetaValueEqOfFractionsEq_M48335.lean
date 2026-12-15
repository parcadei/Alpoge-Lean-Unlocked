module
public import P.EliminationOfContinuousPolynomials_M21670

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem theta_value_eq_of_fractions_eq {M M' : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : Der_100 g M) (c' : Der_100 g M')
    (h1 : ∀ j, ((c.1 j : ℕ) : ℂ) / M = ((c'.1 j : ℕ) : ℂ) / M')
    (h2 : ∀ j, ((c.2 j : ℕ) : ℂ) / M = ((c'.2 j : ℕ) : ℂ) / M') :
    theta_value_at_level M τ c = theta_value_at_level M' τ c' := by
  unfold theta_value_at_level the_102
  simp only [h1, h2]

private theorem homogeneous_linear_independence (hF : exists_period_frame_fourier_expansion) (hC : card_admissible_fourier_indices_bound)
    (hV : theta_vanishing_of_fourier_support) (g M : ℕ) (h2 : 2 ∣ M) (hM : 0 < M) :
    ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ (ι : Type) [Fintype ι]
      (v : ι → MvPolynomial (Der_100 g M) ℂ), (∀ i, (v i).IsHomogeneous k) →
      LinearIndependent ℂ (fun i => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} =>
        eval (theta_value_at_level M τ.1) (v i)) →
      (Fintype.card ι : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2) := by
  obtain ⟨L, hL, Φ, h_le_1160, h_loc_13548, -, -⟩ := hF g M hM
  obtain ⟨ρ, hρ⟩ := hV g M h2 hM L hL
  obtain ⟨C, h_loc_3918⟩ := hC g
  set n := g * (g + 1) / 2
  set Z : Finset (Der_100 g M → ℂ) :=
    Fintype.piFinset fun _ => (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset
  set R : ℕ := Fintype.card (Equiv.Perm (Der_100 g M)) * Z.card
  refine ⟨R * (|C| * max ρ 0 + 1) ^ n, fun k hk ι _ v wed_100 hli => ?_⟩
  set X : ℝ := max ρ 0 * k with h_loc_21112
  have h_loc_24386 : 0 ≤ X := by positivity
  obtain ⟨S, hS, h_le_2444⟩ := h_loc_3918 X h_loc_24386
  set I := (Finset.univ : Finset (Equiv.Perm (Der_100 g M))) ×ˢ Z ×ˢ S
  let sub : Equiv.Perm (Der_100 g M) → (Der_100 g M → ℂ) →
      MvPolynomial (Der_100 g M) ℂ →ₐ[ℂ] MvPolynomial (Der_100 g M) ℂ :=
    fun σ ζ => bind₁ fun c => MvPolynomial.C (ζ c) * MvPolynomial.X (σ c)
  let Λ : (ι → ℂ) →ₗ[ℂ] (I → ℂ) := LinearMap.pi fun i : I =>
    LinearMap.proj i.1.2.2 ∘ₗ Φ ∘ₗ (rename Sum.inl).toLinearMap ∘ₗ
      (sub i.1.1 i.1.2.1).toLinearMap ∘ₗ Fintype.linearCombination ℂ v
  have hcard : Fintype.card ι ≤ I.card := by
    by_contra hlt
    rw [not_le] at hlt
    have exists_det_difference_representation : LinearMap.ker Λ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hlt)
    obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp exists_det_difference_representation
    apply ha0
    set G := ∑ j, a j • v j with h_loc_7129
    have hG : G.IsHomogeneous k :=
      (mem_homogeneousSubmodule _ _).mp (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (wed_100 j)))
    have h_mem_816 := hρ k G hk hG (by
      intro σ ζ hζ
      have int_109 : ζ ∈ Z := by
        rw [Fintype.mem_piFinset]
        intro c
        rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by positivity)]
        exact hζ c
      refine ⟨Φ (rename Sum.inl (sub σ ζ G)), fun T hT => ⟨h_le_1160 _ _ hT, ?_⟩,
        fun τ hτ => ?_⟩
      · by_contra hlt
        rw [not_le] at hlt
        apply hT
        have trace_bound_of_entry_bounds : (triangular_index_weight T : ℝ) ≤ X :=
          hlt.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        have hmem : (σ, ζ, T) ∈ I := by
          simp only [I, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨int_109, hS T (h_le_1160 _ _ hT) trace_bound_of_entry_bounds⟩
        have := congrFun (LinearMap.mem_ker.mp ha) ⟨(σ, ζ, T), hmem⟩
        simpa [Λ, Fintype.linearCombination_apply, h_loc_7129] using this
      · have := h_loc_13548 (rename Sum.inl (sub σ ζ G)) τ hτ
        rw [aeval_rename] at this
        convert this using 1
        simp only [sub, aeval_bind₁, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self,
          RingHom.id_apply]
        rfl)
    have hsum : ∑ j, a j • (fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} =>
        eval (theta_value_at_level M τ.1) (v j)) = 0 := by
      funext τ
      have := h_mem_816 τ.1 τ.2
      simpa [h_loc_7129, map_sum] using this
    funext j
    exact (Fintype.linearIndependent_iff.mp hli) a hsum j
  have h_loc_8007 : (I.card : ℝ) ≤ R * (C * X + 1) ^ n := by
    simp only [I, Finset.card_product, Finset.card_univ, R]
    push_cast
    rw [mul_assoc]
    gcongr
  have ten_101 : (C * X + 1) ^ n ≤ ((|C| * max ρ 0 + 1) * k) ^ n := by
    have h1 : (C * X + 1) ^ n ≤ |C * X + 1| ^ n := by
      rw [← abs_pow]
      exact le_abs_self _
    refine h1.trans (pow_le_pow_left₀ (abs_nonneg _) ?_ n)
    have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    calc |C * X + 1| ≤ |C| * X + 1 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg h_loc_24386, abs_one]
      _ = (|C| * max ρ 0) * k + 1 := by rw [h_loc_21112]; ring
      _ ≤ (|C| * max ρ 0 + 1) * k := by
          have : 0 ≤ |C| * max ρ 0 := by positivity
          nlinarith
  calc (Fintype.card ι : ℝ) ≤ I.card := by exact_mod_cast hcard
    _ ≤ R * (C * X + 1) ^ n := h_loc_8007
    _ ≤ R * ((|C| * max ρ 0 + 1) * k) ^ n := by gcongr
    _ = R * (|C| * max ρ 0 + 1) ^ n * (k : ℝ) ^ n := by rw [mul_pow]; ring
private theorem exists_theta_level_embedding (g M : ℕ) :
    ∃ M' : ℕ, 2 ∣ M' ∧ 0 < M' ∧ ∃ e : Der_100 g M → Der_100 g M',
      ∀ τ c, theta_value_at_level M' τ (e c) = theta_value_at_level M τ c := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨2, dvd_rfl, two_pos, fun c => (fun j => (c.1 j).elim0, fun j => (c.2 j).elim0),
      fun τ c => (theta_value_eq_of_fractions_eq τ c _ (fun j => (c.1 j).elim0)
        (fun j => (c.2 j).elim0)).symm⟩
  · refine ⟨2 * M, dvd_mul_right _ _, by omega,
      fun c => (fun j => ⟨2 * c.1 j, by have := (c.1 j).isLt; omega⟩,
        fun j => ⟨2 * c.2 j, by have := (c.2 j).isLt; omega⟩), fun τ c => ?_⟩
    refine (theta_value_eq_of_fractions_eq τ c _ (fun j => ?_) (fun j => ?_)).symm <;>
    · push_cast
      rw [mul_div_mul_left _ _ two_ne_zero]

theorem polynomial_continuity_relation : continuous_polynomial_extension := by
  intro hF hC hV g M
  obtain ⟨M', h2, hM', e, he⟩ := exists_theta_level_embedding g M
  obtain ⟨K, hK⟩ := homogeneous_linear_independence hF hC hV g M' h2 hM'
  refine ⟨K, fun k hk s hs hli => ?_⟩
  have := hK k hk s (fun G => rename e G.1) (fun G => (hs G.1 G.2).rename_isHomogeneous) (by
    convert hli using 3 with G τ
    rw [eval_rename]
    have : theta_value_at_level M' τ.1 ∘ e = theta_value_at_level M τ.1 := funext fun c => he τ.1 c
    rw [this])
  simpa using this

end w_arith.AbelianHeights_1

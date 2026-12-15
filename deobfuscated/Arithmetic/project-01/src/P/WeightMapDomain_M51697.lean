module
public import P.EliminationOfContinuousPolynomials_M21670

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem theta_value_eq_of_equal_ratios {M N : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : Der_100 g M) (c' : Der_100 g N)
    (h1 : ∀ j, ((c'.1 j : ℕ) : ℂ) / N = ((c.1 j : ℕ) : ℂ) / M)
    (h2 : ∀ j, ((c'.2 j : ℕ) : ℂ) / N = ((c.2 j : ℕ) : ℂ) / M) :
    theta_value_at_level N τ c' = theta_value_at_level M τ c := by
  unfold theta_value_at_level the_102
  simp only [h1, h2]

private theorem exists_theta_preserving_embedding (g M : ℕ) : ∃ N, 2 ∣ N ∧ 0 < N ∧
    ∃ ι : Der_100 g M → Der_100 g N, Function.Injective ι ∧
      ∀ τ c, theta_value_at_level N τ (ι c) = theta_value_at_level M τ c := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨2, dvd_refl 2, two_pos, fun c => (fun j => (c.1 j).elim0, fun j => (c.1 j).elim0),
      fun c c' _ => Prod.ext (funext fun j => (c.1 j).elim0) (funext fun j => (c.1 j).elim0),
      fun τ c => theta_value_eq_of_equal_ratios τ c _ (fun j => (c.1 j).elim0) (fun j => (c.1 j).elim0)⟩
  · refine ⟨2 * M, dvd_mul_right 2 M, by omega,
      fun c => (fun j => ⟨2 * c.1 j, by have := (c.1 j).isLt; omega⟩,
        fun j => ⟨2 * c.2 j, by have := (c.2 j).isLt; omega⟩), ?_, ?_⟩
    · intro c c' h
      simp only [Prod.mk.injEq] at h
      refine Prod.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
      · have := congrArg Fin.val (congrFun h.1 j); simp only at this; omega
      · have := congrArg Fin.val (congrFun h.2 j); simp only at this; omega
    · intro τ c
      have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      refine theta_value_eq_of_equal_ratios τ c _ (fun j => ?_) (fun j => ?_) <;>
      · simp only
        push_cast
        field_simp

private theorem weight_map_domain_2 {σ τ : Type} (w : σ → ℕ) (w' : τ → ℕ) (f : σ → τ)
    (hw : ∀ i, w' (f i) = w i) (d : σ →₀ ℕ) :
    Finsupp.weight w' (d.mapDomain f) = Finsupp.weight w d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => rw [Finsupp.mapDomain_add, map_add, map_add, hd, he]
  | single i k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single, hw]

private theorem is_weighted_homogeneous_rename {σ τ : Type} {w : σ → ℕ} {w' : τ → ℕ}
    (f : σ → τ) (hw : ∀ i, w' (f i) = w i) {φ : MvPolynomial σ ℂ} {m : ℕ}
    (hφ : φ.IsWeightedHomogeneous w m) :
    (rename f φ).IsWeightedHomogeneous w' m := by
  classical
  rw [φ.as_sum, map_sum, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [rename_monomial, mem_weightedHomogeneousSubmodule]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [weight_map_domain_2 w w' f hw, hφ (mem_support_iff.1 hd)]

private theorem frame_divergence_comp_embedding {M N : ℕ} (ι : Der_100 g M → Der_100 g N)
    (hι : ∀ τ c, theta_value_at_level N τ (ι c) = theta_value_at_level M τ c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) :
    derivation_divergence N τ (ι ∘ f) = derivation_divergence M τ f := by
  unfold derivation_divergence period_upper_entry
  simp only [Function.comp_apply, hι]

private def frame_polynomial_endomorphism {N : ℕ} (σ : Der_100 g N ≃ Der_100 g N)
    (ζ : Der_100 g N → ℂ) :
    MvPolynomial (Der_100 g N ⊕ Frame g N) ℂ →ₐ[ℂ]
      MvPolynomial (Der_100 g N ⊕ Frame g N) ℂ :=
  bind₁ (Sum.elim (fun c => C (ζ c) * X (Sum.inl (σ c)))
    (fun f => C (∏ s, ζ (f s)) * X (Sum.inr (fun s => σ (f s)))))

private theorem eval_theta_substitution {N : ℕ} (σ : Der_100 g N ≃ Der_100 g N)
    (ζ : Der_100 g N → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (Der_100 g N ⊕ Frame g N) ℂ) :
    aeval (period_frame_coordinates N τ) (frame_polynomial_endomorphism σ ζ G) =
      aeval (Sum.elim (fun c => ζ c * theta_value_at_level N τ (σ c))
        (fun f => (∏ s, ζ (f s)) * derivation_divergence N τ (fun s => σ (f s)))) G := by
  unfold frame_polynomial_endomorphism
  rw [aeval_bind₁]
  refine congrArg (fun v => aeval v G) (funext fun x => ?_)
  rcases x with c | f <;> simp [period_frame_coordinates]

private theorem weighted_homogeneous_family_bound (hF : exists_period_frame_fourier_expansion) (hC : card_admissible_fourier_indices_bound)
    (hV : period_frame_aeval_eq_zero) (g N : ℕ) (hN2 : 2 ∣ N) (hN : 0 < N) :
    ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ {ι : Type} [Fintype ι]
      (G : ι → MvPolynomial (Der_100 g N ⊕ Frame g N) ℂ),
      (∀ i, (G i).IsWeightedHomogeneous (frame_index_degree g N) k) →
      LinearIndependent ℂ (fun i (τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ}) =>
        aeval (period_frame_coordinates N τ.1) (G i)) →
      (Fintype.card ι : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2) := by
  classical
  obtain ⟨L, hL, Φ, h_arg_6011, h_arg_2526, -, -⟩ := hF g N hN
  obtain ⟨ρ, hρ⟩ := hV g N hN2 hN L hL
  obtain ⟨has_scaled_derivative_denominators, h_loc_4856⟩ := hC g
  have : NeZero (8 * N ^ 2) := ⟨mul_ne_zero (by norm_num) (pow_ne_zero _ hN.ne')⟩
  have : Fintype (rootsOfUnity (8 * N ^ 2) ℂ) := Fintype.ofFinite _
  let Y : ℝ := max 0 ρ
  have hY : 0 ≤ Y := le_max_left _ _
  let R : ℝ := Fintype.card (Equiv.Perm (Der_100 g N) ×
    (Der_100 g N → rootsOfUnity (8 * N ^ 2) ℂ))
  refine ⟨R * (|has_scaled_derivative_denominators| * Y + 1) ^ (g * (g + 1) / 2), ?_⟩
  intro k hk ι _ G hG hli
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨S, hS, h_le_2444⟩ := h_loc_4856 (k * Y) (by positivity)
  let sub : (Equiv.Perm (Der_100 g N) ×
      (Der_100 g N → rootsOfUnity (8 * N ^ 2) ℂ)) →
      MvPolynomial (Der_100 g N ⊕ Frame g N) ℂ →ₐ[ℂ]
        MvPolynomial (Der_100 g N ⊕ Frame g N) ℂ :=
    fun q => frame_polynomial_endomorphism q.1 (fun c => ((q.2 c : ℂˣ) : ℂ))
  let Λ : (ι → ℂ) →ₗ[ℂ] ((Equiv.Perm (Der_100 g N) ×
      (Der_100 g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S → ℂ) :=
    LinearMap.pi fun r => LinearMap.proj r.2.1 ∘ₗ Φ ∘ₗ (sub r.1).toLinearMap ∘ₗ
      Fintype.linearCombination ℂ G
  by_contra hlt
  push Not at hlt
  have hcard : Fintype.card ((Equiv.Perm (Der_100 g N) ×
      (Der_100 g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S) < Fintype.card ι := by
    have h1 : |has_scaled_derivative_denominators * (k * Y) + 1| ≤ (|has_scaled_derivative_denominators| * Y + 1) * k := by
      calc |has_scaled_derivative_denominators * (k * Y) + 1| ≤ |has_scaled_derivative_denominators * (k * Y)| + |1| := abs_add_le _ _
        _ = |has_scaled_derivative_denominators| * Y * k + 1 := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k * Y), abs_one]; ring
        _ ≤ (|has_scaled_derivative_denominators| * Y + 1) * k := by nlinarith [abs_nonneg has_scaled_derivative_denominators]
    have h2 : (S.card : ℝ) ≤
        (|has_scaled_derivative_denominators| * Y + 1) ^ (g * (g + 1) / 2) * (k : ℝ) ^ (g * (g + 1) / 2) := by
      calc (S.card : ℝ) ≤ (has_scaled_derivative_denominators * (k * Y) + 1) ^ (g * (g + 1) / 2) := h_le_2444
        _ ≤ |has_scaled_derivative_denominators * (k * Y) + 1| ^ (g * (g + 1) / 2) := by
          rw [← abs_pow]; exact le_abs_self _
        _ ≤ ((|has_scaled_derivative_denominators| * Y + 1) * k) ^ (g * (g + 1) / 2) :=
          pow_le_pow_left₀ (abs_nonneg _) h1 _
        _ = _ := mul_pow _ _ _
    have h3 : ((Fintype.card ((Equiv.Perm (Der_100 g N) ×
        (Der_100 g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S) : ℕ) : ℝ) <
        Fintype.card ι := by
      rw [Fintype.card_prod, Fintype.card_coe]
      push_cast
      calc R * (S.card : ℝ) ≤ R * ((|has_scaled_derivative_denominators| * Y + 1) ^ (g * (g + 1) / 2) *
            (k : ℝ) ^ (g * (g + 1) / 2)) := by gcongr
        _ = R * (|has_scaled_derivative_denominators| * Y + 1) ^ (g * (g + 1) / 2) * (k : ℝ) ^ (g * (g + 1) / 2) := by ring
        _ < _ := hlt
    exact_mod_cast h3
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Λ) (by simpa using hcard))
  rw [LinearMap.mem_ker] at hc
  set period_function_space := Fintype.linearCombination ℂ G c with h_arg_2368
  have hne_106 : period_function_space.IsWeightedHomogeneous (frame_index_degree g N) k := by
    rw [h_arg_2368, Fintype.linearCombination_apply, ← mem_weightedHomogeneousSubmodule]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (hG i))
  have exists_det_difference_representation : ∀ q T (hT : T ∈ S), Φ (sub q period_function_space) T = 0 := fun q T hT => by
    simpa [Λ] using congrFun hc (q, ⟨T, hT⟩)
  have h_mem_816 := hρ k period_function_space hk hne_106 (fun σ ζ hζ => by
    let q : Equiv.Perm (Der_100 g N) ×
        (Der_100 g N → rootsOfUnity (8 * N ^ 2) ℂ) :=
      (σ, fun c => rootsOfUnity.mkOfPowEq (ζ c) (hζ c))
    have hq : (fun c => ((q.2 c : ℂˣ) : ℂ)) = ζ :=
      funext fun c => rootsOfUnity.coe_mkOfPowEq _
    refine ⟨Φ (sub q period_function_space), fun T hT => ⟨h_arg_6011 _ _ hT, ?_⟩, fun τ hτ => ?_⟩
    · by_contra trace_bound_of_entry_bounds
      push Not at trace_bound_of_entry_bounds
      refine hT (exists_det_difference_representation q T (hS T (h_arg_6011 _ _ hT) ?_))
      calc (triangular_index_weight T : ℝ) ≤ ρ * k := trace_bound_of_entry_bounds.le
        _ ≤ k * Y := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (le_max_right 0 ρ) (by positivity)
    · have := h_arg_2526 (sub q period_function_space) τ hτ
      simp only [sub, eval_theta_substitution, hq] at this
      exact this)
  rw [Fintype.linearIndependent_iff] at hli
  refine c0 (funext fun i => hli c (funext fun τ => ?_) i)
  have h := h_mem_816 τ.1 τ.2
  rw [h_arg_2368, Fintype.linearCombination_apply, map_sum] at h
  simpa [map_smul] using h

public theorem polynomial_continuity_estimate : continuous_polynomial_lift := by
  intro hF hC hV g M
  obtain ⟨N, hN2, hN, ι, hι, hθ⟩ := exists_theta_preserving_embedding g M
  obtain ⟨K, hK⟩ := weighted_homogeneous_family_bound hF hC hV g N hN2 hN
  refine ⟨K, fun k hk s hs hli => ?_⟩
  let e : Der_100 g M ⊕ Frame g M → Der_100 g N ⊕ Frame g N :=
    Sum.map ι (fun f => ι ∘ f)
  have com_102 : ∀ τ, period_frame_coordinates N τ ∘ e = period_frame_coordinates M τ := fun τ => by
    funext x
    rcases x with c | f
    · simp [e, period_frame_coordinates, hθ]
    · simp [e, period_frame_coordinates, frame_divergence_comp_embedding ι hθ]
  have hw : ∀ x, frame_index_degree g N (e x) = frame_index_degree g M x := fun x => by
    rcases x with c | f <;> rfl
  have h := hK k hk (ι := s) (fun G => rename e G.1)
    (fun G => is_weighted_homogeneous_rename e hw (hs G.1 G.2)) (by
      convert hli using 1
      funext G τ
      rw [aeval_rename, com_102])
  simpa [Fintype.card_coe] using h

end w_arith.AbelianHeights_1

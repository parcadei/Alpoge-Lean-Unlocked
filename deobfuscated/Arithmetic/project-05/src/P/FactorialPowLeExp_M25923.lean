module
public import P.EtaleEvalMemMinimalPrime_M31921
public import P.ValuationAevalEqOneOfTranscendental_M14262
public import P.AlmostAllPlacesEqOne_M80869
public import P.Frames_M61224

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial IsDedekindDomain w_arith.V number_field_extension_of_intermediate place_normalization_condition

private theorem one_101 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : HomogeneousCoefficientSystem ρ) (R : ℕ) : 1 ≤ homogeneous_coefficient_bound ω R := by
  unfold homogeneous_coefficient_bound
  have : (0 : ℝ) ≤ 2 * ω.g * (∑ p : Fin ω.g × Fin (r + 1) × Fin (r + 1),
      (ω.c p.1 p.2.1 p.2.2).support.card) * (R : ℝ) ^ 2 := by positivity
  linarith

private theorem fac_100 {h_arg_5968 h_arg_377 X Y Z eval_eq_zero_of_aeval_eq_zero_of_indep hP hξ C₁ C₀ ε L : ℝ} (hcmp : h_arg_5968 ≤ h_arg_377 + X + Y + Z)
    (h_le_6571 : h_arg_377 ≤ ε * hP + C₁ * (1 + L)) (noe_100 : Z ≤ eval_eq_zero_of_aeval_eq_zero_of_indep) (hH : hP ≤ hξ + C₀) (hε : 0 < ε) (hL : 1 ≤ 1 + L) :
    h_arg_5968 ≤ ε * hξ + 1 * eval_eq_zero_of_aeval_eq_zero_of_indep + (|C₁| + ε * |C₀| + |X| + |Y|) * (1 + L) := by
  have gen : ∀ x : ℝ, x ≤ |x| * (1 + L) := fun x =>
    (le_abs_self x).trans (le_mul_of_one_le_right (abs_nonneg x) hL)
  have e1 : C₁ * (1 + L) ≤ |C₁| * (1 + L) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : ε * C₀ ≤ ε * |C₀| * (1 + L) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (gen _) hε.le
  have spe_100 := gen X
  have finite_prime_condition_of_max_valuation_diff := gen Y
  have h_le_808 := mul_le_mul_of_nonneg_left hH hε.le
  rw [mul_add] at h_le_808
  rw [add_mul, add_mul, add_mul]
  linarith

set_option maxHeartbeats 1000000 in
theorem dedekind_intermediate_field_condition : number_field_extension_of_intermediate := by
  intro h_mem_1663 k _ _ r ι ρ hρ ω K _ _ o ξ Φ B _ u i hu
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := Fintype.ofFinite B
  obtain ⟨lam, homogeneous_pred⟩ := exists_integral_trace_denominator Φ.e Φ.independent
  have h_loc_23709 : ξ o = 1 := Φ.reindex_auxiliary_polynomial.2.1
  have h_loc_3064 : ω.Λ o = ∅ := Φ.reindex_auxiliary_polynomial.1
  set P := pair_of_derivation_basis_3 ξ o h_loc_23709 Φ.adjoin Φ.D with hP
  have hPJ : ∀ y : Fin Φ.n → K, P.der_117 y = eva_106 Φ y := fun y =>
    jacobian_eq_log_derivative_det ξ o h_loc_23709 Φ.adjoin Φ.D y
  have hu0 : ∀ β, u β ≠ 0 := fun β h => hu β (by rw [h, map_zero])
  set U : Finset K := Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × Fin (r + 1) =>
    thr_101 ξ p.1 p.2.1 p.2.2) ∪ Finset.univ.image u with hU
  have hle_119 : ∀ b β l, thr_101 ξ b β l ∈ U := fun b β l => by
    rw [hU]; exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(b, β, l), Finset.mem_univ _, rfl⟩)
  have hlo_105 : ∀ β, u β ∈ U := fun β => by
    rw [hU]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ β))
  have h_loc_22631 : ∀ b β (x : K), x ∈ U → ∀ t : Fin (r + 2), derivation_minor_term ξ b β x t ∈ U := by
    intro b β x hx t
    refine Fin.cases ?_ (fun l => ?_) t
    · simpa [derivation_minor_term] using hx
    · simpa [derivation_minor_term] using hle_119 b β l
  haveI : Fintype (Fra_100 P U) := place_normalization_condition.instFintypeFra_100 P U
  set mat_105 : Fra_100 P U → Fin P.n → P.K := fun f m => ((f.1 m).1 : K) with huF
  have h_loc_929 : ∀ y : Fin Φ.n → K, (∀ m, y m ∈ U) → eva_106 Φ y ≠ 0 →
      ∃ f : Fra_100 P U, ∀ m, ((f.1 m).1 : K) = y m := fun y hy blo_104 => by
    have hJ' : P.der_117 y ≠ 0 := by rw [hPJ]; exact blo_104
    exact ⟨⟨fun m => ⟨y m, hy m⟩, ne_zero_of_jacobian_ne_zero P hJ', hJ'⟩, fun _ => rfl⟩
  set hlo_163 : Fin (r + 1) → (Fin (r + 1) → Bool) → K := fun b β => thr_101 ξ b β o with h_loc_12846
  set witt_lift_condition : B → Fin Φ.n → Fin (Φ.n + 1) := fun β m => if m = i β then 0 else m.succ with h_loc_8545
  have hlo_170 : gen_100 Φ lam 1 hlo_163 Fin.succ := fun b β hb hβ =>
    generating_point_dual_coordinates hρ Φ lam homogeneous_pred hb β hβ (thr_101 ξ b β o)
  have hlo_104 : ∀ β, gen_100 Φ lam (Φ.D (i β) (u β) / u β) (fun _ _ => u β) (witt_lift_condition β) :=
    fun β b β' hb hβ' => dual_coordinate_selection hρ Φ lam homogeneous_pred hb β' hβ' (u β) (i β)
  set hlo_141 : Finset K := Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) =>
      eva_106 Φ fun m => derivation_minor_term ξ p.1 p.2.1 (hlo_163 p.1 p.2.1) (p.2.2 m)) ∪
    Finset.univ.image (fun p : B × Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) =>
      eva_106 Φ fun m => derivation_minor_term ξ p.2.1 p.2.2.1 (u p.1) (p.2.2.2 m)) with h_arg_5016
  set G₂ : Finset K := fin_105 ω lam ξ ∪ U ∪ U.image (·⁻¹) ∪ hlo_141 ∪
    Finset.univ.image (fun β => Φ.D (i β) (u β) / u β) with hG₂
  obtain ⟨R, hR, h_le_7125⟩ := exists_place_bounded_representatives (homogeneous_coefficient_set ω lam)
  obtain ⟨G₀, C₀, hC₀⟩ := log_height_specialized_frame_le ξ o h_loc_23709 Φ.adjoin Φ.D
  set prime_intermediate_field : ℝ := (((r : ℝ) + 2) * homogeneous_coefficient_bound ω R) ^ Φ.n with h_arg_7750
  have h_le_4039 : 1 ≤ prime_intermediate_field := by
    have h1 : 1 ≤ homogeneous_coefficient_bound ω R := one_101 ω R
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by have := (r.cast_nonneg : (0 : ℝ) ≤ r); linarith) h1)
  refine ⟨1, fun ε hε => ?_⟩
  obtain ⟨G₁, hG₁⟩ := h_mem_1663 P (Fra_100 P U) mat_105 (fun f m => f.2.1 m) (fun f => f.2.2) ε hε
  refine ⟨G₁ ∪ G₀ ∪ G₂, fun d => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hG₁ d trivial
  refine ⟨|C₁| + ε * |C₀ d| + |d * Real.log prime_intermediate_field| + |2 * Φ.n * (d * Real.log R)|, ?_⟩
  intro F _ _ hd z h_loc_9730 integral_linear_independence t ⟨a, b, ht⟩
  subst ht hd
  have hA₁ : ∀ g ∈ G₁, g ∈ z.A := fun g hg => h_loc_9730 g (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl hg))))
  have hA₀ : ∀ g ∈ G₀, g ∈ z.A := fun g hg => h_loc_9730 g (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr hg))))
  have hA₂ : ∀ g ∈ G₂, g ∈ z.A := fun g hg => h_loc_9730 g (Finset.mem_union.2 (Or.inr hg))
  have hco_100 : ∀ g ∈ fin_105 ω lam ξ, g ∈ z.A := fun g hg => hA₂ g (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
      (Finset.mem_union.2 (Or.inl hg))))))))
  have hme_110 : ∀ x ∈ U, x ∈ z.A := fun x hx => hA₂ x (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
      (Finset.mem_union.2 (Or.inr hx))))))))
  have hme_106 : ∀ x ∈ U, x⁻¹ ∈ z.A := fun x hx => hA₂ _ (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
      (Finset.mem_image_of_mem _ hx)))))))
  have h_loc_11214 : ∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      eva_106 Φ (fun m => derivation_minor_term ξ b β (hlo_163 b β) (τ m)) ∈ z.A := fun b β τ => hA₂ _ (by
    rw [hG₂]; refine Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr ?_)))
    rw [h_arg_5016]; exact Finset.mem_union.2 (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (b, β, τ)))))
  have h_loc_7996 : ∀ β (b : Fin (r + 1)) (β' : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      eva_106 Φ (fun m => derivation_minor_term ξ b β' ((fun _ _ => u β) b β') (τ m)) ∈ z.A := fun β b β' τ => hA₂ _ (by
    rw [hG₂]; refine Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr ?_)))
    rw [h_arg_5016]; exact Finset.mem_union.2 (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ (β, b, β', τ)))))
  have hlo_100 : ∀ β, Φ.D (i β) (u β) / u β ∈ z.A := fun β => hA₂ _ (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ β))))
  have hUne : ∀ x ∈ U, x ≠ 0 → z.val x ≠ 0 := fun x hx h0 => specialization_bound_of_alg_size z (hme_110 x hx) (hme_106 x hx) h0
  have hQ : ∀ q : ℚ, ((q : ℚ) : K) ∈ z.A := fun q => by simpa using integral_linear_independence (q : k)
  have h_loc_9449 : ∀ c ∈ homogeneous_coefficient_set ω lam, ∀ w : FinitePlace F, w ((R : F) * integer_to_subring z integral_linear_independence c) ≤ 1 :=
    fun c hc => (h_le_7125 F (integer_to_subring z integral_linear_independence) c hc).1
  have h_mem_1243 : ∀ c ∈ homogeneous_coefficient_set ω lam, ∀ v : InfinitePlace F, v (integer_to_subring z integral_linear_independence c) ≤ R :=
    fun c hc => (h_le_7125 F (integer_to_subring z integral_linear_independence) c hc).2
  have h_ne_208 : z.val (ξ o) = 1 := by rw [h_loc_23709, val_100]
  set sec_103 : Option B → F := fun β => β.elim 1 fun β => z.val (Φ.D (i β) (u β) / u β) with h_loc_15441
  set eva_110 : Option B → Unit → F := fun β _ => β.elim 1 fun β => z.val (u β) with h_ne_zero_489
  have h_loc_23996 : ∀ v : InfinitePlace F, ∃ f : Fra_100 P U,
      Real.log (v (sec_103 (a v))) ≤ Real.log prime_intermediate_field + Real.log (v (z.val (P.der_117 (mat_105 f)))) := by
    intro v
    have key : ∀ (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)),
        gen_100 Φ lam q u₀ J → q ∈ z.A → (∀ b β, u₀ b β ∈ U) →
        (∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
          eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m)) ∈ z.A) →
        z.val q ≠ 0 → ∃ f : Fra_100 P U, v (z.val q) ≤ prime_intermediate_field * v (z.val (P.der_117 (mat_105 f))) := by
      intro q u₀ J hq h_mem_1195 h_mem_1062 hme_112 tan_101
      obtain ⟨b', β', τ, hle⟩ := exists_frame_at_infinite_place hρ Φ lam z integral_linear_independence hco_100 R h_mem_1243 q u₀ J hq h_mem_1195 hme_112 v
      have blo_104 : eva_106 Φ (fun m => derivation_minor_term ξ b' β' (u₀ b' β') (τ m)) ≠ 0 := by
        intro h
        rw [h, place_val_zero, map_zero, mul_zero] at hle
        exact (not_le.2 (InfinitePlace.pos_iff.2 tan_101)) hle
      obtain ⟨f, hf⟩ := h_loc_929 _ (fun m => h_loc_22631 b' β' _ (h_mem_1062 b' β') (τ m)) blo_104
      refine ⟨f, ?_⟩
      have hfe : mat_105 f = fun m => derivation_minor_term ξ b' β' (u₀ b' β') (τ m) := funext hf
      rw [hfe, hPJ]
      exact hle
    have h_loc_23058 : ∀ x y : ℝ, 0 < x → 0 ≤ y → x ≤ prime_intermediate_field * y → Real.log x ≤ Real.log prime_intermediate_field + Real.log y := by
      intro x y hx hy h
      have hy' : 0 < y := by
        rcases hy.lt_or_eq with hy' | hy'
        · exact hy'
        · rw [← hy', mul_zero] at h; linarith
      rw [← Real.log_mul (by linarith) hy'.ne']
      exact Real.log_le_log hx h
    by_cases hc : ∃ β, a v = some β ∧ z.val (Φ.D (i β) (u β) / u β) ≠ 0
    · obtain ⟨β, hβ, eva_108⟩ := hc
      obtain ⟨f, hf⟩ := key _ _ _ (hlo_104 β) (hlo_100 β) (fun _ _ => hlo_105 β) (h_loc_7996 β) eva_108
      refine ⟨f, ?_⟩
      rw [h_loc_15441, hβ]
      exact h_loc_23058 _ _ (InfinitePlace.pos_iff.2 eva_108) (apply_nonneg v _) hf
    · have hle_124 : Real.log (v (sec_103 (a v))) = 0 := by
        rcases hav : a v with _ | β
        · simp [h_loc_15441]
        · have h0 : z.val (Φ.D (i β) (u β) / u β) = 0 := by
            by_contra h
            exact hc ⟨β, hav, h⟩
          simp [h_loc_15441, h0]
      obtain ⟨f, hf⟩ := key 1 hlo_163 Fin.succ hlo_170 (one_mem _) (fun b β => hle_119 b β o) h_loc_11214
        (by rw [val_100]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [hle_124]
      rw [val_100, map_one] at hf
      have := h_loc_23058 1 _ one_pos (apply_nonneg v _) hf
      rwa [Real.log_one] at this
  have lie_103 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  have hlo_131 : ∀ (w : FinitePlace F) (p p' q' : Prop) [Decidable p] [Decidable p'] [Decidable q'],
      (p → p' ∨ q') → (if p then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        (if p' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          (if q' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w p p' q' _ _ _ h
    have := lie_103 w
    by_cases hp : p
    · rw [if_pos hp]
      rcases h hp with h' | h'
      · rw [if_pos h']; split_ifs <;> linarith
      · rw [if_pos h' (c := q')]; split_ifs <;> linarith
    · rw [if_neg hp]; split_ifs <;> linarith
  have h_loc_11357 : ∀ w : FinitePlace F, 0 < w (R : F) := fun w => FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hR.ne')
  have h_loc_3603 : ∀ (w : FinitePlace F) (x y : F), x ≠ 0 → w ((R : F) ^ (2 * Φ.n) * x) ≤ w y →
      Real.log (w x) ≤ 2 * Φ.n * Real.log (w (R : F))⁻¹ + Real.log (w y) := by
    intro w x y hx h
    have hx' : 0 < w x := FinitePlace.pos_iff.2 hx
    have hpos : 0 < w ((R : F) ^ (2 * Φ.n) * x) := by
      rw [map_mul, map_pow]; exact mul_pos (pow_pos (h_loc_11357 w) _) hx'
    have h2 := Real.log_le_log hpos h
    rw [map_mul, map_pow, Real.log_mul (pow_ne_zero _ (h_loc_11357 w).ne') hx'.ne', Real.log_pow] at h2
    rw [Real.log_inv]
    push_cast at h2 ⊢
    linarith
  set Int_100 : FinitePlace F → Prop := fun w => ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) with hPb
  have h_finite_78 : ∀ w : FinitePlace F, ∃ f : Fra_100 P U,
      Real.log (w (sec_103 (b w))) -
          (if ∃ t, w (eva_110 (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        2 * Φ.n * Real.log (w (R : F))⁻¹ + (Real.log (w (z.val (P.der_117 (mat_105 f)))) -
          (if ∃ t, w (z.val (mat_105 f t)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
          (if Int_100 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w
    have key : ∀ (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)),
        gen_100 Φ lam q u₀ J → q ∈ z.A → (∀ b β, u₀ b β ∈ U) →
        (∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
          eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m)) ∈ z.A) →
        z.val q ≠ 0 → ∃ (f : Fra_100 P U) (b' : Fin (r + 1)) (β' : Fin (r + 1) → Bool),
          (∀ m, w (z.val (mat_105 f m)) ≠ 1 → w (z.val (u₀ b' β')) ≠ 1 ∨ Int_100 w) ∧
          (∀ l, w (z.val (thr_101 ξ b' β' l)) ≠ 1 → Int_100 w) ∧
          Real.log (w (z.val q)) ≤ 2 * Φ.n * Real.log (w (R : F))⁻¹ +
            Real.log (w (z.val (P.der_117 (mat_105 f)))) := by
      intro q u₀ J hq h_mem_1195 h_mem_1062 hme_112 tan_101
      obtain ⟨b', β', τ, hle, hunit⟩ := exists_frame_at_finite_place hρ Φ lam z integral_linear_independence hco_100 R h_loc_9449 q u₀ J hq h_mem_1195 hme_112 w
      have blo_104 : eva_106 Φ (fun m => derivation_minor_term ξ b' β' (u₀ b' β') (τ m)) ≠ 0 := by
        intro h
        rw [h, place_val_zero, map_zero] at hle
        have hpos : 0 < w ((R : F) ^ (2 * Φ.n) * z.val q) :=
          FinitePlace.pos_iff.2 (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hR.ne')) tan_101)
        linarith
      obtain ⟨f, hf⟩ := h_loc_929 _ (fun m => h_loc_22631 b' β' _ (h_mem_1062 b' β') (τ m)) blo_104
      have hfe : mat_105 f = fun m => derivation_minor_term ξ b' β' (u₀ b' β') (τ m) := funext hf
      refine ⟨f, b', β', fun m hm => ?_, hunit, ?_⟩
      · rw [hfe] at hm
        beta_reduce at hm
        rcases Fin.eq_zero_or_eq_succ (τ m) with h | ⟨l, h⟩
        · rw [h] at hm
          exact Or.inl (by simpa [derivation_minor_term] using hm)
        · rw [h] at hm
          exact Or.inr (hunit l (by simpa [derivation_minor_term] using hm))
      · rw [hfe, hPJ]
        exact h_loc_3603 w _ _ tan_101 hle
    by_cases hc : ∃ β, b w = some β ∧ z.val (Φ.D (i β) (u β) / u β) ≠ 0
    · obtain ⟨β, hβ, eva_108⟩ := hc
      obtain ⟨f, b', β', hex_100, -, exh_100⟩ := key _ _ _ (hlo_104 β) (hlo_100 β) (fun _ _ => hlo_105 β) (h_loc_7996 β) eva_108
      refine ⟨f, ?_⟩
      have hp := hlo_131 w (∃ t, w (z.val (mat_105 f t)) ≠ 1) (∃ t : Unit, w (z.val (u β)) ≠ 1) (Int_100 w)
        (fun ⟨m, hm⟩ => (hex_100 m hm).imp (fun h => ⟨(), h⟩) id)
      have hj : sec_103 (b w) = z.val (Φ.D (i β) (u β) / u β) := by simp only [h_loc_15441, hβ, Option.elim]
      have hpo : (if ∃ t, w (eva_110 (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          (if ∃ t : Unit, w (z.val (u β)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        simp only [h_ne_zero_489, hβ, Option.elim]
      rw [hj, hpo]
      linarith
    · have hle_124 : Real.log (w (sec_103 (b w))) = 0 := by
        rcases hbw : b w with _ | β
        · simp [h_loc_15441]
        · have h0 : z.val (Φ.D (i β) (u β) / u β) = 0 := by
            by_contra h
            exact hc ⟨β, hbw, h⟩
          simp [h_loc_15441, h0]
      obtain ⟨f, b', β', hex_100, har_102, exh_100⟩ := key 1 hlo_163 Fin.succ hlo_170 (one_mem _) (fun b β => hle_119 b β o) h_loc_11214
        (by rw [val_100]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [val_100, map_one, Real.log_one] at exh_100
      have hp := hlo_131 w (∃ t, w (z.val (mat_105 f t)) ≠ 1) False (Int_100 w) (fun ⟨m, hm⟩ => by
        rcases hex_100 m hm with h | h
        · exact Or.inr (har_102 o h)
        · exact Or.inr h)
      have hours : 0 ≤ (if ∃ t, w (eva_110 (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact lie_103 w
        · exact le_rfl
      rw [if_neg not_false] at hp
      rw [hle_124]
      linarith
  choose a' ha' using h_loc_23996
  choose b' hb' using h_finite_78
  have h_loc_14640 : ∀ (β : Option B) (t : Unit), eva_110 β t ≠ 0 := by
    rintro (_ | β) t
    · simp [h_ne_zero_489]
    · simpa [h_ne_zero_489] using hUne (u β) (hlo_105 β) (hu0 β)
  have hlo_144 : ∀ (f : Fra_100 P U) m, z.val (mat_105 f m) ≠ 0 := fun f m =>
    hUne _ (f.1 m).2 (f.2.1 m)
  have hsupp : (Function.support fun w : FinitePlace F => Real.log (w (R : F))⁻¹).Finite :=
    (FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.2 hR.ne')).subset fun w hw h1 => hw (by
      simp only [Function.mem_mulSupport, not_not] at h1
      simp [h1])
  have hlo_134 : (Function.support fun w : FinitePlace F => 2 * (Φ.n : ℝ) * Real.log (w (R : F))⁻¹).Finite :=
    hsupp.subset fun w hw h1 => hw (by simp [h1])
  have hfi_100 : {w | Int_100 w}.Finite := by
    have hfin : (⋃ l, {w : FinitePlace F | 1 < w (z.val (ξ l))}).Finite := by
      refine Set.finite_iUnion fun l => ?_
      by_cases hl : z.val (ξ l) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (ξ l)) := hw
        rw [hl, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    obtain ⟨l, hl⟩ := hw o h_loc_3064
    rw [h_ne_208, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hcmp := com_105 sec_103 eva_110 a b (fun f => z.val (P.der_117 (mat_105 f)))
    (fun f m => z.val (mat_105 f m)) a' b' h_loc_14640 hlo_144 (fun _ => Real.log prime_intermediate_field)
    (fun w => 2 * (Φ.n : ℝ) * Real.log (w (R : F))⁻¹) hlo_134 Int_100 hfi_100 ha' (fun w => by convert hb' w)
  have h_le_6571 := hC₁ F rfl z hA₁ hQ a' b'
  have hH := hC₀ F z hA₀ integral_linear_independence
  try rw [← hP] at hH
  have noe_100 := ArithmeticExtensions_2.finite_place_comparison_of_empty_support ω (fun l => z.val (ξ l)) o h_ne_208 h_loc_3064 Int_100 fun w h => h
  rw [sum_infinite_places_eq_sum_embeddings_1] at hcmp
  rw [← mul_finsum (fun w : FinitePlace F => Real.log (w (R : F))⁻¹) (2 * (Φ.n : ℝ))] at hcmp
  rw [sum_log_inv_finite_places hR] at hcmp
  exact fac_100 hcmp h_le_6571 noe_100 hH hε (one_le_one_add_log_discr F)

end Corollaries_1.LogCotangent_1

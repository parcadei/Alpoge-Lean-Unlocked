import P.ExistsCommonPolynomialDenominator_M40001
import P.LogHeightNatCastLeFinrankMulLog_M05112
import P.SatisfiesPresentation_M26491
import P.MemBinaryPadicWeightFiltrationOfLe_M50092
import P.ParametricPolynomialData_M30371

noncomputable section

namespace ExplicitBounds_1.height_bound_with_error

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 NumberField Module _root_.AbcStatement_1 Height

private theorem finite_support_log_finite_place_of_finite_family {F φ : Type} [Field F] [NumberField F]
    [Finite φ] (x : φ → F) (hx : ∀ f, x f ≠ 0) (b : FinitePlace F → φ) :
    (Function.support fun w : FinitePlace F ↦ Real.log (w (x (b w)))).Finite := by
  refine (Set.finite_iUnion (f := fun f ↦ Function.mulSupport fun w : FinitePlace F ↦ w (x f))
    fun f ↦ FinitePlace.hasFiniteMulSupport (hx f)).subset fun w hw ↦ Set.mem_iUnion.2 ⟨b w, ?_⟩
  rw [Function.mem_support] at hw
  rw [Function.mem_mulSupport]
  intro h1
  exact hw (by rw [h1, Real.log_one])

theorem place_height_pow_mul {F φ : Type} [Field F] [NumberField F] [Finite φ]
    (x y : φ → F) (hx : ∀ f, x f ≠ 0) (hy : ∀ f, y f ≠ 0) (m k : ℕ) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) :
    place_selection_height (fun f ↦ x f ^ m * y f ^ k) a b = m * place_selection_height x a b + k * place_selection_height y a b := by
  have key (r t : ℝ) (hr : r ≠ 0) (ht : t ≠ 0) :
      Real.log (r ^ m * t ^ k) = m * Real.log r + k * Real.log t := by
    rw [Real.log_mul (pow_ne_zero _ hr) (pow_ne_zero _ ht), Real.log_pow, Real.log_pow]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v) ^ m * y (a v) ^ k)) =
      m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v))) +
        k * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (y (a v))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_mul, map_pow, map_pow, key _ _ (InfinitePlace.pos_iff.2 (hx _)).ne'
      (InfinitePlace.pos_iff.2 (hy _)).ne']
    ring
  have hs (z : φ → F) (c : ℝ) (hz : ∀ f, z f ≠ 0) :
      (Function.support fun w : FinitePlace F ↦ c * Real.log (w (z (b w)))).Finite :=
    (finite_support_log_finite_place_of_finite_family z hz b).subset fun w hw ↦ by
      rw [Function.mem_support] at hw ⊢
      exact right_ne_zero_of_mul hw
  have e2 : ∑ᶠ w : FinitePlace F, Real.log (w (x (b w) ^ m * y (b w) ^ k)) =
      m * ∑ᶠ w : FinitePlace F, Real.log (w (x (b w))) +
        k * ∑ᶠ w : FinitePlace F, Real.log (w (y (b w))) := by
    rw [mul_finsum, mul_finsum, ← finsum_add_distrib (hs x m hx) (hs y k hy)]
    refine finsum_congr fun w ↦ ?_
    rw [map_mul, map_pow, map_pow, key _ _ (FinitePlace.pos_iff.2 (hx _)).ne'
      (FinitePlace.pos_iff.2 (hy _)).ne']
  simp only [place_selection_height]
  rw [e1, e2]
  ring

theorem presentation_bound_of_ideal (family : PolynomialDifferential_3.witt_polynomial_weight_bound)
    (product : number_field_polynomial_condition_59 fun _ ↦ True) (γ Φ B : Type) [Finite γ] [Finite Φ] [Finite B]
    (s : ℕ) (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hI : presentation_ideal_condition_1 𝓜 I) (hI' : presentation_ideal_condition 𝓜 I) (n k : ℕ) (hn : 0 < n) (C : ℝ) :
    ∃ e : ℕ, ∀ (𝒞 : Set (FramedExponentData Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite →
      framed_exponent_bounds_1 𝓜 I 𝒞 l D n k p₀ →
      ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
          ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
            (a : InfinitePlace F → FramedExponentData Φ B s) (b : FinitePlace F → FramedExponentData Φ B s),
            1 + Real.log |(discr F : ℝ)| ≤ ρ * J → vanishes_on_ideal I c →
            (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
            (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) →
            eval_sum_vars c t 𝓜.dl ≠ 0 → eval_parameter_polynomial c t ϑ 𝓜.W = 0 →
            (∀ f, eval_sum_vars c t 𝓜.dl * v f = eval_parameter_polynomial c t ϑ (𝓜.el f)) →
            (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower_1 𝓜 v u i) ≤ 1) →
            (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower_1 𝓜 v u i) ≤ 1) →
            d * J ≤ place_selection_height (fun κ : FramedExponentData Φ B s ↦ κ.local_exponent_sum_sub_correction 𝓜 l D v u) a b →
            tuple_height_bound_1 e (r * J) t := by
  have := Fintype.ofFinite γ
  have := Fintype.ofFinite Φ
  have := Fintype.ofFinite B
  obtain ⟨D', hD'⟩ := family γ Φ B s 𝓜 I hI hI' n hn
  set exists_uniform_valuation_bound_of_is_algebraic : ℕ := ⌈(D' : ℝ) * Fintype.card Φ * max C 0⌉₊ + 1 with h_arg_12987
  obtain ⟨e, he⟩ := hD' k exists_uniform_valuation_bound_of_is_algebraic
  refine ⟨e, fun 𝒞 l D p₀ d C' h𝒞 h_loc_17562 r hr ↦ ?_⟩
  have : Fintype 𝒞 := h𝒞.fintype
  obtain ⟨𝒜, h_mem_1411, formHeight_1, h_loc_11712⟩ :=
    open_flag_restriction_and_prime_condition γ Φ B s 𝓜 𝒞 (fun f ↦ { f.1 with N := exists_uniform_valuation_bound_of_is_algebraic * f.1.N }) (exists_uniform_valuation_bound_of_is_algebraic * l) (exists_uniform_valuation_bound_of_is_algebraic * D + D')
  have h_mem_195 : 𝒜.lift_compatibility I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, h_monic_37, h_arg_8854, hR₀⟩ := h_loc_17562 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, exists_weighted_homogeneous_monic_relation, h_loc_16210, hA⟩ :=
      he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ h_monic_37 h_arg_8854
    have hR (i : Fin m) (f : 𝒞) : ∃ R, R ∈ weight_filtration_1 p _ _ 1 e ∧
        FramedExponentData.CommonFormallyEtaleHypersurfaceChart 𝓜 { f.1 with N := exists_uniform_valuation_bound_of_is_algebraic * f.1.N } (exists_uniform_valuation_bound_of_is_algebraic * l) (exists_uniform_valuation_bound_of_is_algebraic * D + D') p n c (Q i) R := by
      obtain ⟨R₀, h_arg_5589, h_loc_18758⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ h_arg_5589 h_loc_18758
    choose R h_loc_23339 h_loc_22674 using hR
    refine ⟨m, Q, A, R, h, hh, exists_weighted_homogeneous_monic_relation, h_loc_16210, fun i ↦ ⟨PolynomialElimination_2.mem_binary_padic_weight_filtration_of_le (hA i).1 ?_,
      fun f ↦ ⟨PolynomialElimination_2.mem_binary_padic_weight_filtration_of_le (h_loc_23339 i f) ?_,
        formHeight_1 p n c f (Q i) (R i f) (h_loc_22674 i f)⟩⟩⟩ <;>
      exact Nat.cast_le.2 (le_max_left _ _)
  obtain ⟨ρ, hρ, h_loc_21646⟩ := product γ (Fin s) Bool (Tow_100 Φ s) 𝒞 𝒜 I n (max e p₀) e d trivial hn
    (h_mem_1411 I hI) h_mem_195 1 one_pos (max (max C C') 0) r hr
  refine ⟨ρ, hρ, ?_⟩
  intro F _ _ hd J c t ϑ v u a b hdisc hc hcg theta_pos_1 wed_100 hu hdl hW h_le_2620 ha hb horder
  have blo_104 : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    have h3 : 0 < ρ * J := by linarith
    exact (pos_of_mul_pos_right h3 hρ.le).le
  have has_matrix_derivative_at_ratio : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, scaled_root_bound, -, -⟩ := hI F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW h_le_2620
  have height_cons_one_le_sum (g : Φ) : v g ≠ 0 := fun h0 ↦ by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h_loc_4475 (κ : FramedExponentData Φ B s) (l₀ D₀ : ℕ) : κ.local_exponent_sum_sub_correction 𝓜 l₀ D₀ v u ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (height_cons_one_le_sum _)) (pow_ne_zero _ (height_cons_one_le_sum _))) (Units.ne_zero _)
  obtain ⟨hD0, h_ne_zero_699, hz, hβ⟩ := h_loc_11712 F c t ϑ v u hdl hW h_le_2620
  have hle (x : ℝ) (hx : x ≤ max (max C C') 0) : x * J ≤ max (max C C') 0 * J :=
    mul_le_mul_of_nonneg_right hx blo_104
  let a' : InfinitePlace F → 𝒞 := fun w ↦ ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w ↦ ⟨b w, (hb w).1⟩
  have h_loc_24996 : (fun f : 𝒞 ↦ eval_parameter_polynomial c (Sum.elim t fun j ↦ (u j : F)) ϑ (𝒜.β f) /
      eval_sum_vars c (Sum.elim t fun j ↦ (u j : F)) 𝒜.D) =
      fun f : 𝒞 ↦ f.1.local_exponent_sum_sub_correction 𝓜 l D v u ^ exists_uniform_valuation_bound_of_is_algebraic * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [FramedExponentData.local_exponent_sum_sub_correction, Units.val_pow_eq_pow_val]
    ring
  have hsum := place_height_pow_mul (fun f : 𝒞 ↦ f.1.local_exponent_sum_sub_correction 𝓜 l D v u) (fun f : 𝒞 ↦ v f.1.top)
    (fun f ↦ h_loc_4475 _ _ _) (fun f ↦ height_cons_one_le_sum _) exists_uniform_valuation_bound_of_is_algebraic D' a' b'
  have hS : place_selection_height (fun f : 𝒞 ↦ f.1.local_exponent_sum_sub_correction 𝓜 l D v u) a' b' =
      place_selection_height (fun κ : FramedExponentData Φ B s ↦ κ.local_exponent_sum_sub_correction 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ place_selection_height (fun f : 𝒞 ↦ v f.1.top) a' b' := by
    have := MarkedSubalgebraFamily.sum_weighted_log_places v height_cons_one_le_sum (fun w ↦ (a w).top) (fun w ↦ (b w).top)
    change -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) *
      Real.log (w (v (a w).top)) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg (g : Φ) : logHeight₁ (v g) ≤ d * (max C 0 * J) := by
      have h1 := wed_100 g
      rw [AbcStatement_1.ht, hd, div_le_iff₀ has_matrix_derivative_at_ratio] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) blo_104
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 has_matrix_derivative_at_ratio.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) :=
          Finset.sum_le_sum fun g _ ↦ hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlo_148 : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ exists_uniform_valuation_bound_of_is_algebraic := by
    rw [h_arg_12987]; push_cast; linarith [Nat.le_ceil ((D' : ℝ) * Fintype.card Φ * max C 0)]
  have h_loc_11950 : 1 * J ≤ place_selection_height (fun f : 𝒞 ↦ eval_parameter_polynomial c (Sum.elim t fun j ↦ (u j : F)) ϑ
      (𝒜.β f) / eval_sum_vars c (Sum.elim t fun j ↦ (u j : F)) 𝒜.D) a' b' := by
    rw [h_loc_24996, hsum, hS]
    have h_loc_5449 : 0 ≤ (d : ℝ) * J := mul_nonneg has_matrix_derivative_at_ratio.le blo_104
    have h1 : (exists_uniform_valuation_bound_of_is_algebraic : ℝ) * (d * J) ≤
        exists_uniform_valuation_bound_of_is_algebraic * place_selection_height (fun κ : FramedExponentData Φ B s ↦ κ.local_exponent_sum_sub_correction 𝓜 l D v u) a b :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * place_selection_height (fun f : 𝒞 ↦ v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ exists_uniform_valuation_bound_of_is_algebraic * (d * J) :=
      mul_le_mul_of_nonneg_right hlo_148 h_loc_5449
    have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast (show 0 < d by exact_mod_cast has_matrix_derivative_at_ratio)
    have h5 : J ≤ d * J := le_mul_of_one_le_left blo_104 exists_normalized_moment_derivative
    linarith
  exact h_loc_21646 F hd J c (Sum.elim t fun j ↦ (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i ↦ match i with
      | .inl i => by
        change ht (t i) ≤ _
        rw [← scaled_root_bound i]
        exact (wed_100 _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (theta_pos_1.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 h_ne_zero_699
    (fun f h0 ↦ h_loc_4475 _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i ↦ by rw [hz (b' w) i]; exact (hb w).2 i)
    (fun w i ↦ by rw [hz (a' w) i]; exact (ha w).2 i) h_loc_11950

end ExplicitBounds_1.height_bound_with_error

end

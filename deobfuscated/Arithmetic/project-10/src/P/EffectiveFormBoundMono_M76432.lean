module
public import P.InvariantFamilyPolynomialBounds_M48614

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition
open w_arith.V.is_adapted_family
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)

private theorem self_le_of_prime_power_window_2 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem iterate_le_iterate_of_le_2 {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (self_le_of_prime_power_window_2 hG) m _

private theorem add_two_sq_le_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem add_le_iterate_succ_of_le_iterate_2 {G : ℕ → ℕ} (hG : Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  nlinarith [add_two_sq_le_window hG (G^[i] b)]

private theorem iterate_mul_iterate_le_succ {G : ℕ → ℕ} (hG : Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  nlinarith [add_two_sq_le_window hG (G^[i] b), Nat.mul_le_mul hx hy]

private theorem map_and_succ_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P)
    (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem one_le_number_field_log_bound_1 (F : Type) [Field F] [NumberField F] : 1 ≤ number_field_log_bound F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  simpa [number_field_log_bound] using Real.log_nonneg h

private theorem integer_invariant_nonneg {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ lie_hom_of_commutator x :=
  Real.log_nonneg (le_max_left _ _)

private theorem weight_filtration_mono_nat {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type}
    {k k' : ℕ} (h : k ≤ k') :
    weight_filtration_1 p (fun _ : ν => n) K 1 (k : ℝ) ≤ weight_filtration_1 p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem witt_associated_submodule_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
    {k k' : ℕ} (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (h : k ≤ k') :
    associated_submodule_2 p K n k r ≤ associated_submodule_2 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (weight_filtration_mono_nat h))

private theorem witt_polynomial_comparison {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {e : σ → α} {u : α} {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ}
    (h : weighted_witt_fraction_bound p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    weighted_witt_fraction_bound p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, h_ne_zero_173, h_le_5420, hH⟩ := h
  refine ⟨𝒳, h1.trans (weight_filtration_mono_nat hk), h2, fun Q hQ => ?_, H, h_ne_zero_173, h_le_5420,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (witt_associated_submodule_mono _ hk) _) (weight_filtration_mono_nat hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, weight_filtration_mono_nat hk hB,
    SetLike.le_def.1 (mul_le_mul' (witt_associated_submodule_mono _ hk) (weight_filtration_mono_nat hk)) hB'⟩

private theorem estimate_of_arithmetic_coordinate_bounds {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : ℤ}
    (h : ArithmeticCoordinateBounds den num k ρ J c z τ M) (hk : k ≤ k') (blo_104 : 0 ≤ J) :
    ArithmeticCoordinateBounds den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  det_den_ne_zero := h.det_den_ne_zero
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) blo_104)⟩

theorem polynomial_lift : polynomial_lift_condition := by
  intro G G' hGG' witt_bound_of_growth_duality bound model_lifting_principles_1 γ α β σ _ _ _ _ den num e u n k d κ g r hn hk hg hden hnum
    hr
  classical
  have hG := hGG'.1
  obtain ⟨t, ht, h_loc_5765⟩ := witt_bound_of_growth_duality n g hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', h_loc_8860, hk'⟩ := h_loc_5765 k κ a
  set g₁ : ℕ := g + a + a + (E + k') with hg₁
  have h_le_5533 : g ≤ g₁ := by omega
  have hsize : n + max k k' + d + a + a + κ + E + card γ + card α + card β + card σ ≤ g₁ := by
    have : max k k' ≤ k + k' := max_le (by omega) (by omega)
    omega
  have hr0 : 0 < r := pos_of_mul_pos_right (one_pos.trans_le hr) (Nat.cast_nonneg g)
  have hr₁ : 1 ≤ (g₁ : ℝ) * r :=
    hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_le_5533) hr0.le)
  obtain ⟨ρ, hρ, h_loc_3471⟩ := model_lifting_principles_1 γ α β σ den num e u n (max k k') d a a κ E g₁ r hn hsize
    (effective_form_bound_mono hden h_le_5533) (fun l => effective_form_bound_mono (hnum l) h_le_5533) hr₁
  have h_lt_505 : 0 < ρ := pos_of_mul_pos_right (one_pos.trans_le hρ) (Nat.cast_nonneg _)
  have hbound : G g₁ ≤ G' g := by
    have hgi : ∀ i, g ≤ G^[i] g := fun i => iterate_le_iterate_of_le_2 hG (Nat.zero_le i) g
    have up : ∀ {x} i, x ≤ g → x ≤ G^[i] g := fun i hx => hx.trans (hgi i)
    have lift : ∀ {x i} j, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun _ hx hij =>
      hx.trans (iterate_le_iterate_of_le_2 hG hij g)
    have height_pair_one : t ≤ G^[2] g :=
      ht.trans (map_and_succ_le_iterate hG (add_le_iterate_succ_of_le_iterate_2 hG (up 0 (by omega)) (hgi 0)))
    have h_loc_15258 : a ≤ G^[6] g :=
      iterate_mul_iterate_le_succ hG (up 5 (by omega)) (add_le_iterate_succ_of_le_iterate_2 hG (iterate_mul_iterate_le_succ hG
        (iterate_mul_iterate_le_succ hG (up 2 (by omega)) (up 2 (by omega))) (lift 3 height_pair_one (by norm_num)))
        (up 4 (by omega)))
    have hs : n + g + k + κ + a ≤ G^[7] g :=
      (show n + g + k + κ + a ≤ (g + g) + a by omega).trans
        (add_le_iterate_succ_of_le_iterate_2 hG (lift 6 (add_le_iterate_succ_of_le_iterate_2 hG (hgi 0) (hgi 0)) (by norm_num)) h_loc_15258)
    have h_le_5800 : g₁ ≤ G^[9] g :=
      add_le_iterate_succ_of_le_iterate_2 hG (add_le_iterate_succ_of_le_iterate_2 hG (lift 7 (add_le_iterate_succ_of_le_iterate_2 hG (hgi 6) h_loc_15258) le_rfl)
        (lift 7 h_loc_15258 (by norm_num))) (h_loc_8860.trans (map_and_succ_le_iterate hG hs))
    exact (map_and_succ_le_iterate hG h_le_5800).trans ((iterate_le_iterate_of_le_2 hG (by norm_num) g).trans
      (hGG'.2 g))
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hbound) h_lt_505.le),
    fun F _ _ hd J γ' c z τ M hP hγ hnorm extended_function_family => ?_⟩
  have blo_104 : 0 < J :=
    pos_of_mul_pos_right ((one_pos.trans_le (one_le_number_field_log_bound_1 F)).trans_le hP.discr) h_lt_505.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l =>
    ⟨(mul_nonneg_iff_of_pos_right blo_104).1 ((integer_invariant_nonneg _).trans (hP.size l).1), (hP.size l).2⟩
  refine h_loc_3471 F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (estimate_of_arithmetic_coordinate_bounds hP (le_max_left _ _) blo_104.le) (by positivity) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      have matrix_comparison_of_local_data : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp h_loc_18412 s h_loc_15074
    exact witt_polynomial_comparison (hk' p (PrimeLocalAnalysis.padic_matrix_set_transform p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) ((bound γ α den g hden).1 _ _)
      (fun l => (bound γ α (num l) g (hnum l)).1 _ _) h_loc_15074 hτ
      (extended_function_family p (lt_of_le_of_lt (le_max_left _ _) hp) h_loc_18412 s)) (le_max_right _ _)

end w_arith.V.EffectiveForm_1.FiniteIndexData

module
public import P.PoleBoundData_M68380

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1

private lemma effective_form_bound_mono {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g')
    (hp : Bounded_1 g p) :
    Bounded_1 g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

private lemma quot_of_size_mono {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : Quo_100 g w x) : Quo_100 g' w x := by
  obtain ⟨a, b, ha, hb, eva_108, he⟩ := hx
  exact ⟨a, b, effective_form_bound_mono h ha, effective_form_bound_mono h hb, eva_108, he⟩

private lemma height_pair_condition_mono {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {m k N : ℕ}
    {f : Fin N → P.K} (h : g ≤ g') (hf : height_pair_condition_1 g P T m k f) : height_pair_condition_1 g' P T m k f := by
  obtain ⟨⟨hM, hind, halg, hg⟩, hs, hq⟩ := hf
  exact ⟨⟨hM.trans h, hind, fun b => exceptional_mono_1 h (halg b),
    fun j => effective_form_bound_mono h (hg j)⟩, hs.trans h,
    fun i => quot_of_size_mono h (hq i)⟩

private lemma matrix_norm_convexity_mono {g g' : ℕ} {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (h : g ≤ g')
    (hf : MatrixNormConvexity g P m k f) : MatrixNormConvexity g' P m k f := by
  obtain ⟨t, ht, u, hu, hfr⟩ := hf
  exact ⟨t, ht.trans h, u, fun l => quot_of_size_mono h (hu l), hfr⟩

private lemma quadratic_le_self_power_2 (b : ℕ) : b + 2 * (b + 1) ^ 2 ≤ (b + 2) ^ (b + 2) := by
  rcases b with _ | b
  · norm_num
  · have h3 : (b + 1 + 2) ^ 3 ≤ (b + 1 + 2) ^ (b + 1 + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    refine le_trans ?_ h3
    ring_nf
    nlinarith

private lemma projective_height_eq_zero_of_degree_zero {P : Pair} (hP : ∃ j, P.g j = 1) {F : Type} [Field F]
    [NumberField F]
    (y : Fin (P.M + 1) → F) : P.projective_height_1 y = 0 := by
  obtain ⟨j, hj⟩ := hP
  have exists_weighted_homogeneous_monic_relation : P.deg j = 0 := by
    have h1 := P.homogeneous j
    rw [hj] at h1
    exact h1.inj_right (isHomogeneous_one _ _) one_ne_zero
  unfold Pair.projective_height_1
  refine div_eq_zero_iff.2 (Or.inl (finsum_eq_zero_of_forall_eq_zero fun v => ?_))
  have : IsEmpty (∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j) := by
    refine ⟨fun wed_100 => ?_⟩
    obtain ⟨b, hb⟩ := wed_100 j
    rw [hj, exists_weighted_homogeneous_monic_relation] at hb
    simp at hb
  exact finsum_of_isEmpty _

theorem local_valuation_bound_holds_3 : local_valuation_bound_4 := by
  intro hreg G G' hGG' hL g P T m f h_le_6850 hR hind F _ _ y hy
  obtain ⟨⟨hmono, ten_101⟩, exists_strip_exp_power⟩ := hGG'
  have log_height_le_of_size_bound : ∀ b, b + 2 * (b + 1) ^ 2 ≤ G b := fun b => (quadratic_le_self_power_2 b).trans (ten_101 b)
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b => le_trans (Nat.le_add_right _ _) (log_height_le_of_size_bound b)
  have h_le_5658 : ∀ b, G (G b) ≤ G' b := fun b =>
    le_trans (Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family (show 2 ≤ 99 by norm_num) b) (exists_strip_exp_power b)
  have hM : P.M ≤ g := le_trans (Nat.le_add_right _ _) h_le_6850.1.1
  have hg' : ∀ d, g + 2 * (P.M + 1) ^ 2 + d ≤ G (g + d) := fun d => by
    have : (P.M + 1) ^ 2 ≤ (g + d + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have := log_height_le_of_size_bound (g + d)
    omega
  have h_le_5518 := matrix_norm_convexity_mono (show 2 * (P.M + 1) ^ 2 ≤ g + 2 * (P.M + 1) ^ 2 by omega)
    (hreg P m 0 _ f hR)
  have h_loc_22305 := height_pair_condition_mono (show g ≤ g + 2 * (P.M + 1) ^ 2 by omega) h_le_6850
  rcases hL _ P T m f h_loc_22305 h_le_5518 hind F y hy with hE | hH
  · exact Or.inl (exceptional_mono_1 (le_trans (hmono (by simpa using hg' 0)) (h_le_5658 g)) hE)
  · right
    beta_reduce at hH ⊢
    rw [projective_height_eq_zero_of_degree_zero hR.1] at hH
    rw [projective_height_eq_zero_of_degree_zero hR.1]
    have h_lt_325 : 0 ≤ Real.log |(discr F : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have hc : (G (g + 2 * (P.M + 1) ^ 2 + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast (hmono (hg' _)).trans (h_le_5658 _)
    simp only [Nat.cast_zero, mul_zero, zero_add] at hH ⊢
    exact hH.trans (mul_le_mul_of_nonneg_right hc (by linarith))

end w_arith.NumberFieldProjectiveHeights
